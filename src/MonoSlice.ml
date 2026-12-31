(** Normalization for fully instantiated slice-iterator calls. *)
open Types

open TypesUtils
open Expressions
open LlbcAst
open LlbcAstUtils

(** Normalize monomorphized tuple struct declarations
    ([PeBuiltin (PeTuple _, _)]) into Aeneas's builtin [TTuple] representation
    (equivalent to Charon's [--no-gen-tuple-structs]). *)
let normalize_monomorphized_tuples (crate : crate) : crate =
  let tuple_map : (generic_params * field list) TypeDeclId.TreeMap.t =
    TypeDeclId.Map.fold
      (fun id (d : type_decl) acc ->
        match (d.item_meta.name, d.kind) with
        | PeBuiltin (PeTuple _, _) :: _, Struct fields ->
            TypeDeclId.TreeMap.add id (d.generics, fields) acc
        | _ -> acc)
      crate.type_decls TypeDeclId.TreeMap.empty
  in
  if TypeDeclId.TreeMap.is_empty tuple_map then crate
  else
    let visitor =
      object (self)
        inherit [_] map_crate as super

        (* Instantiation arguments in item names are opaque to the default
           visitor. Builtin types (notably Option) recover their arguments from
           these binders after monomorphization. Normalize them before removing
           the generated tuple declarations. *)
        method! visit_item_meta env m =
          let m = super#visit_item_meta env m in
          let name =
            List.map
              (function
                | PeInstantiated b ->
                    PeInstantiated
                      {
                        b with
                        binder_value =
                          self#visit_generic_args env b.binder_value;
                      }
                | pe -> pe)
              m.name
          in
          { m with name }

        method! visit_type_decl_ref env (tref : type_decl_ref) =
          let tref = super#visit_type_decl_ref env tref in
          match TypeDeclId.TreeMap.find_opt tref.id tuple_map with
          | Some (params, fields) when tref.generics.types = [] ->
              let subst =
                [%add_loc] Substitute.make_subst_from_generics None params
                  tref.generics (UnknownTrait "tuple")
              in
              let field_tys =
                List.map
                  (fun (f : field) ->
                    let ty = Substitute.ty_substitute subst f.field_ty in
                    self#visit_ty env ty)
                  fields
              in
              {
                id = TypeDeclId.zero;
                builtin = Some TTuple;
                generics =
                  { TypesUtils.empty_generic_args with types = field_tys };
              }
          | _ -> tref
      end
    in
    let crate = visitor#visit_crate () crate in
    let removed_ids = TypeDeclId.TreeMap.remove TypeDeclId.zero tuple_map in
    let type_decls =
      TypeDeclId.Map.map
        (fun (d : type_decl) ->
          if d.def_id = TypeDeclId.zero then { d with kind = Opaque } else d)
        crate.type_decls
    in
    let filter_decls =
      Option.map
        (List.filter_map (fun (g : declaration_group) ->
             match g with
             | TypeGroup (NonRecGroup id)
               when TypeDeclId.TreeMap.mem id removed_ids -> None
             | TypeGroup (RecGroup ids) ->
                 let ids =
                   List.filter
                     (fun id -> not (TypeDeclId.TreeMap.mem id removed_ids))
                     ids
                 in
                 if ids = [] then None else Some (TypeGroup (RecGroup ids))
             | _ -> Some g))
        crate.declarations
    in
    { crate with type_decls; declarations = filter_decls }

let lower_scalar_array_ops (crate : crate) : crate =
  let dummy_span =
    match FunDeclId.Map.values crate.fun_decls with
    | f :: _ -> f.item_meta.span
    | [] -> (
        match TypeDeclId.Map.values crate.type_decls with
        | d :: _ -> d.item_meta.span
        | [] -> [%internal_error_opt_span] None)
  in
  let next_fun_id =
    let max_id =
      FunDeclId.Map.fold
        (fun id _ acc -> max acc (FunDeclId.to_int id + 1))
        crate.fun_decls 0
    in
    let r = ref max_id in
    fun () ->
      let id = FunDeclId.of_int !r in
      incr r;
      id
  in
  let mk_region_param i : region_param =
    {
      index = RegionId.of_int i;
      name = Some "'a";
      variance = Invariant;
      mutability = LtUnknown;
      late_bound = false;
    }
  in
  let mk_type_param i name : type_param =
    { index = TypeVarId.of_int i; name; variance = Invariant }
  in
  let mk_cg_param i name : const_generic_param =
    { index = ConstGenericVarId.of_int i; name; ty = mk_usize_ty }
  in
  let mk_synth_fun (short_name : string) (generics : generic_params)
      (inputs : ty list) (output : ty) : fun_decl =
    let def_id = next_fun_id () in
    let name =
      [
        PeIdent ("aeneas_slice_model", Disambiguator.zero);
        PeIdent (short_name, Disambiguator.zero);
      ]
    in
    let attr_info : attr_info =
      {
        attributes = [];
        inline = None;
        rename = None;
        public = true;
        exported = true;
      }
    in
    let item_meta : item_meta =
      {
        name;
        span = dummy_span;
        source_text = None;
        attr_info;
        is_local = false;
        started_from = false;
        is_extern = false;
        opacity = ItemOpaque;
        lang_item = None;
        diagnostic_item = None;
        has_errors = false;
      }
    in
    let signature : fun_sig =
      {
        is_unsafe = false;
        abi = RustcExternAbiRust;
        is_variadic = false;
        inputs;
        output;
      }
    in
    {
      def_id;
      item_meta;
      generics;
      signature;
      src = NormalFun;
      body = OpaqueBody;
    }
  in
  let r0 = RVar (Free (RegionId.of_int 0)) in
  let t0 = TVar (Free (TypeVarId.of_int 0)) in
  let n0 : constant_expr =
    { kind = CVar (Free (ConstGenericVarId.of_int 0)); ty = mk_usize_ty }
  in
  let arr_t0_n0 = TArray (t0, n0, None) in
  let slice_t0 = TSlice (t0, None) in
  let gp_t_n =
    {
      TypesUtils.empty_generic_params with
      types = [ mk_type_param 0 "T" ];
      const_generics = [ mk_cg_param 0 "N" ];
    }
  in
  let gp_r_t_n = { gp_t_n with regions = [ mk_region_param 0 ] } in
  let f_array_to_slice =
    mk_synth_fun "array_to_slice" gp_r_t_n
      [ TRef (r0, arr_t0_n0, RShared) ]
      (TRef (r0, slice_t0, RShared))
  in
  let f_array_to_slice_mut =
    mk_synth_fun "array_to_slice_mut" gp_r_t_n
      [ TRef (r0, arr_t0_n0, RMut) ]
      (TRef (r0, slice_t0, RMut))
  in
  (* Copying an element out of a scalar array returns a scalar, never an
     escaping reference. The Lean index model already returns the copied value. *)
  let f_read =
    mk_synth_fun "read_array" gp_r_t_n
      [ TRef (r0, arr_t0_n0, RShared); mk_usize_ty ]
      t0
  in
  let synth_funs = [ f_read; f_array_to_slice; f_array_to_slice_mut ] in
  let used_synth = ref FunDeclId.TreeSet.empty in
  let update_fun (f : fun_decl) : fun_decl =
    match f.body with
    | StructuredBody body ->
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local (ty : ty) : place =
          let index = gen () in
          let local : local =
            {
              index;
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          { kind = PlaceLocal index; ty = TypesUtils.ty_erase_regions ty }
        in
        let mk_stmt span kind : statement =
          { span; statement_id = StatementId.zero; kind; comments_before = [] }
        in
        let empty_unwind span : block =
          { span; block_id = BlockId.zero; statements = [] }
        in
        let lower (st : statement) =
          let call (f : fun_decl) ty n args dest =
            used_synth := FunDeclId.TreeSet.add f.def_id !used_synth;
            let generics =
              {
                empty_generic_args with
                types = [ ty ];
                regions = [ RErased ];
                const_generics = [ n ];
              }
            in
            {
              st with
              kind =
                Call
                  ( {
                      func = FnOpRegular { kind = Fun f.def_id; generics };
                      args;
                      safety = Inherit;
                    },
                    dest,
                    empty_unwind st.span );
            }
          in
          match st.kind with
          | Assign
              (dst, UnaryOp (Cast (CastUnsize (target, MetaLength _, _)), op))
            -> (
              let src =
                match op with
                | Copy (p, _) | Move p | Read p -> p.ty
                | Constant c -> c.ty
              in
              match (src, target) with
              | ( TRef (_, TArray ((TScalar _ as t), n, _), k),
                  TRef (_, TSlice (t', _), k') )
                when k = k' && t = t' ->
                  let f =
                    if k = RShared then f_array_to_slice
                    else f_array_to_slice_mut
                  in
                  [ call f t n [ op ] dst ]
              | _ -> [ st ])
          | Assign
              ( ({ kind = PlaceLocal _; _ } as dst),
                Use
                  ( Copy
                      ( {
                          kind =
                            PlaceProjection
                              ( ({
                                   kind = PlaceLocal _;
                                   ty = TArray ((TScalar _ as t), n, _);
                                 } as a),
                                ProjIndex (idx, false) );
                          _;
                        },
                        _ ),
                    _ ) ) ->
              (* Retagging has no effect on a copied scalar. *)
              let place = fresh_local (TRef (RErased, a.ty, RShared)) in
              let lid =
                match place.kind with
                | PlaceLocal x -> x
                | _ -> assert false
              in
              [
                mk_stmt st.span
                  (Assign
                     ( place,
                       RvRef
                         ( a,
                           BShared,
                           Constant { kind = CAdt (None, []); ty = mk_unit_ty }
                         ) ));
                call f_read t n [ Move place; idx ] dst;
                mk_stmt st.span (StorageDead lid);
              ]
          | _ -> [ st ]
        in
        let body_body = map_statement lower body.body in
        let body =
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        in
        { f with body }
    | _ -> f
  in
  let fun_decls = FunDeclId.Map.map update_fun crate.fun_decls in
  let added_funs =
    List.filter
      (fun (f : fun_decl) -> FunDeclId.TreeSet.mem f.def_id !used_synth)
      synth_funs
  in
  let fun_decls =
    FunDeclId.Map.of_list
      (FunDeclId.Map.fold (fun k v acc -> (k, v) :: acc) fun_decls []
      @ List.map (fun (f : fun_decl) -> (f.def_id, f)) added_funs)
  in
  let declarations =
    Option.map
      (fun decls ->
        List.map
          (fun (f : fun_decl) -> FunGroup (NonRecGroup f.def_id))
          added_funs
        @ decls)
      crate.declarations
  in
  { crate with fun_decls; declarations }

(* Restore the parametric declarations of the four standard types, rather than
   assigning the erased lifetimes of an arbitrary function by position. *)
type family = IterMut | Iter | Zip | OptionTy

let core_name (name : name) =
  List.filter_map
    (function
      | PeIdent (s, _) -> Some s
      | _ -> None)
    name

let args regions types = { empty_generic_args with regions; types }
let tvar i = TVar (Free (TypeVarId.of_int i))
let reg i = RVar (Free (RegionId.of_int i))

let params nr nt =
  let regions =
    List.init nr (fun i ->
        {
          index = RegionId.of_int i;
          name = None;
          variance = Invariant;
          late_bound = false;
          mutability = LtUnknown;
        })
  in
  let types =
    List.init nt (fun i ->
        {
          index = TypeVarId.of_int i;
          name = (if i = 0 then "T" else "U");
          variance = Invariant;
        })
  in
  { empty_generic_params with regions; types }

let restore (crate : crate) =
  let families = Hashtbl.create 16 in
  let canonical = Hashtbl.create 4 in
  let raw_iter path = function
    | TAdt { id; generics; _ } when generics = empty_generic_args -> (
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some d
          when (not d.item_meta.is_local) && d.kind = Opaque
               && core_name d.item_meta.name = [ "core"; "slice"; "iter"; path ]
          -> (
            match List.rev d.item_meta.name with
            | PeInstantiated
                {
                  binder_value =
                    { types = [ (TScalar _ as t) ]; regions = [ _ ]; _ };
                  _;
                }
              :: _ -> Some t
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  TypeDeclId.Map.iter
    (fun id (d : type_decl) ->
      if not d.item_meta.is_local then
        match List.rev d.item_meta.name with
        | PeInstantiated b :: rev when d.generics = empty_generic_params ->
            let family =
              match (core_name (List.rev rev), b.binder_value.types) with
              | [ "core"; "slice"; "iter"; "IterMut" ], [ TScalar _ ]
                when d.kind = Opaque -> Some IterMut
              | [ "core"; "slice"; "iter"; "Iter" ], [ TScalar _ ]
                when d.kind = Opaque -> Some Iter
              | [ "core"; "iter"; "adapters"; "zip"; "Zip" ], [ l; r ]
                when d.kind = Opaque
                     && raw_iter "IterMut" l <> None
                     && raw_iter "Iter" r <> None -> Some Zip
              | [ "core"; "iter"; "adapters"; "zip"; "Zip" ], _ ->
                  [%craise] d.item_meta.span
                    "Only Zip<IterMut<scalar>, Iter<scalar>> is supported here"
              | [ "core"; "option"; "Option" ], [ _ ] -> Some OptionTy
              | _ -> None
            in
            Option.iter
              (fun k ->
                let g =
                  match (k, b.binder_value.types) with
                  | Zip, [ l; r ] ->
                      args [ RErased; RErased ]
                        [
                          Option.get (raw_iter "IterMut" l);
                          Option.get (raw_iter "Iter" r);
                        ]
                  | _ -> b.binder_value
                in
                Hashtbl.add families id (k, g);
                if not (Hashtbl.mem canonical k) then Hashtbl.add canonical k id)
              family
        | _ -> ())
    crate.type_decls;
  if Hashtbl.length families = 0 then
    [%craise_opt_span] None
      "Expected fully instantiated slice-iterator or Option declarations";
  let id k = Hashtbl.find canonical k in
  let adt k regions types =
    TAdt { id = id k; builtin = None; generics = args regions types }
  in
  let vis =
    object (self)
      inherit [_] map_crate as super

      method! visit_type_decl_ref env (tr : type_decl_ref) =
        match Hashtbl.find_opt families tr.id with
        | Some (k, g) when tr.generics = empty_generic_args ->
            { tr with id = id k; generics = self#visit_generic_args env g }
        | _ -> super#visit_type_decl_ref env tr
    end
  in
  (* The instantiation binder has erased its lifetimes. It is sufficient for
     local variables, but not for an API that takes or returns the adapter.
     Only the standard methods below have their region relationships restored. *)
  let exposed =
    object (self)
      inherit [_] iter_crate as super

      method! visit_type_decl_ref span tr =
        (match Hashtbl.find_opt families tr.id with
        | Some ((Zip | Iter | IterMut), _) ->
            [%craise] span
              "Cannot recover slice iterator lifetimes in a user signature"
        | Some (OptionTy, g) ->
            let guard =
              object
                inherit [_] iter_ty

                method! visit_RErased _ =
                  [%craise] span "Erased lifetime in exported Option"
              end
            in
            List.iter (guard#visit_ty ()) g.types;
            self#visit_generic_args span g
        | None -> ());
        super#visit_type_decl_ref span tr
    end
  in
  FunDeclId.Map.iter
    (fun _ (f : fun_decl) ->
      if f.item_meta.is_local then
        exposed#visit_fun_sig f.item_meta.span f.signature)
    crate.fun_decls;
  TypeDeclId.Map.iter
    (fun _ (d : type_decl) ->
      if d.item_meta.is_local then
        exposed#visit_type_decl_kind d.item_meta.span d.kind)
    crate.type_decls;
  let crate = vis#visit_crate () crate in
  let redundant id0 =
    match Hashtbl.find_opt families id0 with
    | Some (k, _) -> id k <> id0
    | None -> false
  in
  let decls =
    TypeDeclId.Map.filter_map
      (fun id0 (d : type_decl) ->
        if redundant id0 then None
        else
          match Hashtbl.find_opt families id0 with
          | None -> Some d
          | Some (k, _) ->
              let generics, kind =
                match k with
                | Iter | IterMut -> (params 1 1, Opaque)
                | Zip -> (params 2 2, Opaque)
                | OptionTy -> (
                    match d.kind with
                    | Enum [ no; some ] when no.fields = [] -> (
                        match some.fields with
                        | [ f ] ->
                            ( params 0 1,
                              Enum
                                [
                                  no;
                                  {
                                    some with
                                    fields = [ { f with field_ty = tvar 0 } ];
                                  };
                                ] )
                        | _ ->
                            [%craise] d.item_meta.span
                              "Unexpected Option fields")
                    | _ ->
                        [%craise] d.item_meta.span
                          "Unexpected Option declaration")
              in
              Some
                {
                  d with
                  kind;
                  generics;
                  item_meta =
                    {
                      d.item_meta with
                      name =
                        (if k = Zip then
                           List.map
                             (fun s -> PeIdent (s, Disambiguator.zero))
                             [ "aeneas_slice_model"; "Zip" ]
                         else
                           strip_target_or_instantiated_suffix d.item_meta.name);
                    };
                })
      crate.type_decls
  in
  let scalar_iter expected = function
    | TAdt { id = i; generics = { types = [ (TScalar _ as e) ]; _ }; _ }
      when Hashtbl.find_opt canonical expected = Some i -> Some e
    | _ -> None
  in
  let zipped = function
    | TAdt { id = i; generics = { types = [ a; b ]; _ }; _ }
      when Hashtbl.find_opt canonical Zip = Some i -> (
        match (a, b) with
        | TScalar _, TScalar _ -> Some [ a; b ]
        | _ -> None)
    | _ -> None
  in
  let trait_path tid =
    Option.bind (TraitImplId.Map.find_opt tid crate.trait_impls) (fun ti ->
        Option.map
          (fun (d : trait_decl) -> core_name d.item_meta.name)
          (TraitDeclId.Map.find_opt ti.impl_trait.id crate.trait_decls))
  in
  let it_trait = [ "core"; "iter"; "traits"; "iterator"; "Iterator" ] in
  let into_trait = [ "core"; "iter"; "traits"; "collect"; "IntoIterator" ] in
  let classify (f : fun_decl) =
    let impl =
      List.find_map
        (function
          | PeImpl (ImplElemTrait tid) -> trait_path tid
          | _ -> None)
        f.item_meta.name
    in
    let a = tvar 0 and b = tvar 1 in
    let it k r t = adt k [ reg r ] [ t ] in
    let zip r s = adt Zip [ reg r; reg s ] [ a; b ] in
    match (core_name f.item_meta.name, f.signature.inputs) with
    | [ "core"; "slice"; meth ], [ TRef (_, TSlice ((TScalar _ as t), _), rk) ]
      when (meth = "iter_mut" && rk = RMut) || (meth = "iter" && rk = RShared)
      ->
        let k = if rk = RMut then IterMut else Iter in
        if scalar_iter k f.signature.output <> Some t then None
        else
          Some (meth, [ t ], 1, [ TRef (reg 0, TSlice (a, None), rk) ], it k 0 a)
    | [ "core"; "iter"; "traits"; "iterator"; "Iterator"; "zip" ], [ l; r ] -> (
        match
          (scalar_iter IterMut l, scalar_iter Iter r, zipped f.signature.output)
        with
        | Some x, Some y, Some [ x'; y' ] when x = x' && y = y' ->
            Some
              ("new_zip", [ x; y ], 2, [ it IterMut 0 a; it Iter 1 b ], zip 0 1)
        | _ -> None)
    | [ "core"; "iter"; "traits"; "collect"; "into_iter" ], [ z ]
      when impl = Some into_trait -> (
        match zipped z with
        | Some ts when zipped f.signature.output = Some ts ->
            Some ("into_zip", ts, 2, [ zip 0 1 ], zip 0 1)
        | _ -> None)
    | [ "core"; "iter"; "adapters"; "zip"; "next" ], [ TRef (_, z, RMut) ]
      when impl = Some it_trait -> (
        match (zipped z, f.signature.output) with
        | ( Some [ x; y ],
            TAdt
              {
                id = oi;
                generics =
                  {
                    types =
                      [
                        TAdt
                          {
                            builtin = Some TTuple;
                            generics =
                              {
                                types =
                                  [ TRef (_, x', RMut); TRef (_, y', RShared) ];
                                _;
                              };
                            _;
                          };
                      ];
                    _;
                  };
                _;
              } )
          when Hashtbl.find_opt canonical OptionTy = Some oi && x = x' && y = y'
          ->
            Some
              ( "next_zip",
                [ x; y ],
                3,
                [ TRef (reg 0, zip 1 2, RMut) ],
                adt OptionTy []
                  [
                    mk_tuple_ty
                      [ TRef (reg 1, a, RMut); TRef (reg 2, b, RShared) ];
                  ] )
        | _ -> None)
    | _ -> None
  in
  (* An unknown call that directly exposes the modeled iterator must not be
     extracted against a signature reconstructed from erased type arguments. *)
  let guard_unknown (f : fun_decl) =
    let check =
      object
        inherit [_] iter_crate as super

        method! visit_type_decl_ref env tr =
          (match Hashtbl.find_opt families tr.id with
          | Some ((IterMut | Iter | Zip), _) ->
              [%craise] f.item_meta.span
                "Unsupported method on a monomorphized slice iterator"
          | _ -> ());
          super#visit_type_decl_ref env tr
      end
    in
    check#visit_fun_sig () f.signature
  in
  let fids = Hashtbl.create 8 and remap = Hashtbl.create 16 in
  let fun_decls =
    FunDeclId.Map.filter_map
      (fun fid (f : fun_decl) ->
        if f.body <> OpaqueBody || f.item_meta.is_local then Some f
        else
          match classify f with
          | None ->
              guard_unknown f;
              Some f
          | Some (key, ts, nr, inputs, output) ->
              let master =
                match Hashtbl.find_opt fids key with
                | Some m -> m
                | None ->
                    Hashtbl.add fids key fid;
                    fid
              in
              Hashtbl.add remap fid
                (master, args (List.init nr (fun _ -> RErased)) ts);
              if fid <> master then None
              else
                Some
                  {
                    f with
                    signature = { f.signature with inputs; output };
                    generics = params nr (List.length ts);
                    src = NormalFun;
                    item_meta =
                      {
                        f.item_meta with
                        name =
                          List.map
                            (fun s -> PeIdent (s, Disambiguator.zero))
                            [ "aeneas_slice_model"; key ];
                      };
                  })
      crate.fun_decls
  in
  let decls' =
    Option.map
      (List.filter_map (function
        | TypeGroup (NonRecGroup i) when redundant i -> None
        | FunGroup (NonRecGroup i) when not (FunDeclId.Map.mem i fun_decls) ->
            None
        | d -> Some d))
      crate.declarations
  in
  let calls =
    object
      inherit [_] map_crate as super

      method! visit_fn_ptr env fp =
        match fp.kind with
        | Fun fid when Hashtbl.mem remap fid ->
            let m, g = Hashtbl.find remap fid in
            { kind = Fun m; generics = g }
        | _ -> super#visit_fn_ptr env fp

      method! visit_fun_decl_ref env (fr : fun_decl_ref) =
        match Hashtbl.find_opt remap fr.id with
        | Some (m, g) -> { id = m; generics = g }
        | None -> super#visit_fun_decl_ref env fr
    end
  in
  let names =
    Meta.AnyDeclIdHashMap.bindings crate.item_names
    @ TypeDeclId.Map.fold
        (fun i (d : type_decl) xs -> (IdType i, d.item_meta.name) :: xs)
        decls []
    @ FunDeclId.Map.fold
        (fun i (d : fun_decl) xs -> (IdFun i, d.item_meta.name) :: xs)
        fun_decls []
    |> Meta.AnyDeclIdHashMap.of_list
  in
  calls#visit_crate ()
    {
      crate with
      item_names = names;
      type_decls = decls;
      fun_decls;
      declarations = decls';
    }

let normalize (crate : crate) =
  (* Never let a source declaration masquerade as a generated primitive. *)
  Meta.AnyDeclIdHashMap.iter
    (fun _ -> function
      | PeIdent ("aeneas_slice_model", _) :: _ ->
          [%craise_opt_span] None "Reserved slice model namespace"
      | _ -> ())
    crate.item_names;
  let crate = normalize_monomorphized_tuples crate in
  let crate = restore crate in
  lower_scalar_array_ops crate
