//@ [!lean] skip
//@ [lean] aeneas-args=-mono-slice-iterators
//@ charon-args=--monomorphize --start-from-pub
//@ charon-args=--lift-associated-types * --treat-box-as-builtin --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses --remove-adt-clauses --unbind-item-vars --deallocate-all-locals
//@ [lean] known-failure
//@ [lean] no-check-output

// This adapter needs two independent writebacks, not the mixed-slice model.
pub fn both(a: &mut [u8], b: &mut [u8]) {
    for (x, y) in a.iter_mut().zip(b.iter_mut()) {
        *x = *y;
    }
}
