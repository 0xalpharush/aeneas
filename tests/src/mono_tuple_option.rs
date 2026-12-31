//@ [!lean] skip
//@ [lean] aeneas-args=-mono-slice-iterators
//@ charon-args=--monomorphize --start-from-pub
//@ charon-args=--lift-associated-types * --treat-box-as-builtin --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses --remove-adt-clauses --unbind-item-vars --deallocate-all-locals
#![feature(register_tool)]
#![register_tool(verify)]

pub fn maybe_pair(x: u8, y: u16, keep: bool) -> Option<(u8, u16)> {
    if keep {
        Some((x, y))
    } else {
        None
    }
}

#[verify::test]
pub fn guard() {
    match maybe_pair(3, 1024, true) {
        Some((x, y)) => {
            assert!(x == 3);
            assert!(y == 1024);
        }
        None => panic!(),
    }
    if let Some(_) = maybe_pair(3, 1024, false) {
        panic!();
    }
}

#[cfg(test)]
#[test]
fn native() {
    guard()
}
