//@ [!lean] skip
//@ [lean] aeneas-args=-mono-slice-iterators
//@ charon-args=--monomorphize --start-from-pub
//@ charon-args=--lift-associated-types * --treat-box-as-builtin --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses --remove-adt-clauses --unbind-item-vars --deallocate-all-locals
#![feature(register_tool)]
#![register_tool(verify)]

pub fn edit(dst: &mut [u8], src: &[u8], stop: bool) {
    for (place, &n) in dst.iter_mut().zip(src.iter()) {
        if stop && n == 0 {
            break;
        }
        *place = place.wrapping_add(n);
    }
}

// Different scalar types: the two yield components need not have the same type.
pub fn widen(dst: &mut [u16], src: &[u8]) {
    for (place, &n) in dst.iter_mut().zip(src.iter()) {
        *place = place.wrapping_add(n as u16);
    }
}

#[verify::test]
pub fn guard() {
    let mut a = [255, 2, 7];
    edit(&mut a, &[2, 3], false);
    assert!(a[0] == 1 && a[1] == 5 && a[2] == 7);
    edit(&mut a, &[4, 0, 6, 9], true);
    assert!(a[0] == 5 && a[1] == 5 && a[2] == 7);
    edit(&mut a, &[], false);
    edit(&mut a, &[0, 99], true);
    assert!(a[0] == 5 && a[1] == 5 && a[2] == 7);
    let mut empty: [u8; 0] = [];
    edit(&mut empty, &[9], false);
    let mut b = [1000, 2000];
    widen(&mut b, &[2, 4, 99]);
    assert!(b[0] == 1002 && b[1] == 2004);
    widen(&mut b, &[3, 7]);
    assert!(b[0] == 1005 && b[1] == 2011);
}

#[cfg(test)]
#[test]
fn native() {
    guard()
}
