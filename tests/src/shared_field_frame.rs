//@ [!lean] skip
// Copies share two independent referents; ending one sibling must not update the other.
#![feature(register_tool)]
#![register_tool(verify)]
#[derive(Copy, Clone)]
pub enum Maybe<T> {
    No,
    Yes(T),
}
#[inline(never)]
pub fn apply(p: Maybe<(&u32, &u32)>, dst: &mut u32) {
    match p {
        Maybe::Yes((x, y)) => *dst += *x + *y,
        Maybe::No => (),
    }
}
pub fn choose(p: Maybe<(&u32, &u32)>, dst: &mut u32, left: bool) {
    apply(p, dst);
    if left {
        apply(p, dst);
        return;
    }
    match p {
        Maybe::Yes((_, y)) => *dst += *y,
        Maybe::No => (),
    }
}
#[verify::test]
pub fn guard() {
    let a = 2;
    let b = 3;
    let mut n = 1;
    choose(Maybe::Yes((&a, &b)), &mut n, false);
    assert!(n == 9);
    choose(Maybe::Yes((&a, &b)), &mut n, true);
    assert!(n == 19);
    choose(Maybe::No, &mut n, true);
    assert!(n == 19);
    // Both shared references may also designate the same value.
    choose(Maybe::Yes((&a, &a)), &mut n, true);
    assert!(n == 27);
}
#[cfg(test)]
#[test]
fn native() {
    guard()
}
