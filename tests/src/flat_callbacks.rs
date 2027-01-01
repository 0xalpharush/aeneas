//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]

fn left(state: &mut [u32; 2]) {
    *state = [2, 5]
}
fn right(state: &mut [u32; 2]) {
    *state = [7, 11]
}
fn select(b: bool) -> fn(&mut [u32; 2]) {
    if b {
        left
    } else {
        right
    }
}
fn invoke<const N: usize>(f: fn(&mut [u32; N]), s: &mut [u32; N]) {
    f(s);
}
fn transfer(src: &[u32; 2], dst: &mut [u32; 2]) {
    *dst = *src;
}
fn copy_with(f: fn(&[u32; 2], &mut [u32; 2]), a: &[u32; 2], b: &mut [u32; 2]) {
    f(a, b)
}
fn run(b: bool) -> [u32; 2] {
    let mut src = [0, 0];
    let mut dst = [0, 0];
    invoke(select(b), &mut src);
    copy_with(transfer, &src, &mut dst);
    dst
}
fn by_value(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}
fn identity(x: u32) -> u32 {
    x
}
fn update(s: &mut u32, add: u32) -> u32 {
    assert!(add != 0);
    let old = *s;
    *s = old.wrapping_add(add);
    old
}
fn through(f: fn(&mut u32, u32) -> u32, s: &mut u32, add: u32) -> u32 {
    f(s, add)
}
pub fn checked(add: u32) -> (u32, u32) {
    let mut state = 9;
    let old = through(update, &mut state, add);
    (old, state)
}
// The recursive call stays direct. Both taking a pointer to a different
// function here and passing this function as a callback elsewhere are valid.
fn sum(n: u32) -> u32 {
    if n == 0 {
        2
    } else {
        by_value(identity, n) + sum(n - 1)
    }
}
#[verify::test]
pub fn check() {
    assert!(by_value(sum, 3) == 8);
    assert!(by_value(identity, 23) == 23);
    let (old, state) = checked(4);
    assert!(old == 9 && state == 13);
    let a = run(true);
    let b = run(false);
    assert!(a[0] == 2 && a[1] == 5);
    assert!(b[0] == 7 && b[1] == 11);
}
#[test]
fn native() {
    check()
}

#[test]
#[should_panic]
fn propagates_failure() {
    let _ = checked(0);
}
