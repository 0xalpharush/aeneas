//@ [!lean] skip
// Crossing the branch must not detach the inner slice from its original loan.
#![feature(register_tool)]
#![register_tool(verify)]
#[inline(never)]
pub fn read(x: &[&[u8]]) -> u8 {
    x[0][0]
}
pub fn choose(parts: &[&[u8]], flag: bool) -> u8 {
    if flag {
        return 3;
    }
    read(parts)
}
#[verify::test]
pub fn guard() {
    let a = [19u8, 23];
    let parts: [&[u8]; 1] = [&a];
    assert!(choose(&parts, true) == 3);
    assert!(choose(&parts, false) == 19);
}
#[cfg(test)]
#[test]
fn native() {
    guard()
}
