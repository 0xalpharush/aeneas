//@ [!lean] skip
//! The same shared reference to a shared reference stays live across a loop.
#![feature(register_tool)]
#![register_tool(verify)]

pub fn read_after_loop(r: &&u8, mut iterations: u32) -> u8 {
    while iterations > 0 {
        iterations -= 1;
    }
    **r
}

#[verify::test]
pub fn check_read_after_loop() {
    assert!(read_after_loop(&&17, 0) == 17);
    assert!(read_after_loop(&&29, 3) == 29);
}

#[cfg(test)]
#[test]
fn native_guard() {
    check_read_after_loop();
}
