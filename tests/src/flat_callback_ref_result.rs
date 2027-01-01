//@ [!lean] skip
//@ [lean] known-failure
//@ [lean] no-check-output
pub fn invoke(f: fn(&mut u32) -> &mut u32, x: &mut u32) {
    *f(x) = 7;
}
