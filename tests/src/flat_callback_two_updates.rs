//@ [!lean] skip
//@ [lean] known-failure
//@ [lean] no-check-output
pub fn invoke(f: fn(&mut u32, &mut u32), a: &mut u32, b: &mut u32) {
    f(a, b);
}
