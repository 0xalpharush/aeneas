//@ [!lean] skip
//@ [lean] known-failure
//@ [lean] no-check-output
// Reject this signature even if the pointer is only forwarded, not called.
pub fn pass(f: fn(&mut u32) -> &mut u32) -> fn(&mut u32) -> &mut u32 {
    f
}
