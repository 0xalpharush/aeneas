//@ [!lean] skip
//@ [lean] known-failure
//@ [lean] no-check-output
// This argument's lifetime is fixed by the record, not by each callback call.
pub struct Slot<'a> {
    pub callback: fn(&'a mut u32),
}
