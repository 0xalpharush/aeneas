//@ [!lean] skip
//@ [lean] known-failure
#![allow(unpredictable_function_pointer_comparisons)]

// Two functions can compute the same value without having the same address.
pub fn same_address(f: fn() -> u32, g: fn() -> u32) -> bool {
    f == g
}
