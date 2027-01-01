//@ [!lean] skip
//@ [lean] known-failure

fn invoke(f: fn(u32) -> u32, n: u32) -> u32 {
    f(n)
}

pub fn even(n: u32) -> u32 {
    if n == 0 {
        1
    } else {
        invoke(odd, n - 1)
    }
}
pub fn odd(n: u32) -> u32 {
    if n == 0 {
        0
    } else {
        even(n - 1)
    }
}
