//@ [!lean] skip
//@ [lean] known-failure

fn invoke(f: fn(u32) -> u32, n: u32) -> u32 {
    f(n)
}

pub fn count(n: u32) -> u32 {
    if n == 0 {
        11
    } else {
        invoke(count, n - 1) + 2
    }
}
