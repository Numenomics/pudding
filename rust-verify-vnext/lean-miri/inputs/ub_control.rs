#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

#[inline(never)]
pub unsafe fn load(p: *const u8) -> u8 {
    // Deliberate UB when called with the null pointer in main.
    unsafe { *p }
}

fn main() {
    let mut report = report::Report::new();
    let result = unsafe { load(core::ptr::null()) };
    report.word(u64::from(result));
    report.flush();
}
