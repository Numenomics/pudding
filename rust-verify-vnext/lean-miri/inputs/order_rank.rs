#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// numenomics-sbi/src/calibration.rs: two statements from the constructor.
pub fn order_rank(n: usize, alpha: f64) -> usize {
        let rank_f = ((n + 1) as f64) * (1.0 - alpha);
        let order_rank = rank_f.ceil() as usize;
    order_rank
}

fn main() {
    let mut report = report::Report::new();
    for (n, alpha, expected) in [(3, 0.25, 3), (10, 0.01, 11), (99, 0.125, 88), (9, 0.999, 1)] {
        let rank = order_rank(n, alpha);
        assert!(rank == expected);
        report.word(rank as u64);
    }
    report.flush();
}
