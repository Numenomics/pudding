#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// Expressions transplanted from SoaParticleBuffer::new. Alignment is nonzero
// in the original call site. The intermediate Option replaces its GpuError.
pub fn stride(n_particles: usize, warp_align: usize) -> Option<usize> {
    n_particles
            .checked_add(warp_align - 1)
            .map(|x| (x / warp_align) * warp_align)
}

pub fn backing_len(dim: usize, stride: usize) -> Option<usize> {
    dim.checked_mul(stride)
}

// Exact index expression, with the original receiver field made a parameter.
pub const fn index(stride: usize, coord: usize, particle: usize) -> usize {
    coord * stride + particle
}

fn main() {
    let mut report = report::Report::new();
    for (n, align, want) in [(1, 32, 32), (32, 32, 32), (33, 32, 64), (25, 24, 48), (9, 1, 9)] {
        let Some(actual) = stride(n, align) else { panic!("unexpected stride overflow") };
        assert!(actual == want);
        let Some(len) = backing_len(3, actual) else { panic!("unexpected length overflow") };
        assert!(len == 3 * want);
        let flat_index = index(actual, 2, n - 1);
        assert!(flat_index == 2 * want + n - 1);
        assert!(flat_index < len);
        report.word(actual as u64);
        report.word(len as u64);
        report.word(flat_index as u64);
    }
    assert!(stride(usize::MAX, 32).is_none());
    assert!(backing_len(usize::MAX, 2).is_none());
    report.flush();
}
