#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// Verbatim expressions from ScratchSlotPool::new/try_acquire/release_slot.
// Atomic operations and the loop over bitmap words remain in the full pool.
pub fn bitmap_word_count(capacity: usize) -> usize {
    capacity.div_ceil(64)
}

pub fn bitmap_index(
    capacity: usize,
    n_words: usize,
    start_word: usize,
    offset: usize,
    current: u64,
) -> Option<usize> {
            let word_idx = (start_word + offset) % n_words;
            let valid_bits = (capacity - word_idx * 64).min(64);
            let valid_mask = if valid_bits == 64 {
                u64::MAX
            } else {
                (1_u64 << valid_bits) - 1
            };

                let free = (!current) & valid_mask;
                if free == 0 {
                    return None;
                }
                let bit = free.trailing_zeros() as usize;
                let mask = 1_u64 << bit;
                let slot_idx = word_idx * 64 + bit;
    let _ = mask;
    Some(slot_idx)
}

pub fn bitmap_release_index(slot_idx: usize) -> (usize, u64) {
        let word_idx = slot_idx / 64;
        let bit = slot_idx % 64;
        let mask = !(1_u64 << bit);

    (word_idx, mask)
}

fn main() {
    let mut report = report::Report::new();
    let n_words = bitmap_word_count(65);
    assert!(n_words == 2);
    for (start, offset, current, expected) in [
        (0, 0, u64::MAX - (1 << 63), Some(63)),
        (0, 1, 0, Some(64)),
        (1, 0, 1, None),
        (1, 1, u64::MAX, None),
        (1, 1, 0, Some(0)),
    ] {
        let index = bitmap_index(65, n_words, start, offset, current);
        assert!(index == expected);
        if let Some(slot) = index {
            let (word, mask) = bitmap_release_index(slot);
            assert!(word * 64 + (!mask).trailing_zeros() as usize == slot);
            report.word(slot as u64);
            report.word(word as u64);
            report.word(mask);
        }
    }
    report.flush();
}
