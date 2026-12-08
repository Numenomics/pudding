#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

use std::cell::UnsafeCell;
use std::fmt;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

// numenomics-gpu/src/vnext_soa.rs: scratch pool and guard.
/// Telemetry snapshot from [`ScratchSlotPool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScratchPoolStats {
    /// Total number of pre-allocated slots in the pool.
    pub capacity: usize,
    /// Number of pre-allocated slots currently checked out.
    pub in_flight: usize,
    /// Peak concurrent pre-allocated slots checked out simultaneously.
    pub peak_in_flight: usize,
    /// Cumulative successful lock-free checkouts from the pre-allocated pool.
    pub total_checkouts: usize,
    /// Number of times all pre-allocated slots were busy (overflow or `try_acquire` miss).
    pub exhaustions: usize,
}

/// Lock-free pre-allocated scratch slot pool using an atomic availability bitmap.
///
/// Unlike v0.2's `Mutex<VulkanCascadeScratch>` (which blocked all concurrent threads across
/// `device.poll(wait)`), [`ScratchSlotPool`] performs a wait-free/lock-free atomic bit-claim
/// (`fetch_or` with `Acquire` ordering) and immediately hands out an exclusive
/// [`ScratchSlotGuard`] — holding **zero locks** during GPU staging, command submission,
/// polling, or readback. Dropping the guard atomically clears the bit (`Release` ordering).
pub struct ScratchSlotPool<T> {
    capacity: usize,
    slots: Box<[UnsafeCell<T>]>,
    bitmap: Box<[AtomicU64]>,
    cursor: AtomicUsize,
    in_flight: AtomicUsize,
    peak_in_flight: AtomicUsize,
    total_checkouts: AtomicUsize,
    exhaustions: AtomicUsize,
}

// SAFETY: `ScratchSlotPool<T>` only grants `&mut T` access to a slot after atomically
// transitioning its bitmap bit from `0 -> 1` with `Acquire` ordering, and restores the bit
// `1 -> 0` with `Release` ordering when the guard drops. Therefore, at most one thread can
// ever access a given `T` at any instant, so sharing `&ScratchSlotPool<T>` across threads
// is sound whenever `T: Send`.
unsafe impl<T: Send> Sync for ScratchSlotPool<T> {}
// SAFETY: Owning a `ScratchSlotPool<T>` can be moved across threads whenever `T: Send`.
unsafe impl<T: Send> Send for ScratchSlotPool<T> {}

impl<T> fmt::Debug for ScratchSlotPool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = self.stats();
        f.debug_struct("ScratchSlotPool")
            .field("capacity", &s.capacity)
            .field("in_flight", &s.in_flight)
            .field("peak_in_flight", &s.peak_in_flight)
            .field("total_checkouts", &s.total_checkouts)
            .field("exhaustions", &s.exhaustions)
            .finish()
    }
}

impl<T> ScratchSlotPool<T> {
    /// Pre-allocate `capacity` scratch slots using `init(slot_index)`.
    ///
    /// # Panics
    /// Panics if `capacity == 0`.
    #[must_use]
    pub fn new(capacity: usize, mut init: impl FnMut(usize) -> T) -> Self {
        assert!(capacity > 0, "ScratchSlotPool capacity must be >= 1");
        let slots: Vec<UnsafeCell<T>> = (0..capacity).map(|i| UnsafeCell::new(init(i))).collect();
        let n_words = capacity.div_ceil(64);
        let bitmap: Vec<AtomicU64> = (0..n_words).map(|_| AtomicU64::new(0)).collect();
        Self {
            capacity,
            slots: slots.into_boxed_slice(),
            bitmap: bitmap.into_boxed_slice(),
            cursor: AtomicUsize::new(0),
            in_flight: AtomicUsize::new(0),
            peak_in_flight: AtomicUsize::new(0),
            total_checkouts: AtomicUsize::new(0),
            exhaustions: AtomicUsize::new(0),
        }
    }

    /// Pre-allocated slot capacity.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// Snapshot current lock-free telemetry counters.
    #[must_use]
    pub fn stats(&self) -> ScratchPoolStats {
        ScratchPoolStats {
            capacity: self.capacity,
            in_flight: self.in_flight.load(Ordering::Relaxed),
            peak_in_flight: self.peak_in_flight.load(Ordering::Relaxed),
            total_checkouts: self.total_checkouts.load(Ordering::Relaxed),
            exhaustions: self.exhaustions.load(Ordering::Relaxed),
        }
    }

    /// Lock-free non-blocking checkout of an idle pre-allocated slot.
    ///
    /// Returns `None` if every pre-allocated slot is currently in flight.
    #[must_use]
    pub fn try_acquire(&self) -> Option<ScratchSlotGuard<'_, T>> {
        let n_words = self.bitmap.len();
        let start_word = self.cursor.fetch_add(1, Ordering::Relaxed) % n_words;

        for offset in 0..n_words {
            let word_idx = (start_word + offset) % n_words;
            let valid_bits = (self.capacity - word_idx * 64).min(64);
            let valid_mask = if valid_bits == 64 {
                u64::MAX
            } else {
                (1_u64 << valid_bits) - 1
            };

            let word = &self.bitmap[word_idx];
            loop {
                let current = word.load(Ordering::Relaxed);
                let free = (!current) & valid_mask;
                if free == 0 {
                    break;
                }
                let bit = free.trailing_zeros() as usize;
                let mask = 1_u64 << bit;
                let prev = word.fetch_or(mask, Ordering::Acquire);
                if (prev & mask) == 0 {
                    let slot_idx = word_idx * 64 + bit;
                    let now = self.in_flight.fetch_add(1, Ordering::Relaxed) + 1;
                    self.peak_in_flight.fetch_max(now, Ordering::Relaxed);
                    self.total_checkouts.fetch_add(1, Ordering::Relaxed);
                    return Some(ScratchSlotGuard {
                        pool: self,
                        inner: SlotOwnership::Pooled(slot_idx),
                    });
                }
            }
        }

        self.exhaustions.fetch_add(1, Ordering::Relaxed);
        None
    }

    /// Acquire a pre-allocated slot lock-free, or construct an ephemeral overflow slot via
    /// `fallback` if all pre-allocated slots are busy (guaranteeing zero blocking/deadlocks).
    #[must_use]
    pub fn acquire_or_overflow(&self, fallback: impl FnOnce() -> T) -> ScratchSlotGuard<'_, T> {
        if let Some(guard) = self.try_acquire() {
            guard
        } else {
            ScratchSlotGuard {
                pool: self,
                inner: SlotOwnership::Overflow(Box::new(fallback())),
            }
        }
    }

    fn release_slot(&self, slot_idx: usize) {
        let word_idx = slot_idx / 64;
        let bit = slot_idx % 64;
        let mask = !(1_u64 << bit);
        self.in_flight.fetch_sub(1, Ordering::Relaxed);
        self.bitmap[word_idx].fetch_and(mask, Ordering::Release);
    }
}

enum SlotOwnership<T> {
    Pooled(usize),
    Overflow(Box<T>),
}

/// Exclusive RAII guard for a slot checked out from [`ScratchSlotPool`].
///
/// Holds no lock; dropping releases the slot's atomic bitmap bit with `Release` ordering.
pub struct ScratchSlotGuard<'a, T> {
    pool: &'a ScratchSlotPool<T>,
    inner: SlotOwnership<T>,
}

impl<T: fmt::Debug> fmt::Debug for ScratchSlotGuard<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScratchSlotGuard")
            .field("is_pooled", &self.is_pooled())
            .field("slot_index", &self.slot_index())
            .field("value", &**self)
            .finish()
    }
}

impl<T> ScratchSlotGuard<'_, T> {
    /// Returns `true` if this guard owns a pre-allocated pooled slot (vs. an overflow slot).
    #[must_use]
    pub const fn is_pooled(&self) -> bool {
        matches!(self.inner, SlotOwnership::Pooled(_))
    }

    /// Returns the pre-allocated slot index, or `None` for an overflow slot.
    #[must_use]
    pub const fn slot_index(&self) -> Option<usize> {
        match self.inner {
            SlotOwnership::Pooled(idx) => Some(idx),
            SlotOwnership::Overflow(_) => None,
        }
    }
}

impl<T> Deref for ScratchSlotGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        match &self.inner {
            SlotOwnership::Pooled(idx) => {
                // SAFETY: `ScratchSlotPool::try_acquire` atomically claimed bit `idx` with
                // `Acquire` ordering, ensuring exclusive access until `Drop` releases it.
                unsafe { &*self.pool.slots[*idx].get() }
            }
            SlotOwnership::Overflow(b) => b,
        }
    }
}

impl<T> DerefMut for ScratchSlotGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match &mut self.inner {
            SlotOwnership::Pooled(idx) => {
                // SAFETY: `ScratchSlotPool::try_acquire` atomically claimed bit `idx` with
                // `Acquire` ordering, and `&mut self` guarantees no other reference exists.
                unsafe { &mut *self.pool.slots[*idx].get() }
            }
            SlotOwnership::Overflow(b) => b,
        }
    }
}

impl<T> Drop for ScratchSlotGuard<'_, T> {
    fn drop(&mut self) {
        if let SlotOwnership::Pooled(idx) = self.inner {
            self.pool.release_slot(idx);
        }
    }
}

// Monomorphic roots retain reachable generic instances in these exports.
pub fn checkout(pool: &ScratchSlotPool<u64>) -> Option<ScratchSlotGuard<'_, u64>> {
    pool.try_acquire()
}

pub fn read_guard<'a>(guard: &'a ScratchSlotGuard<'_, u64>) -> &'a u64 {
    guard.deref()
}

pub fn write_guard<'a>(guard: &'a mut ScratchSlotGuard<'_, u64>) -> &'a mut u64 {
    guard.deref_mut()
}

pub fn release(guard: ScratchSlotGuard<'_, u64>) {
    drop(guard);
}

#[cfg(not(any(threaded, alias_ub)))]
fn main() {
    let mut report = report::Report::new();
    let pool = ScratchSlotPool::new(65, |i| i as u64);
    let mut guards = Vec::new();
    for _ in 0..pool.capacity() {
        let mut guard = checkout(&pool).expect("free slot");
        assert!(guard.is_pooled());
        assert!(*read_guard(&guard) == guard.slot_index().unwrap() as u64);
        *write_guard(&mut guard) += 1024;
        guards.push(guard);
    }
    assert!(checkout(&pool).is_none());
    let mut overflow = pool.acquire_or_overflow(|| 4096);
    assert!(!overflow.is_pooled());
    *write_guard(&mut overflow) += 1;
    report.word(*read_guard(&overflow));
    release(overflow);

    let guard = guards.swap_remove(1);
    let slot = guard.slot_index().unwrap();
    release(guard);
    let again = checkout(&pool).expect("released slot");
    assert!(again.slot_index() == Some(slot));
    assert!(*read_guard(&again) == slot as u64 + 1024);
    report.word(slot as u64);
    report.word(*read_guard(&again));
    release(again);
    drop(guards);

    let stats = pool.stats();
    assert!(stats.capacity == 65);
    assert!(stats.in_flight == 0);
    assert!(stats.peak_in_flight == 65);
    assert!(stats.total_checkouts == 66);
    assert!(stats.exhaustions == 2);
    report.word(stats.peak_in_flight as u64);
    report.word(stats.total_checkouts as u64);
    report.word(stats.exhaustions as u64);
    report.flush();
}

#[cfg(threaded)]
fn work(pool: &ScratchSlotPool<u64>) {
    for _ in 0..5 {
        loop {
            if let Some(mut slot) = checkout(pool) {
                let previous = *read_guard(&slot);
                std::thread::yield_now();
                *write_guard(&mut slot) = previous + 1;
                break;
            }
            std::thread::yield_now();
        }
    }
}

#[cfg(threaded)]
fn main() {
    let mut report = report::Report::new();
    use std::{sync::Arc, thread};
    let pool = Arc::new(ScratchSlotPool::new(1, |_| 0));
    let other = Arc::clone(&pool);
    let worker = thread::spawn(move || work(&other));
    work(&pool);
    worker.join().unwrap();
    let guard = checkout(&pool).expect("released slot");
    let value = *read_guard(&guard);
    assert!(value == 10);
    report.word(value);
    report.flush();
}

// Negative control (`--cfg alias_ub`): simulate a pool defect that hands out
// one slot twice. Two live `&mut u64` to the same `UnsafeCell` slot are then
// used in interleaved order, which Tree Borrows must reject.
#[cfg(alias_ub)]
fn main() {
    let mut report = report::Report::new();
    let pool = ScratchSlotPool::new(1, |_| 0);
    let mut first = checkout(&pool).expect("free slot");
    let mut forged = ScratchSlotGuard { pool: &pool, inner: SlotOwnership::Pooled(0) };
    let a = write_guard(&mut first);
    let b = write_guard(&mut forged);
    *a += 1;
    *b += 1;
    *a += 1;
    report.word(*a);
    std::mem::forget(forged);
    release(first);
    report.flush();
}
