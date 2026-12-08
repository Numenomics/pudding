//! Verus-annotated verification of the 4-ary `IndexedEventHeap` data structure from
//! `numenomics/crates/numenomics-algo/src/cascade_pdmp.rs` (lines 382–551).
//!
//! Model of IEEE-754 `f64::total_cmp` ordering:
//!   Verus does not include an SMT theory of IEEE-754 `f64::total_cmp`. Each entry's timestamp
//!   `time: f64` is therefore modeled faithfully as its order-preserving unsigned key
//!   `time_key: u64`, via the exact bijection between IEEE-754 bit patterns and `u64` total order:
//!     `key(x) = if (x.to_bits() >> 63) != 0 { !x.to_bits() } else { x.to_bits() ^ (1u64 << 63) }`.
//!   Under this bijection, `a.time.total_cmp(&b.time) == key(a.time).cmp(&key(b.time))` for every
//!   pair of `f64` values (including `-0.0 < +0.0`, infinities, and NaN payloads), so the pair
//!   `(time_key, coord)` under lexicographic `<` is a strict total order matching `heap_entry_less`
//!   verbatim, and `entry.time_key <= t_now_key` matches `entry.time <= t_now` on finite values.
//!
//! Proved (zero `assume`, zero `admit`, zero `external_body`):
//!   * `IndexedEventHeap::well_formed` holds after `new`, and is preserved by `upsert`, `remove`,
//!     and `pop`:
//!       - `pos.len() <= MAX_DIM < NOT_IN_HEAP` (so `(idx << 2) + 4` never overflows `usize` on
//!         32-bit or 64-bit targets, and every heap index fits in `u32`),
//!       - `entries.len() <= pos.len()`,
//!       - exact bijection between `entries[i].coord` and `pos[c]` (which implies pairwise distinct
//!         coordinates and zero stale entries),
//!       - 4-ary min-heap invariant: for every `0 < i < entries.len()`,
//!         `entry_le(entries[(i - 1) / 4], entries[i])`.
//!   * `sift_up` and `sift_down` restore full `well_formed` from a single displaced hole and
//!     preserve the exact active entry map for all coordinates.
//!   * `upsert(coord, time_key, kind)` updates `coord |-> Some(HeapEntry { time_key, coord, kind })`
//!     without disturbing any other coordinate.
//!   * `remove(coord)` removes `coord` (`coord |-> None`) without disturbing any other coordinate.
//!   * `is_pending_hit_zero_at(coord, t_now_key)` is panic-free and matches the exact spec.
//!   * `pop()` returns `None` iff empty; when `Some(top)`, `top` was in the old heap, satisfies
//!     `entry_le(top, e)` for EVERY entry `e` in the old heap (global minimum), and is removed
//!     while all other coordinates remain unchanged.
//!
//! Deviations from `cascade_pdmp.rs:382–551` (control flow and algorithms are otherwise verbatim):
//!   * `time: f64` / `t_now: f64` -> `time_key: u64` / `t_now_key: u64` (exact total-order model).
//!   * `dim < NOT_IN_HEAP as usize` strengthened to `dim <= MAX_DIM` (`0x1FFF_FFFF`) so
//!     `(idx << 2) + 4` is proved overflow-free without assuming 64-bit `usize`.
//!   * `vec![NOT_IN_HEAP; dim]` -> `Vec::with_capacity(dim)` + push loop.
//!   * `self.entries[i] = x` / `self.pos[c] = p` -> `Vec::set` (Verus does not support `&mut` index).
//!   * `(first + 4).min(len)` -> `if first + 4 < len { first + 4 } else { len }`.
//!   * `.expect(...)` -> `.unwrap()` (proved `is_some()` from `well_formed`).
//!   * `#[inline]` / `#[repr(u8)]` / `#[derive(Debug)]` dropped inside `verus!`;
//!     `fn main` sits outside `verus!` as a runtime sanity check.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------------------------
// Types and Constants
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum EventKind {
    Reflection,
    HitZero,
    Unstick,
    Refresh,
}

pub const NOT_IN_HEAP: u32 = u32::MAX;

/// Upper bound on heap dimension so `4 * idx + 5` cannot overflow even on 32-bit `usize`,
/// while remaining strictly below `NOT_IN_HEAP as usize`.
pub const MAX_DIM: usize = 0x1FFF_FFFF;

#[derive(Clone, Copy)]
pub struct HeapEntry {
    pub time_key: u64,
    pub coord: u32,
    pub kind: EventKind,
}

/// Compact 4-ary indexed min-heap with `O(log_4 d)` in-place updates, zero stale entries,
/// and exact `(time_key, coord)` ordering.
pub struct IndexedEventHeap {
    pub entries: Vec<HeapEntry>,
    pub pos: Vec<u32>,
}

// ---------------------------------------------------------------------------------------------
// Specifications
// ---------------------------------------------------------------------------------------------

/// Strict total order on `(time_key, coord)`.
pub open spec fn entry_lt(a: HeapEntry, b: HeapEntry) -> bool {
    a.time_key < b.time_key || (a.time_key == b.time_key && a.coord < b.coord)
}

/// Weak total order on `(time_key, coord)`.
pub open spec fn entry_le(a: HeapEntry, b: HeapEntry) -> bool {
    a.time_key < b.time_key || (a.time_key == b.time_key && a.coord <= b.coord)
}

/// Parent index in a 0-indexed 4-ary heap (`(i - 1) >> 2` for `i > 0`).
pub open spec fn parent_idx(i: int) -> int {
    (i - 1) / 4
}

/// Exact bijection between `entries` and the coordinate position table `pos`.
pub open spec fn bijection_inv(entries: Seq<HeapEntry>, pos: Seq<u32>) -> bool {
    &&& pos.len() <= MAX_DIM
    &&& entries.len() <= pos.len()
    &&& forall|i: int| 0 <= i < entries.len() ==> {
            &&& ((#[trigger] entries[i]).coord as int) < pos.len()
            &&& pos[entries[i].coord as int] == i as u32
        }
    &&& forall|c: int| 0 <= c < pos.len() && (#[trigger] pos[c]) != NOT_IN_HEAP ==> {
            &&& (pos[c] as int) < entries.len()
            &&& entries[pos[c] as int].coord == c as u32
        }
}

/// 4-ary min-heap ordering invariant.
pub open spec fn heap_ordered(entries: Seq<HeapEntry>) -> bool {
    forall|i: int| 0 < i < entries.len() ==>
        entry_le(entries[parent_idx(i)], #[trigger] entries[i])
}

/// Bijection with a single hole at `hole` reserved for `item_coord`.
/// `pos[item_coord]` is unconstrained during the hole-shifting loop and is written on exit.
pub open spec fn bijection_except(
    entries: Seq<HeapEntry>,
    pos: Seq<u32>,
    hole: int,
    item_coord: u32,
) -> bool {
    &&& pos.len() <= MAX_DIM
    &&& 0 <= hole < entries.len() <= pos.len()
    &&& (item_coord as int) < pos.len()
    &&& forall|i: int| 0 <= i < entries.len() && i != hole ==> {
            &&& ((#[trigger] entries[i]).coord as int) < pos.len()
            &&& entries[i].coord != item_coord
            &&& pos[entries[i].coord as int] == i as u32
        }
    &&& forall|c: int| 0 <= c < pos.len() && c != item_coord as int && (#[trigger] pos[c]) != NOT_IN_HEAP ==> {
            &&& (pos[c] as int) < entries.len()
            &&& (pos[c] as int) != hole
            &&& entries[pos[c] as int].coord == c as u32
        }
}

/// 4-ary heap invariant for `sift_up` when `item` is being placed at `hole` or an ancestor.
pub open spec fn heap_except_hole_up(
    entries: Seq<HeapEntry>,
    hole: int,
    item: HeapEntry,
) -> bool {
    forall|i: int| 0 < i < entries.len() ==> {
        &&& (i != hole && parent_idx(i) != hole ==>
                entry_le(entries[parent_idx(i)], #[trigger] entries[i]))
        &&& (parent_idx(i) == hole ==> {
                &&& entry_le(item, #[trigger] entries[i])
                &&& (hole > 0 ==> entry_le(entries[parent_idx(hole)], entries[i]))
            })
    }
}

/// 4-ary heap invariant for `sift_down` when `item` is being placed at `hole` or a descendant.
pub open spec fn heap_except_hole_down(
    entries: Seq<HeapEntry>,
    hole: int,
    item: HeapEntry,
) -> bool {
    &&& (hole > 0 ==> entry_le(entries[parent_idx(hole)], item))
    &&& forall|i: int| 0 < i < entries.len() ==> {
            &&& (i != hole && parent_idx(i) != hole ==>
                    entry_le(entries[parent_idx(i)], #[trigger] entries[i]))
            &&& (hole > 0 && parent_idx(i) == hole ==>
                    entry_le(entries[parent_idx(hole)], #[trigger] entries[i]))
        }
}

/// Active entry associated with coordinate `c` in `(entries, pos)`.
pub open spec fn entry_for_raw(entries: Seq<HeapEntry>, pos: Seq<u32>, c: int) -> Option<HeapEntry> {
    if 0 <= c < pos.len() && pos[c] != NOT_IN_HEAP && (pos[c] as int) < entries.len() {
        Some(entries[pos[c] as int])
    } else {
        None
    }
}

impl IndexedEventHeap {
    /// Complete structural and ordering invariant of `IndexedEventHeap`.
    pub open spec fn well_formed(&self) -> bool {
        &&& self.pos@.len() < NOT_IN_HEAP as usize
        &&& self.pos@.len() <= MAX_DIM
        &&& self.entries@.len() <= self.pos@.len()
        &&& bijection_inv(self.entries@, self.pos@)
        &&& heap_ordered(self.entries@)
    }

    /// Abstract active map lookup: `coord |-> Option<HeapEntry>`.
    pub open spec fn entry_for(&self, c: int) -> Option<HeapEntry> {
        entry_for_raw(self.entries@, self.pos@, c)
    }
}

// ---------------------------------------------------------------------------------------------
// Proof Lemmas
// ---------------------------------------------------------------------------------------------

/// Bit-shift equivalence for `(idx - 1) >> 2 == (idx - 1) / 4`.
proof fn lemma_shr2_eq_div4(x: usize)
    ensures
        (x >> 2usize) as int == (x as int) / 4,
{
    let x64: u64 = x as u64;
    assert((x64 >> 2u64) == x64 / 4u64) by (bit_vector);
}

/// Bit-shift equivalence and overflow bound for `idx << 2 == 4 * idx`.
proof fn lemma_shl2_eq_mul4(x: usize)
    requires
        x <= MAX_DIM,
    ensures
        (x as int) * 4 + 5 <= u32::MAX as int,
        (x << 2usize) as int == (x as int) * 4,
{
    let x32: u32 = x as u32;
    assert(x32 <= 0x1FFF_FFFFu32 ==> (x32 << 2u32) == x32 * 4u32) by (bit_vector);
    let x64: u64 = x as u64;
    assert(x64 <= 0x1FFF_FFFFu64 ==> (x64 << 2u64) == x64 * 4u64) by (bit_vector);
}

/// In any 4-ary min-heap, `entries[0]` is a global minimum over all entries.
proof fn lemma_heap_root_is_min(entries: Seq<HeapEntry>, i: int)
    requires
        heap_ordered(entries),
        0 <= i < entries.len(),
    ensures
        entry_le(entries[0], entries[i]),
    decreases i,
{
    if i > 0 {
        let p = parent_idx(i);
        assert(0 <= p < i);
        lemma_heap_root_is_min(entries, p);
        assert(entry_le(entries[p], entries[i]));
    }
}

/// Pigeonhole principle: if `pos[coord] == NOT_IN_HEAP` in a valid bijection,
/// then `entries.len() < pos.len()`, so pushing one new entry preserves `entries.len() <= pos.len()`.
proof fn lemma_not_in_heap_implies_room(entries: Seq<HeapEntry>, pos: Seq<u32>, coord: int)
    requires
        bijection_inv(entries, pos),
        0 <= coord < pos.len(),
        pos[coord] == NOT_IN_HEAP,
    ensures
        entries.len() < pos.len(),
{
    broadcast use Seq::to_set_ensures;
    let coords = entries.map_values(|e: HeapEntry| e.coord as int);
    assert(coords.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < coords.len() && 0 <= j < coords.len() && i != j
            implies coords[i] != coords[j] by
        {
            if coords[i] == coords[j] {
                assert(pos[entries[i].coord as int] == i as u32);
                assert(pos[entries[j].coord as int] == j as u32);
            }
        }
    }
    coords.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, pos.len() as int);
    vstd::set_lib::lemma_int_range(0, pos.len() as int);
    let avail = range.remove(coord);
    assert(coords.to_set().subset_of(avail)) by {
        assert forall|x: int| #[trigger] coords.to_set().contains(x) implies avail.contains(x) by {
            assert(coords.contains(x));
            let i = choose|i: int| 0 <= i < coords.len() && coords[i] == x;
            assert(pos[entries[i].coord as int] == i as u32);
            assert(entries[i].coord as int != coord);
        }
    }
    vstd::set_lib::lemma_len_subset(coords.to_set(), avail);
}

/// Shared hole-shift step for both `sift_up` (moving `parent` into `hole`) and `sift_down`
/// (moving `best` into `hole`): preserves `bijection_except` and every `c != item_coord`'s
/// active entry mapping.
proof fn lemma_move_into_hole_bijection(
    entries: Seq<HeapEntry>,
    pos: Seq<u32>,
    hole: int,
    src: int,
    item_coord: u32,
)
    requires
        bijection_except(entries, pos, hole, item_coord),
        0 <= src < entries.len(),
        src != hole,
    ensures
        ({
            let moved = entries[src];
            let entries2 = entries.update(hole, moved);
            let pos2 = pos.update(moved.coord as int, hole as u32);
            &&& (moved.coord as int) < pos.len()
            &&& moved.coord != item_coord
            &&& bijection_except(entries2, pos2, src, item_coord)
            &&& forall|c: int| 0 <= c < pos.len() && c != item_coord as int ==>
                    entry_for_raw(entries2, pos2, c) == entry_for_raw(entries, pos, c)
        }),
{
    let moved = entries[src];
    let entries2 = entries.update(hole, moved);
    let pos2 = pos.update(moved.coord as int, hole as u32);
    assert((moved.coord as int) < pos.len());
    assert(moved.coord != item_coord);
    assert(pos[moved.coord as int] == src as u32);

    assert forall|i: int| 0 <= i < entries2.len() && i != src implies {
        &&& (entries2[i].coord as int) < pos2.len()
        &&& entries2[i].coord != item_coord
        &&& #[trigger] pos2[entries2[i].coord as int] == i as u32
    } by {
        if i == hole {
            assert(entries2[i] == moved);
            assert(pos2[moved.coord as int] == hole as u32);
        } else {
            assert(entries2[i] == entries[i]);
            assert(pos[entries[i].coord as int] == i as u32);
            assert(entries[i].coord != moved.coord);
        }
    }

    assert forall|c: int|
        0 <= c < pos2.len() && c != item_coord as int && pos2[c] != NOT_IN_HEAP
        implies {
            &&& (pos2[c] as int) < entries2.len()
            &&& (pos2[c] as int) != src
            &&& (#[trigger] entries2[pos2[c] as int]).coord == c as u32
        } by
    {
        if c == moved.coord as int {
            assert(pos2[c] == hole as u32);
            assert(entries2[hole] == moved);
        } else {
            assert(pos2[c] == pos[c]);
            assert(entries[pos[c] as int].coord == c as u32);
            assert(pos[c] as int != src);
            assert(pos[c] as int != hole);
            assert(entries2[pos2[c] as int] == entries[pos[c] as int]);
        }
    }

    assert forall|c: int| 0 <= c < pos.len() && c != item_coord as int implies
        entry_for_raw(entries2, pos2, c) == entry_for_raw(entries, pos, c) by
    {
        if c == moved.coord as int {
            assert(pos[c] == src as u32);
            assert(pos2[c] == hole as u32);
            assert(entries2[hole] == entries[src]);
        } else {
            assert(pos2[c] == pos[c]);
            if pos[c] != NOT_IN_HEAP {
                assert(pos[c] as int != hole);
                assert(entries2[pos[c] as int] == entries[pos[c] as int]);
            }
        }
    }
}

/// Closing the hole by writing `item` at `hole` and `hole as u32` at `pos[item.coord]`
/// establishes full `bijection_inv` and maps `item.coord |-> Some(item)` without changing
/// any other coordinate.
proof fn lemma_fill_hole_bijection(
    entries: Seq<HeapEntry>,
    pos: Seq<u32>,
    hole: int,
    item: HeapEntry,
)
    requires
        bijection_except(entries, pos, hole, item.coord),
    ensures
        ({
            let entries2 = entries.update(hole, item);
            let pos2 = pos.update(item.coord as int, hole as u32);
            &&& bijection_inv(entries2, pos2)
            &&& entry_for_raw(entries2, pos2, item.coord as int) == Some(item)
            &&& forall|c: int| 0 <= c < pos.len() && c != item.coord as int ==>
                    entry_for_raw(entries2, pos2, c) == entry_for_raw(entries, pos, c)
        }),
{
    let entries2 = entries.update(hole, item);
    let pos2 = pos.update(item.coord as int, hole as u32);

    assert forall|i: int| 0 <= i < entries2.len() implies {
        &&& (entries2[i].coord as int) < pos2.len()
        &&& #[trigger] pos2[entries2[i].coord as int] == i as u32
    } by {
        if i == hole {
            assert(entries2[i] == item);
            assert(pos2[item.coord as int] == hole as u32);
        } else {
            assert(entries2[i] == entries[i]);
            assert(entries[i].coord != item.coord);
            assert(pos2[entries[i].coord as int] == pos[entries[i].coord as int]);
        }
    }

    assert forall|c: int| 0 <= c < pos2.len() && pos2[c] != NOT_IN_HEAP implies {
        &&& (pos2[c] as int) < entries2.len()
        &&& (#[trigger] entries2[pos2[c] as int]).coord == c as u32
    } by {
        if c == item.coord as int {
            assert(pos2[c] == hole as u32);
            assert(entries2[hole] == item);
        } else {
            assert(pos2[c] == pos[c]);
            assert(pos[c] as int != hole);
            assert(entries2[pos2[c] as int] == entries[pos[c] as int]);
        }
    }

    assert forall|c: int| 0 <= c < pos.len() && c != item.coord as int implies
        entry_for_raw(entries2, pos2, c) == entry_for_raw(entries, pos, c) by
    {
        assert(pos2[c] == pos[c]);
        if pos[c] != NOT_IN_HEAP {
            assert(pos[c] as int != hole);
            assert(entries2[pos[c] as int] == entries[pos[c] as int]);
        }
    }
}

/// Helper for `upsert` (new coordinate branch): pushing `entry` at the end of a well-formed heap
/// establishes `bijection_except` and `heap_except_hole_up` at `idx = entries.len()`.
proof fn lemma_push_for_sift_up(
    orig_entries: Seq<HeapEntry>,
    orig_pos: Seq<u32>,
    coord: usize,
    entry: HeapEntry,
)
    requires
        bijection_inv(orig_entries, orig_pos),
        heap_ordered(orig_entries),
        coord < orig_pos.len(),
        orig_pos[coord as int] == NOT_IN_HEAP,
        entry.coord == coord as u32,
    ensures
        ({
            let idx = orig_entries.len() as int;
            let entries2 = orig_entries.push(entry);
            &&& orig_entries.len() < orig_pos.len()
            &&& bijection_except(entries2, orig_pos, idx, entry.coord)
            &&& heap_except_hole_up(entries2, idx, entry)
            &&& forall|c: int| 0 <= c < orig_pos.len() && c != coord as int ==>
                    entry_for_raw(entries2, orig_pos, c) == entry_for_raw(orig_entries, orig_pos, c)
        }),
{
    lemma_not_in_heap_implies_room(orig_entries, orig_pos, coord as int);
    let idx = orig_entries.len() as int;
    let entries2 = orig_entries.push(entry);

    assert forall|i: int| 0 <= i < entries2.len() && i != idx implies {
        &&& ((#[trigger] entries2[i]).coord as int) < orig_pos.len()
        &&& entries2[i].coord != entry.coord
        &&& orig_pos[entries2[i].coord as int] == i as u32
    } by {
        assert(entries2[i] == orig_entries[i]);
        assert(orig_pos[orig_entries[i].coord as int] == i as u32);
    }

    assert forall|c: int|
        0 <= c < orig_pos.len() && c != entry.coord as int && (#[trigger] orig_pos[c]) != NOT_IN_HEAP
        implies {
            &&& (orig_pos[c] as int) < entries2.len()
            &&& (orig_pos[c] as int) != idx
            &&& entries2[orig_pos[c] as int].coord == c as u32
        } by
    {
        assert((orig_pos[c] as int) < orig_entries.len());
        assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
    }

    assert forall|i: int| 0 < i < entries2.len() implies {
        &&& (i != idx && parent_idx(i) != idx ==>
                entry_le(entries2[parent_idx(i)], #[trigger] entries2[i]))
        &&& (parent_idx(i) == idx ==> {
                &&& entry_le(entry, #[trigger] entries2[i])
                &&& (idx > 0 ==> entry_le(entries2[parent_idx(idx)], entries2[i]))
            })
    } by {
        if i != idx {
            assert(i < orig_entries.len());
            assert(parent_idx(i) < i);
            assert(entries2[parent_idx(i)] == orig_entries[parent_idx(i)]);
            assert(entries2[i] == orig_entries[i]);
        }
    }

    assert forall|c: int| 0 <= c < orig_pos.len() && c != coord as int implies
        entry_for_raw(entries2, orig_pos, c) == entry_for_raw(orig_entries, orig_pos, c) by
    {
        if orig_pos[c] != NOT_IN_HEAP {
            assert((orig_pos[c] as int) < orig_entries.len());
            assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
        }
    }
}

/// Helper for `upsert` (existing coordinate branch): overwriting `orig_entries[idx]` with a new
/// entry of the same coordinate preserves `bijection_except` and all other coordinates' mappings.
proof fn lemma_replace_same_coord_bijection(
    orig_entries: Seq<HeapEntry>,
    orig_pos: Seq<u32>,
    coord: usize,
    idx: int,
    entry: HeapEntry,
)
    requires
        bijection_inv(orig_entries, orig_pos),
        coord < orig_pos.len(),
        orig_pos[coord as int] != NOT_IN_HEAP,
        idx == orig_pos[coord as int] as int,
        entry.coord == coord as u32,
    ensures
        ({
            let entries2 = orig_entries.update(idx, entry);
            &&& 0 <= idx < orig_entries.len()
            &&& orig_entries[idx].coord == coord as u32
            &&& bijection_except(entries2, orig_pos, idx, entry.coord)
            &&& forall|c: int| 0 <= c < orig_pos.len() && c != coord as int ==>
                    entry_for_raw(entries2, orig_pos, c) == entry_for_raw(orig_entries, orig_pos, c)
        }),
{
    let entries2 = orig_entries.update(idx, entry);
    assert(0 <= idx < orig_entries.len());
    assert(orig_entries[idx].coord == coord as u32);

    assert forall|i: int| 0 <= i < entries2.len() && i != idx implies {
        &&& ((#[trigger] entries2[i]).coord as int) < orig_pos.len()
        &&& entries2[i].coord != entry.coord
        &&& orig_pos[entries2[i].coord as int] == i as u32
    } by {
        assert(entries2[i] == orig_entries[i]);
        assert(orig_pos[orig_entries[i].coord as int] == i as u32);
    }

    assert forall|c: int|
        0 <= c < orig_pos.len() && c != entry.coord as int && (#[trigger] orig_pos[c]) != NOT_IN_HEAP
        implies {
            &&& (orig_pos[c] as int) < entries2.len()
            &&& (orig_pos[c] as int) != idx
            &&& entries2[orig_pos[c] as int].coord == c as u32
        } by
    {
        assert(orig_entries[orig_pos[c] as int].coord == c as u32);
        assert(orig_pos[c] as int != idx);
        assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
    }

    assert forall|c: int| 0 <= c < orig_pos.len() && c != coord as int implies
        entry_for_raw(entries2, orig_pos, c) == entry_for_raw(orig_entries, orig_pos, c) by
    {
        if orig_pos[c] != NOT_IN_HEAP {
            assert(orig_entries[orig_pos[c] as int].coord == c as u32);
            assert(orig_pos[c] as int != idx);
            assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
        }
    }
}

/// Helper for both `upsert` and `remove`: replacing `old_entry` at `idx` in a heap-ordered prefix
/// with a smaller `new_entry` establishes `heap_except_hole_up`.
proof fn lemma_replace_heap_up(
    orig_entries: Seq<HeapEntry>,
    new_len: int,
    idx: int,
    new_entry: HeapEntry,
)
    requires
        heap_ordered(orig_entries),
        0 <= idx < new_len <= orig_entries.len(),
        entry_lt(new_entry, orig_entries[idx]),
    ensures
        heap_except_hole_up(orig_entries.subrange(0, new_len).update(idx, new_entry), idx, new_entry),
{
    let old_entry = orig_entries[idx];
    let entries2 = orig_entries.subrange(0, new_len).update(idx, new_entry);
    assert forall|i: int| 0 < i < entries2.len() implies {
        &&& (i != idx && parent_idx(i) != idx ==>
                entry_le(entries2[parent_idx(i)], #[trigger] entries2[i]))
        &&& (parent_idx(i) == idx ==> {
                &&& entry_le(new_entry, #[trigger] entries2[i])
                &&& (idx > 0 ==> entry_le(entries2[parent_idx(idx)], entries2[i]))
            })
    } by {
        if i != idx && parent_idx(i) != idx {
            assert(entries2[parent_idx(i)] == orig_entries[parent_idx(i)]);
            assert(entries2[i] == orig_entries[i]);
        }
        if parent_idx(i) == idx {
            assert(i > idx);
            assert(entries2[i] == orig_entries[i]);
            assert(entry_le(old_entry, orig_entries[i]));
            if idx > 0 {
                assert(entries2[parent_idx(idx)] == orig_entries[parent_idx(idx)]);
                assert(entry_le(orig_entries[parent_idx(idx)], old_entry));
            }
        }
    }
}

/// Helper for both `upsert` and `remove`: replacing `old_entry` at `idx` in a heap-ordered prefix
/// with a greater-or-equal `new_entry` establishes `heap_except_hole_down`.
proof fn lemma_replace_heap_down(
    orig_entries: Seq<HeapEntry>,
    new_len: int,
    idx: int,
    new_entry: HeapEntry,
)
    requires
        heap_ordered(orig_entries),
        0 <= idx < new_len <= orig_entries.len(),
        entry_le(orig_entries[idx], new_entry),
    ensures
        heap_except_hole_down(orig_entries.subrange(0, new_len).update(idx, new_entry), idx, new_entry),
{
    let old_entry = orig_entries[idx];
    let entries2 = orig_entries.subrange(0, new_len).update(idx, new_entry);
    if idx > 0 {
        assert(entries2[parent_idx(idx)] == orig_entries[parent_idx(idx)]);
        assert(entry_le(orig_entries[parent_idx(idx)], old_entry));
    }
    assert forall|i: int| 0 < i < entries2.len() implies {
        &&& (i != idx && parent_idx(i) != idx ==>
                entry_le(entries2[parent_idx(i)], #[trigger] entries2[i]))
        &&& (idx > 0 && parent_idx(i) == idx ==>
                entry_le(entries2[parent_idx(idx)], #[trigger] entries2[i]))
    } by {
        if i != idx && parent_idx(i) != idx {
            assert(entries2[parent_idx(i)] == orig_entries[parent_idx(i)]);
            assert(entries2[i] == orig_entries[i]);
        }
        if idx > 0 && parent_idx(i) == idx {
            assert(i > idx);
            assert(entries2[i] == orig_entries[i]);
            assert(entries2[parent_idx(idx)] == orig_entries[parent_idx(idx)]);
            assert(entry_le(orig_entries[parent_idx(idx)], old_entry));
            assert(entry_le(old_entry, orig_entries[i]));
        }
    }
}

/// Helper for `remove` (swap-last branch) and `pop` (non-singleton branch): removing the entry at
/// `idx` and placing `last = orig_entries[len - 1]` into `idx` establishes `bijection_except` and
/// updates the coordinate map by deleting `coord` while preserving all other coordinates.
proof fn lemma_remove_swap_last_bijection(
    orig_entries: Seq<HeapEntry>,
    orig_pos: Seq<u32>,
    coord: usize,
    idx: int,
)
    requires
        bijection_inv(orig_entries, orig_pos),
        coord < orig_pos.len(),
        orig_pos[coord as int] != NOT_IN_HEAP,
        idx == orig_pos[coord as int] as int,
        idx < orig_entries.len() - 1,
    ensures
        ({
            let last_idx = orig_entries.len() - 1;
            let last = orig_entries[last_idx];
            let entries2 = orig_entries.subrange(0, last_idx).update(idx, last);
            let pos2 = orig_pos.update(coord as int, NOT_IN_HEAP).update(last.coord as int, idx as u32);
            &&& (last.coord as int) < orig_pos.len()
            &&& last.coord != coord as u32
            &&& bijection_except(entries2, pos2, idx, last.coord)
            &&& entry_for_raw(entries2, pos2, coord as int) is None
            &&& entry_for_raw(orig_entries, orig_pos, last.coord as int) == Some(last)
            &&& forall|c: int|
                    0 <= c < orig_pos.len() && c != coord as int && c != last.coord as int ==>
                        entry_for_raw(entries2, pos2, c) == entry_for_raw(orig_entries, orig_pos, c)
        }),
{
    let last_idx = orig_entries.len() - 1;
    let last = orig_entries[last_idx];
    let entries2 = orig_entries.subrange(0, last_idx).update(idx, last);
    let pos2 = orig_pos.update(coord as int, NOT_IN_HEAP).update(last.coord as int, idx as u32);

    assert(orig_entries[idx].coord == coord as u32);
    assert((last.coord as int) < orig_pos.len());
    assert(orig_pos[last.coord as int] == last_idx as u32);
    assert(last.coord != coord as u32);

    assert forall|i: int| 0 <= i < entries2.len() && i != idx implies {
        &&& ((#[trigger] entries2[i]).coord as int) < pos2.len()
        &&& entries2[i].coord != last.coord
        &&& pos2[entries2[i].coord as int] == i as u32
    } by {
        assert(entries2[i] == orig_entries[i]);
        assert(orig_pos[orig_entries[i].coord as int] == i as u32);
        assert(orig_entries[i].coord != coord as u32);
        assert(orig_entries[i].coord != last.coord);
    }

    assert forall|c: int|
        0 <= c < pos2.len() && c != last.coord as int && (#[trigger] pos2[c]) != NOT_IN_HEAP
        implies {
            &&& (pos2[c] as int) < entries2.len()
            &&& (pos2[c] as int) != idx
            &&& entries2[pos2[c] as int].coord == c as u32
        } by
    {
        assert(c != coord as int);
        assert(pos2[c] == orig_pos[c]);
        assert(orig_entries[orig_pos[c] as int].coord == c as u32);
        assert(orig_pos[c] as int != idx);
        assert(orig_pos[c] as int != last_idx);
        assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
    }

    assert(pos2[coord as int] == NOT_IN_HEAP);
    assert(entry_for_raw(orig_entries, orig_pos, last.coord as int) == Some(last));

    assert forall|c: int|
        0 <= c < orig_pos.len() && c != coord as int && c != last.coord as int
        implies entry_for_raw(entries2, pos2, c) == entry_for_raw(orig_entries, orig_pos, c) by
    {
        assert(pos2[c] == orig_pos[c]);
        if orig_pos[c] != NOT_IN_HEAP {
            assert(orig_entries[orig_pos[c] as int].coord == c as u32);
            assert(orig_pos[c] as int != idx);
            assert(orig_pos[c] as int != last_idx);
            assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
        }
    }
}

/// Helper for `remove` (last-element branch) and `pop` (singleton branch): popping the final
/// element of `orig_entries` and clearing its `pos` entry preserves full `bijection_inv` and
/// `heap_ordered`, removes `coord`, and leaves all other coordinates unchanged.
proof fn lemma_remove_last_element(
    orig_entries: Seq<HeapEntry>,
    orig_pos: Seq<u32>,
    coord: usize,
)
    requires
        bijection_inv(orig_entries, orig_pos),
        heap_ordered(orig_entries),
        coord < orig_pos.len(),
        orig_entries.len() > 0,
        orig_pos[coord as int] == (orig_entries.len() - 1) as u32,
    ensures
        ({
            let last_idx = orig_entries.len() - 1;
            let entries2 = orig_entries.subrange(0, last_idx);
            let pos2 = orig_pos.update(coord as int, NOT_IN_HEAP);
            &&& bijection_inv(entries2, pos2)
            &&& heap_ordered(entries2)
            &&& entry_for_raw(entries2, pos2, coord as int) is None
            &&& forall|c: int| 0 <= c < orig_pos.len() && c != coord as int ==>
                    entry_for_raw(entries2, pos2, c) == entry_for_raw(orig_entries, orig_pos, c)
        }),
{
    let last_idx = orig_entries.len() - 1;
    let entries2 = orig_entries.subrange(0, last_idx);
    let pos2 = orig_pos.update(coord as int, NOT_IN_HEAP);

    assert(orig_entries[last_idx].coord == coord as u32);

    assert forall|i: int| 0 <= i < entries2.len() implies {
        &&& ((#[trigger] entries2[i]).coord as int) < pos2.len()
        &&& pos2[entries2[i].coord as int] == i as u32
    } by {
        assert(entries2[i] == orig_entries[i]);
        assert(orig_pos[orig_entries[i].coord as int] == i as u32);
        assert(orig_entries[i].coord != coord as u32);
    }

    assert forall|c: int| 0 <= c < pos2.len() && (#[trigger] pos2[c]) != NOT_IN_HEAP implies {
        &&& (pos2[c] as int) < entries2.len()
        &&& entries2[pos2[c] as int].coord == c as u32
    } by {
        assert(c != coord as int);
        assert(pos2[c] == orig_pos[c]);
        assert(orig_entries[orig_pos[c] as int].coord == c as u32);
        assert(orig_pos[c] as int != last_idx);
        assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
    }

    assert forall|i: int| 0 < i < entries2.len() implies
        entry_le(entries2[parent_idx(i)], #[trigger] entries2[i]) by
    {
        assert(entries2[parent_idx(i)] == orig_entries[parent_idx(i)]);
        assert(entries2[i] == orig_entries[i]);
    }

    assert forall|c: int| 0 <= c < orig_pos.len() && c != coord as int implies
        entry_for_raw(entries2, pos2, c) == entry_for_raw(orig_entries, orig_pos, c) by
    {
        assert(pos2[c] == orig_pos[c]);
        if orig_pos[c] != NOT_IN_HEAP {
            assert(orig_entries[orig_pos[c] as int].coord == c as u32);
            assert(orig_pos[c] as int != last_idx);
            assert(entries2[orig_pos[c] as int] == orig_entries[orig_pos[c] as int]);
        }
    }
}

/// Helper for `pop` (non-singleton branch): placing `last` at root `0` establishes
/// `heap_except_hole_down` at hole `0`.
proof fn lemma_pop_heap_down(orig_entries: Seq<HeapEntry>)
    requires
        heap_ordered(orig_entries),
        orig_entries.len() >= 2,
    ensures
        ({
            let last_idx = orig_entries.len() - 1;
            let last = orig_entries[last_idx];
            heap_except_hole_down(orig_entries.subrange(0, last_idx).update(0, last), 0, last)
        }),
{
    let last_idx = orig_entries.len() - 1;
    let last = orig_entries[last_idx];
    let entries2 = orig_entries.subrange(0, last_idx).update(0, last);
    assert forall|i: int| 0 < i < entries2.len() implies {
        &&& (i != 0 && parent_idx(i) != 0 ==>
                entry_le(entries2[parent_idx(i)], #[trigger] entries2[i]))
        &&& (0 > 0 && parent_idx(i) == 0 ==>
                entry_le(entries2[parent_idx(0)], #[trigger] entries2[i]))
    } by {
        if parent_idx(i) != 0 {
            assert(entries2[parent_idx(i)] == orig_entries[parent_idx(i)]);
            assert(entries2[i] == orig_entries[i]);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Exec Implementation (matching `cascade_pdmp.rs:400–551`)
// ---------------------------------------------------------------------------------------------

pub fn heap_entry_less(a: &HeapEntry, b: &HeapEntry) -> (res: bool)
    ensures
        res == entry_lt(*a, *b),
{
    if a.time_key != b.time_key {
        a.time_key < b.time_key
    } else {
        a.coord < b.coord
    }
}

impl IndexedEventHeap {
    pub fn new(dim: usize) -> (res: Self)
        requires
            dim <= MAX_DIM,
        ensures
            res.well_formed(),
            res.pos@.len() == dim,
            res.entries@.len() == 0,
            forall|c: int| 0 <= c < dim ==> res.entry_for(c) is None,
    {
        let entries: Vec<HeapEntry> = Vec::with_capacity(dim);
        let mut pos: Vec<u32> = Vec::with_capacity(dim);
        while pos.len() < dim
            invariant
                pos@.len() <= dim,
                forall|c: int| 0 <= c < pos@.len() ==> pos@[c] == NOT_IN_HEAP,
            decreases dim - pos@.len(),
        {
            pos.push(NOT_IN_HEAP);
        }
        Self { entries, pos }
    }

    pub fn sift_up(&mut self, mut idx: usize)
        requires
            idx < old(self).entries@.len(),
            bijection_except(
                old(self).entries@,
                old(self).pos@,
                idx as int,
                old(self).entries@[idx as int].coord,
            ),
            heap_except_hole_up(
                old(self).entries@,
                idx as int,
                old(self).entries@[idx as int],
            ),
        ensures
            final(self).well_formed(),
            final(self).pos@.len() == old(self).pos@.len(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entry_for(old(self).entries@[idx as int].coord as int)
                == Some(old(self).entries@[idx as int]),
            forall|c: int|
                0 <= c < final(self).pos@.len() && c != old(self).entries@[idx as int].coord as int ==>
                    final(self).entry_for(c) == old(self).entry_for(c),
    {
        let ghost orig_entries = self.entries@;
        let ghost orig_pos = self.pos@;
        let item = self.entries[idx];
        while idx > 0
            invariant
                self.pos@.len() == orig_pos.len(),
                self.entries@.len() == orig_entries.len(),
                0 <= idx < self.entries@.len(),
                bijection_except(self.entries@, self.pos@, idx as int, item.coord),
                heap_except_hole_up(self.entries@, idx as int, item),
                forall|c: int|
                    0 <= c < self.pos@.len() && c != item.coord as int ==>
                        self.entry_for(c) == entry_for_raw(orig_entries, orig_pos, c),
            ensures
                self.pos@.len() == orig_pos.len(),
                self.entries@.len() == orig_entries.len(),
                0 <= idx < self.entries@.len(),
                bijection_except(self.entries@, self.pos@, idx as int, item.coord),
                heap_except_hole_up(self.entries@, idx as int, item),
                idx > 0 ==> entry_le(self.entries@[parent_idx(idx as int)], item),
                forall|c: int|
                    0 <= c < self.pos@.len() && c != item.coord as int ==>
                        self.entry_for(c) == entry_for_raw(orig_entries, orig_pos, c),
            decreases idx,
        {
            proof {
                lemma_shr2_eq_div4((idx - 1) as usize);
            }
            let parent = (idx - 1) >> 2;
            let p_entry = self.entries[parent];
            if heap_entry_less(&item, &p_entry) {
                let ghost prev_entries = self.entries@;
                let ghost prev_pos = self.pos@;
                proof {
                    lemma_move_into_hole_bijection(
                        prev_entries,
                        prev_pos,
                        idx as int,
                        parent as int,
                        item.coord,
                    );
                }
                self.entries.set(idx, p_entry);
                self.pos.set(p_entry.coord as usize, idx as u32);
                proof {
                    assert(self.entries@ == prev_entries.update(idx as int, p_entry));
                    assert(self.pos@ == prev_pos.update(p_entry.coord as int, idx as u32));
                    assert(heap_except_hole_up(self.entries@, parent as int, item)) by {
                        assert forall|i: int| 0 < i < self.entries@.len() implies {
                            &&& (i != parent as int && parent_idx(i) != parent as int ==>
                                    entry_le(self.entries@[parent_idx(i)], #[trigger] self.entries@[i]))
                            &&& (parent_idx(i) == parent as int ==> {
                                    &&& entry_le(item, #[trigger] self.entries@[i])
                                    &&& (parent > 0 ==>
                                            entry_le(self.entries@[parent_idx(parent as int)], self.entries@[i]))
                                })
                        } by {
                            if i != parent as int && parent_idx(i) != parent as int {
                                assert(i != idx as int);
                                if parent_idx(i) == idx as int {
                                    assert(self.entries@[parent_idx(i)] == p_entry);
                                    assert(self.entries@[i] == prev_entries[i]);
                                    assert(entry_le(prev_entries[parent_idx(idx as int)], prev_entries[i]));
                                } else {
                                    assert(self.entries@[parent_idx(i)] == prev_entries[parent_idx(i)]);
                                    assert(self.entries@[i] == prev_entries[i]);
                                }
                            }
                            if parent_idx(i) == parent as int {
                                if i == idx as int {
                                    assert(self.entries@[i] == p_entry);
                                    assert(entry_le(item, p_entry));
                                    if parent > 0 {
                                        assert(parent_idx(parent as int) < parent as int);
                                        assert(entry_le(prev_entries[parent_idx(parent as int)], prev_entries[parent as int]));
                                    }
                                } else {
                                    assert(self.entries@[i] == prev_entries[i]);
                                    assert(entry_le(prev_entries[parent as int], prev_entries[i]));
                                    if parent > 0 {
                                        assert(parent_idx(parent as int) < parent as int);
                                        assert(entry_le(prev_entries[parent_idx(parent as int)], prev_entries[parent as int]));
                                    }
                                }
                            }
                        }
                    }
                }
                idx = parent;
            } else {
                break;
            }
        }
        let ghost pre_entries = self.entries@;
        let ghost pre_pos = self.pos@;
        proof {
            lemma_fill_hole_bijection(pre_entries, pre_pos, idx as int, item);
        }
        self.entries.set(idx, item);
        self.pos.set(item.coord as usize, idx as u32);
        proof {
            assert(self.entries@ == pre_entries.update(idx as int, item));
            assert(self.pos@ == pre_pos.update(item.coord as int, idx as u32));
            assert(heap_ordered(self.entries@)) by {
                assert forall|i: int| 0 < i < self.entries@.len() implies
                    entry_le(self.entries@[parent_idx(i)], #[trigger] self.entries@[i]) by
                {
                    if i == idx as int {
                        assert(idx > 0);
                        assert(self.entries@[i] == item);
                        assert(self.entries@[parent_idx(i)] == pre_entries[parent_idx(idx as int)]);
                    } else if parent_idx(i) == idx as int {
                        assert(self.entries@[parent_idx(i)] == item);
                        assert(self.entries@[i] == pre_entries[i]);
                    } else {
                        assert(self.entries@[parent_idx(i)] == pre_entries[parent_idx(i)]);
                        assert(self.entries@[i] == pre_entries[i]);
                    }
                }
            }
        }
    }

    pub fn sift_down(&mut self, mut idx: usize)
        requires
            idx < old(self).entries@.len(),
            bijection_except(
                old(self).entries@,
                old(self).pos@,
                idx as int,
                old(self).entries@[idx as int].coord,
            ),
            heap_except_hole_down(
                old(self).entries@,
                idx as int,
                old(self).entries@[idx as int],
            ),
        ensures
            final(self).well_formed(),
            final(self).pos@.len() == old(self).pos@.len(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entry_for(old(self).entries@[idx as int].coord as int)
                == Some(old(self).entries@[idx as int]),
            forall|c: int|
                0 <= c < final(self).pos@.len() && c != old(self).entries@[idx as int].coord as int ==>
                    final(self).entry_for(c) == old(self).entry_for(c),
    {
        let ghost orig_entries = self.entries@;
        let ghost orig_pos = self.pos@;
        let len = self.entries.len();
        let item = self.entries[idx];
        loop
            invariant
                len == self.entries@.len(),
                self.pos@.len() == orig_pos.len(),
                self.entries@.len() == orig_entries.len(),
                0 <= idx < len,
                bijection_except(self.entries@, self.pos@, idx as int, item.coord),
                heap_except_hole_down(self.entries@, idx as int, item),
                forall|c: int|
                    0 <= c < self.pos@.len() && c != item.coord as int ==>
                        self.entry_for(c) == entry_for_raw(orig_entries, orig_pos, c),
            ensures
                0 <= idx < len,
                len == self.entries@.len(),
                self.pos@.len() == orig_pos.len(),
                self.entries@.len() == orig_entries.len(),
                bijection_except(self.entries@, self.pos@, idx as int, item.coord),
                heap_except_hole_down(self.entries@, idx as int, item),
                forall|i: int| 0 < i < self.entries@.len() && parent_idx(i) == idx as int ==>
                    entry_le(item, #[trigger] self.entries@[i]),
                forall|c: int|
                    0 <= c < self.pos@.len() && c != item.coord as int ==>
                        self.entry_for(c) == entry_for_raw(orig_entries, orig_pos, c),
            decreases len - idx,
        {
            proof {
                lemma_shl2_eq_mul4(idx);
            }
            let first = (idx << 2) + 1;
            if first >= len {
                proof {
                    assert forall|i: int| 0 < i < self.entries@.len() && parent_idx(i) == idx as int
                        implies entry_le(item, #[trigger] self.entries@[i]) by
                    {
                        assert(i >= 4 * (idx as int) + 1);
                    }
                }
                break;
            }
            let end = if first + 4 < len { first + 4 } else { len };
            let mut best = first;
            let mut best_entry = self.entries[first];
            let mut c = first + 1;
            while c < end
                invariant
                    first == (idx as int) * 4 + 1,
                    first < end <= len,
                    end <= first + 4,
                    len == self.entries@.len(),
                    first <= best < c <= end,
                    best_entry == self.entries@[best as int],
                    forall|k: int| first <= k < c ==> entry_le(best_entry, #[trigger] self.entries@[k]),
                decreases end - c,
            {
                let cand = self.entries[c];
                if heap_entry_less(&cand, &best_entry) {
                    best = c;
                    best_entry = cand;
                }
                c += 1;
            }
            if heap_entry_less(&best_entry, &item) {
                let ghost prev_entries = self.entries@;
                let ghost prev_pos = self.pos@;
                proof {
                    lemma_move_into_hole_bijection(
                        prev_entries,
                        prev_pos,
                        idx as int,
                        best as int,
                        item.coord,
                    );
                }
                self.entries.set(idx, best_entry);
                self.pos.set(best_entry.coord as usize, idx as u32);
                proof {
                    assert(self.entries@ == prev_entries.update(idx as int, best_entry));
                    assert(self.pos@ == prev_pos.update(best_entry.coord as int, idx as u32));
                    assert(parent_idx(best as int) == idx as int);
                    assert(heap_except_hole_down(self.entries@, best as int, item)) by {
                        assert(self.entries@[parent_idx(best as int)] == best_entry);
                        assert(entry_le(best_entry, item));
                        assert forall|i: int| 0 < i < self.entries@.len() implies {
                            &&& (i != best as int && parent_idx(i) != best as int ==>
                                    entry_le(self.entries@[parent_idx(i)], #[trigger] self.entries@[i]))
                            &&& (best > 0 && parent_idx(i) == best as int ==>
                                    entry_le(self.entries@[parent_idx(best as int)], #[trigger] self.entries@[i]))
                        } by {
                            if i != best as int && parent_idx(i) != best as int {
                                if i == idx as int {
                                    assert(idx > 0);
                                    assert(self.entries@[i] == best_entry);
                                    assert(self.entries@[parent_idx(i)] == prev_entries[parent_idx(idx as int)]);
                                    assert(entry_le(prev_entries[parent_idx(idx as int)], prev_entries[best as int]));
                                } else if parent_idx(i) == idx as int {
                                    assert(first <= i < end);
                                    assert(self.entries@[parent_idx(i)] == best_entry);
                                    assert(self.entries@[i] == prev_entries[i]);
                                    assert(entry_le(best_entry, prev_entries[i]));
                                } else {
                                    assert(self.entries@[parent_idx(i)] == prev_entries[parent_idx(i)]);
                                    assert(self.entries@[i] == prev_entries[i]);
                                }
                            }
                            if parent_idx(i) == best as int {
                                assert(i > best as int);
                                assert(self.entries@[i] == prev_entries[i]);
                                assert(self.entries@[parent_idx(best as int)] == best_entry);
                                assert(entry_le(prev_entries[best as int], prev_entries[i]));
                            }
                        }
                    }
                }
                idx = best;
            } else {
                proof {
                    assert(entry_le(item, best_entry));
                    assert forall|i: int| 0 < i < self.entries@.len() && parent_idx(i) == idx as int
                        implies entry_le(item, #[trigger] self.entries@[i]) by
                    {
                        assert(first <= i < end);
                        assert(entry_le(best_entry, self.entries@[i]));
                    }
                }
                break;
            }
        }
        let ghost pre_entries = self.entries@;
        let ghost pre_pos = self.pos@;
        proof {
            lemma_fill_hole_bijection(pre_entries, pre_pos, idx as int, item);
        }
        self.entries.set(idx, item);
        self.pos.set(item.coord as usize, idx as u32);
        proof {
            assert(self.entries@ == pre_entries.update(idx as int, item));
            assert(self.pos@ == pre_pos.update(item.coord as int, idx as u32));
            assert(heap_ordered(self.entries@)) by {
                assert forall|i: int| 0 < i < self.entries@.len() implies
                    entry_le(self.entries@[parent_idx(i)], #[trigger] self.entries@[i]) by
                {
                    if i == idx as int {
                        assert(idx > 0);
                        assert(self.entries@[i] == item);
                        assert(self.entries@[parent_idx(i)] == pre_entries[parent_idx(idx as int)]);
                    } else if parent_idx(i) == idx as int {
                        assert(self.entries@[parent_idx(i)] == item);
                        assert(self.entries@[i] == pre_entries[i]);
                    } else {
                        assert(self.entries@[parent_idx(i)] == pre_entries[parent_idx(i)]);
                        assert(self.entries@[i] == pre_entries[i]);
                    }
                }
            }
        }
    }

    pub fn upsert(&mut self, coord: usize, time_key: u64, kind: EventKind)
        requires
            old(self).well_formed(),
            coord < old(self).pos@.len(),
        ensures
            final(self).well_formed(),
            final(self).pos@.len() == old(self).pos@.len(),
            final(self).entry_for(coord as int) == Some(HeapEntry { time_key, coord: coord as u32, kind }),
            forall|c: int| 0 <= c < final(self).pos@.len() && c != coord as int ==>
                final(self).entry_for(c) == old(self).entry_for(c),
            old(self).entry_for(coord as int) is None ==>
                final(self).entries@.len() == old(self).entries@.len() + 1,
            old(self).entry_for(coord as int) is Some ==>
                final(self).entries@.len() == old(self).entries@.len(),
    {
        let ghost orig_entries = self.entries@;
        let ghost orig_pos = self.pos@;
        let entry = HeapEntry {
            time_key,
            coord: coord as u32,
            kind,
        };
        let p = self.pos[coord];
        if p == NOT_IN_HEAP {
            proof {
                lemma_push_for_sift_up(orig_entries, orig_pos, coord, entry);
            }
            let idx = self.entries.len();
            self.entries.push(entry);
            proof {
                assert(self.entries@ == orig_entries.push(entry));
            }
            self.sift_up(idx);
        } else {
            let idx = p as usize;
            proof {
                lemma_replace_same_coord_bijection(orig_entries, orig_pos, coord, idx as int, entry);
            }
            let old_entry = self.entries[idx];
            self.entries.set(idx, entry);
            proof {
                assert(self.entries@ == orig_entries.update(idx as int, entry));
                assert(orig_entries.subrange(0, orig_entries.len() as int) =~= orig_entries);
            }
            if heap_entry_less(&entry, &old_entry) {
                proof {
                    lemma_replace_heap_up(orig_entries, orig_entries.len() as int, idx as int, entry);
                }
                self.sift_up(idx);
            } else {
                proof {
                    lemma_replace_heap_down(orig_entries, orig_entries.len() as int, idx as int, entry);
                }
                self.sift_down(idx);
            }
        }
    }

    pub fn remove(&mut self, coord: usize)
        requires
            old(self).well_formed(),
            coord < old(self).pos@.len(),
        ensures
            final(self).well_formed(),
            final(self).pos@.len() == old(self).pos@.len(),
            final(self).entry_for(coord as int) is None,
            forall|c: int| 0 <= c < final(self).pos@.len() && c != coord as int ==>
                final(self).entry_for(c) == old(self).entry_for(c),
            old(self).entry_for(coord as int) is Some ==>
                final(self).entries@.len() == old(self).entries@.len() - 1,
            old(self).entry_for(coord as int) is None ==>
                final(self).entries@.len() == old(self).entries@.len(),
    {
        let ghost orig_entries = self.entries@;
        let ghost orig_pos = self.pos@;
        let p = self.pos[coord];
        if p == NOT_IN_HEAP {
            return;
        }
        self.pos.set(coord, NOT_IN_HEAP);
        let idx = p as usize;
        let last = self.entries.pop().unwrap();
        if idx < self.entries.len() {
            proof {
                lemma_remove_swap_last_bijection(orig_entries, orig_pos, coord, idx as int);
            }
            let old_entry = self.entries[idx];
            self.entries.set(idx, last);
            self.pos.set(last.coord as usize, idx as u32);
            proof {
                let last_idx = orig_entries.len() - 1;
                assert(self.entries@ =~= orig_entries.subrange(0, last_idx).update(idx as int, last));
                assert(self.pos@ =~= orig_pos.update(coord as int, NOT_IN_HEAP).update(last.coord as int, idx as u32));
            }
            if heap_entry_less(&last, &old_entry) {
                proof {
                    lemma_replace_heap_up(orig_entries, orig_entries.len() - 1, idx as int, last);
                }
                self.sift_up(idx);
            } else {
                proof {
                    lemma_replace_heap_down(orig_entries, orig_entries.len() - 1, idx as int, last);
                }
                self.sift_down(idx);
            }
        } else {
            proof {
                lemma_remove_last_element(orig_entries, orig_pos, coord);
                assert(self.entries@ =~= orig_entries.subrange(0, orig_entries.len() - 1));
                assert(self.pos@ =~= orig_pos.update(coord as int, NOT_IN_HEAP));
            }
        }
    }

    pub fn is_pending_hit_zero_at(&self, coord: usize, t_now_key: u64) -> (res: bool)
        requires
            self.well_formed(),
            coord < self.pos@.len(),
        ensures
            res <==> match self.entry_for(coord as int) {
                Some(e) => e.kind == EventKind::HitZero && e.time_key <= t_now_key,
                None => false,
            },
    {
        let p = self.pos[coord];
        if p == NOT_IN_HEAP {
            return false;
        }
        let entry = self.entries[p as usize];
        entry.kind == EventKind::HitZero && entry.time_key <= t_now_key
    }

    pub fn pop(&mut self) -> (res: Option<HeapEntry>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).pos@.len() == old(self).pos@.len(),
            old(self).entries@.len() == 0 ==> {
                &&& res is None
                &&& final(self).entries@.len() == 0
                &&& forall|c: int| 0 <= c < final(self).pos@.len() ==> final(self).entry_for(c) is None
            },
            old(self).entries@.len() > 0 ==> {
                &&& res is Some
                &&& final(self).entries@.len() == old(self).entries@.len() - 1
                &&& ({
                    let top = res->Some_0;
                    &&& (top.coord as int) < old(self).pos@.len()
                    &&& old(self).entry_for(top.coord as int) == Some(top)
                    &&& forall|i: int| 0 <= i < old(self).entries@.len() ==>
                            entry_le(top, #[trigger] old(self).entries@[i])
                    &&& forall|c: int|
                            0 <= c < old(self).pos@.len() && (#[trigger] old(self).entry_for(c)) is Some ==>
                                entry_le(top, old(self).entry_for(c)->Some_0)
                    &&& final(self).entry_for(top.coord as int) is None
                    &&& forall|c: int| 0 <= c < final(self).pos@.len() && c != top.coord as int ==>
                            final(self).entry_for(c) == old(self).entry_for(c)
                })
            },
    {
        if self.entries.is_empty() {
            return None;
        }
        let ghost orig_entries = self.entries@;
        let ghost orig_pos = self.pos@;
        let top = self.entries[0];
        proof {
            assert forall|i: int| 0 <= i < orig_entries.len() implies
                entry_le(top, #[trigger] orig_entries[i]) by
            {
                lemma_heap_root_is_min(orig_entries, i);
            }
            assert forall|c: int|
                0 <= c < orig_pos.len() && (#[trigger] entry_for_raw(orig_entries, orig_pos, c)) is Some
                implies entry_le(top, entry_for_raw(orig_entries, orig_pos, c)->Some_0) by
            {
                let idx_c = orig_pos[c] as int;
                assert(entry_le(top, orig_entries[idx_c]));
            }
            assert(orig_pos[top.coord as int] == 0u32);
        }
        self.pos.set(top.coord as usize, NOT_IN_HEAP);
        let last = self.entries.pop().unwrap();
        if !self.entries.is_empty() {
            proof {
                lemma_remove_swap_last_bijection(orig_entries, orig_pos, top.coord as usize, 0);
                lemma_pop_heap_down(orig_entries);
            }
            self.entries.set(0, last);
            self.pos.set(last.coord as usize, 0);
            proof {
                let last_idx = orig_entries.len() - 1;
                assert(self.entries@ =~= orig_entries.subrange(0, last_idx).update(0, last));
                assert(self.pos@ =~= orig_pos.update(top.coord as int, NOT_IN_HEAP).update(last.coord as int, 0u32));
            }
            self.sift_down(0);
        } else {
            proof {
                lemma_remove_last_element(orig_entries, orig_pos, top.coord as usize);
                assert(self.entries@ =~= orig_entries.subrange(0, orig_entries.len() - 1));
                assert(self.pos@ =~= orig_pos.update(top.coord as int, NOT_IN_HEAP));
            }
        }
        Some(top)
    }
}

} // verus!

// Outside `verus!`: not verified; compiled with `verus --compile` as a runtime sanity check.
fn f64_total_order_key(x: f64) -> u64 {
    let bits = x.to_bits();
    if (bits >> 63) != 0 {
        !bits
    } else {
        bits ^ (1u64 << 63)
    }
}

fn main() {
    let mut h = IndexedEventHeap::new(16);
    assert!(h.pop().is_none());

    // Insert across multiple levels of the 4-ary heap (12 entries -> 3 levels).
    let items: &[(usize, f64, EventKind)] = &[
        (7, 5.0, EventKind::Reflection),
        (2, 1.5, EventKind::HitZero),
        (9, 1.5, EventKind::Unstick),
        (0, -0.0, EventKind::HitZero),
        (1, 0.0, EventKind::Refresh),
        (11, 3.25, EventKind::Reflection),
        (4, 2.0, EventKind::HitZero),
        (15, 0.5, EventKind::Unstick),
        (6, 4.0, EventKind::Refresh),
        (3, 1.5, EventKind::HitZero),
        (8, 2.5, EventKind::Reflection),
        (5, 10.0, EventKind::Refresh),
    ];
    for &(c, t, k) in items {
        h.upsert(c, f64_total_order_key(t), k);
    }

    // Update both upward (sift_up) and downward (sift_down), plus remove middle & absent.
    h.upsert(5, f64_total_order_key(-1.0), EventKind::HitZero);
    h.upsert(15, f64_total_order_key(6.0), EventKind::Unstick);
    assert!(h.is_pending_hit_zero_at(5, f64_total_order_key(-1.0)));
    assert!(!h.is_pending_hit_zero_at(5, f64_total_order_key(-2.0)));
    assert!(!h.is_pending_hit_zero_at(14, f64_total_order_key(100.0)));
    h.remove(4);
    h.remove(14); // not in heap

    // Pop all remaining 11 entries and verify strict (time_key, coord) order.
    let mut prev: Option<HeapEntry> = None;
    let mut count = 0usize;
    while let Some(e) = h.pop() {
        if let Some(p) = prev {
            assert!(heap_entry_less(&p, &e));
        }
        prev = Some(e);
        count += 1;
    }
    assert_eq!(count, 11);
    assert!(h.pop().is_none());
    println!("indexed_event_heap_verus runtime checks: OK");
}
