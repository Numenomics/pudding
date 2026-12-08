//! Verus restatement of the integer (structural) part of `plan::validate_structure`
//! (extracted/src/plan.rs). The f64 checks of `validate_frozen_plan` are not modelled:
//! `PlanChildI` is `PlanChild` without the `sigma` / `alpha` f64 fields.
//!
//! Proved (no `assume`, no `admit`, no `external_body`): `validate_structure` returning `Ok(())`
//! implies `valid_structure(dim, order, children)`, i.e.
//!   * `order` is a permutation of `0..dim` (length dim, entries < dim, no duplicates, and every
//!     x < dim occurs),
//!   * every child / parent index is < dim and child indices are unique,
//!   * for every child entry and all positions p, q: order[p] == parent && order[q] == child
//!     ==> p < q   (pos(parent) < pos(child)),
//!   * every location parent is < dim, not a scale child, and not the scale parent,
//!   * R before C: if order[p] is a child then every later order[q] is a child.
//!
//! Deviations from the Rust (control flow and checks otherwise kept one-to-one):
//!   * `&[usize]` / `&[PlanChild]` -> `&Vec<usize>` / `&Vec<PlanChildI>`; no f64 fields.
//!   * `vec![usize::MAX; dim]` / `vec![false; dim]` -> push loops.
//!   * `for (p, &i) in order.iter().enumerate()`, `for ch in children`, `for &a in &ch.loc_parents`,
//!     `for &i in order` -> index-based `while` loops with invariants.
//!   * `for idx in [c, p] { if idx >= dim {..} }` -> two sequential `if`s (same order, same error).
//!   * `#[derive(..)]` on the data types dropped.

use vstd::prelude::*;

verus! {

pub struct PlanChildI {
    pub child_idx: usize,
    pub parent_idx: usize,
    pub loc_parents: Vec<usize>,
}

pub enum PlanError {
    OrderLength { len: usize, dim: usize },
    OrderOutOfRange { pos: usize, idx: usize },
    OrderDuplicate { idx: usize },
    IndexOutOfRange { child: usize, idx: usize },
    DuplicateChild { child: usize },
    ParentNotBefore { child: usize, parent: usize },
    LocParentIsChild { child: usize, loc: usize },
    LocParentIsScaleParent { child: usize, loc: usize },
    RAfterC { r: usize, c: usize },
}

// ---------------------------------------------------------------------------------------------
// Spec
// ---------------------------------------------------------------------------------------------

pub open spec fn is_child_spec(children: Seq<PlanChildI>, x: usize) -> bool {
    exists|j: int| 0 <= j < children.len() && children[j].child_idx == x
}

pub open spec fn loc_ok(children: Seq<PlanChildI>, dim: usize, parent: usize, a: usize) -> bool {
    a < dim && !is_child_spec(children, a) && a != parent
}

pub open spec fn is_permutation(order: Seq<usize>, dim: usize) -> bool {
    &&& order.len() == dim
    &&& forall|p: int| 0 <= p < dim ==> order[p] < dim
    &&& order.no_duplicates()
    &&& forall|x: usize| x < dim ==> #[trigger] order.contains(x)
}

pub open spec fn valid_structure(dim: usize, order: Seq<usize>, children: Seq<PlanChildI>) -> bool {
    &&& is_permutation(order, dim)
    &&& forall|j: int| 0 <= j < children.len() ==>
            children[j].child_idx < dim && children[j].parent_idx < dim
    &&& forall|j1: int, j2: int| 0 <= j1 < children.len() && 0 <= j2 < children.len() && j1 != j2
            ==> children[j1].child_idx != children[j2].child_idx
    // ordering: pos(parent) < pos(child)
    &&& forall|j: int, p: int, q: int|
            0 <= j < children.len() && 0 <= p < dim && 0 <= q < dim
            && order[p] == children[j].parent_idx && order[q] == children[j].child_idx
            ==> p < q
    &&& forall|j: int, t: int| 0 <= j < children.len() && 0 <= t < children[j].loc_parents@.len()
            ==> loc_ok(children, dim, children[j].parent_idx, #[trigger] children[j].loc_parents@[t])
    &&& forall|p: int, q: int| 0 <= p < q < dim && is_child_spec(children, order[p])
            ==> is_child_spec(children, order[q])
}

// ---------------------------------------------------------------------------------------------
// Exec
// ---------------------------------------------------------------------------------------------

/// Position of every coordinate in `order`, after checking that `order` is a permutation of
/// `0..dim`.
fn order_positions(dim: usize, order: &Vec<usize>) -> (res: Result<Vec<usize>, PlanError>)
    ensures
        res is Ok ==> {
            let pos = res->Ok_0;
            &&& is_permutation(order@, dim)
            &&& pos@.len() == dim
            &&& forall|p: int| 0 <= p < dim ==> pos@[order@[p] as int] == p
        },
{
    if order.len() != dim {
        return Err(PlanError::OrderLength { len: order.len(), dim });
    }
    let mut pos: Vec<usize> = Vec::new();
    while pos.len() < dim
        invariant pos@.len() <= dim, forall|x: int| 0 <= x < pos@.len() ==> pos@[x] == usize::MAX,
        decreases dim - pos@.len()
    {
        pos.push(usize::MAX);
    }
    let mut p: usize = 0;
    while p < order.len()
        invariant
            order@.len() == dim, pos@.len() == dim, p <= dim,
            forall|q: int| 0 <= q < p ==> order@[q] < dim,
            forall|q: int| 0 <= q < p ==> pos@[order@[q] as int] == q,
            forall|x: int| 0 <= x < dim ==> pos@[x] == usize::MAX
                || (pos@[x] < p && order@[pos@[x] as int] == x),
            forall|q1: int, q2: int| 0 <= q1 < q2 < p ==> order@[q1] != order@[q2],
        decreases dim - p
    {
        let i = order[p];
        if i >= dim {
            return Err(PlanError::OrderOutOfRange { pos: p, idx: i });
        }
        if pos[i] != usize::MAX {
            return Err(PlanError::OrderDuplicate { idx: i });
        }
        proof {
            // i is new: had an earlier q held it, pos[i] == q != MAX.
            assert forall|q: int| 0 <= q < p implies order@[q] != i by {
                if order@[q] == i { assert(pos@[order@[q] as int] == q); }
            }
        }
        pos.set(i, p);
        p += 1;
    }
    proof { lemma_perm_surjective(order@, pos@, dim); }
    Ok(pos)
}

/// Structural checks: permutation, unique children, parent-before-child (acyclic DAG),
/// location parents in `R \ {p(i)}`, and all of `R` before all of `C`.
pub fn validate_structure(dim: usize, order: &Vec<usize>, children: &Vec<PlanChildI>)
    -> (res: Result<(), PlanError>)
    ensures res is Ok ==> valid_structure(dim, order@, children@),
{
    let pos = order_positions(dim, order)?;
    let mut is_child: Vec<bool> = Vec::new();
    while is_child.len() < dim
        invariant is_child@.len() <= dim, forall|x: int| 0 <= x < is_child@.len() ==> !is_child@[x],
        decreases dim - is_child@.len()
    {
        is_child.push(false);
    }
    let ghost ch = children@;
    let mut j: usize = 0;
    while j < children.len()
        invariant
            ch == children@, j <= ch.len(), is_child@.len() == dim, pos@.len() == dim,
            is_permutation(order@, dim),
            forall|p: int| 0 <= p < dim ==> pos@[order@[p] as int] == p,
            forall|jj: int| 0 <= jj < j ==> ch[jj].child_idx < dim && ch[jj].parent_idx < dim,
            forall|jj: int| 0 <= jj < j ==> pos@[ch[jj].parent_idx as int] < pos@[ch[jj].child_idx as int],
            forall|x: int| 0 <= x < dim ==>
                (is_child@[x] <==> exists|jj: int| 0 <= jj < j && ch[jj].child_idx == x),
            forall|j1: int, j2: int| 0 <= j1 < j && 0 <= j2 < j && j1 != j2
                ==> ch[j1].child_idx != ch[j2].child_idx,
        decreases ch.len() - j
    {
        let c = children[j].child_idx;
        let p = children[j].parent_idx;
        if c >= dim {
            return Err(PlanError::IndexOutOfRange { child: c, idx: c });
        }
        if p >= dim {
            return Err(PlanError::IndexOutOfRange { child: c, idx: p });
        }
        if is_child[c] {
            return Err(PlanError::DuplicateChild { child: c });
        }
        is_child.set(c, true);
        if pos[p] >= pos[c] {
            return Err(PlanError::ParentNotBefore { child: c, parent: p });
        }
        proof {
            assert forall|x: int| 0 <= x < dim implies
                (is_child@[x] <==> exists|jj: int| 0 <= jj < j + 1 && ch[jj].child_idx == x) by {
                if x == c as int {
                    assert(ch[j as int].child_idx == x);
                } else if is_child@[x] {
                    let jj = choose|jj: int| 0 <= jj < j && ch[jj].child_idx == x;
                    assert(0 <= jj < j + 1 && ch[jj].child_idx == x);
                }
            }
        }
        j += 1;
    }
    // is_child now characterises membership in the child set.
    assert forall|x: int| 0 <= x < dim implies (is_child@[x] <==> is_child_spec(ch, x as usize)) by {
        if is_child_spec(ch, x as usize) {
            let jj = choose|jj: int| 0 <= jj < ch.len() && ch[jj].child_idx == x as usize;
        }
    }
    let mut j: usize = 0;
    while j < children.len()
        invariant
            ch == children@, j <= ch.len(), is_child@.len() == dim,
            forall|x: int| 0 <= x < dim ==> (is_child@[x] <==> is_child_spec(ch, x as usize)),
            forall|jj: int, t: int| 0 <= jj < j && 0 <= t < ch[jj].loc_parents@.len()
                ==> loc_ok(ch, dim, ch[jj].parent_idx, #[trigger] ch[jj].loc_parents@[t]),
        decreases ch.len() - j
    {
        let c = children[j].child_idx;
        let mut t: usize = 0;
        while t < children[j].loc_parents.len()
            invariant
                ch == children@, j < ch.len(), is_child@.len() == dim, t <= ch[j as int].loc_parents@.len(),
                forall|x: int| 0 <= x < dim ==> (is_child@[x] <==> is_child_spec(ch, x as usize)),
                forall|jj: int, tt: int| 0 <= jj < j && 0 <= tt < ch[jj].loc_parents@.len()
                    ==> loc_ok(ch, dim, ch[jj].parent_idx, #[trigger] ch[jj].loc_parents@[tt]),
                forall|tt: int| 0 <= tt < t
                    ==> loc_ok(ch, dim, ch[j as int].parent_idx, #[trigger] ch[j as int].loc_parents@[tt]),
            decreases ch[j as int].loc_parents@.len() - t
        {
            let a = children[j].loc_parents[t];
            if a >= dim {
                return Err(PlanError::IndexOutOfRange { child: c, idx: a });
            }
            if is_child[a] {
                return Err(PlanError::LocParentIsChild { child: c, loc: a });
            }
            if a == children[j].parent_idx {
                return Err(PlanError::LocParentIsScaleParent { child: c, loc: a });
            }
            t += 1;
        }
        j += 1;
    }
    // R before C: once a child appears in `order`, no non-child may follow.
    let mut first_child: Option<usize> = None;
    let mut p: usize = 0;
    while p < order.len()
        invariant
            ch == children@, order@.len() == dim, is_child@.len() == dim, p <= dim,
            forall|q: int| 0 <= q < dim ==> order@[q] < dim,
            forall|x: int| 0 <= x < dim ==> (is_child@[x] <==> is_child_spec(ch, x as usize)),
            first_child is None ==> forall|q: int| 0 <= q < p ==> !is_child_spec(ch, order@[q]),
            forall|q1: int, q2: int| 0 <= q1 < q2 < p && is_child_spec(ch, order@[q1])
                ==> is_child_spec(ch, order@[q2]),
        decreases dim - p
    {
        let i = order[p];
        match (is_child[i], first_child) {
            (true, None) => first_child = Some(i),
            (false, Some(c)) => return Err(PlanError::RAfterC { r: i, c }),
            _ => {}
        }
        p += 1;
    }
    proof {
        // ordering: pos is the inverse of order, so pos(parent) < pos(child) gives p < q.
        assert forall|jj: int, pp: int, qq: int|
            0 <= jj < ch.len() && 0 <= pp < dim && 0 <= qq < dim
            && order@[pp] == ch[jj].parent_idx && order@[qq] == ch[jj].child_idx
            implies pp < qq by {
            assert(pos@[order@[pp] as int] == pp);
            assert(pos@[order@[qq] as int] == qq);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Proof: an injective map of 0..dim into 0..dim is onto (pigeonhole, via the inverse `pos`).
// ---------------------------------------------------------------------------------------------

proof fn lemma_perm_surjective(order: Seq<usize>, pos: Seq<usize>, dim: usize)
    requires
        order.len() == dim, pos.len() == dim,
        forall|q: int| 0 <= q < dim ==> order[q] < dim,
        forall|q: int| 0 <= q < dim ==> pos[order[q] as int] == q,
        forall|q1: int, q2: int| 0 <= q1 < q2 < dim ==> order[q1] != order[q2],
    ensures
        order.no_duplicates(),
        forall|x: usize| x < dim ==> #[trigger] order.contains(x),
{
    broadcast use Seq::to_set_ensures;
    assert(order.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() && i != j
            implies order[i] != order[j] by {
            if i < j { } else { }
        }
    }
    // As ints: the image of `order` has dim elements and lies in [0, dim), so it is [0, dim).
    let s = order.map_values(|x: usize| x as int);
    assert(s.no_duplicates());
    s.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, dim as int);
    vstd::set_lib::lemma_int_range(0, dim as int);
    assert(s.to_set().subset_of(range)) by {
        assert forall|x: int| s.to_set().contains(x) implies range.contains(x) by {
            assert(s.contains(x));
            let p = choose|p: int| 0 <= p < s.len() && s[p] == x;
        }
    }
    vstd::set_lib::lemma_subset_equality(s.to_set(), range);
    assert forall|x: usize| x < dim implies #[trigger] order.contains(x) by {
        assert(range.contains(x as int));
        assert(s.contains(x as int));
        let p = choose|p: int| 0 <= p < s.len() && s[p] == x as int;
        assert(order[p] == x);
    }
}

} // verus!

// Outside `verus!`: not verified; compiled with `verus --compile` and run as a sanity check that
// `validate_structure` does return Ok on valid plans (so the Ok-postcondition is not vacuous) and
// returns the same errors as the plan.rs unit tests.
fn child(c: usize, p: usize, loc: &[usize]) -> PlanChildI {
    PlanChildI { child_idx: c, parent_idx: p, loc_parents: loc.to_vec() }
}

fn main() {
    let good = || (5usize, vec![2usize, 0, 1, 4, 3], vec![child(3, 0, &[1]), child(4, 0, &[1, 2])]);
    let (d, o, c) = good();
    assert!(validate_structure(d, &o, &c).is_ok());
    assert!(validate_structure(0, &vec![], &vec![]).is_ok());
    assert!(matches!(validate_structure(d, &vec![2, 0, 1, 4], &c), Err(PlanError::OrderLength { len: 4, dim: 5 })));
    assert!(matches!(validate_structure(d, &vec![2, 0, 1, 4, 5], &c), Err(PlanError::OrderOutOfRange { pos: 4, idx: 5 })));
    assert!(matches!(validate_structure(d, &vec![2, 0, 1, 4, 4], &c), Err(PlanError::OrderDuplicate { idx: 4 })));
    let (d, o, mut c) = good();
    c.push(child(3, 1, &[]));
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::DuplicateChild { child: 3 })));
    let (d, o, mut c) = good();
    c[0].parent_idx = 7;
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::IndexOutOfRange { child: 3, idx: 7 })));
    let (d, o, mut c) = good();
    c[0].parent_idx = 3;
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::ParentNotBefore { child: 3, parent: 3 })));
    let c = vec![child(3, 4, &[]), child(4, 3, &[])];
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::ParentNotBefore { child: 4, parent: 3 })));
    let (d, o, mut c) = good();
    c[0].loc_parents = vec![4];
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::LocParentIsChild { child: 3, loc: 4 })));
    c[0].loc_parents = vec![0];
    assert!(matches!(validate_structure(d, &o, &c), Err(PlanError::LocParentIsScaleParent { child: 3, loc: 0 })));
    let (d, _, c) = good();
    assert!(matches!(validate_structure(d, &vec![2, 0, 4, 1, 3], &c), Err(PlanError::RAfterC { r: 1, c: 4 })));
    println!("plan_verus runtime checks: OK");
}
