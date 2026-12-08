//! Plain-data validator for a frozen Cascade plan.
//!
//! `FunnelTransform::from_parts` (transform.rs) accepts any `order` / `children` and never
//! checks the structural invariants that CASCADE_DESIGN §1.3 (1B) and the proofs rely on
//! (Spec Finding F-1; `Cascade.FunnelTransform.Valid` in `lean/Cascade/Spec.lean`).
//! [`validate_frozen_plan`] checks them, plus the defensive-mixture weight conditions
//! (`Cascade.MixtureValid`).

/// One scale child `i` with scale parent `p(i)` (plain data of `transform::FunnelChild`).
#[derive(Clone, Debug, PartialEq)]
pub struct PlanChild {
    /// Child coordinate `i`.
    pub child_idx: usize,
    /// Scale parent `p(i)`.
    pub parent_idx: usize,
    /// Location parents `a` (the `(a, w, a*)` entries without the weights).
    pub loc_parents: Vec<usize>,
    /// Scale at the anchor, `σ_i(c_i) = exp(log σ_i)`; must be finite and positive.
    pub sigma: f64,
    /// Scale slope `α_i`; must be finite.
    pub alpha: f64,
}

/// Plain-data frozen plan: funnel structure plus defensive chart weights.
#[derive(Clone, Debug, PartialEq)]
pub struct FrozenPlan {
    /// Dimension `d`.
    pub dim: usize,
    /// Topological order of the `d` coordinates.
    pub order: Vec<usize>,
    /// Scale children `C`.
    pub children: Vec<PlanChild>,
    /// Chart weights `π_k`.
    pub pi_k: Vec<f64>,
    /// Tolerance for `|Σ π_k - 1|`.
    pub weight_tol: f64,
}

/// The first violated invariant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    /// `order.len() != dim`.
    OrderLength { len: usize, dim: usize },
    /// `order` contains an index `>= dim`.
    OrderOutOfRange { pos: usize, idx: usize },
    /// `order` repeats an index.
    OrderDuplicate { idx: usize },
    /// A child, parent or location-parent index is `>= dim`.
    IndexOutOfRange { child: usize, idx: usize },
    /// Two `PlanChild` entries share a `child_idx`.
    DuplicateChild { child: usize },
    /// The scale parent does not strictly precede the child in `order` (cycle or self-loop).
    ParentNotBefore { child: usize, parent: usize },
    /// A location parent is itself a scale child.
    LocParentIsChild { child: usize, loc: usize },
    /// A location parent equals the scale parent.
    LocParentIsScaleParent { child: usize, loc: usize },
    /// A non-child coordinate appears after a child coordinate in `order`.
    RAfterC { r: usize, c: usize },
    /// `sigma` is not finite or not positive, or `alpha` is not finite.
    BadScale { child: usize },
    /// No chart weights.
    NoCharts,
    /// `pi_k` is not finite or not positive.
    BadWeight { k: usize },
    /// `|Σ π_k - 1| > tol` (or the tolerance itself is not finite and non-negative).
    WeightSum,
}

/// Position of every coordinate in `order`, after checking that `order` is a permutation of
/// `0..dim`.
fn order_positions(dim: usize, order: &[usize]) -> Result<Vec<usize>, PlanError> {
    if order.len() != dim {
        return Err(PlanError::OrderLength {
            len: order.len(),
            dim,
        });
    }
    let mut pos = vec![usize::MAX; dim];
    for (p, &i) in order.iter().enumerate() {
        if i >= dim {
            return Err(PlanError::OrderOutOfRange { pos: p, idx: i });
        }
        if pos[i] != usize::MAX {
            return Err(PlanError::OrderDuplicate { idx: i });
        }
        pos[i] = p;
    }
    Ok(pos)
}

/// Structural checks: permutation, unique children, parent-before-child (acyclic DAG),
/// location parents in `R \ {p(i)}`, and all of `R` before all of `C`.
pub fn validate_structure(
    dim: usize,
    order: &[usize],
    children: &[PlanChild],
) -> Result<(), PlanError> {
    let pos = order_positions(dim, order)?;
    let mut is_child = vec![false; dim];
    for ch in children {
        let (c, p) = (ch.child_idx, ch.parent_idx);
        for idx in [c, p] {
            if idx >= dim {
                return Err(PlanError::IndexOutOfRange { child: c, idx });
            }
        }
        if is_child[c] {
            return Err(PlanError::DuplicateChild { child: c });
        }
        is_child[c] = true;
        if pos[p] >= pos[c] {
            return Err(PlanError::ParentNotBefore {
                child: c,
                parent: p,
            });
        }
    }
    for ch in children {
        let c = ch.child_idx;
        for &a in &ch.loc_parents {
            if a >= dim {
                return Err(PlanError::IndexOutOfRange { child: c, idx: a });
            }
            if is_child[a] {
                return Err(PlanError::LocParentIsChild { child: c, loc: a });
            }
            if a == ch.parent_idx {
                return Err(PlanError::LocParentIsScaleParent { child: c, loc: a });
            }
        }
    }
    // R before C: once a child appears in `order`, no non-child may follow.
    let mut first_child: Option<usize> = None;
    for &i in order {
        match (is_child[i], first_child) {
            (true, None) => first_child = Some(i),
            (false, Some(c)) => return Err(PlanError::RAfterC { r: i, c }),
            _ => {}
        }
    }
    Ok(())
}

/// Validate a frozen plan. `Ok(())` means every invariant of `Cascade.FunnelTransform.Valid`
/// and `Cascade.MixtureValid` (weights) holds, with `Σ π_k = 1` up to `weight_tol`.
pub fn validate_frozen_plan(plan: &FrozenPlan) -> Result<(), PlanError> {
    validate_structure(plan.dim, &plan.order, &plan.children)?;
    for ch in &plan.children {
        if !(ch.sigma.is_finite() && ch.sigma > 0.0 && ch.alpha.is_finite()) {
            return Err(PlanError::BadScale {
                child: ch.child_idx,
            });
        }
    }
    if plan.pi_k.is_empty() {
        return Err(PlanError::NoCharts);
    }
    let mut sum = 0.0_f64;
    for (k, &w) in plan.pi_k.iter().enumerate() {
        if !(w.is_finite() && w > 0.0) {
            return Err(PlanError::BadWeight { k });
        }
        sum += w;
    }
    let tol = plan.weight_tol;
    if !(tol.is_finite() && tol >= 0.0 && (sum - 1.0).abs() <= tol) {
        return Err(PlanError::WeightSum);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn child(c: usize, p: usize, loc: &[usize]) -> PlanChild {
        PlanChild {
            child_idx: c,
            parent_idx: p,
            loc_parents: loc.to_vec(),
            sigma: 1.0,
            alpha: 0.5,
        }
    }

    /// Eight schools-like plan: R = {0, 1, 2}, C = {3, 4} with scale parent 0.
    fn good() -> FrozenPlan {
        FrozenPlan {
            dim: 5,
            order: vec![2, 0, 1, 4, 3],
            children: vec![child(3, 0, &[1]), child(4, 0, &[1, 2])],
            pi_k: vec![0.5, 0.3, 0.2],
            weight_tol: 1e-12,
        }
    }

    #[test]
    fn accepts_valid_plan() {
        assert_eq!(validate_frozen_plan(&good()), Ok(()));
        let empty = FrozenPlan {
            dim: 0,
            order: vec![],
            children: vec![],
            pi_k: vec![1.0],
            weight_tol: 0.0,
        };
        assert_eq!(validate_frozen_plan(&empty), Ok(()));
    }

    #[test]
    fn rejects_bad_order() {
        let mut p = good();
        p.order = vec![2, 0, 1, 4];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::OrderLength { len: 4, dim: 5 })
        );
        p.order = vec![2, 0, 1, 4, 5];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::OrderOutOfRange { pos: 4, idx: 5 })
        );
        p.order = vec![2, 0, 1, 4, 4];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::OrderDuplicate { idx: 4 })
        );
    }

    #[test]
    fn rejects_bad_children() {
        let mut p = good();
        p.children.push(child(3, 1, &[]));
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::DuplicateChild { child: 3 })
        );
        let mut p = good();
        p.children[0].parent_idx = 7;
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::IndexOutOfRange { child: 3, idx: 7 })
        );
    }

    #[test]
    fn rejects_cycles_and_late_parents() {
        let mut p = good();
        p.children[0].parent_idx = 3; // self-loop
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::ParentNotBefore {
                child: 3,
                parent: 3
            })
        );
        let mut p = good();
        p.children = vec![child(3, 4, &[]), child(4, 3, &[])]; // 2-cycle: 4 precedes 3, so 4 -> 3 fails
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::ParentNotBefore {
                child: 4,
                parent: 3
            })
        );
    }

    #[test]
    fn rejects_bad_loc_parents() {
        let mut p = good();
        p.children[0].loc_parents = vec![4];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::LocParentIsChild { child: 3, loc: 4 })
        );
        p.children[0].loc_parents = vec![0];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::LocParentIsScaleParent { child: 3, loc: 0 })
        );
    }

    #[test]
    fn rejects_r_after_c() {
        let mut p = good();
        p.order = vec![2, 0, 4, 1, 3];
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::RAfterC { r: 1, c: 4 })
        );
    }

    #[test]
    fn rejects_bad_scales_and_weights() {
        let mut p = good();
        p.children[1].sigma = 0.0;
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::BadScale { child: 4 })
        );
        p.children[1].sigma = f64::INFINITY;
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::BadScale { child: 4 })
        );
        p.children[1].sigma = 1.0;
        p.children[1].alpha = f64::NAN;
        assert_eq!(
            validate_frozen_plan(&p),
            Err(PlanError::BadScale { child: 4 })
        );
        let mut p = good();
        p.pi_k = vec![];
        assert_eq!(validate_frozen_plan(&p), Err(PlanError::NoCharts));
        p.pi_k = vec![0.5, 0.0, 0.5];
        assert_eq!(validate_frozen_plan(&p), Err(PlanError::BadWeight { k: 1 }));
        p.pi_k = vec![0.5, f64::NAN];
        assert_eq!(validate_frozen_plan(&p), Err(PlanError::BadWeight { k: 1 }));
        p.pi_k = vec![0.5, 0.4];
        assert_eq!(validate_frozen_plan(&p), Err(PlanError::WeightSum));
        p.weight_tol = 0.2;
        assert_eq!(validate_frozen_plan(&p), Ok(()));
        p.weight_tol = f64::NAN;
        assert_eq!(validate_frozen_plan(&p), Err(PlanError::WeightSum));
    }
}
