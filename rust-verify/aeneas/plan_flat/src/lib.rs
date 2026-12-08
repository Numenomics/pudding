//! Experiment: the integer part of `extracted/src/plan.rs::validate_structure`, rewritten so
//! that Charon + Aeneas accept it (one loop per function, no `return` from nested loops, no
//! `f64`, flat index arrays instead of `Vec<PlanChild>`). Same checks, same order.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanError {
    OrderLength,
    OrderOutOfRange,
    OrderDuplicate,
    IndexOutOfRange,
    DuplicateChild,
    ParentNotBefore,
    LocParentIsChild,
    LocParentIsScaleParent,
    RAfterC,
}

/// `pos[i]` = position of `i` in `order`, or `Err` if `order` is not a permutation of `0..dim`.
pub fn order_positions(dim: usize, order: &[usize]) -> Result<Vec<usize>, PlanError> {
    if order.len() != dim {
        return Err(PlanError::OrderLength);
    }
    let mut pos = vec![usize::MAX; dim];
    let mut p = 0;
    while p < order.len() {
        let i = order[p];
        if i >= dim {
            return Err(PlanError::OrderOutOfRange);
        }
        if pos[i] != usize::MAX {
            return Err(PlanError::OrderDuplicate);
        }
        pos[i] = p;
        p += 1;
    }
    Ok(pos)
}

/// Children `(child_idx[j], parent_idx[j])`: range, uniqueness, parent before child.
pub fn check_children(
    dim: usize,
    pos: &[usize],
    child_idx: &[usize],
    parent_idx: &[usize],
) -> Result<Vec<bool>, PlanError> {
    let mut is_child = vec![false; dim];
    let mut j = 0;
    while j < child_idx.len() && j < parent_idx.len() {
        let c = child_idx[j];
        let p = parent_idx[j];
        if c >= dim || p >= dim || pos.len() != dim {
            return Err(PlanError::IndexOutOfRange);
        }
        if is_child[c] {
            return Err(PlanError::DuplicateChild);
        }
        is_child[c] = true;
        if pos[p] >= pos[c] {
            return Err(PlanError::ParentNotBefore);
        }
        j += 1;
    }
    Ok(is_child)
}

/// Location-parent edges `(loc_owner[e] -> loc_parent[e])`, with `loc_owner[e]` an index into
/// the children arrays.
pub fn check_loc_parents(
    dim: usize,
    is_child: &[bool],
    parent_idx: &[usize],
    loc_owner: &[usize],
    loc_parent: &[usize],
) -> Result<(), PlanError> {
    let mut e = 0;
    while e < loc_owner.len() && e < loc_parent.len() {
        let j = loc_owner[e];
        let a = loc_parent[e];
        if a >= dim || a >= is_child.len() || j >= parent_idx.len() {
            return Err(PlanError::IndexOutOfRange);
        }
        if is_child[a] {
            return Err(PlanError::LocParentIsChild);
        }
        if a == parent_idx[j] {
            return Err(PlanError::LocParentIsScaleParent);
        }
        e += 1;
    }
    Ok(())
}

/// All of `R` before all of `C`.
pub fn check_r_before_c(order: &[usize], is_child: &[bool]) -> Result<(), PlanError> {
    let mut seen_child = false;
    let mut p = 0;
    while p < order.len() {
        let i = order[p];
        if i >= is_child.len() {
            return Err(PlanError::IndexOutOfRange);
        }
        if is_child[i] {
            seen_child = true;
        } else if seen_child {
            return Err(PlanError::RAfterC);
        }
        p += 1;
    }
    Ok(())
}

pub fn validate_structure_flat(
    dim: usize,
    order: &[usize],
    child_idx: &[usize],
    parent_idx: &[usize],
    loc_owner: &[usize],
    loc_parent: &[usize],
) -> Result<(), PlanError> {
    let pos = order_positions(dim, order)?;
    let is_child = check_children(dim, &pos, child_idx, parent_idx)?;
    check_loc_parents(dim, &is_child, parent_idx, loc_owner, loc_parent)?;
    check_r_before_c(order, &is_child)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn flat_matches_examples() {
        assert_eq!(validate_structure_flat(5, &[2, 0, 1, 4, 3], &[3, 4], &[0, 0], &[0, 1, 1], &[1, 1, 2]), Ok(()));
        assert_eq!(validate_structure_flat(5, &[2, 0, 1, 4, 3], &[3, 4], &[4, 3], &[], &[]), Err(PlanError::ParentNotBefore));
        assert_eq!(validate_structure_flat(5, &[2, 0, 4, 1, 3], &[3, 4], &[0, 0], &[], &[]), Err(PlanError::RAfterC));
    }
}
