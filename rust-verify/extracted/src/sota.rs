//! Small validation models of the SOTA plan and pretrained NUTS after 46702a0.
//! Inputs are completed rounds, observed stop signals and already computed budget shares.

pub fn deo_edge_tries(rounds: usize, start: usize, edge: usize) -> usize {
    if edge & 1 == start & 1 {
        rounds.div_ceil(2)
    } else {
        rounds / 2
    }
}

pub fn next_parity(start: usize, completed: usize) -> usize {
    (start + completed) % 2
}

/// Weight the per-chunk rates by the actual number of attempts on this edge.
#[derive(Default)]
pub struct EdgePool {
    accepted: f64,
    attempts: usize,
}

impl EdgePool {
    pub fn record(&mut self, completed: usize, start: usize, edge: usize, rate: f64) {
        let n = deo_edge_tries(completed, start, edge);
        self.accepted += n as f64 * rate;
        self.attempts += n;
    }

    pub fn rate(&self) -> Option<f64> {
        (self.attempts > 0).then(|| self.accepted / self.attempts as f64)
    }
}

/// Automatic bridge selection only. An absent rate means insufficient evidence.
pub fn bridge_fallback(
    burn: usize,
    phase2: usize,
    completed: &[usize],
    min_swap: Option<f64>,
    cold_move: f64,
) -> bool {
    (phase2 > 0 && !completed.contains(&phase2))
        || (burn >= 4 && (min_swap.is_none_or(|r| r < 0.02) || cold_move < 0.02))
}

/// Model the search and the two transition loops. Each operation polls before and
/// after work. A one-shot stop must also prevent the next phase from starting.
#[derive(Debug, Default, PartialEq)]
pub struct NutsProgress {
    /// Includes an interrupted operation if the post-work poll stopped it.
    pub started: usize,
    pub search_committed: bool,
    pub retune_updates: usize,
    pub draws: usize,
}

pub fn nuts_until(
    retune: usize,
    draws: usize,
    mut should_stop: impl FnMut() -> bool,
) -> NutsProgress {
    let mut stopped = false;
    let mut poll_stop = || {
        stopped = stopped || should_stop();
        stopped
    };
    let mut progress = NutsProgress::default();
    let mut complete_step = || {
        if poll_stop() {
            return false;
        }
        progress.started += 1;
        !poll_stop()
    };
    progress.search_committed = complete_step();
    for _ in 0..retune {
        if !complete_step() {
            break;
        }
        progress.retune_updates += 1;
    }
    for _ in 0..draws {
        if !complete_step() {
            break;
        }
        progress.draws += 1;
    }
    progress
}

pub fn downstream_discovery_reserve(chains: u32) -> u64 {
    300 + 32 * u64::from(chains)
}

/// `share` is the integer evaluation share before capping. `full` includes the
/// stage-one affordability gate. Return zero when discovery would be skipped.
pub fn discovery_allowance(
    warm_left: u64,
    chains: u32,
    share: u64,
    full: bool,
    prewhitened: bool,
    expired: bool,
) -> u64 {
    if expired || (prewhitened && !full) {
        return 0;
    }
    let avail = warm_left.saturating_sub(downstream_discovery_reserve(chains));
    let allowance = if full {
        share.min(avail)
    } else {
        32.min(avail)
    };
    if allowance < 32 {
        0
    } else {
        allowance
    }
}

pub fn thin_for(
    allowance: u64,
    n: usize,
    cost: f64,
    time_left: f64,
    secs_per_eval: f64,
    headroom: f64,
) -> usize {
    let by_evals = headroom * allowance as f64 / (n as f64 * cost.max(1.0));
    let by_time = if secs_per_eval > 0.0 && time_left.is_finite() {
        (headroom * 0.9) * time_left / (secs_per_eval * n as f64 * cost.max(1.0))
    } else {
        f64::INFINITY
    };
    (by_evals.min(by_time).floor() as usize).clamp(1, 16)
}

/// Carry the transition count across chunk boundaries, including partial chunks.
pub struct Prefix {
    stride: usize,
    remaining: usize,
    seen: usize,
}

impl Prefix {
    pub fn new(stride: usize, n: usize) -> Self {
        assert!(stride > 0);
        Self {
            stride,
            remaining: n,
            seen: 0,
        }
    }

    pub fn retain(&mut self) -> bool {
        self.seen += 1;
        if self.seen % self.stride == 0 && self.remaining > 0 {
            self.remaining -= 1;
            return true;
        }
        false
    }
}

/// IID path X0..X3. Pay 2 + Xi before drawing X(i+1). A fourth step costs
/// at least eight in total. Compare the realized endpoint with stride one.
pub fn budget_seven(path: [bool; 4]) -> (bool, bool) {
    let mut left = 7;
    let mut completed = 0;
    let mut prefix = Prefix::new(1, 2);
    let mut second = false;
    for i in 0..3 {
        let cost = 2 + u8::from(path[i]);
        if left < cost {
            break;
        }
        left -= cost;
        completed += 1;
        if prefix.retain() {
            second = path[i + 1];
        }
    }
    (path[completed], second)
}

pub fn walnuts_cap_halvings(max_halvings: u8) -> u8 {
    max_halvings.min(10)
}

pub fn walnuts_dyadic_steps(k: u8) -> u32 {
    1_u32 << k
}

pub fn fold_inside_step(inside: bool, below_low: bool, above_high: bool) -> bool {
    if below_low {
        false
    } else if !inside && above_high {
        true
    } else {
        inside
    }
}

pub fn fold_peaks_step(peaks: usize, inside: bool, below_low: bool, above_high: bool) -> usize {
    if !below_low && !inside && above_high {
        peaks + 1
    } else {
        peaks
    }
}

pub fn separation_allowance(n: usize, planar: bool) -> u64 {
    (n + 14 * (n - 1)) as u64 * if planar { 1 } else { 2 }
}

/// Model `run_nuts_chain_with_pretrained_metric_and_hook_until` production rejection rollback:
/// an interrupted transition rolls `n_walnuts_reversibility_rejects` back to `prev_rejects`.
pub fn production_rejects_until(
    draws: usize,
    rejects_per_step: &[u64],
    mut should_stop: impl FnMut() -> bool,
) -> (usize, u64) {
    let mut stopped = false;
    let mut poll_stop = || {
        stopped = stopped || should_stop();
        stopped
    };
    let mut committed_draws = 0;
    let mut total_rejects = 0_u64;
    for step in 0..draws {
        if poll_stop() {
            break;
        }
        let prev_rejects = total_rejects;
        total_rejects += rejects_per_step.get(step).copied().unwrap_or(0);
        if poll_stop() {
            total_rejects = prev_rejects;
            break;
        }
        committed_draws += 1;
    }
    (committed_draws, total_rejects)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_parity_and_all_chunk_splits() {
        for p in 0..4 {
            for e in 0..8 {
                for r in 0..=96 {
                    let direct = (0..r).filter(|i| (p + i) % 2 == e % 2).count();
                    for a in 0..=r {
                        let mid = next_parity(p, a);
                        assert_eq!(next_parity(mid, r - a), (p + r) % 2);
                        assert_eq!(
                            deo_edge_tries(a, p, e) + deo_edge_tries(r - a, mid, e),
                            direct
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn bridge_uses_attempts_and_requires_evidence() {
        let mut pool = EdgePool::default();
        pool.record(1, 1, 0, 0.0);
        assert_eq!(pool.rate(), None);
        pool.record(5, 0, 0, 1.0);
        pool.record(2, 1, 0, 0.0);
        assert_eq!(pool.rate(), Some(0.75));
        assert!(bridge_fallback(6, 3, &[1, 2], pool.rate(), 0.9));
        assert!(bridge_fallback(6, 3, &[1, 3], None, 0.9));
        assert!(bridge_fallback(6, 3, &[1, 3], pool.rate(), 0.01));
        assert!(!bridge_fallback(6, 3, &[1, 3], Some(0.02), 0.02));
        assert!(!bridge_fallback(0, 0, &[], None, 0.0));
    }

    #[test]
    fn one_shot_stop_discards_in_flight_work() {
        for warm in 0..=6 {
            for draws in 0..=6 {
                let polls = 2 * (1 + warm + draws);
                for stop in 0..=polls {
                    let mut calls = 0;
                    let result = nuts_until(warm, draws, || {
                        calls += 1;
                        calls == stop + 1
                    });
                    assert_eq!(calls, polls.min(stop + 1));
                    let done = (stop / 2).saturating_sub(1);
                    assert_eq!(result.started, stop.div_ceil(2));
                    assert_eq!(result.search_committed, stop >= 2);
                    assert_eq!(result.retune_updates, done.min(warm));
                    assert_eq!(result.draws, done.saturating_sub(warm));
                }
            }
        }
    }

    #[test]
    fn reserve_and_stage_zero_boundaries() {
        for chains in [1, 4, 36, u32::MAX] {
            let reserve = 300 + 32 * u64::from(chains);
            for warm in [
                0,
                reserve - 1,
                reserve,
                reserve + 31,
                reserve + 32,
                reserve + 33,
                u64::MAX,
            ] {
                for share in [0, 31, 32, 100, u64::MAX] {
                    let avail = warm.saturating_sub(reserve);
                    let raw = discovery_allowance(warm, chains, share, false, false, false);
                    assert_eq!(raw, if avail >= 32 { 32 } else { 0 });
                    let full = discovery_allowance(warm, chains, share, true, true, false);
                    assert_eq!(
                        full,
                        if avail.min(share) >= 32 {
                            avail.min(share)
                        } else {
                            0
                        }
                    );
                    assert_eq!(
                        discovery_allowance(warm, chains, share, false, true, false),
                        0
                    );
                    assert_eq!(
                        discovery_allowance(warm, chains, share, true, false, true),
                        0
                    );
                }
            }
        }
    }

    #[test]
    fn thinning_prefix_survives_every_split() {
        assert_eq!(thin_for(1000, 10, 5.0, 2.0, 0.01, 0.8), 2);
        assert_eq!(thin_for(1000, 10, 5.0, 2.0, 0.0, 0.8), 16);
        assert_eq!(thin_for(0, 10, 5.0, 2.0, 0.0, 0.8), 1);
        for stride in 1..=16 {
            for split in 0..=80 {
                let mut prefix = Prefix::new(stride, 4);
                let mut kept = vec![];
                for chunk in [0..split, split..80] {
                    for i in chunk {
                        if prefix.retain() {
                            kept.push(i + 1);
                        }
                    }
                }
                assert_eq!(kept, [stride, 2 * stride, 3 * stride, 4 * stride]);
            }
        }
    }

    #[test]
    fn endpoint_bias_vs_fixed_second() {
        let mut counts = (0, 0);
        for bits in 0..16 {
            let path = std::array::from_fn(|i| bits & (1 << i) != 0);
            let (endpoint, fixed) = budget_seven(path);
            assert_eq!(fixed, path[2]);
            counts.0 += u8::from(endpoint);
            counts.1 += u8::from(fixed);
        }
        assert_eq!(counts, (10, 8));
    }

    #[test]
    fn walnuts_cap_and_fold_hysteresis_properties() {
        for m in 0..=u8::MAX {
            let k = walnuts_cap_halvings(m);
            assert!(k <= 10);
            let steps = walnuts_dyadic_steps(k);
            assert!(steps.is_power_of_two() && (1..=1024).contains(&steps));
        }
        // Deadband never splits a single ridge without dropping below the trough threshold.
        let mut inside = true;
        let mut peaks = 1;
        for hi in [true, false, true, false, false, true] {
            peaks = fold_peaks_step(peaks, inside, false, hi);
            inside = fold_inside_step(inside, false, hi);
        }
        assert_eq!((peaks, inside), (1, true));
        // Three separated peaks separated by two deep troughs trigger peaks == 3.
        let (mut peaks, mut inside) = (0, false);
        for (lo, hi) in [
            (false, true),
            (true, false),
            (false, true),
            (true, false),
            (false, true),
        ] {
            peaks = fold_peaks_step(peaks, inside, lo, hi);
            inside = fold_inside_step(inside, lo, hi);
        }
        assert_eq!((peaks, inside), (3, true));
        assert_eq!(separation_allowance(2, true), 16);
        assert_eq!(separation_allowance(2, false), 32);
    }

    #[test]
    fn interrupted_transition_rolls_back_reversibility_rejects() {
        let per_step = [2_u64, 5, 7, 11];
        for stop in 0..=9 {
            let mut calls = 0;
            let (done, rejects) = production_rejects_until(4, &per_step, || {
                calls += 1;
                calls == stop + 1
            });
            assert_eq!(done, (stop / 2).min(4));
            assert_eq!(rejects, per_step[..done].iter().sum::<u64>());
        }
    }
}
