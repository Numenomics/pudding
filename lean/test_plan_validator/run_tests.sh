#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BIN="$LEAN_DIR/.lake/build/bin/plan_validator"
FIX="$SCRIPT_DIR/fixtures"

if [ ! -x "$BIN" ]; then
  echo "ERROR: $BIN not found; build first with: cd lean && lake build plan_validator" >&2
  exit 1
fi

python3 - "$BIN" "$FIX" <<'PY'
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess
import sys
import time
from pathlib import Path

bin_path = sys.argv[1]
fix = Path(sys.argv[2])

t0 = time.monotonic()
tests = [
    # (label, args, expect_rc, expect_code_or_none)
    # 1. check-plan accepted
    ("plan: nested before", ["check-plan", str(fix / "plans/good_nested_before.json")], 0, None),
    ("plan: nested after", ["check-plan", str(fix / "plans/good_nested_after.json")], 0, None),
    ("plan: elim before", ["check-plan", str(fix / "plans/good_elim_before.json")], 0, None),
    ("plan: elim after", ["check-plan", str(fix / "plans/good_elim_after.json")], 0, None),
    ("plan: hmm before", ["check-plan", str(fix / "plans/good_hmm_before.json")], 0, None),
    ("plan: hmm after", ["check-plan", str(fix / "plans/good_hmm_after.json")], 0, None),
    ("plan: relative logZ (UpToConstant)", ["check-plan", str(fix / "plans/good_relative_logz.json")], 0, None),
    # 1b. check-plan negative drift
    ("plan reject: Drift A1 missing log_det", ["check-plan", str(fix / "plans/drift_a_missing_log_det.json")], 1, "DRIFT_A_MISSING_LOG_DET"),
    ("plan reject: Drift A2 unfrozen", ["check-plan", str(fix / "plans/drift_a_unfrozen.json")], 1, "DRIFT_A_UNFROZEN_TRANSPORT"),
    ("plan reject: Drift B BulkEss", ["check-plan", str(fix / "plans/drift_b_bulk_ess.json")], 1, "DRIFT_B_OUTSIDE_PROVED_COVERAGE"),
    ("plan reject: GuardedIndepChains research-only", ["check-plan", str(fix / "plans/research_only_guarded.json")], 1, "RESEARCH_ONLY_BASIN_MODE"),
    ("plan reject: Drift C law mismatch", ["check-plan", str(fix / "plans/drift_c_law_mismatch.json")], 1, "DRIFT_C_LAW_MISMATCH"),
    ("plan reject: NormTag UpToConstant -> ExactNorm BridgeLogZ", ["check-plan", str(fix / "plans/norm_not_exact.json")], 1, "NORM_PROVENANCE_NOT_EXACT"),
    ("plan reject: Drift D1 dependent support", ["check-plan", str(fix / "plans/drift_d1_dependent_support.json")], 1, "DRIFT_D_DEPENDENT_SUPPORT"),
    ("plan reject: Drift D2 basin after eliminate", ["check-plan", str(fix / "plans/drift_d2_basin_after_eliminate.json")], 1, "DRIFT_D_BASIN_AFTER_ELIMINATE"),
    ("plan reject: Drift D3 bounded elim", ["check-plan", str(fix / "plans/drift_d3_bounded_elim.json")], 1, "DRIFT_D_BOUNDED_ELIM_SUPPORT"),
    ("plan reject: Drift D3 hmm non-discrete", ["check-plan", str(fix / "plans/drift_d3_hmm_non_discrete.json")], 1, "DRIFT_D_HMM_NON_DISCRETE_SUPPORT"),
    ("plan reject: Drift E same-chain half-split", ["check-plan", str(fix / "plans/drift_e_same_chain_half_split.json")], 1, "DRIFT_E_SAME_CHAIN_HALF_SPLIT"),
    ("plan reject: strict deny_unknown_fields", ["check-plan", str(fix / "plans/bad_unknown_field.json")], 1, "PARSE_ERROR"),
    # 2. check-rewrite
    ("rewrite: nested pair (single file)", ["check-rewrite", str(fix / "rewrites/good_nested_pair.json")], 0, None),
    ("rewrite: nested (two files)", ["check-rewrite", str(fix / "plans/good_nested_before.json"), str(fix / "plans/good_nested_after.json")], 0, None),
    ("rewrite: DenseGp elim", ["check-rewrite", str(fix / "plans/good_elim_before.json"), str(fix / "plans/good_elim_after.json")], 0, None),
    ("rewrite: HMM elim", ["check-rewrite", str(fix / "plans/good_hmm_before.json"), str(fix / "plans/good_hmm_after.json")], 0, None),
    ("rewrite reject: target swap", ["check-rewrite", str(fix / "rewrites/bad_target_swap.json")], 1, "REWRITE_ESTIMAND_MISMATCH"),
    ("rewrite reject: mode downgrade", ["check-rewrite", str(fix / "rewrites/bad_mode_downgrade.json")], 1, "REWRITE_ESTIMAND_MISMATCH"),
    ("rewrite reject: norm flip", ["check-rewrite", str(fix / "rewrites/bad_norm_flip.json")], 1, "REWRITE_ESTIMAND_MISMATCH"),
    ("rewrite reject: base output norm flip", ["check-rewrite", str(fix / "rewrites/bad_base_norm_flip.json")], 1, "REWRITE_ESTIMAND_MISMATCH"),
    ("rewrite reject: relative BridgeLogZ chain-count drop", ["check-rewrite", str(fix / "rewrites/bad_bridge_chains_drop.json")], 1, "REWRITE_ESTIMAND_MISMATCH"),
    # 3. check-trace
    ("trace: full 10-step trace", ["check-trace", str(fix / "traces/good_full_trace.json")], 0, None),
    ("trace reject: batch_width OOB", ["check-trace", str(fix / "traces/bad_batch_width_oob.json")], 1, "TRACE_BATCH_WIDTH_OUT_OF_RANGE"),
    ("trace reject: rewrite after lowering", ["check-trace", str(fix / "traces/bad_rewrite_after_lowering.json")], 1, "TRACE_REWRITE_AFTER_LOWERING"),
    ("trace reject: elide lp on AdaptiveWalnuts", ["check-trace", str(fix / "traces/bad_elide_walnuts.json")], 1, "TRACE_ELIDE_LP_REQUIRES_HMC"),
    ("trace reject: state-dependent guard", ["check-trace", str(fix / "traces/bad_state_dep_guard.json")], 1, "TRACE_STATE_DEPENDENT_GUARD"),
    ("trace reject: unproved pos guard", ["check-trace", str(fix / "traces/bad_unproved_pos_guard.json")], 1, "TRACE_UNPROVED_DOMAIN_GUARD"),
    ("trace reject: arena write conflict", ["check-trace", str(fix / "traces/bad_arena_conflict.json")], 1, "TRACE_ARENA_WRITE_CONFLICT"),
    ("trace reject: moved buffer drift", ["check-trace", str(fix / "traces/bad_moved_buffer.json")], 1, "TRACE_ARENA_MOVED_BUFFER"),
    ("trace reject: clobbered read", ["check-trace", str(fix / "traces/bad_clobbered_read.json")], 1, "TRACE_ARENA_CLOBBERED_READ"),
    # 4. check-contract
    ("contract: full arena/freeze pipeline", ["check-contract", str(fix / "contracts/good_contract_full.json")], 0, None),
    ("contract reject: overlapping live alloc", ["check-contract", str(fix / "contracts/bad_overlapping_alloc.json")], 1, "CONTRACT_OVERLAPPING_LIVE_ALLOC"),
    ("contract reject: missing freeze", ["check-contract", str(fix / "contracts/bad_missing_freeze.json")], 1, "DRIFT_A_UNFROZEN_TRANSPORT"),
    ("contract reject: uninitialized read", ["check-contract", str(fix / "contracts/bad_uninit_read.json")], 1, "CONTRACT_UNINITIALIZED_READ"),
    ("contract reject: norm not exact", ["check-contract", str(fix / "contracts/bad_norm_not_exact.json")], 1, "NORM_PROVENANCE_NOT_EXACT"),
    # 5. check-walnuts
    ("walnuts: 29-case differential batch (k < 32)", ["check-walnuts", str(fix / "diffref/walnuts_good_batch.json")], 0, None),
    ("walnuts reject: drifted cap_halvings", ["check-walnuts", str(fix / "diffref/walnuts_bad_mismatch.json")], 1, "WALNUTS_DIFF_MISMATCH"),
    ("walnuts reject: missing expected field", ["check-walnuts", str(fix / "diffref/walnuts_bad_missing_expected.json")], 1, "PARSE_ERROR"),
    ("walnuts reject: rev_errors length != k", ["check-walnuts", str(fix / "diffref/walnuts_bad_rev_len_mismatch.json")], 1, "PARSE_ERROR"),
    ("walnuts reject: shift overflow k >= 32", ["check-walnuts", str(fix / "diffref/walnuts_bad_shift_overflow.json")], 1, "PARSE_ERROR"),
    ("walnuts reject: empty batch", ["check-walnuts", str(fix / "diffref/walnuts_bad_empty_batch.json")], 1, "PARSE_ERROR"),
    ("walnuts reject: empty array", ["check-walnuts", str(fix / "diffref/bad_empty_array.json")], 1, "PARSE_ERROR"),
    # 6. check-cert
    ("cert: 10-case exact-norm admission batch", ["check-cert", str(fix / "diffref/cert_good_batch.json")], 0, None),
    ("cert reject: Normal on Positive", ["check-cert", str(fix / "diffref/cert_bad_normal_positive.json")], 1, "CERT_ADMISSION_MISMATCH"),
    ("cert reject: Uniform on Bounded", ["check-cert", str(fix / "diffref/cert_bad_uniform_admitted.json")], 1, "CERT_ADMISSION_MISMATCH"),
    ("cert reject: batch missing expected_admitted", ["check-cert", str(fix / "diffref/cert_bad_missing_expected.json")], 1, "PARSE_ERROR"),
    ("cert reject: standalone missing expected_admitted", ["check-cert", str(fix / "diffref/cert_bad_standalone_missing_expected.json")], 1, "PARSE_ERROR"),
    ("cert reject: empty batch", ["check-cert", str(fix / "diffref/cert_bad_empty_batch.json")], 1, "PARSE_ERROR"),
    ("cert reject: empty array", ["check-cert", str(fix / "diffref/bad_empty_array.json")], 1, "PARSE_ERROR"),
    # 7. check-structural
    ("structural: 32-case v0.10.0 structural rewrite batch", ["check-structural", str(fix / "diffref/structural_good_batch.json")], 0, None),
    ("structural reject: drifted helmert reduced_dim", ["check-structural", str(fix / "diffref/structural_bad_mismatch.json")], 1, "STRUCTURAL_DIFF_MISMATCH"),
    ("structural reject: drifted conjugate redraw family", ["check-structural", str(fix / "diffref/structural_bad_redraw_mismatch.json")], 1, "STRUCTURAL_DIFF_MISMATCH"),
    ("structural reject: batch missing expected_admitted", ["check-structural", str(fix / "diffref/structural_bad_missing_expected.json")], 1, "PARSE_ERROR"),
    ("structural reject: standalone missing expected_reduced_dim", ["check-structural", str(fix / "diffref/structural_bad_standalone_missing_expected.json")], 1, "PARSE_ERROR"),
    ("structural reject: strict deny_unknown_fields", ["check-structural", str(fix / "diffref/structural_bad_unknown_field.json")], 1, "PARSE_ERROR"),
    ("structural reject: empty batch", ["check-structural", str(fix / "diffref/structural_bad_empty_batch.json")], 1, "PARSE_ERROR"),
    ("structural reject: empty array", ["check-structural", str(fix / "diffref/bad_empty_array.json")], 1, "PARSE_ERROR"),
    # 8. check-sampler-gates
    ("sampler-gates: 14-case v0.10.0 ESS+ASIS & OmelyanMn2 batch", ["check-sampler-gates", str(fix / "diffref/sampler_gates_good_batch.json")], 0, None),
    ("sampler-gates: 12-case v0.11.0 target_ess_gate batch", ["check-sampler-gates", str(fix / "diffref/target_ess_gate_good_batch.json")], 0, None),
    ("sampler-gates reject: drifted ESS+ASIS sharpness threshold", ["check-sampler-gates", str(fix / "diffref/sampler_gates_bad_mismatch.json")], 1, "SAMPLER_GATE_DIFF_MISMATCH"),
    ("sampler-gates reject: drifted target_ess_gate peeking verdict", ["check-sampler-gates", str(fix / "diffref/target_ess_gate_bad_mismatch.json")], 1, "SAMPLER_GATE_DIFF_MISMATCH"),
    ("sampler-gates reject: drifted target_ess_gate receipt tag", ["check-sampler-gates", str(fix / "diffref/target_ess_gate_bad_tag_mismatch.json")], 1, "SAMPLER_GATE_DIFF_MISMATCH"),
    ("sampler-gates reject: missing expected_kernel", ["check-sampler-gates", str(fix / "diffref/sampler_gates_bad_missing_expected.json")], 1, "PARSE_ERROR"),
    ("sampler-gates reject: strict deny_unknown_fields", ["check-sampler-gates", str(fix / "diffref/sampler_gates_bad_unknown_field.json")], 1, "PARSE_ERROR"),
    ("sampler-gates reject: empty batch", ["check-sampler-gates", str(fix / "diffref/sampler_gates_bad_empty_batch.json")], 1, "PARSE_ERROR"),
    ("sampler-gates reject: empty array", ["check-sampler-gates", str(fix / "diffref/bad_empty_array.json")], 1, "PARSE_ERROR"),
    # 9. check-sbi (.numsbi/v1 & sbi-diffref/v1)
    ("sbi: valid Vulkan JetCouplingViT", ["check-sbi", str(fix / "sbi/good_vulkan_jet_vit.json")], 0, None),
    ("sbi: valid CPU f64 Prism portfolio", ["check-sbi", str(fix / "sbi/good_cpu_prism.json")], 0, None),
    ("sbi: valid CUDA UHFM PosteriorSampler", ["check-sbi", str(fix / "sbi/good_cuda_uhfm_sampler.json")], 0, None),
    ("sbi: valid exact 3x parity boundary + scalar tensor", ["check-sbi", str(fix / "sbi/good_exact_3x_parity_boundary.json")], 0, None),
    ("sbi: 14-case differential batch", ["check-sbi", str(fix / "sbi/sbi_good_batch.json")], 0, None),
    ("sbi reject: sm120 silent TF32", ["check-sbi", str(fix / "sbi/bad_sm120_silent_tf32.json")], 1, "NUMSBI_INADMISSIBLE_GPU_CONFIG"),
    ("sbi reject: sm120 shared autotune", ["check-sbi", str(fix / "sbi/bad_sm120_shared_autotune.json")], 1, "NUMSBI_INADMISSIBLE_GPU_CONFIG"),
    ("sbi reject: UHFM claims NormalizedPosterior", ["check-sbi", str(fix / "sbi/bad_uhfm_claims_normalized.json")], 1, "NUMSBI_CAPABILITY_MISMATCH"),
    ("sbi reject: live burn#6140 parity failure", ["check-sbi", str(fix / "sbi/bad_parity_exceeds_floor.json")], 1, "NUMSBI_PARITY_EVIDENCE_FAILED"),
    ("sbi reject: causal self-loop", ["check-sbi", str(fix / "sbi/bad_causal_self_loop.json")], 1, "GRAPH_IR_INVALID_CAUSAL_EDGES"),
    ("sbi reject: uncovered coupling schedule", ["check-sbi", str(fix / "sbi/bad_uncovered_coupling.json")], 1, "GRAPH_IR_COUPLING_UNCOVERED_COORD"),
    ("sbi reject: insufficient inversion depth", ["check-sbi", str(fix / "sbi/bad_insufficient_depth.json")], 1, "GRAPH_IR_INSUFFICIENT_INVERSION_DEPTH"),
    ("sbi reject: Prism inconsistent log_weights", ["check-sbi", str(fix / "sbi/bad_prism_log_weight.json")], 1, "NUMSBI_INCONSISTENT_LOG_WEIGHT"),
    ("sbi reject: Prism unnormalized simplex [1.00009]", ["check-sbi", str(fix / "sbi/bad_prism_unnormalized_simplex.json")], 1, "NUMSBI_UNNORMALIZED_SIMPLEX"),
    ("sbi reject: Prism fabricated member body", ["check-sbi", str(fix / "sbi/bad_prism_fabricated_member.json")], 1, "PARSE_ERROR"),
    ("sbi reject: Prism string inside Vec<f64> weight array", ["check-sbi", str(fix / "sbi/bad_prism_nonnumeric_vec.json")], 1, "PARSE_ERROR"),
    ("sbi reject: GraphIr tensor shape u64 checked_mul overflow", ["check-sbi", str(fix / "sbi/bad_tensor_shape_overflow.json")], 1, "NUMSBI_NONFINITE_WEIGHTS"),
    ("sbi reject: Unicode NBSP-only provenance artifact_id", ["check-sbi", str(fix / "sbi/bad_unicode_ws_id.json")], 1, "NUMSBI_MISSING_PROVENANCE"),
    ("sbi reject: Sampler insufficient inversion depth", ["check-sbi", str(fix / "sbi/bad_sampler_insufficient_depth.json")], 1, "GRAPH_IR_INSUFFICIENT_INVERSION_DEPTH"),
    ("sbi reject: batch verdict mismatch", ["check-sbi", str(fix / "sbi/sbi_bad_mismatch.json")], 1, "SBI_DIFF_MISMATCH"),
    ("sbi reject: empty batch", ["check-sbi", str(fix / "sbi/sbi_bad_empty_batch.json")], 1, "PARSE_ERROR"),
    # 10. check-sbi-policy (sbi-policy/v1 & sbi-policy-diffref/v1)
    ("sbi-policy: valid 64D High-D flow policy", ["check-sbi-policy", str(fix / "sbi_policy/good_highd_64d_flow.json")], 0, None),
    ("sbi-policy: valid Huginn looped conditioner", ["check-sbi-policy", str(fix / "sbi_policy/good_huginn_loop.json")], 0, None),
    ("sbi-policy: valid sequence_1d Abelian Gilbert RoPE", ["check-sbi-policy", str(fix / "sbi_policy/good_seq_abelian_gilbert_rope.json")], 0, None),
    ("sbi-policy: valid Self-Consistency normalized flow", ["check-sbi-policy", str(fix / "sbi_policy/good_nonfm_self_consistency.json")], 0, None),
    ("sbi-policy: 16-case differential batch", ["check-sbi-policy", str(fix / "sbi_policy/sbi_policy_good_batch.json")], 0, None),
    ("sbi-policy: valid frozen MCMC/SMC escalation", ["check-sbi-policy", str(fix / "sbi_policy/good_escalation_mcmc_frozen.json")], 0, None),
    ("sbi-policy: valid PSIS reweight (k_hat=0.62)", ["check-sbi-policy", str(fix / "sbi_policy/good_escalation_psis_reweight.json")], 0, None),
    ("sbi-policy: valid defensive TSNPE round (beta=0.10)", ["check-sbi-policy", str(fix / "sbi_policy/good_escalation_tsnpe_defensive.json")], 0, None),
    ("sbi-policy reject: unfrozen transport in MCMC escalation", ["check-sbi-policy", str(fix / "sbi_policy/bad_escalation_unfrozen_mcmc.json")], 1, "ESCALATION_MCMC_UNFROZEN_TRANSPORT"),
    ("sbi-policy reject: light-tailed base on heavy-tailed target", ["check-sbi-policy", str(fix / "sbi_policy/bad_escalation_light_base_heavy_target.json")], 1, "ESCALATION_LIPSCHITZ_BARRIER_LIGHT_BASE"),
    ("sbi-policy reject: PSIS reweight above k_hat=0.70", ["check-sbi-policy", str(fix / "sbi_policy/bad_escalation_high_khat_psis.json")], 1, "ESCALATION_PSIS_KHAT_EXCEEDS_70"),
    ("sbi-policy reject: zero defensive beta in TSNPE", ["check-sbi-policy", str(fix / "sbi_policy/bad_escalation_zero_beta_tsnpe.json")], 1, "ESCALATION_TSNPE_ZERO_DEFENSIVE_BETA"),
    ("sbi-policy: valid Schur-residual masked flow", ["check-sbi-policy", str(fix / "sbi_policy/good_mask_cond_schur_flow.json")], 0, None),
    ("sbi-policy: valid Simformer PosteriorSampler", ["check-sbi-policy", str(fix / "sbi_policy/good_mask_cond_simformer_sampler.json")], 0, None),
    ("sbi-policy reject: overlapping target/cond masks", ["check-sbi-policy", str(fix / "sbi_policy/bad_mask_cond_overlap.json")], 1, "MASK_COND_OVERLAPPING_TARGET_AND_COND"),
    ("sbi-policy reject: empty target mask", ["check-sbi-policy", str(fix / "sbi_policy/bad_mask_cond_empty_target.json")], 1, "MASK_COND_EMPTY_TARGET"),
    ("sbi-policy reject: Simformer claims normalized_posterior", ["check-sbi-policy", str(fix / "sbi_policy/bad_mask_cond_simformer_normalized.json")], 1, "MASK_COND_SIMFORMER_MUST_BE_SAMPLER"),
    ("sbi-policy reject: encoder leaks unobserved entries", ["check-sbi-policy", str(fix / "sbi_policy/bad_mask_cond_unobserved_leak.json")], 1, "MASK_COND_UNOBSERVED_LEAKAGE"),
    ("sbi-policy reject: unmixed 64D coupling", ["check-sbi-policy", str(fix / "sbi_policy/bad_highd_unmixed_coupling.json")], 1, "HIGHD_MISSING_CROSS_BLOCK_MIXING"),
    ("sbi-policy reject: saturated bounded tanh clamp", ["check-sbi-policy", str(fix / "sbi_policy/bad_highd_saturated_tanh.json")], 1, "HIGHD_SCALE_CLAMP_SATURATION"),
    ("sbi-policy reject: Stage-0 evaluation split leakage", ["check-sbi-policy", str(fix / "sbi_policy/bad_highd_stage0_eval_leak.json")], 1, "HIGHD_STAGE0_SPLIT_LEAKAGE"),
    ("sbi-policy reject: Huginn stochastic eval halting", ["check-sbi-policy", str(fix / "sbi_policy/bad_huginn_stochastic_eval.json")], 1, "HUGINN_STOCHASTIC_EVAL_HALTING"),
    ("sbi-policy reject: positional RoPE on exchangeable_set", ["check-sbi-policy", str(fix / "sbi_policy/bad_modality_rope_on_set.json")], 1, "MODALITY_POSITIONAL_ON_EXCHANGEABLE_SET"),
    ("sbi-policy reject: CMF claims normalized_posterior", ["check-sbi-policy", str(fix / "sbi_policy/bad_nonfm_cmf_normalized.json")], 1, "NONFM_CMF_MUST_BE_SAMPLER"),
    ("sbi-policy reject: Hybrid Ratio base KL > ceiling", ["check-sbi-policy", str(fix / "sbi_policy/bad_nonfm_hybrid_high_kl.json")], 1, "NONFM_HYBRID_RATIO_HIGH_BASE_KL"),
    ("sbi-policy reject: raw EqM on multimodal Bayesian target", ["check-sbi-policy", str(fix / "sbi_policy/bad_nonfm_raw_eqm_multimodal.json")], 1, "NONFM_RAW_EQM_FORBIDDEN_ON_MULTIMODAL_BAYESIAN"),
    ("sbi-policy reject: strict deny_unknown_fields", ["check-sbi-policy", str(fix / "sbi_policy/bad_unknown_field.json")], 1, "PARSE_ERROR"),
    ("sbi-policy reject: batch verdict mismatch", ["check-sbi-policy", str(fix / "sbi_policy/sbi_policy_bad_mismatch.json")], 1, "SBI_POLICY_DIFF_MISMATCH"),
]

def run_one(case):
    label, args, expect_rc, expect_code = case
    proc = subprocess.run([bin_path, *args], capture_output=True, text=True)
    if proc.returncode != expect_rc:
        return f"FAIL [{label}]: expected exit {expect_rc}, got {proc.returncode}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}\n"
    try:
        receipt = json.loads(proc.stdout)
    except Exception as exc:
        return f"FAIL [{label}]: invalid JSON stdout ({exc}):\n{proc.stdout}\n"

    status = receipt.get("status")
    expected_status = "ACCEPTED" if expect_rc == 0 else "REJECTED"
    if status != expected_status or status == "VERIFIED":
        return f"FAIL [{label}]: expected status={expected_status!r}, got {status!r}\n"

    for key in ("proved_if_assumptions_hold", "assumed", "claimed_by_optimizer", "errors"):
        if key not in receipt or not isinstance(receipt[key], list):
            return f"FAIL [{label}]: receipt missing required list key {key!r}\n"

    if expect_code is not None:
        codes = [e.get("code") for e in receipt["errors"]]
        if expect_code not in codes:
            return f"FAIL [{label}]: expected error code {expect_code!r}, got {codes!r}\n"
    return None

with ThreadPoolExecutor(max_workers=8) as pool:
    failures = [err for err in pool.map(run_one, tests) if err is not None]

if failures:
    for err in failures:
        sys.stderr.write(err)
    sys.exit(1)

elapsed = time.monotonic() - t0
print(f"PASS: all {len(tests)} plan_validator fixture checks passed in {elapsed:.3f}s")
PY
