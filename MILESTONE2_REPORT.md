# Cascade v5.4 Milestone 2: Tempered SMC, Suwa–Todo Pool & Delayed Acceptance

**Result.** All **26** frozen Milestone 2 target statements are proved with zero `sorry`, zero custom axioms, and zero native code—bringing the repository total to **69 proved theorems + 11 anti-vacuity witnesses = 80 audited declarations**, every single one depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. Pilot `Spec.lean` is untouched (`git diff fa9323d -- lean/Cascade/Spec.lean` is empty). `Milestone2Spec.lean` was frozen at `020eb12`, with two logged `ℝ≥0∞` finiteness amendments (`M2-F1` at `6853a98` and `M2-F2` at `f787d35`) backed by machine-checked counterexamples; `git diff f787d35 -- lean/Cascade/Milestone2Spec.lean` is empty.

In parallel, Pilot Findings **F-1**, **F-2**, and **F-6** were fixed in `Numenomics/numenomics` (branch `fix/pudding-f1-f2-f6`, commit `abf98cb`), verified by 9 new unit tests, clean `cargo clippy -- -D warnings`, and 223 passing tests across both parallel and `--no-default-features` WASM-clean builds.

- **Source pin:** `Numenomics/numenomics@29cee04` (`v0.2.0` / `main`)
- **Toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`)
- **Spec freeze:** `020eb12` (amended at `6853a98` for M2-F1 and `f787d35` for M2-F2)

---

## 1. Verified Theorem Inventory (26 Milestone 2 Theorems)

All statements hold for arbitrary finite dimension `d : ℕ` and arbitrary particle/pool sizes.

### Slice 1 — `∇ log q_0`, Leapfrog, & Single-/Multi-Chart SMC HMC (`lean/Cascade/Leapfrog.lean`, 1,064 LOC)

| Theorem | Statement | Rust Correspondence (`cascade.rs`) |
|---|---|---|
| `gradLogQ0_eq` | `HasFDerivAt (log ∘ q0 charts)` equals the exact responsibility-weighted gradient `gradLogQ0` pushed through `L_k⁻¹ᵀ` | `DefensiveMixture::log_density_and_grad_with_scratch` (`:739–896`) |
| `chartResp_valid` | Student-`t_3` chart responsibilities satisfy `r_k(z) > 0` and `∑_k r_k(z) = 1` | `chart_log_responsibilities_from_q` (`:924–937`) |
| `leapfrog_volume_preserving` | `n`-step diagonal-preconditioned leapfrog `Φ_n` is a `C¹` bijection with `\|det DΦ_n\| = 1` everywhere | `smc_hmc_step` (`:1754–1819`) |
| `leapfrog_reversible` | `R ∘ Φ_n ∘ R ∘ Φ_n = id` under momentum flip `R(q, p) = (q, -p)` | `smc_hmc_step` (`:1754–1819`) |
| `hmc_mh_invariant` | Any `C¹` volume-preserving involutive proposal with standard normal momentum leaves `ρ(z) dz` invariant (`∀ z, ρ z ≠ ⊤`) | `smc_hmc_step` MH step (`:1827–1839`) |
| `smc_single_chart_hmc_invariant` | Single-chart `smc_hmc_step` leaves tempered density `γ_β(z) = q_0(z)^{1-β} γ(z)^β` invariant for every `β, ε, s, n` | `smc_hmc_step` single-chart path (`:1717–1840`) |
| `smc_multichart_aux_hmc_invariant` | Multi-chart auxiliary-chart HMC (Gibbs draw `k ~ r(·\|z)` + whitened leapfrog in `w = L_k⁻¹(z - μ_k)` + MH targeting `ρ(z) r_k(z)`) leaves `ρ(z) dz` invariant | `smc_hmc_step` multi-chart path (`:1580–1715`) |

### Slice 2 — Systematic & Chart-Sorted Resampling, Waste-Free SMC, & Feynman–Kac `Ẑ` (`lean/Cascade/TemperedSmc.lean`, 487 LOC)

| Theorem | Statement | Rust Correspondence (`cascade.rs`) |
|---|---|---|
| `systematic_resample_total_count` | `∑_i N_i(u_0) = n_out` for every `u_0 ∈ [0, 1/n_out)` | `systematic_resample_n_indices` (`:1844–1879`) |
| `systematic_resample_stratified_bounds` | `⌊n_out w_i⌋ ≤ N_i(u_0) ≤ ⌈n_out w_i⌉` for every `i` and `u_0 ∈ [0, 1/n_out)` | `systematic_resample_n_indices` (`:1868–1878`) |
| `systematic_resample_unbiased` | `𝔼[N_i] = n_out · w_i` under `u_0 ~ Unif[0, 1/n_out)` | `systematic_resample_n_indices` |
| `chart_sorted_resample_unbiased` | Arbitrary permutation `σ` before systematic resampling preserves `𝔼[N_i^σ] = n_out · w_i` | `chart_sorted_resample_indices_from_positions` (`:1885–1926`) |
| `waste_free_preserves_invariant` | Retaining all `P` states `[X_0, …, X_{P-1}]` (`P = 3`) preserves `μ`-invariance | `mutate_smc_prod_triplet_with_key` (`:2603–2659`) |
| `feynman_kac_step_unbiased` | One-step reweight (`W' = W · mean G`), unbiased resampling, and `μ_next`-invariant mutation maps a `γ_prev`-unbiased pool to a `γ_next`-unbiased pool (`∀ x, G x ≠ ⊤`) | `smc_prod_reweight_and_resample_waste_free` (`:2495–2524`) |
| `tempered_smc_zhat_unbiased` | Multi-stage induction across any frozen monotone ladder `0 = β_0 ≤ … ≤ β_T = 1` gives exact `𝔼[Ẑ_T] = ∫ γ` | `run_tempered_smc_prod_local` (`:2681–2754`) |

### Slice 3 — Suwa–Todo (2010) & Route F Pool-MCMC (`lean/Cascade/SuwaTodo.lean`, 582 LOC)

| Theorem | Statement | Rust Correspondence (`cascade.rs`) |
|---|---|---|
| `suwa_todo_row_sum` | Row-sum stochasticity `∑_j v_{i → j} = w_i` | `suwa_todo_select_from_with_tie_break` (`:3373–3474`) |
| `suwa_todo_global_balance` | Column-sum global balance `∑_i v_{i → j} = w_j` | `suwa_todo_select_from_with_tie_break` (`:3451–3473`) |
| `suwa_todo_zero_rejection` | `v_{i → i} = 0` for all `i ≠ 0` and `v_{0 → 0} = max(0, 2 w_0 - 1)` | Suwa–Todo (2010) optimality |
| `suwa_todo_rejection_free` | Whenever `w_max ≤ 1/2`, every state has zero self-transition flow | Suwa–Todo (2010) |
| `suwa_todo_closed_form` | Interval-shift measure `stFlow` equals the wrapped closed-form formula `stClosedForm` | Suwa–Todo (2010) Eq. (7) |
| `suwa_todo_pool_mcmc_invariant` | Any permutation-equivariant finite pool kernel satisfying global balance for `W(z) = γ(z) / q_0(z)` leaves `π(dz) ∝ γ(z) dz` invariant | `run_suwa_todo_pool_chain_with_progress` (`:3574–3621`) |

### Slice 4 — Delayed-Acceptance Harmonic-Oscillator pCN & Speculative Parallel DA (`lean/Cascade/DelayedAcceptance.lean`, 647 LOC)

| Theorem | Statement | Rust Correspondence (`cascade.rs`) |
|---|---|---|
| `ho_rotation_volume_preserving` | `Ψ_t` is a `C^∞` bijection of `ℝ^d × ℝ^d` with `\|det DΨ_t\| = 1` | `run_delayed_acceptance_chain` (`:2879–2883`) |
| `ho_rotation_energy_and_reversible` | `Ψ_t` preserves `‖z - c‖² + ‖p‖²` and `R ∘ Ψ_t ∘ R ∘ Ψ_t = id` | `run_delayed_acceptance_chain` (`:2879–2883`) |
| `da_fixed_angle_invariant` | Fixed-angle DA-HMC step leaves `exp(ℓ(z)) dz` invariant | `run_delayed_acceptance_chain` (`:2876–2896`) |
| `da_random_angle_invariant` | Random-angle DA-HMC step (`t ~ μ_t` independent of `(z, p)`) leaves `exp(ℓ(z)) dz` invariant | `run_delayed_acceptance_chain` (`:2878`) |
| `speculative_da_bit_identical` | Speculative reject-branch mini-batch DA outputs the exact same draw list & final state as sequential DA for every batch size `b ≥ 1` | `run_delayed_acceptance_chain_speculative` (`:3041–3123`) |
| `speculative_da_error_equiv` | Speculative DA with `Except ε` error propagation (ignoring errors after an earlier accept) returns the exact same `Except ε (List α × α)` as sequential DA | `run_delayed_acceptance_chain_speculative` (`:3097–3122`) |

### Anti-Vacuity Witnesses (`lean/Cascade/Milestone2Sanity.lean`, 84 LOC)
`suwa_weights_rej_free`, `suwa_weights_rej_free_le_half`, `suwa_weights_heavy`, `pool_unbiased_nontrivial` (every `d`), and `ladder2_valid` verify non-vacuity of all Milestone 2 preconditions.

---

## 2. Spec & Code Findings

| # | Finding | Severity | Resolution / Status |
|---|---|---|---|
| M2-F1 | `feynman_kac_step_unbiased` in `020eb12` omitted `∀ x, G x ≠ ⊤`. On `α = Unit, G ≡ ⊤`, `ℝ≥0∞` arithmetic gives `⊤ * ⊤⁻¹ = 0 ≠ ⊤` (machine-checked counterexample). | spec precision | Logged & amended at `6853a98` (real `ENNReal.ofReal` SMC potentials are always finite). |
| M2-F2 | `hmc_mh_invariant` and `smc_multichart_aux_hmc_invariant` in `020eb12` omitted `∀ z, ρ z ≠ ⊤`. When `ρ = ⊤` on a set exchanged with a finite-density set, `a / ⊤ = 0` breaks detailed balance (machine-checked counterexample). | spec precision | Logged & amended at `f787d35` (real `ENNReal.ofReal` densities are always finite). |
| M2-F3 | `smc_reweight_and_select_ancestors` (`cascade.rs:2442–2455`) aborts with `OracleError::DomainError` if all `n_ancestors ≥ 8` resample to 1 distinct ancestor. Dropping aborted runs from replicate averages conditions on survival and introduces a tiny conditioning bias relative to exact Feynman–Kac `𝔼[Ẑ_T] = Z` (unlike treating extinction as `Ẑ = 0`). | informational | Documented; exact unbiasedness holds when runs are not post-hoc filtered by ancestor diversity. |
| M2-F4 | While implementing `FrozenTransform::validate` for Pilot Finding F-1 in `numenomics`, found that `discover_funnel_transform_highd` could attach a `hub_suspect` as a location parent even when that coordinate was already selected as a scale child. | medium (Rust) | Fixed in `numenomics` commit `abf98cb` (`!selected.iter().any(\|e\| e.child == hub)` guard). |

---

## 3. Clean Independent Google Colab Reproduction

Executed on a fresh ephemeral 8-core high-memory Google Colab VM (`run-2104a9`, `Linux-6.6.159+-x86_64-with-glibc2.39`) from a source-only tarball (zero `.lake` artifacts, zero local state):

```text
$ curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none  (0.7s, rc=0)
$ lake exe cache get  (116.6s, rc=0)
$ lake build  (167.7s, rc=0)
SUMMARY: setup=117.3s build=167.7s audited=80 expected=80 exact_match=True bad_axioms=0
COLAB_REPRO_OK: all 80 audited declarations match verbatim!
```

All 80 verbatim `#print axioms` lines are recorded in `lean/AUDIT_OUTPUT.txt`.

---

## 4. Empirical Effort Calibration (Updated)

| Metric | Pilot (43 theorems + 5-tool bake-off) | Milestone 2 (26 theorems + Colab repro) |
|---|---|---|
| New Lean 4 LOC | 4,216 | **3,548** (total repo: **7,816**) |
| Parallel Lean workers | 7 (+1 Track 2) | **4** |
| Proof wall time after spec freeze | ~12 min | **~15 min** (6–15 min per slice) |
| Total wall time (incl. spec + Colab + Rust fixes) | ~1 h 50 min | **~32 min** (incl. 4.9 min Colab repro) |
| Effective AI-sub-months | ~0.01 | **~0.01–0.015** |

Notice that **Milestone 2 beat the Pilot report's 15–40 worker-hour (`0.1–0.25` AI-sub-month) projection by >10×**, confirming that the spec-as-`Prop` freeze + parallel slice fan-out continues to scale cleanly into measure-theoretic MCMC, resampling, and Feynman–Kac proofs. The remaining three milestones (`MAMS` on `S^{d-1}`, `NUTS + WALNUTS`, and `StickyZigZag` PDMP + `cert.rs`) are well positioned for the exact same recipe.
