# Track: google/anneal on Cascade vNext scalar kernels

Date: 2026-12-08. Machine: Colab standard CPU VM (2 vCPU, 12 GB RAM, Ubuntu 24.04.5, kernel
6.6.159+, gVisor-style container, root). Nothing was built on the workstation.
Rust sources: `Numenomics/numenomics` at `fec635d`, plus the then-uncommitted
`crates/numenomics-gpu/src/vnext_soa.rs`. That file is in the committed `HEAD` `5dbf238` by now,
and every extracted expression below is still present verbatim at `5dbf238`.
Raw logs are in `logs/`, with the home directory redacted as `~`.

## 1. Versions and install

| Item | Value |
|---|---|
| anneal | crates.io `cargo-anneal 0.2.0-alpha.16` (newest on 2026-12-08), git tag `anneal-v0.2.0-alpha.16` = commit `8e11dc48c59aa7c424bfe855aafac4a9766523b8` |
| omnibus toolchain | `~/.cache/anneal/toolchain/19cba5cd03fb467b6d38721c0835cc5c3a68f94626964d38d09e718021a9e46a` (3.6 GB), downloaded by `cargo anneal setup` |
| pinned rustc (capture) | `anneal-rustc-capture` linked against `librustc_driver-5d5a3c5207375ffc.so`, LLVM 22, `rust-1.98.0-nightly` (the receipt lists the compiler as "unhashed, identified by reported commit") |
| pinned Lean | Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), shipped inside the archive |
| host Rust (only used to build `cargo-anneal`) | rustup stable 1.100.1 |

Install commands, with wall times from `logs/00-install.log`:

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain stable   # 12 s
cargo install --locked cargo-anneal@0.2.0-alpha.16                                                                  # 218 s (2 vCPU)
cargo anneal setup --clear-old </dev/null                                                                           # 101 s (archive download + unpack)
```

### Environment problems on Colab, and the workarounds (all recorded)

1. **Capture refused on overlayfs.** Every `verify` first failed with
   `tool_failed in phase capture: loaded rustc driver does not match any librustc_driver-*.so in sysroot …`.
   The cause is the container's overlay root filesystem. `stat()` reports device `0:47` for the
   toolchain's `.so` files, but `/proc/self/maps` reports `07:00` for the same inode, so anneal's
   identity check fails. I confirmed this with a 6-line Python probe. **Workaround:** mount a
   tmpfs (`mount -t tmpfs -o size=6g tmpfs /mnt/ann`), point `XDG_CACHE_HOME` at it and re-run
   `cargo anneal setup` (15 s from the local cache). A loop-mounted ext4 image would have avoided
   spending 3.6 GB of RAM, but the container allows no loop devices (`losetup: Operation not permitted`).
2. **No elaborator sandbox.** Tier 1 (`linux_bwrap`): after `apt-get install bubblewrap`, bwrap
   fails with `bwrap: Can't mount proc on /newroot/proc: Permission denied`. Tier 2
   (`linux_landlock_seccomp`) is refused under root (`refusing Tier 2 Landlock + seccomp under
   root (euid == 0)`), and also as a fresh non-root user (`kernel Landlock ABI -1 < 3`).
   **Workaround:** the documented opt-out `--allow-unsandboxed-elaboration`. It taints every
   receipt (`taint_reasons: ["unsandboxed_elaboration"]`, `elaboration_sandbox: "none"`,
   status `tainted_selected_unit_verified`). The taint is about containing a hostile Lean
   elaborator; it does not weaken the kernel check. All verification ran as the non-root user
   `ann` (`scripts/asuser.sh`).
3. Calling `cargo anneal …` through cargo and calling `cargo-anneal anneal …` directly behaved the same.

## 2. Supported subset as observed (Profile v1 vs v2) vs. the docs

Probe: one request per function with a stub spec and a `sorry` proof, run with
`--allow-sorry-in-proof`. These runs only check capture; none of them counts as a proof.
Logs are in `logs/probe/`, the units in `crate/probe/`, and selected `Captured.lean` files in
`logs/probe/captures/`.

| Function (verbatim) | Capture result | Construct that decided it |
|---|---|---|
| `claim_mask` `1_u64 << bit` | **Profile v1** | Shl (masked shift under `-Coverflow-checks=no`) |
| `release_mask` `!(1_u64 << bit)` | **Profile v1** | Shl, Not |
| `release_word` `slot_idx / 64` | **Profile v1** | `Div` + `Assert(DivByZero)` on a constant |
| `release_bit` `slot_idx % 64` | **Profile v1** | `Rem` + `Assert(RemByZero)` |
| `flat_index` `coord * stride + particle` | **Profile v1** | wrapping Mul/Add |
| `n_words` `capacity.div_ceil(64)` | **Profile v2** | `CoreCallOp.numDivCeil` |
| `total_len` `dim.checked_mul(stride)` | **Profile v2** | `CoreCallOp.numCheckedMul`, `Option<usize>` |
| `Philox4x32::{round,bump_key,block}` | **Profile v2** (`block`: 3 bodies) | `[u32; 4]`/`[u32; 2]` arrays, array aggregates; `wrapping_mul`/`wrapping_add` as `sysrootCall` |
| `acquire_slot_index` (the `try_acquire` body) | **refused** | `bb0 terminator: unsupported core/alloc call core::cmp::Ord::min` |
| `padded_stride` (`checked_add(..).map(\|x\| ..)`) | **refused** | `unsupported type: Closure(DefId(0:4 ~ soa_index[844a]::padded_stride::{closure#0}), …)` |
| `order_rank` | **refused** | `unsupported type: f64` |
| `square_root_allocation_k` | **refused** | `unsupported type: f64` |
| `allow_f32_forces` | **refused** | `unsupported type: f64` |
| `DoubleFloat::two_sum` | **refused** | `unsupported type: f32` |
| `read_particle_f64` (slice loop) | **refused** | `unsupported type: f64` |

This matches `docs/alpha.md` exactly:
- Profile v1 is pointer-free scalar code with wrapping arithmetic and no core calls.
- `div_ceil`, `checked_*` and arrays select v2.
- `cmp::{min,max}` are listed among the v2 core ops, but the `Ord::min` *method* (`x.min(64)`) is not admitted.
- Floats and closures are refused fail-closed in both profiles.

Every refusal message (verbatim in the logs) names the item and the construct and suggests
`--select`. Refusals take 0.3 s and happen before any Lean work.

`try_acquire`'s index logic therefore cannot be verified as written: `.min(64)` alone blocks it,
before even reaching `trailing_zeros` (which is a v2 core op). The integer analogue of the
slice kernel was not attempted (see §6).

## 3. Results per kernel

`check` is the full `cargo anneal verify` wall time on the VM: capture, toolchain admission,
spec preflight, elaboration, and stage 6/6 kernel replay plus audit. Stage 6/6 is about 60 s of
that time, mostly fixed overhead. Proof LOC counts non-blank, non-comment lines; the Spec LOC is
given separately.

| Kernel | Extracted verbatim? | no-UB / no-panic proved? | Contract proved? | Check time | Spec / Proof LOC |
|---|---|---|---|---|---|
| `flat_index` (`SoaParticleBuffer::index`) | yes (`self.stride` → argument) | **yes** | **yes**: returns exactly `c*s+q` whenever it fits in `usize`; plus layout facts (`c*stride+q < dim*stride`, fits, injective) | 66.9 s | 34 / 101 |
| `claim_mask` (`1_u64 << bit`) | yes | **yes** | **yes**: `= 2^bit` for all `bit < 64` | 62.7 s | 26 / 85 |
| `release_mask` (`!(1_u64 << bit)`) | yes | **yes** | **yes**: `= u64::MAX − 2^bit` for all `bit < 64`, i.e. the complement of `claim_mask` | 66.6 s | 28 / 105 |
| `release_word` (`slot_idx / 64`) | yes | **no** (proof refused, see below) | no | 4.9 s (fail) | 12 / 16 |
| `release_bit` (`slot_idx % 64`) | yes | **no** (same) | no | 5.1 s (fail) | 12 / 16 |
| `n_words` (`div_ceil`) | yes | not attempted (Profile v2) | no | n/a | n/a |
| `total_len` (`checked_mul`) | yes | not attempted (Profile v2) | no | n/a | n/a |
| `try_acquire` body (`valid_bits` … `slot_idx`) | yes | **refused** (`Ord::min`) | no | 0.3 s | n/a |
| `padded_stride` (`SoaParticleBuffer::new` stride) | yes | **refused** (closure) | no | 0.3 s | n/a |
| `Philox4x32::round` / `bump_key` / `block` | yes (struct derives dropped) | not attempted (Profile v2, arrays + 10-round loop) | no | n/a | n/a |
| `order_rank`, `square_root_allocation_k`, `allow_f32_forces`, `two_sum` | yes | **refused** (`f64`/`f32`) | no | 0.3 s | n/a |
| `read_particle` inner loop over `&[f64]` | yes | **refused** (`f64`) | no | 0.3 s | n/a |

All three passing receipts read `status: tainted_selected_unit_verified` (the taint is only the
unsandboxed elaborator), with `sorry_declarations: []`. Axioms:
- `flat_index`: `[Quot.sound, propext]`.
- `claim_mask` and `release_mask`: `[Classical.choice, Quot.sound, propext]`. `Classical.choice`
  enters through core `Nat` lemmas (`Nat.pow_lt_pow_right`, `omega`).

No `sorry`, `axiom`, `native_decide` or `decide +native` appears in any counted proof. The
symbolic runs are plain `rfl`, checked by the kernel during stage 6/6 replay (5870 replayed
declarations for `flat_index`).

**What the theorem says.** `Expected.claim` is
`UnitTheorem ⟨Captured.program, Spec.specs⟩`, which unfolds to:
- `BodyVerified`: for every well-typed argument list, executing the captured MIR never reaches
  `.fault .undefined` or `.fault .unsupported`. A failing `Assert` counts as a fault under
  `--panic unwind`.
- Plus our `Specs.property`.

The no-UB part therefore covers **all** inputs, including overflowing ones, because the capture
config is `overflow_checks: false` and wrapping arithmetic is defined. The functional contracts
are stated in `Spec.lean` as `SatisfiesPost` + `¬ Diverges` + `Behavior`: the program terminates
and its only outcome is `.returned v` with the stated `v`. They are pure Nat arithmetic, not
copies of the MIR (`2^bit`, `u64::MAX − 2^bit`, `c*s+q`).

**Overflow-checks caveat.** The verified configuration is `-Coverflow-checks=no` (release
semantics; recorded in the receipt). In a debug build `flat_index` panics when `c*s+q`
overflows. The contract only covers the non-overflowing domain, and the layout facts show the
SoA invariants keep us there. A `--overflow-checks` proof would select Profile v2 and was not run.

**`release_word` / `release_bit`.** Both capture fine (v1), but neither automation applies:
- `Anneal.AiPcc.AutoProve.bodyVerified_of_autoVerifyAcyclic` reduces
  `autoVerifyAcyclic Captured.body_0 = false`. The Lean error is
  `Application type mismatch: The argument rfl … expected to have type …autoVerifyAcyclic Captured.body_0 = true`
  (`logs/20-verify-release_word-autoprove-refused.log`).
- `Anneal.MirSymExec` has no symbolic `div`/`rem` (`SymScalar.wf` admits only
  add/sub/mul/bitwise/shift).

The remaining route is manual `MirWp` stepping through the `Assert` block and the `Div` closed
form. I did not do that within the budget, so **these two count as not proved.** The pieces
of the slot-pool contracts that depend on them are also unproved: release decomposition inverts
`word_idx*64 + bit`, and `slot_idx < capacity`.

### Non-vacuity (mutants, all kept in `crate/mutants/`, logs `logs/30-mutant-*.log`)

| Mutant | Change | `cargo anneal verify` |
|---|---|---|
| m1 | Rust: `coord * stride + particle + 1` | **FAIL** `proof_failed`: the symbolic run no longer returns `outSym` (`Not a definitional equality`) |
| m2 | Spec: `flat_index` claimed to return `c*s+q+1` | **FAIL** `proof_failed`: the derived `SatisfiesPost … = retUsz (c*s+q)` does not match the claimed `+1` |
| m3 | Rust: `2_u64 << bit` | **FAIL** `proof_failed`: symbolic run mismatch |
| m4 | Spec: `release_mask` precondition `bit < 64` dropped. This contract is **false**: the shift amount is masked, so `release_mask(64) = !1 = u64::MAX − 1`, not `u64::MAX − 2^64` | **FAIL** `proof_failed` (the `b < 64` hypothesis is needed) |

None of the failure receipts carries a `"reason"` (no heartbeat or recursion limit). Each fails
in 7–8 s. These runs show that the proofs depend on the exact code and the exact contract. They
are not machine-checked refutations of the false specs: no proof of the negation was written.

## 4. Trust story (what a receipt binds)

A Receipt v3 (`crate/*/proof/*/evidence/receipt.json.gz`) binds:
- SHA-256 digests of the request, the sources, the captured program (`capture_sha256`), the
  capture binary, the model manifest and the specification modules
  (`specification_manifest_sha256`).
- The full compilation configuration: `opt_level 0`, `mir_preserve_ub`, `overflow_checks: false`,
  `panic: unwind`, target triple, edition.
- The kernel-replay audit: axioms, sorry declarations, the expected cone and Lean module identities.
- The scope census of crate items. The other `pub fn`s in each crate are listed as "required
  bodies unverified", because each run is a selected-unit `UnitTheorem`.

The receipt lists these assumptions verbatim:
- `faithful pinned compiler capture`
- `experimental pointer-free MIR semantics`
- `Lean kernel and admitted foundation`
- `intact compiler and verification environment`

Deferred items: `hostile Lean elaborator effects`, `complete review-surface reporting`,
`source-to-deployed-binary correspondence`. `correspondence_provenance.applicable = false`:
the MIR semantics is not tied to `lean-miri` in this flow.

TCB:
- the pinned nightly rustc's MIR capture (unhashed);
- anneal's `Trusted.MirSemantics` model of MIR (~7k lines in `Step.lean` alone);
- the Lean 4.35 kernel;
- our two `Spec.lean` files per unit (human review).

The `Anneal.*` proof libraries (`MirSymExec`, `AiPcc`, `MirWp.Scalars`) are **not** in the TCB.
They are ordinary Lean theorems that the kernel replays.

## 5. Ergonomics vs. Aeneas / Verus (`pudding/rust-verify/NOTES.md`)

- **Setup:** two cargo commands, 5½ min in total, but two container-specific failures
  (overlayfs identity check, no sandbox) that a Colab/gVisor user must work around. Verus and
  Kani installed in seconds; the Aeneas tarball took about 10 s to download.
- **Subset:** far narrower than Aeneas or Verus today:
  - no floats, closures or `Ord::min` in either profile;
  - no arrays, slices, structs or core helpers in v1;
  - the `Philox` arrays and every float kernel are out.

  In return, refusals are instant, precise and fail-closed.
- **Proof style:** much lower-level than Aeneas. You prove facts about a small-step semantics
  over `Val`/`ScalarVal` with 128-bit bit-vector payloads, not about a functional translation.
  - The bundled `MirSymExec` makes straight-line integer code tractable: one `rfl` symbolic
    run plus about 30 lines of closed-form lemmas (`evalBinOp_*_unsigned_eq`, `truncateBits_*`).
  - Without that automation (div/rem, v2 memory) the shipped v2 example needs about 200 lines
    to verify a single `*p` load.
  - Proof:Rust LOC is 85–105 : 1 for one-line kernels. The `proof-scaling` skill's own "Tabu"
    threshold is 15:1.
- **Turnaround:** `--fast-check` elaboration takes 6–7 s, which is pleasant for iteration.
  A full receipt-producing run takes 60–67 s, dominated by stage 6/6 kernel replay.
- **Trust:** better than Aeneas or Verus in one respect. The receipt is a structured, hashed
  object with explicit taints, assumptions and deferred items, and the proof is checked
  against the *captured MIR* of the real compiler, not a translation produced by a separate
  extraction tool.

## 6. Real defect found in our Rust code

**`numenomics-sbi::cap::square_root_allocation_k` overflows** (`cap.rs` lines 1514–1522 at
`fec635d`/`5dbf238`). anneal refuses this kernel (`f64`), so the defect was found by inspecting
the refused kernel's arithmetic and confirmed on the VM with `rustc 1.100.1`
(`logs/90-square_root_allocation_k-overflow.log`).
- For finite inputs whose product `2*(1+chi2)*c_ratio` exceeds about 3.4e38, `inner.sqrt().ceil()`
  is ≥ 2^64. Examples: `square_root_allocation_k(0.0, 1e40)`, or `(1e308, 1e308)`, where `inner = inf`.
- The `as usize` cast then saturates to `usize::MAX`, and `1 + k_extra` overflows.
- Debug / overflow-checks build: `panicked at k.rs:10:5: attempt to add with overflow`.
- Release build: returns **0**, which violates the documented "Always returns at least `2`".
  Values just below the threshold (`c_ratio = 1.7e38`) return `K ≈ 1.8e19`.

The working-tree rewrite (`sqrt_alloc_integer_step`, not yet committed) keeps the same pattern
(`ab.sqrt().floor().max(1.0) as usize`, then `m + 1` and `1 + m`). I believe it has the same
overflow, but that is from inspection only and was not run. Suggested fix: clamp `inner`/`m`
to a sane maximum before the cast, or use `saturating_add`.

> Lead note (after this track ended): the rewrite was committed in `37f1f32`, and the Miri
> track ran it. `sqrt_alloc_integer_step(0.0, 1e39, true)` panics with `attempt to add with
> overflow` in debug and under Miri, and returns `K = 1` in release
> (`../miri/NOTES.md` §5, D-2).

No defect was found in the three verified integer kernels. Under the SoA invariants
(`coord < dim`, `particle < stride`, `dim*stride ≤ usize::MAX`) the flat index provably cannot
overflow, and it is in bounds and injective. The claim and release masks are exact complements
for every `bit < 64`.

## 7. Files

- `crate/{slot_pool,soa_index,philox,floats,slice}/src/lib.rs`: verbatim extraction. Each file's
  header says what was changed: methods became free functions taking `self.capacity`,
  `self.stride` and the `word.load()` value as arguments; the `GpuError`/`String` error path of
  `padded_stride` became a returned `Option`; the derives on `Philox4x32` were dropped. In
  `acquire_slot_index` the `if free == 0 { break; }` becomes a caller precondition and the
  `mask` line moves to `claim_mask`.
- `crate/<crate>/proof/<unit>/{request.json,Spec.lean,Proof.lean}`: the verified units.
  `evidence/` holds `Captured.lean`, `capture.json` and `Expected.lean` (a few KB each) and the
  receipt as `receipt.json.gz` (580–660 KB uncompressed, almost all of it the kernel-replay
  audit list; gzip'ed by the lead before commit, sha256 of the uncompressed files in
  `RECEIPT_SHA256SUMS`).
- `crate/mutants/`: the four failing mutants plus their failure receipts.
- `crate/probe/`: the stub-spec probe units, with `sorry` (capture probing only, never counted).
- `scripts/`: the VM install, run and batch scripts (`asuser.sh` runs as non-root `ann` with the
  tmpfs cache).
- `logs/`: install, probes, verify runs, AutoProve refusals, mutants, defect repro.

The Colab session `fable_rv_anneal` was stopped at the end (`colab … stop -s fable_rv_anneal`).

## 8. Sync check against `numenomics` `e21a163` (2026-12-10)

Checked against `Numenomics/numenomics` `main` at `e21a163` (after PRs `#19`, `#20`, `#21` implementing Phase 3 proof-backed changes `#12`–`#18`):
- None of the three verified scalar integer/bit-op units (`slot_pool`, `soa_index`, `philox`) changed between `5dbf238` and `e21a163`; existing receipts in `RECEIPT_SHA256SUMS` remain valid.
- All newly added functions in PRs `#19`–`#21` (`VarianceSplit`, `second_moment_reweight`, `DominationCertificate`, `sample_alpha_given_theta`, `residual_resample`, `ess_max_weight_invariant`, `bridge_log_evidence`) operate on `f64` floats and slices/vectors, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset. Their mathematical invariants are tracked in `VNEXT_SPEC_MAPPING.md` §15 and verified by unit/integration tests + `CascadeVNext.Phase3Audit` (190 Lean theorems).

## 9. Sync check for Upgrade A (`feat/vnext-split-pilot-transform`)

- `TransformedTarget` (`src/target.rs`), `fit_candidate_transform` / `transform_beats_identity` / `run_tce` (`src/tce.rs`), and `metric_to_low_rank_diag` (`src/tce/stationary.rs`) operate on `f64` slices/matrices and `FrozenTransform` structs, which are outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (change-of-variables $\pi$-invariance, unit-Jacobian shear $\det(I+N)=1$, triangular funnel log-Jacobian $\sum_i \log \sigma_i$, split-pilot F-11 unbiasedness given Half A, and $\chi^2$/log-weight-variance gate monotonicity) are formally proved in `lean/CascadeVNext/Phase3Transform.lean` (8 theorems, Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §16.

## 10. Sync check for Upgrade B: Method Optimization (`Phase3MethodOpt.lean`, 2026-12-11)

Checked against `numenomics` branch `feat/vnext-method-opt-ot-teleport` (Upgrade B: affine-covariant mode teleportation, per-chart SMC step size `ε_c`, Half-A semi-discrete OT refinement):
- All newly added functions (`affine_mode_teleport_step`, `StageParams::eps_of_move`, `kantorovich_dual_solve`, `semi_discrete_ot_refine`, `empirical_second_moment_log_ratio`) operate on `f64` floats, slices, and Cholesky matrices, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset.
- Their mathematical invariants (involution `T_{j -> i} ∘ T_{i -> j} = id`, Jacobian-weighted MH detailed balance, per-chart mixture/composition `π`-invariance, Kantorovich dual concavity, Laguerre supergradient, and global optimality at mass balance) are proved in `lean/CascadeVNext/Phase3MethodOpt.lean` (9 theorems, verified on Colab session `pudding_methodopt_proof` with Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}` only) and mapped in `VNEXT_SPEC_MAPPING.md` §17.

## 11. Sync check for Nutpie Geometric-Mean Metric & SBI Debiasing (`feat/nutpie-metric-and-sbi-debias`)

- `geometric_mean_diag_inv_mass`, `LowRankDiagMetric` (`src/tce/metric_adapt.rs`), `Metric::from_draws_and_grads` (`src/tce/hmc.rs`, `src/tce/stationary.rs`), and `DefensiveSbiProposal` / `debias_sbi_with_tce` (`src/tce/sbi_bridge.rs`) operate on `f64` slices/vectors and `ExternalProposalAdapter` trait objects, which are outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical optimality and dominance invariants (Gaussian exact recovery, scale equivariance, trapping log-error bound & unique minimax optimality, Hesterberg defensive density-ratio & $\chi^2$ integrand bounds, F-11 unbiasedness, and Gibbs KL dominance) are formally proved in `lean/CascadeVNext/Phase3MetricAndSbi.lean` (11 theorems, Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §18.

## 12. Sync check for Hierarchical / Barycentric / ASIS / Involutive Symmetry (`feat/friends-benchmark-and-hierarchical`)

- `FunnelTransform`, `FunnelTarget`, `BarycentricOrtho`, `asis_interweave_step`, and `involutive_symmetry_mh` (`crates/numenomics-vnext/src/tce/hier.rs`) and the stationary-continuation `FunnelTransform` integration in `crates/numenomics-vnext/src/tce.rs` operate on `f64` slices/vectors and `Target` trait objects, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (2-level triangular funnel bijection & log-Jacobian, pushforward $\pi$-invariance & evidence invariance, orthogonal $|\det Q| = 1$, ASIS $\tau^J$ Jacobian & MH detailed balance, unit-Jacobian involutive MH detailed balance for BNN sign-flip & neuron-swap, and few-group normal Schur-complement marginalization) are formally proved in `lean/CascadeVNext/Phase3Hierarchical.lean` (13 theorems, Lean 4.36.0 on Colab `pudding_hier_proof`, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §19.

## 13. Sync check for Curved PMR, Unimodal Fast-Path & Tail-Aware `laplace_box` (`feat/vnext-curved-pmr-fastpath`)

- `hmc_pmr_transition_with` (`crates/numenomics-vnext/src/tce/hmc.rs`), `estimate_pmr_cos_phi` / `run_chees` PMR wiring (`crates/numenomics-vnext/src/tce/stationary.rs`), `initial_unimodal_certified` (`crates/numenomics-vnext/src/tce.rs`), and tail-aware `laplace_box` (`crates/numenomics-vnext/src/dispatcher.rs`) operate on `f64` floats, slices, and `Target` trait objects, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (orthogonal momentum preservation, Horowitz–Neal generalized detailed balance with momentum flip on rejection, AR(1) integrated autocorrelation monotonicity, F-11 stream-independent unimodal fast-path unbiasedness, Pareto-$k$ finite-variance threshold, and tail-aware box domination) are formally proved in `lean/CascadeVNext/Phase3CurvedPmrSpec.lean` and `lean/CascadeVNext/Phase3CurvedPmr.lean` (6 theorems, Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §20.

## 14. Sync check for IR Crossed Plates & Exact Chart Passes (`feat/ir-crossed-plates-and-charts`)

- `FactorGraph::detect_plate_families` / `CrossedPlateStructure` (`crates/numenomics-ir/src/graph/structure.rs`) and `apply_intercept_collapse_chart`, `apply_ratio_chart`, `apply_partial_non_center_chart` (`crates/numenomics-ir/src/planner/charts.rs`) operate on `f64` slices, `Expr`/`FactorGraph` IR structures, and `usize` indices, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (intercept-collapse bijection, unit Jacobian $\log|\det J| = 0$ and prior-only marginalization of $b_0$; `hmetad` ratio-chart bijection and $\log|\det J| = u_0$; $\lambda^*$ partial non-centering bijection and $\log|\det J| = \sum_j (\lambda_j s + \beta_j)$; and crossed plate conditional independence factorization) are formally proved in `lean/CascadeVNext/Phase3IrChartsSpec.lean` and `lean/CascadeVNext/Phase3IrCharts.lean` (5 theorems, verified on Colab `pudding_ir_charts_4a` via `lake build CascadeVNext.Phase3Audit` and `lake env lean CascadeVNext/Phase3Audit.lean` with Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}` only) and mapped in `VNEXT_SPEC_MAPPING.md` §21.
## 15. Sync check for Pseudo-Marginal ASIS (`feat/vnext-pm-asis-csir`)

- `pseudo_marginal_log_z_var_cap` / `pseudo_marginal_required_particles` (`crates/numenomics-vnext/src/laws.rs`) and `PmAsisConfig`, `pseudo_marginal_mh_step`, `pm_asis_sweep`, `run_ilt_pm_asis` (`crates/numenomics-vnext/src/ilt_csir.rs`) operate on `f64` floats, slices/vectors, and closures over the factor graph, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (Andrieu–Roberts extended-space detailed balance and marginal `pi`-invariance of pseudo-marginal MH for any nonnegative unbiased estimator, ASIS composition `K_cond ∘ K_marg` invariance, and positivity/monotonicity of the Pitt–dos Santos–Giordani cap `2 ln(1 + eps)`) are formally proved in `lean/CascadeVNext/Phase3PseudoMarginalAsisSpec.lean` and `lean/CascadeVNext/Phase3PseudoMarginalAsis.lean` (5 theorems, Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §22.
## 16. Sync check for Stan-MIR Categorical/Ordinal Lifting, Stable Log-CDF Primitives & Cell Aggregation (`feat/ir-stan-mir-categorical-cell-agg`)

- The new Rust surface (`FactorKind::{Categorical,CategoricalLogit,Multinomial,MultinomialLogit,Binomial,BinomialLogit,OrderedProbit,AggregatedCell}`, `UnOp::{NormalLcdf,NormalLccdf}`, `BinOp::LogDiffExp`, `planner/cell_agg.rs`) operates on `f64`/`Expr`/tape structures outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (exact cell identity `∑_{i in cell} log p = n_cell · log p` with gradient scaling `∇(n·l) = n·∇l`, the `log_diff_exp` identity `ln(e^a − e^b) = a + ln(1 − e^{b−a})` for `b < a` and its monotonicity, and the normal tail symmetry `1 − Φ(x) = Φ(−x)` / `ln(1 − Φ(x)) = ln Φ(−x)`) are formally proved in `lean/CascadeVNext/Phase3CellAggregationSpec.lean` and `lean/CascadeVNext/Phase3CellAggregation.lean` (6 theorems) and mapped in `VNEXT_SPEC_MAPPING.md` §23.
- Verification (Lean 4.36.0): `lake build CascadeVNext.Phase3Audit` and `lake env lean CascadeVNext/Phase3Audit.lean` both succeed with 0 errors and 0 warnings; all six new theorems depend only on `{propext, Classical.choice, Quot.sound}`. The prescribed Colab session `pudding_cell_agg_5b` was attempted repeatedly (`colab run --keep -s pudding_cell_agg_5b`, CPU and GPU T4) and refused allocation with HTTP 503 capacity errors while other campaign sessions were active; the identical commands were therefore run on the local Lean 4.36.0 toolchain with a fetched Mathlib cache. No session was left running by this pair.
## 17. Sync check for Hierarchical Wiring & ASIS Composition (`feat/vnext-hier-asis-wiring`)

- `FunnelEdge::loc_parent`, `AsisBlock`, `detect_asis_blocks`, `asis_interweave_step_grad` (`crates/numenomics-vnext/src/tce/hier.rs`), `TransformedTarget::with_funnel` (`crates/numenomics-vnext/src/target.rs`), and the split-pilot / stationary ASIS wiring (`crates/numenomics-vnext/src/tce.rs`, `crates/numenomics-vnext/src/tce/stationary.rs`) operate on `f64` slices/vectors and `Target` trait objects, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (2-parent location-scale funnel bijection, composed `FunnelTransform ∘ FrozenTransform` additive log-Jacobian & pushforward evidence invariance, ASIS-interwoven HMC/NUTS kernel composition $\pi$-invariance, `FunnelTransform`-mapped ASIS Jacobian-corrected MH detailed balance, Helmert orthogonal norm preservation, and Bonferroni $F$-gate monotonicity) are formally proved in `lean/CascadeVNext/Phase3HierWiring.lean` against `lean/CascadeVNext/Phase3HierWiringSpec.lean` (7 theorems, registered in `Phase3Audit.lean` for 197 total audited theorems, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §24.
## 18. Sync check for Rosenbrock 20D & Motorcycle HSGP (`feat/vnext-motorcycle-rosenbrock-sota`)

- `fit_quadratic_shear` (`r_cap = n_free`, stack buffer `40` in `QuadraticShear`, `crates/numenomics-algo/src/transform.rs`), `LocalTape` CSE + `reverse_grad` (`crates/numenomics-ir/src/graph/expr.rs`), `MarginalAdjoint::try_slot_grads` (`crates/numenomics-ir/src/planner/gaussian.rs`), `first_order_pass` (`crates/numenomics-ir/src/graph/eval.rs`), and non-centered `StdNormal` `PooledNuts` dispatch under `IltSampler::B` (`crates/numenomics-vnext/src/dispatcher.rs`, `ilt_csir.rs`, `tce/hmc.rs`) operate on `f64` floats, slices, `LocalTape` expressions, and `Target` trait objects, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (exact Rosenbrock valley flattening under whitened quadratic shear, `K`-pair rank necessity `r >= 2K`, multi-pair quadratic shear bijection, and exact per-row log-variance reverse-mode derivative) are formally proved in `lean/CascadeVNext/Phase3RosenbrockHsgpSpec.lean` and `lean/CascadeVNext/Phase3RosenbrockHsgp.lean` (4 theorems, verified via `lake build CascadeVNext.Phase3Audit` and `lake env lean CascadeVNext/Phase3Audit.lean` with axioms `{propext, Classical.choice, Quot.sound}` only) and mapped in `VNEXT_SPEC_MAPPING.md` §25.
## 19. Sync check for GP Marginalization, Matérn State-Space & CertifiedCore Exterior Ceilings (`feat/ir-gp-marginal-and-cert-ceiling`)

- `GpMarginalModel` and `StateSpaceMatern` (`crates/numenomics-ir/src/planner/gp_marginal.rs`), `FactorGraph::eval_box_axis_jet` (`crates/numenomics-ir/src/graph/eval.rs`), and `IrEnclosureTarget::exterior_tail_upper_bound` (`crates/numenomics-vnext/src/dispatcher.rs`) operate on `f64` slices/matrices, `Interval`/`Dual<Interval>`, and `Substream` RNGs, which remain outside `cargo-anneal 0.2.0-alpha.16` Profile v1's scalar integer subset (see §2).
- Their mathematical invariants (exact hyperparameter-dependent latent-Gaussian marginalization, 1-D Matérn-1/2 Markov/Kalman precision & stationary-covariance factorization, and soundness of 1-D geometric-slab and 2-D quadrant exponential-tail exterior upper bounds) are formally proved in `lean/CascadeVNext/Phase3GpCertSpec.lean` & `lean/CascadeVNext/Phase3GpCert.lean` (4 theorems, audited in `CascadeVNext.Phase3Audit` on Lean 4.36.0 on Colab `pudding_gp_cert_4b`, axioms `{propext, Classical.choice, Quot.sound}`) and mapped in `VNEXT_SPEC_MAPPING.md` §26.
