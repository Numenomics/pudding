# Track 2 notes: Lean proofs and Rust verification tool bake-off

Date: 2026-12-08. Machine: WSL2, 24 cores. Rust source: `Numenomics/numenomics@d493d01`
(`crates/numenomics-core/src/rng.rs`, `crates/numenomics-algo/src/transform.rs` lines 39–73).
Raw logs for every run quoted here are in `rust-verify/logs/`.

## 1. Tools found before installing anything

Recorded in `logs/00-preexisting.txt`:

| Tool | State |
|---|---|
| elan | 4.5.0 |
| lean / lake | 4.36.0 / Lake 5.0.0 inside `lean/` (via `lean-toolchain`). Outside a project: `error: no default toolchain configured` |
| rustc / cargo / rustup | 1.99.0 / 1.99.0 / 1.29.3; toolchains stable, nightly, nightly-2026-11-02, 1.94, 1.99.0, 1.100.0, 1.100.1 |
| verus, kani, cargo-kani, charon, aeneas, cargo-hax, opam, nix, z3 | not found |

`opam` 2.6.1 appeared later (installed system-wide by the user during this session).

## 2. Installs

| Tool | Version | Command | Wall time |
|---|---|---|---|
| Verus | 0.2026.12.06.d8ac11a (prebuilt, toolchain 1.100.1 already present) | `curl -sSL -o verus.zip https://github.com/verus-lang/verus/releases/download/release/0.2026.12.06.d8ac11a/verus-0.2026.12.06.d8ac11a-x86-linux.zip && unzip verus.zip` into `~/.local/opt/verus-dl` | 3 s |
| Kani | 0.68.0 | `cargo install --locked kani-verifier && cargo kani setup` (setup pulls nightly-2026-08-21) | 2 s + 13 s |
| Charon | 0.1.336 (`e24d723`), from the Aeneas tarball | `curl -sSL -o aeneas.tar.gz https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.07-7d2dc39/aeneas-linux-x86_64.tar.gz && tar xzf aeneas.tar.gz -C aeneas` into `~/.local/opt/aeneas-dl` (the standalone `charon-linux-x86_64.tar.gz` of `nightly-2026.12.07` was also fetched) | 10 s download; first `charon cargo` run 91 s (it installs nightly-2026-11-25 with `rustc-dev`, `llvm-tools`, `rust-src`, `miri`) |
| Aeneas | nightly-2026.12.07-7d2dc39, Lean backend on Lean v4.36.0 + Mathlib `fc4f59e` (same pins as `lean/`) | same tarball; ships a prebuilt `backends/lean/.lake/build` | included above |
| Hax (standalone) | cargo-hax 0.5.0 (`a045d15`) | `curl -sSL -o hax.tar.zst https://github.com/cryspen/hax/releases/download/cargo-hax-v0.5.0/cargo-hax-x86_64-unknown-linux-gnu.tar.zst && tar --zstd -xf hax.tar.zst` into `~/.local/opt/hax-dl` | 1 s; first `cargo hax into lean` 114 s (downloads charon nightly-2026.10.31 + aeneas build-2b9e3ea and installs nightly-2026-09-17) |
| Hax (full, OCaml engine) | 0.5.0 + hax-engine 0.5.0 on OCaml 5.4.1 | `opam init -y --disable-sandboxing --bare`; `opam switch create hax 5.4.1 -y`; `git clone --depth 1 --branch cargo-hax-v0.5.0 https://github.com/cryspen/hax.git && ./setup.sh -j 16`; then `PATH=$HOME/.cargo/bin:$PATH opam install --yes ./engine` (see §6) | 20 s + 115 s + 444 s (failed) + 157 s |
| Lean v4.29.0-rc1 | for the hax `legacy-lean` prelude | pulled by elan from `lean-toolchain` on first `lake build` | inside the 84 s first build |

`logs/kani-install.log` was deleted by accident during the run and was rewritten from the
console output of the same install (marked as reconstructed at the top of the file).

The Aeneas Lean project (`rust-verify/aeneas/`) needs Aeneas + Mathlib oleans. Because the Aeneas
nightly pins exactly the Lean and Mathlib revisions of `lean/`, the original run hard-linked the
already-built packages (`cp -al lean/.lake/packages rust-verify/aeneas/.lake/packages`, 4 s, no
extra disk) and pointed `lakefile.toml` at the local Aeneas tarball with a `path` require.
For the committed repo both tool projects now pin their libraries by git revision instead
(Aeneas `7d2dc39…` with `subDir = "backends/lean"`; hax `a045d15…` = tag `cargo-hax-v0.5.0` with
`subDir = "proof-libs/legacy-lean"`), so `lake update && lake build` works on any machine.
The committed logs are verbatim except that home and scratch directories are redacted
(`~`, `<pudding>`, `<numenomics@d493d01>`).

## 3. Part A: Lean proofs on the hand-written mirror (`lean/Cascade/Rng.lean`)

All nine Track 2 targets are proved as `theorem X : Cascade.Spec.X` in namespace
`Cascade.RngProofs`: `philox_round_bijective`, `philox_block_bijective`, `stage_tags_distinct`,
`stage_chain_id_injective`, `stage_separation`, `stage_chain_id_boundary`,
`counter_collision_free`, `substream_word_stream`, `substream_period`.

`#print axioms` on each (log `logs/lean-rng-axioms.log`): only `propext`, `Classical.choice`,
`Quot.sound` (the two substream theorems need only `propext`, `Quot.sound`). No `sorry`, `axiom`,
`native_decide`, `bv_decide`, `decide +native` or `implemented_by`. Check time:
`lake env lean Cascade/Rng.lean` 5.6 s (`logs/lean-rng-final.log`). 263 lines, 188 non-comment.

How each proof goes:

* Round: explicit `roundInv` using `M0⁻¹ = 0x991A7CDB`, `M1⁻¹ = 0x6D7CAE67`
  (`M0inv * M0 = 1` by `decide`); `lo_mul` (low half of the widened product is the 32-bit
  product) via `toNat` and `Nat.mod_mod_of_dvd`; XOR cancellation by a 3-variable Boolean case
  split per bit.
* Block: induction on `10 - r` over `blockLoop`: each step is `blockLoop (r+1) · key' ∘ round · key`.
* Stage tags: `allStages.map toNat = [1..14]` by `rfl`, then `Nodup.of_map` + `decide` on `ℕ`.
  A direct `decide` on the whole statement timed out (elaborator `whnf`, 200k heartbeats) and so
  did `decide +kernel` (kernel deterministic timeout); see §9.
* `stage_chain_id`: one arithmetic lemma `(stageChainId s l).toNat = s·2^20 + l mod 2^20` for
  `s < 2^12` (`Nat.shiftLeft_add_eq_or_of_lt`, `Nat.and_two_pow_sub_one_eq_mod`), then `omega`.
* Collisions: `block` injective + `ctrOf` injective (`step` from its halves by `omega`).
* Substream: closed form of the state after `m + 1` calls (`lane = ⌊m/4⌋+1`,
  `bufIdx = m%4+1`, `buffer = block(lane ⌊m/4⌋)`), by induction; word `n` is read off for **every**
  `n` (the `n < 4·2^32` hypothesis of `substream_word_stream` is not needed because
  `BitVec.ofNat` already wraps), and the period follows from `ofNat (n/4 + 2^32) = ofNat (n/4)`.

## 4. The standalone crate (`rust-verify/extracted/`)

* `src/rng.rs`: `rng.rs` verbatim minus the serde derives and the `f64` paths
  (`uniform_f64*`, `normal_f64`, `fill_normal_f64`, `spare_normal`).
* `src/stage.rs`: lines 39–73 of `transform.rs` verbatim, plus `ALL_STAGES`.
* `src/plan.rs` (new): `FrozenPlan` / `PlanChild` / `PlanError`, `validate_structure` and
  `validate_frozen_plan` (permutation, unique children, parent before child, location parents
  in `R \ {p(i)}`, R before C, finite `sigma > 0`, finite `alpha`, `pi_k > 0`,
  `|Σπ_k − 1| ≤ tol` with finite `tol ≥ 0`).
* `cargo test`: 15 tests pass, including the three Random123 Philox-4x32-10 known-answer
  vectors (also recomputed from the round definition in Python), the modular inverses, 10 000
  random `round_inv` round trips, the substream word layout and the `stage_chain_id` boundary
  aliasing.

LOC (non-blank, non-comment): rng 123 code + 62 test, stage 35 + 29, plan 125 + 145.

## 5. Aeneas (Charon → LLBC → Lean), `rust-verify/aeneas/`

### Extraction

* Whole crate: Charon succeeds (`logs/charon-1.log`); Aeneas fails on `plan.rs`
  (`logs/aeneas-1.log`), verbatim:

  ```
  [Error] Breaks to outer loops are not supported yet
  Source: 'src/plan.rs', lines 94:0-143:1
  [Error] Ignoring the body of 'cascade_extracted::plan::validate_structure' because of previous error
  [Error] Returns inside of nested loops are not supported yet
  Source: 'src/plan.rs', lines 147:0-171:1
  [Error] Ignoring the body of 'cascade_extracted::plan::validate_frozen_plan' because of previous error
  ```

  and the partial Lean file does not typecheck because the Aeneas library has no `F64`
  (`Invalid field notation … F64 has type Type ?u` and 20 follow-on errors,
  `logs/aeneas-1-lean-check.log`). Both validators became `axiom`s in the output.
* `rng` + `stage` only (`charon cargo --preset=aeneas --start-from crate::rng --start-from crate::stage`):
  Charon 0.4 s, Aeneas 1.2 s, output `CascadeExtracted.lean` (659 lines, 398 non-comment)
  typechecks in 2.8 s (`logs/charon-aeneas-2.log`). The only axioms in it are two `fmt`/`hash`
  externals not used by any proof.
* Integer-only, flat-loop rewrite of the structural validator, `plan_flat/src/lib.rs` (120 LOC:
  one loop per function, no `return` from nested loops, flat index slices instead of
  `Vec<PlanChild>`, no `f64`): extracts cleanly to `PlanFlat.lean` (`logs/aeneas-plan-flat.log`).

### Proved on the extracted code (no hand restatement of the Rust)

`RoundProof.lean` (284 lines, 218 non-comment), check 4.2 s (`logs/aeneas-lean-proof.log`):

* `round_spec`: `rng.Philox4x32.round c k ⦃ o => o = toArr (roundBV k0 k1 (ofArr c)) ⦄`
  (Aeneas Hoare triple: no panic, no overflow, terminates, result as stated). `step*` walks the
  24 monadic binds; one `simp_all` with a low-half-of-product lemma closes the rest.
* `round_bijective`: `∀ k, ∃ f, Bijective f ∧ ∀ c, round c k ⦃ o => o = f c ⦄`, with explicit
  inverse `toArr ∘ roundInvBV ∘ ofArr`.
* `block_loop_spec` / `block_bijective`: same statement for the 10-round `block`, whose
  `while` loop Aeneas extracts as a `partial_fixpoint` `loop`; proved with `loop.spec_decr_nat`
  (measure `10 − r`, invariant "running the remaining rounds of the model gives the target").
  Also covers `bump_key` and the `i32` loop counter (no overflow).
* `stage_chain_id_injective`: the extracted `stage_chain_id` never fails and is injective on
  `stage_tag < 2^12`, `local_id < 2^20`.

`PlanFlatProof.lean` (154 non-comment lines), check 4.6 s (`logs/aeneas-planflat-proof.log`):

* `validate_structure_flat_spec`: the extracted validator never panics, and `Ok(())` implies
  `order.length = dim`, a table `pos` with `order[q] < dim ∧ pos[order[q]] = q` for all
  `q < dim` (so `order` is a permutation of `0..dim`, `Inverts.injective`), and
  `pos[parent j] < pos[child j]` for every child `j` (acyclic scale DAG).
  Four loop specs via `loop.spec_decr_nat`.

`#print axioms` for `round_bijective`, `block_bijective`, `stage_chain_id_injective`,
`validate_structure_flat_spec`: `propext`, `Classical.choice`, `Quot.sound` only. Full
`lake build` of the project: 5.8 s (`logs/aeneas-lake-build.log`).

## 6. Hax

* `cargo hax into legacy-lean` with the standalone binary (`logs/hax-1.log`), verbatim:
  `error: hax: This command needs the hax frontend and engine, which a standalone cargo-hax installation does not provide: only cargo hax into lean, cargo hax extract for Lean scenarios, and cargo hax tools are available.`
* `cargo hax into lean` (v0.5.0): this backend **is** Charon + Aeneas (older pins: charon
  nightly-2026.10.31, aeneas build-2b9e3ea, Lean v4.35.0, `hax-lean` v0.3.41). It hits the same
  Aeneas errors on `plan.rs` plus six `[Error] Unreachable` on the derived `Debug` impls
  (`logs/hax-into-lean-aeneas-error.log`), writes `proofs/lean/CascadeExtracted/Extraction/*.lean`,
  and exits with `hax: aeneas exited with non-zero code 1` (114 s). I did not build that Lean 4.35
  project: it needs a second Mathlib, and it is the same pipeline as §5 with older versions.
* Full toolchain (OCaml engine, needed for `legacy-lean`), after the user installed `opam`:
  * `opam init -y --disable-sandboxing --bare` (20 s), `opam switch create hax 5.4.1 -y`
    (115 s; `setup.sh` requires exactly OCaml 5.4.1).
  * `git clone --depth 1 --branch cargo-hax-v0.5.0 https://github.com/cryspen/hax.git && ./setup.sh -j 16`
    (444 s, `logs/hax-full-install.log`): the Rust part installed `cargo-hax`,
    `driver-hax-frontend-exporter`, `hax-export-json-schemas`, … into `~/.cargo/bin` (pulling
    toolchain nightly-2025-11-08), then `opam install ./engine` failed with exit 31. Verbatim from
    `~/.opam/log/hax-engine-*.out`:
    `Error: could not find [hax-export-json-schemas] in PATH. … you have ~/.cargo/bin in your PATH (looks like it's **NOT** the case!).`
  * Fix: rerun only the engine step with `~/.cargo/bin` on `PATH`:
    `PATH=$HOME/.cargo/bin:$PATH OPAMJOBS=16 OCAMLRUNPARAM=o=20 OPAMASSUMEDEPEXTS=1 opam install --yes ./engine`
    → `installed hax-engine.0.5.0` (157 s, `logs/hax-full-install-2.log`). No extra root package
    was needed. Total install ≈ 12 min.
* `cargo hax into legacy-lean` (full toolchain, 1.6 s): extracts the **whole** crate, `plan.rs`
  included (`logs/hax-legacy-lean-wholecrate.lean.txt`). But the generated `plan` code does not
  typecheck against the hax Lean prelude (Lean v4.29.0-rc1, depends only on `Qq`, no Mathlib):
  `Unknown identifier alloc.vec.from_elem`, `Unknown constant rust_primitives.hax.folds.fold_return`,
  `failed to synthesize … IntoIterator (RustSlice PlanChild)`, `Unknown identifier core_models.f64.Impl.is_finite`,
  … (`logs/hax-legacy-lean-build.log`, 84 s including the prelude build). With
  `cargo hax into -i '-cascade_extracted::plan::**' legacy-lean` the `rng` + `stage` extraction
  (476 lines, 347 non-comment) builds cleanly (1.5 s, `logs/hax-legacy-lean-2.log`).
* Proof on the hax extraction, `hax/proofs/legacy-lean/RoundHax.lean` (103 lines, 84 non-comment;
  check 1.4 s, `logs/hax-legacy-lean-proof.log`): `round_bijective` = the extracted
  `Impl_1.round` satisfies the Std.Do triple `⦃⌜True⌝⦄ round c k ⦃⇓ r => ⌜r = roundM c k⌝⦄`
  (no panic, no divergence), and `roundInvM · k` is a two-sided inverse of `roundM · k`.
  `mvcgen` generated one goal; `simp` + `rfl` closed it. Axioms: `propext`, `Classical.choice`,
  `Quot.sound`. `mvcgen` prints "experimental … avoid using it in production projects". I did not
  do `block` or `stage_chain_id` here (`block` is a `while_loop` combinator; same work as §5).

## 7. Verus

Done by a sub-agent; I re-ran both files myself (`verification results:: 44 verified, 0 errors`
in 1.6 s and `10 verified, 0 errors` in 1.0 s) and checked that neither file contains `assume`,
`admit` or `external_body`. Logs: `logs/verus-*.log`.

| Property | File / item | Result | Wall time |
|---|---|---|---|
| (i) `round_inv(round(c,k),k) == c` and `round(round_inv(c,k),k) == c`, all `c`, `k` | `verus/philox_verus.rs`: `theorem_round_inv_round`, `theorem_round_round_inv` | proved | 1.4–1.6 s for the whole file |
| (ii) same for the 10-round `block` / `block_inv` (keys `k + r·W mod 2^32`) | same file, `lemma_inv_rounds_rounds` + exec wrappers | proved | same run |
| (iii) `stage_chain_id` injective on `stage_tag < 4096`, `local_id < 2^20` | same file, `by (bit_vector)` | proved | same run |
| (iv) `validate_structure` returning `Ok` ⇒ `order` is a permutation of `0..dim` (incl. surjectivity via vstd `unique_seq_to_set` / `lemma_subset_equality`), parent before child, unique children, loc parents in `R \ {p(i)}`, R before C | `verus/plan_verus.rs` | proved | 1.0–1.2 s |

* The exec functions keep the Rust bodies (`wrapping_mul`, `as u32`, `>> 32`, the `while` loop in
  `block`); each is tied to its spec fn by `ensures`. Changes: named return values, no
  attributes/derives, `PhaseDomain`/`Substream`/`derive_phase_key` omitted; in `plan_verus.rs`
  a `PlanChildI` without the `f64` fields, `vec![x; n]` → push loops, `for`/`enumerate` → indexed
  `while`, `for idx in [c, p]` → two `if`s with the same errors in the same order. The `f64`
  checks are not modelled.
* Not vacuous: compiled with `verus --compile`, the binaries pass the three KAT vectors, 10 000
  round trips and the `plan.rs` test cases; each of 8 deliberate bugs (missing parent check,
  missing R-after-C check, missing duplicate check, missing loc-parent check, wrong `M0inv`,
  key bumped one round early, wrong key in the XOR, stage range widened to 8192) makes
  verification fail (`logs/verus-mutations.log`).
* LOC (non-blank, non-comment; spec+proof = spec/proof fns, `requires`/`ensures`/`invariant`/
  `decreases`, `proof {}` blocks, ghost lets, asserts): `philox_verus.rs` exec 91 (≈40 original,
  ≈35 new inverse code, ≈10 wrappers), spec+proof 187, runtime test 24; `plan_verus.rs` exec 107,
  spec+proof 148, test 32.
* Notes: in spec code `int as u32` is not truncation, so specs use `%` and `by (bit_vector)`
  lemmas bridge the two; `by (compute_only)` cannot evaluate the KAT vectors (stops at
  `clip(u32, …)`); `by (bit_vector)` proved `mul32(lo32(M0·x), M0inv) == x` at once; the vstd in
  this release changed `Set::new` to return `Option<Set>`, so older examples do not compile.

## 8. Kani

Kani 0.68.0 / CBMC 6.11.0, crate `kani/` (path dependency on `../extracted`; `round_inv` and
`block_inv` are copied in because the tested `round_inv` is private to a test module).
Command `cargo kani --harness harnesses::<h> --exact`; logs `logs/kani-<h>.log`.

| Harness | Result | Wall time |
|---|---|---|
| `stage_chain_id_injective_in_range` | `VERIFICATION:- SUCCESSFUL` | 0.85 s |
| `stage_chain_id_not_injective_unbounded` (`should_panic`: finds the aliasing counterexample) | `VERIFICATION:- SUCCESSFUL (encountered one or more panics as expected)` | 0.28 s |
| `bump_key_injective` | `VERIFICATION:- SUCCESSFUL` | 0.35 s |
| `multiplier_inverse_lanes` (`lo32(M·x)·M⁻¹ == x`, one symbolic `u32`, CaDiCaL) | timeout, no verdict | 1200 s |
| `multiplier_inverse_m0_kissat` (M0 only, Kissat) | timeout, no verdict | 900 s |
| `round_inv_after_round` | timeout, no verdict | 900 s |
| `round_after_round_inv` | timeout, no verdict | 900 s |
| `block_inv_after_block` (unwind 11) | timeout, no verdict | 1500 s |

Every timeout was `timeout N` → exit 124, with the log ending at CBMC's `Running propositional
reduction`; no CBMC error. The SAT instance is small (3 536 variables, 23 021 clauses for the lanes
harness) but the modular-inverse identity of a 32×32 multiply is a classic hard case for
bit-blasting. Kani is good for `stage_chain_id` and useless for the Philox multiply.
118 lines (harnesses + copies of the inverses).

## 9. Bottlenecks and tool notes

* Lean `decide` on a 14-element `List (BitVec 32)` statement times out both in the elaborator
  and with `decide +kernel`; mapping to `ℕ` by `rfl` first makes it instant.
* Aeneas cannot extract `return`/`break` out of nested loops, nor any `f64` code. The validator
  had to be rewritten into flat loops over index slices to be extracted at all.
* Aeneas `step*` is strong: it discharged every bounds, overflow and cast obligation in `round`,
  `bump_key`, the `i32` loop counter and the four validator loops; what remained was pure
  bit-vector or list algebra.
* `simp` on goals that mention `Std.Array U32 4#usize` sometimes fails with "target expression is
  not type-correct under the implicit transparency level" (from the `4 ≤ Usize.cMax` proof in
  the array literal); stating the step as a separate lemma (`blockFromBV_of_ge`) avoided it.

## 10. Findings about the Rust code

* `stage_chain_id` does not check its ranges: `local_id ≥ 2^20` aliases `local_id mod 2^20` in
  the same stage, and `stage_tag ≥ 2^12` loses its high bits (`stage_chain_id(4096, 0) = 0 =
  stage_chain_id(0, 0)`). Proved in Lean (`stage_chain_id_boundary`) and tested in Rust.
* `Substream` silently wraps `subdraw_lane` (`wrapping_add`), so a substream has period exactly
  `2^34` words (`substream_period`). No check or debug assertion guards this.
* Counter collision freedom holds only under one key. Across `PhaseDomain`s, separation rests on
  `derive_phase_key` producing distinct keys; it keeps 64 of the 128 output bits of a bijective
  block, so distinct phases give distinct keys only with overwhelming probability, not provably.
* `FunnelTransform::from_parts` checks none of the plan invariants (Spec Finding F-1);
  `validate_frozen_plan` is the missing check.

## 11. Verdict

| | Lean (hand mirror, Part A) | Aeneas → Lean | Hax legacy → Lean | Verus | Kani |
|---|---|---|---|---|---|
| round bijective | yes | yes (on extraction) | yes (on extraction) | yes | timeout |
| block bijective | yes | yes | not attempted | yes | timeout |
| stage_chain_id injective | yes | yes | not attempted | yes | yes (bounded = full for u32) |
| collisions, substream stream/period | yes | — | — | — | — |
| validator Ok ⇒ permutation + parent-before-child | — | yes, but only on a flat rewrite | extraction does not typecheck | yes, on a light rewrite | — |
| validator f64 checks | — | no (`F64` absent) | no (`f64` models missing) | not modelled | — |
| Proof LOC (non-comment) | 188 | 218 (rng) + 154 (plan) | 84 | 187 + 148 | 118 |
| Check time | 5.6 s | 4–6 s | 1.4 s | 1.0–1.6 s | 0.3 s / timeout |
| Install | already there | 10 s download + 91 s toolchain | 1 s (standalone) / ≈12 min with opam | 3 s | 15 s |

**Verdict.** For this codebase Verus is the better day-to-day tool and Aeneas → Lean is the better
tool for the proofs that matter for the Track 2 claims.

* Verus verified everything asked of it, about the code as written (modest restatement for
  `Vec<PlanChild>` with `f64`), in about a second, and `by (bit_vector)` makes the Philox algebra
  nearly free. Its proofs live next to the code and fail when the code is broken (8/8 mutants
  caught). It is the best fit for CI on the Rust side.
* Aeneas gives Lean terms produced mechanically from the compiled MIR, so the proofs are about
  the real code with no hand mirror, and they sit in the same Lean/Mathlib world as Track 1 and
  Part A (same Lean 4.36 / Mathlib pins, so the builds are shared). `step*` removed all the
  panic/overflow bookkeeping. Its weak spots are control flow (no `return`/`break` out of nested
  loops) and floats (no `F64`): the validator had to be rewritten into flat loops over index
  slices before it could be extracted, which is a real cost for numerical code.
* Hax: in 0.5.0, `cargo hax into lean` *is* Charon + Aeneas (older pins), so it adds nothing over
  calling Aeneas directly. The `legacy-lean` OCaml engine extracts more of the crate (the nested
  loops of `plan.rs` included) and the `rng` part was easy to verify with `mvcgen`, but its
  prelude lacks the `Vec`/iterator/`f64` models the validator needs, uses Lean 4.29-rc1 without
  Mathlib, and calls `mvcgen` experimental.
* Kani is fine for cheap bounded facts and counterexamples (`stage_chain_id` aliasing) but cannot
  do the 32-bit multiply.
* Recommendation: keep `lean/Cascade/Rng.lean` as the spec-level result; add the Aeneas
  extraction of `rng.rs` + `stage_chain_id` with `RoundProof.lean` as the code-level link (it is
  cheap to regenerate); use Verus for the validator and other control-heavy integer code.
