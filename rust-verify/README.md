# rust-verify: Track 2 tool bake-off

Commands assume the repo root `pudding/` as the working directory. `NOTES.md` has the results,
versions, timings and install steps.

| Check | Command |
|---|---|
| Lean, hand-written mirror (all 9 Track 2 targets) | `cd lean && PATH=$HOME/.elan/bin:$PATH lake env lean Cascade/Rng.lean` |
| Rust unit tests (KAT vectors, round inverse, plan validator) | `cd rust-verify/extracted && cargo test` |
| Charon (Rust to LLBC, rng + stage only) | `cd rust-verify/extracted && ~/.local/opt/aeneas-dl/aeneas/charon cargo --preset=aeneas --start-from crate::rng --start-from crate::stage --dest-file ../aeneas/llbc/cascade_extracted.llbc` |
| Aeneas (LLBC to Lean) | `cd rust-verify/aeneas && ~/.local/opt/aeneas-dl/aeneas/aeneas -backend lean -dest . -use-lean-modules false llbc/cascade_extracted.llbc` |
| Lean proofs on the Aeneas output | `cd rust-verify/aeneas && PATH=$HOME/.elan/bin:$PATH lake build CascadeExtracted && lake env lean RoundProof.lean` |
| Verus | `~/.local/opt/verus-dl/verus-x86-linux/verus rust-verify/verus/philox_verus.rs && ~/.local/opt/verus-dl/verus-x86-linux/verus rust-verify/verus/plan_verus.rs && ~/.local/opt/verus-dl/verus-x86-linux/verus rust-verify/verus/indexed_event_heap_verus.rs` |
| Kani (fast harnesses) | `cd rust-verify/kani && for h in stage_chain_id_injective_in_range stage_chain_id_not_injective_unbounded bump_key_injective; do cargo kani --harness harnesses::$h --exact; done` |
| Kani (IEEE-754 `cert.rs` harnesses) | `cd rust-verify/kani && for h in interval_add_sound_and_nan interval_sub_sound_and_nan interval_mul_sound_and_nan interval_sq_sound_and_nan dyadic_trunc_3limb_bounds; do cargo kani --harness cert_kani::harnesses::$h --exact; done` |
| Hax `into lean` (= Charon + Aeneas, standalone binary) | `cd rust-verify/hax && PATH=$HOME/.local/opt/hax-dl:$PATH cargo hax into lean` |
| Hax `into legacy-lean` (OCaml engine) | `cd rust-verify/hax && eval $(opam env --switch=hax) && PATH=$HOME/.cargo/bin:$PATH cargo hax into -i '-cascade_extracted::plan::**' legacy-lean` |
| Lean proof on the hax extraction | `cd rust-verify/hax/proofs/legacy-lean && PATH=$HOME/.elan/bin:$PATH lake build` |
| Lean proofs on the flat validator (Aeneas) | `cd rust-verify/aeneas && PATH=$HOME/.elan/bin:$PATH lake env lean PlanFlatProof.lean` |

## Setup

The commands above assume these tool paths: `~/.local/opt/aeneas-dl` (Aeneas/Charon release
`nightly-2026.12.07-7d2dc39`), `~/.local/opt/verus-dl` (Verus release
`0.2026.12.06.d8ac11a`), `~/.local/opt/hax-dl` (hax 0.5.0) and an opam switch `hax`. `NOTES.md`
has the download and install commands. Verus needs its pinned Rust toolchain:
`rustup toolchain install 1.100.1-x86_64-unknown-linux-gnu`.

The two Lake projects pin their dependencies by git commit. Fetch them before the first build:

```bash
cd rust-verify/aeneas && lake update && lake exe cache get && lake build
cd rust-verify/hax/proofs/legacy-lean && lake update && lake build
```

Aeneas `nightly-2026.12.07-7d2dc39` pins the same Lean (v4.36.0) and Mathlib commit (`fc4f59e`)
as `lean/`, so `lake exe cache get` downloads the prebuilt Mathlib. The hax prelude
(`cargo-hax-v0.5.0`) uses Lean v4.29.0-rc1 and builds its own small dependencies.
