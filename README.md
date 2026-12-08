# pudding

Formal verification for [Numenomics](https://github.com/Numenomics/numenomics).
The proof is in the pudding.

This repository starts with the **Cascade v5.4 pilot**. It covers two tracks:

1. **Lean 4 + Mathlib** (`lean/`): the Phase 1 frozen pullback
   `T = T_nc ∘ T_aff ∘ T_qtm` and Route A (`Tier0DefensiveIS`), stated for every
   dimension `d`.
2. **Rust code verification** (`rust-verify/`): bit-exact `Philox4x32` and
   `stage_chain_id`, plus a Verus vs. Aeneas/Hax tooling bake-off.

The spec is pinned to `Numenomics/numenomics@d493d01` (PR #6, `feat/cascade-v5.4-highd-pdmp`).

| File | Content |
|---|---|
| [`lean/Cascade/Spec.lean`](lean/Cascade/Spec.lean) | Frozen definitions and every target statement, written as a `Prop` |
| [`SPEC_MAPPING.md`](SPEC_MAPPING.md) | Each Lean definition mapped to its Rust line and design-doc formula |
| [`lean/Cascade/Transform.lean`](lean/Cascade/Transform.lean) | Transform theorems (bijection, Jacobians, VJP, pullback measure) |
| [`lean/Cascade/DefensiveIS.lean`](lean/Cascade/DefensiveIS.lean) | Route A theorems (unbiased `Ẑ`, 0.50 ESS floor, `χ²` finiteness) |
| [`lean/Cascade/Rng.lean`](lean/Cascade/Rng.lean) | Philox bijectivity, `stage_chain_id` injectivity, substream stream identity |
| [`lean/Cascade/Audit.lean`](lean/Cascade/Audit.lean) | `#print axioms` for every exported theorem |
| [`rust-verify/`](rust-verify/) | Extracted Rust, Verus / Aeneas / Hax / Kani attempts, `NOTES.md` |
| [`REPORT.md`](REPORT.md) | Theorem inventory, axiom audit, spec findings, effort calibration |

## Build

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd lean
lake exe cache get      # prebuilt Mathlib
lake build              # builds every proof and prints the axiom audit
```

## Rules

* No `sorry`, `admit`, `axiom`, `native_decide` or `bv_decide`. The audit allows only
  `propext`, `Classical.choice` and `Quot.sound`.
* `Spec.lean` is frozen. A proof must have exactly the type of its `Spec` statement.
  Any change to a statement is logged as a Spec Finding in `REPORT.md`.
