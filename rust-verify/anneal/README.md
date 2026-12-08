# Anneal (google/anneal 0.2.0-alpha.16)

Both crates hold functions copied **verbatim** from numenomics@d493d01. Results and limits are in
`../../REPORT.md` §5.

| Crate | Function | Status |
|---|---|---|
| `stage/` | `stage_chain_id` | `[SCOPED] VERIFIED`: exact equality with a `BitVec 32` model for all `u32` inputs, plus injectivity on `stage_tag < 2^12`, `local_id < 2^20` (log: `../logs/anneal-stage-verify.log`) |
| `philox/` | `Philox4x32::round` | captures under experimental Profile v2; no proof (the v2 symbolic executor does not step through the `wrapping_mul` sysroot calls) |

## Setup (no Nix needed)

```bash
cargo install --locked cargo-anneal --version 0.2.0-alpha.16
gh release download anneal-toolchain-8e11dc48c59a-a9789be44093a2e1 -R google/anneal
cargo anneal setup --local-archive anneal-toolchain-linux-x86_64.tar.zst
cargo anneal verify --request rust-verify/anneal/stage/request.json
```

Proof modules must start with `prelude` and import only pinned modules, never `Init` as a
whole. Do not import `Anneal.MirSymExec.SymTree` from a non-module proof: the audit rejects its
realised `List.foldr.eq_def`. Use `symRun_entry_behavior` from `Anneal.MirSymExec` instead.
