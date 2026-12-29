# Armstrong and Shen's (2016) Question Answered: No, Uniform Lipschitz Estimates Can Fail in Almost-Periodic Homogenization

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/NBZJX.RRRVR  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748613  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748612

## Abstract

Armstrong and Shen (Comm. Pure Appl. Math. 2016) proved uniform Lipschitz estimates for elliptic equations −div(A(x/ε)∇u_ε) = 0 with Hölder continuous almost-periodic coefficients whose almost-periodicity modulus ρ_A(R) decays like (log R)^(−N) with N > 5/2, and asked whether such estimates hold for general uniformly almost-periodic coefficients. We show that they do not, in every dimension d ≥ 2. For every δ ∈ (0, 1/4) and every non-increasing function ω : [1, ∞) → (0, ∞) with ω(R) → 0 and ∫_1^∞ ω(R) dR/R = ∞, we construct a smooth symmetric limit-periodic field A with (1 − δ)I ≤ A ≤ (1 + δ)I and ρ_A ≤ ω for which the uniform Lipschitz estimate fails, both in the interior and in its L²-averaged large-scale form. The Dini condition ∫_1^∞ ω(R) dR/R < ∞ is therefore necessary for a uniform Lipschitz estimate over the class {A : ρ_A ≤ ω}, and no logarithmic rate with N ≤ 1 suffices. In dimension two we also construct a smooth limit-periodic field for which the solutions on the unit disk with the fixed boundary datum x_1 have interior gradients that tend to infinity along a sequence ε → 0. The same happens for a quasiperiodic field that is smooth in physical space and has a continuous lift to the four-dimensional torus. Hence the Hölder regularity of the lift in the recent arbitrary-frequency theorem of Niu, Wang, Xu, and Zhuge (2026) cannot be relaxed to continuity, even at large scales and for coefficients that are smooth in physical space.

## Contents

- `paper/almost_periodic_lipschitz_failure_v1.pdf`: the paper (v1, 27 pages).
- `paper/almost_periodic_lipschitz_failure_v1.tex`: its LaTeX source.
- `lean/`: Lean 4.37.1 formalization of Theorem 1.1, Theorem 1.2, and Corollary 1.3 (given `ClassicalEllipticPDE`).
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 and `nanoda 0.4.32` checked all 3 main results of version 1 of the paper (Theorem 1.1, Theorem 1.2, and Corollary 1.3), and Comparator matched all 3 proved main declarations to their stated Lean declarations in `RegistryChallenge.lean`. All 3 main results are conditional on one explicit typed hypothesis bundle `ClassicalEllipticPDE` collecting seven classical textbook elliptic PDE existence and regularity results (assumed as hypotheses rather than proved in this formalization, with no custom axioms and no steps of this paper's own proof assumed). Supporting lemmas and their simplifications are documented in [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv).

- Lean 4 source: https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/tree/main/lean (checked with `lake comparator` and `nanoda`).
- Local verification (from `lean/`): `./scripts/check.sh`.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean formalization and documentation (`lean/`, `README.md`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 11:05:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982157** (`2026-12-29 11:10:08 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (32 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 17:15:21 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
