<!-- LIVE-LINKS-START -->
**Machine-checked in Lean 4 (v4.37.1), checked by nanoda 0.4.32 and Comparator.**

All three main results of the paper (`theorem_1_1`, `theorem_1_2`, and `corollary_1_3`, corresponding to Theorem 1.1, Theorem 1.2, and Corollary 1.3), together with Lemma 3.1 and the needed parts/specializations of Lemmas 2.1, 2.2, 3.2, 4.1, 4.2, 4.3, and Proposition 6.1, compile with no custom axioms and no `sorry` in proof modules, using Lean's three standard axioms together with one explicit typed hypothesis bundle `ClassicalEllipticPDE`. The structure `ClassicalEllipticPDE` collects seven classical textbook elliptic PDE existence and regularity results (Evans, *Partial Differential Equations*, Ch. 6; Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, Ch. 6 and 8; Jikov–Kozlov–Oleinik, *Homogenization of Differential Operators*, §1.1) that are assumed as explicit theorem hypotheses rather than proved in this formalization; every step of this paper's own proof—including the dyadic scale extraction, $D_6$-invariant hexagonal bump media, Hellmann–Feynman perturbation and $D_6$-isotropy, existence of twin scale-invariant modes, uniform corrector and stream-function bounds, annular averaging, glued macroscopic profile and summable residual bounds, weak maximum principle, integration by parts and Poincaré inequalities, direct-sum lifting to all $d \ge 2$, and the single-scale barrier and homogenization error estimate—is formalized directly in Lean.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | All 3 main results and all 8 mapped supporting declarations (given `ClassicalEllipticPDE`, with supporting simplifications noted below) compile cleanly with no `sorry` and no custom axioms | PASS |
| `nanoda 0.4.32` | Independent Lean 4 kernel type-checks the compiled proof environment | PASS |
| Comparator | All 3 proved main declarations match their stated Lean declarations in `RegistryChallenge.lean` (Comparator checks Lean declarations, not the PDF prose) | PASS |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_almost_periodic_lipschitz_failure/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# AlmostPeriodicLipschitzFailure — Lean 4 Formalization

Machine-checked Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization of *Armstrong and Shen's (2016) Question Answered: No, Uniform Lipschitz Estimates Can Fail in Almost-Periodic Homogenization* (version 1, [Zenodo DOI 10.5281/zenodo.25748613](https://doi.org/10.5281/zenodo.25748613)).

Lean 4 source: https://github.com/david44hello/paper_almost_periodic_lipschitz_failure/tree/main/lean

Comments and summaries in this repository are short orientation notes; **what is proved is the Lean statement** in each theorem declaration. See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a guided tour and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full declaration-by-declaration mapping.

## Scope & Explicit External Hypotheses

- **Axioms:** All main declarations in `AlmostPeriodicLipschitzFailure.Paper.Statements` are audited by [PrintAxioms.lean](PrintAxioms.lean) and depend only on Lean's three standard axioms, with no custom axioms and no `sorry` in proof modules.
- **Explicit typed hypotheses (`ClassicalEllipticPDE`) — not proved in this formalization:** Each main theorem takes `hPDE : ClassicalEllipticPDE` as an explicit hypothesis collecting seven standard textbook elliptic PDE results (Evans Ch. 6; Gilbarg–Trudinger Ch. 6 & 8; Jikov–Kozlov–Oleinik §1.1):
  1. `periodic_cell_exists`: Existence of smooth zero-mean $L\Lambda_{\mathrm{hex}}$-periodic correctors for smooth uniformly elliptic symmetric periodic matrices in $\mathbb{R}^2$.
  2. `periodic_cell_param_smooth`: Smooth dependence of the unique zero-mean periodic cell corrector on smooth symmetric matrix perturbations.
  3. `torus_stream_exists`: Existence of jointly smooth zero-mean periodic 2D stream functions for smooth divergence-free zero-mean periodic vector fields on the flat 2-torus.
  4. `dirichlet_ball_exists`: Existence of smooth classical solutions $u \in C^\infty(\overline{B_R(0)})$ to $-\operatorname{div}(A \nabla u) = 0$ on $B_R(0) \subset \mathbb{R}^2$ with linear boundary datum $u(y) = c y_1$ on $\partial B_R(0)$.
  5. `dirichlet_weak_div_forcing`: Lax–Milgram weak $H^1_0(B_R)$ existence for divergence-form forcing $-\operatorname{div}(A \nabla w) = \operatorname{div} F$ with $F \in L^2(B_R; \mathbb{R}^2)$.
  6. `elliptic_interior_reg`: Interior elliptic regularity (Weyl's lemma) showing that a weak $H^1_0(B_R)$ gradient satisfying the $A$-harmonic weak equation on a concentric ball $B_\rho(0)$ agrees a.e. with $\nabla u$ for a smooth classical solution $u$ on $B_\rho(0)$.
  7. `neumann_unit_annulus_exists`: Existence of smooth zero-mean weak Neumann solutions to $-\Delta \Phi = h$ on the fixed unit annulus $\{1 \le |z| \le 2\}$ for smooth zero-mean $h$ (included in the bundle; the finalized `GluedProfile.lean` proof localizes via stream-function shell splicing and does not invoke this field).
- **Directly proved in Lean (no extra hypotheses beyond `ClassicalEllipticPDE`):**
  - Integration by parts on 2D balls and hexagonal cells, plus ball, unit-annulus, and torus Poincaré inequalities (`Proofs/IBPAndPoincare.lean`).
  - Classical weak maximum principle, Dirichlet uniqueness, oddness symmetry, and energy minimality (`Proofs/MaxPrinciple.lean`), plus 2D unit-disk $L^2$ perturbation estimates (`Proofs/Corollary13.lean`).
  - Theorem 1.1, Theorem 1.2, Corollary 1.3, direct-sum lifting from $d=2$ to all $d \ge 2$, Lemma 3.1, and the needed parts/specializations of Lemmas 2.1, 2.2, 3.2, 4.1–4.3, and Proposition 6.1 (as detailed in the table below and in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)).
- **Non-vacuity witnesses:** [AlmostPeriodicLipschitzFailure/Defs/Witness.lean](AlmostPeriodicLipschitzFailure/Defs/Witness.lean) proves concrete non-trivial witnesses for `radialMat`, `IsD6Matrix`, `vHex1`, `IsSymmElliptic`, `IsClassicalEllipticSol`, and positivity, antitonicity on $[1, \infty)$, and decay to $0$ of $w(R) = (\log(e + R))^{-1}$.

## Summary of Main Formalized Results

| Paper Result (v1) | Lean Declaration | Status |
|---|---|---|
| Theorem 1.1 | `AlmostPeriodicLipschitzFailure.theorem_1_1` | `PROVED GIVEN ClassicalEllipticPDE` |
| Theorem 1.2 | `AlmostPeriodicLipschitzFailure.theorem_1_2` | `PROVED GIVEN ClassicalEllipticPDE` |
| Corollary 1.3 | `AlmostPeriodicLipschitzFailure.corollary_1_3` | `PROVED GIVEN ClassicalEllipticPDE` |
| Lemma 2.1 (without $R_k^*$ export or $\frac{1}{4} R_{k_j}^* \le L_j$; (2.2)–(2.4) in `DyadicScales.*`) | `AlmostPeriodicLipschitzFailure.exists_dyadicScales` | `PARTIALLY PROVED` |
| Lemma 2.2 ($C^m$ convergence of defined $A_J$, $\nabla^m A$ almost-periodicity, and $B_l(\cdot/L_l)=0$ not exported) | `AlmostPeriodicLipschitzFailure.dyadic_limitPeriodic_props` | `PARTIALLY PROVED` |
| Lemma 3.1 | `AlmostPeriodicLipschitzFailure.hom_perturbation_D6`, `hom_isotropic_scale_diff` | `PROVED GIVEN ClassicalEllipticPDE` |
| Lemma 3.2 (existence from abstract polar $C^2_\theta$ bounds, without uniqueness) | `AlmostPeriodicLipschitzFailure.exists_scale_invariant_modes` | `PARTIALLY PROVED` |
| Lemma 4.1 ($m=1$ in (4.4); $m=2$ omitted) | `AlmostPeriodicLipschitzFailure.corrector_and_stream_bounds` | `PARTIALLY PROVED GIVEN ClassicalEllipticPDE` |
| Lemma 4.2 (for $g$ smooth in $z$ and jointly $C^1$) | `AlmostPeriodicLipschitzFailure.annular_avg_bound` | `PARTIALLY PROVED` |
| Lemma 4.3 (existential first-order power-law profile `w_tilde` with $\gamma_{j_0}=1$, $\eta_1 \le \eta_*$) | `AlmostPeriodicLipschitzFailure.glued_profile_residual` | `PARTIALLY PROVED GIVEN ClassicalEllipticPDE` |
| Proposition 6.1 (`v_hom` homogenized PDE/boundary condition not exported in statement) | `AlmostPeriodicLipschitzFailure.prop_single_scale` | `PARTIALLY PROVED GIVEN ClassicalEllipticPDE` |

## Reproducing Verification

```bash
./scripts/check.sh
```

Or run the individual steps:

```bash
lake build AlmostPeriodicLipschitzFailure RegistrySolution
lake env lean PrintAxioms.lean
python3 scripts/audit.py
lake --no-cache comparator --config comparator.json
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
