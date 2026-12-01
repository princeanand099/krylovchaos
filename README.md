# Finite-Temperature Bounds on Operator Growth and Quantum Chaos

Prince Anand · November 2026

Microscopic bounds relate the quantum Lyapunov exponent $\lambda_{L,T}$ of thermally regulated out-of-time-order correlators to the Wightman Lanczos growth rate $\alpha_T^{(W)}$ for $r$-local many-body Hamiltonians. Using a method-of-characteristics inequality on the Krylov chain and a Wightman-orthogonalized operator-size filtration, we obtain non-asymptotic exponential tail bounds and reduce $\lambda_{L,T} \le 2\alpha_T^{(W)}$ at arbitrary $\beta \ge 0$ to a static equilibrium estimate on the Gibbs state. By Dyck-path comparison with the Meixner chain, we establish $2\liminf_{n\to\infty} b_{n,T}^{(W)}/n \le 2\pi/(\beta+2\kappa) < 2\pi/\beta$ ($\beta > 0$) without smoothness hypotheses, together with holomorphy of the regulated four-point correlator on $|\mathrm{Im}\,z| < \frac{1}{2}\max(r_W, r_V)$. For arbitrary non-commuting $r$-local qubit Hamiltonians in any spatial dimension $d \ge 1$ at $\beta \in [0, \beta_{\mathrm{wc}}]$, a depolarized projective $2$-design cluster expansion yields a global quantum reverse-Poincaré inequality and, under uniform linear domination of the finite-volume Wightman Lanczos coefficients, proves $\lambda_{L,T} \le 2\alpha_T^{(W)} \le 2\pi/(\beta+2\kappa)$ for both Wightman-commutator and Maldacena–Shenker–Stanford regulated correlators.

## Manuscript

- **PDF**: [`Finite Temp Krylov Chaos.pdf`](Finite%20Temp%20Krylov%20Chaos.pdf)
- **LaTeX source**: [`finite_temp_krylov_chaos.tex`](finite_temp_krylov_chaos.tex)

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorems 1.1(a)–(b), 1.2(a)–(c), and 1.3(a)–(c), Propositions 2.2–2.3, 4.1, 4.3, 6.2, 6.4, 8.1, 8.3, and 9.1(1)–(3), Lemmas 2.1, 3.1, 4.2, 5.1, 6.1, 6.3, 7.1–7.3, 8.2, A.1–A.3, and B.1, and Corollary 6.5. Section 10 (finite-size numerical benchmarks) lies outside the Lean formalization.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1(a) & Lemma 3.1 (Infinite-chain Krylov ODE, tails, complexity) | `KrylovChaos.theorem_1_1a_infinite_chain_complete`, `KrylovChaos.theorem_1_1a_infinite_chain_complete_ereal` | `KrylovChaos/InfiniteChainUnconditional.lean`, `KrylovChaos/LatticeAndAsymptoticExtensions.lean` |
| Theorem 1.1(b), Prop. 4.1, Lemma 4.2, Prop. 4.3 (Filtration & static reduction) | `KrylovChaos.prop_4_1_krylov_filtration`, `KrylovChaos.theorem_1_1b_family_concrete_qubit_bounded_s`, `KrylovChaos.theorem_1_1b_family_majorana_2n_normalized`, `KrylovChaos.prop_4_3_lambdaMSS_arbitrary_product_state_normalized` | `KrylovChaos/Filtration.lean`, `KrylovChaos/HighTempSharpBounds.lean`, `KrylovChaos/TightenedTheoremPackaging.lean` |
| Section 2 (Lemma 2.1, Propositions 2.2–2.3) | `KrylovChaos.lemma_2_1_qubit_exp_bound`, `KrylovChaos.lemma_2_1_majorana_exp_bound`, `KrylovChaos.prop_2_2_wightman_isometry_inner`, `KrylovChaos.prop_2_3_part2_majorana_from_even_H` | `KrylovChaos/HighTempSharpBounds.lean`, `KrylovChaos/MultiSiteConditioningAndPolymers.lean`, `KrylovChaos/WightmanIsometry.lean`, `KrylovChaos/Milestone1CoreRemediation.lean` |
| Theorem 1.2(a) (Wightman spectral exponential integrability & strip width) | `KrylovChaos.theorem_1_2a_concrete_family_exp_bound`, `KrylovChaos.theorem_1_2a_majorana_family_holoStrip` | `KrylovChaos/AnalyticStripAndSmearing.lean`, `KrylovChaos/MultiSiteConditioningAndPolymers.lean` |
| Theorem 1.2(b) & Lemma 5.1 (Meixner comparison & Lanczos growth bound) | `KrylovChaos.theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta`, `KrylovChaos.theorem_1_2b_concrete_qubit_family_rate_bound_nonneg_beta`, `KrylovChaos.theorem_1_2b_majorana_family_rate_bound_nonneg_beta` | `KrylovChaos/AuditRemediation.lean`, `KrylovChaos/MeixnerMomentIdentity.lean` |
| Theorem 1.2(c) (Regulated four-point correlator strip & three-way dominance) | `KrylovChaos.theorem_1_2c_concrete_eq_1_15_even_tau`, `KrylovChaos.theorem_1_2c_general_otoc_strip_tightened`, `KrylovChaos.theorem_1_2c_thermo_limit_otoc_strip_three_way`, `KrylovChaos.theorem_1_2c_majorana_otoc_strip` | `KrylovChaos/AuditRemediation.lean`, `KrylovChaos/MainTheoremPackaging.lean`, `KrylovChaos/MultiSiteConditioningAndPolymers.lean` |
| Section 6 (Lemmas 6.1, 6.3, Propositions 6.2, 6.4, Corollary 6.5) | `KrylovChaos.prop_6_2_sharp_r_local_high_temp`, `KrylovChaos.lemma_6_3_product_exp_cumulant_bound`, `KrylovChaos.prop_6_4_part2_extended`, `KrylovChaos.cor_6_5_all_time_Zd_lattice` | `KrylovChaos/HighTempSharpBounds.lean`, `KrylovChaos/ProductExpCumulant.lean`, `KrylovChaos/EntropicDecoupling.lean`, `KrylovChaos/LatticeAndAsymptoticExtensions.lean` |
| Theorem 1.3(a)–(c) & Lemmas 7.1–7.3 (High-temperature reverse Poincaré & chaos bound) | `KrylovChaos.theorem_1_3a_high_temp_eq_1_20`, `KrylovChaos.theorem_1_3b_static_high_temp`, `KrylovChaos.theorem_1_3b_high_temp_clean`, `KrylovChaos.theorem_1_3c_unified_complete` | `KrylovChaos/MainTheoremPackaging.lean`, `KrylovChaos/TightenedTheoremPackaging.lean`, `KrylovChaos/AuditRemediation.lean` |
| Section 8 (Proposition 8.1, Lemma 8.2, Proposition 8.3) | `KrylovChaos.prop_8_1_araki_1d_independent_r_R`, `KrylovChaos.lemma_8_2_ising_hs_mixture_eq_8_3`, `KrylovChaos.prop_8_3_ising_explicit_eq_8_4_cosh` | `KrylovChaos/MainTheoremPackaging.lean`, `KrylovChaos/AuditRemediation.lean` |
| Section 9 & Appendix B (Proposition 9.1(1)–(3), Lemma B.1) | `KrylovChaos.prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO`, `KrylovChaos.prop_9_1_part1_infinite_vol_entire`, `KrylovChaos.prop_9_1_part2_eq91_violates_H2_eventually`, `KrylovChaos.prop_9_1_part3_doubleWell_end_to_end_eq_9_3`, `KrylovChaos.lemma_B_1_part1_complete_with_simple` | `KrylovChaos/AuditRemediation.lean`, `KrylovChaos/AnalyticStripAndSmearing.lean`, `KrylovChaos/TightenedTheoremPackaging.lean`, `KrylovChaos/DoubleWellKrylovLimit.lean`, `KrylovChaos/LatticeAndAsymptoticExtensions.lean` |
| Appendix A & Classical Foundations (Lemmas A.1–A.3, Carleman, Kotecký–Preiss, Vitali, Araki 1D) | `KrylovChaos.lemma_A_3_multiType_connected_polymer_sum_eq_A4`, `KrylovChaos.carleman_deficiency_zero`, `KrylovChaos.kotecky_preiss_convergence`, `KrylovChaos.vitali_power_series_convergence`, `KrylovChaos.araki_1d_entire_expansional` | `KrylovChaos/MultiSiteConditioningAndPolymers.lean`, `KrylovChaos/CarlemanJacobi.lean`, `KrylovChaos/KoteckyPreiss.lean`, `KrylovChaos/VitaliAnalytic.lean`, `KrylovChaos/ArakiOneDim.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/krylovchaos.git
cd krylovchaos
lake exe cache get
lake build KrylovChaos Solution
```

## Verification

```bash
lake env lean KrylovChaos/AuditAxioms.lean
lake comparator
```

`KrylovChaos/AuditAxioms.lean` checks axiom dependencies across 356 declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the 21 standalone concrete headline challenge statements in `comparator/Challenge.lean` against `comparator/Solution.lean` (covering Theorems 1.1(a)–(b), 1.2(a)–(c), 1.3(a)–(c), Propositions 8.1 and 8.3, and Proposition 9.1(1)–(3), including `EReal`-valued `Filter.liminf` bounds for Theorem 1.2(b) and Proposition 9.1(1), arbitrary-subsequence disjunctive Theorem 1.2(c), and explicit 2D Lanczos-basis and $O(E_B^{-2})$ rates for Proposition 9.1(3)).

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (88 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026KrylovChaos,
  author       = {Prince Anand},
  title        = {{Finite-Temperature Bounds on Operator Growth and Quantum Chaos}},
  howpublished = {\url{https://github.com/princeanand099/krylovchaos}},
  month        = {November},
  year         = {2026}
}
```
