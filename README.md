# KrylovChaos — Lean 4 Formalization

Ground-up Lean 4 (`v4.35.0`) formalization of **Prince Anand**, *Finite-Temperature Bounds on Operator Growth and Quantum Chaos* (2026), built strictly on standard Mathlib `v4.35.0` with **zero custom axioms**, **zero `sorry`s**, and **zero external literature hypotheses**.

- Manuscript PDF: [`FiniteTempKrylovChaos.pdf`](FiniteTempKrylovChaos.pdf)
- Manuscript TeX: [`finite_temp_krylov_chaos.tex`](finite_temp_krylov_chaos.tex)
- Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, `leanprover/comparator` `v4.35.0`
- Coverage: **85** library modules under `KrylovChaos/` (**15** concrete non-vacuity checks in `KrylovChaos/SanityChecks.lean`), **329** headline theorems verified via `#print axioms` in `KrylovChaos/AuditAxioms.lean`, and **40** locked headline theorems verified by `lake comparator`.
- Axioms: Strictly a subset of `[propext, Classical.choice, Quot.sound]`.
- Scope note: Section 10 / Table 1 of the manuscript consists of floating-point numerical benchmarks and lies outside the scope of the Lean 4 formalization.

## Headline Theorem-to-Lean Mapping

| Manuscript Result | Concrete Lean Declaration(s) | Module(s) | Locked in `comparator` |
|---|---|---|---|
| Thm. 1.1(a), Lemma 3.1 (Infinite-chain Krylov ODE, Carleman uniqueness, Eqs. 1.12–1.13, `limsup ≤ 2α`) | `theorem_1_1a_infinite_chain_complete`, `theorem_1_1a_finite_tail`, `theorem_1_1a_finite_complexity` | `InfiniteChainUnconditional.lean`, `KrylovTail.lean` | Yes (4) |
| Prop. 2.2, Prop. 2.3, Lemma 2.1 (Wightman isometry, Eq. 2.8, Majorana Eq. 2.10, qubit & Majorana `heisenbergEvol` bounds) | `prop_2_2_wightman_isometry_inner`, `eq_2_8_hs_commutator_size_identity`, `prop_2_3_part2_majorana_from_even_H`, `lemma_2_1_qubit_exp_bound`, `lemma_2_1_majorana_exp_bound` | `QubitAlgebra.lean`, `WightmanIsometry.lean`, `MajoranaAlgebra.lean`, `CausalNormBounds.lean`, `MultiSiteConditioningAndPolymers.lean` | — |
| Prop. 4.1, Lemma 4.2, Prop. 4.3, Thm. 1.1(b), Eq. (1.11) (Krylov filtration, product-state bound, Hermitian `sSup`, static reduction) | `prop_4_1_krylov_filtration`, `theorem_1_1b_static_reduction`, `prop_4_3_product_state_static_bound`, `prop_4_3_lambdaMSS_arbitrary_product_state_normalized`, `lambdaMSS_eq_sSup_hermitian` | `Filtration.lean`, `ProductStateLambdaMSS.lean`, `Theorem11bConcrete.lean`, `TightenedTheoremPackaging.lean` | Yes (3) |
| Thm. 1.2(a) (Concrete qubit & Majorana `exp((β/2 + κ') |ω|)` integrability, Eq. 1.15, `β/2 + κ ≤ r_W`) | `theorem_1_2a_concrete_family_exp_bound`, `theorem_1_2a_majorana_family_holoStrip`, `theorem_1_2a_concrete_family_holoStrip`, `theorem_1_2a_laplace_identity`, `theorem_1_2a_even_exp_moment` | `AnalyticStripAndSmearing.lean`, `MultiSiteConditioningAndPolymers.lean`, `ConcreteSpectralStrip.lean`, `SpectralDyck.lean` | Yes (4) |
| Thm. 1.2(b), Lemma 5.1 (Integral differentiation, Meixner `sech` identity, Eq. 1.16 `EReal`, finite `r_W`, convergent rate, Majorana) | `iteratedDeriv_holo_eq_spectral_moment`, `theorem_1_2b_from_holoStripHalfWidth_ereal`, `theorem_1_2b_from_holoStripHalfWidth_finite`, `theorem_1_2b_convergent_rate_chain`, `theorem_1_2b_majorana_rate_bound` | `MainTheoremPackaging.lean`, `AnalyticStripAndSmearing.lean`, `MultiSiteConditioningAndPolymers.lean`, `MeixnerMomentIdentity.lean`, `SpectralDyck.lean` | Yes (5) |
| Thm. 1.2(c) (Three-way Eq. 1.17 `liminf`, `S_OTOC = (1/2) max(r_W, r_V)`, one-sided extensions, Majorana strip) | `theorem_1_2c_general_otoc_strip_complete`, `theorem_1_2c_thermo_limit_otoc_strip_three_way`, `theorem_1_2c_majorana_otoc_strip`, `theorem_1_2c_otoc_dominance` | `AnalyticStripAndSmearing.lean`, `MultiSiteConditioningAndPolymers.lean`, `MainTheoremPackaging.lean`, `TimeOrderedOTOC.lean` | Yes (2) |
| Lemmas 6.1–6.3, Prop. 6.2 & 6.4, Cor. 6.5 (Sharp `3/2` bound, product-exp cumulant, entropic decoupling, all-time LR) | `prop_6_2_sharp_r_local_high_temp`, `lemma_6_3_product_exp_cumulant_bound`, `normalizedTrace_exp_mul_exp_eq_polymerZ`, `prop_6_4_part2_extended`, `prop_6_4_decoupling_combine`, `cor_6_5_all_time_eq_6_10` | `HighTempSharpBounds.lean`, `ProductExpCumulant.lean`, `EntropicDecoupling.lean`, `Cor65LatticeBound.lean` | Yes (1) |
| Lemmas 7.1–7.3, Thm. 1.3(a)–(c) (Multi-site Eq. 7.10, exact Eq. 1.20, static/dynamical `54`/`216`, Eq. 1.24, `sSup` Lyapunov bound) | `lemma_7_2_high_temp_normalized`, `lemma_7_3_part1_eq_7_10`, `theorem_1_3a_high_temp_eq_1_20`, `theorem_1_3b_static_high_temp`, `theorem_1_3b_high_temp_clean`, `theorem_1_3c_concrete_family_with_eq_1_24`, `theorem_1_3c_sSup_lyapunov_bound` | `HighTempParams.lean`, `MultiSiteConditioningAndPolymers.lean`, `MainTheoremPackaging.lean`, `TightenedTheoremPackaging.lean` | Yes (5) |
| Prop. 8.1, Lemma 8.2, Prop. 8.3 (All-temp 1D Araki `(r, R)`, active-edge Ising Eq. 8.4 `cosh²`) | `prop_8_1_araki_1d_independent_r_R`, `lemma_8_2_hubbard_stratonovich_identity`, `prop_8_3_ising_explicit_eq_8_4_cosh`, `prop_8_3_product_bernoulli_reverse_poincare` | `ArakiOneDimAllTemp.lean`, `ClassicalIsingConcrete.lean`, `MainTheoremPackaging.lean` | Yes (4) |
| Prop. 9.1(1)–(3), Lemma B.1 (Infinite-vol Gaussian entireness, normalized geom-mean, bimodal Eq. 9.1, `D × D` double-well Eq. 9.3, `O(E_B⁻²)` rates, literal Eq. B.2 & exact spectral counts) | `prop_9_1_part1_infinite_vol_entire`, `prop_9_1_part1_geom_mean_sqrt_n_normalized`, `prop_9_1_part2_eq91_violates_H2_eventually`, `prop_9_1_part3_doubleWell_end_to_end_eq_9_3`, `prop_9_1_part3_explicit_inv_EB_sq_rates`, `lemma_B_1_eq_B2_explicit`, `lemma_B_1_part1_complete` | `AnalyticStripAndSmearing.lean`, `GaussianSmearingBridge.lean`, `TightenedTheoremPackaging.lean`, `DoubleWellKrylovLimit.lean`, `Section9EndToEnd.lean` | Yes (7) |
| Appendix A & Classical Foundations (Multi-type connected-polymer Eq. A.4, Carleman, Kotecký–Preiss, Vitali/Montel, Araki 1D) | `lemma_A_3_multiType_connected_polymer_sum`, `carleman_deficiency_zero`, `kotecky_preiss_convergence`, `vitali_power_series_convergence`, `araki_1d_entire_expansional` | `MultiSiteConditioningAndPolymers.lean`, `CarlemanJacobi.lean`, `KoteckyPreiss.lean`, `VitaliAnalytic.lean`, `ArakiOneDim.lean` | Yes (5) |
| Non-vacuity witnesses & concrete small-case checks | **15** concrete checks (`Nmax = 1, b 1 = 1`; interacting `N = 2, H = Z₀ Z₁, A = X₀`; `N = 4, Δ = 2`; `D = 4`; `r = 2`) | `KrylovChaos/SanityChecks.lean` | — |

## Check It Yourself

```bash
lake build
lake env lean KrylovChaos/AuditAxioms.lean
lake comparator
```
