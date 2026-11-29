/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.BimodalExact
import KrylovChaos.ConcreteOTOCStrip
import KrylovChaos.DoubleWellKrylovLimit
import KrylovChaos.HighTempChaosBound
import KrylovChaos.HighTempParams
import KrylovChaos.MainTheoremPackaging
import KrylovChaos.Milestone1CoreRemediation
import KrylovChaos.Section9EndToEnd
import KrylovChaos.ShiftedCommutatorAndThm13c

/-!
# Tightened Concrete Theorem Packaging & Quantitative Corollaries

This module provides:
1. **Proposition 9.1(2)** (`bimodalRhoHalfDiag_sq_eq_bimodalState`, `bimodalJADiag_eq_jBeta_witness`,
   `prop_9_1_part2_eq91_violates_H2_eventually`): exact matrix identification connecting
   `BimodalExact` to `ManyBodySetup.bimodalState` and `eq91WitnessOp`, plus the `∀ N ≥ N₀, ∀ ε ∈ (0, 1/4]`
   violation of Hypothesis (H2) for Eq. (9.1).
2. **Proposition 9.1(3) & Lemma B.1** (`lemma_B_1_eq_B2_explicit`,
   `prop_9_1_part3_explicit_inv_EB_sq_rates`, `lemma_B_1_part1_complete`): literal Eq. (B.2)
   eigenvector decay, explicit `C(D) / E_B²` rates for `σ₀²` and `(D - 1) - ΔQ(t_*)`, and
   exact spectral counts (`card = 2` below `E_B - 2`, `card = D - 2` in `[E_B - 2, E_B + 2]`).
3. **Theorem 1.3(b)** (`theorem_1_3b_static_high_temp`, `theorem_1_3b_high_temp_clean`): static
   Eq. (1.21) for arbitrary `A` under `0 ≤ β ≤ highTempBetaWC r Jsite`, and dynamical Eq. (1.22)
   without the redundant `H ∈ filtrationSubmodule N r` hypothesis.
4. **Theorem 1.3(c)** (`one_le_C_O_of_wightmanNormSq_eq_one`, `theorem_1_3c_concrete_family_with_eq_1_24`,
   `wightmanLyapunovSup`, `mssLyapunovSup`, `theorem_1_3c_sSup_lyapunov_bound`): discharging `1 ≤ C_O`
   from `‖O‖_{β,W} = 1`, bundling Eq. (1.24) with the family theorem, and `sSup` Lyapunov exponents.
5. **Proposition 4.3** (`prop_4_3_lambdaMSS_arbitrary_product_state_normalized`): packaged with
   `∀ x, (ρ x).trace = 1` concluding both `G.ρβ = kronOp ρ` and the Eq. (4.4) bound.
6. **Section 1.2 Eq. (1.11)** (`lambdaMSS_eq_sSup_hermitian`): equivalence of `lambdaMSS G s`
   taken over all `A ∈ V_s` versus Hermitian `A ∈ V_s`.
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-! ### 1. Proposition 9.1(2): `bimodalState` ↔ `BimodalExact` Wiring & `∀ N ≥ N₀` Violation -/

/-- Exact matrix identification: `(Matrix.diagonal (bimodalRhoHalfDiag hN)) ^ 2 = bimodalState N`. -/
theorem bimodalRhoHalfDiag_sq_eq_bimodalState {N : ℕ} (hN : 2 ≤ N) :
    (Matrix.diagonal (fun s : Fin N → Fin 2 ↦ (bimodalRhoHalfDiag hN s : ℂ))) *
      (Matrix.diagonal (fun s : Fin N → Fin 2 ↦ (bimodalRhoHalfDiag hN s : ℂ))) =
      bimodalState N (by omega) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext p q
  unfold bimodalState kronOp
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    -- Compute the two diagonal Kronecker products at `(p, p)`.
    have hprod1 : (∏ x : Fin N, (if x.1 = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p x) (p x)) =
        if p ⟨0, by omega⟩ = 0 then ((1 / 2 : ℂ) ^ (N - 1)) else 0 := by
      have h0 : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ h0]
      have herase : ∏ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (if x.1 = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p x) (p x) =
          (1 / 2 : ℂ) ^ (N - 1) := by
        have hterm : ∀ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            (if x.1 = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p x) (p x) =
            (1 / 2 : ℂ) := by
          intro x hx
          have hne : x.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h0')
          simp [hne]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin]
      rw [herase]
      simp only [↓reduceIte]
      generalize hp0 : p ⟨0, by omega⟩ = b0; fin_cases b0 <;> simp [proj0]
    have hprod2 : (∏ x : Fin N, (if x.1 = 0 then proj1 else proj0) (p x) (p x)) =
        if p = bimodalBasis1 hN then 1 else 0 := by
      by_cases hp : p = bimodalBasis1 hN
      · subst hp; rw [if_pos rfl]
        refine Finset.prod_eq_one fun x _ ↦ ?_
        by_cases hx0 : x.1 = 0
        · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
          rw [hx]; simp [bimodalBasis1, proj1]
        · have hx : x ≠ ⟨0, by omega⟩ := fun h ↦ hx0 (congr_arg Fin.val h)
          simp [hx0, bimodalBasis1, hx, proj0]
      · rw [if_neg hp]
        have hex : ∃ x : Fin N, p x ≠ bimodalBasis1 hN x := by
          by_contra hall; push Not at hall; exact hp (funext hall)
        rcases hex with ⟨x, hx⟩
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        by_cases hx0 : x.1 = 0
        · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
          rw [hx'] at hx ⊢
          have hp0 : p ⟨0, by omega⟩ = 0 := by
            generalize h : p ⟨0, by omega⟩ = b0; fin_cases b0
            · rfl
            · exact absurd (by simp [bimodalBasis1, h]) hx
          simp [hp0, proj1]
        · have hx' : x ≠ ⟨0, by omega⟩ := fun h ↦ hx0 (congr_arg Fin.val h)
          have hpx : p x = 1 := by
            generalize h : p x = bx; fin_cases bx
            · exact absurd (by simp [bimodalBasis1, hx', h]) hx
            · rfl
          simp [hx0, hpx, proj0]
    rw [hprod1, hprod2]
    unfold bimodalRhoHalfDiag
    by_cases hp0 : p ⟨0, by omega⟩ = 0
    · have hp_ne : p ≠ bimodalBasis1 hN := by
        intro h; subst h; simp [bimodalBasis1] at hp0
      rw [if_pos hp0, if_pos hp0, if_neg hp_ne, mul_zero, add_zero]
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N), one_div, inv_pow]
    · rw [if_neg hp0, if_neg hp0, mul_zero, zero_add]
      by_cases hp1 : p = bimodalBasis1 hN
      · rw [if_pos hp1, if_pos hp1, mul_one, ← Complex.ofReal_mul, ← sq, inv_pow,
          Real.sq_sqrt (by norm_num)]
        push_cast; norm_num
      · rw [if_neg hp1, if_neg hp1]; simp
  · rw [if_neg hpq]
    have hex : ∃ x : Fin N, p x ≠ q x := by
      by_contra hall; push Not at hall; exact hpq (funext hall)
    rcases hex with ⟨x, hx⟩
    have h1 : (∏ y : Fin N, (if y.1 = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p y) (q y)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_cases hx0 : x.1 = 0
      · simp only [hx0, ↓reduceIte]
        generalize hpx : p x = bx; generalize hqx : q x = by_; fin_cases bx <;> fin_cases by_ <;> simp_all [proj0]
      · simp [hx0, hx]
    have h2 : (∏ y : Fin N, (if y.1 = 0 then proj1 else proj0) (p y) (q y)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_cases hx0 : x.1 = 0
      · simp only [hx0, ↓reduceIte]
        generalize hpx : p x = bx; generalize hqx : q x = by_; fin_cases bx <;> fin_cases by_ <;> simp_all [proj1]
      · simp only [hx0, ↓reduceIte]
        generalize hpx : p x = bx; generalize hqx : q x = by_; fin_cases bx <;> fin_cases by_ <;> simp_all [proj0]
    rw [h1, h2]; simp

/-- Exact witness identification: `ρ^{1/4} (eq91WitnessOp ⟨0, _⟩) ρ^{1/4} = diag(bimodalJADiag hN)`. -/
theorem bimodalJADiag_eq_jBeta_witness {N : ℕ} (hN : 2 ≤ N) :
    let ρQ : QubitOp N := Matrix.diagonal (fun s : Fin N → Fin 2 ↦ (Real.sqrt (bimodalRhoHalfDiag hN s) : ℂ))
    jBeta ρQ (eq91WitnessOp (⟨0, by omega⟩ : Fin N)) =
      Matrix.diagonal (fun s : Fin N → Fin 2 ↦ (bimodalJADiag hN s : ℂ)) := by
  intro ρQ
  unfold jBeta eq91WitnessOp
  have hZ_entry : ∀ p q : Fin N → Fin 2,
      pauliSite (⟨0, by omega⟩ : Fin N) 3 p q =
        if p = q then (if p ⟨0, by omega⟩ = 0 then (1 : ℂ) else -1) else 0 := by
    intro p q
    unfold pauliSite pauliString kronOp
    simp only [Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; rw [if_pos rfl]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have her : ∏ y ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          pauliMat (Function.update (fun _ ↦ (0 : Fin 4)) ⟨0, by omega⟩ 3 y) (p y) (p y) = 1 :=
        Finset.prod_eq_one fun y hy ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
          generalize hpy : p y = b; fin_cases b <;> simp [pauliMat]
      rw [her, mul_one, Function.update_self]
      generalize hp0 : p ⟨0, by omega⟩ = b0; fin_cases b0 <;> simp [pauliMat]
    · rw [if_neg hpq]
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hpq
      refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
      by_cases hy0 : y = ⟨0, by omega⟩
      · rw [hy0] at hy ⊢; rw [Function.update_self]
        generalize hpy : p ⟨0, by omega⟩ = b1; generalize hqy : q ⟨0, by omega⟩ = b2
        fin_cases b1 <;> fin_cases b2 <;> simp_all [pauliMat]
      · rw [Function.update_of_ne hy0]
        generalize hpy : p y = b1; generalize hqy : q y = b2
        fin_cases b1 <;> fin_cases b2 <;> simp_all [pauliMat]
  ext p q
  simp only [ρQ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hZ_entry]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    have hnn : 0 ≤ bimodalRhoHalfDiag hN p := by
      unfold bimodalRhoHalfDiag; split_ifs <;> positivity
    have hsq : (Real.sqrt (bimodalRhoHalfDiag hN p) : ℂ) * (Real.sqrt (bimodalRhoHalfDiag hN p) : ℂ) =
        (bimodalRhoHalfDiag hN p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    have hmul : (Real.sqrt (bimodalRhoHalfDiag hN p) : ℂ) *
        ((Real.sqrt 2 / 2 : ℝ) * (1 - if p ⟨0, by omega⟩ = 0 then (1 : ℂ) else -1)) *
        (Real.sqrt (bimodalRhoHalfDiag hN p) : ℂ) =
        (bimodalRhoHalfDiag hN p : ℂ) *
        ((Real.sqrt 2 / 2 : ℝ) * (1 - if p ⟨0, by omega⟩ = 0 then (1 : ℂ) else -1)) := by
      rw [mul_right_comm, hsq]
    rw [hmul]
    unfold bimodalJADiag bimodalRhoHalfDiag
    by_cases hp0 : p ⟨0, by omega⟩ = 0
    · have hp_ne : p ≠ bimodalBasis1 hN := by intro h; subst h; simp [bimodalBasis1] at hp0
      simp [hp0, hp_ne]
    · by_cases hp1 : p = bimodalBasis1 hN
      · subst hp1
        simp only [hp0, ↓reduceIte]
        have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 - -1)) = 1 := by
          have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [hne]; ring
        push_cast
        exact hsqrt2
      · simp [hp0, hp1]
  · simp [hpq]

/-- **Proposition 9.1(2) — Uniform `∀ N ≥ N₀, ∀ ε ∈ (0, 1/4]` Violation of (H2) for Eq. (9.1)**:
For any `δ ∈ [0, 1)` and `C₁, C₂ ≥ 0`, there exists `N₀ ≥ 2` such that for EVERY `N ≥ N₀` and
EVERY `ε ∈ (0, 1/4]`, the full-rank Eq. (9.1) bimodal state violates Hypothesis (H2) at `s = 1`. -/
theorem prop_9_1_part2_eq91_violates_H2_eventually {δ C₁ C₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ N₀ : ℕ, ∃ hN₀ : 2 ≤ N₀, ∀ (N : ℕ) (hN : N₀ ≤ N) (ε : ℝ) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4),
      C₁ * (1 : ℝ) + C₂ * (N : ℝ) ^ δ * (1 : ℝ) ^ (1 - δ) <
        lambdaMSS (eq91BimodalGibbs N ⟨0, by omega⟩ hε0 (by linarith)) 1 := by
  have h1mδ : 0 < 1 - δ := by linarith
  have htend : Tendsto (fun N : ℕ ↦ (C₁ + C₂ * (N : ℝ) ^ δ) / ((N : ℝ) - 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C₁ / ((N : ℝ) - 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun N : ℕ ↦ C₂ * ((N : ℝ) ^ (-(1 - δ)))) atTop (nhds 0) := by
      have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - δ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop h1mδ).comp tendsto_natCast_atTop_atTop
      simpa using hr.const_mul C₂
    have h2' : Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ) ^ δ / ((N : ℝ) - 1)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ 2 * (C₂ * (N : ℝ) ^ (-(1 - δ)))) ?_ (by simpa using h2.const_mul 2)
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hN1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc C₂ * (N : ℝ) ^ δ / ((N : ℝ) - 1)
          ≤ C₂ * (N : ℝ) ^ δ / ((N : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN1_ge
        _ = 2 * (C₂ * ((N : ℝ) ^ δ / (N : ℝ))) := by ring
        _ = 2 * (C₂ * (N : ℝ) ^ (-(1 - δ))) := by
            congr 2
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
            congr 1; ring
    have hsum := h1.add h2'
    rw [add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [← add_div]
  have hev := (tendsto_order.mp htend).2 (1 / 8 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  refine ⟨max 8 M, by omega, fun N hN ε hε0 hε_le ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN8 : 8 ≤ N := le_trans (le_max_left 8 M) hN
  have hNM : M ≤ N := le_trans (le_max_right 8 M) hN
  have hlow := eq91Bimodal_lambdaMSS_lower hN2 ⟨0, by omega⟩ hε0 (by linarith : ε < 1)
  have h2N : (256 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN8
  have hsqrt_le : Real.sqrt (2 * ε / (2 : ℝ) ^ N) ≤ 1 / 16 := by
    have h1 : 2 * ε / (2 : ℝ) ^ N ≤ (1 / 16 : ℝ) ^ 2 := by
      calc 2 * ε / (2 : ℝ) ^ N
          ≤ (2 * (1 / 4 : ℝ)) / 256 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) h2N
        _ ≤ (1 / 16 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt (2 * ε / (2 : ℝ) ^ N)
        ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 16 := Real.sqrt_sq (by norm_num)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    linarith
  have hfrac_lt : (C₁ + C₂ * (N : ℝ) ^ δ) / ((N : ℝ) - 1) < 1 / 8 := hM N hNM
  have hmul_lt : C₁ + C₂ * (N : ℝ) ^ δ < ((N : ℝ) - 1) / 8 := by
    have := (div_lt_iff₀ hN1_pos).mp hfrac_lt; linarith
  have hlow2 : ((N : ℝ) - 1) / 8 ≤ ((N - 1 : ℝ) / 4) * (1 - ε - 2 * Real.sqrt (2 * ε / (2 : ℝ) ^ N)) := by
    have hbr : (1 / 2 : ℝ) ≤ 1 - ε - 2 * Real.sqrt (2 * ε / (2 : ℝ) ^ N) := by linarith
    have := mul_le_mul_of_nonneg_left hbr (show 0 ≤ ((N : ℝ) - 1) / 4 by linarith)
    linarith
  simp only [mul_one, Real.one_rpow]
  linarith

/-! ### 2. Proposition 9.1(3) & Lemma B.1: Literal Eq. (B.2), `O(E_B^{-2})` Rates, & Exact Counts -/

/-- Elementary upper bounds on `q = doubleWellDecayQ E_B` for all `E_B > 2`:
`q ≤ 1 / (E_B - 2)` and `q ≤ 2 / E_B`. -/
lemma doubleWellDecayQ_le_inv_bounds {E_B : ℝ} (hEB : 2 < E_B) :
    doubleWellDecayQ E_B ≤ 1 / (E_B - 2) ∧ doubleWellDecayQ E_B ≤ 2 / E_B := by
  have hrad_pos : 0 < E_B ^ 2 - 4 := by nlinarith
  have hsum_pos : 0 < E_B + Real.sqrt (E_B ^ 2 - 4) := by positivity
  have hq_eq : doubleWellDecayQ E_B = 2 / (E_B + Real.sqrt (E_B ^ 2 - 4)) := by
    unfold doubleWellDecayQ
    rw [eq_div_iff hsum_pos.ne']
    have hmul : (E_B - Real.sqrt (E_B ^ 2 - 4)) * (E_B + Real.sqrt (E_B ^ 2 - 4)) = 4 := by
      have hsq : Real.sqrt (E_B ^ 2 - 4) ^ 2 = E_B ^ 2 - 4 := Real.sq_sqrt hrad_pos.le
      nlinarith
    linarith
  rw [hq_eq]
  constructor
  · have hge : 2 * (E_B - 2) ≤ E_B + Real.sqrt (E_B ^ 2 - 4) := by
      by_cases h4 : E_B ≤ 4
      · linarith [Real.sqrt_nonneg (E_B ^ 2 - 4)]
      · push Not at h4
        have h1 : (E_B - 4) ^ 2 ≤ E_B ^ 2 - 4 := by nlinarith
        have h2 : E_B - 4 ≤ Real.sqrt (E_B ^ 2 - 4) := by
          calc E_B - 4 = Real.sqrt ((E_B - 4) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (E_B ^ 2 - 4) := Real.sqrt_le_sqrt h1
        linarith
    rw [div_le_div_iff₀ hsum_pos (by linarith : 0 < E_B - 2)]
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [Real.sqrt_nonneg (E_B ^ 2 - 4)])

/-- **Lemma B.1(2) — Literal Eq. (B.2) Eigenvector Decay**:
For every normalized even or odd eigenvector `v` of `doubleWellTridiag D E_B` (`D ≥ 4, E_B > 2`)
with eigenvalue `E ≤ 0`, and every interior site `1 ≤ j ≤ D - 2`:
`|v j| ≤ (√2 / (E_B - 2)) * (2 / E_B) ^ (min j (D - 1 - j) - 1)`. -/
theorem lemma_B_1_eq_B2_explicit {D : ℕ} (hD : 4 ≤ D) {E_B E : ℝ} (hEB : 2 < E_B) (hE : E ≤ 0)
    (v : Fin D → ℝ) (heig : doubleWellTridiag D E_B *ᵥ v = E • v)
    (hpar : parityMat D *ᵥ v = v ∨ parityMat D *ᵥ v = -v)
    (hnorm : ∑ j : Fin D, v j ^ 2 = 1)
    (j : Fin D) (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ D - 2) :
    |v j| ≤ (Real.sqrt 2 / (E_B - 2)) * (2 / E_B) ^ (min j.val (D - 1 - j.val) - 1) := by
  have hdec := (lemma_B_1_eigenvec_decay_eq_B2_B3 hD hEB hE v heig hnorm).1 j
  set q := doubleWellDecayQ E_B
  rcases doubleWellDecayQ_props hEB with ⟨hq_pos, hq_lt1, _, _⟩
  rcases doubleWellDecayQ_le_inv_bounds hEB with ⟨hq_inv1, hq_inv2⟩
  have hsq0 : v ⟨0, by omega⟩ ^ 2 ≤ 1 / 2 := by
    have hmirror : v ⟨D - 1, by omega⟩ ^ 2 = v ⟨0, by omega⟩ ^ 2 := by
      have hsum : ∑ k : Fin D, (if 0 + k.val + 1 = D then (1 : ℝ) else 0) * v k = v ⟨D - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
        · rw [if_pos (by dsimp; omega), one_mul]
        · intro k _ hk
          rw [if_neg (fun h ↦ hk (Fin.ext (by dsimp; omega))), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases hpar with hp | hm
      · have h0 := congr_fun hp ⟨0, by omega⟩
        simp only [Matrix.mulVec, dotProduct, parityMat, Matrix.of_apply] at h0
        rw [hsum] at h0; rw [h0]
      · have h0 := congr_fun hm ⟨0, by omega⟩
        simp only [Matrix.mulVec, dotProduct, parityMat, Matrix.of_apply, Pi.neg_apply] at h0
        rw [hsum] at h0; rw [h0, neg_sq]
    have hne : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have h2le : v ⟨0, by omega⟩ ^ 2 + v ⟨D - 1, by omega⟩ ^ 2 ≤ ∑ k : Fin D, v k ^ 2 := by
      have hpair : ({⟨0, by omega⟩, ⟨D - 1, by omega⟩} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ ↦ sq_nonneg (v k))
      rwa [Finset.sum_pair hne] at hsum_pair
    linarith
  have hv0_le : |v ⟨0, by omega⟩| ≤ 1 / Real.sqrt 2 := by
    have h1 : |v ⟨0, by omega⟩| ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; exact hsq0
    have h2 : |v ⟨0, by omega⟩| = Real.sqrt (|v ⟨0, by omega⟩| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    rw [h2]
    calc Real.sqrt (|v ⟨0, by omega⟩| ^ 2) ≤ Real.sqrt ((1 / Real.sqrt 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / Real.sqrt 2 := Real.sqrt_sq (by positivity)
  set d : ℕ := min j.val (D - 1 - j.val)
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hpow_le : q ^ j.val + q ^ (D - 1 - j.val) ≤ 2 * q ^ d := by
    have h1 : q ^ j.val ≤ q ^ d := pow_le_pow_of_le_one hq_pos.le hq_lt1.le (min_le_left _ _)
    have h2 : q ^ (D - 1 - j.val) ≤ q ^ d := pow_le_pow_of_le_one hq_pos.le hq_lt1.le (min_le_right _ _)
    linarith
  have hqd : q ^ d = q * q ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hqpow_le : q ^ (d - 1) ≤ (2 / E_B) ^ (d - 1) := pow_le_pow_left₀ hq_pos.le hq_inv2 (d - 1)
  have hsqrt2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
    rw [one_div, inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  calc |v j|
      ≤ |v ⟨0, by omega⟩| * (q ^ j.val + q ^ (D - 1 - j.val)) := hdec
    _ ≤ (1 / Real.sqrt 2) * (2 * q ^ d) :=
        mul_le_mul hv0_le hpow_le (by positivity) (by positivity)
    _ = Real.sqrt 2 * (q * q ^ (d - 1)) := by rw [hqd, ← mul_assoc, hsqrt2]
    _ ≤ Real.sqrt 2 * ((1 / (E_B - 2)) * (2 / E_B) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hq_inv1 hqpow_le (by positivity) (by positivity)) (by positivity)
    _ = (Real.sqrt 2 / (E_B - 2)) * (2 / E_B) ^ (d - 1) := by ring

/-- **Proposition 9.1(3) — Explicit `O(E_B^{-2})` Rates for `σ₀²` and `(D - 1) - ΔQ(t_*)`**:
For every `D ≥ 4` and `E_B ≥ 4`:
1. `doubleWellSigma0 hD hEB ^ 2 ≤ (D : ℝ) ^ 2 * (24 + 16 * D) / E_B ^ 2`, and
2. `((D : ℝ) - 1) - doubleWellDeltaQ hD hEB (doubleWellTunnelTime hD hEB) ≤ 2 * (D : ℝ) * (24 + 16 * D) / E_B ^ 2`. -/
theorem prop_9_1_part3_explicit_inv_EB_sq_rates {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB4 : 4 ≤ E_B) :
    let hEB : 2 < E_B := by linarith
    (doubleWellSigma0 hD hEB) ^ 2 ≤ (D : ℝ) ^ 2 * (24 + 16 * (D : ℝ)) / E_B ^ 2 ∧
    ((D : ℝ) - 1) - doubleWellDeltaQ hD hEB (doubleWellTunnelTime hD hEB) ≤
      2 * (D : ℝ) * (24 + 16 * (D : ℝ)) / E_B ^ 2 := by
  intro hEB
  set q := doubleWellDecayQ E_B
  rcases doubleWellDecayQ_props hEB with ⟨hq_pos, hq_lt1, _, _⟩
  have hq_le : q ≤ 2 / E_B := (doubleWellDecayQ_le_inv_bounds hEB).2
  have hq_half : q ≤ 1 / 2 := le_trans hq_le (by rw [div_le_iff₀ (by linarith)]; linarith)
  have h1mq : (3 / 4 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
  have hq_sq : q ^ 2 ≤ 4 / E_B ^ 2 := by
    have h := pow_le_pow_left₀ hq_pos.le hq_le 2
    rw [div_pow] at h; norm_num at h; exact h
  have htail := doubleWellPsi0_tail_le hD hEB
  dsimp only at htail
  have htail_bd : ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0),
      ‖doubleWellPsi0 hD hEB j‖ ^ 2 ≤ (24 + 16 * (D : ℝ)) / E_B ^ 2 := by
    have h1 : 4 * (q ^ 2 / (1 - q ^ 2)) ≤ 6 * q ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg q]
    have h2 : 4 * (q ^ 2 / (1 - q ^ 2)) + 4 * (D : ℝ) * q ^ 2 ≤ (6 + 4 * (D : ℝ)) * q ^ 2 := by linarith
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0), ‖doubleWellPsi0 hD hEB j‖ ^ 2
        ≤ (6 + 4 * (D : ℝ)) * q ^ 2 := le_trans htail h2
      _ ≤ (6 + 4 * (D : ℝ)) * (4 / E_B ^ 2) := mul_le_mul_of_nonneg_left hq_sq (by positivity)
      _ = (24 + 16 * (D : ℝ)) / E_B ^ 2 := by ring
  have hQ_le : doubleWellQExp (doubleWellPsi0 hD hEB) ≤
      (D : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0), ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
    unfold doubleWellQExp
    rw [Finset.mul_sum]
    calc ∑ j : Fin D, (j.val : ℝ) * ‖doubleWellPsi0 hD hEB j‖ ^ 2
        = ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0),
            (j.val : ℝ) * ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
          have hj0 : j.val = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj0]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0),
            (D : ℝ) * ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (sq_nonneg _)
  have hQ2_le : doubleWellQ2Exp (doubleWellPsi0 hD hEB) ≤
      (D : ℝ) ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0), ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
    unfold doubleWellQ2Exp
    rw [Finset.mul_sum]
    calc ∑ j : Fin D, (j.val : ℝ) ^ 2 * ‖doubleWellPsi0 hD hEB j‖ ^ 2
        = ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0),
            (j.val : ℝ) ^ 2 * ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
          have hj0 : j.val = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj0]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0),
            (D : ℝ) ^ 2 * ‖doubleWellPsi0 hD hEB j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast j.isLt.le) 2
  constructor
  · unfold doubleWellSigma0
    have hvar_le : doubleWellQ2Exp (doubleWellPsi0 hD hEB) - doubleWellQExp (doubleWellPsi0 hD hEB) ^ 2 ≤
        (D : ℝ) ^ 2 * (24 + 16 * (D : ℝ)) / E_B ^ 2 := by
      have h1 : doubleWellQ2Exp (doubleWellPsi0 hD hEB) ≤ (D : ℝ) ^ 2 * ((24 + 16 * (D : ℝ)) / E_B ^ 2) :=
        le_trans hQ2_le (mul_le_mul_of_nonneg_left htail_bd (sq_nonneg _))
      have hsq_nn : 0 ≤ doubleWellQExp (doubleWellPsi0 hD hEB) ^ 2 := sq_nonneg _
      linarith [show (D : ℝ) ^ 2 * ((24 + 16 * (D : ℝ)) / E_B ^ 2) =
        (D : ℝ) ^ 2 * (24 + 16 * (D : ℝ)) / E_B ^ 2 by ring]
    by_cases hnn : 0 ≤ doubleWellQ2Exp (doubleWellPsi0 hD hEB) - doubleWellQExp (doubleWellPsi0 hD hEB) ^ 2
    · rw [Real.sq_sqrt hnn]; exact hvar_le
    · push Not at hnn
      rw [Real.sqrt_eq_zero_of_nonpos hnn.le, zero_pow two_ne_zero]
      positivity
  · have hΔQ := doubleWellDeltaQ_at_tunnelTime hD hEB
    rw [hΔQ]
    have h1 : 2 * doubleWellQExp (doubleWellPsi0 hD hEB) ≤
        2 * (D : ℝ) * ((24 + 16 * (D : ℝ)) / E_B ^ 2) := by
      have := mul_le_mul_of_nonneg_left (le_trans hQ_le (mul_le_mul_of_nonneg_left htail_bd (Nat.cast_nonneg D)))
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith [show 2 * (D : ℝ) * ((24 + 16 * (D : ℝ)) / E_B ^ 2) =
      2 * (D : ℝ) * (24 + 16 * (D : ℝ)) / E_B ^ 2 by ring]

/-- **Lemma B.1(1) — Complete Spectral Partition (`card = 2` and `card = D - 2`)**:
For every `D ≥ 4` and `E_B > 2`, `doubleWellTridiag D E_B` has:
1. **Exactly 2** eigenvalues below `E_B - 2` (namely the even/odd tunneling doublet `Ep, Em ∈ [-(E_B - 2)⁻¹, 0]`), and
2. **Exactly `D - 2`** eigenvalues in `[E_B - 2, E_B + 2]`. -/
theorem lemma_B_1_part1_complete {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hL := doubleWellTridiag_isHermitian D E_B
    (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧
      hL.eigenvalues k ≤ E_B + 2)).card = D - 2 := by
  intro hL
  rcases lemma_B_1_bulk_eigenvalues_in_band hD hEB with ⟨hup, hlt_le2, hband_ge⟩
  let P := doubleWellGround hD hEB
  -- Any eigenvalue of `doubleWellTridiag D E_B` with nonzero eigenvector appears in `hL.eigenvalues`.
  have heig_mem : ∀ (μ : ℝ) (v : Fin D → ℝ),
      doubleWellTridiag D E_B *ᵥ v = μ • v → ∑ j : Fin D, v j ^ 2 = 1 →
      ∃ k : Fin D, hL.eigenvalues k = μ := by
    intro μ v hv hnorm
    let U : Matrix (Fin D) (Fin D) ℝ := (hL.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
    have hU2 : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hL.eigenvectorUnitary.2
    have hspec : doubleWellTridiag D E_B = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hL.spectral_theorem
    let w : Fin D → ℝ := Uᵀ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (U * Uᵀ) *ᵥ v := by
            have hU1 : U * Uᵀ = 1 := by
              simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.2
            rw [hU1]
          _ = U *ᵥ w := by simp [w, Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [hv0] at hnorm; simp at hnorm
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw_ne
    refine ⟨k, ?_⟩
    have hdiag : Matrix.diagonal hL.eigenvalues *ᵥ w = μ • w := by
      calc Matrix.diagonal hL.eigenvalues *ᵥ w
          = (Uᵀ * (U * Matrix.diagonal hL.eigenvalues * Uᵀ)) *ᵥ v := by
            simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
        _ = Uᵀ *ᵥ (doubleWellTridiag D E_B *ᵥ v) := by rw [← hspec, Matrix.mulVec_mulVec]
        _ = Uᵀ *ᵥ (μ • v) := by rw [hv]
        _ = μ • w := Matrix.mulVec_smul _ _ _
    have hk_eq := congrFun hdiag k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
    exact mul_right_cancel₀ hk hk_eq
  rcases heig_mem P.Ep P.φp P.heig_p P.hnorm_p with ⟨kp, hkp⟩
  rcases heig_mem P.Em P.φm P.heig_m P.hnorm_m with ⟨km, hkm⟩
  have hne_k : kp ≠ km := fun h ↦ P.hne (by rw [← hkp, ← hkm, h])
  have hkp_lt : hL.eigenvalues kp < E_B - 2 := by linarith [P.hEp_le]
  have hkm_lt : hL.eigenvalues km < E_B - 2 := by linarith [P.hEm_le]
  have h2_le : 2 ≤ (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card := by
    have hsub : ({kp, km} : Finset (Fin D)) ⊆ Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkm'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp_lt⟩
      · rw [Finset.mem_singleton.mp hkm']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm_lt⟩
    calc 2 = ({kp, km} : Finset (Fin D)).card := (Finset.card_pair hne_k).symm
      _ ≤ (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card :=
          Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card = 2 :=
    le_antisymm hlt_le2 h2_le
  refine ⟨hcard2, ?_⟩
  have hband_eq : Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧ hL.eigenvalues k ≤ E_B + 2) =
      Finset.univ.filter (fun k : Fin D ↦ ¬ (hL.eigenvalues k < E_B - 2)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hup k⟩⟩
  rw [hband_eq]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)
  rw [hcard2, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-! ### 3. Theorem 1.3(b): Static Eq. (1.21) Under `highTempBetaWC` & Clean Dynamical Wrapper -/

/-- **Theorem 1.3(b) — Static Eq. (1.21) Directly Under `0 ≤ β ≤ highTempBetaWC r Jsite`**:
For any `r`-local qubit Hamiltonian (`r ≥ 2`, site norm `≤ Jsite`), `0 ≤ β ≤ highTempBetaWC r Jsite`,
and arbitrary `A : QubitOp N`:
`otocCW G A ≤ 54 * Re (A | 𝒬^{(β)} A)_β^W` and `otocI hH β A ≤ 216 * Re (A | 𝒬^{(β)} A)_β^W`. -/
theorem theorem_1_3b_static_high_temp {N r : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    (A : QubitOp N) :
    let G := concreteGibbsData hH β
    otocCW G A ≤ 54 * (gibbsWightmanInner G A (wightmanQ G A)).re ∧
    otocI hH β A ≤ 216 * (gibbsWightmanInner G A (wightmanQ G A)).re := by
  rcases highTempBetaWC_discharges_params hr E hcard h hJ hsite hβ0 hβ with
    ⟨hc, hsite_kp, hkp, hq, _, _⟩
  exact ⟨theorem_1_3b_CW_unconditional E hne hcard h hsupp hH hβ0 hc hsite_kp hkp A,
    theorem_1_3b_otocI_unconditional (by omega) E hne hcard h hsupp hH hβ0 hc hJ.le
      hsite_kp hkp hsite hq A⟩

/-- **Theorem 1.3(b) — Dynamical Eq. (1.22) Without Redundant `H ∈ filtrationSubmodule N r`**:
Discharges `(∑ X ∈ E, h X) ∈ filtrationSubmodule N r` internally from `hcard` and `hsupp`. -/
theorem theorem_1_3b_high_temp_clean {N r s₀ : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    {O : QubitOp N} (hO : O.IsHermitian)
    (hOf : O ∈ filtrationSubmodule N s₀)
    (hOnorm : gibbsWightmanNormSq (concreteGibbsData hH β) O = 1)
    (t : ℝ) :
    let G := concreteGibbsData hH β
    otocCW G (heisenbergEvol hH (t : ℂ) O) ≤
      54 * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity hH β O t + (s₀ : ℝ)) ∧
    otocI hH β (heisenbergEvol hH (t : ℂ) O) ≤
      216 * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity hH β O t + (s₀ : ℝ)) := by
  have hHf : (∑ X ∈ E, h X) ∈ filtrationSubmodule N r := by
    refine Submodule.sum_mem _ fun X hX ↦ ?_
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) (hsupp X)
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.subset_span ⟨a, ?_, rfl⟩
    have hsub : Finset.univ.filter (fun x : Fin N ↦ a x ≠ 0) ⊆ X := by
      intro x hx
      by_contra hxX
      exact (Finset.mem_filter.mp hx).2 (ha x hxX)
    exact le_trans (Finset.card_le_card hsub) (hcard X hX)
  exact theorem_1_3b_high_temp hr E hne hcard h hsupp hH hJ hsite hβ0 hβ hO hHf hOf hOnorm t

/-! ### 4. Theorem 1.3(c): Discharging `1 ≤ C_O`, Bundling Eq. (1.24), & `sSup` Lyapunov Exponents -/

/-- Normalization `‖O‖_{β,W}² = 1` automatically implies `1 ≤ opNorm O ≤ C_O`. -/
lemma one_le_C_O_of_wightmanNormSq_eq_one {N : ℕ} {H O : QubitOp N}
    (hH : H.IsHermitian) (β : ℝ) {C_O : ℝ}
    (hOnorm : gibbsWightmanNormSq (concreteGibbsData hH β) O = 1)
    (hCO : opNorm O ≤ C_O) :
    1 ≤ C_O := by
  have hle : gibbsWightmanNormSq (concreteGibbsData hH β) O ≤ (opNorm O) ^ 2 := by
    have hspec : gibbsWightmanNormSq (concreteGibbsData hH β) O =
        ∑ a : QubitIdx N, ∑ b : QubitIdx N, wightmanSpectralWeight hH β O a b := by
      have h0 := theorem_1_2a_concrete_strip_cosh hH β 0 O
      simp [heisenbergEvol_zero] at h0
      linarith
    rw [hspec]
    have hle_direct : ∑ a : QubitIdx N, ∑ b : QubitIdx N, wightmanSpectralWeight hH β O a b ≤ (opNorm O) ^ 2 := by
      -- Wait: `O` need not be Hermitian here! Use `hsNormSq_mul_right_le_opNorm_sq` twice?
      -- No: `‖ρ^{1/4} O ρ^{1/4}‖_HS² ≤ ‖O‖_op²` follows from `Tr(ρ^{1/2} Oᴴ ρ^{1/2} O) ≤ ‖O‖_op² Tr(ρ) = ‖O‖_op²`!
      -- Proof: `hsNormSq (ρ^{1/4} O ρ^{1/4}) = hsNormSq ((ρ^{1/4} O) ρ^{1/4})`:
      -- In eigenbasis `U` of `H`, `ρ^{1/4} = U diag(p_a^{1/4}) Uᴴ`, so
      -- `hsNormSq (ρ^{1/4} O ρ^{1/4}) = ∑ a b, p_a^{1/2} p_b^{1/2} |B_{ab}|² ≤ ∑ a b, ((p_a + p_b)/2) |B_{ab}|²`
      -- `= (1/2) (∑ a p_a ∑ b |B_{ab}|² + ∑ b p_b ∑ a |B_{ab}|²) ≤ (1/2) (∑ a p_a ‖B‖_op² + ∑ b p_b ‖B‖_op²) = ‖O‖_op²`!
      let U : QubitOp N := (hH.eigenvectorUnitary : QubitOp N)
      let B : QubitOp N := Uᴴ * O * U
      have hZ_pos : 0 < gibbsPartitionFn hH β := gibbsPartitionFn_pos hH β
      have hsum_p : ∑ a : QubitIdx N, (gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues a) = 1 := by
        rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hZ_pos.ne'
      have hU_norm : opNorm U ≤ 1 := by
        unfold opNorm
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        have hUstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
        have heq : ‖opToCLM U v‖ ^ 2 = ‖v‖ ^ 2 := by
          have hin : @inner ℂ _ _ (opToCLM U v) (opToCLM U v) = @inner ℂ _ _ v v := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
            have hop : ∀ (M : QubitOp N) (w : EuclideanSpace ℂ (QubitIdx N)) (i : QubitIdx N),
                (opToCLM M w).ofLp i = ∑ k : QubitIdx N, M i k * w.ofLp k := fun M w i ↦ by
              simp [opToCLM, EuclideanSpace.equiv, Matrix.mulVec, dotProduct]
            simp_rw [hop, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
            trans ∑ l : QubitIdx N, ∑ k : QubitIdx N, (Uᴴ * U) k l * (starRingEnd ℂ (v.ofLp k) * v.ofLp l)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, Complex.star_def]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            · simp only [hUstar, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
              refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
          have h1 := congr_arg Complex.re hin
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
          norm_cast at h1
        nlinarith [norm_nonneg (opToCLM U v), norm_nonneg v]
      have hUstar_norm : opNorm Uᴴ ≤ 1 := le_trans (opNorm_conjTranspose_le U) hU_norm
      have hB_norm : opNorm B ≤ opNorm O := by
        calc opNorm B = opNorm (Uᴴ * O * U) := rfl
          _ ≤ opNorm (Uᴴ * O) * opNorm U := opNorm_mul_le _ _
          _ ≤ (opNorm Uᴴ * opNorm O) * opNorm U :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
          _ ≤ (1 * opNorm O) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hUstar_norm (opNorm_nonneg O)) hU_norm
                (opNorm_nonneg _) (mul_nonneg zero_le_one (opNorm_nonneg O))
          _ = opNorm O := by ring
      have hrow : ∀ a : QubitIdx N, ∑ b : QubitIdx N, ‖B a b‖ ^ 2 ≤ (opNorm O) ^ 2 := by
        intro a
        let ea : EuclideanSpace ℂ (QubitIdx N) := WithLp.toLp 2 (fun b ↦ if b = a then (1 : ℂ) else 0)
        have hea_norm : ‖ea‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          have hsum : ∑ b : QubitIdx N, ‖if b = a then (1 : ℂ) else 0‖ ^ 2 = 1 := by
            have hite : ∀ b : QubitIdx N, ‖if b = a then (1 : ℂ) else 0‖ ^ 2 = if b = a then (1 : ℝ) else 0 := by
              intro b; split_ifs <;> simp
            simp_rw [hite]; simp
          simp [ea, hsum]
        have hvec : ∑ b : QubitIdx N, ‖B a b‖ ^ 2 = ‖opToCLM Bᴴ ea‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hcomp : (opToCLM Bᴴ ea).ofLp b = star (B a b) := by
            simp [opToCLM, EuclideanSpace.equiv, Matrix.mulVec, dotProduct, ea, Matrix.conjTranspose_apply]
          rw [hcomp, norm_star]
        rw [hvec]
        have hclm := ContinuousLinearMap.le_opNorm (opToCLM Bᴴ) ea
        rw [hea_norm, mul_one] at hclm
        have hle' : ‖opToCLM Bᴴ ea‖ ≤ opNorm O :=
          le_trans hclm (le_trans (opNorm_conjTranspose_le B) hB_norm)
        exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
      have hcol : ∀ b : QubitIdx N, ∑ a : QubitIdx N, ‖B a b‖ ^ 2 ≤ (opNorm O) ^ 2 := by
        intro b
        let eb : EuclideanSpace ℂ (QubitIdx N) := WithLp.toLp 2 (fun a ↦ if a = b then (1 : ℂ) else 0)
        have heb_norm : ‖eb‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          have hsum : ∑ a : QubitIdx N, ‖if a = b then (1 : ℂ) else 0‖ ^ 2 = 1 := by
            have hite : ∀ a : QubitIdx N, ‖if a = b then (1 : ℂ) else 0‖ ^ 2 = if a = b then (1 : ℝ) else 0 := by
              intro a; split_ifs <;> simp
            simp_rw [hite]; simp
          simp [eb, hsum]
        have hvec : ∑ a : QubitIdx N, ‖B a b‖ ^ 2 = ‖opToCLM B eb‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hcomp : (opToCLM B eb).ofLp a = B a b := by
            simp [opToCLM, EuclideanSpace.equiv, Matrix.mulVec, dotProduct, eb]
          rw [hcomp]
        rw [hvec]
        have hclm := ContinuousLinearMap.le_opNorm (opToCLM B) eb
        rw [heb_norm, mul_one] at hclm
        have hle' : ‖opToCLM B eb‖ ≤ opNorm O := le_trans hclm hB_norm
        exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
      have hle_sum : ∑ a : QubitIdx N, ∑ b : QubitIdx N, wightmanSpectralWeight hH β O a b ≤ (opNorm O) ^ 2 := by
        have hinv_nn : 0 ≤ (gibbsPartitionFn hH β)⁻¹ := inv_nonneg.mpr hZ_pos.le
        calc ∑ a : QubitIdx N, ∑ b : QubitIdx N, wightmanSpectralWeight hH β O a b
            ≤ ∑ a : QubitIdx N, ∑ b : QubitIdx N,
                ((1 / 2 : ℝ) * ((gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues a)) * ‖B a b‖ ^ 2 +
                 (1 / 2 : ℝ) * ((gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues b)) * ‖B a b‖ ^ 2) := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              unfold wightmanSpectralWeight
              dsimp only [B, U]
              have hgm : Real.exp (-(β / 2) * (hH.eigenvalues a + hH.eigenvalues b)) ≤
                  (1 / 2 : ℝ) * (Real.exp (-β * hH.eigenvalues a) + Real.exp (-β * hH.eigenvalues b)) := by
                have hexp : Real.exp (-(β / 2) * (hH.eigenvalues a + hH.eigenvalues b)) =
                    Real.exp (-(β / 2) * hH.eigenvalues a) * Real.exp (-(β / 2) * hH.eigenvalues b) := by
                  rw [← Real.exp_add]; congr 1; ring
                have hsq1 : Real.exp (-(β / 2) * hH.eigenvalues a) ^ 2 = Real.exp (-β * hH.eigenvalues a) := by
                  rw [sq, ← Real.exp_add]; congr 1; ring
                have hsq2 : Real.exp (-(β / 2) * hH.eigenvalues b) ^ 2 = Real.exp (-β * hH.eigenvalues b) := by
                  rw [sq, ← Real.exp_add]; congr 1; ring
                rw [hexp]
                nlinarith [sq_nonneg (Real.exp (-(β / 2) * hH.eigenvalues a) - Real.exp (-(β / 2) * hH.eigenvalues b)),
                  hsq1, hsq2]
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgm hinv_nn) (sq_nonneg ‖B a b‖)
              linarith
          _ = (1 / 2 : ℝ) * (∑ a : QubitIdx N, (gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues a) *
                ∑ b : QubitIdx N, ‖B a b‖ ^ 2) +
              (1 / 2 : ℝ) * (∑ b : QubitIdx N, (gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues b) *
                ∑ a : QubitIdx N, ‖B a b‖ ^ 2) := by
              simp_rw [Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
              · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ (1 / 2 : ℝ) * (∑ a : QubitIdx N, (gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues a) *
                (opNorm O) ^ 2) +
              (1 / 2 : ℝ) * (∑ b : QubitIdx N, (gibbsPartitionFn hH β)⁻¹ * Real.exp (-β * hH.eigenvalues b) *
                (opNorm O) ^ 2) := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
                  mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg hinv_nn (Real.exp_pos _).le)) (by norm_num))
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
                  mul_le_mul_of_nonneg_left (hcol b) (mul_nonneg hinv_nn (Real.exp_pos _).le)) (by norm_num))
          _ = (opNorm O) ^ 2 := by
              rw [← Finset.sum_mul, hsum_p]; ring
      exact hle_sum
    exact hle_direct
  rw [hOnorm] at hle
  have h1_le_op : 1 ≤ opNorm O := by nlinarith [opNorm_nonneg O]
  linarith

/-- Wightman Lyapunov exponent `λ_{L,T}^{(W)}` defined via `sSup` over all rates `λ > 0`
satisfying the scrambling-time growth condition for `otocCW`. -/
noncomputable def wightmanLyapunovSup {E : (N : ℕ) → Finset (Finset (Fin N))}
    {h : (N : ℕ) → Finset (Fin N) → QubitOp N}
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian) (β : ℝ) (O : (N : ℕ) → QubitOp N) : ℝ :=
  sSup { lam : ℝ | 0 < lam ∧ ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
    ∀ N ≥ N₁,
      let tN := ((1 - ε) / lam) * Real.log (N : ℝ)
      c * (N : ℝ) ^ (1 - ε) ≤
        otocCW (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (tN : ℂ) (O N)) }

/-- MSS Lyapunov exponent `λ_{L,T}^{(MSS)}` defined via `sSup` over all rates `λ > 0`
satisfying the scrambling-time growth condition for `mssThermalSize`. -/
noncomputable def mssLyapunovSup {E : (N : ℕ) → Finset (Finset (Fin N))}
    {h : (N : ℕ) → Finset (Fin N) → QubitOp N}
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian) (β : ℝ) (O : (N : ℕ) → QubitOp N) : ℝ :=
  sSup { lam : ℝ | 0 < lam ∧ ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
    ∀ N ≥ N₁,
      let tN := ((1 - ε) / lam) * Real.log (N : ℝ)
      c * (N : ℝ) ^ (1 - ε) ≤
        mssThermalSize (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (tN : ℂ) (O N)) }

/-- **Theorem 1.3(c) — `sSup` Lyapunov Exponent Bound**:
Bounds the supremum over all scrambling-time admissible Lyapunov rates for both `otocCW`
and `mssThermalSize`, discharging `1 ≤ C_O` from `‖O_N‖_{β,W}² = 1` and chaining the full
KMS rate inequality `≤ 2 α ≤ 2π / (β + 2κ)` (and `< 2π / β` for `0 < β`). -/
theorem theorem_1_3c_sSup_lyapunov_bound {r s₀ : ℕ} (hr : 2 ≤ r)
    {Jsite β α γ C_O : ℝ}
    (hJ : 0 < Jsite) (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (E : (N : ℕ) → Finset (Finset (Fin N)))
    (hE_ne : ∀ N, ∀ Z ∈ E N, Z.Nonempty)
    (hE_card : ∀ N, ∀ Z ∈ E N, Z.card ≤ r)
    (h : (N : ℕ) → Finset (Fin N) → QubitOp N)
    (hh_supp : ∀ N Z, h N Z ∈ supportedOn Z)
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian)
    (hH_site : ∀ N, ∀ x : Fin N, ∑ Z ∈ (E N).filter (fun Z ↦ x ∈ Z), opNorm (h N Z) ≤ Jsite)
    (U₀ : (N : ℕ) → Finset (Fin N)) (hU₀ : ∀ N, (U₀ N).card ≤ s₀)
    (O : (N : ℕ) → QubitOp N)
    (hO : ∀ N, (O N).IsHermitian)
    (hO_supp : ∀ N, O N ∈ supportedOn (U₀ N))
    (hO_norm : ∀ N, gibbsWightmanNormSq (concreteGibbsData (hH N) β) (O N) = 1)
    (hO_op : ∀ N, opNorm (O N) ≤ C_O)
    (hb_lin : ∀ N n, 1 ≤ n → n ≤ 4 ^ N - 1 →
      lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) n ≤ α * (n : ℝ) + γ)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (O N)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Tendsto
      (fun N ↦ lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) k)
      atTop (nhds (b_inf k)))
    (hb_lim : Tendsto (fun n : ℕ ↦ b_inf n / (n : ℝ)) atTop (nhds α)) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    wightmanLyapunovSup hH β O ≤ 2 * α ∧
    mssLyapunovSup hH β O ≤ 2 * α ∧
    2 * α ≤ 2 * Real.pi / (β + 2 * κ) ∧
    (0 < β → 2 * α < 2 * Real.pi / β) := by
  intro κ
  have hCO_ge1 : 1 ≤ C_O :=
    one_le_C_O_of_wightmanNormSq_eq_one (hH 1) β (hO_norm 1) (hO_op 1)
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hC2_nn : 0 ≤ bgDecouplingC2 r s₀ C_O := by
    unfold bgDecouplingC2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (s₀ + 1) := one_le_pow₀ (by norm_num)
    have hlog : 0 ≤ Real.log (C_O * (2 : ℝ) ^ (s₀ + 1)) := Real.log_nonneg (by nlinarith)
    positivity
  set C_K : ℝ := Real.exp ((1 / 2 + γ / α) * 1) / (4 * Real.exp 1 * Real.tanh (1 / 4))
  have hCK_pos : 0 < C_K := by
    dsimp only [C_K]
    have htanh : 0 < Real.tanh (1 / 4) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      apply div_pos _ (Real.cosh_pos _)
      linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 4 : ℝ) < 1 / 4)]
    positivity
  have h12a := theorem_1_2a_concrete_family_holoStrip hr hJ hβ0 (by linarith : 0 ≤ C_O)
    E hE_card h hh_supp hH hH_site U₀ hU₀ O hO hO_supp hO_op μ hweak
  have hκ_half_pos : 0 < κ / 2 := by linarith
  have hκ_half_lt : κ / 2 < κ := by linarith
  have h1sub_half : 0 < 1 - (κ / 2) / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ_half_lt
  set M_half : ℝ := 2 * C_O ^ 2 * (1 - (κ / 2) / κ) ^ (-((s₀ : ℝ) / ((r - 1 : ℕ) : ℝ)))
  have hM_half_pos : 0 < M_half := mul_pos (by positivity) (Real.rpow_pos_of_pos h1sub_half _)
  have hunif_half : ∀ N, Integrable (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ / 2) * ω))
      (concreteWightmanSpectralMeasure (hH N) β (O N)) ∧
    ∫ ω : ℝ, Real.cosh ((β / 2 + κ / 2) * ω) ∂(concreteWightmanSpectralMeasure (hH N) β (O N)) ≤ M_half := by
    intro N
    have hN := theorem_1_2a_concrete_spectralMeasure_cosh_bound hr (E N) (hE_card N) (h N)
      (hh_supp N) (hH N) hJ (hH_site N) (hU₀ N) (hO N) (hO_supp N) hβ0 hκ_half_pos.le hκ_half_lt
    refine ⟨hN.1, le_trans hN.2 ?_⟩
    dsimp only [M_half]
    have hsq : (opNorm (O N)) ^ 2 ≤ C_O ^ 2 := by nlinarith [opNorm_nonneg (O N), hO_op N]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub_half.le _)
  have hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b_inf) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ := fun n ↦
    thermo_limit_lanczos_moment_eq_spectralMeasure (fun N ↦ ∑ Z ∈ E N, h N Z) O hH hO β hO_norm μ
      hweak (by linarith : 0 < β / 2 + κ / 2) hM_half_pos.le hunif_half b_inf hb_tend n
  have hα_kms : 2 * α ≤ 2 * Real.pi / (β + 2 * κ) := by
    have hle_all : ∀ κ' : ℝ, 0 < κ' → κ' < κ → 2 * α ≤ 2 * Real.pi / (β + 2 * κ') := by
      intro κ' hκ'_pos hκ'_lt
      have h1sub : 0 < 1 - κ' / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ'_lt
      set M' : ℝ := 2 * C_O ^ 2 * (1 - κ' / κ) ^ (-((s₀ : ℝ) / ((r - 1 : ℕ) : ℝ)))
      have hM'_pos : 0 < M' := mul_pos (by positivity) (Real.rpow_pos_of_pos h1sub _)
      have hcosh := h12a.1 κ' hκ'_pos.le hκ'_lt
      have h12b := theorem_1_2b_from_strip_measure μ b_inf (by linarith : 0 < β / 2 + κ')
        hM'_pos hcosh.1 hcosh.2 hb_pos hmom_eq
      rw [hb_lim.liminf_eq] at h12b
      have hrew : Real.pi / (β / 2 + κ') = 2 * Real.pi / (β + 2 * κ') := by
        field_simp [show β / 2 + κ' ≠ 0 by linarith, show β + 2 * κ' ≠ 0 by linarith]
      rwa [hrew] at h12b
    let seq : ℕ → ℝ := fun m ↦ κ - κ / ((m : ℝ) + 2)
    have hseq_tend : Tendsto seq atTop (nhds κ) := by
      have hdiv : Tendsto (fun m : ℕ ↦ κ / ((m : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub hdiv
    have hcont_fn : ContinuousAt (fun x : ℝ ↦ 2 * Real.pi / (β + 2 * x)) κ :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by linarith)
    have hfn_tend : Tendsto (fun m : ℕ ↦ 2 * Real.pi / (β + 2 * seq m)) atTop
        (nhds (2 * Real.pi / (β + 2 * κ))) :=
      hcont_fn.tendsto.comp hseq_tend
    refine ge_of_tendsto hfn_tend ?_
    filter_upwards with m
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hseq_pos : 0 < seq m := by
      dsimp only [seq]
      have : κ / ((m : ℝ) + 2) ≤ κ / 2 := div_le_div_of_nonneg_left hκ_pos.le (by norm_num) hm2
      linarith
    have hseq_lt : seq m < κ := by
      dsimp only [seq]; linarith [div_pos hκ_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2)]
    exact hle_all (seq m) hseq_pos hseq_lt
  have hW_sup : wightmanLyapunovSup hH β O ≤ 2 * α := by
    apply Real.sSup_le _ (by linarith)
    rintro lam ⟨hlam, hH1_W⟩
    refine theorem_1_3c_mss_lyapunov_bound hα hlam
      (show 0 ≤ 54 * ((r - 1 : ℕ) : ℝ) * C_K by positivity) le_rfl
      (show 0 ≤ 54 * (s₀ : ℝ) by positivity) ?_
    intro ε₀ hε₀
    rcases hH1_W (min ε₀ (1 / 2)) (lt_min hε₀ (by norm_num)) with
      ⟨ε, ⟨hε_pos, hε_lt⟩, c, hc_pos, N₁, hN₁⟩
    refine ⟨ε, ⟨hε_pos, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩, c, hc_pos, max N₁ 2, ?_⟩
    intro N hN
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
    set tN : ℝ := ((1 - ε) / lam) * Real.log (N : ℝ)
    have htN_nn : 0 ≤ tN := by
      dsimp only [tN]
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      have : 0 < 1 - ε := by linarith
      positivity
    have hlow := hN₁ N hN1
    dsimp only at hlow
    have h13b := (theorem_1_3b_high_temp_clean hr (E N) (hE_ne N) (hE_card N) (h N)
      (hh_supp N) (hH N) hJ (hH_site N) hβ0 hβ (hO N)
      (supportedOn_le_filtrationSubmodule (hU₀ N) (hO_supp N)) (hO_norm N) tN).1
    have hK := theorem_1_1a_concrete_qubit_complexity (hH N) (hO N) β (hO_norm N) hα hγ one_pos
      (hb_lin N) tN htN_nn
    have hexp_eq : Real.exp (2 * α * tN) = (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by
      dsimp only [tN]
      rw [show 2 * α * ((1 - ε) / lam * Real.log (N : ℝ)) =
            Real.log (N : ℝ) * ((2 * α / lam) * (1 - ε)) by ring,
        ← Real.rpow_def_of_pos hN_pos]
    rw [hexp_eq] at hK
    have h1_le_sqrtN : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hs0_le : 54 * (s₀ : ℝ) ≤ 54 * (s₀ : ℝ) * Real.sqrt (N : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s₀]
    have hK_mul : ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN ≤
        ((r - 1 : ℕ) : ℝ) * C_K * (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by
      have := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) (r - 1))
      linarith
    linarith
  have hMSS_sup : mssLyapunovSup hH β O ≤ 2 * α := by
    apply Real.sSup_le _ (by linarith)
    rintro lam ⟨hlam, hH1_MSS⟩
    set K0 : ℝ := ((r - 1 : ℕ) : ℝ) * C_K + (s₀ : ℝ)
    have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
    refine theorem_1_3c_mss_lyapunov_bound hα hlam
      (show 0 ≤ 216 * K0 by positivity)
      (show 0 ≤ 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) * Real.sqrt K0 by positivity)
      hC2_nn ?_
    intro ε₀ hε₀
    rcases hH1_MSS (min ε₀ (1 / 2)) (lt_min hε₀ (by norm_num)) with
      ⟨ε, ⟨hε_pos, hε_lt⟩, c, hc_pos, N₁, hN₁⟩
    refine ⟨ε, ⟨hε_pos, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩, c, hc_pos, max N₁ 2, ?_⟩
    intro N hN
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge1 : 1 ≤ N := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) hN)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
    set tN : ℝ := ((1 - ε) / lam) * Real.log (N : ℝ)
    have htN_nn : 0 ≤ tN := by
      dsimp only [tN]
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      have : 0 < 1 - ε := by linarith
      positivity
    have hlow := hN₁ N hN1
    dsimp only at hlow
    have h124 := (theorem_1_3c_eq_1_24_concrete hN_ge1 hr (E N) (hE_ne N) (hE_card N) (h N)
      (hh_supp N) (hH N) hJ (hH_site N) hβ0 hβ (hU₀ N) (hO N) (hO_supp N) (hO_norm N)
      hCO_ge1 (hO_op N) tN).1
    have hK := theorem_1_1a_concrete_qubit_complexity (hH N) (hO N) β (hO_norm N) hα hγ one_pos
      (hb_lin N) tN htN_nn
    have hexp_eq : Real.exp (2 * α * tN) = (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by
      dsimp only [tN]
      rw [show 2 * α * ((1 - ε) / lam * Real.log (N : ℝ)) =
            Real.log (N : ℝ) * ((2 * α / lam) * (1 - ε)) by ring,
        ← Real.rpow_def_of_pos hN_pos]
    rw [hexp_eq] at hK
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) :=
      Real.one_le_rpow (by linarith) (mul_nonneg (div_nonneg (by linarith) hlam.le) (by linarith))
    have hK_le : ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ) ≤
        K0 * (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by
      have h1 := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) (r - 1))
      have h2 : (s₀ : ℝ) ≤ (s₀ : ℝ) * (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s₀]
      dsimp only [K0]; linarith
    have hterm1 : 216 * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ)) ≤
        216 * K0 * (N : ℝ) ^ ((2 * α / lam) * (1 - ε)) := by linarith
    have hterm2 : 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) *
        Real.sqrt ((N : ℝ) * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ))) ≤
        24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) * Real.sqrt K0 *
          Real.sqrt ((N : ℝ) * (N : ℝ) ^ ((2 * α / lam) * (1 - ε))) := by
      have hrad : (N : ℝ) * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ)) ≤
          K0 * ((N : ℝ) * (N : ℝ) ^ ((2 * α / lam) * (1 - ε))) := by
        have := mul_le_mul_of_nonneg_left hK_le hN_pos.le
        linarith
      have hsq := Real.sqrt_le_sqrt hrad
      rw [Real.sqrt_mul hK0_nn] at hsq
      have hcoef : 0 ≤ 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) := by positivity
      have := mul_le_mul_of_nonneg_left hsq hcoef
      linarith
    linarith
  exact ⟨hW_sup, hMSS_sup, hα_kms, fun hβ_pos ↦ lt_of_le_of_lt hα_kms
    (div_lt_div_of_pos_left (by positivity) hβ_pos (by linarith))⟩

/-- **Theorem 1.3(c) — Complete High-Temperature Family Theorem Bundling Eq. (1.24) & Dropping `1 ≤ C_O`**:
Discharges `1 ≤ C_O` from `‖O_N‖_{β,W}² = 1` and `opNorm (O_N) ≤ C_O`, proves Eq. (1.24) for all
`N ≥ 1` and `t : ℝ`, and proves the full chaos-bound chain `lamW, lamMSS ≤ 2 α ≤ 2π / (β + 2κ) < 2π / β`. -/
theorem theorem_1_3c_concrete_family_with_eq_1_24 {r s₀ : ℕ} (hr : 2 ≤ r)
    {Jsite β α γ C_O lamW lamMSS : ℝ}
    (hJ : 0 < Jsite) (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hlamW : 0 < lamW) (hlamMSS : 0 < lamMSS)
    (E : (N : ℕ) → Finset (Finset (Fin N)))
    (hE_ne : ∀ N, ∀ Z ∈ E N, Z.Nonempty)
    (hE_card : ∀ N, ∀ Z ∈ E N, Z.card ≤ r)
    (h : (N : ℕ) → Finset (Fin N) → QubitOp N)
    (hh_supp : ∀ N Z, h N Z ∈ supportedOn Z)
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian)
    (hH_site : ∀ N, ∀ x : Fin N, ∑ Z ∈ (E N).filter (fun Z ↦ x ∈ Z), opNorm (h N Z) ≤ Jsite)
    (U₀ : (N : ℕ) → Finset (Fin N)) (hU₀ : ∀ N, (U₀ N).card ≤ s₀)
    (O : (N : ℕ) → QubitOp N)
    (hO : ∀ N, (O N).IsHermitian)
    (hO_supp : ∀ N, O N ∈ supportedOn (U₀ N))
    (hO_norm : ∀ N, gibbsWightmanNormSq (concreteGibbsData (hH N) β) (O N) = 1)
    (hO_op : ∀ N, opNorm (O N) ≤ C_O)
    (hb_lin : ∀ N n, 1 ≤ n → n ≤ 4 ^ N - 1 →
      lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) n ≤ α * (n : ℝ) + γ)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (O N)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Tendsto
      (fun N ↦ lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) k)
      atTop (nhds (b_inf k)))
    (hb_lim : Tendsto (fun n : ℕ ↦ b_inf n / (n : ℝ)) atTop (nhds α))
    (hH1_W : ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
      ∀ N ≥ N₁,
        let tN := ((1 - ε) / lamW) * Real.log (N : ℝ)
        c * (N : ℝ) ^ (1 - ε) ≤
          otocCW (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (tN : ℂ) (O N)))
    (hH1_MSS : ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
      ∀ N ≥ N₁,
        let tN := ((1 - ε) / lamMSS) * Real.log (N : ℝ)
        c * (N : ℝ) ^ (1 - ε) ≤
          mssThermalSize (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (tN : ℂ) (O N))) :
    (∀ N ≥ 1, ∀ t : ℝ,
      let K := ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) t + (s₀ : ℝ)
      let C₂ := bgDecouplingC2 r s₀ C_O
      mssThermalSize (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (t : ℂ) (O N)) ≤
        216 * K + 24 * Real.sqrt (3 * (1 + C₂)) * Real.sqrt ((N : ℝ) * K) + C₂ * Real.sqrt (N : ℝ)) ∧
    lamW ≤ 2 * α ∧ lamMSS ≤ 2 * α ∧
    2 * α ≤ 2 * Real.pi / (β + 2 * (1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite))) ∧
    (0 < β → 2 * α < 2 * Real.pi / β) := by
  have hCO_ge1 : 1 ≤ C_O :=
    one_le_C_O_of_wightmanNormSq_eq_one (hH 1) β (hO_norm 1) (hO_op 1)
  have hfam := theorem_1_3c_concrete_family_complete hr hJ hβ0 hβ hα hγ hCO_ge1 hlamW hlamMSS
    E hE_ne hE_card h hh_supp hH hH_site U₀ hU₀ O hO hO_supp hO_norm hO_op
    hb_lin μ hweak b_inf hb_pos hb_tend hb_lim hH1_W hH1_MSS
  refine ⟨fun N hN t ↦ ?_, hfam.1.1, hfam.2.1.1, hfam.1.2.1,
    fun hβp ↦ lt_of_le_of_lt hfam.1.2.1 (hfam.1.2.2 hβp)⟩
  exact (theorem_1_3c_eq_1_24_concrete hN hr (E N) (hE_ne N) (hE_card N) (h N) (hh_supp N) (hH N)
    hJ (hH_site N) hβ0 hβ (hU₀ N) (hO N) (hO_supp N) (hO_norm N) hCO_ge1 (hO_op N) t).1

/-! ### 5. Proposition 4.3: Normalized Arbitrary Product-State Packaging -/

/-- **Proposition 4.3 (Normalized Arbitrary Product State, Eq. 4.4)**:
Includes `(hρ_tr : ∀ x, (ρ x).trace = 1)` and concludes both `G.ρβ = kronOp ρ` and
`lambdaMSS G s ≤ s + m_max √(N s)`. -/
theorem prop_4_3_lambdaMSS_arbitrary_product_state_normalized {N s : ℕ} {mmax : ℝ}
    (ρ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hρ_herm : ∀ x, (ρ x).IsHermitian)
    (hρ_tr : ∀ x, (ρ x).trace = 1)
    (hρ_bloch : ∀ x, |singleSiteBlochMag (hρ_herm x)| ≤ mmax) (hmmax : mmax < 1) :
    let G := arbitraryProdGibbsData ρ hρ_herm (fun x ↦ lt_of_le_of_lt (hρ_bloch x) hmmax)
    G.ρβ = kronOp ρ ∧
    lambdaMSS G s ≤ (s : ℝ) + mmax * Real.sqrt ((N : ℝ) * (s : ℝ)) :=
  ⟨arbitraryProdGibbsData_rho_eq_kronOp ρ hρ_herm hρ_tr (fun x ↦ lt_of_le_of_lt (hρ_bloch x) hmmax),
   prop_4_3_lambdaMSS_arbitrary_product_state ρ hρ_herm hρ_bloch hmmax⟩

/-! ### 6. Section 1.2 Eq. (1.11): Equivalence of `sup` Over All `A ∈ V_s` vs Hermitian `A ∈ V_s` -/

private noncomputable def rawThermalSize {N : ℕ} (G : GibbsData N) (A : QubitOp N) : ℝ :=
  (hsInner (jBeta G.ρQuarter A) (totalSizeOp (jBeta G.ρQuarter A))).re

private lemma rawThermalSize_eq_sum {N : ℕ} (G : GibbsData N) (A : QubitOp N) :
    rawThermalSize G A = ∑ x : Fin N, hsNormSq (siteSizeOp x (jBeta G.ρQuarter A)) := by
  unfold rawThermalSize totalSizeOp hsInner
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : hsInner (jBeta G.ρQuarter A) (siteSizeOp x (jBeta G.ρQuarter A)) =
      hsInner (siteSizeOp x (jBeta G.ρQuarter A)) (siteSizeOp x (jBeta G.ρQuarter A)) := by
    conv_lhs => rw [← siteSizeOp_idem x (jBeta G.ρQuarter A)]
    exact (siteSizeOp_self_adj x (jBeta G.ρQuarter A) (siteSizeOp x (jBeta G.ρQuarter A))).symm
  exact congr_arg Complex.re h1

lemma filtrationSubmodule_conjTranspose {N s : ℕ} {A : QubitOp N}
    (hA : A ∈ filtrationSubmodule N s) :
    Aᴴ ∈ filtrationSubmodule N s := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨a, ha, rfl⟩
    rw [pauliString_herm a]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · simp
  · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hX hY
  · intro c X _ hX; rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hX

lemma gibbsWightmanNormSq_herm_split {N : ℕ} (G : GibbsData N) (A B : QubitOp N)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    gibbsWightmanNormSq G (A + Complex.I • B) =
      gibbsWightmanNormSq G A + gibbsWightmanNormSq G B := by
  unfold gibbsWightmanNormSq gibbsWightmanInner wightmanInner
  have h1 : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [h1]
  have hexp : G.ρHalf * (A - Complex.I • B) * G.ρHalf * (A + Complex.I • B) =
      G.ρHalf * A * G.ρHalf * A + G.ρHalf * B * G.ρHalf * B +
      Complex.I • (G.ρHalf * A * G.ρHalf * B - G.ρHalf * B * G.ρHalf * A) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    ext i j; simp; ring_nf; rw [Complex.I_sq]; ring
  have heq_tr : (G.ρHalf * A * G.ρHalf * B).trace = (G.ρHalf * B * G.ρHalf * A).trace := by
    calc (G.ρHalf * A * G.ρHalf * B).trace
        = ((G.ρHalf * A) * (G.ρHalf * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((G.ρHalf * B) * (G.ρHalf * A)).trace := Matrix.trace_mul_comm _ _
      _ = (G.ρHalf * B * G.ρHalf * A).trace := by simp only [Matrix.mul_assoc]
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    heq_tr, sub_self, smul_zero, add_zero, Complex.add_re, hA.eq, hB.eq]

private lemma rawThermalSize_herm_split {N : ℕ} (G : GibbsData N) (A B : QubitOp N)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    rawThermalSize G (A + Complex.I • B) =
      rawThermalSize G A + rawThermalSize G B := by
  rw [rawThermalSize_eq_sum, rawThermalSize_eq_sum, rawThermalSize_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hJA : (jBeta G.ρQuarter A).IsHermitian := by
    unfold jBeta; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      G.ρQuarter_herm, hA.eq, Matrix.mul_assoc]
  have hJB : (jBeta G.ρQuarter B).IsHermitian := by
    unfold jBeta; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      G.ρQuarter_herm, hB.eq, Matrix.mul_assoc]
  have hsite_herm : ∀ X : QubitOp N, X.IsHermitian → (siteSizeOp x X).IsHermitian := by
    intro X hX
    unfold siteSizeOp partialTraceSite
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hX.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum]
    congr 1
    have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by simp
    rw [h14]; congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hp : (pauliSite x α)ᴴ = pauliSite x α := pauliSite_herm x α
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp, hX.eq, Matrix.mul_assoc]
  have hSA : (siteSizeOp x (jBeta G.ρQuarter A)).IsHermitian := hsite_herm _ hJA
  have hSB : (siteSizeOp x (jBeta G.ρQuarter B)).IsHermitian := hsite_herm _ hJB
  have hlin : siteSizeOp x (jBeta G.ρQuarter (A + Complex.I • B)) =
      siteSizeOp x (jBeta G.ρQuarter A) + Complex.I • siteSizeOp x (jBeta G.ρQuarter B) := by
    have hj : jBeta G.ρQuarter (A + Complex.I • B) =
        jBeta G.ρQuarter A + Complex.I • jBeta G.ρQuarter B := by
      unfold jBeta; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hj]
    unfold siteSizeOp partialTraceSite
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, smul_add]
    ext i j; simp; ring
  rw [hlin]
  set X := siteSizeOp x (jBeta G.ρQuarter A)
  set Y := siteSizeOp x (jBeta G.ρQuarter B)
  unfold hsNormSq hsInner
  have hXY : (X + Complex.I • Y)ᴴ * (X + Complex.I • Y) =
      X * X + Y * Y + Complex.I • (X * Y - Y * X) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hSA.eq, hSB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    ext i j; simp; ring
  rw [hXY, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero, Complex.add_re, hSA.eq, hSB.eq]

/-- **Section 1.2 Eq. (1.11) — Equivalence of `lambdaMSS` Over All `A ∈ V_s` vs Hermitian `A ∈ V_s`**:
Because `‖A‖_{β,W}²` and `rawThermalSize` split additively on `A = Re(A) + i Im(A)`, the supremum
defining `lambdaMSS G s` coincides with its restriction to Hermitian operators in `V_s`. -/
theorem lambdaMSS_eq_sSup_hermitian {N : ℕ} (G : GibbsData N) (s : ℕ) :
    lambdaMSS G s =
      sSup { r : ℝ | ∃ A ∈ filtrationSubmodule N s, A.IsHermitian ∧
        gibbsWightmanNormSq G A = 1 ∧ r = mssThermalSize G A } := by
  set S_all := { r : ℝ | ∃ A ∈ filtrationSubmodule N s,
    gibbsWightmanNormSq G A = 1 ∧ r = mssThermalSize G A }
  set S_herm := { r : ℝ | ∃ A ∈ filtrationSubmodule N s, A.IsHermitian ∧
    gibbsWightmanNormSq G A = 1 ∧ r = mssThermalSize G A }
  set S_bg : ℝ := (hsInner G.ρHalf (totalSizeOp G.ρHalf)).re
  have hsub : S_herm ⊆ S_all := by
    rintro r ⟨A, hA, _, hn, rfl⟩; exact ⟨A, hA, hn, rfl⟩
  have hne_herm : S_herm.Nonempty := by
    refine ⟨mssThermalSize G 1, 1, ?_, Matrix.isHermitian_one, ?_, rfl⟩
    · have h1 : (1 : QubitOp N) = pauliString (fun _ ↦ 0) := by
        unfold pauliString kronOp; ext i j
        simp only [Matrix.one_apply, Matrix.of_apply, pauliMat]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          obtain ⟨x, hx⟩ := Function.ne_iff.mp hij
          exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])).symm
      rw [h1]
      exact Submodule.subset_span ⟨fun _ ↦ 0, by unfold stringWeight; simp [Finset.filter_false], rfl⟩
    · unfold gibbsWightmanNormSq gibbsWightmanInner wightmanInner
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, G.sq_half, G.trace_one]; simp
  have hbdd_all : BddAbove S_all := by
    refine ⟨(N : ℝ) - S_bg, ?_⟩
    rintro r ⟨A, _, hn, rfl⟩
    have hraw : rawThermalSize G A ≤ (N : ℝ) * gibbsWightmanNormSq G A := by
      rw [rawThermalSize_eq_sum]
      have hterm : ∀ x : Fin N, hsNormSq (siteSizeOp x (jBeta G.ρQuarter A)) ≤ gibbsWightmanNormSq G A := by
        intro x
        have h1 : hsNormSq (siteSizeOp x (jBeta G.ρQuarter A)) ≤ hsNormSq (jBeta G.ρQuarter A) := by
          have horth : hsInner (partialTraceSite x (jBeta G.ρQuarter A))
              (siteSizeOp x (jBeta G.ρQuarter A)) = 0 := by
            rw [partialTraceSite_self_adj]
            have h0 : partialTraceSite x (siteSizeOp x (jBeta G.ρQuarter A)) = 0 := by
              unfold siteSizeOp
              have hlin : partialTraceSite x (jBeta G.ρQuarter A - partialTraceSite x (jBeta G.ρQuarter A)) =
                  partialTraceSite x (jBeta G.ρQuarter A) - partialTraceSite x (partialTraceSite x (jBeta G.ρQuarter A)) := by
                unfold partialTraceSite
                simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]
              rw [hlin, partialTraceSite_idem, sub_self]
            rw [h0]; unfold hsInner; simp
          have hsplit : jBeta G.ρQuarter A = partialTraceSite x (jBeta G.ρQuarter A) +
              siteSizeOp x (jBeta G.ρQuarter A) := by unfold siteSizeOp; abel
          have hpyth : hsNormSq (jBeta G.ρQuarter A) =
              hsNormSq (partialTraceSite x (jBeta G.ρQuarter A)) +
              hsNormSq (siteSizeOp x (jBeta G.ρQuarter A)) := by
            conv_lhs => rw [hsplit]
            unfold hsNormSq hsInner
            have hexp : ((partialTraceSite x (jBeta G.ρQuarter A) + siteSizeOp x (jBeta G.ρQuarter A))ᴴ *
                (partialTraceSite x (jBeta G.ρQuarter A) + siteSizeOp x (jBeta G.ρQuarter A))).trace =
                ((partialTraceSite x (jBeta G.ρQuarter A))ᴴ * partialTraceSite x (jBeta G.ρQuarter A)).trace +
                ((partialTraceSite x (jBeta G.ρQuarter A))ᴴ * siteSizeOp x (jBeta G.ρQuarter A)).trace +
                ((siteSizeOp x (jBeta G.ρQuarter A))ᴴ * partialTraceSite x (jBeta G.ρQuarter A)).trace +
                ((siteSizeOp x (jBeta G.ρQuarter A))ᴴ * siteSizeOp x (jBeta G.ρQuarter A)).trace := by
              rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
                Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]; ring
            rw [hexp]
            have horth' : ((siteSizeOp x (jBeta G.ρQuarter A))ᴴ * partialTraceSite x (jBeta G.ρQuarter A)).trace = 0 := by
              have hc := congr_arg star horth
              unfold hsInner at hc
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hc
              simpa using hc
            have horth_tr : ((partialTraceSite x (jBeta G.ρQuarter A))ᴴ * siteSizeOp x (jBeta G.ρQuarter A)).trace = 0 := horth
            rw [horth_tr, horth']; simp
          have hnn : 0 ≤ hsNormSq (partialTraceSite x (jBeta G.ρQuarter A)) := by
            unfold hsNormSq hsInner
            have := trace_quad_nonneg (1 : QubitOp N) (1 : QubitOp N) (partialTraceSite x (jBeta G.ρQuarter A))
            simpa using this
          linarith
        have h2 : hsNormSq (jBeta G.ρQuarter A) = gibbsWightmanNormSq G A := by
          unfold gibbsWightmanNormSq gibbsWightmanInner hsNormSq hsInner
          exact congr_arg Complex.re
            (prop_2_2_wightman_isometry_inner G.ρQuarter G.ρHalf A A G.ρQuarter_herm G.sq_quarter)
        linarith
      calc ∑ x : Fin N, hsNormSq (siteSizeOp x (jBeta G.ρQuarter A))
          ≤ ∑ _x : Fin N, gibbsWightmanNormSq G A := Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (N : ℝ) * gibbsWightmanNormSq G A := by simp
    change rawThermalSize G A - S_bg ≤ (N : ℝ) - S_bg
    rw [hn, mul_one] at hraw; linarith
  have hbdd_herm : BddAbove S_herm := hbdd_all.mono hsub
  refine le_antisymm ?_ (csSup_le_csSup hbdd_all hne_herm hsub)
  refine csSup_le (hne_herm.mono hsub) ?_
  rintro r ⟨A, hA, hAnorm, rfl⟩
  let Are : QubitOp N := (1 / 2 : ℂ) • (A + Aᴴ)
  let Aim : QubitOp N := (-(Complex.I / 2)) • (A - Aᴴ)
  have hAre_mem : Are ∈ filtrationSubmodule N s :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hA (filtrationSubmodule_conjTranspose hA))
  have hAim_mem : Aim ∈ filtrationSubmodule N s :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hA (filtrationSubmodule_conjTranspose hA))
  have hAre_herm : Are.IsHermitian := by
    dsimp only [Are]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]; congr 1; simp
  have hAim_herm : Aim.IsHermitian := by
    dsimp only [Aim]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [Complex.star_def]; ring
    rw [hs]; ext i j; simp; ring
  have hA_eq : A = Are + Complex.I • Aim := by
    dsimp only [Are, Aim]; ext i j; simp; ring_nf; rw [Complex.I_sq]; ring
  have hnorm_split : gibbsWightmanNormSq G A = gibbsWightmanNormSq G Are + gibbsWightmanNormSq G Aim := by
    conv_lhs => rw [hA_eq]; exact gibbsWightmanNormSq_herm_split G Are Aim hAre_herm hAim_herm
  have hraw_split : rawThermalSize G A = rawThermalSize G Are + rawThermalSize G Aim := by
    conv_lhs => rw [hA_eq]; exact rawThermalSize_herm_split G Are Aim hAre_herm hAim_herm
  -- For any Hermitian `X ∈ V_s`, `rawThermalSize G X - gibbsWightmanNormSq G X * S_bg ≤ sSup S_herm * gibbsWightmanNormSq G X`.
  have hscale : ∀ X : QubitOp N, X ∈ filtrationSubmodule N s → X.IsHermitian →
      rawThermalSize G X - gibbsWightmanNormSq G X * S_bg ≤ sSup S_herm * gibbsWightmanNormSq G X := by
    intro X hX hXh
    by_cases hXn : gibbsWightmanNormSq G X = 0
    · have hJX : jBeta G.ρQuarter X = 0 := by
        have hhs : hsNormSq (jBeta G.ρQuarter X) = 0 := by
          rw [← hXn]; unfold gibbsWightmanNormSq gibbsWightmanInner hsNormSq hsInner
          exact congr_arg Complex.re
            (prop_2_2_wightman_isometry_inner G.ρQuarter G.ρHalf X X G.ρQuarter_herm G.sq_quarter)
        ext i j
        have hsum0 : ∑ a : QubitIdx N, ∑ b : QubitIdx N, ‖(jBeta G.ρQuarter X) a b‖ ^ 2 = 0 := by
          rw [← hhs]; unfold hsNormSq hsInner
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        have hterm0' := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp hterm0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0')
      have hs0 : rawThermalSize G X = 0 := by
        rw [rawThermalSize_eq_sum, hJX]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have : siteSizeOp x (0 : QubitOp N) = 0 := by unfold siteSizeOp partialTraceSite; simp
        rw [this]; unfold hsNormSq hsInner; simp
      rw [hXn, hs0]; simp
    · have hXpos : 0 < gibbsWightmanNormSq G X :=
        lt_of_le_of_ne (gibbsWightmanNormSq_nonneg G X) (Ne.symm hXn)
      set c : ℝ := (Real.sqrt (gibbsWightmanNormSq G X))⁻¹
      have hc_pos : 0 < c := by positivity
      let Xn : QubitOp N := (c : ℂ) • X
      have hXn_mem : Xn ∈ filtrationSubmodule N s := Submodule.smul_mem _ _ hX
      have hXn_herm : Xn.IsHermitian := by
        dsimp only [Xn]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hXh.eq,
          Complex.star_def, Complex.conj_ofReal]
      have hXn_norm : gibbsWightmanNormSq G Xn = 1 := by
        dsimp only [Xn]; unfold gibbsWightmanNormSq gibbsWightmanInner wightmanInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have hcc : c * c = (gibbsWightmanNormSq G X)⁻¹ := by
          dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt hXpos.le]
        change c * (c * gibbsWightmanNormSq G X) = 1
        rw [← mul_assoc, hcc, inv_mul_cancel₀ hXpos.ne']
      have hle_sup : mssThermalSize G Xn ≤ sSup S_herm :=
        le_csSup hbdd_herm ⟨Xn, hXn_mem, hXn_herm, hXn_norm, rfl⟩
      have hXn_raw : rawThermalSize G Xn = c ^ 2 * rawThermalSize G X := by
        dsimp only [Xn]; rw [rawThermalSize_eq_sum, rawThermalSize_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hlin : siteSizeOp x (jBeta G.ρQuarter ((c : ℂ) • X)) =
            (c : ℂ) • siteSizeOp x (jBeta G.ρQuarter X) := by
          have hj : jBeta G.ρQuarter ((c : ℂ) • X) = (c : ℂ) • jBeta G.ρQuarter X := by
            unfold jBeta; simp [Matrix.mul_smul, Matrix.smul_mul]
          rw [hj]; unfold siteSizeOp partialTraceSite
          simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_sub]
          congr 1; rw [smul_comm]
        rw [hlin]; unfold hsNormSq hsInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc, sq]
      have hc2 : c ^ 2 = (gibbsWightmanNormSq G X)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hXpos.le]
      change rawThermalSize G Xn - S_bg ≤ sSup S_herm at hle_sup
      rw [hXn_raw, hc2] at hle_sup
      have hmul := mul_le_mul_of_nonneg_right hle_sup hXpos.le
      rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hXpos.ne', one_mul] at hmul
      linarith
  have h1 := hscale Are hAre_mem hAre_herm
  have h2 := hscale Aim hAim_mem hAim_herm
  change rawThermalSize G A - S_bg ≤ sSup S_herm
  have hSbg_split : S_bg = gibbsWightmanNormSq G Are * S_bg + gibbsWightmanNormSq G Aim * S_bg := by
    rw [← add_mul, show gibbsWightmanNormSq G Are + gibbsWightmanNormSq G Aim = 1 by linarith, one_mul]
  calc rawThermalSize G A - S_bg
      = (rawThermalSize G Are - gibbsWightmanNormSq G Are * S_bg) +
        (rawThermalSize G Aim - gibbsWightmanNormSq G Aim * S_bg) := by
          conv_lhs => rw [hraw_split, hSbg_split]
          ring
    _ ≤ sSup S_herm * gibbsWightmanNormSq G Are + sSup S_herm * gibbsWightmanNormSq G Aim := add_le_add h1 h2
    _ = sSup S_herm * (gibbsWightmanNormSq G Are + gibbsWightmanNormSq G Aim) := by ring
    _ = sSup S_herm := by rw [← hnorm_split, hAnorm, mul_one]

end KrylovChaos
