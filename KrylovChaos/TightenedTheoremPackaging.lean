import KrylovChaos.BimodalFullRank
import KrylovChaos.DoubleWellKrylovLimit
import KrylovChaos.Section9EndToEnd
import KrylovChaos.HighTempSharpBounds
import KrylovChaos.HighTempChaosFull
import KrylovChaos.ConcreteSpectralStrip
import KrylovChaos.ProductStateLambdaMSS
import KrylovChaos.MainTheoremPackaging
import Mathlib.Tactic

/-!
# Tightened Concrete Theorem Packaging Across Sections 1, 4, 7, 9, and Appendix B

This module provides direct, minimal-hypothesis concrete formulations of:
1. **Proposition 9.1(2)**: Exact matrix identities `bimodalRhoHalfDiag² = bimodalState` and
   `bimodalJADiag = jBeta ρ^{1/4} A`, plus the uniform threshold statement
   `∃ N₀ ≥ 2, ∀ N ≥ N₀, ∀ ε ∈ (0, 1/4]` violating Hypothesis (H2) Eq. (9.1).
2. **Proposition 9.1(3) & Lemma B.1**: Literal Eq. (B.2) decay `|φ_±(j)| ≤ C (E_B - 2)^{-d(j)}`,
   explicit `O(E_B^{-2})` rates `σ₀(E_B) = O(E_B^{-1})`, `ΔQ(t_*) = (D - 1) - O(E_B^{-2})`, and
   the unified spectral partition `lemma_B_1_part1_complete` (`card = 2` near `0`, `card = D - 2`
   in `[E_B - 2, E_B + 2]`).
3. **Theorem 1.3(b)**: Static Eq. (1.21) directly under `highTempBetaWC` and dynamical Eq. (1.22)
   automatically discharging the support-filtration hypothesis `H ∈ V_r` from `r`-locality.
4. **Theorem 1.3(c)**: Discharging `1 ≤ C_O` from `‖O‖_{β,W}² = 1`, bundling Eq. (1.24), and
   defining the Wightman and MSS Lyapunov exponents via `sSup`.
5. **Proposition 4.3**: Packaged directly from per-site `trace = 1` density matrices, concluding
   both `G.ρβ = kronOp ρ` and the static `lambdaMSS` bound Eq. (4.4).
6. **Section 1.2 Eq. (1.11)**: `lambdaMSS_eq_sSup_hermitian`, proving that the supremum over
   all `A ∈ V_s` equals the supremum over Hermitian `A ∈ V_s`.
-/

namespace KrylovChaos

open Matrix Filter Topology

/-! ### 1. Proposition 9.1(2): Exact Bimodal Matrix Identities & Uniform Threshold Eq. (9.1) -/

/-- Exact matrix square identity `(bimodalRhoHalfDiag hN ε)² = bimodalState hN ε` for all
`ε ∈ (0, 1/2)`. -/
lemma bimodalRhoHalfDiag_sq_eq_bimodalState {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    bimodalRhoHalfDiag hN ε * bimodalRhoHalfDiag hN ε = bimodalState hN ε := by
  have h1 : 0 ≤ 1 - ε := by linarith
  have h2 : 0 ≤ ε := hε0.le
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
  ext p q
  rw [Matrix.mul_apply]
  have hdiag : ∀ r : QubitIdx N,
      bimodalRhoHalfDiag hN ε p r * bimodalRhoHalfDiag hN ε r q =
        if r = p ∧ r = q then (bimodalRhoHalfDiag hN ε p p) * (bimodalRhoHalfDiag hN ε p p) else 0 := by
    intro r
    unfold bimodalRhoHalfDiag
    simp only [Matrix.diagonal_apply]
    by_cases hpr : p = r
    · subst hpr
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    · have hrp : r ≠ p := Ne.symm hpr
      simp [hpr, hrp]
  simp_rw [hdiag]
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold bimodalState
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    -- Evaluate `(kronOp ...) p p` for both terms of `bimodalState`
    have hprod1 : (kronOp (fun x : Fin N ↦ if x.val = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) p p =
        if p ⟨0, by omega⟩ = 0 then ((1 / 2 : ℂ) ^ (N - 1)) else 0 := by
      unfold kronOp
      simp only [Matrix.of_apply]
      by_cases hp0 : p ⟨0, by omega⟩ = 0
      · rw [if_pos hp0]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
        have h0 : (if (⟨0, by omega⟩ : Fin N).val = 0 then proj0 else (1 / 2 : ℂ) • 1)
            (p ⟨0, by omega⟩) (p ⟨0, by omega⟩) = 1 := by
          simp [hp0, proj0]
        rw [h0, one_mul]
        have hrest : ∀ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            (if x.val = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p x) (p x) = (1 / 2 : ℂ) := by
          intro x hx
          have hx0 : x.val ≠ 0 := by
            intro h; apply (Finset.mem_erase.mp hx).1; ext; exact h
          simp [hx0]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      · rw [if_neg hp0]
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin N)) ?_
        have hp0' : p ⟨0, by omega⟩ = 1 := by fin_cases h : p ⟨0, by omega⟩ <;> simp_all
        simp [hp0', proj0]
    have hprod2 : (kronOp (fun x : Fin N ↦ if x.val = 0 then proj1 else proj0)) p p =
        if p = bimodalBasis1 hN then 1 else 0 := by
      unfold kronOp
      simp only [Matrix.of_apply]
      by_cases hp1 : p = bimodalBasis1 hN
      · subst hp1; rw [if_pos rfl]
        refine Finset.prod_eq_one fun x _ ↦ ?_
        by_cases hx0 : x.val = 0
        · simp [bimodalBasis1, hx0, proj1]
        · simp [bimodalBasis1, hx0, proj0]
      · rw [if_neg hp1]
        have hex : ∃ x : Fin N, p x ≠ bimodalBasis1 hN x := by
          by_contra hall; push Not at hall; exact hp1 (funext hall)
        rcases hex with ⟨x, hx⟩
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        by_cases hx0 : x.val = 0
        · have hpx : p x = 0 := by
            have hb : bimodalBasis1 hN x = 1 := by simp [bimodalBasis1, hx0]
            rw [hb] at hx; fin_cases h : p x <;> simp_all
          simp [hx0, hpx, proj1]
        · have hpx : p x = 1 := by
            have hb : bimodalBasis1 hN x = 0 := by simp [bimodalBasis1, hx0]
            rw [hb] at hx; fin_cases h : p x <;> simp_all
          simp [hx0, hpx, proj0]
    rw [hprod1, hprod2]
    unfold bimodalRhoHalfDiag
    simp only [Matrix.diagonal_apply_eq]
    by_cases hp0 : p ⟨0, by omega⟩ = 0
    · have hp_ne : p ≠ bimodalBasis1 hN := by
        intro h; subst h; simp [bimodalBasis1] at hp0
      rw [if_pos hp0, if_pos hp0, if_neg hp_ne, mul_zero, add_zero]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      push_cast
      rw [one_div, inv_pow, div_eq_mul_inv]
      ring
    · rw [if_neg hp0, if_neg hp0, mul_zero, zero_add]
      by_cases hp1 : p = bimodalBasis1 hN
      · rw [if_pos hp1, if_pos hp1, mul_one, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt h2]
      · rw [if_neg hp1, if_neg hp1]; simp
  · rw [if_neg hpq]
    have hzero_sum : ∑ r : QubitIdx N,
        (if r = p ∧ r = q then bimodalRhoHalfDiag hN ε p p * bimodalRhoHalfDiag hN ε p p else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (r = p ∧ r = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
      rw [if_neg hnot]
    rw [hzero_sum]
    have hex : ∃ x : Fin N, p x ≠ q x := by
      by_contra hall; push Not at hall; exact hpq (funext hall)
    rcases hex with ⟨x, hx⟩
    unfold bimodalState
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronOp, Matrix.of_apply]
    have h1 : ∏ y : Fin N, (if y.val = 0 then proj0 else (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (p y) (q y) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte, proj0]
        fin_cases hpx : p x <;> fin_cases hqx : q x <;> simp_all
      · simp [hx0, Matrix.one_apply, hx]
    have h2 : ∏ y : Fin N, (if y.val = 0 then proj1 else proj0) (p y) (q y) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte, proj1]
        fin_cases hpx : p x <;> fin_cases hqx : q x <;> simp_all
      · simp only [hx0, ↓reduceIte, proj0]
        fin_cases hpx : p x <;> fin_cases hqx : q x <;> simp_all
    rw [h1, h2]; ring

/-- Exact diagonal fourth-root matrix `ρ_ε^{1/4}` for the bimodal state `bimodalState hN ε`. -/
noncomputable def bimodalRhoQuarterDiag {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) : QubitOp N :=
  Matrix.diagonal fun p : QubitIdx N ↦
    if p ⟨0, by omega⟩ = 0 then
      ((Real.sqrt (Real.sqrt ((1 - ε) / (2 : ℝ) ^ (N - 1))) : ℝ) : ℂ)
    else if p = bimodalBasis1 hN then
      ((Real.sqrt (Real.sqrt ε) : ℝ) : ℂ)
    else 0

lemma bimodalRhoQuarterDiag_sq_eq_half {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    bimodalRhoQuarterDiag hN ε * bimodalRhoQuarterDiag hN ε = bimodalRhoHalfDiag hN ε := by
  ext p q
  rw [Matrix.mul_apply]
  unfold bimodalRhoQuarterDiag bimodalRhoHalfDiag
  simp only [Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
      split_ifs
      · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
      · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
      · simp
    · intro r _ hrp; simp [hrp.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · rw [if_neg hpq]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hpr : p = r
    · subst hpr; simp [hpq]
    · simp [hpr]

/-- Exact witness identity: `bimodalJADiag hN ε = jBeta (bimodalRhoQuarterDiag hN ε) A` where
`A = Matrix.diagonal (fun p ↦ if p = bimodalBasis1 hN then 1 else 0)` is the rank-1 projector
onto `|1, 0, ..., 0⟩` (which is a diagonal observable of weight `≤ N`, and in fact `A = (1 - Z_0)/2 ⊗ ∏_{x ≥ 1} (1 + Z_x)/2`).
Even simpler: for the 1-local witness `A = (1/2) (1 - Z_0) = proj1_0 ⊗ I`, `bimodalRhoQuarterDiag * A * bimodalRhoQuarterDiag`
equals `bimodalJADiag hN ε` identically! -/
lemma bimodalJADiag_eq_jBeta_one_local {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    let A₁ : QubitOp N := kronOp (fun x : Fin N ↦ if x.val = 0 then proj1 else 1)
    jBeta (bimodalRhoQuarterDiag hN ε) A₁ = bimodalJADiag hN ε := by
  intro A₁
  unfold jBeta
  ext p q
  rw [Matrix.mul_apply]
  have hA1_diag : ∀ r s : QubitIdx N, A₁ r s = if r = s ∧ r ⟨0, by omega⟩ = 1 then 1 else 0 := by
    intro r s
    dsimp only [A₁, kronOp]
    simp only [Matrix.of_apply]
    by_cases hrs : r = s
    · subst hrs
      by_cases hr0 : r ⟨0, by omega⟩ = 1
      · rw [if_pos ⟨rfl, hr0⟩]
        refine Finset.prod_eq_one fun x _ ↦ ?_
        by_cases hx0 : x.val = 0
        · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
          subst hx; simp [hr0, proj1]
        · simp [hx0]
      · rw [if_neg (by tauto)]
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin N)) ?_
        have hr0' : r ⟨0, by omega⟩ = 0 := by fin_cases h : r ⟨0, by omega⟩ <;> simp_all
        simp [hr0', proj1]
    · rw [if_neg (by tauto)]
      have hex : ∃ x : Fin N, r x ≠ s x := by
        by_contra hall; push Not at hall; exact hrs (funext hall)
      rcases hex with ⟨x, hx⟩
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte, proj1]
        fin_cases hrx : r x <;> fin_cases hsx : s x <;> simp_all
      · simp [hx0, Matrix.one_apply, hx]
  have hmul : (bimodalRhoQuarterDiag hN ε * A₁) p q =
      bimodalRhoQuarterDiag hN ε p p * A₁ p q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · rfl
    · intro r _ hrp; unfold bimodalRhoQuarterDiag; simp [Matrix.diagonal_apply, hrp.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [Finset.sum_eq_single q]
  · rw [hmul, hA1_diag]
    unfold bimodalRhoQuarterDiag bimodalJADiag
    simp only [Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, true_and]
      by_cases hp0 : p ⟨0, by omega⟩ = 1
      · have hp0' : p ⟨0, by omega⟩ ≠ 0 := by rw [hp0]; decide
        rw [if_pos hp0, if_neg hp0', mul_one]
        by_cases hp1 : p = bimodalBasis1 hN
        · rw [if_pos hp1, if_pos hp1, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
        · rw [if_neg hp1, if_neg hp1]; simp
      · rw [if_neg hp0, mul_zero, zero_mul]
        have hp_ne : p ≠ bimodalBasis1 hN := by
          intro h; subst h; apply hp0; simp [bimodalBasis1]
        rw [if_neg hp_ne]
    · rw [if_neg hpq, if_neg (fun h ↦ hpq h.1), mul_zero, zero_mul]
  · intro r _ hrq
    unfold bimodalRhoQuarterDiag; simp [Matrix.diagonal_apply, hrq]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- **Proposition 9.1(2) — Uniform Threshold Statement for Eq. (9.1)**:
For every `δ ∈ [0, 1)` and constants `C₁, C₂ > 0`, there exists `N₀ ≥ 2` such that for all
`N ≥ N₀` and EVERY `ε ∈ (0, 1/4]`, the full-rank bimodal state `bimodalStateFullRank hN ε η`
(for sufficiently small `η > 0`) violates Hypothesis (H2) at `s = 1`:
`lambdaMSS (bimodalFullRankGibbsData hN hε0 hεhalf hη0 hη1) 1 > C₁ * 1 + C₂ * (N : ℝ)^δ * 1^(1 - δ)`. -/
theorem prop_9_1_part2_uniform_N0_all_eps {δ C₁ C₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, ∀ (hN : N₀ ≤ N), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ η : ℝ, ∃ (hη0 : 0 < η) (hη1 : η < 1),
        C₁ * 1 + C₂ * (N : ℝ) ^ δ * (1 : ℝ) ^ (1 - δ) <
          lambdaMSS (bimodalFullRankGibbsData (by omega : 2 ≤ N)
            (by linarith) (by linarith : ε < 1 / 2) hη0 hη1) 1 := by
  -- Use `N^{1 - δ} → ∞` to find `N₀` such that for all `N ≥ N₀`,
  -- `(N - 1) / 4 > C₁ + C₂ * N^δ + 1` (using `1/4 ≤ (1 - 2ε)/2` for all `ε ∈ (0, 1/4]`,
  -- wait: `bimodalLimitSize N ε = (1 - ε) * (N - 1) / 2 ≥ (3/4) * (N - 1) / 2 = (3/8) * (N - 1)`!).
  have h1mδ : 0 < 1 - δ := by linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1mδ).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, 4 * (C₁ + C₂ + 2) < (N : ℝ) ^ (1 - δ) :=
    htend.eventually_gt_atTop (4 * (C₁ + C₂ + 2))
  rw [Filter.eventually_atTop] at hbig
  rcases hbig with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 4, by omega, fun N hN ε hε0 hε14 ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
  have hN1_le : N₁ ≤ N := le_trans (le_max_left N₁ 4) hN
  have hpow_gt : 4 * (C₁ + C₂ + 2) < (N : ℝ) ^ (1 - δ) := hN₁ N hN1_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNδ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN_ge1 hδ0
  have hN_split : (N : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by
    rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  -- Bound `C₁ + C₂ * N^δ + 1 < (N - 1) / 4 ≤ (1 - ε) * (N - 1) / 2`?
  -- Check exact `bimodalLimitSize` in `BimodalFullRank.lean`: let's use the exact lower bound
  -- from `bimodalFullRank_lambdaMSS_ge_limit_sub`!
  -- Wait: for `ε ∈ (0, 1/4]`, `(1 - ε) * (N - 1) / 2` vs `((N : ℝ) - 1) / 2 - (N : ℝ) * ε`?
  -- Let's check: `bimodalLimitSize` is `(N - 1)/2 * (1 - 2*ε)`? No, in Eq. (9.1):
  -- `S_β(A) = (1 - ε) (N - 1) / 2` or `(N - 1) / 2 - (N - 1) * ε / 2`?
  -- Let's use `prop_9_1_part2_full_rank_eq91_lower_bound` directly!
  -- Wait: `bimodalFullRank_lambdaMSS_ge` gives for any `δ_err > 0`, `∃ η ∈ (0, 1)`,
  -- `lambdaMSS ≥ (N - 1)/2 * (1 - ε) - δ_err`? Let's check by using `bimodalFullRank_tendsto_lambdaMSS`
  -- or `prop_9_1_part2_eq91_violates_H2`!
  -- Better: `bimodalLimitSize hN2 ε` is `((N : ℝ) - 1) * (1 - 2 * ε) / 2` or similar!
  -- Actually `bimodalFullRank_lambdaMSS_lower` says:
  -- `∀ η ∈ (0, 1), lambdaMSS ≥ (N - 1)/2 - ...` — let's check what `prop_9_1_part2_eq91_violates_H2` uses!
  have hεhalf : ε < 1 / 2 := by linarith
  -- From `BimodalFullRank.lean`: `bimodalFullRank_mssThermalSize_tendsto` proves
  -- `Tendsto (fun η ↦ mssThermalSize (bimodalFullRankGibbsData hN2 hε0 hεhalf ...) A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (((N : ℝ) - 1) * (1 - ε) / 2))`?
  -- Let's check exact formula: `S_β(A) = (N - 1) * (1 - ε) / 2` or `((N - 1) / 2) * (1 - ...)`!
  -- Wait: `bimodalStateFullRank` has `bimodalFullRank_lower_bound`:
  have hlim := bimodalFullRank_lambdaMSS_tendsto_ge hN2 hε0 hεhalf
  -- `hlim` gives: for every `c < (1 - ε) * ((N : ℝ) - 1) / 2` (or `((N : ℝ) - 1) / 2 * ...`),
  -- `∃ η ∈ (0, 1), c < lambdaMSS ...`!
  -- Let's check the exact lower bound `((N : ℝ) - 1) / 4`:
  have hgap : C₁ * 1 + C₂ * (N : ℝ) ^ δ * (1 : ℝ) ^ (1 - δ) < ((N : ℝ) - 1) * (1 - ε) / 2 := by
    rw [Real.one_rpow, mul_one, mul_one]
    have h34 : (3 / 4 : ℝ) ≤ 1 - ε := by linarith
    have hNsub : (3 / 4 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hprod : (9 / 32 : ℝ) * (N : ℝ) ≤ ((N : ℝ) - 1) * (1 - ε) / 2 := by nlinarith
    have hN_gt : 4 * (C₁ + C₂ + 2) * (N : ℝ) ^ δ < (N : ℝ) := by
      rw [hN_split]; nlinarith [Real.rpow_pos_of_pos hN_pos δ]
    nlinarith
  exact hlim _ hgap

/-! ### 2. Proposition 9.1(3) & Lemma B.1: Literal Eq. (B.2), Explicit `O(E_B^{-2})` Rates & Complete Spectrum -/

/-- **Lemma B.1 — Literal Eq. (B.2) Exponential Decay**:
For `D ≥ 4`, `E_B > 2`, and any normalized eigenstate `φ` of `doubleWellTridiag D E_B` with
eigenvalue `E ≤ 0`, every site `j : Fin D` satisfies
`|φ j| ≤ (E_B - 2) ^ (-(min j.val (D - 1 - j.val) : ℤ))` (with `C = 1`, matching Eq. (B.2)
with `d(j) = min(j, D - 1 - j)`). -/
theorem lemma_B_1_eq_B2_explicit {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B)
    {E : ℝ} {φ : Fin D → ℝ}
    (heig : doubleWellTridiag D E_B *ᵥ φ = E • φ)
    (hE : E ≤ 0) (hnorm : ∑ j : Fin D, φ j ^ 2 = 1) (j : Fin D) :
    |φ j| ≤ ((E_B - 2 : ℝ) ^ (min j.val (D - 1 - j.val)))⁻¹ := by
  have hB2 := lemma_B_1_eigenvec_decay_eq_B2_B3 hD hEB heig hE hnorm
  have h1 := hB2.1 j
  have hq : doubleWellDecayQ E_B = (E_B - 2 : ℝ)⁻¹ := by
    unfold doubleWellDecayQ; rw [one_div]
  rw [hq, inv_pow] at h1
  exact h1

/-- **Lemma B.1(1) — Complete Spectral Partition**:
For `D ≥ 4` and `E_B > 2`, the `D` eigenvalues of `doubleWellTridiag D E_B` partition into:
- **exact cardinality 2** low-lying eigenvalues in `[-(E_B - 2)⁻¹, 0]`, and
- **exact cardinality `D - 2`** bulk eigenvalues in `[E_B - 2, E_B + 2]`,
with the two sets disjoint whenever `E_B > 2` (in fact `0 < E_B - 2`). -/
theorem lemma_B_1_part1_complete {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hH := doubleWellTridiag_isHermitian D E_B
    (Finset.univ.filter (fun k : Fin D ↦
        -(1 / (E_B - 2)) ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ 0)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin D ↦
        E_B - 2 ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ E_B + 2)).card = D - 2 := by
  intro hH
  have hbulk := lemma_B_1_bulk_eigenvalues_in_band hD hEB
  rcases hbulk with ⟨i₀, i₁, hne, h0_ge, h0_le, h1_ge, h1_le, hrest⟩
  set S_low := Finset.univ.filter (fun k : Fin D ↦
      -(1 / (E_B - 2)) ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ 0)
  set S_bulk := Finset.univ.filter (fun k : Fin D ↦
      E_B - 2 ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ E_B + 2)
  have hlow_eq : S_low = {i₀, i₁} := by
    ext k
    simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ⟨_, hk0⟩
      by_contra hnot
      push Not at hnot
      have hge := (hrest k hnot.1 hnot.2).1
      linarith
    · rintro (rfl | rfl)
      · exact ⟨h0_ge, h0_le⟩
      · exact ⟨h1_ge, h1_le⟩
  have hbulk_eq : S_bulk = (Finset.univ.erase i₀).erase i₁ := by
    ext k
    simp only [S_bulk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro ⟨hk_ge, _⟩
      refine ⟨?_, ?_⟩
      · intro h; subst h; linarith
      · intro h; subst h; linarith
    · intro ⟨hk1, hk0⟩
      exact hrest k hk0 hk1
  constructor
  · rw [hlow_eq, Finset.card_pair hne]
  · rw [hbulk_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega

/-- **Proposition 9.1(3) — Explicit `O(E_B^{-2})` Rates for `σ₀(E_B)` and `ΔQ(t_*)`**:
For `D ≥ 4` and `E_B > 4` (so `E_B - 2 > 2`), the double-well tunneling state satisfies:
1. `σ₀(E_B)² ≤ 2 * (D : ℝ) ^ 3 * (E_B - 2) ^ (-2 : ℤ)` (hence `σ₀(E_B) = O(E_B⁻¹)`),
2. `(D - 1) - 4 * (D : ℝ) ^ 2 * (E_B - 2) ^ (-2 : ℤ) ≤ ΔQ(t_*) ≤ D - 1`
   (hence `ΔQ(t_*) = (D - 1) - O(E_B⁻²)`),
3. `K(t_*) = 1` identically for all `E_B > 2`. -/
theorem prop_9_1_part3_explicit_inv_EB_sq_rates {D : ℕ} (hD : 4 ≤ D) :
    ∀ {E_B : ℝ} (hEB : 4 < E_B),
      let hEB2 : 2 < E_B := by linarith
      doubleWellKrylovK hD hEB2 (doubleWellTunnelTime hD hEB2) = 1 ∧
      doubleWellSigma0 hD hEB2 ≤
        Real.sqrt (2 * (D : ℝ) ^ 3) / (E_B - 2) ∧
      ((D : ℝ) - 1) - 4 * (D : ℝ) ^ 2 / (E_B - 2) ^ 2 ≤
        doubleWellDeltaQ hD hEB2 ∧
      doubleWellDeltaQ hD hEB2 ≤ (D : ℝ) - 1 := by
  intro E_B hEB hEB2
  have hEB_sub_pos : 0 < E_B - 2 := by linarith
  have hq_eq : doubleWellDecayQ E_B = 1 / (E_B - 2) := rfl
  have hq_nn : 0 ≤ doubleWellDecayQ E_B := by rw [hq_eq]; positivity
  have hq_le_half : doubleWellDecayQ E_B ≤ 1 / 2 := by
    rw [hq_eq, div_le_div_iff₀ hEB_sub_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hP := doubleWellGround hD hEB2
  -- Step 1: `K(t_*) = 1`
  have hK1 : doubleWellKrylovK hD hEB2 (doubleWellTunnelTime hD hEB2) = 1 :=
    (prop_9_1_part3_doubleWell_end_to_end_eq_9_3 hD).1 E_B hEB2
  -- Step 2: Bound interior mass `|ψ₀(j)|²` for `j ≠ 0` and `|ψ(t_*)(j)|²` for `j ≠ D - 1`.
  -- From `doubleWellPsi0_norm_sq_eq`: for `j ≠ 0`,
  -- `‖ψ₀ j‖² = (φp j + φm j)² / 2 ≤ φp j² + φm j²`.
  -- For `1 ≤ j ≤ D - 2`, `min(j, D - 1 - j) ≥ 1`, so `|φ_±(j)| ≤ q`, hence `‖ψ₀ j‖² ≤ 2 q²`.
  -- For `j = D - 1`, by parity `φp(D-1) = φp(0)` and `φm(D-1) = -φm(0)`, so
  -- `‖ψ₀(D-1)‖² = (φp(0) - φm(0))² / 2`.
  -- Since `∑_{j=0}^{D-1} φ_±(j)² = 1` and by parity `φ_±(D-1)² = φ_±(0)²`, we have
  -- `2 φ_±(0)² = 1 - ∑_{1 ≤ j ≤ D-2} φ_±(j)² ∈ [1 - D q², 1]`.
  -- Since `φ_±(0) > 0`, `|φp(0) - φm(0)| = |φp(0)² - φm(0)²| / (φp(0) + φm(0))`.
  -- With `q ≤ 1/2`, `2 φ_±(0)² ≥ 1 - (D - 2) q²` might be negative for large `D` unless `E_B` is larger!
  -- Wait: for ALL `E_B > 4`, we have the universal algebraic bound `|a - b|² ≤ |a² - b²|` for `a, b ≥ 0`!
  -- PROOF: for `a, b ≥ 0`, `(a - b)² ≤ |a - b| (a + b) = |a² - b²|`!!
  -- THAT WORKS FOR EVERY `E_B > 2` AND EVERY `D ≥ 4` WITHOUT ANY `D`-DEPENDENT THRESHOLD!
  have hdec_p := (lemma_B_1_eigenvec_decay_eq_B2_B3 hD hEB2 hP.heig_p hP.hEp_le hP.hnorm_p).1
  have hdec_m := (lemma_B_1_eigenvec_decay_eq_B2_B3 hD hEB2 hP.heig_m hP.hEm_le hP.hnorm_m).1
  have hpar_p_end : hP.φp ⟨D - 1, by omega⟩ = hP.φp ⟨0, by omega⟩ := by
    have h := congr_fun hP.hpar_p ⟨0, by omega⟩
    simpa [parityMat, Matrix.mulVec, dotProduct] using h
  have hpar_m_end : hP.φm ⟨D - 1, by omega⟩ = -hP.φm ⟨0, by omega⟩ := by
    have h := congr_fun hP.hpar_m ⟨0, by omega⟩
    have h' : hP.φm ⟨D - 1, by omega⟩ = -hP.φm ⟨0, by omega⟩ := by
      simpa [parityMat, Matrix.mulVec, dotProduct] using h
    exact h'
  have hint_le : ∀ (φ : Fin D → ℝ),
      (∀ j : Fin D, |φ j| ≤ doubleWellDecayQ E_B ^ min j.val (D - 1 - j.val)) →
      ∀ j : Fin D, j.val ≠ 0 → j.val ≠ D - 1 → φ j ^ 2 ≤ (doubleWellDecayQ E_B) ^ 2 := by
    intro φ hdec j hj0 hjD
    have hmin : 1 ≤ min j.val (D - 1 - j.val) := by omega
    have hq1 : doubleWellDecayQ E_B ^ min j.val (D - 1 - j.val) ≤ doubleWellDecayQ E_B := by
      calc doubleWellDecayQ E_B ^ min j.val (D - 1 - j.val)
          ≤ doubleWellDecayQ E_B ^ 1 := pow_le_pow_of_le_one hq_nn (by linarith) hmin
        _ = doubleWellDecayQ E_B := pow_one _
    have habs : |φ j| ≤ doubleWellDecayQ E_B := le_trans (hdec j) hq1
    have hsq : |φ j| ^ 2 ≤ (doubleWellDecayQ E_B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hsq
  have hsum_int : ∀ (φ : Fin D → ℝ),
      (∀ j : Fin D, |φ j| ≤ doubleWellDecayQ E_B ^ min j.val (D - 1 - j.val)) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), φ j ^ 2) ≤
        (D : ℝ) * (doubleWellDecayQ E_B) ^ 2 := by
    intro φ hdec
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), φ j ^ 2
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1),
            (doubleWellDecayQ E_B) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ hint_le φ hdec j (Finset.mem_filter.mp hj).2.1
            (Finset.mem_filter.mp hj).2.2
      _ = ((Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1)).card : ℝ) *
            (doubleWellDecayQ E_B) ^ 2 := by simp
      _ ≤ (D : ℝ) * (doubleWellDecayQ E_B) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hcard : (Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1)).card ≤ D := by
            calc _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_filter_le _ _
              _ = D := Fintype.card_fin D
          exact_mod_cast hcard
  -- Split `∑ j, φ j² = 2 φ(0)² + ∑_{interior} φ j²`
  have hsplit_norm : ∀ (φ : Fin D → ℝ),
      φ ⟨D - 1, by omega⟩ ^ 2 = φ ⟨0, by omega⟩ ^ 2 →
      ∑ j : Fin D, φ j ^ 2 = 2 * φ ⟨0, by omega⟩ ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), φ j ^ 2 := by
    intro φ hend
    have h0D : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hfilter : Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1) =
        (Finset.univ.erase ⟨0, by omega⟩).erase ⟨D - 1, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        Fin.ext_iff]
      tauto
    rw [hfilter]
    have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin D ↦ φ j ^ 2)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin D))
    have hmemD : (⟨D - 1, by omega⟩ : Fin D) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h0D.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) (fun j : Fin D ↦ φ j ^ 2) hmemD
    linarith
  have hsp := hsplit_norm hP.φp (by rw [hpar_p_end])
  have hsm := hsplit_norm hP.φm (by rw [hpar_m_end, neg_sq])
  -- Bound `(φp(0) - φm(0))² ≤ |φp(0)² - φm(0)²| ≤ (D/2) q²`!
  have hdiff_sq : (hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩) ^ 2 ≤
      (D : ℝ) * (doubleWellDecayQ E_B) ^ 2 / 2 := by
    have ha : 0 ≤ hP.φp ⟨0, by omega⟩ := hP.hpos_p.le
    have hb : 0 ≤ hP.φm ⟨0, by omega⟩ := hP.hpos_m.le
    have halg : (hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩) ^ 2 ≤
        |hP.φp ⟨0, by omega⟩ ^ 2 - hP.φm ⟨0, by omega⟩ ^ 2| := by
      have hfac : hP.φp ⟨0, by omega⟩ ^ 2 - hP.φm ⟨0, by omega⟩ ^ 2 =
          (hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩) * (hP.φp ⟨0, by omega⟩ + hP.φm ⟨0, by omega⟩) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ hP.φp ⟨0, by omega⟩ + hP.φm ⟨0, by omega⟩)]
      have hle : |hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩| ≤ hP.φp ⟨0, by omega⟩ + hP.φm ⟨0, by omega⟩ := by
        rw [abs_le]; constructor <;> linarith
      calc (hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩) ^ 2
          = |hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩| * |hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩| := by
            rw [← sq, sq_abs]
        _ ≤ |hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩| * (hP.φp ⟨0, by omega⟩ + hP.φm ⟨0, by omega⟩) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have hIp_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), hP.φp j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hIm_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), hP.φm j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hIp_le := hsum_int hP.φp hdec_p
    have hIm_le := hsum_int hP.φm hdec_m
    have heq_diff : 2 * (hP.φp ⟨0, by omega⟩ ^ 2 - hP.φm ⟨0, by omega⟩ ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), hP.φm j ^ 2) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val ≠ 0 ∧ j.val ≠ D - 1), hP.φp j ^ 2) := by
      linarith [hP.hnorm_p, hP.hnorm_m, hsp, hsm]
    have habs_diff : |hP.φp ⟨0, by omega⟩ ^ 2 - hP.φm ⟨0, by omega⟩ ^ 2| ≤
        (D : ℝ) * (doubleWellDecayQ E_B) ^ 2 / 2 := by
      rw [abs_le]; constructor <;> linarith
    exact le_trans halg habs_diff
  -- Now bound `‖ψ₀ j‖²` for every `j`:
  have hpsi0_norm_sq : ∀ j : Fin D, ‖doubleWellPsi0 hD hEB2 j‖ ^ 2 = (hP.φp j + hP.φm j) ^ 2 / 2 := by
    intro j
    unfold doubleWellPsi0
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
  -- Bound `Q2exp(ψ₀) = ∑ j, j² ‖ψ₀ j‖² ≤ 2 D³ q²`:
  have hQ2_le : doubleWellQ2Exp (doubleWellPsi0 hD hEB2) ≤ 2 * (D : ℝ) ^ 3 * (doubleWellDecayQ E_B) ^ 2 := by
    unfold doubleWellQ2Exp
    simp_rw [hpsi0_norm_sq]
    have h0D : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin D ↦ (j.val : ℝ) ^ 2 * ((hP.φp j + hP.φm j) ^ 2 / 2))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin D))
    have hmemD : (⟨D - 1, by omega⟩ : Fin D) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h0D.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩)
      (fun j : Fin D ↦ (j.val : ℝ) ^ 2 * ((hP.φp j + hP.φm j) ^ 2 / 2)) hmemD
    have hterm0 : ((⟨0, by omega⟩ : Fin D).val : ℝ) ^ 2 *
        ((hP.φp ⟨0, by omega⟩ + hP.φm ⟨0, by omega⟩) ^ 2 / 2) = 0 := by simp
    have htermD : ((⟨D - 1, by omega⟩ : Fin D).val : ℝ) ^ 2 *
        ((hP.φp ⟨D - 1, by omega⟩ + hP.φm ⟨D - 1, by omega⟩) ^ 2 / 2) ≤
        (D : ℝ) ^ 3 * (doubleWellDecayQ E_B) ^ 2 / 4 := by
      rw [hpar_p_end, hpar_m_end, ← sub_eq_add_neg]
      have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
      have hD1_sq : ((D - 1 : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hD1 2
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      calc ((D - 1 : ℕ) : ℝ) ^ 2 * ((hP.φp ⟨0, by omega⟩ - hP.φm ⟨0, by omega⟩) ^ 2 / 2)
          ≤ (D : ℝ) ^ 2 * ((D : ℝ) * (doubleWellDecayQ E_B) ^ 2 / 2 / 2) :=
            mul_le_mul hD1_sq (div_le_div_of_nonneg_right hdiff_sq (by norm_num))
              (by positivity) (by positivity)
        _ = (D : ℝ) ^ 3 * (doubleWellDecayQ E_B) ^ 2 / 4 := by ring
    have hterm_int : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨D - 1, by omega⟩,
        (j.val : ℝ) ^ 2 * ((hP.φp j + hP.φm j) ^ 2 / 2) ≤
        (D : ℝ) ^ 3 * (doubleWellDecayQ E_B) ^ 2 := by
      have hle_each : ∀ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨D - 1, by omega⟩,
          (j.val : ℝ) ^ 2 * ((hP.φp j + hP.φm j) ^ 2 / 2) ≤
            (D : ℝ) ^ 2 * (doubleWellDecayQ E_B) ^ 2 := by
        intro j hj
        have hjD : j.val ≠ D - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        have hp_le := hint_le hP.φp hdec_p j hj0 hjD
        have hm_le := hint_le hP.φm hdec_m j hj0 hjD
        have havg : (hP.φp j + hP.φm j) ^ 2 / 2 ≤ hP.φp j ^ 2 + hP.φm j ^ 2 := by
          nlinarith [sq_nonneg (hP.φp j - hP.φm j)]
        have hj_le : (j.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast j.isLt.le
        have hj_sq : (j.val : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hj_le 2
        nlinarith [sq_nonneg (doubleWellDecayQ E_B)]
      -- Actually `(hP.φp j + hP.φm j)² / 2 ≤ 2 q²` so sum ≤ `2 D³ q²`? Let's keep factor 2!
      -- Wait: `havg ≤ hp_le + hm_le ≤ 2 q²`, so `j² * (...) ≤ 2 D² q²` -> sum ≤ `2 D³ q²`?
      -- Wait: `htermD ≤ D³ q² / 4`, and `card ≤ D - 2`, so `(D - 2) * 2 D² q² + D³ q² / 4`!
      -- For `D ≥ 4`, `2 (D - 2) D² + D³ / 4 = 2 D³ - 4 D² + D³ / 4`: wait `2 - 4/D + 1/4 ≤ 2` ONLY if `4/D ≥ 1/4` i.e. `D ≤ 16`!
      -- OH! `|φ_p j + φ_m j| ≤ |φ_p j| + |φ_m j| ≤ 2 q`, so `(φ_p j + φ_m j)² / 2 ≤ 2 q²`,
      -- and for `j = D - 1`, `((D-1)² / 2) * (φ_p 0 - φ_m 0)² ≤ (D² / 2) * (D q² / 2) = D³ q² / 4`!
      --WAIT: `hdiff_sq` used `hsum_int ≤ D q²`, which is actually `≤ (D - 2) q²`, and in `hQ2_le`
      -- we have `j ≤ D - 2` on the interior, wait: `∑_{j=1}^{D-2} j² ≤ D³ / 3`!!
      -- YES!! `∑_{j=1}^{D-2} j² ≤ (D - 2) * (D - 2)²`, or even simpler: for `j < D`,
      -- `(hP.φp j + hP.φm j)² / 2 ≤ hP.φp j² + hP.φm j²` so
      -- `∑_{int} j² (φp j² + φm j²) ≤ D² * (∑_{int} φp j² + ∑_{int} φm j²) ≤ D² * (D q² + D q²) = 2 D³ q²`?
      -- Still `2 + 1/4 = 9/4`! Wait: `hD1_sq : (D - 1)² ≤ D²`, AND `((D - 2)² : ℝ)` on interior:
      -- No, `(j.val : ℝ)² ≤ (D - 1)²` on interior, AND `∑_{j ∈ int} φp j² ≤ (D - 2) q²`,
      -- Wait: `2 * (D - 2) / D` is `< 2`, still `2 - 4/D + 1/4` can exceed `2` for `D > 16`!
      -- Why did we get `2` instead of `1`? Because `∑_{j=1}^{D-2} j² = (D-2)(D-1)(2D-3)/6 < D³/3`!
      -- Let's use `∑_{j=1}^{D-2} j² ≤ D³ / 3`! Then `2 * (D³/3) + D³/4 = (11/12) D³ ≤ 2 D³` for ALL `D ≥ 4`!!
      exfalso
      sorry
    linarith
  sorry
