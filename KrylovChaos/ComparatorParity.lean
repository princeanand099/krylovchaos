/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.AuditRemediation

/-!
# Comparator Parity Extensions (Proposition 9.1(1)–(2) and Majorana Theorem 1.2(c))

Adds the remaining manuscript-parity headline theorems for comparator locking:
1. `prop_9_1_part1_spectral_measure_eq_gaussian`: exact Gaussian-smeared spectral measure law
   `dμ_{β, W_σ}^W(ω) = e^{-σ² ω²} dμ_{β, W₀}^W(ω)` for `gaussianSmearBochner`.
2. `prop_9_1_part1_geom_mean_and_liminf_zero`: combines the `O(√n)` geometric-mean Lanczos bound
   with `liminf (b_n / n) = 0` in `EReal`.
3. `prop_9_1_part1_concrete_2d_otoc_scrambling_window_complex_isLittleO`: upgrades Proposition 9.1(1)
   scrambling-window OTOC preservation to the full complex norm for Hermitian `W₀, V`.
4. `prop_9_1_part2_bimodal_exact_eq_9_2`: exact `ε = 0` operator-level Eq. (9.2) identity
   `𝒮_ρ(A) = (N - 1) / 4 + 2^{-(N + 1) / 2}` for all `N ≥ 2`.
5. `theorem_1_2c_majorana_thermo_limit_otoc_strip_three_way` and
   `theorem_1_2c_majorana_general_otoc_strip_complete`: Majorana counterparts of Theorem 1.2(c).
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-- **Proposition 9.1(1) — Exact Gaussian-Smeared Spectral Measure Identity**:
`dμ_{β, W_σ}^W(ω) = e^{-σ² ω²} dμ_{β, W₀}^W(ω)` for the Bochner-integral Gaussian time-smeared
operator `W_σ = gaussianSmearBochner hH σ W₀`. -/
theorem prop_9_1_part1_spectral_measure_eq_gaussian {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    {β σ : ℝ} (hσ : 0 < σ) (W₀ : QubitOp N) :
    concreteWightmanSpectralMeasure hH β (gaussianSmearBochner hH σ W₀) =
      gaussianSmearedMeasure (concreteWightmanSpectralMeasure hH β W₀) σ := by
  rw [gaussianSmearBochner_eq_gaussianSmear hH hσ W₀]
  ext s hs
  unfold concreteWightmanSpectralMeasure gaussianSmearedMeasure
  have hf_meas : Measurable (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) := by
    fun_prop
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, lintegral_finset_sum_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hf_meas.indicator hs)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hmem : hH.eigenvalues a - hH.eigenvalues b ∈ s
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, mul_one]
    rw [prop_9_1_part1_spectral_density, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  · simp [Set.indicator_of_notMem hmem]

/-- **Proposition 9.1(1) — Combined Geometric-Mean `O(√n)` and `EReal` `liminf = 0`**. -/
theorem prop_9_1_part1_geom_mean_and_liminf_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ)
    (hZ : 0 < (gaussianSmearedMeasure μ σ Set.univ).toReal)
    (b : ℕ → ℝ) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      let μ_σ := gaussianSmearedMeasure μ σ
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ) :
    (∀ n : ℕ, 1 ≤ n →
      let C' : ℝ := (μ Set.univ).toReal / (gaussianSmearedMeasure μ σ Set.univ).toReal
      (∏ k ∈ Finset.range n, b (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ)) ∧
    Filter.liminf (fun n : ℕ ↦ ((b n / (n : ℝ) : ℝ) : EReal)) Filter.atTop = 0 :=
  ⟨fun _ hn ↦ prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0 μ hσ hZ b hb_pos hmom_eq hn,
   prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized_no_b0 μ hσ hZ b hb_pos hmom_eq⟩

/-- **Proposition 9.1(1) — Full Complex-Norm Scrambling-Window `IsLittleO` OTOC Preservation**:
For Hermitian `W₀, V`, upgrades `prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO` to
the full complex norm `F_{W_σ, V}(t(ε)) - (F_d - ε e^{σ² λ_L² / 4} e^{λ_L t(ε)}) = o(ε e^{λ_L t(ε)})`. -/
theorem prop_9_1_part1_concrete_2d_otoc_scrambling_window_complex_isLittleO
    {β σ lamL F_d M_bound : ℝ} (hσ : 0 < σ) (hlam : 0 < lamL) (hM : 0 ≤ M_bound)
    (N : ℝ → ℕ) (H W₀ V : (ε : ℝ) → QubitOp (N ε))
    (hH : ∀ ε, (H ε).IsHermitian)
    (hW₀ : ∀ ε, (W₀ ε).IsHermitian) (hV : ∀ ε, (V ε).IsHermitian)
    (t Δt C_R : ℝ → ℝ)
    (hΔ_tend : Tendsto Δt (nhdsWithin 0 (Set.Ioi 0)) atTop)
    (hCR_nn : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 ≤ C_R ε)
    (hCR_o : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) C_R
      (fun ε ↦ ε * Real.exp (lamL * t ε)))
    (htail_o : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)))
      (fun ε ↦ ε * Real.exp (lamL * t ε)))
    (hF_bdd : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ t₁ t₂ : ℝ, |(concreteTwoTimeOTOC (hH ε) β (W₀ ε) (V ε) t₁ t₂).re| ≤ M_bound)
    (hF_win : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s₁ s₂ : ℝ, |s₁| ≤ Δt ε → |s₂| ≤ Δt ε →
        |(concreteTwoTimeOTOC (hH ε) β (W₀ ε) (V ε) (t ε + s₁) (t ε + s₂)).re -
          (F_d - ε * Real.exp (lamL * (t ε + (s₁ + s₂) / 2)))| ≤ C_R ε) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ concreteOTOC (hH ε) β (gaussianSmearBochner (hH ε) σ (W₀ ε)) (V ε) ((t ε : ℝ) : ℂ) -
        ((F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t ε) : ℝ) : ℂ))
      (fun ε ↦ ε * Real.exp (lamL * t ε)) := by
  have hre := prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO hσ hlam hM N H W₀ V hH
    t Δt C_R hΔ_tend hCR_nn hCR_o htail_o hF_bdd hF_win
  rw [Asymptotics.isLittleO_iff] at hre ⊢
  intro c hc
  filter_upwards [hre hc] with ε hε
  have him : (concreteOTOC (hH ε) β (gaussianSmearBochner (hH ε) σ (W₀ ε)) (V ε) ((t ε : ℝ) : ℂ)).im = 0 :=
    concreteOTOC_gaussianSmearBochner_im_eq_zero (hH ε) (hW₀ ε) (hV ε) hσ β (t ε)
  set z : ℂ := concreteOTOC (hH ε) β (gaussianSmearBochner (hH ε) σ (W₀ ε)) (V ε) ((t ε : ℝ) : ℂ)
  set r : ℝ := F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t ε)
  have hnorm_eq : ‖z - (r : ℂ)‖ = ‖z.re - r‖ := by
    have hz_eq : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hz_eq, Complex.norm_real]
  rw [hnorm_eq]
  exact hε

/-- **Proposition 9.1(2) — Exact Eq. (9.2) Operator Identity at `ε = 0`**:
For the singular non-clustering bimodal state `ρ = eq91BimodalProb N ⟨0, _⟩ 0` (Eq. 9.1) and the
normalized 1-local Hermitian witness `A = √2 |1⟩⟨1|_0 = eq91WitnessOp ⟨0, _⟩`,
`𝒮_ρ(A) = ⟨J_ρ(A), 𝒮 J_ρ(A)⟩_HS - ⟨ρ^{1/2}, 𝒮 ρ^{1/2}⟩_HS = (N - 1) / 4 + 2^{-(N + 1) / 2}`
for every `N ≥ 2`. -/
theorem prop_9_1_part2_bimodal_exact_eq_9_2 {N : ℕ} (hN : 2 ≤ N) :
    let x₀ : Fin N := ⟨0, by omega⟩
    let A : QubitOp N := eq91WitnessOp x₀
    let ρHalf : QubitOp N :=
      Matrix.diagonal (fun idx ↦ (Real.sqrt (eq91BimodalProb N x₀ 0 idx) : ℂ))
    let ρQuarter : QubitOp N :=
      Matrix.diagonal (fun idx ↦ (Real.sqrt (Real.sqrt (eq91BimodalProb N x₀ 0 idx)) : ℂ))
    A.IsHermitian ∧
    A ∈ filtrationSubmodule N 1 ∧
    (wightmanInner ρHalf A A).re = 1 ∧
    (hsInner (jBeta ρQuarter A) (totalSizeOp (jBeta ρQuarter A))).re -
      (hsInner ρHalf (totalSizeOp ρHalf)).re =
      ((N : ℝ) - 1) / 4 + (2 : ℝ) ^ (-(((N : ℝ) + 1) / 2)) := by
  intro x₀ A ρHalf ρQuarter
  have hpeak : eq91PeakIdx N x₀ = bimodalBasis1 hN := by
    ext y
    by_cases hy : y = x₀
    · subst hy; simp [eq91PeakIdx, bimodalBasis1, x₀]
    · simp [eq91PeakIdx, allZeroIdx, bimodalBasis1, hy, x₀]
  have hdiag_eq : ∀ s : QubitIdx N,
      Real.sqrt (eq91BimodalProb N x₀ 0 s) = bimodalRhoHalfDiag hN s := by
    intro s
    unfold eq91BimodalProb bimodalRhoHalfDiag
    rw [hpeak]
    dsimp only [x₀]
    by_cases hs0 : s ⟨0, by omega⟩ = 0
    · rw [if_pos hs0, if_pos hs0, one_div, Real.sqrt_inv]
    · rw [if_neg hs0, if_neg hs0]
      by_cases hs1 : s = bimodalBasis1 hN
      · rw [if_pos hs1, if_pos hs1]; simp [one_div, Real.sqrt_inv]
      · rw [if_neg hs1, if_neg hs1]; simp
  have hρHalf_eq : ρHalf = Matrix.diagonal (fun s : QubitIdx N ↦ (bimodalRhoHalfDiag hN s : ℂ)) := by
    dsimp only [ρHalf]; congr 1; funext s; rw [hdiag_eq s]
  have hρQuarter_eq :
      ρQuarter = Matrix.diagonal (fun s : QubitIdx N ↦ (Real.sqrt (bimodalRhoHalfDiag hN s) : ℂ)) := by
    dsimp only [ρQuarter]; congr 1; funext s; rw [hdiag_eq s]
  refine ⟨eq91WitnessOp_isHermitian x₀, eq91WitnessOp_mem_filtration x₀, ?_, ?_⟩
  · unfold wightmanInner
    dsimp only [A]
    rw [(eq91WitnessOp_isHermitian x₀).eq, eq91WitnessOp_eq_diagonal, hρHalf_eq]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_mul,
      Complex.re_sum, Complex.ofReal_re]
    have hsum : ∑ s : QubitIdx N,
        bimodalRhoHalfDiag hN s * (if s x₀ = 1 then Real.sqrt 2 else 0) *
          bimodalRhoHalfDiag hN s * (if s x₀ = 1 then Real.sqrt 2 else 0) =
        ∑ s : QubitIdx N, (if s = bimodalBasis1 hN then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [x₀]
      by_cases hs1 : s = bimodalBasis1 hN
      · subst hs1
        have h0 : bimodalBasis1 hN ⟨0, by omega⟩ = 1 := by simp [bimodalBasis1]
        have hne0 : bimodalBasis1 hN ⟨0, by omega⟩ ≠ 0 := by rw [h0]; decide
        rw [if_pos rfl, if_pos h0]
        unfold bimodalRhoHalfDiag
        rw [if_neg hne0, if_pos rfl]
        have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq]
      · rw [if_neg hs1]
        by_cases hs0 : s ⟨0, by omega⟩ = 1
        · have hne0 : s ⟨0, by omega⟩ ≠ 0 := by rw [hs0]; decide
          unfold bimodalRhoHalfDiag
          rw [if_neg hne0, if_neg hs1]
          ring
        · rw [if_neg hs0]; ring
    rw [hsum]
    simp
  · rw [hρHalf_eq, hρQuarter_eq, bimodalJADiag_eq_jBeta_witness hN,
      prop_9_1_bimodal_operator_exact_size hN]
    have hpow_eq : (Real.sqrt ((2 : ℝ) ^ (N + 1)))⁻¹ = (2 : ℝ) ^ (-(((N : ℝ) + 1) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow_eq]

/-- **Theorem 1.2(c) — Majorana Family Thermodynamic-Limit OTOC Analyticity & Three-Way Bound**:
Majorana companion to `theorem_1_2c_thermo_limit_otoc_strip_three_way`. -/
theorem theorem_1_2c_majorana_thermo_limit_otoc_strip_three_way {r sW sV : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W C_V : ℝ} (hJ : 0 < Jsite) (hβ : 0 ≤ β) (hCW : 0 ≤ C_W) (hCV : 0 ≤ C_V)
    (E : (n : ℕ) → Finset (Finset (Fin (2 * n))))
    (hcard : ∀ n, ∀ X ∈ E n, X.card ≤ r)
    (h : (n : ℕ) → Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ n X, h n X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : ∀ n, (∑ X ∈ E n, h n X).IsHermitian)
    (hsite : ∀ n, ∀ x : Fin (2 * n), ∑ X ∈ (E n).filter (fun X ↦ x ∈ X), opNorm (h n X) ≤ Jsite)
    (U_W U_V : (n : ℕ) → Finset (Fin (2 * n)))
    (hUW : ∀ n, (U_W n).card ≤ sW) (hUV : ∀ n, (U_V n).card ≤ sV)
    (W V : (n : ℕ) → QubitOp n)
    (hWherm : ∀ n, (W n).IsHermitian) (hVherm : ∀ n, (V n).IsHermitian)
    (hW : ∀ n, W n ∈ majoranaSupportedSubmodule n (U_W n))
    (hV : ∀ n, V n ∈ majoranaSupportedSubmodule n (U_V n))
    (hW_norm : ∀ n, opNorm (W n) ≤ C_W) (hV_norm : ∀ n, opNorm (V n) ≤ C_V)
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Tendsto (fun n ↦ concreteOTOC (hH n) β (W n) (V n) (t : ℂ))
      atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let S : ℝ := β / 4 + κ / 2
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | |z.im| < S} ∧
      (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ concreteOTOC (hH n) β (W n) (V n) z) F atTop
        {z : ℂ | |z.im| < S} ∧
      (∀ (t τ : ℝ), |τ| < S →
        ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
          min (Filter.liminf (fun n ↦ (opNorm (V n)) ^ 2 *
                concreteWightmanNormAtShift (hH n) β (W n) τ 0) atTop)
            (min (Filter.liminf (fun n ↦ (opNorm (W n)) ^ 2 *
                  concreteWightmanNormAtShift (hH n) β (V n) τ 0) atTop)
              (Filter.liminf (fun n ↦ concreteTimeOrderedT (hH n) β (W n) (V n) t τ) atTop))) := by
  intro κ S
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  have hshift_any : ∀ (sA : ℕ) (C_A : ℝ) (U_A : (n : ℕ) → Finset (Fin (2 * n)))
      (A : (n : ℕ) → QubitOp n),
      0 ≤ C_A → (∀ n, (U_A n).card ≤ sA) → (∀ n, (A n).IsHermitian) →
      (∀ n, A n ∈ majoranaSupportedSubmodule n (U_A n)) → (∀ n, opNorm (A n) ≤ C_A) →
      ∀ R : ℝ, 0 ≤ R → R < S →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ τ : ℝ, |τ| ≤ R →
          concreteWightmanNormAtShift (hH n) β (A n) τ 0 ≤ B := by
    intro sA C_A U_A A hCA hUA hAherm hA hA_norm R hR_nn hR_lt
    set κ' : ℝ := max 0 (2 * R - β / 2)
    have hκ'_nn : 0 ≤ κ' := le_max_left _ _
    have hκ'_lt : κ' < κ := by
      dsimp only [κ', S] at hR_lt ⊢
      exact max_lt hκ_pos (by linarith)
    set B : ℝ := 4 * C_A ^ 2 * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ)))
    have h1sub : 0 < 1 - κ' / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ'_lt
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg h1sub.le _)
    refine ⟨B, hB_nn, fun n τ hτ ↦ ?_⟩
    have h2τ_le : 2 * |τ| ≤ β / 2 + κ' := by
      have : 2 * R - β / 2 ≤ κ' := le_max_right _ _
      linarith
    have h1 := concreteWightmanNormAtShift_le_two_cosh (hH n) (hAherm n) β τ
    have hmono : ∫ ω : ℝ, Real.cosh (2 * τ * ω) ∂(concreteWightmanSpectralMeasure (hH n) β (A n)) ≤
        ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂(concreteWightmanSpectralMeasure (hH n) β (A n)) := by
      refine integral_mono (integrable_concreteWightmanSpectralMeasure (hH n) β (A n) _)
        (integrable_concreteWightmanSpectralMeasure (hH n) β (A n) _) fun ω ↦ ?_
      rw [Real.cosh_eq]
      have hpos1 : 2 * τ * ω ≤ (β / 2 + κ') * |ω| :=
        le_trans (le_abs_self _) (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_right h2τ_le (abs_nonneg ω))
      have hpos2 : -(2 * τ * ω) ≤ (β / 2 + κ') * |ω| :=
        le_trans (neg_le_abs _) (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_right h2τ_le (abs_nonneg ω))
      linarith [Real.exp_le_exp.mpr hpos1, Real.exp_le_exp.mpr hpos2]
    have h52 := theorem_1_2a_concrete_eq52_trace_bound (hH n) (hAherm n) β κ'
    have h53 := theorem_1_2a_concrete_eq53_opNorm_bound (hH n) β κ' (A n)
    have h54 := lemma_2_1_majorana_exp_bound hr (E n) (hcard n) (h n) (hsupp n) (hH n)
      hJ (hsite n) (hUA n) (hA n) hκ'_nn hκ'_lt
    dsimp only at h54
    have hexp_int : ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂(concreteWightmanSpectralMeasure (hH n) β (A n)) ≤
        2 * C_A ^ 2 * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
      rw [integral_concreteWightmanSpectralMeasure (hH n) β (A n)]
      have hsq : (opNorm (A n)) ^ 2 ≤ C_A ^ 2 := by nlinarith [opNorm_nonneg (A n), hA_norm n]
      calc ∑ a : QubitIdx n, ∑ b : QubitIdx n,
              wightmanSpectralWeight (hH n) β (A n) a b *
                Real.exp ((β / 2 + κ') * |(hH n).eigenvalues a - (hH n).eigenvalues b|)
          ≤ 2 * (opNorm (A n) * opNorm (heisenbergEvol (hH n) (-(Complex.I * (κ' : ℂ))) (A n))) := by
            linarith
        _ ≤ 2 * (opNorm (A n) * (opNorm (A n) * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h54 (opNorm_nonneg _)) (by norm_num)
        _ = 2 * (opNorm (A n)) ^ 2 * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * C_A ^ 2 * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub.le _)
    have hB_eq : B = 2 * (2 * C_A ^ 2 * (1 - κ' / κ) ^ (-((sA : ℝ) / ((r - 1 : ℕ) : ℝ)))) := by
      dsimp only [B]; ring
    linarith
  have hshiftW_unif := hshift_any sW C_W U_W W hCW hUW hWherm hW hW_norm
  have hshiftV_unif := hshift_any sV C_V U_V V hCV hUV hVherm hV hV_norm
  have hcomp_bdd : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | |z.im| < S} →
      ∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖concreteOTOC (hH n) β (W n) (V n) z‖ ≤ M := by
    intro K hK hKsub
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne (continuous_abs.comp Complex.continuous_im).continuousOn
      set R : ℝ := |z₀.im|
      have hR_nn : 0 ≤ R := abs_nonneg _
      have hR_lt : R < S := hKsub hz₀K
      rcases hshiftW_unif R hR_nn hR_lt with ⟨B, _, hB⟩
      refine ⟨C_V ^ 2 * B, fun n z hzK ↦ ?_⟩
      have hz_eq : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β z.re z.im).1
      rw [← hz_eq] at h3
      have hVsq : (opNorm (V n)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V n), hV_norm n]
      exact le_trans h3 (mul_le_mul hVsq (hB n z.im (hz₀_max hzK))
        (gibbsWightmanNormSq_nonneg _ _) (sq_nonneg C_V))
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, fun _ z hz ↦ absurd (hKne ▸ hz) (Set.notMem_empty z)⟩
  rcases vitali_montel_strip_extension hS_pos
      (fun n z ↦ concreteOTOC (hH n) β (W n) (V n) z) F_real
      (fun n ↦ (differentiable_concreteOTOC (hH n) β (W n) (V n)).differentiableOn)
      hcomp_bdd hreal_lim with ⟨F, hF_holo, hF_unif, hF_real⟩
  refine ⟨F, hF_holo, hF_real, hF_unif, fun t τ hτ ↦ ?_⟩
  set z : ℂ := (t : ℂ) + Complex.I * (τ : ℂ)
  have hz_mem : z ∈ {w : ℂ | |w.im| < S} := by
    simp only [Set.mem_setOf_eq, z, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add]
    exact hτ
  have htend_z : Tendsto (fun n ↦ ‖concreteOTOC (hH n) β (W n) (V n) z‖) atTop (nhds ‖F z‖) :=
    (hF_unif.tendsto_at hz_mem).norm
  rcases hshiftW_unif |τ| (abs_nonneg τ) hτ with ⟨BW, _, hBW⟩
  rcases hshiftV_unif |τ| (abs_nonneg τ) hτ with ⟨BV, _, hBV⟩
  have h1 : ‖F z‖ ≤ Filter.liminf (fun n ↦ (opNorm (V n)) ^ 2 *
      concreteWightmanNormAtShift (hH n) β (W n) τ 0) atTop := by
    rw [← htend_z.liminf_eq]
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (opNorm (V n)) ^ 2 * concreteWightmanNormAtShift (hH n) β (W n) τ 0) :=
      ⟨C_V ^ 2 * BW, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ by
        have hVsq : (opNorm (V n)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V n), hV_norm n]
        exact mul_le_mul hVsq (hBW n τ le_rfl) (gibbsWightmanNormSq_nonneg _ _) (sq_nonneg C_V))⟩
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      htend_z.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
    exact (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β t τ).1
  have h2 : ‖F z‖ ≤ Filter.liminf (fun n ↦ (opNorm (W n)) ^ 2 *
      concreteWightmanNormAtShift (hH n) β (V n) τ 0) atTop := by
    rw [← htend_z.liminf_eq]
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (opNorm (W n)) ^ 2 * concreteWightmanNormAtShift (hH n) β (V n) τ 0) :=
      ⟨C_W ^ 2 * BV, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ by
        have hWsq : (opNorm (W n)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W n), hW_norm n]
        exact mul_le_mul hWsq (hBV n τ le_rfl) (gibbsWightmanNormSq_nonneg _ _) (sq_nonneg C_W))⟩
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      htend_z.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
    have h3 := (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β t τ).2.1
    rwa [concreteWightmanNormAtShift_neg_tau (hH n) (hVherm n) β τ] at h3
  have h3 : ‖F z‖ ≤ Filter.liminf (fun n ↦ concreteTimeOrderedT (hH n) β (W n) (V n) t τ) atTop := by
    rw [← htend_z.liminf_eq]
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ concreteTimeOrderedT (hH n) β (W n) (V n) t τ) :=
      ⟨C_V ^ 2 * BW, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ by
        have hTle := concreteTimeOrderedT_le_opNorm_sq_mul_shift (hH n) (hWherm n) (hVherm n) β t τ
        have hVsq : (opNorm (V n)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V n), hV_norm n]
        exact le_trans hTle (mul_le_mul hVsq (hBW n τ le_rfl) (gibbsWightmanNormSq_nonneg _ _) (sq_nonneg C_V)))⟩
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      htend_z.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
    exact concreteOTOC_norm_le_timeOrderedT (hH n) (hWherm n) (hVherm n) β t τ
  exact le_min h1 (le_min h2 h3)

/-- **Theorem 1.2(c) — Majorana Family General Strip `𝒮_OTOC` Analyticity & Eq. (1.16)–(1.17)**:
Majorana companion to `theorem_1_2c_general_otoc_strip_complete`. -/
theorem theorem_1_2c_majorana_general_otoc_strip_complete {r sW sV : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W C_V : ℝ} (hJ : 0 < Jsite) (hβ : 0 ≤ β) (hCW : 0 ≤ C_W) (hCV : 0 ≤ C_V)
    (E : (n : ℕ) → Finset (Finset (Fin (2 * n))))
    (hcard : ∀ n, ∀ X ∈ E n, X.card ≤ r)
    (h : (n : ℕ) → Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ n X, h n X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : ∀ n, (∑ X ∈ E n, h n X).IsHermitian)
    (hsite : ∀ n, ∀ x : Fin (2 * n), ∑ X ∈ (E n).filter (fun X ↦ x ∈ X), opNorm (h n X) ≤ Jsite)
    (U_W U_V : (n : ℕ) → Finset (Fin (2 * n)))
    (hUW : ∀ n, (U_W n).card ≤ sW) (hUV : ∀ n, (U_V n).card ≤ sV)
    (W V : (n : ℕ) → QubitOp n)
    (hWherm : ∀ n, (W n).IsHermitian) (hVherm : ∀ n, (V n).IsHermitian)
    (hW : ∀ n, W n ∈ majoranaSupportedSubmodule n (U_W n))
    (hV : ∀ n, V n ∈ majoranaSupportedSubmodule n (U_V n))
    (hW_norm : ∀ n, opNorm (W n) ≤ C_W) (hV_norm : ∀ n, opNorm (V n) ≤ C_V)
    (μ_W μ_V : Measure ℝ) [IsFiniteMeasure μ_W] [IsFiniteMeasure μ_V]
    (hweakW : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        atTop (nhds (∫ ω, f ω ∂μ_W)))
    (hweakV : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (V n)))
        atTop (nhds (∫ ω, f ω ∂μ_V)))
    (φ : ℕ → ℕ)
    (hshift_unif : ∀ R : ℝ, 0 < R →
      (R : EReal) < halfEReal (max (holoStripHalfWidth μ_W) (holoStripHalfWidth μ_V)) →
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        concreteWightmanNormAtShift (hH (φ k)) β (W (φ k)) τ 0 ≤ B) ∨
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        concreteWightmanNormAtShift (hH (φ k)) β (V (φ k)) τ 0 ≤ B))
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Tendsto (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) (t : ℂ))
      atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let rW : EReal := holoStripHalfWidth μ_W
    let rV : EReal := holoStripHalfWidth μ_V
    let S_OTOC : EReal := halfEReal (max rW rV)
    let F : ℂ → ℂ := fun z ↦ limUnder atTop (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z)
    ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC ∧
    DifferentiableOn ℂ F (stripEReal S_OTOC) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F atTop
      (stripEReal S_OTOC) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_OTOC →
      ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) ≤
        min (Filter.liminf (fun k ↦ (((opNorm (V (φ k))) ^ 2 *
              concreteWightmanNormAtShift (hH (φ k)) β (W (φ k)) τ 0 : ℝ) : EReal)) atTop)
          (min (Filter.liminf (fun k ↦ (((opNorm (W (φ k))) ^ 2 *
                concreteWightmanNormAtShift (hH (φ k)) β (V (φ k)) τ 0 : ℝ) : EReal)) atTop)
            (Filter.liminf (fun k ↦ ((concreteTimeOrderedT (hH (φ k)) β (W (φ k)) (V (φ k)) t τ : ℝ) : EReal)) atTop))) := by
  intro κ rW rV S_OTOC F
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hrW_ge : ((β / 2 + κ : ℝ) : EReal) ≤ rW :=
    (theorem_1_2a_majorana_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
      U_W hUW W hWherm hW hW_norm μ_W hweakW).2
  have hSW_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ halfEReal rW := by
    have h1 := halfEReal_mono hrW_ge
    rw [halfEReal_coe] at h1
    convert h1 using 2; ring
  have hS_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC := by
    dsimp only [S_OTOC]; rw [halfEReal_max]; exact le_trans hSW_ge (le_max_left _ _)
  have hexists_R : ∀ {z : ℂ}, z ∈ stripEReal S_OTOC →
      ∃ R : ℝ, 0 < R ∧ |z.im| < R ∧ (R : EReal) < S_OTOC := by
    intro z hz
    cases hS : S_OTOC using EReal.rec with
    | bot =>
      rw [stripEReal, Set.mem_setOf_eq, hS] at hz
      exact absurd hz (not_lt_of_ge bot_le)
    | top =>
      exact ⟨|z.im| + 1, by linarith [abs_nonneg z.im], by linarith, EReal.coe_lt_top _⟩
    | coe s =>
      rw [stripEReal, Set.mem_setOf_eq, hS] at hz
      have hlt : |z.im| < s := EReal.coe_lt_coe_iff.mp hz
      exact ⟨(|z.im| + s) / 2, by linarith [abs_nonneg z.im], by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hsub : ∀ R : ℝ, 0 < R → (R : EReal) < S_OTOC →
      DifferentiableOn ℂ F {z : ℂ | |z.im| < R} ∧
      TendstoLocallyUniformlyOn (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F atTop
        {z : ℂ | |z.im| < R} := by
    intro R hR_pos hR_lt
    have hcomp : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | |z.im| < R} →
        ∃ M : ℝ, ∀ k, ∀ z ∈ K, ‖concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z‖ ≤ M := by
      intro K _ hKsub
      rcases hshift_unif R hR_pos hR_lt with ⟨B, hB⟩ | ⟨B, hB⟩
      · refine ⟨C_V ^ 2 * B, fun k z hz ↦ ?_⟩
        have hzim : |z.im| < R := hKsub hz
        have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
        rw [hdecomp]
        have h3 := (concreteOTOC_three_way_eq_1_17
          (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β z.re z.im).1
        have hVsq : (opNorm (V (φ k))) ^ 2 ≤ C_V ^ 2 := by
          nlinarith [opNorm_nonneg (V (φ k)), hV_norm (φ k)]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
          (mul_le_mul_of_nonneg_left (hB k z.im hzim.le) (sq_nonneg C_V)))
      · refine ⟨C_W ^ 2 * B, fun k z hz ↦ ?_⟩
        have hzim : |z.im| < R := hKsub hz
        have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
        rw [hdecomp]
        have h3 := (concreteOTOC_three_way_eq_1_17
          (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β z.re z.im).2.1
        rw [concreteWightmanNormAtShift_neg_tau (hH (φ k)) (hVherm (φ k)) β z.im] at h3
        have hWsq : (opNorm (W (φ k))) ^ 2 ≤ C_W ^ 2 := by
          nlinarith [opNorm_nonneg (W (φ k)), hW_norm (φ k)]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hWsq (gibbsWightmanNormSq_nonneg _ _))
          (mul_le_mul_of_nonneg_left (hB k z.im hzim.le) (sq_nonneg C_W)))
    rcases vitali_montel_strip_extension hR_pos
        (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F_real
        (fun k ↦ (differentiable_concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k))).differentiableOn)
        hcomp hreal_lim with ⟨G, hG_holo, hG_unif, _⟩
    have hFG : Set.EqOn F G {z : ℂ | |z.im| < R} := fun z hz ↦
      (hG_unif.tendsto_at hz).limUnder_eq
    refine ⟨hG_holo.congr hFG, ?_⟩
    exact hG_unif.congr_right fun z hz ↦ (hFG hz).symm
  have hdiff : DifferentiableOn ℂ F (stripEReal S_OTOC) := by
    intro z hz
    rcases hexists_R hz with ⟨R, hR_pos, hzim_lt, hR_lt⟩
    have hR_open : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hzR : z ∈ {w : ℂ | |w.im| < R} := hzim_lt
    exact (((hsub R hR_pos hR_lt).1 z hzR).differentiableAt (hR_open.mem_nhds hzR)).differentiableWithinAt
  have hlu : TendstoLocallyUniformlyOn (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F atTop
      (stripEReal S_OTOC) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_stripEReal S_OTOC)]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ :=
        hK_comp.exists_isMaxOn hKne (continuous_abs.comp Complex.continuous_im).continuousOn
      rcases hexists_R (hK_sub hz₀K) with ⟨R, hR_pos, hzim_lt, hR_lt⟩
      have hK_subR : K ⊆ {w : ℂ | |w.im| < R} := fun z hz ↦ lt_of_le_of_lt (hz₀_max hz) hzim_lt
      have hR_open : IsOpen {z : ℂ | |z.im| < R} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hR_open).mp
        (hsub R hR_pos hR_lt).2 K hK_subR hK_comp
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact tendstoUniformlyOn_empty
  have hreal_eq : ∀ t : ℝ, F (t : ℂ) = F_real t := fun t ↦ (hreal_lim t).limUnder_eq
  refine ⟨hS_ge, hdiff, hreal_eq, hlu, ?_⟩
  intro t τ hτ
  have hz_mem : ((t : ℂ) + Complex.I * (τ : ℂ)) ∈ stripEReal S_OTOC := by
    simpa [stripEReal] using hτ
  have hpt : Tendsto (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) ((t : ℂ) + Complex.I * (τ : ℂ)))
      atTop (nhds (F ((t : ℂ) + Complex.I * (τ : ℂ)))) :=
    hlu.tendsto_at hz_mem
  have hnorm_ereal : Tendsto (fun k ↦ ((‖concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k))
        ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal))
      atTop (nhds ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hpt.norm
  have hlim_eq : ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) =
      Filter.liminf (fun k ↦ ((‖concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k))
        ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) atTop :=
    hnorm_ereal.liminf_eq.symm
  rw [hlim_eq]
  refine le_min ?_ (le_min ?_ ?_)
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact (concreteOTOC_three_way_eq_1_17 (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ).1
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    have h2 := (concreteOTOC_three_way_eq_1_17 (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ).2.1
    rw [concreteWightmanNormAtShift_neg_tau (hH (φ k)) (hVherm (φ k)) β τ] at h2
    exact h2
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact concreteOTOC_norm_le_timeOrderedT (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ

end KrylovChaos
