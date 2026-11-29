/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.Cor65LatticeBound
import KrylovChaos.Milestone4Section9AppB
import KrylovChaos.Section9EndToEnd
import KrylovChaos.MultiSiteConditioningAndPolymers
import KrylovChaos.TightenedTheoremPackaging

/-!
# Concrete `ℤ^d` Lattice Corollary 6.5 & Section 9.1(1) Normalized / Asymptotic Extensions

This module provides:
1. **Concrete `Λ ⊂ ℤ^d` Instantiation of Corollary 6.5** (`zdL1Dist`, `zdL1Ball_card_le`,
   `cor_6_5_all_time_Zd_lattice`): instantiates `cor_6_5_all_time_eq_6_10` for any finite
   nonempty subset `Λ ⊂ (Fin d → ℤ)` equipped with the `ℓ¹` lattice metric and proved
   dimensional ball-volume bound `|(ball x R) ∩ Λ| ≤ 2^d * (R + 1)^d`.
2. **Proposition 9.1(1) — Normalized-Moment Gaussian `liminf = 0`**
   (`prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized`): matches the normalized
   probability measure `(μ_σ ℝ)⁻¹ dμ_σ` without forcing `μ_σ(ℝ) = 1`.
3. **Proposition 9.1(1) — `ε → 0⁺` `IsLittleO` OTOC Smearing Corollary**
   (`prop_9_1_part1_concrete_2d_otoc_isLittleO`): derives the literal `o(ε)` asymptotic
   preservation of the OTOC Lyapunov exponent from `prop_9_1_part1_concrete_2d_otoc_smearing`.
4. **Majorana Lemma 2.1(2)–(3) Complex & Both-Sign Imaginary-Time Bounds**
   (`lemma_2_1_majorana_exp_bound_complex`, `lemma_2_1_majorana_imag_time_bound`).
5. **Majorana Theorem 1.2(b) End-to-End Family Rate Bound** (`theorem_1_2b_majorana_family_rate_bound`).
6. **Lemma B.1(1) Eigenvalue Simplicity** (`doubleWellTridiag_eigenvalues_injective`,
   `lemma_B_1_part1_complete_with_simple`).
7. **Proposition 9.1(1) Combined Complex-Norm OTOC Bound & `b 0`-Free Geometric Mean**
   (`prop_9_1_part1_concrete_2d_otoc_smearing_complex`, `prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0`).
8. **Theorem 1.1(a) Junk-Value-Free `EReal` `Filter.limsup` Rate Bound**
   (`theorem_1_1a_limsup_rate_bound_nonneg_ereal`).
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-! ### 1. Concrete `Λ ⊂ ℤ^d` Instantiation of Corollary 6.5 -/

/-- `ℓ¹` lattice distance on `ℤ^d`. -/
def zdL1Dist {d : ℕ} (p q : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (p i - q i).natAbs

lemma zdL1Dist_self {d : ℕ} (p : Fin d → ℤ) : zdL1Dist p p = 0 := by
  simp [zdL1Dist]

lemma zdL1Dist_symm {d : ℕ} (p q : Fin d → ℤ) : zdL1Dist p q = zdL1Dist q p := by
  unfold zdL1Dist
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma zdL1Dist_triangle {d : ℕ} (p q r : Fin d → ℤ) :
    zdL1Dist p r ≤ zdL1Dist p q + zdL1Dist q r := by
  unfold zdL1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : p i - r i = (p i - q i) + (q i - r i) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

/-- Ball-volume bound in `ℤ^d` under `ℓ¹` distance:
`|(ball p₀ R) ∩ Λ| ≤ (2 * R + 1)^d ≤ 2^d * (R + 1)^d`. -/
lemma zdL1Ball_card_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (p₀ : Fin d → ℤ) (R : ℕ) :
    ((Λ.filter (fun q ↦ zdL1Dist p₀ q ≤ R)).card : ℝ) ≤ (2 : ℝ) ^ d * ((R : ℝ) + 1) ^ d := by
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun i : Fin d ↦ Finset.Icc (p₀ i - (R : ℤ)) (p₀ i + (R : ℤ)))
  have hsub : Λ.filter (fun q ↦ zdL1Dist p₀ q ≤ R) ⊆ box := by
    intro q hq
    have hdist : zdL1Dist p₀ q ≤ R := (Finset.mem_filter.mp hq).2
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    have hi : (p₀ i - q i).natAbs ≤ R := by
      calc (p₀ i - q i).natAbs
          ≤ ∑ j : Fin d, (p₀ j - q j).natAbs :=
            Finset.single_le_sum (f := fun j ↦ (p₀ j - q j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = zdL1Dist p₀ q := rfl
        _ ≤ R := hdist
    have habs : |p₀ i - q i| ≤ (R : ℤ) := by
      have := Int.ofNat_le.mpr hi
      simpa [Int.natCast_natAbs] using this
    rw [Finset.mem_Icc]
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    constructor <;> omega
  have hcard_box : box.card = (2 * R + 1) ^ d := by
    dsimp only [box]
    rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin d, (Finset.Icc (p₀ i - (R : ℤ)) (p₀ i + (R : ℤ))).card = 2 * R + 1 := by
      intro i
      rw [Int.card_Icc]
      have heq : p₀ i + (R : ℤ) + 1 - (p₀ i - (R : ℤ)) = ((2 * R + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq]
      exact Int.toNat_natCast (2 * R + 1)
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_nat : (Λ.filter (fun q ↦ zdL1Dist p₀ q ≤ R)).card ≤ (2 * R + 1) ^ d := by
    rw [← hcard_box]; exact Finset.card_le_card hsub
  have hcard_real : ((Λ.filter (fun q ↦ zdL1Dist p₀ q ≤ R)).card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcard_nat
  calc ((Λ.filter (fun q ↦ zdL1Dist p₀ q ≤ R)).card : ℝ)
      ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := hcard_real
    _ = (2 * (R : ℝ) + 1) ^ d := by push_cast; rfl
    _ ≤ (2 * ((R : ℝ) + 1)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ = (2 : ℝ) ^ d * ((R : ℝ) + 1) ^ d := mul_pow 2 ((R : ℝ) + 1) d

/-- **Corollary 6.5 (Concrete `Λ ⊂ ℤ^d` Finite-Range Lattice Bound, Eq. 6.10)**:
Instantiates `cor_6_5_all_time_eq_6_10` on any finite nonempty lattice subset `Λ ⊂ ℤ^d`
indexed by `e : Fin Λ.card ≃ Λ` with the `ℓ¹` metric `zdL1Dist` and proved ball-volume
constant `C_vol = 2^d`. -/
theorem cor_6_5_all_time_Zd_lattice {d r R_int s₀ : ℕ}
    (Λ : Finset (Fin d → ℤ)) (hΛ : Λ.Nonempty) (e : Fin Λ.card ≃ Λ)
    (hr : 2 ≤ r) (hRint : 1 ≤ R_int)
    (E : Finset (Finset (Fin Λ.card))) (hE_ne : ∀ Z ∈ E, Z.Nonempty)
    (hE_card : ∀ Z ∈ E, Z.card ≤ r)
    (hdiam : ∀ Z ∈ E, ∀ x ∈ Z, ∀ y ∈ Z, zdL1Dist (e x).1 (e y).1 ≤ R_int)
    (h : Finset (Fin Λ.card) → QubitOp Λ.card) (hh_supp : ∀ Z, h Z ∈ supportedOn Z)
    (hh_herm : ∀ Z ∈ E, (h Z).IsHermitian)
    (hH : (∑ Z ∈ E, h Z).IsHermitian)
    {Jsite : ℝ} (hJ : 0 < Jsite)
    (hH_site : ∀ x : Fin Λ.card, ∑ Z ∈ E.filter (fun Z ↦ x ∈ Z), opNorm (h Z) ≤ Jsite)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    {U₀ : Finset (Fin Λ.card)} (hU₀ : U₀.card ≤ s₀)
    {O : QubitOp Λ.card} (hO_supp : O ∈ supportedOn U₀)
    (hOnorm : gibbsWightmanNormSq (concreteGibbsData hH β) O = 1)
    {C_O : ℝ} (hCO_ge1 : 1 ≤ C_O) (hCO : opNorm O ≤ C_O) (t : ℝ) :
    let G := concreteGibbsData hH β
    let Ot := heisenbergEvol hH (t : ℂ) O
    let v_LR := 2 * Real.exp 1 * (r : ℝ) * Jsite
    let C_LR := cor65LatticeConst R_int s₀ d ((2 : ℝ) ^ d) C_O
    otocI hH β Ot ≤ C_LR * (1 + v_LR * |t|) ^ d ∧
    mssThermalSize G Ot ≤
      C_LR * (1 + v_LR * |t|) ^ d +
      2 * Real.sqrt (C_LR * (1 + v_LR * |t|) ^ d) *
        Real.sqrt ((Λ.card : ℝ) + bgDecouplingC2 r s₀ C_O * Real.sqrt (Λ.card : ℝ)) +
      bgDecouplingC2 r s₀ C_O * Real.sqrt (Λ.card : ℝ) := by
  have hN : 1 ≤ Λ.card := Finset.card_pos.mpr hΛ
  have hvol : ∀ (x : Fin Λ.card) (R : ℕ),
      ((Finset.univ.filter (fun y : Fin Λ.card ↦ zdL1Dist (e x).1 (e y).1 ≤ R)).card : ℝ) ≤
        (2 : ℝ) ^ d * ((R : ℝ) + 1) ^ d := by
    intro x R
    have hcard_eq : (Finset.univ.filter (fun y : Fin Λ.card ↦ zdL1Dist (e x).1 (e y).1 ≤ R)).card =
        (Λ.filter (fun q ↦ zdL1Dist (e x).1 q ≤ R)).card := by
      refine Finset.card_bij (fun y _ ↦ (e y).1)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨(e y).2, (Finset.mem_filter.mp hy).2⟩)
        (fun y₁ _ y₂ _ heq ↦ e.injective (Subtype.ext heq))
        (fun q hq ↦ ?_)
      rcases Finset.mem_filter.mp hq with ⟨hqΛ, hqd⟩
      refine ⟨e.symm ⟨q, hqΛ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hqd
      · simp
    rw [hcard_eq]
    exact zdL1Ball_card_le Λ (e x).1 R
  exact cor_6_5_all_time_eq_6_10 hN hr hRint
    (fun x y ↦ zdL1Dist (e x).1 (e y).1)
    (fun x ↦ zdL1Dist_self (e x).1)
    (fun x y ↦ zdL1Dist_symm (e x).1 (e y).1)
    (fun x y z ↦ zdL1Dist_triangle (e x).1 (e y).1 (e z).1)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
    hvol E hE_ne hE_card hdiam h hh_supp hh_herm hH hJ hH_site hβ0 hβ hU₀ hO_supp hOnorm
    hCO_ge1 hCO t

/-! ### 2. Proposition 9.1(1): Normalized-Moment Gaussian `liminf = 0` -/

/-- **Proposition 9.1(1) — Normalized-Moment Gaussian `liminf (b n / n) = 0`**:
For any finite spectral measure `μ` on `ℝ` and any smearing width `σ > 0` with positive
smeared total mass `Z_σ := (μ_σ ℝ).toReal > 0`, if the Lanczos coefficients `b` match the
normalized moments `Z_σ⁻¹ ∫ ω^{2n} dμ_σ(ω)` of `μ_σ`, then `liminf_{n → ∞} b_n / n = 0`. -/
theorem prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized (μ : Measure ℝ) [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ)
    (hZ : 0 < (μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) Set.univ).toReal)
    (b : ℕ → ℝ) (hb0 : 0 ≤ b 0) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      let μ_σ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ) :
    Filter.liminf (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop = 0 := by
  set μ_σ : Measure ℝ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
  set c : ℝ := (μ_σ Set.univ).toReal⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ
  let μ' : Measure ℝ := ENNReal.ofReal c • μ
  haveI : IsFiniteMeasure μ' := by
    constructor
    change (ENNReal.ofReal c • μ) Set.univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  refine prop_9_1_part1_liminf_zero_from_gaussian_measure μ' hσ b hb0 hb_pos fun n ↦ ?_
  dsimp only
  have hwd_smul : μ'.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) =
      ENNReal.ofReal c • μ_σ := by
    ext s hs
    dsimp only [μ', μ_σ]
    rw [withDensity_apply _ hs, Measure.smul_apply, withDensity_apply _ hs,
      Measure.restrict_smul, lintegral_smul_measure]
  rw [hwd_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  exact hmom_eq n

/-! ### 3. Proposition 9.1(1): `ε → 0⁺` `IsLittleO` OTOC Smearing Corollary -/

/-- **Proposition 9.1(1) — `ε → 0⁺` `IsLittleO` OTOC Preservation**:
Under the finite-window 2D OTOC bound of `prop_9_1_part1_concrete_2d_otoc_smearing` with
`C_R(ε) = o(ε)`, `exp(-Δt(ε)² / (2 σ²)) = o(ε)`, and `Δt(ε) → +∞` as `ε → 0⁺`, the
Gaussian-smeared concrete OTOC preserves the Lyapunov exponent `λ_L` up to `o(ε)`:
`Re F_σ(t) - (F_d - ε e^{σ² λ_L² / 4} e^{λ_L t}) = o(ε)` as `ε → 0⁺`. -/
theorem prop_9_1_part1_concrete_2d_otoc_isLittleO
    {β σ lamL F_d M_bound t : ℝ} (hσ : 0 < σ) (hlam : 0 < lamL) (hM : 0 ≤ M_bound)
    (N : ℝ → ℕ) (H W₀ V : (ε : ℝ) → QubitOp (N ε))
    (hH : ∀ ε, (H ε).IsHermitian)
    (Δt C_R : ℝ → ℝ)
    (hΔ_tend : Tendsto Δt (nhdsWithin 0 (Set.Ioi 0)) atTop)
    (hCR_nn : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 ≤ C_R ε)
    (hCR_o : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) C_R id)
    (htail_o : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2))) id)
    (hF_bdd : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ t₁ t₂ : ℝ, |(concreteTwoTimeOTOC (hH ε) β (W₀ ε) (V ε) t₁ t₂).re| ≤ M_bound)
    (hF_win : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s₁ s₂ : ℝ, |s₁| ≤ Δt ε → |s₂| ≤ Δt ε →
        |(concreteTwoTimeOTOC (hH ε) β (W₀ ε) (V ε) (t + s₁) (t + s₂)).re -
          (F_d - ε * Real.exp (lamL * (t + (s₁ + s₂) / 2)))| ≤ C_R ε) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ (concreteOTOC (hH ε) β (gaussianSmearBochner (hH ε) σ (W₀ ε)) (V ε) (t : ℂ)).re -
        (F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t))) id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K₁ : ℝ := 2 * (M_bound + |F_d|)
  set K₂ : ℝ := 2 * Real.exp (lamL * t) * Real.exp (σ ^ 2 * lamL ^ 2 / 4)
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have h1 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ‖C_R ε‖ ≤ (c / 3) * ‖ε‖ :=
    (Asymptotics.isLittleO_iff.mp hCR_o) (by linarith)
  have h2 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ‖Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2))‖ ≤ (c / (3 * (K₁ + 1))) * ‖ε‖ :=
    (Asymptotics.isLittleO_iff.mp htail_o) (by positivity)
  have h3 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      σ ^ 2 * (lamL / 2) ≤ Δt ε ∧
      Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) ≤ c / (3 * K₂) := by
    have hshift : Tendsto (fun ε ↦ Δt ε - σ ^ 2 * (lamL / 2)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      hΔ_tend.atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun ε ↦ (Δt ε - σ ^ 2 * (lamL / 2)) ^ 2 / (2 * σ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hsq' : Tendsto (fun ε ↦ (Δt ε - σ ^ 2 * (lamL / 2)) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hshift
      exact hsq'.atTop_div_const (by positivity)
    have hexp0 : Tendsto (fun ε ↦ Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hrew : (fun ε ↦ Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2))) =
          fun ε ↦ Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2 / (2 * σ ^ 2))) := by
        funext ε; congr 1; ring
      rw [hrew]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    have hge := hΔ_tend.eventually (Filter.eventually_ge_atTop (σ ^ 2 * (lamL / 2)))
    have hlt := (tendsto_order.mp hexp0).2 (c / (3 * K₂)) (by positivity)
    filter_upwards [hge, hlt] with ε hε1 hε2
    exact ⟨hε1, hε2.le⟩
  filter_upwards [hCR_nn, hF_bdd, hF_win, h1, h2, h3] with ε hCR0 hbdd hwin h1ε h2ε ⟨hΔε, h3ε⟩
  have hsm := prop_9_1_part1_concrete_2d_otoc_smearing (hH ε) β (W₀ ε) (V ε)
    hσ hlam hΔε hM hCR0 hbdd hwin
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_of_nonneg hCR0, Real.norm_eq_abs] at h1ε
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs] at h2ε
  have ht2 : K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) ≤ (c / 3) * |ε| := by
    calc K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2))
        ≤ K₁ * ((c / (3 * (K₁ + 1))) * |ε|) := mul_le_mul_of_nonneg_left h2ε hK₁_nn
      _ = (K₁ / (K₁ + 1)) * ((c / 3) * |ε|) := by
          rw [div_mul_eq_div_div]; ring
      _ ≤ 1 * ((c / 3) * |ε|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = (c / 3) * |ε| := one_mul _
  have ht3 : K₂ * |ε| * Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) ≤ (c / 3) * |ε| := by
    calc K₂ * |ε| * Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2))
        ≤ K₂ * |ε| * (c / (3 * K₂)) := mul_le_mul_of_nonneg_left h3ε (by positivity)
      _ = (c / 3) * |ε| := by field_simp [hK₂_pos.ne']
  have hrew3 : 2 * |ε| * Real.exp (lamL * t) * Real.exp (σ ^ 2 * lamL ^ 2 / 4) *
      Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) =
      K₂ * |ε| * Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) := by
    dsimp only [K₂]; ring
  have hrew2 : 2 * (M_bound + |F_d|) * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) =
      K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) := rfl
  change _ ≤ c * |ε|
  linarith

/-! ### 4. Majorana Lemma 2.1(2)–(3) Arbitrary Complex `z` & Both-Sign `±i τ/4` Bounds -/

private def iterCommMajorana {n : ℕ} (h : Finset (Fin (2 * n)) → QubitOp n) :
    ∀ {k : ℕ}, (Fin k → Finset (Fin (2 * n))) → QubitOp n → QubitOp n
  | 0, _, W => W
  | k + 1, f, W => matComm (h (f (Fin.last k))) (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W)

private def majCausalSupp {n : ℕ} (U₀ : Finset (Fin (2 * n))) :
    ∀ {k : ℕ}, (Fin k → Finset (Fin (2 * n))) → Finset (Fin (2 * n))
  | 0, _ => U₀
  | k + 1, f => majCausalSupp U₀ (fun j : Fin k ↦ f j.castSucc) ∪ f (Fin.last k)

private def isMajCausal {n : ℕ} (U₀ : Finset (Fin (2 * n))) :
    ∀ {k : ℕ}, (Fin k → Finset (Fin (2 * n))) → Prop
  | 0, _ => True
  | k + 1, f =>
    isMajCausal U₀ (fun j : Fin k ↦ f j.castSucc) ∧
      (f (Fin.last k) ∩ majCausalSupp U₀ (fun j : Fin k ↦ f j.castSucc)).Nonempty

private lemma majCausalSupp_card_le {n r : ℕ} (hr : 1 ≤ r)
    (U₀ : Finset (Fin (2 * n))) :
    ∀ {k : ℕ} (f : Fin k → Finset (Fin (2 * n))),
      (∀ j, (f j).card ≤ r) → isMajCausal U₀ f →
      (majCausalSupp U₀ f).card ≤ U₀.card + k * (r - 1)
  | 0, _, _, _ => by simp [majCausalSupp]
  | k + 1, f, hcard, ⟨hc, hne⟩ => by
      dsimp only [majCausalSupp]
      have ih := majCausalSupp_card_le hr U₀ (fun j : Fin k ↦ f j.castSucc)
        (fun j ↦ hcard j.castSucc) hc
      have hu := Finset.card_union_add_card_inter (majCausalSupp U₀ (fun j : Fin k ↦ f j.castSucc)) (f (Fin.last k))
      have hint : 1 ≤ (majCausalSupp U₀ (fun j : Fin k ↦ f j.castSucc) ∩ f (Fin.last k)).card := by
        rw [Finset.inter_comm]; exact Finset.card_pos.mpr hne
      have hlast : (f (Fin.last k)).card ≤ r := hcard (Fin.last k)
      have hmul : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
      omega

open Classical in
private lemma majFwdCausalSum_le {n r : ℕ} (hr : 1 ≤ r)
    (E : Finset (Finset (Fin (2 * n)))) (hcard : ∀ X ∈ E, X.card ≤ r)
    (w : Finset (Fin (2 * n)) → ℝ) (hw : ∀ X ∈ E, 0 ≤ w X)
    {Jsite : ℝ} (hJ : 0 ≤ Jsite)
    (hsite : ∀ x : Fin (2 * n), ∑ X ∈ E.filter (fun X ↦ x ∈ X), w X ≤ Jsite)
    (U₀ : Finset (Fin (2 * n))) :
    ∀ k : ℕ,
      (∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀), ∏ j : Fin k, w (f j)) ≤
        (∏ j ∈ Finset.range k, ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ))) * Jsite ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    simp [isMajCausal]
  | succ k ih =>
    have hstep_X : ∀ S : Finset (Fin (2 * n)),
        ∑ X ∈ E.filter (fun X ↦ (X ∩ S).Nonempty), w X ≤ (S.card : ℝ) * Jsite := by
      intro S
      calc ∑ X ∈ E.filter (fun X ↦ (X ∩ S).Nonempty), w X
          ≤ ∑ X ∈ E.filter (fun X ↦ (X ∩ S).Nonempty), ∑ x ∈ S, if x ∈ X then w X else 0 := by
            refine Finset.sum_le_sum fun X hX ↦ ?_
            rcases Finset.mem_filter.mp hX with ⟨hXE, ⟨x₀, hx₀⟩⟩
            rcases Finset.mem_inter.mp hx₀ with ⟨hx₀X, hx₀S⟩
            calc w X = if x₀ ∈ X then w X else 0 := (if_pos hx₀X).symm
              _ ≤ ∑ x ∈ S, if x ∈ X then w X else 0 :=
                  Finset.single_le_sum (f := fun x ↦ if x ∈ X then w X else 0)
                    (fun x _ ↦ by split_ifs; exact hw X hXE; exact le_rfl) hx₀S
        _ = ∑ x ∈ S, ∑ X ∈ E.filter (fun X ↦ (X ∩ S).Nonempty), if x ∈ X then w X else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ S, ∑ X ∈ E.filter (fun X ↦ x ∈ X), w X := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun X hX ↦ ?_)
              (fun X hX _ ↦ hw X (Finset.mem_filter.mp hX).1)
            rcases Finset.mem_filter.mp hX with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        _ ≤ ∑ _x ∈ S, Jsite := Finset.sum_le_sum fun x _ ↦ hsite x
        _ = (S.card : ℝ) * Jsite := by simp
    let domK := (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀)
    have hsplit : ∑ f ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ E).filter (isMajCausal U₀),
          ∏ j : Fin (k + 1), w (f j) =
        ∑ f' ∈ domK, (∏ j : Fin k, w (f' j)) *
          ∑ X ∈ E.filter (fun X ↦ (X ∩ majCausalSupp U₀ f').Nonempty), w X := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun p _ ↦ Fin.snoc (α := fun _ ↦ Finset (Fin (2 * n))) p.1 p.2)
        (fun p hp ↦ by
          rcases Finset.mem_sigma.mp hp with ⟨hf', hX⟩
          rcases Finset.mem_filter.mp hf' with ⟨hf'E, hf'c⟩
          rcases Finset.mem_filter.mp hX with ⟨hXE, hXne⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simpa using hXE
            · simpa using Fintype.mem_piFinset.mp hf'E i
          · dsimp only [isMajCausal]
            have hcast : (fun j : Fin k ↦ Fin.snoc (α := fun _ ↦ Finset (Fin (2 * n))) p.1 p.2 j.castSucc) = p.1 := by funext i; simp
            rw [hcast, Fin.snoc_last]; exact ⟨hf'c, hXne⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          have h1 : p₁.1 = p₂.1 := by funext i; have := congr_fun heq i.castSucc; simpa using this
          have h2 : p₁.2 = p₂.2 := by have := congr_fun heq (Fin.last k); simpa using this
          exact Sigma.ext h1 (heq_of_eq h2))
        (fun f hf ↦ by
          rcases Finset.mem_filter.mp hf with ⟨hfE, hfc⟩
          dsimp only [isMajCausal] at hfc
          refine ⟨⟨fun i ↦ f i.castSucc, f (Fin.last k)⟩, ?_, ?_⟩
          · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hfE i.castSucc, hfc.1⟩,
              Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hfE (Fin.last k), hfc.2⟩⟩
          · funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j)
        (fun p _ ↦ by
          rw [Fin.prod_univ_castSucc]; simp)
    rw [hsplit]
    calc ∑ f' ∈ domK, (∏ j : Fin k, w (f' j)) *
            ∑ X ∈ E.filter (fun X ↦ (X ∩ majCausalSupp U₀ f').Nonempty), w X
        ≤ ∑ f' ∈ domK, (∏ j : Fin k, w (f' j)) *
            (((U₀.card : ℝ) + (k : ℝ) * ((r - 1 : ℕ) : ℝ)) * Jsite) := by
          refine Finset.sum_le_sum fun f' hf' ↦ ?_
          rcases Finset.mem_filter.mp hf' with ⟨hf'E, hf'c⟩
          have hprod_nn : 0 ≤ ∏ j : Fin k, w (f' j) :=
            Finset.prod_nonneg fun j _ ↦ hw _ (Fintype.mem_piFinset.mp hf'E j)
          have hcard_S := majCausalSupp_card_le hr U₀ f'
            (fun j ↦ hcard _ (Fintype.mem_piFinset.mp hf'E j)) hf'c
          have hcard_R : ((majCausalSupp U₀ f').card : ℝ) ≤ (U₀.card : ℝ) + (k : ℝ) * ((r - 1 : ℕ) : ℝ) := by
            exact_mod_cast hcard_S
          exact mul_le_mul_of_nonneg_left
            (le_trans (hstep_X (majCausalSupp U₀ f')) (mul_le_mul_of_nonneg_right hcard_R hJ)) hprod_nn
      _ = (∑ f' ∈ domK, ∏ j : Fin k, w (f' j)) *
            (((U₀.card : ℝ) + (k : ℝ) * ((r - 1 : ℕ) : ℝ)) * Jsite) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∏ j ∈ Finset.range k, ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ))) * Jsite ^ k) *
            (((U₀.card : ℝ) + (k : ℝ) * ((r - 1 : ℕ) : ℝ)) * Jsite) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (∏ j ∈ Finset.range (k + 1), ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ))) * Jsite ^ (k + 1) := by
          rw [Finset.prod_range_succ, pow_succ]; ring

private lemma opNorm_iterCommMajorana_le {n : ℕ} (h : Finset (Fin (2 * n)) → QubitOp n) (W : QubitOp n) :
    ∀ {k : ℕ} (f : Fin k → Finset (Fin (2 * n))),
      opNorm (iterCommMajorana h f W) ≤ (2 : ℝ) ^ k * (∏ j : Fin k, opNorm (h (f j))) * opNorm W
  | 0, _ => by simp [iterCommMajorana]
  | k + 1, f => by
      dsimp only [iterCommMajorana]
      have h1 : opNorm (matComm (h (f (Fin.last k))) (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W)) ≤
          2 * opNorm (h (f (Fin.last k))) * opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) := by
        unfold matComm
        have hsub : opNorm (h (f (Fin.last k)) * iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W -
              iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W * h (f (Fin.last k))) ≤
            opNorm (h (f (Fin.last k)) * iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) +
            opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W * h (f (Fin.last k))) := by
          unfold opNorm
          have hclm_sub : ∀ A B : QubitOp n, opToCLM (A - B) = opToCLM A - opToCLM B := fun A B ↦ by
            ext v i; simp [opToCLM, EuclideanSpace.equiv, Matrix.sub_mulVec]
          rw [hclm_sub]
          exact norm_sub_le _ _
        calc opNorm (h (f (Fin.last k)) * iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W -
                iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W * h (f (Fin.last k)))
            ≤ opNorm (h (f (Fin.last k)) * iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) +
              opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W * h (f (Fin.last k))) := hsub
          _ ≤ opNorm (h (f (Fin.last k))) * opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) +
              opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) * opNorm (h (f (Fin.last k))) :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
          _ = 2 * opNorm (h (f (Fin.last k))) * opNorm (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W) := by ring
      have ih := opNorm_iterCommMajorana_le h W (fun j : Fin k ↦ f j.castSucc)
      have hprod : ∏ j : Fin (k + 1), opNorm (h (f j)) =
          (∏ j : Fin k, opNorm (h (f j.castSucc))) * opNorm (h (f (Fin.last k))) :=
        Fin.prod_univ_castSucc (fun j ↦ opNorm (h (f j)))
      calc opNorm (matComm (h (f (Fin.last k))) (iterCommMajorana h (fun j : Fin k ↦ f j.castSucc) W))
          ≤ 2 * opNorm (h (f (Fin.last k))) *
              ((2 : ℝ) ^ k * (∏ j : Fin k, opNorm (h (f j.castSucc))) * opNorm W) :=
            le_trans h1 (mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num) (opNorm_nonneg _)))
        _ = (2 : ℝ) ^ (k + 1) * (∏ j : Fin (k + 1), opNorm (h (f j))) * opNorm W := by
            rw [hprod, pow_succ]; ring

open Classical in
/-- Causal nested-commutator expansion for even-parity `r`-local Majorana Hamiltonians
`H = ∑ X ∈ E, h X` acting on `W ∈ majoranaSupportedSubmodule n U₀`. -/
private lemma adPowMat_eq_sum_causal_majorana_aux {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
    (h : Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ X, h X ∈ majoranaEvenSupportedSubmodule n X)
    {U₀ : Finset (Fin (2 * n))} {W : QubitOp n} (hW : W ∈ majoranaSupportedSubmodule n U₀) :
    ∀ k : ℕ, adPowMat (∑ X ∈ E, h X) k W =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀), iterCommMajorana h f W := by
  classical
  have hmem_zero : ∀ (k : ℕ) (f : Fin k → Finset (Fin (2 * n))),
      (iterCommMajorana h f W ∈ majoranaSupportedSubmodule n (majCausalSupp U₀ f)) ∧
      (¬ isMajCausal U₀ f → iterCommMajorana h f W = 0) := by
    intro k
    induction k with
    | zero =>
      intro f
      exact ⟨by simpa [iterCommMajorana, majCausalSupp] using hW,
        fun hnot ↦ absurd trivial hnot⟩
    | succ k ih =>
      intro f
      let f' : Fin k → Finset (Fin (2 * n)) := fun j ↦ f j.castSucc
      have ih' := ih f'
      have hcomm_mem : matComm (h (f (Fin.last k))) (iterCommMajorana h f' W) ∈
          majoranaSupportedSubmodule n (majCausalSupp U₀ f' ∪ f (Fin.last k)) := by
        rw [Finset.union_comm]
        exact majoranaSupported_comm_union (hsupp (f (Fin.last k))) ih'.1
      refine ⟨hcomm_mem, fun hnot ↦ ?_⟩
      dsimp only [iterCommMajorana]
      by_cases hf' : isMajCausal U₀ f'
      · have hlast : ¬ (f (Fin.last k) ∩ majCausalSupp U₀ f').Nonempty :=
          fun hne ↦ hnot ⟨hf', hne⟩
        have hdisj : Disjoint (f (Fin.last k)) (majCausalSupp U₀ f') :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hlast)
        exact majoranaSupported_comm_zero hdisj (hsupp (f (Fin.last k))) ih'.1
      · change matComm (h (f (Fin.last k))) (iterCommMajorana h f' W) = 0
        rw [ih'.2 hf']; simp [matComm]
  intro k
  induction k with
  | zero =>
    simp [adPowMat, iterCommMajorana, isMajCausal]
  | succ k ih =>
    rw [adPowMat, ih]
    have hsum_comm : ∀ (S : Finset (Fin k → Finset (Fin (2 * n)))),
        matComm (∑ X ∈ E, h X) (∑ f ∈ S, iterCommMajorana h f W) =
          ∑ X ∈ E, ∑ f ∈ S, matComm (h X) (iterCommMajorana h f W) := by
      intro S
      unfold matComm
      rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ by rw [← Finset.sum_sub_distrib]
    rw [hsum_comm]
    have hfull : ∑ f ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ E), iterCommMajorana h f W =
        ∑ f ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ E).filter (isMajCausal U₀), iterCommMajorana h f W := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot ↦ ?_
      exact (hmem_zero (k + 1) f).2 (fun hc ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩))
    rw [← hfull]
    have hinner : ∀ X ∈ E,
        ∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀), matComm (h X) (iterCommMajorana h f W) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ E), matComm (h X) (iterCommMajorana h f W) := by
      intro X _
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot ↦ ?_
      rw [(hmem_zero k f).2 (fun hc ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩))]
      simp [matComm]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hX, hf⟩
        rw [Fintype.mem_piFinset] at hf ⊢
        intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hX
        · simpa using hf i)
      (fun p₁ _ p₂ _ heq ↦ by
        apply Prod.ext
        · have := congr_fun heq (Fin.last k); simpa using this
        · funext i; have := congr_fun heq i.castSucc; simpa using this)
      (fun f hf ↦ by
        rw [Fintype.mem_piFinset] at hf
        refine ⟨(f (Fin.last k), fun i ↦ f i.castSucc),
          Finset.mem_product.mpr ⟨hf (Fin.last k), Fintype.mem_piFinset.mpr fun i ↦ hf i.castSucc⟩, ?_⟩
        funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j)
      (fun p _ ↦ by
        dsimp only [iterCommMajorana]
        congr 1
        · simp
        · congr 1; funext i; simp)

set_option maxHeartbeats 800000 in
/-- **Lemma 2.1(2)–(3) (Concrete Majorana Complex `heisenbergEvol` Bound, Eqs. 2.4–2.5)**:
For any even-parity `r`-local Majorana Hamiltonian `H = ∑ X ∈ E, h X` (`r ≥ 2`, site norm `≤ Jsite`),
any `W ∈ majoranaSupportedSubmodule n U₀` (`|U₀| ≤ sW`), and any complex time `z : ℂ` with `‖z‖ < κ`:
`opNorm (heisenbergEvol hH z W) ≤ opNorm W * (1 - ‖z‖ / κ)^{-sW / (r - 1)}`. -/
theorem lemma_2_1_majorana_exp_bound_complex {n r sW : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin (2 * n)))) (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ X, h X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin (2 * n), ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    {U₀ : Finset (Fin (2 * n))} (hU₀ : U₀.card ≤ sW)
    {W : QubitOp n} (hW : W ∈ majoranaSupportedSubmodule n U₀)
    {z : ℂ} (hz_lt : ‖z‖ < 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    opNorm (heisenbergEvol hH z W) ≤
      opNorm W * (1 - ‖z‖ / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
  classical
  intro κ
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  set α : ℝ := (sW : ℝ) / ((r - 1 : ℕ) : ℝ)
  set κ' : ℝ := ‖z‖
  have hκ'0 : 0 ≤ κ' := norm_nonneg z
  set q : ℝ := κ' / κ
  have hα_nn : 0 ≤ α := by positivity
  have hq0 : 0 ≤ q := div_nonneg hκ'0 hκ_pos.le
  have hq1 : q < 1 := (div_lt_one hκ_pos).mpr hz_lt
  have hq_eq : q = 2 * κ' * ((r - 1 : ℕ) : ℝ) * Jsite := by
    dsimp only [q, κ]; field_simp [hr1_pos.ne', hJ.ne']
  have hhas := hasSum_heisenbergEvol_adPow hH z W
  let φ : QubitOp n →L[ℂ] (EuclideanSpace ℂ (QubitIdx n) →L[ℂ] EuclideanSpace ℂ (QubitIdx n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := opToCLM
        map_add' := opToCLM_add
        map_smul' := fun c A ↦ by simp [opToCLM_smul] }
  have hhas_clm := hhas.map φ φ.continuous
  have hterm : ∀ k : ℕ,
      ‖φ (((Complex.I * z) ^ k / (k.factorial : ℂ)) •
        adPowMat (∑ X ∈ E, h X) k W)‖ ≤
      opNorm W * (risingBinomCoeff α k * q ^ k) := by
    intro k
    change opNorm (((Complex.I * z) ^ k / (k.factorial : ℂ)) •
      adPowMat (∑ X ∈ E, h X) k W) ≤ _
    rw [opNorm_smul]
    have hcoeff : ‖(Complex.I * z) ^ k / (k.factorial : ℂ)‖ =
        κ' ^ k / (k.factorial : ℝ) := by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    rw [hcoeff]
    have had_le : opNorm (adPowMat (∑ X ∈ E, h X) k W) ≤
        (2 : ℝ) ^ k * (∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀),
          ∏ j : Fin k, opNorm (h (f j))) * opNorm W := by
      rw [adPowMat_eq_sum_causal_majorana_aux E h hsupp hW k]
      calc opNorm (∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀), iterCommMajorana h f W)
          ≤ ∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀), opNorm (iterCommMajorana h f W) :=
            opNorm_sum_le _ _
        _ ≤ ∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀),
              (2 : ℝ) ^ k * (∏ j : Fin k, opNorm (h (f j))) * opNorm W :=
            Finset.sum_le_sum fun f _ ↦ opNorm_iterCommMajorana_le h W f
        _ = (2 : ℝ) ^ k * (∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀),
              ∏ j : Fin k, opNorm (h (f j))) * opNorm W := by
            rw [Finset.mul_sum, Finset.sum_mul]
    have hfwd := majFwdCausalSum_le (by omega : 1 ≤ r) E hcard
      (fun X ↦ opNorm (h X)) (fun X _ ↦ opNorm_nonneg _) hJ.le hsite U₀ k
    have hprod_le : (∏ j ∈ Finset.range k, ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ))) ≤
        ((r - 1 : ℕ) : ℝ) ^ k * (∏ j ∈ Finset.range k, (α + (j : ℝ))) := by
      calc (∏ j ∈ Finset.range k, ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ)))
          ≤ ∏ j ∈ Finset.range k, ((sW : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
            refine prod_le_prod_nonneg (Finset.range k) _ _ (fun j _ ↦ by positivity) (fun j _ ↦ ?_)
            have hU' : (U₀.card : ℝ) ≤ (sW : ℝ) := by exact_mod_cast hU₀
            linarith
        _ = ∏ j ∈ Finset.range k, (((r - 1 : ℕ) : ℝ) * (α + (j : ℝ))) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [α]; field_simp [hr1_pos.ne']
        _ = ((r - 1 : ℕ) : ℝ) ^ k * (∏ j ∈ Finset.range k, (α + (j : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    calc κ' ^ k / (k.factorial : ℝ) * opNorm (adPowMat (∑ X ∈ E, h X) k W)
        ≤ κ' ^ k / (k.factorial : ℝ) * ((2 : ℝ) ^ k *
            (∑ f ∈ (Fintype.piFinset fun _ : Fin k ↦ E).filter (isMajCausal U₀),
              ∏ j : Fin k, opNorm (h (f j))) * opNorm W) :=
          mul_le_mul_of_nonneg_left had_le (by positivity)
      _ ≤ κ' ^ k / (k.factorial : ℝ) * ((2 : ℝ) ^ k *
            ((∏ j ∈ Finset.range k, ((U₀.card : ℝ) + (j : ℝ) * ((r - 1 : ℕ) : ℝ))) * Jsite ^ k) * opNorm W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfwd (by positivity)) (opNorm_nonneg W)) (by positivity)
      _ ≤ κ' ^ k / (k.factorial : ℝ) * ((2 : ℝ) ^ k *
            ((((r - 1 : ℕ) : ℝ) ^ k * ∏ j ∈ Finset.range k, (α + (j : ℝ))) * Jsite ^ k) * opNorm W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (by positivity))
            (opNorm_nonneg W)) (by positivity)
      _ = opNorm W * (risingBinomCoeff α k * q ^ k) := by
          unfold risingBinomCoeff
          rw [hq_eq, mul_pow, mul_pow, mul_pow]
          field_simp [hfact_pos.ne']
  rcases risingBinom_tsum_le_rpow hα_nn hq0 hq1 with ⟨hsumm, htsum_le⟩
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖φ (((Complex.I * z) ^ k / (k.factorial : ℂ)) •
        adPowMat (∑ X ∈ E, h X) k W)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsumm.mul_left (opNorm W))
  have hle_tsum : ‖φ (heisenbergEvol hH z W)‖ ≤
      ∑' k : ℕ, opNorm W * (risingBinomCoeff α k * q ^ k) := by
    rw [← hhas_clm.tsum_eq]
    exact le_trans (norm_tsum_le_tsum_norm hsumm_norm)
      (Summable.tsum_le_tsum hterm hsumm_norm (hsumm.mul_left (opNorm W)))
  rw [tsum_mul_left] at hle_tsum
  exact le_trans hle_tsum (mul_le_mul_of_nonneg_left htsum_le (opNorm_nonneg W))

/-- **Lemma 2.1(2)–(3) (Concrete Majorana Both-Sign Imaginary-Time Bound at `±i τ / 4`, Eqs. 2.4–2.5)**:
For any `|τ| < 4 κ`, both `heisenbergEvol hH (i τ / 4) W` and `heisenbergEvol hH (-i τ / 4) W`
satisfy `opNorm ≤ opNorm W * (1 - |τ| / (4 κ))^{-sW / (r - 1)}`. -/
theorem lemma_2_1_majorana_imag_time_bound {n r sW : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin (2 * n)))) (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ X, h X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin (2 * n), ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    {U₀ : Finset (Fin (2 * n))} (hU₀ : U₀.card ≤ sW)
    {W : QubitOp n} (hW : W ∈ majoranaSupportedSubmodule n U₀)
    {τ : ℝ} (hτ : |τ| < 4 * (1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    opNorm (heisenbergEvol hH (Complex.I * ((τ / 4 : ℝ) : ℂ)) W) ≤
      opNorm W * (1 - |τ| / (4 * κ)) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) ∧
    opNorm (heisenbergEvol hH (-(Complex.I * ((τ / 4 : ℝ) : ℂ))) W) ≤
      opNorm W * (1 - |τ| / (4 * κ)) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
  intro κ
  have hnorm_p : ‖Complex.I * ((τ / 4 : ℝ) : ℂ)‖ = |τ| / 4 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hnorm_m : ‖-(Complex.I * ((τ / 4 : ℝ) : ℂ))‖ = |τ| / 4 := by
    rw [norm_neg, hnorm_p]
  have hlt : |τ| / 4 < κ := by dsimp only [κ]; linarith
  have hdiv : |τ| / 4 / κ = |τ| / (4 * κ) := by rw [div_div]
  constructor
  · have h1 := lemma_2_1_majorana_exp_bound_complex hr E hcard h hsupp hH hJ hsite hU₀ hW
      (by rwa [hnorm_p])
    dsimp only at h1
    rwa [hnorm_p, hdiv] at h1
  · have h2 := lemma_2_1_majorana_exp_bound_complex hr E hcard h hsupp hH hJ hsite hU₀ hW
      (by rwa [hnorm_m])
    dsimp only at h2
    rwa [hnorm_m, hdiv] at h2

/-! ### 5. Majorana Theorem 1.2(b) End-to-End Family Rate Bound (Discharging `hmom_eq`) -/

/-- **Theorem 1.2(b) — Concrete Majorana Family End-to-End Rate Bound (`EReal`)**:
Discharges the moment identity `hmom_eq` directly from Wightman normalization `hW_norm_W` and
Lanczos convergence `hb_tend` via `thermo_limit_lanczos_moment_eq_spectralMeasure`, mirroring
`theorem_1_2b_concrete_qubit_family_rate_bound`. -/
theorem theorem_1_2b_majorana_family_rate_bound {r sW : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W : ℝ} (hJ : 0 < Jsite) (hβ : 0 < β) (hCW : 0 ≤ C_W)
    (E : (n : ℕ) → Finset (Finset (Fin (2 * n))))
    (hcard : ∀ n, ∀ X ∈ E n, X.card ≤ r)
    (h : (n : ℕ) → Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ n X, h n X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : ∀ n, (∑ X ∈ E n, h n X).IsHermitian)
    (hsite : ∀ n, ∀ x : Fin (2 * n), ∑ X ∈ (E n).filter (fun X ↦ x ∈ X), opNorm (h n X) ≤ Jsite)
    (U₀ : (n : ℕ) → Finset (Fin (2 * n))) (hU₀ : ∀ n, (U₀ n).card ≤ sW)
    (W : (n : ℕ) → QubitOp n) (hWherm : ∀ n, (W n).IsHermitian)
    (hW : ∀ n, W n ∈ majoranaSupportedSubmodule n (U₀ n)) (hW_norm : ∀ n, opNorm (W n) ≤ C_W)
    (hW_norm_W : ∀ n, gibbsWightmanNormSq (concreteGibbsData (hH n) β) (W n) = 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Tendsto
      (fun n ↦ lanczosCoeff (concreteGibbsData (hH n) β) (∑ X ∈ E n, h n X) (W n) k)
      atTop (nhds (b_inf k))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let L : ℝ := 2 * Filter.liminf (fun k : ℕ ↦ b_inf k / (k : ℝ)) atTop
    ((L : EReal) ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have h12a := theorem_1_2a_majorana_family_holoStrip hr hJ hβ.le hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak
  have hκ_half_pos : 0 < κ / 2 := by linarith
  have hκ_half_lt : κ / 2 < κ := by linarith
  have h1sub_half : 0 < 1 - (κ / 2) / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ_half_lt
  set M_half : ℝ := 2 * C_W ^ 2 * (1 - (κ / 2) / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))
  have hM_half_nn : 0 ≤ M_half := mul_nonneg (by positivity) (Real.rpow_nonneg h1sub_half.le _)
  have hunif_half : ∀ n, Integrable (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ / 2) * ω))
      (concreteWightmanSpectralMeasure (hH n) β (W n)) ∧
    ∫ ω : ℝ, Real.cosh ((β / 2 + κ / 2) * ω) ∂(concreteWightmanSpectralMeasure (hH n) β (W n)) ≤ M_half := by
    intro n
    refine ⟨integrable_concreteWightmanSpectralMeasure (hH n) β (W n) _, ?_⟩
    rw [integral_concreteWightmanSpectralMeasure (hH n) β (W n)]
    have hcosh_le : ∀ ω : ℝ, Real.cosh ((β / 2 + κ / 2) * ω) ≤ Real.exp ((β / 2 + κ / 2) * |ω|) := by
      intro ω
      rw [Real.cosh_eq]
      have h1 : (β / 2 + κ / 2) * ω ≤ (β / 2 + κ / 2) * |ω| :=
        mul_le_mul_of_nonneg_left (le_abs_self ω) (by linarith)
      have h2 : -((β / 2 + κ / 2) * ω) ≤ (β / 2 + κ / 2) * |ω| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs ω) (by linarith)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hsum_le : ∑ a : QubitIdx n, ∑ b : QubitIdx n,
        wightmanSpectralWeight (hH n) β (W n) a b *
          Real.cosh ((β / 2 + κ / 2) * ((hH n).eigenvalues a - (hH n).eigenvalues b)) ≤
        ∑ a : QubitIdx n, ∑ b : QubitIdx n,
        wightmanSpectralWeight (hH n) β (W n) a b *
          Real.exp ((β / 2 + κ / 2) * |(hH n).eigenvalues a - (hH n).eigenvalues b|) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hcosh_le _) (wightmanSpectralWeight_nonneg (hH n) β (W n) a b)
    have h52 := theorem_1_2a_concrete_eq52_trace_bound (hH n) (hWherm n) β (κ / 2)
    have h53 := theorem_1_2a_concrete_eq53_opNorm_bound (hH n) β (κ / 2) (W n)
    have h54 := lemma_2_1_majorana_exp_bound hr (E n) (hcard n) (h n) (hsupp n) (hH n)
      hJ (hsite n) (hU₀ n) (hW n) hκ_half_pos.le hκ_half_lt
    dsimp only at h54
    have hsq : (opNorm (W n)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W n), hW_norm n]
    calc ∑ a : QubitIdx n, ∑ b : QubitIdx n,
            wightmanSpectralWeight (hH n) β (W n) a b *
              Real.cosh ((β / 2 + κ / 2) * ((hH n).eigenvalues a - (hH n).eigenvalues b))
        ≤ ∑ a : QubitIdx n, ∑ b : QubitIdx n,
            wightmanSpectralWeight (hH n) β (W n) a b *
              Real.exp ((β / 2 + κ / 2) * |(hH n).eigenvalues a - (hH n).eigenvalues b|) := hsum_le
      _ ≤ 2 * (opNorm (W n) * opNorm (heisenbergEvol (hH n) (-(Complex.I * ((κ / 2 : ℝ) : ℂ))) (W n))) := by
          linarith
      _ ≤ 2 * (opNorm (W n) * (opNorm (W n) * (1 - (κ / 2) / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h54 (opNorm_nonneg _)) (by norm_num)
      _ = 2 * (opNorm (W n)) ^ 2 * (1 - (κ / 2) / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by ring
      _ ≤ M_half := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub_half.le _)
  have hmom_eq : ∀ k : ℕ,
      ((jacobiMat (2 * k + 1) b_inf) ^ (2 * k)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * k) ∂μ := fun k ↦
    thermo_limit_lanczos_moment_eq_spectralMeasure (fun n ↦ ∑ X ∈ E n, h n X) W hH hWherm β hW_norm_W μ
      hweak (by linarith : 0 < β / 2 + κ / 2) hM_half_nn hunif_half b_inf hb_tend k
  have hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ := by
    refine ⟨β / 2 + κ / 2, by linarith, ?_⟩
    have hexp := (h12a.1 (κ / 2) hκ_half_pos.le hκ_half_lt).1
    refine hexp.mono' (by fun_prop : Continuous (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ / 2) * ω))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    have h1 : (β / 2 + κ / 2) * ω ≤ (β / 2 + κ / 2) * |ω| :=
      mul_le_mul_of_nonneg_left (le_abs_self ω) (by linarith)
    have h2 : -((β / 2 + κ / 2) * ω) ≤ (β / 2 + κ / 2) * |ω| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs ω) (by linarith)
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  exact theorem_1_2b_from_holoStripHalfWidth_ereal μ b_inf hβ hκ_pos h12a.2 hr₀ hb_pos hmom_eq

/-! ### 6. Lemma B.1(1) Eigenvalue Simplicity (`Function.Injective hL.eigenvalues`) -/

/-- **Lemma B.1(1) — Simplicity (Injectivity) of All `D` Eigenvalues of `doubleWellTridiag D E_B`**:
Because every off-diagonal entry of `doubleWellTridiag D E_B` is `1 ≠ 0`, any eigenvector vanishing
at coordinate `0` is identically zero; hence all `D` eigenvalues are pairwise distinct. -/
theorem doubleWellTridiag_eigenvalues_injective (D : ℕ) (E_B : ℝ) :
    Function.Injective (doubleWellTridiag_isHermitian D E_B).eigenvalues := by
  intro i j hij
  by_contra hne
  set hL := doubleWellTridiag_isHermitian D E_B
  let U : Matrix (Fin D) (Fin D) ℝ := (hL.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hL.eigenvectorUnitary.2
  have hspec : doubleWellTridiag D E_B = U * Matrix.diagonal hL.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hL.spectral_theorem
  let col : Fin D → (Fin D → ℝ) := fun k r ↦ U r k
  have hcol_eig : ∀ k : Fin D, doubleWellTridiag D E_B *ᵥ col k = hL.eigenvalues k • col k := by
    intro k
    have hmul : doubleWellTridiag D E_B * U = U * Matrix.diagonal hL.eigenvalues := by
      calc doubleWellTridiag D E_B * U
          = (U * Matrix.diagonal hL.eigenvalues * Uᵀ) * U := congrArg (· * U) hspec
        _ = U * Matrix.diagonal hL.eigenvalues * (Uᵀ * U) := Matrix.mul_assoc _ _ _
        _ = U * Matrix.diagonal hL.eigenvalues := by rw [hU_orth, Matrix.mul_one]
    ext r
    have h1 := congr_fun (congr_fun hmul r) k
    rw [Matrix.mul_diagonal] at h1
    simpa [col, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using h1
  have hcol_dot : ∀ k l : Fin D, col k ⬝ᵥ col l = if k = l then 1 else 0 := by
    intro k l
    have h1 := congr_fun (congr_fun hU_orth k) l
    simpa [col, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
  let z0 : Fin D := ⟨0, hD_pos⟩
  have hker : ∀ (μ : ℝ) (w : Fin D → ℝ),
      doubleWellTridiag D E_B *ᵥ w = μ • w → w z0 = 0 → ∀ m : ℕ, (hm : m < D) → w ⟨m, hm⟩ = 0 := by
    intro μ w hw hw0 m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      cases m with
      | zero => exact hw0
      | succ k =>
        have hk : k < D := Nat.lt_of_succ_lt hm
        have hrow := congr_fun hw ⟨k, hk⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
        have hsum_eq : ∑ l : Fin D, doubleWellTridiag D E_B ⟨k, hk⟩ l * w l = w ⟨k + 1, hm⟩ := by
          rw [Finset.sum_eq_single ⟨k + 1, hm⟩]
          · simp [doubleWellTridiag]
          · intro l _ hl_ne
            by_cases hlt : l.val < k + 1
            · have hwl : w l = 0 := by
                have := ih l.val hlt l.isLt
                simpa using this
              rw [hwl, mul_zero]
            · have hgt : k + 1 < l.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
                (fun heq ↦ hl_ne (Fin.ext heq.symm))
              have hzero : doubleWellTridiag D E_B ⟨k, hk⟩ l = 0 := by
                unfold doubleWellTridiag
                simp only [Matrix.of_apply]
                rw [if_neg (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)]
                rw [if_neg (by omega)]
              rw [hzero, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hwk : w ⟨k, hk⟩ = 0 := ih k (Nat.lt_succ_self k) hk
        rw [hsum_eq, hwk, mul_zero] at hrow
        exact hrow
  let w : Fin D → ℝ := col j z0 • col i - col i z0 • col j
  have hw_eig : doubleWellTridiag D E_B *ᵥ w = hL.eigenvalues i • w := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eig i, hcol_eig j, ← hij]
    ext r; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw0 : w z0 = 0 := by dsimp only [w]; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw_all : w = 0 := funext fun r ↦ hker (hL.eigenvalues i) w hw_eig hw0 r.val r.isLt
  have hcj0 : col j z0 = 0 := by
    have hdot : col i ⬝ᵥ w = 0 := by rw [hw_all, dotProduct_zero]
    have hcalc : col i ⬝ᵥ w = col j z0 := by
      dsimp only [w]
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hcol_dot i i, hcol_dot i j,
        if_pos rfl, if_neg hne]
      simp [smul_eq_mul]
    linarith
  have hcolj_zero : col j = 0 :=
    funext fun r ↦ hker (hL.eigenvalues j) (col j) (hcol_eig j) hcj0 r.val r.isLt
  have h1 : col j ⬝ᵥ col j = 1 := by rw [hcol_dot j j, if_pos rfl]
  rw [hcolj_zero, dotProduct_zero] at h1
  norm_num at h1

/-- **Lemma B.1(1) — Complete Spectral Partition + Eigenvalue Simplicity**:
Bundles `lemma_B_1_part1_complete` (`card = 2` below `E_B - 2`, `card = D - 2` in `[E_B - 2, E_B + 2]`)
together with `Function.Injective hL.eigenvalues` (all `D` eigenvalues simple). -/
theorem lemma_B_1_part1_complete_with_simple {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hL := doubleWellTridiag_isHermitian D E_B
    (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧
      hL.eigenvalues k ≤ E_B + 2)).card = D - 2 ∧
    Function.Injective hL.eigenvalues :=
  ⟨(lemma_B_1_part1_complete hD hEB).1, (lemma_B_1_part1_complete hD hEB).2,
    doubleWellTridiag_eigenvalues_injective D E_B⟩

/-! ### 7. Proposition 9.1(1) Combined Complex-Norm OTOC Bound & `b 0`-Free Geometric Mean -/

/-- **Proposition 9.1(1) — Combined Complex-Norm Gaussian-Smeared OTOC Bound**:
For Hermitian `W₀, V : QubitOp N`, combines `prop_9_1_part1_concrete_2d_otoc_smearing` with
`concreteOTOC_gaussianSmearBochner_im_eq_zero` to bound the full complex norm
`‖F_σ(t) - (F_d - ε e^{σ² λ_L²/4} e^{λ_L t})‖`. -/
theorem prop_9_1_part1_concrete_2d_otoc_smearing_complex {N : ℕ} {H : QubitOp N}
    (hH : H.IsHermitian) (β : ℝ) (W₀ V : QubitOp N)
    (hW₀ : W₀.IsHermitian) (hV : V.IsHermitian)
    {σ lamL Δt M_bound C_R F_d ε t : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lamL) (hΔ : σ ^ 2 * (lamL / 2) ≤ Δt)
    (hM : 0 ≤ M_bound) (hCR : 0 ≤ C_R)
    (hF_bdd : ∀ t₁ t₂ : ℝ, |(concreteTwoTimeOTOC hH β W₀ V t₁ t₂).re| ≤ M_bound)
    (hF_win : ∀ s₁ s₂ : ℝ, |s₁| ≤ Δt → |s₂| ≤ Δt →
      |(concreteTwoTimeOTOC hH β W₀ V (t + s₁) (t + s₂)).re -
        (F_d - ε * Real.exp (lamL * (t + (s₁ + s₂) / 2)))| ≤ C_R) :
    ‖concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V (t : ℂ) -
      ((F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t) : ℝ) : ℂ)‖ ≤
      C_R + 2 * (M_bound + |F_d|) * Real.exp (-(Δt ^ 2) / (2 * σ ^ 2)) +
        2 * |ε| * Real.exp (lamL * t) * Real.exp (σ ^ 2 * lamL ^ 2 / 4) *
          Real.exp (-((Δt - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) := by
  have him : (concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V (t : ℂ)).im = 0 :=
    concreteOTOC_gaussianSmearBochner_im_eq_zero hH hW₀ hV hσ β t
  have hre := prop_9_1_part1_concrete_2d_otoc_smearing hH β W₀ V hσ hlam hΔ hM hCR hF_bdd hF_win
  set z : ℂ := concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V (t : ℂ)
  set r : ℝ := F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t)
  have hnorm_eq : ‖z - (r : ℂ)‖ = |z.re - r| := by
    have hz_eq : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact hre

/-- **Proposition 9.1(1) — Normalized Geometric-Mean Bound Without `b 0` Hypothesis**:
Drops the unnecessary `hb0 : 0 ≤ b 0` hypothesis from `prop_9_1_part1_geom_mean_sqrt_n_normalized`,
since `jacobiMat` never accesses `b 0`. -/
theorem prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0 (μ : Measure ℝ) [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ)
    (hnorm_pos : 0 < ((gaussianSmearedMeasure μ σ) Set.univ).toReal)
    (b : ℕ → ℝ) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ((gaussianSmearedMeasure μ σ) Set.univ).toReal⁻¹ *
          ∫ ω : ℝ, ω ^ (2 * n) ∂(gaussianSmearedMeasure μ σ))
    {n : ℕ} (hn : 1 ≤ n) :
    let C' : ℝ := (μ Set.univ).toReal / ((gaussianSmearedMeasure μ σ) Set.univ).toReal
    (∏ k ∈ Finset.range n, b (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤
      (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ) := by
  let b' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else b k
  have hb'0 : 0 ≤ b' 0 := by simp [b']
  have hb'_pos : ∀ h ≥ 1, 0 < b' h := fun h hh ↦ by
    have hne : h ≠ 0 := by omega
    simpa [b', hne] using hb_pos h hh
  have hmom' : ∀ m : ℕ,
      ((jacobiMat (2 * m + 1) b') ^ (2 * m)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ((gaussianSmearedMeasure μ σ) Set.univ).toReal⁻¹ *
          ∫ ω : ℝ, ω ^ (2 * m) ∂(gaussianSmearedMeasure μ σ) := fun m ↦ by
    have hjac : jacobiMat (2 * m + 1) b' = jacobiMat (2 * m + 1) b := by
      ext i j; simp [jacobiMat, b']
    rw [hjac]; exact hmom_eq m
  have hres := prop_9_1_part1_geom_mean_sqrt_n_normalized μ hσ hnorm_pos b' hb'0 hb'_pos hmom' hn
  have hprod : (∏ k ∈ Finset.range n, b' (k + 1)) = ∏ k ∈ Finset.range n, b (k + 1) :=
    Finset.prod_congr rfl fun k _ ↦ by simp [b']
  simpa [hprod] using hres

/-! ### 8. Theorem 1.1(a) Junk-Value-Free `EReal` `Filter.limsup` Rate Bound -/

/-- **Theorem 1.1(a) (`EReal` Companion) — Junk-Value-Free `EReal` `limsup` Rate Bound**:
For ANY `K : ℝ → ℝ` with `0 ≤ K t` and `K t ≤ C * exp(2 α t)` eventually (`C > 0`, `α > 0`),
`Filter.limsup (fun t ↦ ((Real.log (K t) / t : ℝ) : EReal)) Filter.atTop ≤ ((2 * α : ℝ) : EReal)`,
avoiding conditionally-complete-lattice `ℝ` `sInf_of_not_bddBelow` behavior. -/
theorem theorem_1_1a_limsup_rate_bound_nonneg_ereal {C α : ℝ} {K : ℝ → ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hK : ∀ᶠ t : ℝ in Filter.atTop, 0 ≤ K t ∧ K t ≤ C * Real.exp (2 * α * t)) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (K t) / t : ℝ) : EReal)) Filter.atTop ≤
      ((2 * α : ℝ) : EReal) := by
  have hbound : ∀ᶠ t : ℝ in Filter.atTop,
      ((Real.log (K t) / t : ℝ) : EReal) ≤ ((max (Real.log C) 0 / t + 2 * α : ℝ) : EReal) := by
    filter_upwards [hK, Filter.eventually_gt_atTop (0 : ℝ)] with t ⟨hKt_nn, hKt_le⟩ ht_pos
    rw [EReal.coe_le_coe_iff]
    by_cases h0 : K t = 0
    · rw [h0, Real.log_zero, zero_div]
      have : 0 ≤ max (Real.log C) 0 / t := div_nonneg (le_max_right _ _) ht_pos.le
      linarith
    · have hKt_pos : 0 < K t := lt_of_le_of_ne hKt_nn (Ne.symm h0)
      have hlog : Real.log (K t) ≤ max (Real.log C) 0 + 2 * α * t := by
        calc Real.log (K t)
            ≤ Real.log (C * Real.exp (2 * α * t)) := Real.log_le_log hKt_pos hKt_le
          _ = Real.log C + 2 * α * t := by
              rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ max (Real.log C) 0 + 2 * α * t := by linarith [le_max_left (Real.log C) 0]
      calc Real.log (K t) / t
          ≤ (max (Real.log C) 0 + 2 * α * t) / t := div_le_div_of_nonneg_right hlog ht_pos.le
        _ = max (Real.log C) 0 / t + 2 * α := by field_simp [ht_pos.ne']
  have hlim_real : Filter.Tendsto (fun t : ℝ ↦ max (Real.log C) 0 / t + 2 * α) Filter.atTop (nhds (2 * α)) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ max (Real.log C) 0 / t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h0.add_const (2 * α)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ((max (Real.log C) 0 / t + 2 * α : ℝ) : EReal))
      Filter.atTop (nhds ((2 * α : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hlim_real
  rw [← hlim.limsup_eq]
  exact Filter.limsup_le_limsup hbound

end KrylovChaos
