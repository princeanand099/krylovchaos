/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.Cor65LatticeBound
import KrylovChaos.Milestone4Section9AppB
import KrylovChaos.Section9EndToEnd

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
      lintegral_smul_measure, smul_eq_mul]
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
      have hmul : Tendsto (fun ε ↦ (Δt ε - σ ^ 2 * (lamL / 2)) * (Δt ε - σ ^ 2 * (lamL / 2)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        hshift.atTop_mul_atTop hshift
      have hsq' : Tendsto (fun ε ↦ (Δt ε - σ ^ 2 * (lamL / 2)) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [sq] using hmul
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
      _ = (K₁ / (K₁ + 1)) * ((c / 3) * |ε|) := by ring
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
  linarith

end KrylovChaos
