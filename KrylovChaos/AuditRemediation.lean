/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.LatticeAndAsymptoticExtensions

/-!
# Audit Remediation Extensions

Closes the remaining minor statement and packaging gaps identified in the top-to-bottom audit:
1. `prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized_no_b0`: drops the unused `0 ≤ b 0`
   hypothesis from `prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized` (in `EReal`).
2. `prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO`: upgrades Proposition 9.1(1)
   from a fixed `t : ℝ` to an `ε`-dependent scrambling-window time `t : ℝ → ℝ` with error
   `o(ε e^{λ_L t(ε)})`.
3. `theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta`,
   `theorem_1_2b_concrete_qubit_family_rate_bound_nonneg_beta`, and
   `theorem_1_2b_majorana_family_rate_bound_nonneg_beta`: Theorem 1.2(b) for all `β ≥ 0`
   with `EReal`-native `Filter.liminf` and strict bound `< 2π / β` conditioned on `0 < β`.
4. `concreteWightmanNormAtShift_neg_tau`, `theorem_1_2c_concrete_eq_1_15_even_tau`, and
   `theorem_1_2c_general_otoc_strip_tightened`: evenness of `C_{β,V,N}^W(2 i τ)` in `τ`,
   matching manuscript Eq. (1.17) with `+τ` on both `W` and `V`, one-sided/unified
   "(respectively, ...)" boundedness along an arbitrary subsequence `φ`, and `(opNorm V)²`,
   `(opNorm W)²` kept inside `liminf`.
5. `theorem_1_3c_unified_complete`: unifies Eq. (1.24), `sSup` Lyapunov bounds, and the KMS
   rate chain of Theorem 1.3(c) in a single declaration for all `0 ≤ α`.
6. `lemma_8_2_ising_hs_mixture_eq_8_3`: composes the multi-edge Hubbard–Stratonovich mixture
   with `isingPhiMaxExact_le_linear_active` and `siteBernoulli_mean` for Eq. (8.3).
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-- **Proposition 9.1(1) — Normalized-Moment Gaussian `liminf = 0` Without `b 0` Hypothesis (`EReal`)**. -/
theorem prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized_no_b0
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ)
    (hZ : 0 < (μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) Set.univ).toReal)
    (b : ℕ → ℝ) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      let μ_σ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ) :
    Filter.liminf (fun n : ℕ ↦ ((b n / (n : ℝ) : ℝ) : EReal)) Filter.atTop = 0 := by
  let b' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else b k
  have hb'0 : 0 ≤ b' 0 := by simp [b']
  have hb'_pos : ∀ h ≥ 1, 0 < b' h := fun h hh ↦ by
    have hne : h ≠ 0 := by omega
    simpa [b', hne] using hb_pos h hh
  have hmom' : ∀ m : ℕ,
      let μ_σ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
      ((jacobiMat (2 * m + 1) b') ^ (2 * m)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * m) ∂μ_σ := fun m ↦ by
    have hjac : jacobiMat (2 * m + 1) b' = jacobiMat (2 * m + 1) b := by
      ext i j; simp [jacobiMat, b']
    dsimp only
    rw [hjac]
    exact hmom_eq m
  have hres := prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized
    μ hσ hZ b' hb'0 hb'_pos hmom'
  have heq : Filter.liminf (fun n : ℕ ↦ ((b' n / (n : ℝ) : ℝ) : EReal)) Filter.atTop =
      Filter.liminf (fun n : ℕ ↦ ((b n / (n : ℝ) : ℝ) : EReal)) Filter.atTop :=
    Filter.liminf_congr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hne : n ≠ 0 := by omega
      simp [b', hne]⟩)
  rw [← heq]
  exact hres

/-- **Proposition 9.1(1) — Scrambling-Window `ε → 0⁺` `IsLittleO` OTOC Preservation**:
For any `ε`-dependent scrambling-window time `t : ℝ → ℝ`,
`Re F_σ(t(ε)) - (F_d - ε e^{σ² λ_L² / 4} e^{λ_L t(ε)}) = o(ε e^{λ_L t(ε)})` as `ε → 0⁺`. -/
theorem prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO
    {β σ lamL F_d M_bound : ℝ} (hσ : 0 < σ) (hlam : 0 < lamL) (hM : 0 ≤ M_bound)
    (N : ℝ → ℕ) (H W₀ V : (ε : ℝ) → QubitOp (N ε))
    (hH : ∀ ε, (H ε).IsHermitian)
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
      (fun ε ↦ (concreteOTOC (hH ε) β (gaussianSmearBochner (hH ε) σ (W₀ ε)) (V ε) ((t ε : ℝ) : ℂ)).re -
        (F_d - ε * Real.exp (σ ^ 2 * lamL ^ 2 / 4) * Real.exp (lamL * t ε)))
      (fun ε ↦ ε * Real.exp (lamL * t ε)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K₁ : ℝ := 2 * (M_bound + |F_d|)
  set K₂ : ℝ := 2 * Real.exp (σ ^ 2 * lamL ^ 2 / 4)
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have h1 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ‖C_R ε‖ ≤ (c / 3) * ‖ε * Real.exp (lamL * t ε)‖ :=
    (Asymptotics.isLittleO_iff.mp hCR_o) (by linarith)
  have h2 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ‖Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2))‖ ≤
        (c / (3 * (K₁ + 1))) * ‖ε * Real.exp (lamL * t ε)‖ :=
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
  have hexp_pos : 0 < Real.exp (lamL * t ε) := Real.exp_pos _
  have hnorm_scale : ‖ε * Real.exp (lamL * t ε)‖ = |ε| * Real.exp (lamL * t ε) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hexp_pos]
  rw [Real.norm_eq_abs, hnorm_scale]
  rw [Real.norm_eq_abs, abs_of_nonneg hCR0, hnorm_scale] at h1ε
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hnorm_scale] at h2ε
  have ht2 : K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) ≤
      (c / 3) * (|ε| * Real.exp (lamL * t ε)) := by
    calc K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2))
        ≤ K₁ * ((c / (3 * (K₁ + 1))) * (|ε| * Real.exp (lamL * t ε))) :=
          mul_le_mul_of_nonneg_left h2ε hK₁_nn
      _ = (K₁ / (K₁ + 1)) * ((c / 3) * (|ε| * Real.exp (lamL * t ε))) := by
          rw [div_mul_eq_div_div]; ring
      _ ≤ 1 * ((c / 3) * (|ε| * Real.exp (lamL * t ε))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = (c / 3) * (|ε| * Real.exp (lamL * t ε)) := one_mul _
  have ht3 : K₂ * (|ε| * Real.exp (lamL * t ε)) *
      Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) ≤
      (c / 3) * (|ε| * Real.exp (lamL * t ε)) := by
    calc K₂ * (|ε| * Real.exp (lamL * t ε)) *
          Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2))
        ≤ K₂ * (|ε| * Real.exp (lamL * t ε)) * (c / (3 * K₂)) :=
          mul_le_mul_of_nonneg_left h3ε (by positivity)
      _ = (c / 3) * (|ε| * Real.exp (lamL * t ε)) := by field_simp [hK₂_pos.ne']
  have hrew3 : 2 * |ε| * Real.exp (lamL * t ε) * Real.exp (σ ^ 2 * lamL ^ 2 / 4) *
      Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) =
      K₂ * (|ε| * Real.exp (lamL * t ε)) *
        Real.exp (-((Δt ε - σ ^ 2 * (lamL / 2)) ^ 2) / (2 * σ ^ 2)) := by
    dsimp only [K₂]; ring
  have hrew2 : 2 * (M_bound + |F_d|) * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) =
      K₁ * Real.exp (-(Δt ε ^ 2) / (2 * σ ^ 2)) := rfl
  linarith

/-- **Theorem 1.2(b) (`β ≥ 0` Companion) — Unconditional `EReal` Holomorphic Strip Chain**. -/
theorem theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta (μ : Measure ℝ) (b : ℕ → ℝ)
    {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ)
    (hrW_lb : ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ) :
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro L
  have hβκ_pos : 0 < β / 2 + κ := by linarith
  have hstep_R : ∀ R : ℝ, 0 < R → (R : EReal) < holoStripHalfWidth μ →
      L ≤ ((Real.pi / R : ℝ) : EReal) := by
    intro R hR_pos hR_lt
    unfold holoStripHalfWidth at hR_lt
    rcases lt_sSup_iff.mp hR_lt with ⟨r', ⟨R', rfl, hR'_pos, F, hF_holo, hF_real⟩, hR_lt_R'⟩
    have hR_lt_R'_real : R < R' := EReal.coe_lt_coe_iff.mp hR_lt_R'
    have hbd := theorem_1_2b_from_holoStripHalfWidth_unconditional μ b hR'_pos hr₀ F hF_holo hF_real
      hb_pos hmom_eq
    have hdiv_le : Real.pi / R' ≤ Real.pi / R :=
      div_le_div_of_nonneg_left Real.pi_pos.le hR_pos hR_lt_R'_real.le
    exact le_trans hbd (EReal.coe_le_coe_iff.mpr hdiv_le)
  have hstrict_imp : 0 < β →
      ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal) := fun hβ_pos ↦
    EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_left (by positivity) hβ_pos (by linarith))
  cases hval : holoStripHalfWidth μ using EReal.rec with
  | bot =>
    rw [hval] at hrW_lb
    exact absurd (lt_of_lt_of_le (EReal.bot_lt_coe (β / 2 + κ)) hrW_lb) (lt_irrefl _)
  | top =>
    have hL_le_0 : L ≤ (0 : EReal) := by
      have hfn : Tendsto (fun m : ℕ ↦ ((Real.pi / ((m : ℝ) + 1) : ℝ) : EReal))
          atTop (nhds ((0 : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      refine ge_of_tendsto hfn ?_
      filter_upwards with m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact hstep_R ((m : ℝ) + 1) hm_pos (by rw [hval]; exact EReal.coe_lt_top _)
    refine ⟨?_, ?_, hstrict_imp⟩
    · simp only [piDivEReal, ↓reduceIte]
      exact hL_le_0
    · simp only [piDivEReal, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr (by positivity)
  | coe rW =>
    rw [hval] at hrW_lb
    have hrW_ge : β / 2 + κ ≤ rW := EReal.coe_le_coe_iff.mp hrW_lb
    have hrW_pos : 0 < rW := by linarith
    have hL_le_rW : L ≤ ((Real.pi / rW : ℝ) : EReal) := by
      let seq : ℕ → ℝ := fun m ↦ rW - rW / ((m : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (nhds rW) := by
        have hdiv : Tendsto (fun m : ℕ ↦ rW / ((m : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub hdiv
      have hfn_tend : Tendsto (fun m : ℕ ↦ ((Real.pi / seq m : ℝ) : EReal))
          atTop (nhds ((Real.pi / rW : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr ((continuousAt_const.div continuousAt_id hrW_pos.ne').tendsto.comp hseq_tend)
      refine ge_of_tendsto hfn_tend ?_
      filter_upwards with m
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hseq_pos : 0 < seq m := by
        dsimp only [seq]
        have h1 : rW / ((m : ℝ) + 2) ≤ rW / 2 :=
          div_le_div_of_nonneg_left hrW_pos.le (by norm_num) hm2
        linarith
      have hseq_lt : seq m < rW := by
        dsimp only [seq]; linarith [div_pos hrW_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2)]
      exact hstep_R (seq m) hseq_pos (by rw [hval]; exact EReal.coe_lt_coe_iff.mpr hseq_lt)
    have hmid : Real.pi / rW ≤ 2 * Real.pi / (β + 2 * κ) := by
      have heq : Real.pi / (β / 2 + κ) = 2 * Real.pi / (β + 2 * κ) := by
        field_simp [hβκ_pos.ne', (show β + 2 * κ ≠ 0 by linarith)]
      rw [← heq]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hβκ_pos hrW_ge
    refine ⟨?_, ?_, hstrict_imp⟩
    · simp only [piDivEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.toReal_coe, ↓reduceIte]
      exact hL_le_rW
    · simp only [piDivEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.toReal_coe, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr hmid

/-- **Theorem 1.2(b) (`β ≥ 0` Companion) — Concrete Qubit Family End-to-End Rate Bound (`EReal`)**. -/
theorem theorem_1_2b_concrete_qubit_family_rate_bound_nonneg_beta {r sW : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W : ℝ} (hJ : 0 < Jsite) (hβ : 0 ≤ β) (hCW : 0 ≤ C_W)
    (E : (N : ℕ) → Finset (Finset (Fin N)))
    (hcard : ∀ N, ∀ X ∈ E N, X.card ≤ r)
    (h : (N : ℕ) → Finset (Fin N) → QubitOp N)
    (hsupp : ∀ N X, h N X ∈ supportedOn X)
    (hH : ∀ N, (∑ X ∈ E N, h N X).IsHermitian)
    (hsite : ∀ N, ∀ x : Fin N, ∑ X ∈ (E N).filter (fun X ↦ x ∈ X), opNorm (h N X) ≤ Jsite)
    (U₀ : (N : ℕ) → Finset (Fin N)) (hU₀ : ∀ N, (U₀ N).card ≤ sW)
    (W : (N : ℕ) → QubitOp N) (hWherm : ∀ N, (W N).IsHermitian)
    (hW : ∀ N, W N ∈ supportedOn (U₀ N)) (hW_norm : ∀ N, opNorm (W N) ≤ C_W)
    (hW_norm_W : ∀ N, gibbsWightmanNormSq (concreteGibbsData (hH N) β) (W N) = 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Tendsto
      (fun N ↦ lanczosCoeff (concreteGibbsData (hH N) β) (∑ X ∈ E N, h N X) (W N) k)
      atTop (nhds (b_inf k))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b_inf k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have h12a := theorem_1_2a_concrete_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak
  have hκ_half_pos : 0 < κ / 2 := by linarith
  have hκ_half_lt : κ / 2 < κ := by linarith
  have h1sub_half : 0 < 1 - (κ / 2) / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ_half_lt
  set M_half : ℝ := 2 * C_W ^ 2 * (1 - (κ / 2) / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))
  have hM_half_nn : 0 ≤ M_half := mul_nonneg (by positivity) (Real.rpow_nonneg h1sub_half.le _)
  have hunif_half : ∀ N, Integrable (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ / 2) * ω))
      (concreteWightmanSpectralMeasure (hH N) β (W N)) ∧
    ∫ ω : ℝ, Real.cosh ((β / 2 + κ / 2) * ω) ∂(concreteWightmanSpectralMeasure (hH N) β (W N)) ≤ M_half := by
    intro N
    have hN := theorem_1_2a_concrete_spectralMeasure_cosh_bound hr (E N) (hcard N) (h N)
      (hsupp N) (hH N) hJ (hsite N) (hU₀ N) (hWherm N) (hW N) hβ hκ_half_pos.le hκ_half_lt
    refine ⟨hN.1, le_trans hN.2 ?_⟩
    dsimp only [M_half]
    have hsq : (opNorm (W N)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W N), hW_norm N]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub_half.le _)
  have hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b_inf) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ := fun n ↦
    thermo_limit_lanczos_moment_eq_spectralMeasure (fun N ↦ ∑ X ∈ E N, h N X) W hH hWherm β hW_norm_W μ
      hweak (by linarith : 0 < β / 2 + κ / 2) hM_half_nn hunif_half b_inf hb_tend n
  have hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ :=
    ⟨β / 2 + κ / 2, by linarith, (h12a.1 (κ / 2) hκ_half_pos.le hκ_half_lt).1⟩
  exact theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta μ b_inf hβ hκ_pos h12a.2 hr₀ hb_pos hmom_eq

/-- **Theorem 1.2(b) (`β ≥ 0` Companion) — Concrete Majorana Family End-to-End Rate Bound (`EReal`)**. -/
theorem theorem_1_2b_majorana_family_rate_bound_nonneg_beta {r sW : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W : ℝ} (hJ : 0 < Jsite) (hβ : 0 ≤ β) (hCW : 0 ≤ C_W)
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
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b_inf k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have h12a := theorem_1_2a_majorana_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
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
  exact theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta μ b_inf hβ hκ_pos h12a.2 hr₀ hb_pos hmom_eq

/-- Evenness of `concreteWightmanNormAtShift` in `τ` for Hermitian `W`. -/
theorem concreteWightmanNormAtShift_neg_tau {N : ℕ} {H W : QubitOp N}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (β τ : ℝ) :
    concreteWightmanNormAtShift hH β W (-τ) 0 = concreteWightmanNormAtShift hH β W τ 0 := by
  rw [concreteWightmanNormAtShift_eq_spectralMeasure hH hW β (-τ),
    concreteWightmanNormAtShift_eq_spectralMeasure hH hW β τ,
    integral_concreteWightmanSpectralMeasure, integral_concreteWightmanSpectralMeasure]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsymm : wightmanSpectralWeight hH β W b a = wightmanSpectralWeight hH β W a b := by
    unfold wightmanSpectralWeight
    dsimp only
    set U : QubitOp N := (hH.eigenvectorUnitary : QubitOp N)
    have hBh : (Uᴴ * W * U)ᴴ = Uᴴ * W * U := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hW.eq, Matrix.mul_assoc]
    have hentry : (Uᴴ * W * U) b a = star ((Uᴴ * W * U) a b) := by
      have := congr_fun (congr_fun hBh b) a
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hentry, norm_star, add_comm (hH.eigenvalues b) (hH.eigenvalues a)]
  have hexp : -2 * -τ * (hH.eigenvalues b - hH.eigenvalues a) =
      -2 * τ * (hH.eigenvalues a - hH.eigenvalues b) := by ring
  rw [hsymm, hexp]

/-- **Theorem 1.2(c) — Exact Three-Way OTOC Dominance with Even `+τ` on Both `W` and `V` (Eq. 1.15)**. -/
theorem theorem_1_2c_concrete_eq_1_15_even_tau {N : ℕ} {H W V : QubitOp N}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (hV : V.IsHermitian) (β t τ : ℝ) :
    let z : ℂ := (t : ℂ) + Complex.I * (τ : ℂ)
    ‖concreteOTOC hH β W V z‖ ≤
      min ((opNorm V) ^ 2 * concreteWightmanNormAtShift hH β W τ 0)
        (min ((opNorm W) ^ 2 * concreteWightmanNormAtShift hH β V τ 0)
          (concreteTimeOrderedT hH β W V t τ)) := by
  have h := theorem_1_2c_concrete_eq_1_17 hH hW hV β t τ
  rw [concreteWightmanNormAtShift_neg_tau hH hV β τ] at h
  exact h

/-- **Theorem 1.2(c) — Tightened General Strip `S_OTOC = (1/2) max(r_W, r_V)`**:
Tightens `theorem_1_2c_general_otoc_strip_complete` in three respects matching manuscript Theorem 1.2(c):
1. Accepts the "(respectively, ...)" disjunction `hshift_unif` (requiring uniform boundedness of
   either `C_W(2iτ)` or `C_V(2iτ)` on each compact sub-strip `|τ| ≤ R < S_OTOC`, rather than both).
2. Works along any strictly increasing subsequence `φ : ℕ → ℕ` (matching "along the same subsequence").
3. Keeps `(opNorm (V (φ k)))²` and `(opNorm (W (φ k)))²` inside `liminf`, and normalizes `(-τ)` on
   `V` to `+τ` via `concreteWightmanNormAtShift_neg_tau`. -/
theorem theorem_1_2c_general_otoc_strip_tightened {r sW sV : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W C_V : ℝ} (hJ : 0 < Jsite) (hβ : 0 ≤ β) (hCW : 0 ≤ C_W) (hCV : 0 ≤ C_V)
    (E : (N : ℕ) → Finset (Finset (Fin N)))
    (hcard : ∀ N, ∀ X ∈ E N, X.card ≤ r)
    (h : (N : ℕ) → Finset (Fin N) → QubitOp N)
    (hsupp : ∀ N X, h N X ∈ supportedOn X)
    (hH : ∀ N, (∑ X ∈ E N, h N X).IsHermitian)
    (hsite : ∀ N, ∀ x : Fin N, ∑ X ∈ (E N).filter (fun X ↦ x ∈ X), opNorm (h N X) ≤ Jsite)
    (U_W U_V : (N : ℕ) → Finset (Fin N))
    (hUW : ∀ N, (U_W N).card ≤ sW) (hUV : ∀ N, (U_V N).card ≤ sV)
    (W V : (N : ℕ) → QubitOp N)
    (hWherm : ∀ N, (W N).IsHermitian) (hVherm : ∀ N, (V N).IsHermitian)
    (hW : ∀ N, W N ∈ supportedOn (U_W N)) (hV : ∀ N, V N ∈ supportedOn (U_V N))
    (hW_norm : ∀ N, opNorm (W N) ≤ C_W) (hV_norm : ∀ N, opNorm (V N) ≤ C_V)
    (μ_W μ_V : Measure ℝ) [IsFiniteMeasure μ_W] [IsFiniteMeasure μ_V]
    (hweakW : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        atTop (nhds (∫ ω, f ω ∂μ_W)))
    (hweakV : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (V N)))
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
    (theorem_1_2a_concrete_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
      U_W hUW W hWherm hW hW_norm μ_W hweakW).2
  have hSW_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ halfEReal rW := by
    have h1 := halfEReal_mono hrW_ge
    rw [halfEReal_coe] at h1
    convert h1 using 2; ring
  have hS_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC := by
    dsimp only [S_OTOC]; rw [halfEReal_max]; exact le_trans hSW_ge (le_max_left _ _)
  have hS_pos : (0 : EReal) < S_OTOC :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) hS_ge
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
        have h3 := le_trans (theorem_1_2c_concrete_eq_1_15_even_tau
          (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β z.re z.im) (min_le_left _ _)
        have hVsq : (opNorm (V (φ k))) ^ 2 ≤ C_V ^ 2 := by
          nlinarith [opNorm_nonneg (V (φ k)), hV_norm (φ k)]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
          (mul_le_mul_of_nonneg_left (hB k z.im hzim.le) (sq_nonneg C_V)))
      · refine ⟨C_W ^ 2 * B, fun k z hz ↦ ?_⟩
        have hzim : |z.im| < R := hKsub hz
        have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
        rw [hdecomp]
        have h3 := le_trans (theorem_1_2c_concrete_eq_1_15_even_tau
          (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β z.re z.im)
          (le_trans (min_le_right _ _) (min_le_left _ _))
        have hWsq : (opNorm (W (φ k))) ^ 2 ≤ C_W ^ 2 := by
          nlinarith [opNorm_nonneg (W (φ k)), hW_norm (φ k)]
        exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hWsq (gibbsWightmanNormSq_nonneg _ _))
          (mul_le_mul_of_nonneg_left (hB k z.im hzim.le) (sq_nonneg C_W)))
    rcases vitali_montel_strip_extension hR_pos
        (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F_real
        (fun k ↦ (differentiable_concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k))).differentiableOn)
        hcomp hreal_lim with ⟨F_R, hFR_holo, hFR_unif, _⟩
    have hFeq : Set.EqOn F F_R {z : ℂ | |z.im| < R} :=
      fun z hz ↦ (hFR_unif.tendsto_at hz).limUnder_eq
    exact ⟨hFR_holo.congr hFeq, hFR_unif.congr_right hFeq.symm⟩
  have hlu : TendstoLocallyUniformlyOn
      (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F atTop (stripEReal S_OTOC) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_stripEReal S_OTOC)]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · have hcont_im : ContinuousOn (fun z : ℂ ↦ |z.im|) K :=
        (continuous_abs.comp Complex.continuous_im).continuousOn
      rcases hK_comp.exists_isMaxOn hKne hcont_im with ⟨z₀, hz₀_K, hz₀_max⟩
      have hz₀_lt : ((|z₀.im| : ℝ) : EReal) < S_OTOC := hK_sub hz₀_K
      rcases EReal.exists_between_coe_real hz₀_lt with ⟨R, hR_gt, hR_lt⟩
      have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) (EReal.coe_lt_coe_iff.mp hR_gt)
      have hK_R : K ⊆ {z : ℂ | |z.im| < R} := fun z hz ↦
        lt_of_le_of_lt (hz₀_max hz) (EReal.coe_lt_coe_iff.mp hR_gt)
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)).mp
        (hsub R hR_pos hR_lt).2 K hK_R hK_comp
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact tendstoUniformlyOn_empty
  have hholo : DifferentiableOn ℂ F (stripEReal S_OTOC) := by
    intro z hz
    rcases EReal.exists_between_coe_real hz with ⟨R, hR_gt, hR_lt⟩
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) (EReal.coe_lt_coe_iff.mp hR_gt)
    have hzR : z ∈ {w : ℂ | |w.im| < R} := EReal.coe_lt_coe_iff.mp hR_gt
    have hopenR : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact (((hsub R hR_pos hR_lt).1 z hzR).differentiableAt (hopenR.mem_nhds hzR)).differentiableWithinAt
  have hreal : ∀ t : ℝ, F (t : ℂ) = F_real t := fun t ↦ (hreal_lim t).limUnder_eq
  refine ⟨hS_ge, hholo, hreal, hlu, fun t τ hτ ↦ ?_⟩
  have hz_mem : ((t : ℂ) + Complex.I * (τ : ℂ)) ∈ stripEReal S_OTOC := by
    simpa [stripEReal] using hτ
  have hpt : Tendsto (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) ((t : ℂ) + Complex.I * (τ : ℂ)))
      atTop (nhds (F ((t : ℂ) + Complex.I * (τ : ℂ)))) :=
    hlu.tendsto_at hz_mem
  have hnorm_ereal : Tendsto
      (fun k ↦ ((‖concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal))
      atTop (nhds ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hpt.norm
  have hlim_eq : ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) =
      Filter.liminf (fun k ↦ ((‖concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) atTop :=
    hnorm_ereal.liminf_eq.symm
  rw [hlim_eq]
  refine le_min ?_ (le_min ?_ ?_)
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact le_trans (theorem_1_2c_concrete_eq_1_15_even_tau (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ)
      (min_le_left _ _)
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact le_trans (theorem_1_2c_concrete_eq_1_15_even_tau (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ)
      (le_trans (min_le_right _ _) (min_le_left _ _))
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact le_trans (theorem_1_2c_concrete_eq_1_15_even_tau (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ)
      (le_trans (min_le_right _ _) (min_le_right _ _))

/-- **Theorem 1.3(c) — Unified Complete High-Temperature Chaos Bound (Eqs. 1.24–1.25 + `sSup`)**:
Holds for all `0 ≤ α` (including the `α = 0` sublinear/bounded-Lanczos edge case).
The hypotheses `hweak` and `hb_tend` formalize the manuscript's thermodynamic-limit Wightman
spectral measure `μ` and thermodynamic-limit Lanczos sequence `b_inf`. -/
theorem theorem_1_3c_unified_complete {r s₀ : ℕ} (hr : 2 ≤ r)
    {Jsite β α γ C_O : ℝ}
    (hJ : 0 < Jsite) (hβ0 : 0 ≤ β) (hβ : β ≤ highTempBetaWC r Jsite)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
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
    (∀ N ≥ 1, ∀ t : ℝ,
      let K := ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) t + (s₀ : ℝ)
      let C₂ := bgDecouplingC2 r s₀ C_O
      mssThermalSize (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (t : ℂ) (O N)) ≤
        216 * K + 24 * Real.sqrt (3 * (1 + C₂)) * Real.sqrt ((N : ℝ) * K) + C₂ * Real.sqrt (N : ℝ)) ∧
    wightmanLyapunovSup hH β O ≤ 2 * α ∧
    mssLyapunovSup hH β O ≤ 2 * α ∧
    2 * α ≤ 2 * Real.pi / (β + 2 * κ) ∧
    (0 < β → 2 * α < 2 * Real.pi / β) := by
  intro κ
  have hCO_ge1 : 1 ≤ C_O :=
    one_le_C_O_of_wightmanNormSq_eq_one (hH 1) β (hO_norm 1) (hO_op 1)
  have h124 : ∀ N ≥ 1, ∀ t : ℝ,
      let K := ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) t + (s₀ : ℝ)
      let C₂ := bgDecouplingC2 r s₀ C_O
      mssThermalSize (concreteGibbsData (hH N) β) (heisenbergEvol (hH N) (t : ℂ) (O N)) ≤
        216 * K + 24 * Real.sqrt (3 * (1 + C₂)) * Real.sqrt ((N : ℝ) * K) + C₂ * Real.sqrt (N : ℝ) :=
    fun N hN t ↦
      (theorem_1_3c_eq_1_24_concrete hN hr (E N) (hE_ne N) (hE_card N) (h N) (hh_supp N)
        (hH N) hJ (hH_site N) hβ0 hβ (hU₀ N) (hO N) (hO_supp N) (hO_norm N) hCO_ge1 (hO_op N) t).1
  rcases hα.lt_or_eq with hα_pos | rfl
  · have hsSup := theorem_1_3c_sSup_lyapunov_bound hr hJ hβ0 hβ hα_pos hγ E hE_ne hE_card h hh_supp
      hH hH_site U₀ hU₀ O hO hO_supp hO_norm hO_op hb_lin μ hweak b_inf hb_pos hb_tend hb_lim
    exact ⟨h124, hsSup.1, hsSup.2.1, hsSup.2.2.1, hsSup.2.2.2⟩
  · have hκ_pos : 0 < κ := by
      dsimp only [κ]
      have : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      positivity
    have hC2_nn : 0 ≤ bgDecouplingC2 r s₀ C_O := by
      unfold bgDecouplingC2
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (s₀ + 1) := one_le_pow₀ (by norm_num)
      have hlog : 0 ≤ Real.log (C_O * (2 : ℝ) ^ (s₀ + 1)) := Real.log_nonneg (by nlinarith)
      positivity
    have hW_zero : wightmanLyapunovSup hH β O ≤ 2 * 0 := by
      rw [mul_zero]
      apply Real.sSup_le _ le_rfl
      rintro lam ⟨hlam, hH1_W⟩
      set α' : ℝ := lam / 4
      have hα' : 0 < α' := by dsimp only [α']; linarith
      set C_K : ℝ := Real.exp ((1 / 2 + γ / α') * 1) / (4 * Real.exp 1 * Real.tanh (1 / 4))
      have hCK_pos : 0 < C_K := by
        dsimp only [C_K]
        have htanh : 0 < Real.tanh (1 / 4) := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
          apply div_pos _ (Real.cosh_pos _)
          linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 4 : ℝ) < 1 / 4)]
        positivity
      have hle : lam ≤ 2 * α' := by
        refine theorem_1_3c_mss_lyapunov_bound hα' hlam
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
        have hb_lin' : ∀ n, 1 ≤ n → n ≤ 4 ^ N - 1 →
            lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) n ≤ α' * (n : ℝ) + γ :=
          fun n hn1 hn2 ↦ le_trans (hb_lin N n hn1 hn2) (by
            have : (0 : ℝ) ≤ α' * (n : ℝ) := by positivity
            linarith)
        have hK := theorem_1_1a_concrete_qubit_complexity (hH N) (hO N) β (hO_norm N) hα' hγ one_pos
          hb_lin' tN htN_nn
        have hexp_eq : Real.exp (2 * α' * tN) = (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
          dsimp only [tN]
          rw [show 2 * α' * ((1 - ε) / lam * Real.log (N : ℝ)) =
                Real.log (N : ℝ) * ((2 * α' / lam) * (1 - ε)) by ring,
            ← Real.rpow_def_of_pos hN_pos]
        rw [hexp_eq] at hK
        have h1_le_sqrtN : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hs0_le : 54 * (s₀ : ℝ) ≤ 54 * (s₀ : ℝ) * Real.sqrt (N : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) s₀]
        have hK_mul : ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN ≤
            ((r - 1 : ℕ) : ℝ) * C_K * (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
          have := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) (r - 1))
          linarith
        linarith
      dsimp only [α'] at hle; linarith
    have hMSS_zero : mssLyapunovSup hH β O ≤ 2 * 0 := by
      rw [mul_zero]
      apply Real.sSup_le _ le_rfl
      rintro lam ⟨hlam, hH1_MSS⟩
      set α' : ℝ := lam / 4
      have hα' : 0 < α' := by dsimp only [α']; linarith
      set C_K : ℝ := Real.exp ((1 / 2 + γ / α') * 1) / (4 * Real.exp 1 * Real.tanh (1 / 4))
      have hCK_pos : 0 < C_K := by
        dsimp only [C_K]
        have htanh : 0 < Real.tanh (1 / 4) := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
          apply div_pos _ (Real.cosh_pos _)
          linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 4 : ℝ) < 1 / 4)]
        positivity
      set K0 : ℝ := ((r - 1 : ℕ) : ℝ) * C_K + (s₀ : ℝ)
      have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
      have hle : lam ≤ 2 * α' := by
        refine theorem_1_3c_mss_lyapunov_bound hα' hlam
          (show 0 ≤ 216 * K0 by positivity)
          (show 0 ≤ 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) * Real.sqrt K0 by positivity)
          hC2_nn ?_
        intro ε₀ hε₀
        rcases hH1_MSS (min ε₀ (1 / 2)) (lt_min hε₀ (by norm_num)) with
          ⟨ε, ⟨hε_pos, hε_lt⟩, c, hc_pos, N₁, hN₁⟩
        refine ⟨ε, ⟨hε_pos, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩, c, hc_pos, max N₁ 2, ?_⟩
        intro N hN
        have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
        have hNge1 : 1 ≤ N := by omega
        have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
        set tN : ℝ := ((1 - ε) / lam) * Real.log (N : ℝ)
        have htN_nn : 0 ≤ tN := by
          dsimp only [tN]
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
          have : 0 < 1 - ε := by linarith
          positivity
        have hlow := hN₁ N hN1
        dsimp only at hlow
        have h124_N := h124 N hNge1 tN
        dsimp only at h124_N
        have hb_lin' : ∀ n, 1 ≤ n → n ≤ 4 ^ N - 1 →
            lanczosCoeff (concreteGibbsData (hH N) β) (∑ Z ∈ E N, h N Z) (O N) n ≤ α' * (n : ℝ) + γ :=
          fun n hn1 hn2 ↦ le_trans (hb_lin N n hn1 hn2) (by
            have : (0 : ℝ) ≤ α' * (n : ℝ) := by positivity
            linarith)
        have hK := theorem_1_1a_concrete_qubit_complexity (hH N) (hO N) β (hO_norm N) hα' hγ one_pos
          hb_lin' tN htN_nn
        have hexp_eq : Real.exp (2 * α' * tN) = (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
          dsimp only [tN]
          rw [show 2 * α' * ((1 - ε) / lam * Real.log (N : ℝ)) =
                Real.log (N : ℝ) * ((2 * α' / lam) * (1 - ε)) by ring,
            ← Real.rpow_def_of_pos hN_pos]
        rw [hexp_eq] at hK
        have h1_le_pow : (1 : ℝ) ≤ (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
          have h1ε : 0 < 1 - ε := by linarith
          exact Real.one_le_rpow (by linarith) (by positivity)
        have hK_le : ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ) ≤
            K0 * (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
          dsimp only [K0]
          have hK_mul := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) (r - 1))
          have hs0_mul : (s₀ : ℝ) ≤ (s₀ : ℝ) * (N : ℝ) ^ ((2 * α' / lam) * (1 - ε)) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) s₀]
          linarith
        have hsqrt_le : Real.sqrt ((N : ℝ) * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ))) ≤
            Real.sqrt K0 * Real.sqrt ((N : ℝ) * (N : ℝ) ^ ((2 * α' / lam) * (1 - ε))) := by
          rw [← Real.sqrt_mul hK0_nn]
          refine Real.sqrt_le_sqrt ?_
          have := mul_le_mul_of_nonneg_left hK_le hN_pos.le
          linarith
        have hmid_le : 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) *
            Real.sqrt ((N : ℝ) * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) tN + (s₀ : ℝ))) ≤
            24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)) * Real.sqrt K0 *
              Real.sqrt ((N : ℝ) * (N : ℝ) ^ ((2 * α' / lam) * (1 - ε))) := by
          have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 24 * Real.sqrt (3 * (1 + bgDecouplingC2 r s₀ C_O)))
          linarith
        linarith
      dsimp only [α'] at hle; linarith
    refine ⟨h124, hW_zero, hMSS_zero, ?_, fun hβ_pos ↦ ?_⟩
    · rw [mul_zero]; positivity
    · rw [mul_zero]; positivity

private lemma abs_tanh_le_tanh_of_abs_le {x M : ℝ} (h : |x| ≤ M) :
    |Real.tanh x| ≤ Real.tanh M := by
  have hmono : ∀ a b : ℝ, a ≤ b → Real.tanh a ≤ Real.tanh b := by
    intro a b hab
    have hform : ∀ u : ℝ, Real.tanh u = 1 - 2 / (Real.exp (2 * u) + 1) := fun u ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos1 : (0 : ℝ) < Real.exp u + Real.exp (-u) := add_pos (Real.exp_pos _) (Real.exp_pos _)
      have hpos2 : (0 : ℝ) < Real.exp (2 * u) + 1 := by positivity
      have hexp2 : Real.exp (u * 2) = Real.exp u * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      field_simp [hpos1.ne', hpos2.ne', (Real.exp_pos u).ne']
      rw [hexp2, hinv]
      field_simp [(Real.exp_pos u).ne']
      ring
    rw [hform a, hform b]
    have he : Real.exp (2 * a) + 1 ≤ Real.exp (2 * b) + 1 := by
      linarith [Real.exp_le_exp.mpr (by linarith : 2 * a ≤ 2 * b)]
    have hdiv : 2 / (Real.exp (2 * b) + 1) ≤ 2 / (Real.exp (2 * a) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) he
    linarith
  have hneg : Real.tanh (-x) = -Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
      neg_div]
  rw [abs_le] at h ⊢
  constructor
  · have h1 : Real.tanh (-x) ≤ Real.tanh M := hmono (-x) M (by linarith)
    rw [hneg] at h1; linarith
  · exact hmono x M h.2

/-- **Lemma 8.2 — Complete Discrete Hubbard–Stratonovich Mixture with Magnetization Bound (Eq. 8.3)**. -/
theorem lemma_8_2_ising_hs_mixture_eq_8_3 {N Δ : ℕ} {β H_max : ℝ} (hβ : 0 ≤ β) (hHmax : 0 ≤ H_max)
    (J : Fin N → Fin N → ℝ) (hfield : Fin N → ℝ)
    (hdeg : ∀ i : Fin N,
      (∑ e : IsingEdge N,
        if J e.1.1 e.1.2 ≠ 0 then
          ((if e.1.1 = i then (1 : ℝ) else 0) + (if e.1.2 = i then (1 : ℝ) else 0))
        else 0) ≤ (Δ : ℝ))
    (hloc : ∀ i : Fin N,
      |hfield i| +
        ∑ e : IsingEdge N,
          ((if e.1.1 = i then |J e.1.1 e.1.2| else 0) + (if e.1.2 = i then |J e.1.1 e.1.2| else 0)) ≤ H_max) :
    ∃ (w : (IsingEdge N → Bool) → ℝ) (h_eff : (IsingEdge N → Bool) → Fin N → ℝ),
      (∀ ξ, 0 ≤ w ξ) ∧
      (∑ ξ : IsingEdge N → Bool, w ξ = 1) ∧
      (∀ ξ i, |∑ b : Bool, siteBernoulli (h_eff ξ i) b * spinVal b| ≤
        Real.tanh (β * H_max + ((Δ : ℝ) / 2) * Real.log 2)) ∧
      (∀ σ : SpinConfig N, isingGibbsMeasure β J hfield σ =
        ∑ ξ : IsingEdge N → Bool, w ξ * prodBernoulli (h_eff ξ) σ) := by
  obtain ⟨w, h_eff, hw_nn, hw_sum, h_bd, h_mix⟩ := lemma_8_2_ising_hs_mixture hβ J hfield
  have hphi := isingPhiMaxExact_le_linear_active hβ hHmax J hfield hdeg hloc
  refine ⟨w, h_eff, hw_nn, hw_sum, fun ξ i ↦ ?_, h_mix⟩
  rw [siteBernoulli_mean (h_eff ξ i)]
  exact abs_tanh_le_tanh_of_abs_le (le_trans (h_bd ξ i) hphi)

end KrylovChaos
