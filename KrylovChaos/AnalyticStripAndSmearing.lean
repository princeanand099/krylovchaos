/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.ConcreteSpectralStrip
import KrylovChaos.ConcreteOTOCStrip
import KrylovChaos.MainTheoremPackaging
import KrylovChaos.Section9EndToEnd

/-!
# Analytic Strip Extensions, Exponential Spectral Tails, and Gaussian Smearing

This module provides:
1. **Theorem 1.2(a)** literal exponential spectral-measure integrability and exact Eq. (1.15)
   bound `∫ ω, exp((β/2 + κ') |ω|) ∂μ ≤ 2 C_W² (1 - κ'/κ)^{-s_W/(r-1)}`.
2. **Theorem 1.2(b)** convergent-rate specialization (`Tendsto (b n / n) atTop (nhds α)`).
3. **Theorem 1.2(c)** one-sided and combined `EReal` holomorphic OTOC strip extensions on
   `S_OTOC = (1/2) max(r_W, r_V) ≥ β/4 + κ/2`, including the thermodynamic-limit Eq. (1.17)
   dominance inequalities throughout `S_OTOC` and `holoStripHalfWidth` wiring.
4. **Proposition 9.1(1)** infinite-volume entireness (`Differentiable ℂ` and
   `holoStripHalfWidth μ_σ = ⊤` for any finite measure `μ` and `σ > 0`), normalized
   geometric-mean bound with `C' = μ(ℝ) / μ_σ(ℝ)`, and real-valuedness of
   `concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V t` for Hermitian `W₀, V`.
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-! ### 1. Theorem 1.2(a): Literal `exp((β / 2 + κ') * |ω|)` Bound in the Thermodynamic Limit -/

private def tentCutoff (R : ℝ) (ω : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |ω|))

private lemma tentCutoff_continuous (R : ℝ) : Continuous (tentCutoff R) := by
  unfold tentCutoff; fun_prop

private lemma tentCutoff_nonneg (R ω : ℝ) : 0 ≤ tentCutoff R ω := le_max_left _ _

private lemma tentCutoff_le_one (R ω : ℝ) : tentCutoff R ω ≤ 1 := by
  unfold tentCutoff; exact max_le zero_le_one (min_le_left _ _)

private lemma tentCutoff_eq_one {R ω : ℝ} (h : |ω| ≤ R) : tentCutoff R ω = 1 := by
  unfold tentCutoff
  have h1 : 1 ≤ R + 1 - |ω| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma tentCutoff_eq_zero {R ω : ℝ} (h : R + 1 ≤ |ω|) : tentCutoff R ω = 0 := by
  unfold tentCutoff
  have h1 : R + 1 - |ω| ≤ 0 := by linarith
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

private lemma tentCutoff_hasCompactSupport {R : ℝ} (hR : 0 ≤ R) :
    HasCompactSupport (tentCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
  intro ω hω
  rw [Function.mem_support] at hω
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have habs : R + 1 ≤ |ω| := by
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hω (tentCutoff_eq_zero habs)

/-- Weak convergence of finite measures preserves upper bounds on `∫ exp(a |ω|) ∂μ_N` via
compactly-supported continuous truncations and monotone convergence. -/
theorem integral_exp_abs_le_of_weak_limit (μ_N : ℕ → Measure ℝ) (μ : Measure ℝ)
    [∀ N, IsFiniteMeasure (μ_N N)] [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(μ_N N)) atTop (nhds (∫ ω, f ω ∂μ)))
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hunif : ∀ N, Integrable (fun ω : ℝ ↦ Real.exp (a * |ω|)) (μ_N N) ∧
      ∫ ω : ℝ, Real.exp (a * |ω|) ∂(μ_N N) ≤ M) :
    Integrable (fun ω : ℝ ↦ Real.exp (a * |ω|)) μ ∧
    ∫ ω : ℝ, Real.exp (a * |ω|) ∂μ ≤ M := by
  have htrunc : ∀ k : ℕ, ∫ ω : ℝ, tentCutoff (k : ℝ) ω * Real.exp (a * |ω|) ∂μ ≤ M := by
    intro k
    let f : ℝ → ℝ := fun ω ↦ tentCutoff (k : ℝ) ω * Real.exp (a * |ω|)
    have hf_cont : Continuous f := by
      dsimp only [f]; exact (tentCutoff_continuous (k : ℝ)).mul (by fun_prop)
    have hf_supp : HasCompactSupport f :=
      (tentCutoff_hasCompactSupport (Nat.cast_nonneg k)).mul_right
    have hlim := hweak f hf_cont hf_supp
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have hf_int_N : Integrable f (μ_N N) :=
      hf_cont.integrable_of_hasCompactSupport hf_supp
    calc ∫ ω, f ω ∂(μ_N N)
        ≤ ∫ ω, Real.exp (a * |ω|) ∂(μ_N N) := by
          refine integral_mono hf_int_N (hunif N).1 fun ω ↦ ?_
          dsimp only [f]
          calc tentCutoff (k : ℝ) ω * Real.exp (a * |ω|)
              ≤ 1 * Real.exp (a * |ω|) :=
                mul_le_mul_of_nonneg_right (tentCutoff_le_one _ _) (Real.exp_pos _).le
            _ = Real.exp (a * |ω|) := one_mul _
      _ ≤ M := (hunif N).2
  have hmono : Monotone (fun k : ℕ ↦ fun ω : ℝ ↦
      ENNReal.ofReal (tentCutoff (k : ℝ) ω * Real.exp (a * |ω|))) := by
    intro k₁ k₂ hk ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    unfold tentCutoff
    have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  have hmeas : ∀ k : ℕ, Measurable (fun ω : ℝ ↦
      ENNReal.ofReal (tentCutoff (k : ℝ) ω * Real.exp (a * |ω|))) := fun k ↦
    ((tentCutoff_continuous (k : ℝ)).mul (by fun_prop)).measurable.ennreal_ofReal
  have hsup_eq : (fun ω : ℝ ↦ ⨆ k : ℕ,
      ENNReal.ofReal (tentCutoff (k : ℝ) ω * Real.exp (a * |ω|))) =
      fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (a * |ω|)) := by
    funext ω
    refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · calc tentCutoff (k : ℝ) ω * Real.exp (a * |ω|)
          ≤ 1 * Real.exp (a * |ω|) :=
            mul_le_mul_of_nonneg_right (tentCutoff_le_one _ _) (Real.exp_pos _).le
        _ = Real.exp (a * |ω|) := one_mul _
    · obtain ⟨k, hk⟩ := exists_nat_ge |ω|
      refine le_iSup_of_le k (le_of_eq ?_)
      rw [tentCutoff_eq_one hk, one_mul]
  have hlint_le : ∫⁻ ω : ℝ, ENNReal.ofReal (Real.exp (a * |ω|)) ∂μ ≤ ENNReal.ofReal M := by
    rw [← hsup_eq, lintegral_iSup hmeas hmono]
    refine iSup_le fun k ↦ ?_
    let f : ℝ → ℝ := fun ω ↦ tentCutoff (k : ℝ) ω * Real.exp (a * |ω|)
    have hf_cont : Continuous f := (tentCutoff_continuous (k : ℝ)).mul (by fun_prop)
    have hf_supp : HasCompactSupport f :=
      (tentCutoff_hasCompactSupport (Nat.cast_nonneg k)).mul_right
    have hf_int : Integrable f μ := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω ↦
      mul_nonneg (tentCutoff_nonneg _ _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
    exact ENNReal.ofReal_le_ofReal (htrunc k)
  have hint : Integrable (fun ω : ℝ ↦ Real.exp (a * |ω|)) μ := by
    refine ⟨(by fun_prop : Continuous (fun ω : ℝ ↦ Real.exp (a * |ω|))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[μ] (fun ω : ℝ ↦ Real.exp (a * |ω|)) :=
    Eventually.of_forall fun ω ↦ (Real.exp_pos _).le
  rw [← ENNReal.ofReal_le_ofReal_iff hM, ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_le

/-- **Theorem 1.2(a) — Literal Eq. (1.15) Exponential Bound in the Thermodynamic Limit**:
For any uniform `r`-local qubit family with weak spectral limit `μ` and any `0 ≤ κ' < κ`,
`exp((β / 2 + κ') |ω|)` is `μ`-integrable with the exact Eq. (1.15) bound
`∫ ω, exp((β / 2 + κ') |ω|) ∂μ ≤ 2 C_W² (1 - κ' / κ)^{-s_W / (r - 1)}`. -/
theorem theorem_1_2a_concrete_family_exp_bound {r sW : ℕ} (hr : 2 ≤ r)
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
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        atTop (nhds (∫ ω, f ω ∂μ))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    (∀ κ' : ℝ, 0 ≤ κ' → κ' < κ →
      Integrable (fun ω : ℝ ↦ Real.exp ((β / 2 + κ') * |ω|)) μ ∧
      ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂μ ≤
        2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))) ∧
    ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hholo := (theorem_1_2a_concrete_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak).2
  refine ⟨fun κ' hκ'0 hκ'_lt ↦ ?_, hholo⟩
  set M : ℝ := 2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))
  have h1sub : 0 < 1 - κ' / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ'_lt
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg h1sub.le _)
  refine integral_exp_abs_le_of_weak_limit
    (fun N ↦ concreteWightmanSpectralMeasure (hH N) β (W N)) μ hweak (by linarith) hM_nn fun N ↦ ?_
  refine ⟨integrable_concreteWightmanSpectralMeasure (hH N) β (W N) _, ?_⟩
  rw [integral_concreteWightmanSpectralMeasure (hH N) β (W N)]
  have hN := theorem_1_2a_concrete_eq54_r_local_bound hr (E N) (hcard N) (h N) (hsupp N) (hH N)
    hJ (hsite N) (hU₀ N) (hWherm N) (hW N) β hκ'0 hκ'_lt
  dsimp only at hN
  have hsq : (opNorm (W N)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W N), hW_norm N]
  exact le_trans hN (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub.le _))

/-! ### 2. Theorem 1.2(b): Convergent Lanczos Growth Rate Specialization -/

/-- **Theorem 1.2(b) — Convergent Rate Specialization**:
Whenever `α_T^{(W)} := lim_{n → ∞} b_n / n` exists,
`2 α_T^{(W)} ≤ π / r_W ≤ 2π / (β + 2κ) < 2π / β`. -/
theorem theorem_1_2b_convergent_rate_chain (μ : Measure ℝ) (b : ℕ → ℝ)
    {β κ r_W α : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hrW_eq : holoStripHalfWidth μ = (r_W : EReal))
    (hrW_lb : β / 2 + κ ≤ r_W)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ)
    (hlim : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (nhds α)) :
    2 * α ≤ Real.pi / r_W ∧
    Real.pi / r_W ≤ 2 * Real.pi / (β + 2 * κ) ∧
    2 * Real.pi / (β + 2 * κ) < 2 * Real.pi / β := by
  have h := theorem_1_2b_from_holoStripHalfWidth_finite μ b hβ hκ hrW_eq hrW_lb hr₀ hb_pos hmom_eq
  have hlim_e : Filter.liminf (fun k : ℕ ↦ ((b k / (k : ℝ) : ℝ) : EReal)) Filter.atTop = (α : EReal) :=
    (EReal.tendsto_coe.mpr hlim).liminf_eq
  rw [hlim_e] at h
  have h2e : (2 : EReal) * (α : EReal) = ((2 * α : ℝ) : EReal) := by
    change ((2 : ℝ) : EReal) * (α : EReal) = _; rw [← EReal.coe_mul]
  rw [h2e, EReal.coe_le_coe_iff] at h
  exact h

/-- **Theorem 1.2(b) — Convergent Rate Specialization (`EReal`, including `r_W = ⊤`)**:
Whenever `α_T^{(W)} := lim_{n → ∞} b_n / n` exists,
`(2 α : EReal) ≤ π / r_W ≤ 2π / (β + 2κ) < 2π / β` (uniformly covering `r_W = ⊤`). -/
theorem theorem_1_2b_convergent_rate_chain_ereal (μ : Measure ℝ) (b : ℕ → ℝ)
    {β κ α : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hrW_lb : ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ)
    (hlim : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (nhds α)) :
    ((2 * α : ℝ) : EReal) ≤ piDivEReal (holoStripHalfWidth μ) ∧
    piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) ∧
    ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal) := by
  have h := theorem_1_2b_from_holoStripHalfWidth_ereal μ b hβ hκ hrW_lb hr₀ hb_pos hmom_eq
  have hlim_e : Filter.liminf (fun k : ℕ ↦ ((b k / (k : ℝ) : ℝ) : EReal)) Filter.atTop = (α : EReal) :=
    (EReal.tendsto_coe.mpr hlim).liminf_eq
  dsimp only at h
  rw [hlim_e] at h
  have h2e : (2 : EReal) * (α : EReal) = ((2 * α : ℝ) : EReal) := by
    change ((2 : ℝ) : EReal) * (α : EReal) = _; rw [← EReal.coe_mul]
  rw [h2e] at h
  exact h

/-- **Theorem 1.2(b) — Concrete Qubit Family End-to-End Rate Bound (`EReal`)**:
Directly chains `theorem_1_2a_concrete_family_holoStrip`, `thermo_limit_lanczos_moment_eq_spectralMeasure`,
and `theorem_1_2b_from_holoStripHalfWidth_ereal` for a concrete `r`-local qubit family `(H_N, W_N)`. -/
theorem theorem_1_2b_concrete_qubit_family_rate_bound {r sW : ℕ} (hr : 2 ≤ r)
    {Jsite β C_W : ℝ} (hJ : 0 < Jsite) (hβ : 0 < β) (hCW : 0 ≤ C_W)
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
    (((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have h12a := theorem_1_2a_concrete_family_holoStrip hr hJ hβ.le hCW E hcard h hsupp hH hsite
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
      (hsupp N) (hH N) hJ (hsite N) (hU₀ N) (hWherm N) (hW N) hβ.le hκ_half_pos.le hκ_half_lt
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
  exact theorem_1_2b_from_holoStripHalfWidth_ereal μ b_inf hβ hκ_pos h12a.2 hr₀ hb_pos hmom_eq

/-! ### 3. Theorem 1.2(c): One-Sided and `EReal` `S_OTOC = (1/2) max(r_W, r_V)` Strip Extensions -/

/-- Extended-real half-width `r / 2` preserving `⊤` and `⊥`. -/
noncomputable def halfEReal (r : EReal) : EReal :=
  if r = ⊤ then ⊤ else if r = ⊥ then ⊥ else ((r.toReal / 2 : ℝ) : EReal)

/-- Open complex strip `{z : ℂ | |Im z| < S}` for `S : EReal` (with `stripEReal ⊤ = Set.univ`). -/
def stripEReal (S : EReal) : Set ℂ :=
  {z : ℂ | ((|z.im| : ℝ) : EReal) < S}

lemma isOpen_stripEReal (S : EReal) : IsOpen (stripEReal S) := by
  cases S using EReal.rec with
  | bot =>
    have : stripEReal ⊥ = ∅ := by ext z; simp [stripEReal]
    rw [this]; exact isOpen_empty
  | top =>
    have : stripEReal ⊤ = Set.univ := by ext z; simp [stripEReal, EReal.coe_lt_top]
    rw [this]; exact isOpen_univ
  | coe R =>
    have : stripEReal (R : EReal) = {z : ℂ | |z.im| < R} := by
      ext z; simp [stripEReal, EReal.coe_lt_coe_iff]
    rw [this]
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma halfEReal_mono {a b : EReal} (h : a ≤ b) : halfEReal a ≤ halfEReal b := by
  cases a using EReal.rec with
  | bot => simp [halfEReal]
  | top =>
    have hb : b = ⊤ := top_unique h
    subst hb; simp [halfEReal]
  | coe x =>
    cases b using EReal.rec with
    | bot => exact absurd h (by simp)
    | top => simp [halfEReal]
    | coe y =>
      rw [EReal.coe_le_coe_iff] at h
      simp only [halfEReal, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
        EReal.toReal_coe, EReal.coe_le_coe_iff]
      linarith

lemma halfEReal_coe (x : ℝ) : halfEReal (x : EReal) = ((x / 2 : ℝ) : EReal) := by
  simp [halfEReal]

lemma halfEReal_max (a b : EReal) : halfEReal (max a b) = max (halfEReal a) (halfEReal b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (halfEReal_mono h)]
  · rw [max_eq_left h, max_eq_left (halfEReal_mono h)]

lemma stripEReal_max (a b : EReal) : stripEReal (max a b) = stripEReal a ∪ stripEReal b := by
  ext z; simp [stripEReal, lt_max_iff]

lemma exists_real_between_of_lt_ereal {x : ℝ} {S : EReal} (h : (x : EReal) < S) :
    ∃ R : ℝ, x < R ∧ (R : EReal) < S := by
  cases S using EReal.rec with
  | bot => exact absurd h (by simp)
  | top => exact ⟨x + 1, by linarith, EReal.coe_lt_top _⟩
  | coe s =>
    rw [EReal.coe_lt_coe_iff] at h
    exact ⟨(x + s) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩

/-- **Theorem 1.2(c) — One-Sided `W`-Driven Strip Extension (`EReal`, including `S_W = ⊤`)**:
If `C_{β,W,N}^W(2iτ)` is uniformly bounded on compact subsets of `{|τ| < S_W}`, then `F` extends
holomorphically to `stripEReal S_W` with `TendstoLocallyUniformlyOn` and satisfies both
`‖F(t + iτ)‖ ≤ C_V² liminf_N C_W(τ)` and `‖F(t + iτ)‖ ≤ liminf_N T_{τ,N}(t)` throughout `stripEReal S_W`. -/
theorem theorem_1_2c_one_sided_W_strip {β C_V : ℝ} {S_W : EReal}
    (hS_pos : (0 : EReal) < S_W) (hCV : 0 ≤ C_V)
    (H W V : (N : ℕ) → QubitOp N)
    (hH : ∀ N, (H N).IsHermitian) (hW : ∀ N, (W N).IsHermitian) (hV : ∀ N, (V N).IsHermitian)
    (hV_norm : ∀ N, opNorm (V N) ≤ C_V)
    (hshiftW_unif : ∀ R : ℝ, 0 < R → (R : EReal) < S_W →
      ∃ B : ℝ, ∀ N, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH N) β (W N) τ 0 ≤ B)
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Tendsto (fun N ↦ concreteOTOC (hH N) β (W N) (V N) (t : ℂ))
      atTop (nhds (F_real t))) :
    let F : ℂ → ℂ := fun z ↦ limUnder atTop (fun N ↦ concreteOTOC (hH N) β (W N) (V N) z)
    DifferentiableOn ℂ F (stripEReal S_W) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F atTop
      (stripEReal S_W) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_W →
      ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
        min (C_V ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (W N) τ 0) atTop)
            (Filter.liminf (fun N ↦ concreteTimeOrderedT (hH N) β (W N) (V N) t τ) atTop)) := by
  intro F
  have hsub : ∀ R : ℝ, 0 < R → (R : EReal) < S_W →
      DifferentiableOn ℂ F {z : ℂ | |z.im| < R} ∧
      TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F atTop
        {z : ℂ | |z.im| < R} ∧
      (∀ (t τ : ℝ), |τ| < R →
        ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
          C_V ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (W N) τ 0) atTop) := by
    intro R hR_pos hR_lt
    have hcomp : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | |z.im| < R} →
        ∃ M : ℝ, ∀ N, ∀ z ∈ K, ‖concreteOTOC (hH N) β (W N) (V N) z‖ ≤ M := by
      intro K _ hKsub
      rcases hshiftW_unif R hR_pos hR_lt with ⟨B, hB⟩
      refine ⟨C_V ^ 2 * B, fun N z hz ↦ ?_⟩
      have hzim : |z.im| < R := hKsub hz
      have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
      rw [hdecomp]
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH N) (hW N) (hV N) β z.re z.im).1
      have hVsq : (opNorm (V N)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V N), hV_norm N]
      exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
        (mul_le_mul_of_nonneg_left (hB N z.im hzim.le) (sq_nonneg C_V)))
    have hshift_pt : ∀ τ : ℝ, |τ| < R →
        ∃ B : ℝ, ∀ N, concreteWightmanNormAtShift (hH N) β (W N) τ 0 ≤ B := by
      intro τ hτ
      rcases hshiftW_unif R hR_pos hR_lt with ⟨B, hB⟩
      exact ⟨B, fun N ↦ hB N τ hτ.le⟩
    rcases theorem_1_2c_general_otoc_strip_analyticity hR_pos hCV H W V hH hW hV hV_norm
        hcomp hshift_pt F_real hreal_lim with ⟨F_R, hFR_holo, _, hFR_unif, hFR_bd⟩
    have hFeq : Set.EqOn F F_R {z : ℂ | |z.im| < R} := fun z hz ↦ (hFR_unif.tendsto_at hz).limUnder_eq
    refine ⟨hFR_holo.congr hFeq, hFR_unif.congr_right hFeq.symm,
      fun t τ hτ ↦ ?_⟩
    have hz_mem : (t : ℂ) + Complex.I * (τ : ℂ) ∈ {z : ℂ | |z.im| < R} := by simp [hτ]
    rw [hFeq hz_mem]
    exact hFR_bd t τ hτ
  have hF_unif : TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F atTop
      (stripEReal S_W) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_stripEReal S_W)]
    intro K hKsub hKcomp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne
        (continuous_abs.comp Complex.continuous_im).continuousOn
      obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal (hKsub hz₀K)
      have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
      have hKsubR : K ⊆ {w : ℂ | |w.im| < R} := fun w hw ↦ lt_of_le_of_lt (hz₀max hw) hR_gt
      have hopen : IsOpen {w : ℂ | |w.im| < R} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp (hsub R hR_pos hR_lt).2.1
        K hKsubR hKcomp
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty
  refine ⟨?_, fun t ↦ (hreal_lim t).limUnder_eq, hF_unif, ?_⟩
  · intro z hz
    obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal hz
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
    have hopen : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact ((hsub R hR_pos hR_lt).1 z hR_gt |>.differentiableAt (hopen.mem_nhds hR_gt)).differentiableWithinAt
  · intro t τ hτ
    obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal hτ
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
    refine le_min ((hsub R hR_pos hR_lt).2.2 t τ hR_gt) ?_
    rcases hshiftW_unif R hR_pos hR_lt with ⟨B, hB⟩
    have hz_mem : (t : ℂ) + Complex.I * (τ : ℂ) ∈ stripEReal S_W := by simp [stripEReal, hτ]
    have htend_norm := (hF_unif.tendsto_at hz_mem).norm
    rw [← htend_norm.liminf_eq]
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun N ↦ concreteTimeOrderedT (hH N) β (W N) (V N) t τ) := by
      refine ⟨C_V ^ 2 * B, Filter.eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
      have hT_le := concreteTimeOrderedT_le_opNorm_sq_mul_shift (hH N) (hW N) (hV N) β t τ
      have hVsq : (opNorm (V N)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V N), hV_norm N]
      exact le_trans hT_le (le_trans (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
        (mul_le_mul_of_nonneg_left (hB N τ hR_gt.le) (sq_nonneg C_V)))
    refine Filter.liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
      htend_norm.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
    exact concreteOTOC_norm_le_timeOrderedT (hH N) (hW N) (hV N) β t τ

private lemma liminf_const_mul_le_of_bdd {a : ℕ → ℝ} {c B : ℝ}
    (hc : 0 ≤ c) (ha0 : ∀ N, 0 ≤ a N) (haB : ∀ N, a N ≤ B) :
    Filter.liminf (fun N ↦ c * a N) atTop ≤ c * Filter.liminf a atTop := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hge_a : Filter.IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall ha0)⟩
  have hle_a : Filter.IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨B, Filter.eventually_map.mpr (Eventually.of_forall haB)⟩
  have hge_ca : Filter.IsBoundedUnder (· ≥ ·) atTop (fun N ↦ c * a N) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun N ↦ mul_nonneg hc (ha0 N))⟩
  refine Filter.liminf_le_of_le hge_ca fun b hb ↦ ?_
  have hb' : ∀ᶠ N in atTop, b / c ≤ a N := by
    filter_upwards [hb] with N hN
    exact (div_le_iff₀ hc_pos).mpr (by linarith)
  have hle_lim : b / c ≤ Filter.liminf a atTop :=
    Filter.le_liminf_of_le hle_a.isCoboundedUnder_ge hb'
  exact (div_le_iff₀ hc_pos).mp hle_lim |>.trans_eq (mul_comm _ _)


/-- **Theorem 1.2(c) — One-Sided `V`-Driven Strip Extension (`EReal`, including `S_V = ⊤`)**:
If `C_{β,V,N}^W(-2iτ)` is uniformly bounded on compact subsets of `{|τ| < S_V}`, then `F` extends
holomorphically to `stripEReal S_V` with `TendstoLocallyUniformlyOn` and satisfies
`‖F(t + iτ)‖ ≤ C_W² liminf_N C_V(-τ)` throughout `stripEReal S_V`. -/
theorem theorem_1_2c_one_sided_V_strip {β C_W : ℝ} {S_V : EReal}
    (hS_pos : (0 : EReal) < S_V) (hCW : 0 ≤ C_W)
    (H W V : (N : ℕ) → QubitOp N)
    (hH : ∀ N, (H N).IsHermitian) (hW : ∀ N, (W N).IsHermitian) (hV : ∀ N, (V N).IsHermitian)
    (hW_norm : ∀ N, opNorm (W N) ≤ C_W)
    (hshiftV_unif : ∀ R : ℝ, 0 < R → (R : EReal) < S_V →
      ∃ B : ℝ, ∀ N, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0 ≤ B)
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Tendsto (fun N ↦ concreteOTOC (hH N) β (W N) (V N) (t : ℂ))
      atTop (nhds (F_real t))) :
    let F : ℂ → ℂ := fun z ↦ limUnder atTop (fun N ↦ concreteOTOC (hH N) β (W N) (V N) z)
    DifferentiableOn ℂ F (stripEReal S_V) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F atTop
      (stripEReal S_V) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_V →
      ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
        C_W ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0) atTop) := by
  intro F
  have hsub : ∀ R : ℝ, 0 < R → (R : EReal) < S_V →
      DifferentiableOn ℂ F {z : ℂ | |z.im| < R} ∧
      TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F atTop
        {z : ℂ | |z.im| < R} ∧
      (∀ (t τ : ℝ), |τ| < R →
        ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
          C_W ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0) atTop) := by
    intro R hR_pos hR_lt
    have hcomp : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | |z.im| < R} →
        ∃ M : ℝ, ∀ N, ∀ z ∈ K, ‖concreteOTOC (hH N) β (W N) (V N) z‖ ≤ M := by
      intro K _ hKsub
      rcases hshiftV_unif R hR_pos hR_lt with ⟨B, hB⟩
      refine ⟨C_W ^ 2 * B, fun N z hz ↦ ?_⟩
      have hzim : |z.im| < R := hKsub hz
      have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
      rw [hdecomp]
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH N) (hW N) (hV N) β z.re z.im).2.1
      have hWsq : (opNorm (W N)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W N), hW_norm N]
      exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hWsq (gibbsWightmanNormSq_nonneg _ _))
        (mul_le_mul_of_nonneg_left (hB N z.im hzim.le) (sq_nonneg C_W)))
    rcases vitali_montel_strip_extension hR_pos
        (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F_real
        (fun N ↦ (differentiable_concreteOTOC (hH N) β (W N) (V N)).differentiableOn)
        hcomp hreal_lim with ⟨F_R, hFR_holo, hFR_unif, _⟩
    have hFeq : Set.EqOn F F_R {z : ℂ | |z.im| < R} := fun z hz ↦ (hFR_unif.tendsto_at hz).limUnder_eq
    refine ⟨hFR_holo.congr hFeq, hFR_unif.congr_right hFeq.symm,
      fun t τ hτ ↦ ?_⟩
    set z : ℂ := (t : ℂ) + Complex.I * (τ : ℂ)
    have hz_mem : z ∈ {w : ℂ | |w.im| < R} := by simp [z, hτ]
    have htend_z : Tendsto (fun N ↦ ‖concreteOTOC (hH N) β (W N) (V N) z‖) atTop (nhds ‖F z‖) := by
      rw [hFeq hz_mem]; exact (hFR_unif.tendsto_at hz_mem).norm
    rcases hshiftV_unif R hR_pos hR_lt with ⟨B, hB⟩
    have hle_liminf : ‖F z‖ ≤ Filter.liminf
        (fun N ↦ C_W ^ 2 * concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0) atTop := by
      rw [← htend_z.liminf_eq]
      have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun N ↦ C_W ^ 2 * concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0) :=
        ⟨C_W ^ 2 * B, Filter.eventually_map.mpr (Eventually.of_forall fun N ↦
          mul_le_mul_of_nonneg_left (hB N τ hτ.le) (sq_nonneg C_W))⟩
      refine Filter.liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
        htend_z.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH N) (hW N) (hV N) β t τ).2.1
      have hWsq : (opNorm (W N)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W N), hW_norm N]
      exact le_trans h3 (mul_le_mul_of_nonneg_right hWsq (gibbsWightmanNormSq_nonneg _ _))
    exact le_trans hle_liminf
      (liminf_const_mul_le_of_bdd (sq_nonneg C_W) (fun N ↦ gibbsWightmanNormSq_nonneg _ _)
        (fun N ↦ hB N τ hτ.le))
  refine ⟨?_, fun t ↦ (hreal_lim t).limUnder_eq, ?_, ?_⟩
  · intro z hz
    obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal hz
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
    have hopen : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact ((hsub R hR_pos hR_lt).1 z hR_gt |>.differentiableAt (hopen.mem_nhds hR_gt)).differentiableWithinAt
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_stripEReal S_V)]
    intro K hKsub hKcomp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne
        (continuous_abs.comp Complex.continuous_im).continuousOn
      obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal (hKsub hz₀K)
      have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
      have hKsubR : K ⊆ {w : ℂ | |w.im| < R} := fun w hw ↦ lt_of_le_of_lt (hz₀max hw) hR_gt
      have hopen : IsOpen {w : ℂ | |w.im| < R} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp (hsub R hR_pos hR_lt).2.1
        K hKsubR hKcomp
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty
  · intro t τ hτ
    obtain ⟨R, hR_gt, hR_lt⟩ := exists_real_between_of_lt_ereal hτ
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR_gt
    exact (hsub R hR_pos hR_lt).2.2 t τ hR_gt

private lemma concreteWightmanNormAtShift_neg_tau_aux {N : ℕ} {H W : QubitOp N}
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

/-- **Theorem 1.2(c) — Complete `S_OTOC = (1/2) max(r_W, r_V)` Strip Analyticity & Eq. (1.17)**:
Wired to `r_W = holoStripHalfWidth μ_W` and `r_V = holoStripHalfWidth μ_V` (`EReal`) along an
arbitrary subsequence `φ : ℕ → ℕ` with disjunctive ("respectively") uniform strip control and
operator norms kept inside the `EReal` `liminf` (Eq. 1.17). -/
theorem theorem_1_2c_general_otoc_strip_complete {r sW sV : ℕ} (hr : 2 ≤ r)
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
        rw [concreteWightmanNormAtShift_neg_tau_aux (hH (φ k)) (hVherm (φ k)) β z.im] at h3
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
    obtain ⟨R, hzim_lt, hR_lt⟩ := exists_real_between_of_lt_ereal hz
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hzim_lt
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
      obtain ⟨R, hzim_lt, hR_lt⟩ := exists_real_between_of_lt_ereal (hK_sub hz₀K)
      have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) hzim_lt
      have hK_subR : K ⊆ {w : ℂ | |w.im| < R} := fun z hz ↦ lt_of_le_of_lt (hz₀_max hz) hzim_lt
      have hR_open : IsOpen {w : ℂ | |w.im| < R} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hR_open).mp (hsub R hR_pos hR_lt).2
        K hK_subR hK_comp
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
    rw [concreteWightmanNormAtShift_neg_tau_aux (hH (φ k)) (hVherm (φ k)) β τ] at h2
    exact h2
  · refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    exact concreteOTOC_norm_le_timeOrderedT (hH (φ k)) (hWherm (φ k)) (hVherm (φ k)) β t τ

/-! ### 4. Proposition 9.1(1): Infinite-Volume Entireness, Normalized Rate, & Real OTOC -/

/-- Gaussian-smeared spectral measure `dμ_σ(ω) = e^{-σ² ω²} dμ(ω)`. -/
noncomputable def gaussianSmearedMeasure (μ : Measure ℝ) (σ : ℝ) : Measure ℝ :=
  μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))

lemma gaussianSmearedMeasure_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (σ : ℝ) :
    IsFiniteMeasure (gaussianSmearedMeasure μ σ) := by
  refine ⟨?_⟩
  unfold gaussianSmearedMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ ω : ℝ, ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)) ∂μ ≤ ∫⁻ _ : ℝ, (1 : ENNReal) ∂μ := by
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ω]))
  exact lt_of_le_of_lt hle (by simp [measure_lt_top])

/-- **Proposition 9.1(1) — Genuine Infinite-Volume Entireness (`σ > 0`)**:
For ANY finite spectral measure `μ : Measure ℝ` and ANY `σ > 0`, the Gaussian-smeared
autocorrelation `z ↦ ∫ ω, exp(i z ω) ∂μ_σ` is entire (`Differentiable ℂ`) and satisfies
`holoStripHalfWidth (gaussianSmearedMeasure μ σ) = ⊤`. -/
theorem prop_9_1_part1_infinite_vol_entire (μ : Measure ℝ) [IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂(gaussianSmearedMeasure μ σ)) ∧
    holoStripHalfWidth (gaussianSmearedMeasure μ σ) = ⊤ := by
  set μ_σ := gaussianSmearedMeasure μ σ
  haveI : IsFiniteMeasure μ_σ := gaussianSmearedMeasure_isFiniteMeasure μ σ
  have hcosh_int : ∀ R : ℝ, 0 < R → Integrable (fun ω : ℝ ↦ Real.cosh (R * ω)) μ_σ := by
    intro R hR
    have hpt : ∀ ω : ℝ, Real.cosh (R * ω) * Real.exp (-(σ ^ 2) * ω ^ 2) ≤
        Real.exp (R ^ 2 / (4 * σ ^ 2)) := by
      intro ω
      have hpos_sign : R * ω - σ ^ 2 * ω ^ 2 ≤ R ^ 2 / (4 * σ ^ 2) := by
        have hsq : 0 ≤ (σ * ω - R / (2 * σ)) ^ 2 := sq_nonneg _
        have hexp : (σ * ω - R / (2 * σ)) ^ 2 = σ ^ 2 * ω ^ 2 - R * ω + R ^ 2 / (4 * σ ^ 2) := by
          field_simp [hσ.ne']; ring
        linarith
      have hneg_sign : -(R * ω) - σ ^ 2 * ω ^ 2 ≤ R ^ 2 / (4 * σ ^ 2) := by
        have hsq : 0 ≤ (σ * ω + R / (2 * σ)) ^ 2 := sq_nonneg _
        have hexp : (σ * ω + R / (2 * σ)) ^ 2 = σ ^ 2 * ω ^ 2 + R * ω + R ^ 2 / (4 * σ ^ 2) := by
          field_simp [hσ.ne']; ring
        linarith
      rw [Real.cosh_eq, div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add]
      have h1 : Real.exp (R * ω + -(σ ^ 2) * ω ^ 2) ≤ Real.exp (R ^ 2 / (4 * σ ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(R * ω) + -(σ ^ 2) * ω ^ 2) ≤ Real.exp (R ^ 2 / (4 * σ ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    refine ⟨(by fun_prop : Continuous (fun ω : ℝ ↦ Real.cosh (R * ω))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ (Real.cosh_pos _).le)]
    have hmeas_g : Measurable (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) :=
      (by fun_prop : Continuous (fun ω : ℝ ↦ Real.exp (-(σ ^ 2) * ω ^ 2))).measurable.ennreal_ofReal
    have hmeas_c : Measurable (fun ω : ℝ ↦ ENNReal.ofReal (Real.cosh (R * ω))) :=
      (by fun_prop : Continuous (fun ω : ℝ ↦ Real.cosh (R * ω))).measurable.ennreal_ofReal
    change ∫⁻ ω : ℝ, ENNReal.ofReal (Real.cosh (R * ω)) ∂μ_σ < ⊤
    rw [show μ_σ = μ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) from rfl,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_g.aemeasurable hmeas_c.aemeasurable]
    have hle : ∫⁻ ω : ℝ, ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)) *
        ENNReal.ofReal (Real.cosh (R * ω)) ∂μ ≤
        ∫⁻ _ : ℝ, ENNReal.ofReal (Real.exp (R ^ 2 / (4 * σ ^ 2))) ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      exact ENNReal.ofReal_le_ofReal (hpt ω)
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  have hholo_R : ∀ R : ℝ, 0 < R →
      DifferentiableOn ℂ (fun z : ℂ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂μ_σ)
        {z : ℂ | |z.im| < R} := fun R hR ↦
    wightmanAutocorr_measure_differentiableOn_strip μ_σ hR (hcosh_int R hR)
  refine ⟨fun z ↦ ?_, ?_⟩
  · set R : ℝ := |z.im| + 1
    have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg z.im]
    have hopen : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hz : z ∈ {w : ℂ | |w.im| < R} := by dsimp only [R]; simp
    exact (hholo_R R hR z hz).differentiableAt (hopen.mem_nhds hz)
  · rw [eq_top_iff]
    by_contra hlt
    cases hval : holoStripHalfWidth μ_σ using EReal.rec with
    | top => rw [hval] at hlt; exact hlt le_rfl
    | bot =>
      have h1 : ((1 : ℝ) : EReal) ≤ holoStripHalfWidth μ_σ :=
        le_sSup ⟨1, rfl, zero_lt_one,
          fun z : ℂ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂μ_σ,
          hholo_R 1 zero_lt_one, fun _ ↦ rfl⟩
      rw [hval] at h1; exact absurd h1 (not_le.mpr (EReal.bot_lt_coe 1))
    | coe w =>
      set R : ℝ := max 1 (w + 1)
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 : (R : EReal) ≤ holoStripHalfWidth μ_σ :=
        le_sSup ⟨R, rfl, hR,
          fun z : ℂ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂μ_σ,
          hholo_R R hR, fun _ ↦ rfl⟩
      rw [hval, EReal.coe_le_coe_iff] at h1
      have hw : w + 1 ≤ R := le_max_right _ _
      linarith

private lemma jacobiMat_entry_nonneg {D : ℕ} (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (i j : Fin D) :
    0 ≤ jacobiMat D b i j := by
  unfold jacobiMat
  simp only [Matrix.of_apply]
  split_ifs <;> [exact hb _; exact hb _; exact le_rfl]

private lemma jacobiMat_pow_entry_nonneg {D : ℕ} (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∀ (m : ℕ) (i j : Fin D), 0 ≤ ((jacobiMat D b) ^ m) i j
  | 0, i, j => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (jacobiMat_pow_entry_nonneg b hb m i k) (jacobiMat_entry_nonneg b hb k j)

private lemma jacobiMat_pow_asc_lower {D : ℕ} (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∀ (m : ℕ) (hm : m < D),
      ∏ k ∈ Finset.range m, b (k + 1) ≤ ((jacobiMat D b) ^ m) ⟨0, by omega⟩ ⟨m, hm⟩
  | 0, hm => by simp [pow_zero]
  | m + 1, hm => by
      rw [Finset.prod_range_succ, pow_succ, Matrix.mul_apply]
      have hterm := Finset.single_le_sum
        (f := fun k : Fin D ↦ ((jacobiMat D b) ^ m) ⟨0, by omega⟩ k * jacobiMat D b k ⟨m + 1, hm⟩)
        (fun k _ ↦ mul_nonneg (jacobiMat_pow_entry_nonneg b hb m _ k) (jacobiMat_entry_nonneg b hb k _))
        (Finset.mem_univ ⟨m, by omega⟩)
      have hstep : jacobiMat D b ⟨m, by omega⟩ ⟨m + 1, hm⟩ = b (m + 1) := by
        unfold jacobiMat; simp
      rw [hstep] at hterm
      exact le_trans (mul_le_mul_of_nonneg_right (jacobiMat_pow_asc_lower b hb m (by omega)) (hb (m + 1))) hterm

private lemma jacobiMat_pow_desc_lower {D : ℕ} (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∀ (m : ℕ) (hm : m < D),
      ∏ k ∈ Finset.range m, b (k + 1) ≤ ((jacobiMat D b) ^ m) ⟨m, hm⟩ ⟨0, by omega⟩
  | 0, hm => by simp [pow_zero]
  | m + 1, hm => by
      rw [Finset.prod_range_succ, pow_succ', Matrix.mul_apply]
      have hterm := Finset.single_le_sum
        (f := fun k : Fin D ↦ jacobiMat D b ⟨m + 1, hm⟩ k * ((jacobiMat D b) ^ m) k ⟨0, by omega⟩)
        (fun k _ ↦ mul_nonneg (jacobiMat_entry_nonneg b hb _ k) (jacobiMat_pow_entry_nonneg b hb m k _))
        (Finset.mem_univ ⟨m, by omega⟩)
      have hstep : jacobiMat D b ⟨m + 1, hm⟩ ⟨m, by omega⟩ = b (m + 1) := by
        unfold jacobiMat; simp only [Matrix.of_apply, if_neg (by omega : ¬(m = m + 1 + 1)), ↓reduceIte]
      rw [hstep] at hterm
      have hmul : (∏ k ∈ Finset.range m, b (k + 1)) * b (m + 1) ≤
          b (m + 1) * ((jacobiMat D b) ^ m) ⟨m, by omega⟩ ⟨0, by omega⟩ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (jacobiMat_pow_desc_lower b hb m (by omega)) (hb (m + 1))
      exact le_trans hmul hterm

private lemma jacobiMat_pow_two_n_ge_prod_sq (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    (∏ k ∈ Finset.range n, b (k + 1)) ^ 2 ≤
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ := by
  have hpow : (jacobiMat (2 * n + 1) b) ^ (2 * n) =
      (jacobiMat (2 * n + 1) b) ^ n * (jacobiMat (2 * n + 1) b) ^ n := by
    rw [two_mul, pow_add]
  rw [hpow, Matrix.mul_apply]
  have hterm := Finset.single_le_sum
    (f := fun k : Fin (2 * n + 1) ↦
      ((jacobiMat (2 * n + 1) b) ^ n) ⟨0, Nat.succ_pos _⟩ k *
      ((jacobiMat (2 * n + 1) b) ^ n) k ⟨0, Nat.succ_pos _⟩)
    (fun k _ ↦ mul_nonneg (jacobiMat_pow_entry_nonneg b hb n _ k)
      (jacobiMat_pow_entry_nonneg b hb n k _))
    (Finset.mem_univ ⟨n, by omega⟩)
  have h1 := jacobiMat_pow_asc_lower (D := 2 * n + 1) b hb n (by omega)
  have h2 := jacobiMat_pow_desc_lower (D := 2 * n + 1) b hb n (by omega)
  have hpnn : 0 ≤ ∏ k ∈ Finset.range n, b (k + 1) := Finset.prod_nonneg fun k _ ↦ hb (k + 1)
  rw [sq]
  exact le_trans (mul_le_mul h1 h2 hpnn (jacobiMat_pow_entry_nonneg b hb n _ _)) hterm

/-- **Proposition 9.1(1) — Normalized Geometric-Mean Bound (`C' = μ(ℝ) / μ_σ(ℝ)`)**:
For any finite measure `μ : Measure ℝ`, `σ > 0` with `0 < (μ_σ Set.univ).toReal`, and Lanczos
coefficients `b` matching the normalized even moments `(μ_σ Set.univ).toReal⁻¹ * ∫ ω^{2n} ∂μ_σ`:
`(∏_{k=1}^n b_k)^{1/n} ≤ (√(μ(ℝ) / μ_σ(ℝ)) / (σ √e)) * √n` for every `n ≥ 1`. -/
theorem prop_9_1_part1_geom_mean_sqrt_n_normalized (μ : Measure ℝ) [IsFiniteMeasure μ]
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
  intro C'
  set μ_σ := gaussianSmearedMeasure μ σ
  haveI : IsFiniteMeasure μ_σ := gaussianSmearedMeasure_isFiniteMeasure μ σ
  let b' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else b k
  have hb'_nn : ∀ k, 0 ≤ b' k := fun k ↦ by
    cases k with
    | zero => simp [b']
    | succ m => simpa [b'] using (hb_pos (m + 1) (by omega)).le
  have hjac_eq : jacobiMat (2 * n + 1) b' = jacobiMat (2 * n + 1) b := by
    ext i j; simp [jacobiMat, b']
  have hprod_eq : (∏ k ∈ Finset.range n, b' (k + 1)) = ∏ k ∈ Finset.range n, b (k + 1) :=
    Finset.prod_congr rfl fun k _ ↦ by simp [b']
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- `μ_σ Set.univ ≤ μ Set.univ`, so `1 ≤ C'`.
  have hμ_le : μ_σ Set.univ ≤ μ Set.univ := by
    unfold μ_σ gaussianSmearedMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω : ℝ, ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)) ∂μ
        ≤ ∫⁻ _ : ℝ, (1 : ENNReal) ∂μ := lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ω]))
      _ = μ Set.univ := by simp
  have hC'_ge1 : 1 ≤ C' := by
    dsimp only [C']
    rw [one_le_div hnorm_pos]
    exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) hμ_le
  -- Pointwise bound `ω^{2n} exp(-σ² ω²) ≤ (n / (e σ²))^n`.
  have hpt_bd : ∀ ω : ℝ, ω ^ (2 * n) * Real.exp (-(σ ^ 2) * ω ^ 2) ≤
      ((n : ℝ) / (Real.exp 1 * σ ^ 2)) ^ n := by
    intro ω
    set x : ℝ := σ ^ 2 * ω ^ 2
    have hxn : x ^ n * Real.exp (-x) ≤ ((n : ℝ) / Real.exp 1) ^ n := by
      have h1 : x / (n : ℝ) ≤ Real.exp (x / (n : ℝ) - 1) := by
        have := Real.add_one_le_exp (x / (n : ℝ) - 1); linarith
      have h2 : (x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ) - 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) h1 n
      have h3 : (Real.exp (x / (n : ℝ) - 1)) ^ n = Real.exp x * (Real.exp 1)⁻¹ ^ n := by
        rw [← Real.exp_nat_mul]
        have harg : (n : ℝ) * (x / (n : ℝ) - 1) = x + -(n : ℝ) := by field_simp [hn_pos.ne']; ring
        rw [harg, Real.exp_add, show -(n : ℝ) = (n : ℝ) * (-1) by ring,
          Real.exp_nat_mul, Real.exp_neg]
      rw [h3, div_pow] at h2
      have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n : ℝ) ^ n * Real.exp (-x) by positivity)
      have hlhs : x ^ n / (n : ℝ) ^ n * ((n : ℝ) ^ n * Real.exp (-x)) = x ^ n * Real.exp (-x) := by
        have hnn : (n : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hnn]
      have hrhs : Real.exp x * (Real.exp 1)⁻¹ ^ n * ((n : ℝ) ^ n * Real.exp (-x)) =
          ((n : ℝ) / Real.exp 1) ^ n := by
        have hcancel : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [div_pow, inv_pow]
        calc Real.exp x * ((Real.exp 1) ^ n)⁻¹ * ((n : ℝ) ^ n * Real.exp (-x))
            = (Real.exp x * Real.exp (-x)) * ((n : ℝ) ^ n * ((Real.exp 1) ^ n)⁻¹) := by ring
          _ = 1 * ((n : ℝ) ^ n / (Real.exp 1) ^ n) := by rw [hcancel, div_eq_mul_inv]
          _ = (n : ℝ) ^ n / (Real.exp 1) ^ n := one_mul _
      linarith
    have hrew : ω ^ (2 * n) * Real.exp (-(σ ^ 2) * ω ^ 2) = (x ^ n * Real.exp (-x)) / (σ ^ 2) ^ n := by
      dsimp only [x]
      have hσne : (σ ^ 2) ^ n ≠ 0 := by positivity
      rw [mul_pow, pow_mul, neg_mul]
      field_simp [hσne]
    rw [hrew]
    calc (x ^ n * Real.exp (-x)) / (σ ^ 2) ^ n
        ≤ ((n : ℝ) / Real.exp 1) ^ n / (σ ^ 2) ^ n := div_le_div_of_nonneg_right hxn (by positivity)
      _ = ((n : ℝ) / (Real.exp 1 * σ ^ 2)) ^ n := by rw [← div_pow, div_div]
  set B : ℝ := ((n : ℝ) / (Real.exp 1 * σ ^ 2)) ^ n
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  -- `∫ ω^(2n) ∂μ_σ ≤ (μ Set.univ).toReal * B`.
  have hmeas_g : Measurable (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) :=
    (by fun_prop : Continuous (fun ω : ℝ ↦ Real.exp (-(σ ^ 2) * ω ^ 2))).measurable.ennreal_ofReal
  have hmeas_p : Measurable (fun ω : ℝ ↦ ENNReal.ofReal (ω ^ (2 * n))) :=
    (by fun_prop : Continuous (fun ω : ℝ ↦ ω ^ (2 * n))).measurable.ennreal_ofReal
  have hlint_bd : ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * n)) ∂μ_σ ≤ ENNReal.ofReal B * μ Set.univ := by
    rw [show μ_σ = μ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) from rfl,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_g.aemeasurable hmeas_p.aemeasurable]
    calc ∫⁻ ω : ℝ, ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)) *
            ENNReal.ofReal (ω ^ (2 * n)) ∂μ
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂μ := lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
          exact ENNReal.ofReal_le_ofReal (hpt_bd ω)
      _ = ENNReal.ofReal B * μ Set.univ := by rw [lintegral_const]
  have hint_bd : ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ ≤ (μ Set.univ).toReal * B := by
    have hnn : ∀ ω : ℝ, 0 ≤ ω ^ (2 * n) := fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg ω) n
    have h_eq : ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ = (∫⁻ ω, ENNReal.ofReal (ω ^ (2 * n)) ∂μ_σ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
        (measurable_id.pow_const (2 * n)).aestronglyMeasurable
    rw [h_eq]
    have hbd' : ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * n)) ∂μ_σ ≤ ENNReal.ofReal ((μ Set.univ).toReal * B) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
        mul_comm (μ Set.univ) (ENNReal.ofReal B)]
      exact hlint_bd
    calc (∫⁻ ω, ENNReal.ofReal (ω ^ (2 * n)) ∂μ_σ).toReal
        ≤ (ENNReal.ofReal ((μ Set.univ).toReal * B)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd'
      _ = (μ Set.univ).toReal * B := ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hB_pos.le)
  have hprod_sq : (∏ k ∈ Finset.range n, b (k + 1)) ^ 2 ≤ C' * B := by
    have hdyck := jacobiMat_pow_two_n_ge_prod_sq b' hb'_nn n
    rw [hprod_eq, hjac_eq, hmom_eq n] at hdyck
    calc (∏ k ∈ Finset.range n, b (k + 1)) ^ 2
        ≤ (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ := hdyck
      _ ≤ (μ_σ Set.univ).toReal⁻¹ * ((μ Set.univ).toReal * B) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hnorm_pos.le)
      _ = C' * B := by dsimp only [C']; ring
  -- Take `1 / (2 n)`-th power.
  set P : ℝ := ∏ k ∈ Finset.range n, b (k + 1)
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hb_pos (k + 1) (by omega)
  have h1 : (P ^ 2) ^ ((1 : ℝ) / (2 * (n : ℝ))) ≤ (C' * B) ^ ((1 : ℝ) / (2 * (n : ℝ))) :=
    Real.rpow_le_rpow (sq_nonneg P) hprod_sq (by positivity)
  have hlhs : (P ^ 2) ^ ((1 : ℝ) / (2 * (n : ℝ))) = P ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le]
    congr 1; push_cast; field_simp [hn_pos.ne']
  have hrhs_B : B ^ ((1 : ℝ) / (2 * (n : ℝ))) = Real.sqrt (n : ℝ) / (σ * Real.sqrt (Real.exp 1)) := by
    dsimp only [B]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
    rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
      Real.sqrt_mul (Real.exp_pos 1).le, Real.sqrt_sq hσ.le, mul_comm (Real.sqrt (Real.exp 1)) σ]
  have hrhs_C : C' ^ ((1 : ℝ) / (2 * (n : ℝ))) ≤ Real.sqrt C' := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hC'_ge1 ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [hlhs, Real.mul_rpow (by linarith) hB_pos.le, hrhs_B] at h1
  calc P ^ ((1 : ℝ) / (n : ℝ))
      ≤ C' ^ ((1 : ℝ) / (2 * (n : ℝ))) * (Real.sqrt (n : ℝ) / (σ * Real.sqrt (Real.exp 1))) := h1
    _ ≤ Real.sqrt C' * (Real.sqrt (n : ℝ) / (σ * Real.sqrt (Real.exp 1))) :=
        mul_le_mul_of_nonneg_right hrhs_C (by positivity)
    _ = (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ) := by ring

/-- **Real-Valuedness of Regularized OTOC at Real Time**:
For Hermitian `H, W, V : QubitOp N` and any real `β, t : ℝ`, `concreteOTOC hH β W V (t : ℂ)`
has zero imaginary part (`(concreteOTOC hH β W V (t : ℂ)).im = 0`). -/
theorem concreteOTOC_im_eq_zero_of_isHermitian {N : ℕ} {H W V : QubitOp N}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (hV : V.IsHermitian) (β t : ℝ) :
    (concreteOTOC hH β W V (t : ℂ)).im = 0 := by
  have hWt : (heisenbergEvol hH (t : ℂ) W).IsHermitian := by
    unfold heisenbergEvol
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hW.eq, complexPropagator_conjTranspose, complexPropagator_conjTranspose]
    simp [Matrix.mul_assoc]
  have hrho : (gibbsRhoQuarter hH β).IsHermitian := (concreteGibbsData hH β).ρQuarter_herm
  set A : QubitOp N := jBeta (gibbsRhoQuarter hH β) (heisenbergEvol hH (t : ℂ) W)
  have hA : A.IsHermitian := by
    dsimp only [A]; unfold jBeta
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hrho.eq, hWt.eq, Matrix.mul_assoc]
  have hstar : star (concreteOTOC hH β W V (t : ℂ)) = concreteOTOC hH β W V (t : ℂ) := by
    unfold concreteOTOC
    change star (Matrix.trace (A * V * (A * V))) = Matrix.trace (A * V * (A * V))
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hV.eq, hA.eq]
    calc Matrix.trace (V * A * (V * A))
        = Matrix.trace (V * (A * V * A)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A * V * A) * V) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (A * V * (A * V)) := by simp only [Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hstar

/-- **Proposition 9.1(1) — Real-Valuedness of Gaussian-Smeared OTOC**:
For Hermitian `W₀, V : QubitOp N` and `σ > 0`, `concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V t`
is purely real (`im = 0`), so the real-part bound in `prop_9_1_part1_concrete_2d_otoc_smearing`
controls the full complex OTOC. -/
theorem concreteOTOC_gaussianSmearBochner_im_eq_zero {N : ℕ} {H W₀ V : QubitOp N}
    (hH : H.IsHermitian) (hW₀ : W₀.IsHermitian) (hV : V.IsHermitian)
    {σ : ℝ} (hσ : 0 < σ) (β t : ℝ) :
    (concreteOTOC hH β (gaussianSmearBochner hH σ W₀) V (t : ℂ)).im = 0 := by
  refine concreteOTOC_im_eq_zero_of_isHermitian hH ?_ hV β t
  rw [gaussianSmearBochner_eq_gaussianSmear hH hσ W₀]
  unfold gaussianSmear
  set U : QubitOp N := (hH.eigenvectorUnitary : QubitOp N)
  set D : QubitOp N := Matrix.of (fun a b : QubitIdx N ↦
    (Real.exp (-(σ ^ 2 / 2) * (hH.eigenvalues a - hH.eigenvalues b) ^ 2) : ℂ) * (Uᴴ * W₀ * U) a b)
  have hD : D.IsHermitian := by
    have hB : (Uᴴ * W₀ * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hW₀.eq, Matrix.mul_assoc]
    ext a b
    dsimp only [D]
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_mul']
    have hab : star ((Uᴴ * W₀ * U) b a) = (Uᴴ * W₀ * U) a b := by
      have := congr_fun (congr_fun hB.eq a) b
      simpa [Matrix.conjTranspose_apply] using this
    rw [hab, Complex.star_def, Complex.conj_ofReal]
    congr 1; congr 1; congr 1; ring
  change (U * D * Uᴴ).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]

/-- **Proposition 9.1(1) — Combined Complex-Norm Gaussian-Smeared OTOC Bound**:
For Hermitian `W₀, V : QubitOp N`, combines `prop_9_1_part1_concrete_2d_otoc_smearing` with
`concreteOTOC_gaussianSmearBochner_im_eq_zero` to bound the full complex norm `‖F_σ(t) - (F_d - ε e^{σ² λ_L²/4} e^{λ_L t})‖`. -/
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

end KrylovChaos
