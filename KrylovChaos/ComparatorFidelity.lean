/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.ComparatorParity

/-!
# Comparator Fidelity Upgrades (Theorem 1.2(c) Eq. (1.15) & Proposition 9.1(1))

Eliminates the two remaining syntactic/structural gaps in the locked headline theorems:
1. Defines `concreteWightmanAutocorr hH β W z := (W | W(z))_β^W` (`C_{β,W,N}^W(z)`) and proves
   `concreteWightmanAutocorr hH β W (2 * I * τ) = (W(iτ) | W(iτ))_β^W`, so Theorem 1.2(c)
   matches manuscript Eq. (1.15)–(1.17) verbatim.
2. Proves `prop_9_1_part1_concrete_gaussian_lanczos_rate`, deriving the Jacobi-matrix moment
   identity directly from the thermodynamic limit of `lanczosCoeff` for the Bochner-smeared
   operator `gaussianSmearBochner hH σ (W₀ N)` without taking `hmom_eq` as a hypothesis.
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

/-- Analytically continued Wightman autocorrelation function `C_{β,W,N}^W(z) = (W | W(z))_β^W`. -/
noncomputable def concreteWightmanAutocorr {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W : QubitOp N) (z : ℂ) : ℂ :=
  wightmanInner (gibbsRhoHalf hH β) W (heisenbergEvol hH z W)

private lemma trace_wightman_autocorr_reorder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R W P Q : Matrix ι ι ℂ) (hRQ : R * Q = Q * R) (hPR : P * R = R * P) :
    (R * Wᴴ * R * (P * P * W * (Q * Q))).trace =
      (R * (Q * (Wᴴ * P)) * R * (P * W * Q)).trace := by
  calc (R * Wᴴ * R * (P * P * W * (Q * Q))).trace
      = ((R * Wᴴ * R * P * P * W * Q) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * (R * Wᴴ * R * P * P * W * Q)).trace := Matrix.trace_mul_comm _ _
    _ = ((Q * R) * Wᴴ * (R * P) * (P * W * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((R * Q) * Wᴴ * (P * R) * (P * W * Q)).trace := by rw [← hRQ, ← hPR]
    _ = (R * (Q * (Wᴴ * P)) * R * (P * W * Q)).trace := by simp only [Matrix.mul_assoc]

/-- Exact complex identity `C_{β,W,N}^W(2 i τ) = (W(iτ) | W(iτ))_β^W`. -/
theorem concreteWightmanAutocorr_two_I_tau {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β τ : ℝ) (W : QubitOp N) :
    concreteWightmanAutocorr hH β W (2 * Complex.I * (τ : ℂ)) =
      wightmanInner (gibbsRhoHalf hH β)
        (heisenbergEvol hH ((0 : ℝ) + Complex.I * (τ : ℂ)) W)
        (heisenbergEvol hH ((0 : ℝ) + Complex.I * (τ : ℂ)) W) := by
  unfold concreteWightmanAutocorr wightmanInner heisenbergEvol complexPropagator gibbsRhoHalf
  simp only [Complex.ofReal_zero, zero_add]
  let R : QubitOp N := hermFunc hH (fun E ↦ (Real.exp (-(β / 2) * E) : ℂ))
  let P : QubitOp N := hermFunc hH (fun E ↦ Complex.exp (Complex.I * (Complex.I * (τ : ℂ)) * (E : ℂ)))
  let Q : QubitOp N := hermFunc hH (fun E ↦ Complex.exp (Complex.I * -(Complex.I * (τ : ℂ)) * (E : ℂ)))
  have hP_herm : Pᴴ = P := by
    dsimp only [P]
    rw [hermFunc_conjTranspose]
    congr 1; funext E
    have hmul : Complex.I * (Complex.I * (τ : ℂ)) * (E : ℂ) = ((-(τ * E) : ℝ) : ℂ) := by
      push_cast; linear_combination (τ : ℂ) * (E : ℂ) * Complex.I_sq
    rw [hmul, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
  have hQ_herm : Qᴴ = Q := by
    dsimp only [Q]
    rw [hermFunc_conjTranspose]
    congr 1; funext E
    have hmul : Complex.I * -(Complex.I * (τ : ℂ)) * (E : ℂ) = ((τ * E : ℝ) : ℂ) := by
      push_cast; linear_combination -(τ : ℂ) * (E : ℂ) * Complex.I_sq
    rw [hmul, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
  have hPP : P * P = hermFunc hH (fun E ↦ Complex.exp (Complex.I * (2 * Complex.I * (τ : ℂ)) * (E : ℂ))) := by
    dsimp only [P]; rw [hermFunc_mul]
    congr 1; funext E; rw [← Complex.exp_add]; congr 1; ring
  have hQQ : Q * Q = hermFunc hH (fun E ↦ Complex.exp (Complex.I * -(2 * Complex.I * (τ : ℂ)) * (E : ℂ))) := by
    dsimp only [Q]; rw [hermFunc_mul]
    congr 1; funext E; rw [← Complex.exp_add]; congr 1; ring
  have hRQ : R * Q = Q * R := by
    dsimp only [R, Q]; rw [hermFunc_mul, hermFunc_mul]; congr 1; funext E; ring
  have hPR : P * R = R * P := by
    dsimp only [P, R]; rw [hermFunc_mul, hermFunc_mul]; congr 1; funext E; ring
  change (((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) • R * Wᴴ *
      (((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) • R) *
      (hermFunc hH (fun E ↦ Complex.exp (Complex.I * (2 * Complex.I * (τ : ℂ)) * (E : ℂ))) * W *
        hermFunc hH (fun E ↦ Complex.exp (Complex.I * -(2 * Complex.I * (τ : ℂ)) * (E : ℂ))))).trace =
    (((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) • R * (P * W * Q)ᴴ *
      (((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) • R) * (P * W * Q)).trace
  rw [← hPP, ← hQQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hQ_herm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_wightman_autocorr_reorder R W P Q hRQ hPR]

/-- Real-part identity `Re C_{β,W,N}^W(2 i τ) = ‖W(iτ)‖_{β,W}²`. -/
theorem concreteWightmanAutocorr_two_I_tau_re {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β τ : ℝ) (W : QubitOp N) :
    (concreteWightmanAutocorr hH β W (2 * Complex.I * (τ : ℂ))).re =
      concreteWightmanNormAtShift hH β W τ 0 :=
  congrArg Complex.re (concreteWightmanAutocorr_two_I_tau hH β τ W)

private lemma gaussianSmearBochner_isHermitian {N : ℕ} {H W₀ : QubitOp N}
    (hH : H.IsHermitian) (hW₀ : W₀.IsHermitian) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianSmearBochner hH σ W₀).IsHermitian := by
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

private lemma gibbsWightmanNormSq_smul_real {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β c : ℝ) (O : QubitOp N) :
    gibbsWightmanNormSq (concreteGibbsData hH β) ((c : ℂ) • O) =
      c ^ 2 * gibbsWightmanNormSq (concreteGibbsData hH β) O := by
  unfold gibbsWightmanNormSq gibbsWightmanInner concreteGibbsData wightmanInner
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

private lemma gibbsWightmanNormSq_one {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) :
    gibbsWightmanNormSq (concreteGibbsData hH β) (1 : QubitOp N) = 1 := by
  unfold gibbsWightmanNormSq gibbsWightmanInner concreteGibbsData wightmanInner gibbsRhoHalf
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, hermFunc_mul]
  have htr : (hermFunc hH (fun E ↦ (Real.exp (-(β / 2) * E) : ℂ) *
      (Real.exp (-(β / 2) * E) : ℂ))).trace = (gibbsPartitionFn hH β : ℂ) := by
    unfold hermFunc gibbsPartitionFn
    dsimp only
    have hUU' : (hH.eigenvectorUnitary : QubitOp N)ᴴ * (hH.eigenvectorUnitary : QubitOp N) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [htr]
  have hZpos : 0 < gibbsPartitionFn hH β :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsq : ((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) *
      (((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) * (gibbsPartitionFn hH β : ℂ)) = 1 := by
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt hZpos.le, inv_mul_cancel₀ hZpos.ne']
  rw [hsq, Complex.one_re]

private lemma integral_cosh_spectralMeasure_one {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) :
    ∫ ω : ℝ, Real.cosh (1 * ω) ∂(concreteWightmanSpectralMeasure hH β (1 : QubitOp N)) = 1 := by
  rw [integral_concreteWightmanSpectralMeasure hH β 1]
  simp only [smul_eq_mul]
  have hUU' : (hH.eigenvectorUnitary : QubitOp N)ᴴ * (hH.eigenvectorUnitary : QubitOp N) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hsum : ∑ a : QubitIdx N, ∑ b : QubitIdx N,
      wightmanSpectralWeight hH β (1 : QubitOp N) a b *
        Real.cosh (1 * (hH.eigenvalues a - hH.eigenvalues b)) =
      ∑ a : QubitIdx N, ∑ b : QubitIdx N,
        wightmanSpectralWeight hH β (1 : QubitOp N) a b := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · have hw0 : wightmanSpectralWeight hH β (1 : QubitOp N) a b = 0 := by
        unfold wightmanSpectralWeight
        dsimp only
        rw [Matrix.mul_one, hUU', Matrix.one_apply_ne hab, norm_zero, sq, mul_zero, mul_zero]
      rw [hw0, zero_mul]
  rw [hsum]
  have h1 := concreteWightmanNormAtShift_eq_spectralMeasure hH Matrix.isHermitian_one β 0
  rw [integral_concreteWightmanSpectralMeasure hH β 1] at h1
  simp only [smul_eq_mul, mul_zero, zero_mul, Real.exp_zero, mul_one] at h1
  have h0 : concreteWightmanNormAtShift hH β (1 : QubitOp N) 0 0 = 1 := by
    unfold concreteWightmanNormAtShift heisenbergEvol complexPropagator
    simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero, zero_mul, Complex.exp_zero]
    have hid : hermFunc hH (fun _ ↦ (1 : ℂ)) = 1 := by
      unfold hermFunc
      dsimp only
      have hUU : (hH.eigenvectorUnitary : QubitOp N) * (hH.eigenvectorUnitary : QubitOp N)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    rw [hid, Matrix.one_mul, Matrix.mul_one]
    exact gibbsWightmanNormSq_one hH β
  linarith

private lemma lanczosState_smul_pos {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) {c : ℝ} (hc : 0 < c) (O : QubitOp N) (n : ℕ) :
    lanczosState (concreteGibbsData hH β) H ((c : ℂ) • O) n =
      lanczosState (concreteGibbsData hH β) H O n := by
  induction n with
  | zero =>
    unfold lanczosState
    dsimp only
    rw [gibbsWightmanNormSq_smul_real hH β c O,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    by_cases h0 : Real.sqrt (gibbsWightmanNormSq (concreteGibbsData hH β) O) = 0
    · simp [h0]
    · have hne : c * Real.sqrt (gibbsWightmanNormSq (concreteGibbsData hH β) O) ≠ 0 :=
        mul_ne_zero hc.ne' h0
      simp only [hne, h0, ↓reduceIte, smul_smul]
      congr 2
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [hc.ne', h0]
  | succ n ih =>
    simp only [lanczosState, ih]

private lemma lanczosCoeff_smul_pos {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) {c : ℝ} (hc : 0 < c) (O : QubitOp N) (n : ℕ) :
    lanczosCoeff (concreteGibbsData hH β) H ((c : ℂ) • O) n =
      lanczosCoeff (concreteGibbsData hH β) H O n :=
  congrArg (fun p ↦ p.2.2) (lanczosState_smul_pos hH β hc O n)

private lemma concreteWightmanSpectralMeasure_smul_real {N : ℕ} {H : QubitOp N}
    (hH : H.IsHermitian) (β c : ℝ) (W : QubitOp N) :
    concreteWightmanSpectralMeasure hH β ((c : ℂ) • W) =
      ENNReal.ofReal (c ^ 2) • concreteWightmanSpectralMeasure hH β W := by
  unfold concreteWightmanSpectralMeasure
  have hw : ∀ a b : QubitIdx N,
      wightmanSpectralWeight hH β ((c : ℂ) • W) a b =
        c ^ 2 * wightmanSpectralWeight hH β W a b := by
    intro a b
    unfold wightmanSpectralWeight
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hw, ENNReal.ofReal_mul (sq_nonneg c), mul_smul, ← Finset.smul_sum]

private lemma concreteWightmanSpectralMeasure_univ_toReal {N : ℕ} {H : QubitOp N}
    (hH : H.IsHermitian) {W : QubitOp N} (hW : W.IsHermitian) (β : ℝ) :
    (concreteWightmanSpectralMeasure hH β W Set.univ).toReal =
      gibbsWightmanNormSq (concreteGibbsData hH β) W := by
  have h := concreteWightmanNormAtShift_eq_spectralMeasure hH hW β 0
  have h0 : concreteWightmanNormAtShift hH β W 0 0 =
      gibbsWightmanNormSq (concreteGibbsData hH β) W := by
    unfold concreteWightmanNormAtShift heisenbergEvol complexPropagator
    simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero, zero_mul, Complex.exp_zero]
    have hid : hermFunc hH (fun _ ↦ (1 : ℂ)) = 1 := by
      unfold hermFunc
      dsimp only
      have hUU : (hH.eigenvectorUnitary : QubitOp N) * (hH.eigenvectorUnitary : QubitOp N)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    rw [hid, Matrix.one_mul, Matrix.mul_one]
  rw [h0] at h
  have hint : ∫ ω : ℝ, Real.exp (-2 * 0 * ω) ∂(concreteWightmanSpectralMeasure hH β W) =
      (concreteWightmanSpectralMeasure hH β W Set.univ).toReal := by
    simp only [mul_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  linarith

private lemma integral_gaussianSmearedMeasure (ν : Measure ℝ) [IsFiniteMeasure ν]
    (σ : ℝ) (f : ℝ → ℝ) :
    ∫ ω : ℝ, f ω ∂(gaussianSmearedMeasure ν σ) =
      ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * f ω ∂ν := by
  unfold gaussianSmearedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private lemma isFiniteMeasure_gaussianSmearedMeasure (ν : Measure ℝ) [IsFiniteMeasure ν]
    (σ : ℝ) : IsFiniteMeasure (gaussianSmearedMeasure ν σ) := by
  constructor
  unfold gaussianSmearedMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)) ∂ν
      ≤ ∫⁻ _, (1 : ENNReal) ∂ν := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ω]))
    _ = ν Set.univ := by simp
    _ < ⊤ := measure_lt_top ν Set.univ

private lemma gaussianSmearedMeasure_univ_toReal (ν : Measure ℝ) [IsFiniteMeasure ν]
    (σ : ℝ) :
    (gaussianSmearedMeasure ν σ Set.univ).toReal =
      ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) ∂ν := by
  have h := integral_gaussianSmearedMeasure ν σ (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def] at h
  exact h

/-- **Proposition 9.1(1) — Concrete End-to-End Gaussian-Smeared Lanczos Rate Bound**:
Derives the Jacobi-matrix moment identity directly from the thermodynamic limit of the concrete
Lanczos coefficients `lanczosCoeff` of the Bochner-smeared operator `gaussianSmearBochner hH σ (W₀ N)`,
without assuming the Jacobi-moment identity as a hypothesis, and proves both the explicit `O(√n)`
geometric-mean bound and `liminf (b_n / n) = 0` in `EReal`. -/
theorem prop_9_1_part1_concrete_gaussian_lanczos_rate
    {β σ C₀ : ℝ} (hσ : 0 < σ) (hC₀ : 0 ≤ C₀)
    (H W₀ : (N : ℕ) → QubitOp N)
    (hH : ∀ N, (H N).IsHermitian) (hW₀ : ∀ N, (W₀ N).IsHermitian)
    (hW₀_norm : ∀ N, gibbsWightmanNormSq (concreteGibbsData (hH N) β) (W₀ N) ≤ C₀)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (hZ : 0 < (gaussianSmearedMeasure μ σ Set.univ).toReal)
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Tendsto
      (fun N ↦ lanczosCoeff (concreteGibbsData (hH N) β) (H N)
        (gaussianSmearBochner (hH N) σ (W₀ N)) k)
      atTop (nhds (b_inf k))) :
    (∀ n : ℕ, 1 ≤ n →
      let C' : ℝ := (μ Set.univ).toReal / (gaussianSmearedMeasure μ σ Set.univ).toReal
      (∏ k ∈ Finset.range n, b_inf (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ)) ∧
    Filter.liminf (fun n : ℕ ↦ ((b_inf n / (n : ℝ) : ℝ) : EReal)) Filter.atTop = 0 := by
  let Wσ : (N : ℕ) → QubitOp N := fun N ↦ gaussianSmearBochner (hH N) σ (W₀ N)
  have hWσ_herm : ∀ N, (Wσ N).IsHermitian := fun N ↦
    gaussianSmearBochner_isHermitian (hH N) (hW₀ N) hσ
  have hspec_eq : ∀ N, concreteWightmanSpectralMeasure (hH N) β (Wσ N) =
      gaussianSmearedMeasure (concreteWightmanSpectralMeasure (hH N) β (W₀ N)) σ := fun N ↦
    prop_9_1_part1_spectral_measure_eq_gaussian (hH N) hσ (W₀ N)
  haveI : IsFiniteMeasure (gaussianSmearedMeasure μ σ) :=
    isFiniteMeasure_gaussianSmearedMeasure μ σ
  haveI hfin_N : ∀ N, IsFiniteMeasure (concreteWightmanSpectralMeasure (hH N) β (W₀ N)) :=
    fun N ↦ by
      constructor
      unfold concreteWightmanSpectralMeasure
      simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.sum_lt_top.mpr fun a _ ↦ ENNReal.sum_lt_top.mpr fun b _ ↦ ENNReal.ofReal_lt_top
  -- Step 1: Weak convergence of smeared spectral measures `μ_{N,σ} → μ_σ`
  have hweak_σ : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (Wσ N)))
        atTop (nhds (∫ ω, f ω ∂(gaussianSmearedMeasure μ σ))) := by
    intro f hf hfsupp
    have hrewrite : (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (Wσ N))) =
        fun N ↦ ∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) := by
      funext N; rw [hspec_eq N, integral_gaussianSmearedMeasure]
    rw [hrewrite, integral_gaussianSmearedMeasure]
    exact hweak (fun ω ↦ Real.exp (-(σ ^ 2) * ω ^ 2) * f ω) (by fun_prop) hfsupp.mul_left
  -- Step 2: Total mass convergence `Z_N := ‖W_σ N‖_{β,W}² → Z := μ_σ(ℝ) > 0`
  let Z : ℝ := (gaussianSmearedMeasure μ σ Set.univ).toReal
  let ZN : ℕ → ℝ := fun N ↦ gibbsWightmanNormSq (concreteGibbsData (hH N) β) (Wσ N)
  have hZN_eq : ∀ N, ZN N = ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) := by
    intro N
    dsimp only [ZN]
    rw [← concreteWightmanSpectralMeasure_univ_toReal (hH N) (hWσ_herm N) β,
      hspec_eq N, gaussianSmearedMeasure_univ_toReal]
  have hZ_eq : Z = ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) ∂μ :=
    gaussianSmearedMeasure_univ_toReal μ σ
  have hZN_tend : Tendsto ZN atTop (nhds Z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set Mtot : ℝ := C₀ + (μ Set.univ).toReal + 1
    have hMtot_pos : 0 < Mtot := by dsimp only [Mtot]; linarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
    have hexp_tend : Tendsto (fun R : ℝ ↦ Real.exp (-(σ ^ 2) * R ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun R : ℝ ↦ σ ^ 2 * R ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hσ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hrew : (fun R : ℝ ↦ Real.exp (-(σ ^ 2) * R ^ 2)) =
          fun R ↦ Real.exp (-(σ ^ 2 * R ^ 2)) := by funext R; congr 1; ring
      rw [hrew]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    obtain ⟨R, hR_pos, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ Real.exp (-(σ ^ 2) * R ^ 2) < ε / (3 * Mtot) := by
      have h1 := Filter.eventually_gt_atTop (0 : ℝ)
      have h2 := (tendsto_order.mp hexp_tend).2 (ε / (3 * Mtot)) (by positivity)
      exact (h1.and h2).exists
    let χ : ℝ → ℝ := fun ω ↦ max 0 (min 1 (R + 1 - |ω|))
    have hχ_cont : Continuous χ := by fun_prop
    have hχ_supp : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
      intro ω hω
      simp only [Function.mem_support, χ, ne_eq] at hω
      have hpos : 0 < min 1 (R + 1 - |ω|) := by
        by_contra hle
        push Not at hle
        exact hω (max_eq_left hle)
      have habs : |ω| < R + 1 := by linarith [(lt_min_iff.mp hpos).2]
      exact ⟨by linarith [neg_abs_le ω], by linarith [le_abs_self ω]⟩
    have hχ_bounds : ∀ ω : ℝ, 0 ≤ χ ω ∧ χ ω ≤ 1 := fun ω ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hχ_one : ∀ ω : ℝ, |ω| ≤ R → χ ω = 1 := fun ω hω ↦ by
      dsimp only [χ]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hdiff_le : ∀ ω : ℝ,
        0 ≤ Real.exp (-(σ ^ 2) * ω ^ 2) - Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∧
        Real.exp (-(σ ^ 2) * ω ^ 2) - Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ≤
          Real.exp (-(σ ^ 2) * R ^ 2) := by
      intro ω
      have hfac : Real.exp (-(σ ^ 2) * ω ^ 2) - Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω =
          Real.exp (-(σ ^ 2) * ω ^ 2) * (1 - χ ω) := by ring
      rw [hfac]
      refine ⟨mul_nonneg (Real.exp_pos _).le (by linarith [(hχ_bounds ω).2]), ?_⟩
      by_cases hω : |ω| ≤ R
      · rw [hχ_one ω hω, sub_self, mul_zero]; exact (Real.exp_pos _).le
      · push Not at hω
        have hsq_le : R ^ 2 ≤ ω ^ 2 := by
          rw [← sq_abs ω]; nlinarith [hR_pos, abs_nonneg ω]
        have hexp_le : Real.exp (-(σ ^ 2) * ω ^ 2) ≤ Real.exp (-(σ ^ 2) * R ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])
        have h1sub : 1 - χ ω ≤ 1 := by linarith [(hχ_bounds ω).1]
        nlinarith [Real.exp_pos (-(σ ^ 2) * ω ^ 2)]
    have hint_tail : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        |∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) ∂ν -
          ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂ν| ≤
          Real.exp (-(σ ^ 2) * R ^ 2) * (ν Set.univ).toReal := by
      intro ν _
      have hg1 : Integrable (fun ω : ℝ ↦ Real.exp (-(σ ^ 2) * ω ^ 2)) ν :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ω]))
      have hg2 : Integrable (fun ω : ℝ ↦ Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω) ν :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hχ_bounds ω).1)]
            have he1 : Real.exp (-(σ ^ 2) * ω ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ω])
            nlinarith [(hχ_bounds ω).1, (hχ_bounds ω).2, Real.exp_pos (-(σ ^ 2) * ω ^ 2)])
      rw [← integral_sub hg1 hg2]
      have hnn : 0 ≤ ∫ ω : ℝ, (Real.exp (-(σ ^ 2) * ω ^ 2) - Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω) ∂ν :=
        integral_nonneg fun ω ↦ (hdiff_le ω).1
      rw [abs_of_nonneg hnn]
      calc ∫ ω : ℝ, (Real.exp (-(σ ^ 2) * ω ^ 2) - Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω) ∂ν
          ≤ ∫ _ : ℝ, Real.exp (-(σ ^ 2) * R ^ 2) ∂ν :=
            integral_mono (hg1.sub hg2) (integrable_const _) fun ω ↦ (hdiff_le ω).2
        _ = Real.exp (-(σ ^ 2) * R ^ 2) * (ν Set.univ).toReal := by
            simp [integral_const, Measure.real_def, mul_comm]
    have hmid := Metric.tendsto_atTop.mp
      (hweak (fun ω ↦ Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω) (by fun_prop) hχ_supp.mul_left)
      (ε / 3) (by linarith)
    rcases hmid with ⟨N₁, hN₁⟩
    refine ⟨N₁, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, hZN_eq N, hZ_eq]
    have h1 := hint_tail (concreteWightmanSpectralMeasure (hH N) β (W₀ N))
    have h2 := hint_tail μ
    have h3 : |∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) -
        ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂μ| < ε / 3 := by
      simpa [Real.dist_eq] using hN₁ N hN
    have hmass_N : (concreteWightmanSpectralMeasure (hH N) β (W₀ N) Set.univ).toReal ≤ C₀ := by
      rw [concreteWightmanSpectralMeasure_univ_toReal (hH N) (hW₀ N) β]
      exact hW₀_norm N
    have htail1 : Real.exp (-(σ ^ 2) * R ^ 2) *
        (concreteWightmanSpectralMeasure (hH N) β (W₀ N) Set.univ).toReal < ε / 3 := by
      have hle : Real.exp (-(σ ^ 2) * R ^ 2) *
          (concreteWightmanSpectralMeasure (hH N) β (W₀ N) Set.univ).toReal ≤
          Real.exp (-(σ ^ 2) * R ^ 2) * Mtot :=
        mul_le_mul_of_nonneg_left (by dsimp only [Mtot]; linarith [ENNReal.toReal_nonneg (a := μ Set.univ)])
          (Real.exp_pos _).le
      have hlt' : Real.exp (-(σ ^ 2) * R ^ 2) * Mtot < ε / 3 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Mtot)).mp hR_lt
        linarith
      linarith
    have htail2 : Real.exp (-(σ ^ 2) * R ^ 2) * (μ Set.univ).toReal < ε / 3 := by
      have hle : Real.exp (-(σ ^ 2) * R ^ 2) * (μ Set.univ).toReal ≤
          Real.exp (-(σ ^ 2) * R ^ 2) * Mtot :=
        mul_le_mul_of_nonneg_left (by dsimp only [Mtot]; linarith) (Real.exp_pos _).le
      have hlt' : Real.exp (-(σ ^ 2) * R ^ 2) * Mtot < ε / 3 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Mtot)).mp hR_lt
        linarith
      linarith
    have htri : |∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) -
        ∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂μ| ≤
        |∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) -
          ∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N))| +
        |∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) -
          ∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂μ| +
        |∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂μ -
          ∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂μ| := by
      have := abs_sub_le
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)))
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)))
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂μ)
      have := abs_sub_le
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)))
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂μ)
        (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) ∂μ)
      linarith
    rw [abs_sub_comm (∫ ω, Real.exp (-(σ ^ 2) * ω ^ 2) * χ ω ∂μ)] at htri
    linarith
  -- Step 3: Normalize `W_σ N` for `N ≥ N₀` (and use `1` for `N < N₀`) to apply `thermo_limit_lanczos_moment_eq_spectralMeasure`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, Z / 2 ≤ ZN N :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hZN_tend).1 (Z / 2) (by linarith) |>.mono fun _ h ↦ h.le)
  let What : (N : ℕ) → QubitOp N := fun N ↦
    if N₀ ≤ N then (((Real.sqrt (ZN N))⁻¹ : ℝ) : ℂ) • Wσ N else (1 : QubitOp N)
  have hWhat_herm : ∀ N, (What N).IsHermitian := fun N ↦ by
    dsimp only [What]
    split_ifs with hge
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (hWσ_herm N).eq]
    · exact Matrix.isHermitian_one
  have hWhat_norm : ∀ N, gibbsWightmanNormSq (concreteGibbsData (hH N) β) (What N) = 1 := fun N ↦ by
    dsimp only [What]
    split_ifs with hge
    · rw [gibbsWightmanNormSq_smul_real (hH N) β _ (Wσ N)]
      have hpos : 0 < ZN N := by linarith [hN₀ N hge]
      change ((Real.sqrt (ZN N))⁻¹) ^ 2 * ZN N = 1
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · exact gibbsWightmanNormSq_one (hH N) β
  let μ_hat : Measure ℝ := ENNReal.ofReal (Z⁻¹) • gaussianSmearedMeasure μ σ
  haveI : IsFiniteMeasure μ_hat := by
    constructor
    dsimp only [μ_hat]
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hweak_hat : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (What N)))
        atTop (nhds (∫ ω, f ω ∂μ_hat)) := by
    intro f hf hfsupp
    have hrhs : ∫ ω, f ω ∂μ_hat = Z⁻¹ * ∫ ω, f ω ∂(gaussianSmearedMeasure μ σ) := by
      dsimp only [μ_hat]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul]
    rw [hrhs]
    have hprod : Tendsto (fun N ↦ (ZN N)⁻¹ * ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (Wσ N)))
        atTop (nhds (Z⁻¹ * ∫ ω, f ω ∂(gaussianSmearedMeasure μ σ))) :=
      (hZN_tend.inv₀ hZ.ne').mul (hweak_σ f hf hfsupp)
    refine hprod.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hge ↦ ?_⟩)
    dsimp only [What]
    rw [if_pos hge, concreteWightmanSpectralMeasure_smul_real (hH N) β _ (Wσ N),
      integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have hpos : 0 < ZN N := by linarith [hN₀ N hge]
    rw [inv_pow, Real.sq_sqrt hpos.le]
  set M_cosh : ℝ := max 1 ((2 / Z) * Real.exp (1 / (4 * σ ^ 2)) * C₀)
  have hM_cosh_nn : 0 ≤ M_cosh := le_trans zero_le_one (le_max_left _ _)
  have hunif_cosh : ∀ N, Integrable (fun ω : ℝ ↦ Real.cosh (1 * ω))
        (concreteWightmanSpectralMeasure (hH N) β (What N)) ∧
      ∫ ω : ℝ, Real.cosh (1 * ω) ∂(concreteWightmanSpectralMeasure (hH N) β (What N)) ≤ M_cosh := by
    intro N
    refine ⟨integrable_concreteWightmanSpectralMeasure (hH N) β (What N) _, ?_⟩
    dsimp only [What]
    split_ifs with hge
    · rw [concreteWightmanSpectralMeasure_smul_real (hH N) β _ (Wσ N),
        integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
        hspec_eq N, integral_gaussianSmearedMeasure]
      have hpos : 0 < ZN N := by linarith [hN₀ N hge]
      rw [inv_pow, Real.sq_sqrt hpos.le]
      have hinv_le : (ZN N)⁻¹ ≤ 2 / Z := by
        have hgeZ := hN₀ N hge
        rw [inv_le_iff_one_le_mul₀ hpos]
        have : 1 ≤ 2 / Z * ZN N := by
          rw [div_mul_eq_mul_div, one_le_div hZ]; linarith
        linarith
      have hcosh_gauss : ∀ ω : ℝ,
          Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω) ≤ Real.exp (1 / (4 * σ ^ 2)) := by
        intro ω
        have hcosh : Real.cosh (1 * ω) ≤ Real.exp |ω| := by
          rw [one_mul, Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (le_abs_self ω), Real.exp_le_exp.mpr (neg_le_abs ω)]
        calc Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω)
            ≤ Real.exp (-(σ ^ 2) * ω ^ 2) * Real.exp |ω| :=
              mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
          _ = Real.exp (-(σ ^ 2) * ω ^ 2 + |ω|) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (1 / (4 * σ ^ 2)) := by
              apply Real.exp_le_exp.mpr
              have hsq : 0 ≤ (σ * |ω| - 1 / (2 * σ)) ^ 2 := sq_nonneg _
              have hω2 : |ω| ^ 2 = ω ^ 2 := sq_abs ω
              have hσne : σ ≠ 0 := hσ.ne'
              have h4 : (σ * |ω| - 1 / (2 * σ)) ^ 2 =
                  σ ^ 2 * ω ^ 2 - |ω| + 1 / (4 * σ ^ 2) := by
                have : (σ * |ω| - 1 / (2 * σ)) ^ 2 =
                    σ ^ 2 * |ω| ^ 2 - 2 * σ * |ω| * (1 / (2 * σ)) + (1 / (2 * σ)) ^ 2 := by ring
                rw [this, hω2]
                field_simp [hσne]
                ring
              linarith
      have hint_le : ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω)
            ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) ≤
          Real.exp (1 / (4 * σ ^ 2)) * C₀ := by
        calc ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω)
                ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N))
            ≤ ∫ _ : ℝ, Real.exp (1 / (4 * σ ^ 2))
                ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) :=
              integral_mono
                (integrable_concreteWightmanSpectralMeasure (hH N) β (W₀ N) _)
                (integrable_const _) hcosh_gauss
          _ = Real.exp (1 / (4 * σ ^ 2)) *
                (concreteWightmanSpectralMeasure (hH N) β (W₀ N) Set.univ).toReal := by
              simp [integral_const, Measure.real_def, mul_comm]
          _ ≤ Real.exp (1 / (4 * σ ^ 2)) * C₀ := by
              rw [concreteWightmanSpectralMeasure_univ_toReal (hH N) (hW₀ N) β]
              exact mul_le_mul_of_nonneg_left (hW₀_norm N) (Real.exp_pos _).le
      have hint_nn : 0 ≤ ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω)
          ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)) :=
        integral_nonneg fun ω ↦ mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
      calc (ZN N)⁻¹ * ∫ ω : ℝ, Real.exp (-(σ ^ 2) * ω ^ 2) * Real.cosh (1 * ω)
              ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N))
          ≤ (2 / Z) * (Real.exp (1 / (4 * σ ^ 2)) * C₀) :=
            mul_le_mul hinv_le hint_le hint_nn (by positivity)
        _ = (2 / Z) * Real.exp (1 / (4 * σ ^ 2)) * C₀ := by ring
        _ ≤ M_cosh := le_max_right _ _
    · rw [integral_cosh_spectralMeasure_one (hH N) β]
      exact le_max_left _ _
  have hb_tend_hat : ∀ k : ℕ, Tendsto
      (fun N ↦ lanczosCoeff (concreteGibbsData (hH N) β) (H N) (What N) k)
      atTop (nhds (b_inf k)) := by
    intro k
    refine (hb_tend k).congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hge ↦ ?_⟩)
    dsimp only [What]
    rw [if_pos hge]
    have hpos : 0 < ZN N := by linarith [hN₀ N hge]
    exact (lanczosCoeff_smul_pos (hH N) β (by positivity : 0 < (Real.sqrt (ZN N))⁻¹) (Wσ N) k).symm
  have hmom_eq : ∀ n : ℕ,
      let μ_σ := gaussianSmearedMeasure μ σ
      ((jacobiMat (2 * n + 1) b_inf) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ := by
    intro n
    dsimp only
    have hm := thermo_limit_lanczos_moment_eq_spectralMeasure H What hH hWhat_herm β
      hWhat_norm μ_hat hweak_hat zero_lt_one hM_cosh_nn hunif_cosh b_inf hb_tend_hat n
    rw [hm]
    dsimp only [μ_hat, Z]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul]
  exact prop_9_1_part1_geom_mean_and_liminf_zero μ hσ hZ b_inf hb_pos hmom_eq

end KrylovChaos
