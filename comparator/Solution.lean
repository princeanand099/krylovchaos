/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import KrylovChaos

/-!
# Verified Solution for `KrylovChaos` (`comparator` Solution)

Discharges all 25 locked concrete headline theorems in `Challenge.lean` directly from
`KrylovChaos` strictly on Mathlib `v4.35.0` with zero external literature hypotheses.
-/

open ChallengeDefs Matrix

private lemma concreteLanczosState_eq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) :
    ChallengeDefs.concreteLanczosState hH β O n =
      KrylovChaos.lanczosState (KrylovChaos.concreteGibbsData hH β) H O n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ChallengeDefs.concreteLanczosState, KrylovChaos.lanczosState, ih]
    rfl

private lemma concreteLanczosOp_eq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) :
    ChallengeDefs.concreteLanczosOp hH β O n =
      KrylovChaos.lanczosOp (KrylovChaos.concreteGibbsData hH β) H O n :=
  congrArg Prod.fst (concreteLanczosState_eq hH β O n)

private lemma concreteLanczosCoeff_eq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) :
    ChallengeDefs.concreteLanczosCoeff hH β O n =
      KrylovChaos.lanczosCoeff (KrylovChaos.concreteGibbsData hH β) H O n :=
  congrArg (fun p ↦ p.2.2) (concreteLanczosState_eq hH β O n)

private lemma concreteKrylovComplexity_eq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (t : ℝ) :
    ChallengeDefs.concreteKrylovComplexity hH β O t =
      KrylovChaos.concreteKrylovComplexity hH β O t := by
  unfold ChallengeDefs.concreteKrylovComplexity KrylovChaos.concreteKrylovComplexity
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold ChallengeDefs.concreteKrylovWavefn KrylovChaos.concreteKrylovWavefn
  rw [concreteLanczosOp_eq]
  rfl

private lemma concreteWightmanAutocorr_two_I_tau_re_eq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β τ : ℝ) (W : QubitOp N) :
    (ChallengeDefs.concreteWightmanAutocorr hH β W (2 * Complex.I * (τ : ℂ))).re =
      ChallengeDefs.concreteWightmanNormAtShift hH β W τ 0 :=
  KrylovChaos.concreteWightmanAutocorr_two_I_tau_re hH β τ W

theorem theorem_1_1a_infinite_chain_complete_ereal (b : ℕ → ℝ) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hb0 : b 0 = 0)
    (hb_nn : ∀ n, 1 ≤ n → 0 ≤ b n)
    (hb_lin : ∀ n, 1 ≤ n → b n ≤ α * (n : ℝ) + γ) :
    ∃ φ : ℕ → ℝ → ℝ,
      ((∀ m, φ m 0 = if m = 0 then 1 else 0) ∧
       (∀ m, Continuous (φ m)) ∧
       (∀ m t, HasDerivAt (φ m) (b m * φ (m - 1) t - b (m + 1) * φ (m + 1) t) t) ∧
       (∀ t : ℝ, Summable (fun m : ℕ ↦ (φ m t) ^ 2) ∧ ∑' m : ℕ, (φ m t) ^ 2 = 1)) ∧
      (∀ (ψ : ℕ → ℝ → ℝ) (T C : ℝ), 0 ≤ T → 0 ≤ C →
        (∀ m s, HasDerivAt (ψ m) (b m * ψ (m - 1) s - b (m + 1) * ψ (m + 1) s) s) →
        (∀ m, ψ m 0 = if m = 0 then 1 else 0) →
        (∀ s ∈ Set.Icc 0 T, Summable (fun m ↦ (ψ m s) ^ 2) ∧ ∑' m, (ψ m s) ^ 2 ≤ C) →
        ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ, ψ m t = φ m t) ∧
      (∀ θ₀ : ℝ, 0 < θ₀ → ∀ t ≥ 0,
        Summable (fun m : ℕ ↦ (m : ℝ) * (φ m t) ^ 2) ∧
        (∀ n : ℕ, ∑' m : ℕ, (φ (n + m) t) ^ 2 ≤
          Real.exp ((1 / 2 + γ / α) * θ₀) *
            Real.exp (-4 * Real.tanh (θ₀ / 4) * (n : ℝ) * Real.exp (-2 * α * t))) ∧
        (∑' m : ℕ, (m : ℝ) * (φ m t) ^ 2 ≤
          (Real.exp ((1 / 2 + γ / α) * θ₀) / (4 * Real.exp 1 * Real.tanh (θ₀ / 4))) *
            Real.exp (2 * α * t))) ∧
      Filter.limsup
        (fun t : ℝ ↦ ((Real.log (∑' m : ℕ, (m : ℝ) * (φ m t) ^ 2) / t : ℝ) : EReal))
        Filter.atTop ≤ ((2 * α : ℝ) : EReal) :=
  let h := KrylovChaos.theorem_1_1a_infinite_chain_complete b hα hγ hb0 hb_nn hb_lin
  ⟨KrylovChaos.realInfiniteKrylovWavefn b,
   h.1, h.2.1, h.2.2.1,
   KrylovChaos.theorem_1_1a_infinite_chain_complete_ereal b hα hγ hb0 hb_nn hb_lin⟩

theorem theorem_1_1b_family_concrete_qubit_bounded_s
    {r s₀ : ℕ} (hr : 1 ≤ r) {α γ lamL δ C₁ C₂ : ℝ} (β : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hlam : 0 < lamL)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (H_N O_N : (N : ℕ) → QubitOp N)
    (hH : ∀ N, (H_N N).IsHermitian) (hO : ∀ N, (O_N N).IsHermitian)
    (hHf : ∀ N, H_N N ∈ filtrationSubmodule N r)
    (hOf : ∀ N, O_N N ∈ filtrationSubmodule N s₀)
    (hOnorm : ∀ N, concreteGibbsWightmanNormSq (hH N) β (O_N N) = 1)
    (hb_lin : ∀ N n, 1 ≤ n → n ≤ 4 ^ N - 1 →
      concreteLanczosCoeff (hH N) β (O_N N) n ≤ α * (n : ℝ) + γ)
    (hH2 : ∀ (N s : ℕ), 1 ≤ N → 1 ≤ s → s ≤ N →
      concreteLambdaMSS (hH N) β s ≤
        C₁ * (s : ℝ) + C₂ * (N : ℝ) ^ δ * ((s : ℝ) ^ (1 - δ)))
    (hH1 : ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
      ∀ N ≥ N₁,
        let tN := ((1 - ε) / lamL) * Real.log (N : ℝ)
        c * (N : ℝ) ^ (1 - ε) ≤
          concreteMssThermalSize (hH N) β
            (heisenbergEvol (hH N) (tN : ℂ) (O_N N))) :
    lamL ≤ 2 * α :=
  KrylovChaos.theorem_1_1b_family_concrete_qubit_bounded_s hr β hα hγ hlam hδ0 hδ1 hC₁ hC₂
    H_N O_N hH hO hHf hOf hOnorm
    (fun N n hn1 hn2 ↦ by rw [← concreteLanczosCoeff_eq]; exact hb_lin N n hn1 hn2)
    hH2 hH1

theorem theorem_1_1b_family_majorana_2n_normalized {r s₀ : ℕ} (hr : 1 ≤ r)
    {α γ C₁ C₂ δ lamL : ℝ} (β : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hlam : 0 < lamL)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (H_n O_n : (n : ℕ) → QubitOp n)
    (hH : ∀ n, (H_n n).IsHermitian) (hO : ∀ n, (O_n n).IsHermitian)
    (hHf : ∀ n, H_n n ∈ majoranaEvenFiltrationSubmodule n r)
    (hOf : ∀ n, O_n n ∈ majoranaFiltrationSubmodule n s₀)
    (hOnorm : ∀ n, concreteGibbsWightmanNormSq (hH n) β (O_n n) = 1)
    (hb_lin : ∀ n k, 1 ≤ k → k ≤ 4 ^ n - 1 →
      concreteLanczosCoeff (hH n) β (O_n n) k ≤ α * (k : ℝ) + γ)
    (hH2 : ∀ (n s : ℕ), 1 ≤ n → 1 ≤ s → s ≤ 2 * n →
      concreteMajoranaLambdaMSS (hH n) β s ≤
        C₁ * (s : ℝ) + C₂ * ((2 * n : ℕ) : ℝ) ^ δ * ((s : ℝ) ^ (1 - δ)))
    (hH1 : ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
      ∀ n ≥ N₁,
        let tn := ((1 - ε) / lamL) * Real.log ((2 * n : ℕ) : ℝ)
        c * ((2 * n : ℕ) : ℝ) ^ (1 - ε) ≤
          concreteMajoranaThermalSize (hH n) β
            (heisenbergEvol (hH n) (tn : ℂ) (O_n n))) :
    lamL ≤ 2 * α :=
  KrylovChaos.theorem_1_1b_family_majorana_2n_normalized hr β hα hγ hlam hδ0 hδ1 hC₁ hC₂
    H_n O_n hH hO hHf hOf hOnorm
    (fun n k hk1 hk2 ↦ by rw [← concreteLanczosCoeff_eq]; exact hb_lin n k hk1 hk2)
    hH2 hH1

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
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    (∀ κ' : ℝ, 0 ≤ κ' → κ' < κ →
      MeasureTheory.Integrable (fun ω : ℝ ↦ Real.exp ((β / 2 + κ') * |ω|)) μ ∧
      ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂μ ≤
        2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))) ∧
    ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ :=
  KrylovChaos.theorem_1_2a_concrete_family_exp_bound hr hJ hβ hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak

theorem theorem_1_2a_majorana_family_holoStrip {r sW : ℕ} (hr : 2 ≤ r)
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
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    (∀ κ' : ℝ, 0 ≤ κ' → κ' < κ →
      MeasureTheory.Integrable (fun ω : ℝ ↦ Real.exp ((β / 2 + κ') * |ω|)) μ ∧
      ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂μ ≤
        2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))) ∧
    ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ :=
  KrylovChaos.theorem_1_2a_majorana_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak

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
    (hW_norm_W : ∀ N, concreteGibbsWightmanNormSq (hH N) β (W N) = 1)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Filter.Tendsto
      (fun N ↦ concreteLanczosCoeff (hH N) β (W N) k)
      Filter.atTop (nhds (b_inf k))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b_inf k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) :=
  KrylovChaos.theorem_1_2b_concrete_qubit_family_rate_bound_nonneg_beta hr hJ hβ hCW
    E hcard h hsupp hH hsite U₀ hU₀ W hWherm hW hW_norm hW_norm_W μ hweak b_inf hb_pos
    (fun k ↦ (hb_tend k).congr (fun N ↦ concreteLanczosCoeff_eq (hH N) β (W N) k))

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
    (hW_norm_W : ∀ n, concreteGibbsWightmanNormSq (hH n) β (W n) = 1)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Filter.Tendsto
      (fun n ↦ concreteLanczosCoeff (hH n) β (W n) k)
      Filter.atTop (nhds (b_inf k))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b_inf k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) :=
  KrylovChaos.theorem_1_2b_majorana_family_rate_bound_nonneg_beta hr hJ hβ hCW
    E hcard h hsupp hH hsite U₀ hU₀ W hWherm hW hW_norm hW_norm_W μ hweak b_inf hb_pos
    (fun k ↦ (hb_tend k).congr (fun n ↦ concreteLanczosCoeff_eq (hH n) β (W n) k))

theorem theorem_1_2c_concrete_eq_1_15_even_tau {N : ℕ} {H W V : QubitOp N}
    (hH : H.IsHermitian) (hW : W.IsHermitian) (hV : V.IsHermitian) (β t τ : ℝ) :
    let z : ℂ := (t : ℂ) + Complex.I * (τ : ℂ)
    ‖concreteOTOC hH β W V z‖ ≤
      min ((opNorm V) ^ 2 * (concreteWightmanAutocorr hH β W (2 * Complex.I * (τ : ℂ))).re)
        (min ((opNorm W) ^ 2 * (concreteWightmanAutocorr hH β V (2 * Complex.I * (τ : ℂ))).re)
          (concreteTimeOrderedT hH β W V t τ)) := by
  simp_rw [concreteWightmanAutocorr_two_I_tau_re_eq]
  exact KrylovChaos.theorem_1_2c_concrete_eq_1_15_even_tau hH hW hV β t τ

theorem theorem_1_2c_thermo_limit_otoc_strip_three_way {r sW sV : ℕ} (hr : 2 ≤ r)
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
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Filter.Tendsto (fun N ↦ concreteOTOC (hH N) β (W N) (V N) (t : ℂ))
      Filter.atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let S : ℝ := β / 4 + κ / 2
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | |z.im| < S} ∧
      (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
      TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F Filter.atTop
        {z : ℂ | |z.im| < S} ∧
      (∀ (t τ : ℝ), |τ| < S →
        ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
          min (Filter.liminf (fun N ↦ (opNorm (V N)) ^ 2 *
                (concreteWightmanAutocorr (hH N) β (W N) (2 * Complex.I * (τ : ℂ))).re) Filter.atTop)
            (min (Filter.liminf (fun N ↦ (opNorm (W N)) ^ 2 *
                  (concreteWightmanAutocorr (hH N) β (V N) (2 * Complex.I * (τ : ℂ))).re) Filter.atTop)
              (Filter.liminf (fun N ↦ concreteTimeOrderedT (hH N) β (W N) (V N) t τ) Filter.atTop))) := by
  simp_rw [concreteWightmanAutocorr_two_I_tau_re_eq]
  exact KrylovChaos.theorem_1_2c_thermo_limit_otoc_strip_three_way hr hJ hβ hCW hCV E hcard h hsupp hH hsite
    U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm F_real hreal_lim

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
    (μ_W μ_V : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ_W]
    [MeasureTheory.IsFiniteMeasure μ_V]
    (hweakW : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ_W)))
    (hweakV : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (V N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ_V)))
    (φ : ℕ → ℕ)
    (hshift_unif : ∀ R : ℝ, 0 < R →
      (R : EReal) < halfEReal (max (holoStripHalfWidth μ_W) (holoStripHalfWidth μ_V)) →
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        (concreteWightmanAutocorr (hH (φ k)) β (W (φ k)) (2 * Complex.I * (τ : ℂ))).re ≤ B) ∨
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        (concreteWightmanAutocorr (hH (φ k)) β (V (φ k)) (2 * Complex.I * (τ : ℂ))).re ≤ B))
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Filter.Tendsto (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) (t : ℂ))
      Filter.atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let rW : EReal := holoStripHalfWidth μ_W
    let rV : EReal := holoStripHalfWidth μ_V
    let S_OTOC : EReal := halfEReal (max rW rV)
    let F : ℂ → ℂ := fun z ↦ Filter.limUnder Filter.atTop (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z)
    ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC ∧
    DifferentiableOn ℂ F (stripEReal S_OTOC) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F Filter.atTop
      (stripEReal S_OTOC) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_OTOC →
      ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) ≤
        min (Filter.liminf (fun k ↦ (((opNorm (V (φ k))) ^ 2 *
              (concreteWightmanAutocorr (hH (φ k)) β (W (φ k)) (2 * Complex.I * (τ : ℂ))).re : ℝ) : EReal)) Filter.atTop)
          (min (Filter.liminf (fun k ↦ (((opNorm (W (φ k))) ^ 2 *
                (concreteWightmanAutocorr (hH (φ k)) β (V (φ k)) (2 * Complex.I * (τ : ℂ))).re : ℝ) : EReal)) Filter.atTop)
            (Filter.liminf (fun k ↦ ((concreteTimeOrderedT (hH (φ k)) β (W (φ k)) (V (φ k)) t τ : ℝ) : EReal)) Filter.atTop))) := by
  simp_rw [concreteWightmanAutocorr_two_I_tau_re_eq] at hshift_unif ⊢
  exact KrylovChaos.theorem_1_2c_general_otoc_strip_complete hr hJ hβ hCW hCV E hcard h hsupp hH hsite
    U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm μ_W μ_V hweakW hweakV
    φ hshift_unif F_real hreal_lim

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
    (hreal_lim : ∀ t : ℝ, Filter.Tendsto (fun n ↦ concreteOTOC (hH n) β (W n) (V n) (t : ℂ))
      Filter.atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let S : ℝ := β / 4 + κ / 2
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | |z.im| < S} ∧
      (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ concreteOTOC (hH n) β (W n) (V n) z) F Filter.atTop
        {z : ℂ | |z.im| < S} ∧
      (∀ (t τ : ℝ), |τ| < S →
        ‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ ≤
          min (Filter.liminf (fun n ↦ (opNorm (V n)) ^ 2 *
                (concreteWightmanAutocorr (hH n) β (W n) (2 * Complex.I * (τ : ℂ))).re) Filter.atTop)
            (min (Filter.liminf (fun n ↦ (opNorm (W n)) ^ 2 *
                  (concreteWightmanAutocorr (hH n) β (V n) (2 * Complex.I * (τ : ℂ))).re) Filter.atTop)
              (Filter.liminf (fun n ↦ concreteTimeOrderedT (hH n) β (W n) (V n) t τ) Filter.atTop))) := by
  simp_rw [concreteWightmanAutocorr_two_I_tau_re_eq]
  exact KrylovChaos.theorem_1_2c_majorana_thermo_limit_otoc_strip_three_way hr hJ hβ hCW hCV E hcard h hsupp
    hH hsite U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm F_real hreal_lim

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
    (μ_W μ_V : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ_W] [MeasureTheory.IsFiniteMeasure μ_V]
    (hweakW : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ_W)))
    (hweakV : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (V n)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ_V)))
    (φ : ℕ → ℕ)
    (hshift_unif : ∀ R : ℝ, 0 < R →
      (R : EReal) < halfEReal (max (holoStripHalfWidth μ_W) (holoStripHalfWidth μ_V)) →
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        (concreteWightmanAutocorr (hH (φ k)) β (W (φ k)) (2 * Complex.I * (τ : ℂ))).re ≤ B) ∨
      (∃ B : ℝ, ∀ k, ∀ τ : ℝ, |τ| ≤ R →
        (concreteWightmanAutocorr (hH (φ k)) β (V (φ k)) (2 * Complex.I * (τ : ℂ))).re ≤ B))
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Filter.Tendsto (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) (t : ℂ))
      Filter.atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let rW : EReal := holoStripHalfWidth μ_W
    let rV : EReal := holoStripHalfWidth μ_V
    let S_OTOC : EReal := halfEReal (max rW rV)
    let F : ℂ → ℂ := fun z ↦ Filter.limUnder Filter.atTop (fun k ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z)
    ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC ∧
    DifferentiableOn ℂ F (stripEReal S_OTOC) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun k z ↦ concreteOTOC (hH (φ k)) β (W (φ k)) (V (φ k)) z) F Filter.atTop
      (stripEReal S_OTOC) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_OTOC →
      ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) ≤
        min (Filter.liminf (fun k ↦ (((opNorm (V (φ k))) ^ 2 *
              (concreteWightmanAutocorr (hH (φ k)) β (W (φ k)) (2 * Complex.I * (τ : ℂ))).re : ℝ) : EReal)) Filter.atTop)
          (min (Filter.liminf (fun k ↦ (((opNorm (W (φ k))) ^ 2 *
                (concreteWightmanAutocorr (hH (φ k)) β (V (φ k)) (2 * Complex.I * (τ : ℂ))).re : ℝ) : EReal)) Filter.atTop)
            (Filter.liminf (fun k ↦ ((concreteTimeOrderedT (hH (φ k)) β (W (φ k)) (V (φ k)) t τ : ℝ) : EReal)) Filter.atTop))) := by
  simp_rw [concreteWightmanAutocorr_two_I_tau_re_eq] at hshift_unif ⊢
  exact KrylovChaos.theorem_1_2c_majorana_general_otoc_strip_complete hr hJ hβ hCW hCV E hcard h hsupp
    hH hsite U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm μ_W μ_V hweakW hweakV φ
    hshift_unif F_real hreal_lim

theorem theorem_1_3a_high_temp_eq_1_20 {N r : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite)
    (A : QubitOp N) :
    (concreteGibbsWightmanInner hH β A (concreteQuantumGlauberGen hH β A)).re ≤
      ∑ x : Fin N, concreteGibbsWightmanNormSq hH β (siteSizeOp x A) ∧
    ∑ x : Fin N, concreteGibbsWightmanNormSq hH β (siteSizeOp x A) ≤
      9 * (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re := by
  have hβ' : β ≤ KrylovChaos.highTempBetaWC r Jsite := by
    rwa [show KrylovChaos.highTempBetaWC r Jsite = betaWC r Jsite by
      unfold KrylovChaos.highTempBetaWC betaWC; ring]
  exact KrylovChaos.theorem_1_3a_high_temp_eq_1_20 hr E hne hcard h hsupp hH hJ hsite hβ0 hβ' A

theorem theorem_1_3b_static_high_temp {N r : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite)
    (A : QubitOp N) :
    concreteOtocCW hH β A ≤
      54 * (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re ∧
    concreteOtocI hH β A ≤
      216 * (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re := by
  have hβ' : β ≤ KrylovChaos.highTempBetaWC r Jsite := by
    rwa [show KrylovChaos.highTempBetaWC r Jsite = betaWC r Jsite by
      unfold KrylovChaos.highTempBetaWC betaWC; ring]
  exact KrylovChaos.theorem_1_3b_static_high_temp hr E hne hcard h hsupp hH hJ hsite hβ0 hβ' A

theorem theorem_1_3b_high_temp_clean {N r s₀ : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite)
    {O : QubitOp N} (hO : O.IsHermitian)
    (hOf : O ∈ filtrationSubmodule N s₀)
    (hOnorm : concreteGibbsWightmanNormSq hH β O = 1)
    (t : ℝ) :
    concreteOtocCW hH β (heisenbergEvol hH (t : ℂ) O) ≤
      54 * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity hH β O t + (s₀ : ℝ)) ∧
    concreteOtocI hH β (heisenbergEvol hH (t : ℂ) O) ≤
      216 * (((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity hH β O t + (s₀ : ℝ)) := by
  have hβ' : β ≤ KrylovChaos.highTempBetaWC r Jsite := by
    rwa [show KrylovChaos.highTempBetaWC r Jsite = betaWC r Jsite by
      unfold KrylovChaos.highTempBetaWC betaWC; ring]
  rw [concreteKrylovComplexity_eq]
  exact KrylovChaos.theorem_1_3b_high_temp_clean hr E hne hcard h hsupp hH hJ hsite hβ0 hβ' hO hOf hOnorm t

theorem theorem_1_3c_unified_complete {r s₀ : ℕ} (hr : 2 ≤ r)
    {Jsite β α γ C_O : ℝ}
    (hJ : 0 < Jsite) (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite)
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
    (hO_norm : ∀ N, concreteGibbsWightmanNormSq (hH N) β (O N) = 1)
    (hO_op : ∀ N, opNorm (O N) ≤ C_O)
    (hb_lin : ∀ N n, 1 ≤ n → n ≤ 4 ^ N - 1 →
      concreteLanczosCoeff (hH N) β (O N) n ≤ α * (n : ℝ) + γ)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (O N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ)))
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Filter.Tendsto
      (fun N ↦ concreteLanczosCoeff (hH N) β (O N) k)
      Filter.atTop (nhds (b_inf k)))
    (hb_lim : Filter.Tendsto (fun n : ℕ ↦ b_inf n / (n : ℝ)) Filter.atTop (nhds α)) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    (∀ N ≥ 1, ∀ t : ℝ,
      let K := ((r - 1 : ℕ) : ℝ) * concreteKrylovComplexity (hH N) β (O N) t + (s₀ : ℝ)
      let C₂ := bgDecouplingC2 r s₀ C_O
      concreteMssThermalSize (hH N) β (heisenbergEvol (hH N) (t : ℂ) (O N)) ≤
        216 * K + 24 * Real.sqrt (3 * (1 + C₂)) * Real.sqrt ((N : ℝ) * K) + C₂ * Real.sqrt (N : ℝ)) ∧
    wightmanLyapunovSup hH β O ≤ 2 * α ∧
    mssLyapunovSup hH β O ≤ 2 * α ∧
    2 * α ≤ 2 * Real.pi / (β + 2 * κ) ∧
    (0 < β → 2 * α < 2 * Real.pi / β) := by
  have hβ' : β ≤ KrylovChaos.highTempBetaWC r Jsite := by
    rwa [show KrylovChaos.highTempBetaWC r Jsite = betaWC r Jsite by
      unfold KrylovChaos.highTempBetaWC betaWC; ring]
  have hres := KrylovChaos.theorem_1_3c_unified_complete hr hJ hβ0 hβ' hα hγ
    E hE_ne hE_card h hh_supp hH hH_site U₀ hU₀ O hO hO_supp hO_norm hO_op
    (fun N n hn1 hn2 ↦ by rw [← concreteLanczosCoeff_eq]; exact hb_lin N n hn1 hn2)
    μ hweak b_inf hb_pos
    (fun k ↦ (hb_tend k).congr (fun N ↦ concreteLanczosCoeff_eq (hH N) β (O N) k))
    hb_lim
  refine ⟨fun N hN t ↦ ?_, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  dsimp only
  rw [concreteKrylovComplexity_eq]
  exact hres.1 N hN t

theorem prop_8_1_araki_1d_independent_r_R {N r R : ℕ}
    (E : Finset (Finset (Fin N)))
    (hne : ∀ X ∈ E, X.Nonempty)
    (_hcard : ∀ X ∈ E, X.card ≤ r)
    (hdiam : ∀ X ∈ E, ∀ x ∈ X, ∀ y ∈ X, |(x.val : ℤ) - (y.val : ℤ)| ≤ (R : ℤ))
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {J : ℝ} (hJ : 0 ≤ J)
    (hsite : ∀ y : Fin N, ∑ X ∈ E.filter (fun X ↦ y ∈ X), opNorm (h X) ≤ J)
    (β : ℝ) (A : QubitOp N) :
    concreteOtocCW hH β A ≤ (3 / 2 : ℝ) * (araki1DM β (R + 1) J) ^ 2 *
      (concreteGibbsWightmanInner hH β A (concreteQuantumGlauberGen hH β A)).re ∧
    (concreteGibbsWightmanInner hH β A (concreteQuantumGlauberGen hH β A)).re ≤
      ∑ x : Fin N, concreteGibbsWightmanNormSq hH β (siteSizeOp x A) ∧
    (∀ C_RP : ℝ,
      (concreteGibbsWightmanInner hH β A (concreteQuantumGlauberGen hH β A)).re ≤
        C_RP * (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re →
      concreteOtocCW hH β A ≤ (3 / 2 : ℝ) * (araki1DM β (R + 1) J) ^ 2 * C_RP *
        (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re) :=
  KrylovChaos.prop_8_1_araki_1d_independent_r_R E hne _hcard hdiam h hsupp hH hJ hsite β A

theorem prop_8_3_ising_explicit_eq_8_4_cosh {N Δ : ℕ} {β H_max : ℝ} (hβ : 0 ≤ β) (hHmax : 0 ≤ H_max)
    (J : Fin N → Fin N → ℝ) (hfield : Fin N → ℝ)
    (hdeg : ∀ i : Fin N,
      (∑ e : IsingEdge N,
        if J e.1.1 e.1.2 ≠ 0 then
          ((if e.1.1 = i then (1 : ℝ) else 0) + (if e.1.2 = i then (1 : ℝ) else 0))
        else 0) ≤ (Δ : ℝ))
    (hloc : ∀ i : Fin N,
      |hfield i| +
        ∑ e : IsingEdge N,
          ((if e.1.1 = i then |J e.1.1 e.1.2| else 0) + (if e.1.2 = i then |J e.1.1 e.1.2| else 0)) ≤ H_max)
    (f : SpinConfig N → ℝ) :
    glauberDirichlet (isingGibbsMeasure β J hfield) f ≤
      (Real.cosh (β * H_max + ((Δ : ℝ) / 2) * Real.log 2)) ^ 2 *
        degreeFiltrationQ (isingGibbsMeasure β J hfield) f :=
  KrylovChaos.prop_8_3_ising_explicit_eq_8_4_cosh hβ hHmax J hfield hdeg hloc f

theorem prop_9_1_part1_infinite_vol_entire (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂(gaussianSmearedMeasure μ σ)) ∧
    holoStripHalfWidth (gaussianSmearedMeasure μ σ) = ⊤ :=
  KrylovChaos.prop_9_1_part1_infinite_vol_entire μ hσ

theorem prop_9_1_part1_spectral_measure_eq_gaussian {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    {β σ : ℝ} (hσ : 0 < σ) (W₀ : QubitOp N) :
    concreteWightmanSpectralMeasure hH β (gaussianSmearBochner hH σ W₀) =
      gaussianSmearedMeasure (concreteWightmanSpectralMeasure hH β W₀) σ :=
  KrylovChaos.prop_9_1_part1_spectral_measure_eq_gaussian hH hσ W₀

theorem prop_9_1_part1_concrete_gaussian_lanczos_rate
    {β σ C₀ : ℝ} (hσ : 0 < σ) (hC₀ : 0 ≤ C₀)
    (H W₀ : (N : ℕ) → QubitOp N)
    (hH : ∀ N, (H N).IsHermitian) (hW₀ : ∀ N, (W₀ N).IsHermitian)
    (hW₀_norm : ∀ N, concreteGibbsWightmanNormSq (hH N) β (W₀ N) ≤ C₀)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Filter.Tendsto (fun N ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH N) β (W₀ N)))
        Filter.atTop (nhds (∫ ω, f ω ∂μ)))
    (hZ : 0 < (gaussianSmearedMeasure μ σ Set.univ).toReal)
    (b_inf : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b_inf k)
    (hb_tend : ∀ k : ℕ, Filter.Tendsto
      (fun N ↦ concreteLanczosCoeff (hH N) β (gaussianSmearBochner (hH N) σ (W₀ N)) k)
      Filter.atTop (nhds (b_inf k))) :
    (∀ n : ℕ, 1 ≤ n →
      let C' : ℝ := (μ Set.univ).toReal / (gaussianSmearedMeasure μ σ Set.univ).toReal
      (∏ k ∈ Finset.range n, b_inf (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ)) ∧
    Filter.liminf (fun n : ℕ ↦ ((b_inf n / (n : ℝ) : ℝ) : EReal)) Filter.atTop = 0 :=
  KrylovChaos.prop_9_1_part1_concrete_gaussian_lanczos_rate hσ hC₀ H W₀ hH hW₀ hW₀_norm
    μ hweak hZ b_inf hb_pos
    (fun k ↦ (hb_tend k).congr
      (fun N ↦ concreteLanczosCoeff_eq (hH N) β (gaussianSmearBochner (hH N) σ (W₀ N)) k))

theorem prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO
    {β σ lamL F_d M_bound : ℝ} (hσ : 0 < σ) (hlam : 0 < lamL) (hM : 0 ≤ M_bound)
    (N : ℝ → ℕ) (H W₀ V : (ε : ℝ) → QubitOp (N ε))
    (hH : ∀ ε, (H ε).IsHermitian)
    (hW₀ : ∀ ε, (W₀ ε).IsHermitian) (hV : ∀ ε, (V ε).IsHermitian)
    (t Δt C_R : ℝ → ℝ)
    (hΔ_tend : Filter.Tendsto Δt (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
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
      (fun ε ↦ ε * Real.exp (lamL * t ε)) :=
  KrylovChaos.prop_9_1_part1_concrete_2d_otoc_scrambling_window_complex_isLittleO hσ hlam hM N H W₀ V hH
    hW₀ hV t Δt C_R hΔ_tend hCR_nn hCR_o htail_o hF_bdd hF_win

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
      ((N : ℝ) - 1) / 4 + (2 : ℝ) ^ (-(((N : ℝ) + 1) / 2)) :=
  KrylovChaos.prop_9_1_part2_bimodal_exact_eq_9_2 hN

theorem prop_9_1_part2_eq91_violates_H2_eventually {δ C₁ C₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ N₀ : ℕ, ∃ hN₀ : 2 ≤ N₀, ∀ (N : ℕ) (hN : N₀ ≤ N) (ε : ℝ) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4),
      C₁ * (1 : ℝ) + C₂ * (N : ℝ) ^ δ * (1 : ℝ) ^ (1 - δ) <
        eq91BimodalLambdaMSS N ⟨0, by omega⟩ ε 1 :=
  KrylovChaos.prop_9_1_part2_eq91_violates_H2_eventually hδ0 hδ1 hC₁ hC₂

theorem prop_9_1_part3_doubleWell_end_to_end_eq_9_3 {D : ℕ} (hD : 4 ≤ D) :
    ∃ (Ep Em : ℝ → ℝ) (φp φm : ℝ → (Fin D → ℝ)),
      (∀ E_B : ℝ, 2 < E_B →
        doubleWellTridiag D E_B *ᵥ φp E_B = Ep E_B • φp E_B ∧
        doubleWellTridiag D E_B *ᵥ φm E_B = Em E_B • φm E_B ∧
        parityMat D *ᵥ φp E_B = φp E_B ∧
        parityMat D *ᵥ φm E_B = -(φm E_B) ∧
        (∑ j : Fin D, φp E_B j ^ 2 = 1) ∧
        (∑ j : Fin D, φm E_B j ^ 2 = 1) ∧
        0 < φp E_B ⟨0, by omega⟩ ∧
        0 < φm E_B ⟨0, by omega⟩ ∧
        -(1 / (E_B - 2)) ≤ Ep E_B ∧ Ep E_B ≤ 0 ∧
        -(1 / (E_B - 2)) ≤ Em E_B ∧ Em E_B ≤ 0 ∧
        Ep E_B ≠ Em E_B) ∧
      (let ψ0Real : ℝ → Fin D → ℝ := fun E_B j ↦ (φp E_B j + φm E_B j) / Real.sqrt 2
       let K1Real : ℝ → Fin D → ℝ := fun E_B j ↦ (φp E_B j - φm E_B j) / Real.sqrt 2
       let ψ0 : ℝ → Fin D → ℂ := fun E_B j ↦ ((ψ0Real E_B j : ℝ) : ℂ)
       let tStar : ℝ → ℝ := fun E_B ↦ Real.pi / |Em E_B - Ep E_B|
       let ψT : ℝ → Fin D → ℂ := fun E_B j ↦
          (Complex.exp (-Complex.I * (Ep E_B : ℂ) * (tStar E_B : ℂ)) * (φp E_B j : ℂ) +
           Complex.exp (-Complex.I * (Em E_B : ℂ) * (tStar E_B : ℂ)) * (φm E_B j : ℂ)) /
            (Real.sqrt 2 : ℂ)
       let K1 : ℝ → Fin D → ℂ := fun E_B j ↦ ((K1Real E_B j : ℝ) : ℂ)
       let K_fn : ℝ → ℝ := fun E_B ↦ ‖∑ j : Fin D, star (K1 E_B j) * ψT E_B j‖ ^ 2
       let Qexp : (Fin D → ℂ) → ℝ := fun ψ ↦ ∑ j : Fin D, (j.val : ℝ) * ‖ψ j‖ ^ 2
       let Q2exp : (Fin D → ℂ) → ℝ := fun ψ ↦ ∑ j : Fin D, (j.val : ℝ) ^ 2 * ‖ψ j‖ ^ 2
       let σ0_fn : ℝ → ℝ := fun E_B ↦ Real.sqrt (Q2exp (ψ0 E_B) - Qexp (ψ0 E_B) ^ 2)
       let ΔQ_fn : ℝ → ℝ := fun E_B ↦ Qexp (ψT E_B) - Qexp (ψ0 E_B)
       (∀ E_B : ℝ, 2 < E_B →
         let a₀ : ℝ := (Ep E_B + Em E_B) / 2
         let b₁ : ℝ := (Ep E_B - Em E_B) / 2
         b₁ ≠ 0 ∧
         dotProduct (ψ0Real E_B) (ψ0Real E_B) = 1 ∧
         dotProduct (K1Real E_B) (K1Real E_B) = 1 ∧
         dotProduct (ψ0Real E_B) (K1Real E_B) = 0 ∧
         doubleWellTridiag D E_B *ᵥ ψ0Real E_B = a₀ • ψ0Real E_B + b₁ • K1Real E_B ∧
         doubleWellTridiag D E_B *ᵥ K1Real E_B = b₁ • ψ0Real E_B + a₀ • K1Real E_B) ∧
       (∀ E_B : ℝ, 2 < E_B → K_fn E_B = 1) ∧
       (∀ E_B : ℝ, 4 ≤ E_B →
         σ0_fn E_B ^ 2 ≤ (D : ℝ) ^ 2 * (24 + 16 * (D : ℝ)) / E_B ^ 2 ∧
         ((D : ℝ) - 1) - ΔQ_fn E_B ≤ 2 * (D : ℝ) * (24 + 16 * (D : ℝ)) / E_B ^ 2) ∧
       Filter.Tendsto σ0_fn Filter.atTop (nhds 0) ∧
       Filter.Tendsto ΔQ_fn Filter.atTop (nhds ((D : ℝ) - 1)) ∧
       Filter.Tendsto (fun E_B : ℝ ↦ ΔQ_fn E_B / (K_fn E_B + σ0_fn E_B * Real.sqrt (K_fn E_B)))
         Filter.atTop (nhds ((D : ℝ) - 1))) := by
  let Ep : ℝ → ℝ := fun E_B ↦ if h : 2 < E_B then (KrylovChaos.doubleWellGround hD h).Ep else 0
  let Em : ℝ → ℝ := fun E_B ↦ if h : 2 < E_B then (KrylovChaos.doubleWellGround hD h).Em else 1
  let φp : ℝ → (Fin D → ℝ) := fun E_B ↦ if h : 2 < E_B then (KrylovChaos.doubleWellGround hD h).φp else 0
  let φm : ℝ → (Fin D → ℝ) := fun E_B ↦ if h : 2 < E_B then (KrylovChaos.doubleWellGround hD h).φm else 0
  refine ⟨Ep, Em, φp, φm, ?_, ?_⟩
  · intro E_B hEB
    simp only [Ep, Em, φp, φm, dif_pos hEB]
    let P := KrylovChaos.doubleWellGround hD hEB
    exact ⟨P.heig_p, P.heig_m, P.hpar_p, P.hpar_m, P.hnorm_p, P.hnorm_m,
      P.hpos_p, P.hpos_m, P.hEp_ge, P.hEp_le, P.hEm_ge, P.hEm_le, P.hne⟩
  · have hmain := KrylovChaos.prop_9_1_part3_doubleWell_end_to_end_eq_9_3 hD
    have hK_eq : ∀ E_B : ℝ, ∀ hEB : 2 < E_B,
        ‖∑ j : Fin D, star ((((φp E_B j - φm E_B j) / Real.sqrt 2 : ℝ) : ℂ)) *
          ((Complex.exp (-Complex.I * (Ep E_B : ℂ) * ((Real.pi / |Em E_B - Ep E_B| : ℝ) : ℂ)) * (φp E_B j : ℂ) +
            Complex.exp (-Complex.I * (Em E_B : ℂ) * ((Real.pi / |Em E_B - Ep E_B| : ℝ) : ℂ)) * (φm E_B j : ℂ)) /
              (Real.sqrt 2 : ℂ))‖ ^ 2 =
          KrylovChaos.doubleWellKrylovK hD hEB (KrylovChaos.doubleWellTunnelTime hD hEB) := by
      intro E_B hEB
      have hL := (KrylovChaos.doubleWell_krylov_complexity_from_lanczos hD hEB
        (KrylovChaos.doubleWellTunnelTime hD hEB)).2
      simpa only [Ep, Em, φp, φm, dif_pos hEB, zero_mul, one_mul, zero_add,
        KrylovChaos.vecInner, KrylovChaos.doubleWellPsiEvol,
        KrylovChaos.doubleWellK1, KrylovChaos.doubleWellTunnelTime, RCLike.star_def] using hL
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro E_B hEB
      have hLan := hmain.1 E_B hEB
      simpa only [Ep, Em, φp, φm, dif_pos hEB,
        KrylovChaos.doubleWellPsi0Real, KrylovChaos.doubleWellK1Real] using
        ⟨hLan.1, hLan.2.1, hLan.2.2.1, hLan.2.2.2.1, hLan.2.2.2.2.1, hLan.2.2.2.2.2.1⟩
    · intro E_B hEB
      rw [hK_eq E_B hEB]
      have hK := hmain.2.1 E_B hEB
      dsimp only at hK
      rw [dif_pos hEB] at hK
      exact hK
    · intro E_B hEB4
      have hEB : 2 < E_B := by linarith
      have hr := hmain.2.2.1 E_B hEB4
      simpa only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellSigma0,
        KrylovChaos.doubleWellDeltaQ, KrylovChaos.doubleWellPsiEvol,
        KrylovChaos.doubleWellPsi0, KrylovChaos.doubleWellTunnelTime,
        KrylovChaos.doubleWellQExp, KrylovChaos.doubleWellQ2Exp] using hr
    · refine hmain.2.2.2.1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellSigma0,
        KrylovChaos.doubleWellPsi0, KrylovChaos.doubleWellQExp, KrylovChaos.doubleWellQ2Exp]
    · refine hmain.2.2.2.2.1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellDeltaQ,
        KrylovChaos.doubleWellPsiEvol, KrylovChaos.doubleWellPsi0,
        KrylovChaos.doubleWellTunnelTime, KrylovChaos.doubleWellQExp]
    · refine hmain.2.2.2.2.2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      rw [hK_eq E_B hEB]
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellDeltaQ,
        KrylovChaos.doubleWellSigma0,
        KrylovChaos.doubleWellPsiEvol, KrylovChaos.doubleWellPsi0,
        KrylovChaos.doubleWellTunnelTime, KrylovChaos.doubleWellQExp,
        KrylovChaos.doubleWellQ2Exp]
