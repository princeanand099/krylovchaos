/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import KrylovChaos

/-!
# Verified Solution for `KrylovChaos` (`comparator` Solution)

Discharges all 54 locked headline theorems in `Challenge.lean` directly from `KrylovChaos`
strictly on Mathlib `v4.35.0` with zero external literature hypotheses.
-/

open ChallengeDefs Matrix

theorem theorem_1_1a_finite_tail {Nmax : ℕ} {α γ θ₀ : ℝ}
    (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hθ₀ : 0 < θ₀)
    (hb0 : b 0 = 0) (hbN : b (Nmax + 1) = 0)
    (hb_nn : ∀ n, 1 ≤ n → n ≤ Nmax → 0 ≤ b n)
    (hb_lin : ∀ n, 1 ≤ n → n ≤ Nmax → b n ≤ α * (n : ℝ) + γ)
    (hode : ∀ n ≤ Nmax, ∀ t, HasDerivAt (φ n) (b n * φ (n - 1) t - b (n + 1) * φ (n + 1) t) t)
    (hinit : ∀ n ≤ Nmax, φ n 0 = if n = 0 then 1 else 0)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ m ∈ (Finset.range (Nmax + 1)).filter (fun m ↦ n ≤ m), (φ m t) ^ 2) ≤
      Real.exp ((1 / 2 + γ / α) * θ₀) *
        Real.exp (-4 * Real.tanh (θ₀ / 4) * (n : ℝ) * Real.exp (-2 * α * t)) :=
  KrylovChaos.theorem_1_1a_finite_tail b φ hα hγ hθ₀ hb0 hbN hb_nn hb_lin hode hinit n t ht

theorem theorem_1_1a_finite_complexity {Nmax : ℕ} {α γ θ₀ : ℝ}
    (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hθ₀ : 0 < θ₀)
    (hb0 : b 0 = 0) (hbN : b (Nmax + 1) = 0)
    (hb_nn : ∀ n, 1 ≤ n → n ≤ Nmax → 0 ≤ b n)
    (hb_lin : ∀ n, 1 ≤ n → n ≤ Nmax → b n ≤ α * (n : ℝ) + γ)
    (hode : ∀ n ≤ Nmax, ∀ t, HasDerivAt (φ n) (b n * φ (n - 1) t - b (n + 1) * φ (n + 1) t) t)
    (hinit : ∀ n ≤ Nmax, φ n 0 = if n = 0 then 1 else 0)
    (t : ℝ) (ht : 0 ≤ t) :
    finiteKrylovComplexity Nmax φ t ≤
      (Real.exp ((1 / 2 + γ / α) * θ₀) / (4 * Real.exp 1 * Real.tanh (θ₀ / 4))) *
        Real.exp (2 * α * t) :=
  KrylovChaos.theorem_1_1a_finite_complexity b φ hα hγ hθ₀ hb0 hbN hb_nn hb_lin hode hinit t ht

theorem theorem_1_1a_infinite_tail_and_complexity {α γ θ₀ : ℝ}
    (φ : ℕ → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hθ₀ : 0 < θ₀)
    (t : ℝ) (ht : 0 ≤ t)
    (hfatou : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      Real.exp (charTheta α θ₀ t * (m : ℝ)) * (φ m t) ^ 2 ≤
      Real.exp ((1 / 2 + γ / α) * θ₀)) :
    (∀ n : ℕ, ∑' m : ℕ, (φ (n + m) t) ^ 2 ≤
      Real.exp ((1 / 2 + γ / α) * θ₀) *
        Real.exp (-4 * Real.tanh (θ₀ / 4) * (n : ℝ) * Real.exp (-2 * α * t))) ∧
    (∑' n : ℕ, (n : ℝ) * (φ n t) ^ 2 ≤
      (Real.exp ((1 / 2 + γ / α) * θ₀) / (4 * Real.exp 1 * Real.tanh (θ₀ / 4))) *
        Real.exp (2 * α * t)) :=
  KrylovChaos.theorem_1_1a_infinite_tail_and_complexity φ hα hγ hθ₀ t ht hfatou

theorem theorem_1_1a_infinite_chain_complete (b : ℕ → ℝ) {α γ : ℝ}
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
      Filter.limsup (fun t : ℝ ↦ Real.log (∑' m : ℕ, (m : ℝ) * (φ m t) ^ 2) / t) Filter.atTop ≤ 2 * α :=
  ⟨KrylovChaos.realInfiniteKrylovWavefn b,
   KrylovChaos.theorem_1_1a_infinite_chain_complete b hα hγ hb0 hb_nn hb_lin⟩

theorem prop_4_1_krylov_filtration {E : Type*} [AddCommGroup E] [Module ℂ E]
    {N r s₀ : ℕ} (hr : 1 ≤ r)
    (V : ℕ → Submodule ℂ E) (hV_mono : Monotone V)
    (L : E →ₗ[ℂ] E) (hL : ∀ s x, x ∈ V s → L x ∈ V (min N (s + (r - 1))))
    (O : ℕ → E) (hO0 : O 0 ∈ V (min N s₀))
    (hstep : ∀ n, ∃ a b : ℂ, O (n + 1) = a • L (O n) + (if n = 0 then 0 else b • O (n - 1))) :
    ∀ n : ℕ, O n ∈ V (min N (s₀ + (r - 1) * n)) :=
  KrylovChaos.prop_4_1_krylov_filtration hr V hV_mono L hL O hO0 hstep

theorem prop_4_3_product_state_static_bound {N s : ℕ} {mmax : ℝ}
    (m : Fin N → ℝ) (hm_le : ∀ x, |m x| ≤ mmax) (hmmax : mmax < 1)
    (c : (Fin N → Fin 4) → ℂ)
    (hsupp : ∀ a, s < stringWeight a → c a = 0)
    (hnorm : ∑ a : Fin N → Fin 4, ‖c a‖ ^ 2 = 1) :
    (∑ x : Fin N, ∑ a : Fin N → Fin 4, ∑ b : Fin N → Fin 4,
      if ∀ y : Fin N, y ≠ x → a y = b y then
        (star (c a) * c b).re * singleSiteM (m x) (a x) (b x)
      else 0) ≤
    (s : ℝ) + mmax * Real.sqrt ((N : ℝ) * (s : ℝ)) :=
  KrylovChaos.prop_4_3_product_state_static_bound m hm_le hmmax c hsupp hnorm

theorem theorem_1_2a_laplace_identity {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (WabsSq : ι → ι → ℝ) (Z β κ' : ℝ) :
    Z⁻¹ * ∑ a : ι, ∑ b : ι,
      Real.exp (-(β / 2) * (E a + E b)) * WabsSq a b * Real.exp ((β / 2 + κ') * (E a - E b)) =
    Z⁻¹ * ∑ a : ι, ∑ b : ι,
      Real.exp (-β * E b) * Real.exp (κ' * (E a - E b)) * WabsSq a b :=
  KrylovChaos.theorem_1_2a_laplace_identity E WabsSq Z β κ'

theorem theorem_1_2a_even_exp_moment {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (w : ι → ι → ℝ) (τ : ℝ)
    (hw_nn : ∀ a b, 0 ≤ w a b) (hw_sym : ∀ a b, w a b = w b a) :
    (∑ a : ι, ∑ b : ι, w a b * Real.exp (τ * |E a - E b|)) ≤
    2 * (∑ a : ι, ∑ b : ι, w a b * Real.exp (τ * (E a - E b))) :=
  KrylovChaos.theorem_1_2a_even_exp_moment E w τ hw_nn hw_sym

theorem theorem_1_2b_lanczos_rate_bound {N₀ : ℕ} {W₀ α₁ rW : ℝ}
    (μ : ℕ → ℝ) (hW₀ : 0 < W₀) (hα₁ : 0 < α₁) (hrW : 0 < rW)
    (hlower : ∀ n > N₀,
      (2 * W₀ / Real.pi) * ((2 * n - 2 * N₀).factorial : ℝ) *
        (2 * α₁ / Real.pi) ^ (2 * n - 2 * N₀) ≤ μ n)
    (hupper : ∀ δ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (μ n / ((2 * n).factorial : ℝ)) ^ ((1 : ℝ) / (2 * (n : ℝ))) ≤ 1 / rW + δ) :
    2 * α₁ ≤ Real.pi / rW :=
  KrylovChaos.theorem_1_2b_lanczos_rate_bound μ hW₀ hα₁ hrW hlower hupper

theorem theorem_1_2b_rate_chain {α β κ rW : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (hrW : β / 2 + κ ≤ rW)
    (hbound : 2 * α ≤ Real.pi / rW) :
    2 * α ≤ 2 * Real.pi / (β + 2 * κ) ∧ 2 * Real.pi / (β + 2 * κ) < 2 * Real.pi / β :=
  KrylovChaos.theorem_1_2b_rate_chain hβ hκ hrW hbound

theorem theorem_1_2c_otoc_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B V : Matrix ι ι ℂ) (hV : Vᴴ = V) (vNormSq : ℝ)
    (hV_bound : ∀ x : ι → ℂ,
      (∑ i : ι, ∑ j : ι, star (x i) * (V * V) i j * x j).re ≤
        vNormSq * ∑ i : ι, ‖x i‖ ^ 2) :
    ‖Matrix.trace ((B * V) * (B * V))‖ ≤ (Matrix.trace (Bᴴ * B * (V * V))).re ∧
    (Matrix.trace (Bᴴ * B * (V * V))).re ≤ vNormSq * hsNormSq B :=
  KrylovChaos.theorem_1_2c_otoc_dominance B V hV vNormSq hV_bound

theorem theorem_1_3b_constants {r : ℕ} {β Jsite : ℝ}
    (hr : 2 ≤ r) (hJ : 0 < Jsite) (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite) :
    (3 / 2 : ℝ) * (1 - β / (4 * invLocalityScale r Jsite))⁻¹ ^ 2 * 9 < 54 ∧
    2 * β * (3 : ℝ) ^ (r - 1) * Real.exp 1 * (r : ℝ) * Jsite ≤ 1 / 2 ∧
    (3 / 8 : ℝ) * (24 : ℝ) ^ 2 = 216 :=
  by
    have hβ' : β ≤ KrylovChaos.betaWC r Jsite := by
      simp only [betaWC, KrylovChaos.betaWC] at hβ ⊢
      have hden : (4 : ℝ) * (6 : ℝ) ^ r * Real.exp 2 * (r : ℝ) * Jsite =
          4 * Real.exp 2 * (r : ℝ) * (6 : ℝ) ^ r * Jsite := by ring
      rwa [← hden]
    have h := KrylovChaos.theorem_1_3b_constants hr hJ hβ0 hβ'
    simpa only [invLocalityScale, KrylovChaos.invLocalityScale] using h

theorem lemma_8_2_hubbard_stratonovich_identity {u s z₁ z₂ : ℝ} (hu : 0 ≤ u)
    (hs : s = 1 ∨ s = -1) (hz₁ : z₁ = 1 ∨ z₁ = -1) (hz₂ : z₂ = 1 ∨ z₂ = -1) :
    Real.exp (u * (s * z₁ * z₂)) =
    Real.exp (-u) * (1 / 2 : ℝ) *
      (Real.exp (hsPhi u * (z₁ + s * z₂)) + Real.exp (-(hsPhi u * (z₁ + s * z₂)))) :=
  KrylovChaos.lemma_8_2_hubbard_stratonovich_identity hu hs hz₁ hz₂

theorem prop_8_3_product_bernoulli_reverse_poincare {N : ℕ} {Φmax : ℝ}
    (h : Fin N → ℝ) (hh : ∀ i, |h i| ≤ Φmax)
    (fhat : Finset (Fin N) → ℝ) :
    (∑ i : Fin N, (1 - (Real.tanh (h i)) ^ 2)⁻¹ *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ i ∈ S), (fhat S) ^ 2) ≤
    (Real.cosh Φmax) ^ 2 *
      ∑ k ∈ Finset.range N,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ k < S.card), (fhat S) ^ 2 :=
  KrylovChaos.prop_8_3_product_bernoulli_reverse_poincare h hh fhat

theorem prop_9_1_no_linear_lower_bound {C' σ : ℝ} (b : ℕ → ℝ)
    (hC' : 0 < C') (hσ : 0 < σ) (hb_pos : ∀ (k : ℕ), 1 ≤ k → 0 < b k)
    (hprod : ∀ (n : ℕ), 1 ≤ n → ∏ k ∈ Finset.Icc 1 n, (b k) ^ 2 ≤
      C' * ((n : ℝ) / (Real.exp 1 * σ ^ 2)) ^ n) :
    ¬ (∃ α > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (k : ℕ), N₀ ≤ k → α * (k : ℝ) ≤ b k) :=
  KrylovChaos.prop_9_1_no_linear_lower_bound b hC' hσ hb_pos hprod

theorem lemma_B_1_neumann_tail_sum {d : ℕ} {EB : ℝ} (hd : 1 ≤ d) (hEB : 2 < EB) :
    Real.sqrt 2 * (∑' m : ℕ, (2 : ℝ) ^ (d - 1 + m) / EB ^ (d - 1 + m + 1)) =
    (Real.sqrt 2 / (EB - 2)) * (2 / EB) ^ (d - 1) :=
  KrylovChaos.lemma_B_1_neumann_tail_sum hd hEB

theorem lemma_B_1_bulk_eigenvalues_in_band {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hL := doubleWellTridiag_isHermitian D E_B
    (∀ k : Fin D, hL.eigenvalues k ≤ E_B + 2) ∧
    (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card ≤ 2 ∧
    D - 2 ≤ (Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧
      hL.eigenvalues k ≤ E_B + 2)).card :=
  KrylovChaos.lemma_B_1_bulk_eigenvalues_in_band hD hEB

theorem carleman_deficiency_zero {s : ℝ} (hs : s ≠ 0)
    (b : ℕ → ℝ) (hb0 : b 0 = 0) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hcarl : ¬ Summable (fun n : ℕ ↦ 1 / b (n + 1)))
    (u : ℕ → ℂ) (hu_l2 : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2))
    (heig : ∀ n : ℕ, (b n : ℂ) * u (n - 1) + (b (n + 1) : ℂ) * u (n + 1) =
      (s : ℂ) * Complex.I * u n) :
    ∀ n : ℕ, u n = 0 :=
  KrylovChaos.carleman_deficiency_zero hs b hb0 hb_pos hcarl u hu_l2 heig

theorem kotecky_preiss_convergence {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (hrefl : ∀ γ, incompat γ γ)
    (hsym : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : Γ → ℂ) (a : Γ → ℝ) (Λ₀ : Finset Γ)
    (hkp : ∀ γ ∈ Λ₀,
      ∑ γ' ∈ Λ₀.filter (fun γ' ↦ incompat γ γ'), kpActivity w a γ' ≤ a γ) :
    ∀ Λ ⊆ Λ₀,
      polymerZ incompat w Λ ≠ 0 ∧
      ∀ γ ∈ Λ,
        ‖polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) - 1‖ ≤
          kpActivity w a γ / (1 + kpActivity w a γ) ∧
        ‖polymerZ incompat w (Λ.erase γ) / polymerZ incompat w Λ‖ ≤
          1 + kpActivity w a γ :=
  KrylovChaos.kotecky_preiss_convergence incompat hrefl hsym w a Λ₀ hkp

theorem vitali_power_series_convergence {z₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (c : ℕ → ℕ → ℂ) (cLim : ℕ → ℂ)
    (hbound : ∀ N k, ‖c N k‖ ≤ M / R ^ k)
    (hlim : ∀ k, Filter.Tendsto (fun N ↦ c N k) Filter.atTop (nhds (cLim k))) :
    (∀ k, ‖cLim k‖ ≤ M / R ^ k) ∧
    (∀ z ∈ Metric.ball z₀ R, Summable (fun k : ℕ ↦ cLim k * (z - z₀) ^ k)) ∧
    (∀ r : ℝ, 0 ≤ r → r < R → ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ z ∈ Metric.closedBall z₀ r,
        ‖(∑' k : ℕ, c N k * (z - z₀) ^ k) - (∑' k : ℕ, cLim k * (z - z₀) ^ k)‖ < ε) :=
  KrylovChaos.vitali_power_series_convergence hR hM c cLim hbound hlim

theorem araki_1d_entire_expansional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (a : ℕ → E) (ha : ∀ m : ℕ, ‖a m‖ ≤ C₀ * C₁ ^ m) (τ : ℂ) :
    Summable (fun m : ℕ ↦ (τ ^ m / (m.factorial : ℂ)) • a m) ∧
    ‖∑' m : ℕ, (τ ^ m / (m.factorial : ℂ)) • a m‖ ≤ C₀ * Real.exp (C₁ * ‖τ‖) :=
  KrylovChaos.araki_1d_entire_expansional hC₀ hC₁ a ha τ

theorem theorem_1_2a_concrete_family_holoStrip {r sW : ℕ} (hr : 2 ≤ r)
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
      MeasureTheory.Integrable (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ') * ω)) μ ∧
      ∫ ω : ℝ, Real.cosh ((β / 2 + κ') * ω) ∂μ ≤
        2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))) ∧
    ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ :=
  KrylovChaos.theorem_1_2a_concrete_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak

theorem theorem_1_2b_from_holoStripHalfWidth_ereal (μ : MeasureTheory.Measure ℝ) (b : ℕ → ℝ)
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hrW_lb : ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ MeasureTheory.Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ) :
    let L : ℝ := 2 * Filter.liminf (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop
    ((L : EReal) ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) :=
  KrylovChaos.theorem_1_2b_from_holoStripHalfWidth_ereal μ b hβ hκ hrW_lb hr₀ hb_pos hmom_eq

theorem theorem_1_2b_from_holoStripHalfWidth_finite (μ : MeasureTheory.Measure ℝ) (b : ℕ → ℝ)
    {β κ r_W : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hrW_eq : holoStripHalfWidth μ = (r_W : EReal))
    (hrW_lb : β / 2 + κ ≤ r_W)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ MeasureTheory.Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ) :
    2 * Filter.liminf (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop ≤ Real.pi / r_W ∧
    Real.pi / r_W ≤ 2 * Real.pi / (β + 2 * κ) ∧
    2 * Real.pi / (β + 2 * κ) < 2 * Real.pi / β :=
  KrylovChaos.theorem_1_2b_from_holoStripHalfWidth_finite μ b hβ hκ hrW_eq hrW_lb hr₀ hb_pos hmom_eq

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
          min (C_V ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (W N) τ 0) Filter.atTop)
            (min (C_W ^ 2 * Filter.liminf (fun N ↦ concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0) Filter.atTop)
              (Filter.liminf (fun N ↦ concreteTimeOrderedT (hH N) β (W N) (V N) t τ) Filter.atTop))) :=
  KrylovChaos.theorem_1_2c_thermo_limit_otoc_strip_three_way hr hJ hβ hCW hCV E hcard h hsupp hH hsite
    U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm F_real hreal_lim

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
      (let ψ0 : ℝ → Fin D → ℂ := fun E_B j ↦
          (((φp E_B j + φm E_B j) / Real.sqrt 2 : ℝ) : ℂ)
       let tStar : ℝ → ℝ := fun E_B ↦ Real.pi / |Em E_B - Ep E_B|
       let ψT : ℝ → Fin D → ℂ := fun E_B j ↦
          (Complex.exp (-Complex.I * (Ep E_B : ℂ) * (tStar E_B : ℂ)) * (φp E_B j : ℂ) +
           Complex.exp (-Complex.I * (Em E_B : ℂ) * (tStar E_B : ℂ)) * (φm E_B j : ℂ)) /
            (Real.sqrt 2 : ℂ)
       let K1 : ℝ → Fin D → ℂ := fun E_B j ↦ (((φp E_B j - φm E_B j) / Real.sqrt 2 : ℝ) : ℂ)
       let K_fn : ℝ → ℝ := fun E_B ↦ ‖∑ j : Fin D, star (K1 E_B j) * ψT E_B j‖ ^ 2
       let Qexp : (Fin D → ℂ) → ℝ := fun ψ ↦ ∑ j : Fin D, (j.val : ℝ) * ‖ψ j‖ ^ 2
       let Q2exp : (Fin D → ℂ) → ℝ := fun ψ ↦ ∑ j : Fin D, (j.val : ℝ) ^ 2 * ‖ψ j‖ ^ 2
       let σ0_fn : ℝ → ℝ := fun E_B ↦ Real.sqrt (Q2exp (ψ0 E_B) - Qexp (ψ0 E_B) ^ 2)
       let ΔQ_fn : ℝ → ℝ := fun E_B ↦ Qexp (ψT E_B) - Qexp (ψ0 E_B)
       (∀ E_B : ℝ, 2 < E_B → K_fn E_B = 1) ∧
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
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro E_B hEB
      rw [hK_eq E_B hEB]
      have hK := hmain.1 E_B hEB
      dsimp only at hK
      rw [dif_pos hEB] at hK
      exact hK
    · refine hmain.2.1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellSigma0,
        KrylovChaos.doubleWellPsi0, KrylovChaos.doubleWellQExp, KrylovChaos.doubleWellQ2Exp]
    · refine hmain.2.2.1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellDeltaQ,
        KrylovChaos.doubleWellPsiEvol, KrylovChaos.doubleWellPsi0,
        KrylovChaos.doubleWellTunnelTime, KrylovChaos.doubleWellQExp]
    · refine hmain.2.2.2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with E_B hEB
      rw [hK_eq E_B hEB]
      simp only [Ep, Em, φp, φm, dif_pos hEB, KrylovChaos.doubleWellDeltaQ,
        KrylovChaos.doubleWellSigma0,
        KrylovChaos.doubleWellPsiEvol, KrylovChaos.doubleWellPsi0,
        KrylovChaos.doubleWellTunnelTime, KrylovChaos.doubleWellQExp,
        KrylovChaos.doubleWellQ2Exp]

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

theorem theorem_1_2b_convergent_rate_chain (μ : MeasureTheory.Measure ℝ) (b : ℕ → ℝ)
    {β κ r_W α : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hrW_eq : holoStripHalfWidth μ = (r_W : EReal))
    (hrW_lb : β / 2 + κ ≤ r_W)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ MeasureTheory.Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop (nhds α)) :
    2 * α ≤ Real.pi / r_W ∧
    Real.pi / r_W ≤ 2 * Real.pi / (β + 2 * κ) ∧
    2 * Real.pi / (β + 2 * κ) < 2 * Real.pi / β :=
  KrylovChaos.theorem_1_2b_convergent_rate_chain μ b hβ hκ hrW_eq hrW_lb hr₀ hb_pos hmom_eq hlim

theorem prop_9_1_part1_infinite_vol_entire (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂(gaussianSmearedMeasure μ σ)) ∧
    holoStripHalfWidth (gaussianSmearedMeasure μ σ) = ⊤ :=
  KrylovChaos.prop_9_1_part1_infinite_vol_entire μ hσ

theorem lemma_B_1_eq_B2_explicit {D : ℕ} (hD : 4 ≤ D) {E_B E : ℝ} (hEB : 2 < E_B) (hE : E ≤ 0)
    (v : Fin D → ℝ) (heig : doubleWellTridiag D E_B *ᵥ v = E • v)
    (hpar : parityMat D *ᵥ v = v ∨ parityMat D *ᵥ v = -v)
    (hnorm : ∑ j : Fin D, v j ^ 2 = 1)
    (j : Fin D) (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ D - 2) :
    |v j| ≤ (Real.sqrt 2 / (E_B - 2)) * (2 / E_B) ^ (min j.val (D - 1 - j.val) - 1) :=
  KrylovChaos.lemma_B_1_eq_B2_explicit hD hEB hE v heig hpar hnorm j hj1 hj2

theorem lemma_B_1_part1_complete {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hL := doubleWellTridiag_isHermitian D E_B
    (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧
      hL.eigenvalues k ≤ E_B + 2)).card = D - 2 :=
  KrylovChaos.lemma_B_1_part1_complete hD hEB

theorem lemma_A_3_multiType_connected_polymer_sum {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N))
    (hne : ∀ e ∈ F, (supp e).Nonempty)
    (μ : ι → ℝ) (hμ_nn : ∀ e ∈ F, 0 ≤ μ e) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hpin : ∀ y : Fin N,
      ∑ e ∈ F.filter (fun e ↦ y ∈ supp e), μ e * Real.exp (c₀ * ((supp e).card : ℝ)) ≤ c₀)
    (y : Fin N) :
    ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
        ∏ e ∈ γ, μ e ≤ c₀ :=
  KrylovChaos.lemma_A_3_multiType_connected_polymer_sum F supp hne μ hμ_nn hc₀ hpin y

theorem theorem_1_3b_static_high_temp_CW {N r : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hne : ∀ X ∈ E, X.Nonempty)
    (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hsupp : ∀ X, h X ∈ supportedOn X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite β : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin N, ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaWC r Jsite)
    (A : QubitOp N) :
    concreteOtocCW hH β A ≤
      54 * (concreteGibbsWightmanInner hH β A (concreteWightmanQ hH β A)).re := by
  have hβ' : β ≤ KrylovChaos.highTempBetaWC r Jsite := by
    rwa [show KrylovChaos.highTempBetaWC r Jsite = betaWC r Jsite by
      unfold KrylovChaos.highTempBetaWC betaWC; ring]
  exact (KrylovChaos.theorem_1_3b_static_high_temp hr E hne hcard h hsupp hH hJ hsite hβ0 hβ' A).1

theorem lemma_A_3_multiType_connected_polymer_sum_eq_A4 {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N))
    (hne : ∀ e ∈ F, (supp e).Nonempty)
    (μ : ι → ℝ) (hμ_nn : ∀ e ∈ F, 0 ≤ μ e) {c₀ Φ : ℝ} (hc₀ : 0 ≤ c₀) (hΦ_le : Φ ≤ c₀)
    (hpin : ∀ y : Fin N,
      ∑ e ∈ F.filter (fun e ↦ y ∈ supp e), μ e * Real.exp (c₀ * ((supp e).card : ℝ)) ≤ Φ)
    (y : Fin N) :
    ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
        ∏ e ∈ γ, μ e ≤ Φ :=
  KrylovChaos.lemma_A_3_multiType_connected_polymer_sum_eq_A4 F supp hne μ hμ_nn hc₀ hΦ_le hpin y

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
    (hshiftW_unif : ∀ R : ℝ, 0 < R → (R : EReal) < halfEReal (holoStripHalfWidth μ_W) →
      ∃ B : ℝ, ∀ N, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH N) β (W N) τ 0 ≤ B)
    (hshiftV_unif : ∀ R : ℝ, 0 < R → (R : EReal) < halfEReal (holoStripHalfWidth μ_V) →
      ∃ B : ℝ, ∀ N, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0 ≤ B)
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Filter.Tendsto (fun N ↦ concreteOTOC (hH N) β (W N) (V N) (t : ℂ))
      Filter.atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let rW : EReal := holoStripHalfWidth μ_W
    let rV : EReal := holoStripHalfWidth μ_V
    let S_OTOC : EReal := halfEReal (max rW rV)
    let F : ℂ → ℂ := fun z ↦ Filter.limUnder Filter.atTop (fun N ↦ concreteOTOC (hH N) β (W N) (V N) z)
    ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC ∧
    DifferentiableOn ℂ F (stripEReal S_OTOC) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun N z ↦ concreteOTOC (hH N) β (W N) (V N) z) F Filter.atTop
      (stripEReal S_OTOC) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_OTOC →
      ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) ≤
        min (Filter.liminf (fun N ↦ ((C_V ^ 2 * concreteWightmanNormAtShift (hH N) β (W N) τ 0 : ℝ) : EReal)) Filter.atTop)
          (min (Filter.liminf (fun N ↦ ((C_W ^ 2 * concreteWightmanNormAtShift (hH N) β (V N) (-τ) 0 : ℝ) : EReal)) Filter.atTop)
            (Filter.liminf (fun N ↦ ((concreteTimeOrderedT (hH N) β (W N) (V N) t τ : ℝ) : EReal)) Filter.atTop))) :=
  KrylovChaos.theorem_1_2c_general_otoc_strip_complete hr hJ hβ hCW hCV E hcard h hsupp hH hsite
    U_W U_V hUW hUV W V hWherm hVherm hW hV hW_norm hV_norm μ_W μ_V hweakW hweakV
    hshiftW_unif hshiftV_unif F_real hreal_lim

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

theorem theorem_1_1a_limsup_rate_bound_nonneg_ereal {C α : ℝ} {K : ℝ → ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hK : ∀ᶠ t : ℝ in Filter.atTop, 0 ≤ K t ∧ K t ≤ C * Real.exp (2 * α * t)) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (K t) / t : ℝ) : EReal)) Filter.atTop ≤
      ((2 * α : ℝ) : EReal) :=
  KrylovChaos.theorem_1_1a_limsup_rate_bound_nonneg_ereal hC hα hK

theorem theorem_1_2b_convergent_rate_chain_ereal (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] (b : ℕ → ℝ) {β κ α : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ)
    (hrW : ((β / 2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ)
    (hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ MeasureTheory.Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ)
    (hb_pos : ∀ k ≥ 1, 0 < b k)
    (hmom_eq : ∀ k : ℕ,
      ((jacobiMat (2 * k + 1) b) ^ (2 * k)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * k) ∂μ)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ b k / (k : ℝ)) Filter.atTop (nhds α)) :
    ((2 * α : ℝ) : EReal) ≤ piDivEReal (holoStripHalfWidth μ) ∧
    piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) ∧
    ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal) :=
  KrylovChaos.theorem_1_2b_convergent_rate_chain_ereal μ b hβ hκ hrW hr₀ hb_pos hmom_eq hlim

theorem doubleWellTridiag_eigenvalues_injective (D : ℕ) (E_B : ℝ) :
    Function.Injective (doubleWellTridiag_isHermitian D E_B).eigenvalues :=
  KrylovChaos.doubleWellTridiag_eigenvalues_injective D E_B

theorem lemma_B_1_part1_complete_with_simple {D : ℕ} (hD : 4 ≤ D) {E_B : ℝ} (hEB : 2 < E_B) :
    let hL := doubleWellTridiag_isHermitian D E_B
    (Finset.univ.filter (fun k : Fin D ↦ hL.eigenvalues k < E_B - 2)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin D ↦ E_B - 2 ≤ hL.eigenvalues k ∧
      hL.eigenvalues k ≤ E_B + 2)).card = D - 2 ∧
    Function.Injective hL.eigenvalues :=
  KrylovChaos.lemma_B_1_part1_complete_with_simple hD hEB

theorem prop_9_1_part1_liminf_zero_from_gaussian_measure (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) (b : ℕ → ℝ) (hb0 : 0 ≤ b 0) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      let μ_σ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ) :
    Filter.liminf (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop = 0 :=
  KrylovChaos.prop_9_1_part1_liminf_zero_from_gaussian_measure μ hσ b hb0 hb_pos hmom_eq

theorem prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ]
    {σ : ℝ} (hσ : 0 < σ)
    (hZ : 0 < (μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2))) Set.univ).toReal)
    (b : ℕ → ℝ) (hb0 : 0 ≤ b 0) (hb_pos : ∀ h ≥ 1, 0 < b h)
    (hmom_eq : ∀ n : ℕ,
      let μ_σ := μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))
      ((jacobiMat (2 * n + 1) b) ^ (2 * n)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        (μ_σ Set.univ).toReal⁻¹ * ∫ ω : ℝ, ω ^ (2 * n) ∂μ_σ) :
    Filter.liminf (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop = 0 :=
  KrylovChaos.prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized μ hσ hZ b hb0 hb_pos hmom_eq

theorem prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0 (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ]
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
      (Real.sqrt C' / (σ * Real.sqrt (Real.exp 1))) * Real.sqrt (n : ℝ) :=
  KrylovChaos.prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0 μ hσ hnorm_pos b hb_pos hmom_eq hn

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
    let L : ℝ := 2 * Filter.liminf (fun k : ℕ ↦ b_inf k / (k : ℝ)) Filter.atTop
    ((L : EReal) ≤ piDivEReal (holoStripHalfWidth μ)) ∧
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
    let L : ℝ := 2 * Filter.liminf (fun k : ℕ ↦ b_inf k / (k : ℝ)) Filter.atTop
    ((L : EReal) ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (0 < β → ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) :=
  KrylovChaos.theorem_1_2b_majorana_family_rate_bound_nonneg_beta hr hJ hβ hCW
    E hcard h hsupp hH hsite U₀ hU₀ W hWherm hW hW_norm hW_norm_W μ hweak b_inf hb_pos
    (fun k ↦ (hb_tend k).congr (fun n ↦ concreteLanczosCoeff_eq (hH n) β (W n) k))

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

theorem prop_6_4_part2_extended {N r s₀ : ℕ}
    (hN : 1 ≤ N) (hr : 2 ≤ r)
    (E : Finset (Finset (Fin N))) (hE_ne : ∀ Z ∈ E, Z.Nonempty) (hE_card : ∀ Z ∈ E, Z.card ≤ r)
    (h : Finset (Fin N) → QubitOp N) (hh_supp : ∀ Z, h Z ∈ supportedOn Z)
    (hH : (∑ Z ∈ E, h Z).IsHermitian)
    {Jsite : ℝ} (hJ : 0 < Jsite)
    (hH_site : ∀ x : Fin N, ∑ Z ∈ E.filter (fun Z ↦ x ∈ Z), opNorm (h Z) ≤ Jsite)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_cum : β ≤ 1 / (8 * Real.exp 2 * (r : ℝ) * Jsite))
    {U₀ : Finset (Fin N)} (hU₀ : U₀.card ≤ s₀)
    {O : QubitOp N} (hO_supp : O ∈ supportedOn U₀)
    (hOnorm : concreteGibbsWightmanNormSq hH β O = 1)
    {C_O : ℝ} (hCO_ge1 : 1 ≤ C_O) (hCO : opNorm O ≤ C_O) (t : ℝ) :
    let Ot := heisenbergEvol hH (t : ℂ) O
    |shiftedThermalSizeIII hH β Ot| ≤ bgDecouplingC2 r s₀ C_O * Real.sqrt (N : ℝ) ∧
    ((gibbsRho hH β * thermalBackgroundOp hH β).trace).re ≤ (N : ℝ) ∧
    concreteMssThermalSize hH β Ot ≤
      concreteOtocI hH β Ot +
      2 * Real.sqrt (concreteOtocI hH β Ot) * Real.sqrt ((N : ℝ) + bgDecouplingC2 r s₀ C_O * Real.sqrt (N : ℝ)) +
      bgDecouplingC2 r s₀ C_O * Real.sqrt (N : ℝ) :=
  KrylovChaos.prop_6_4_part2_extended hN hr E hE_ne hE_card h hh_supp hH hJ hH_site
    hβ0 hβ_cum hU₀ hO_supp hOnorm hCO_ge1 hCO t
