/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Section 4.1–4.2: Wightman Filtration Dominance and Static Reduction

Formalizes:
- **Proposition 4.1**: Locality inclusion for the Wightman Krylov basis
  `𝒪_n^{(β)} ∈ 𝒱_{min(N, s₀ + (r-1)n)}` and the finite-temperature `q`-complexity bound
  `(𝒪(t) | 𝒬^{(β)} | 𝒪(t))_β^W ≤ (r - 1) K_β^W(t) + s₀` (Eq. 4.2).
- **Lemma 4.2**: Thermal-size truncation inequality
  `𝒮_β(𝒪(t)) ≤ Λ_β^MSS(s_M) + 2 N ε_M(t) + N ε_M(t)²` (Eq. 4.3).
- **Theorem 1.1(b)**: Static reduction proving `λ_L ≤ 2 α_T^{(W)}` under (H1) and (H2).
-/

namespace KrylovChaos

section FiltrationDominance

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **Proposition 4.1(1)**: Under an ascending filtration `V : ℕ → Submodule ℂ E`
with locality shift `L(V_s) ⊆ V_{min(N, s + r - 1)}`, any Lanczos sequence starting
in `V_{s₀}` satisfies `O_n ∈ V_{min(N, s₀ + (r - 1) * n)}` for all `n`. -/
theorem prop_4_1_krylov_filtration {N r s₀ : ℕ} (hr : 1 ≤ r)
    (V : ℕ → Submodule ℂ E) (hV_mono : Monotone V)
    (L : E →ₗ[ℂ] E) (hL : ∀ s x, x ∈ V s → L x ∈ V (min N (s + (r - 1))))
    (O : ℕ → E) (hO0 : O 0 ∈ V (min N s₀))
    (hstep : ∀ n, ∃ a b : ℂ, O (n + 1) = a • L (O n) + (if n = 0 then 0 else b • O (n - 1))) :
    ∀ n : ℕ, O n ∈ V (min N (s₀ + (r - 1) * n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hO0
    | succ m =>
      obtain ⟨a, b, hab⟩ := hstep m
      rw [hab]
      have hm : O m ∈ V (min N (s₀ + (r - 1) * m)) := ih m (Nat.lt_succ_self m)
      have hLm : L (O m) ∈ V (min N (min N (s₀ + (r - 1) * m) + (r - 1))) := hL _ _ hm
      have hidx1 : min N (min N (s₀ + (r - 1) * m) + (r - 1)) ≤ min N (s₀ + (r - 1) * (m + 1)) := by
        have h1 : min N (s₀ + (r - 1) * m) + (r - 1) ≤ s₀ + (r - 1) * (m + 1) := by
          have : min N (s₀ + (r - 1) * m) ≤ s₀ + (r - 1) * m := min_le_right _ _
          nlinarith
        exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) h1)
      have hterm1 : a • L (O m) ∈ V (min N (s₀ + (r - 1) * (m + 1))) :=
        Submodule.smul_mem _ a (hV_mono hidx1 hLm)
      have hterm2 : (if m = 0 then (0 : E) else b • O (m - 1)) ∈
          V (min N (s₀ + (r - 1) * (m + 1))) := by
        split_ifs with hm0
        · exact Submodule.zero_mem _
        · have hprev : O (m - 1) ∈ V (min N (s₀ + (r - 1) * (m - 1))) :=
            ih (m - 1) (by omega)
          have hidx2 : min N (s₀ + (r - 1) * (m - 1)) ≤ min N (s₀ + (r - 1) * (m + 1)) :=
            min_le_min_left N (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) s₀)
          exact Submodule.smul_mem _ b (hV_mono hidx2 hprev)
      exact Submodule.add_mem _ hterm1 hterm2

/-- **Proposition 4.1(2)** (Finite-Temperature `q`-Complexity Bound, Eq. 4.2):
Given tail weights `p : ℕ → ℝ` (`p n = |φ_n(t)|² ≥ 0`) and filtration tail norms
`q : ℕ → ℝ` (`q s = ‖(1 - Π_s) O(t)‖²`) obeying `q s ≤ 1` and
`q s ≤ ∑_{n ∈ [k+1, Kmax)} p n` whenever `s₀ + (r - 1) * k ≤ s`, we have
`∑_{s=0}^{N-1} q s ≤ (r - 1) * (∑_{n=0}^{Kmax-1} n * p n) + s₀`. -/
theorem prop_4_1_q_complexity_bound {N Kmax r s₀ : ℕ} (hr : 1 ≤ r)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hq_le_one : ∀ s, q s ≤ 1)
    (hq_proj : ∀ k s, s₀ + (r - 1) * k ≤ s →
      q s ≤ ∑ n ∈ (Finset.range Kmax).filter (fun n ↦ k < n), p n) :
    (∑ s ∈ Finset.range N, q s) ≤
      ((r - 1 : ℕ) : ℝ) * (∑ n ∈ Finset.range Kmax, (n : ℝ) * p n) + (s₀ : ℝ) := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [tsub_self, Nat.cast_zero, zero_mul, zero_add]
    have hzero : ∀ s, s₀ ≤ s → q s ≤ 0 := by
      intro s hs
      have h := hq_proj Kmax s (by simpa using hs)
      have hempty : (Finset.range Kmax).filter (fun n ↦ Kmax < n) = ∅ := by
        ext n; simp; omega
      rw [hempty, Finset.sum_empty] at h
      exact h
    have hsplit : ∑ s ∈ Finset.range N, q s ≤ ∑ _ ∈ Finset.range (min N s₀), (1 : ℝ) := by
      calc ∑ s ∈ Finset.range N, q s
          = ∑ s ∈ (Finset.range N).filter (fun s ↦ s < s₀), q s +
            ∑ s ∈ (Finset.range N).filter (fun s ↦ ¬ s < s₀), q s :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ ∑ _ ∈ (Finset.range N).filter (fun s ↦ s < s₀), (1 : ℝ) + 0 := by
            apply add_le_add
            · exact Finset.sum_le_sum fun s _ ↦ hq_le_one s
            · exact Finset.sum_nonpos fun s hs ↦ hzero s (Nat.le_of_not_lt (Finset.mem_filter.mp hs).2)
        _ = ∑ _ ∈ Finset.range (min N s₀), (1 : ℝ) := by
            rw [add_zero]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext s; simp [Nat.lt_min]
    calc ∑ s ∈ Finset.range N, q s
        ≤ ∑ _ ∈ Finset.range (min N s₀), (1 : ℝ) := hsplit
      _ = ((min N s₀ : ℕ) : ℝ) := by simp
      _ ≤ (s₀ : ℝ) := Nat.cast_le.mpr (min_le_right N s₀)
  · have hr1_pos : 0 < r - 1 := by omega
    have hsplit : ∑ s ∈ Finset.range N, q s =
        ∑ s ∈ (Finset.range N).filter (fun s ↦ s < s₀), q s +
        ∑ s ∈ (Finset.range N).filter (fun s ↦ s₀ ≤ s), q s := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun s ↦ s < s₀) q]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext s; simp [Nat.not_lt]
    rw [hsplit]
    have hpart1 : ∑ s ∈ (Finset.range N).filter (fun s ↦ s < s₀), q s ≤ (s₀ : ℝ) := by
      calc ∑ s ∈ (Finset.range N).filter (fun s ↦ s < s₀), q s
          ≤ ∑ _ ∈ (Finset.range N).filter (fun s ↦ s < s₀), (1 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ hq_le_one s
        _ = (((Finset.range N).filter (fun s ↦ s < s₀)).card : ℝ) := by simp
        _ ≤ ((Finset.range s₀).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
        _ = (s₀ : ℝ) := by simp
    have hpart2 : ∑ s ∈ (Finset.range N).filter (fun s ↦ s₀ ≤ s), q s ≤
        ((r - 1 : ℕ) : ℝ) * ∑ n ∈ Finset.range Kmax, (n : ℝ) * p n := by
      have hstep : ∀ s ∈ (Finset.range N).filter (fun s ↦ s₀ ≤ s),
          q s ≤ ∑ n ∈ (Finset.range Kmax).filter (fun n ↦ (s - s₀) / (r - 1) < n), p n := by
        intro s hs
        have hs0 : s₀ ≤ s := (Finset.mem_filter.mp hs).2
        apply hq_proj ((s - s₀) / (r - 1)) s
        have hdiv := Nat.mul_div_le (s - s₀) (r - 1)
        omega
      calc ∑ s ∈ (Finset.range N).filter (fun s ↦ s₀ ≤ s), q s
          ≤ ∑ s ∈ (Finset.range N).filter (fun s ↦ s₀ ≤ s),
              ∑ n ∈ (Finset.range Kmax).filter (fun n ↦ (s - s₀) / (r - 1) < n), p n :=
            Finset.sum_le_sum hstep
        _ = ∑ s ∈ Finset.range N, ∑ n ∈ Finset.range Kmax,
              if s₀ ≤ s ∧ (s - s₀) / (r - 1) < n then p n else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro s _
            split_ifs with hs0
            · rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro n _
              simp [hs0]
            · simp [hs0]
        _ = ∑ n ∈ Finset.range Kmax,
              (((Finset.range N).filter (fun s ↦ s₀ ≤ s ∧ (s - s₀) / (r - 1) < n)).card : ℝ) *
                p n := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro n _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range Kmax, (((r - 1) * n : ℕ) : ℝ) * p n := by
            apply Finset.sum_le_sum; intro n _
            apply mul_le_mul_of_nonneg_right _ (hp n)
            have hsub : (Finset.range N).filter (fun s ↦ s₀ ≤ s ∧ (s - s₀) / (r - 1) < n) ⊆
                Finset.Ico s₀ (s₀ + (r - 1) * n) := by
              intro s hs
              have ⟨hs0, hlt⟩ := (Finset.mem_filter.mp hs).2
              rw [Finset.mem_Ico]
              refine ⟨hs0, ?_⟩
              have hlt' : s - s₀ < n * (r - 1) := (Nat.div_lt_iff_lt_mul hr1_pos).mp hlt
              rw [mul_comm] at hlt'
              omega
            have hcard := Finset.card_le_card hsub
            rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
            exact_mod_cast hcard
        _ = ((r - 1 : ℕ) : ℝ) * ∑ n ∈ Finset.range Kmax, (n : ℝ) * p n := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            push_cast; ring
    linarith

end FiltrationDominance

section ThermalTruncation

/-- **Lemma 4.2** (Thermal-Size Truncation Inequality, Eq. 4.3):
In any inner-product operator space with `0 ≤ S ≤ N · 1`, decomposing
`J(O) = J(A_M) + J(R_M)` with `‖J(A_M)‖² = 1 - ε²`, `‖J(R_M)‖ = ε`, and
`qA - bg ≤ (1 - ε²) Λ - ε² bg` (with `bg ≥ 0`, `Λ ≥ 0`) yields
`(qA + 2 reCross + qR) - bg ≤ Λ + 2 N ε + N ε²`. -/
theorem lemma_4_2_thermal_size_truncation
    {N : ℕ} {ε Λ bg qA qR reCross : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hbg : 0 ≤ bg) (hΛ : 0 ≤ Λ)
    (hcross : |reCross| ≤ (N : ℝ) * Real.sqrt (1 - ε ^ 2) * ε)
    (hqR : qR ≤ (N : ℝ) * ε ^ 2)
    (hlead : qA - bg ≤ (1 - ε ^ 2) * Λ - ε ^ 2 * bg) :
    (qA + 2 * reCross + qR) - bg ≤ Λ + 2 * (N : ℝ) * ε + (N : ℝ) * ε ^ 2 := by
  have hsqrt : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hre : reCross ≤ (N : ℝ) * ε := by
    have h1 : reCross ≤ |reCross| := le_abs_self reCross
    have h2 : (N : ℝ) * Real.sqrt (1 - ε ^ 2) * ε ≤ (N : ℝ) * 1 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg N)) hε0
    linarith
  have hlead' : qA - bg ≤ Λ := by
    have h1 : (1 - ε ^ 2) * Λ ≤ Λ := by nlinarith
    have h2 : 0 ≤ ε ^ 2 * bg := by positivity
    linarith
  linarith

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact div_pos hsinh (Real.cosh_pos 1)

/-- **Theorem 1.1(b)** (Scalar Asymptotic Engine for Static Reduction of `λ_L ≤ 2 α`, Eq. 1.14):
If for arbitrarily small `ε ∈ (0, 1)` there exists `c > 0` such that along
`t_N = ((1 - ε)/lamL) ln N`, `c N^{1 - ε}` is bounded above by the static-reduction
RHS `C₁ s_N + C₂ N^δ s_N^{1-δ} + 2 C₀ N⁻¹ + C₀² N⁻³` with `δ ∈ [0, 1)`, then
`lamL ≤ 2 α`.

*Note (intermediate wrapper)*: This lemma isolates the scalar asymptotic contradiction step
and pre-assumes the combined truncation inequality `hH1`. For the final concrete
operator-level Theorem 1.1(b) statements (which discharge `hH1` from the finite-volume
Hamiltonian, Lanczos coefficients, filtration, and Lemma 4.2, and are locked in
`comparator/Challenge.lean`), see
`KrylovChaos.theorem_1_1b_family_concrete_qubit_bounded_s` and
`KrylovChaos.theorem_1_1b_family_majorana_2n_normalized` in
`KrylovChaos/HighTempSharpBounds.lean`. -/
theorem theorem_1_1b_static_reduction
    {α lamL δ C₀ C₁ C₂ : ℝ} {r s₀ : ℕ}
    (hr : 1 ≤ r) (hα : 0 < α) (hlam : 0 < lamL) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hH1 : ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
      ∀ N ≥ N₁,
        let tN := ((1 - ε) / lamL) * Real.log (N : ℝ)
        let MN := (1 / Real.tanh 1) * Real.exp (2 * α * tN) * Real.log (N : ℝ) + 1
        let sN := (s₀ : ℝ) + ((r : ℝ) - 1) * MN
        c * (N : ℝ) ^ (1 - ε) ≤
          C₁ * sN + C₂ * (N : ℝ) ^ δ * sN ^ (1 - δ) +
          2 * C₀ * (N : ℝ)⁻¹ + C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ)) :
    lamL ≤ 2 * α := by
  by_contra hlt
  have hlt' : 2 * α < lamL := lt_of_not_ge hlt
  set ρ := 2 * α / lamL
  have hρ_pos : 0 < ρ := div_pos (by linarith) hlam
  have hρ_lt : ρ < 1 := (div_lt_one hlam).mpr hlt'
  set gap := (1 - δ) * (1 - ρ)
  have hgap_pos : 0 < gap := mul_pos (by linarith) (by linarith)
  set ε₀ := min (1 / 2) (gap / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, c, hc_pos, N₁, hN₁⟩ := hH1 ε₀ hε₀_pos
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_gap : ε < gap / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  set η := δ + (1 - δ) * ρ * (1 - ε)
  have hη_lt : η < 1 - ε := by
    have h1 : 1 - ε - η = (1 - δ) * (1 - ρ) - ε * (1 - (1 - δ) * ρ) := by
      simp only [η]; ring
    have h2 : 1 - (1 - δ) * ρ ≤ 1 := by nlinarith only [hδ1, hρ_pos]
    have h3 : ε * (1 - (1 - δ) * ρ) ≤ ε := by nlinarith only [hε_pos, h2]
    have h4 : ε < (1 - δ) * (1 - ρ) := by
      simp only [gap] at hε_gap hgap_pos
      linarith only [hε_gap, hgap_pos]
    linarith only [h1, h3, h4]
  set diff := (1 - ε) - η
  have hdiff_pos : 0 < diff := by linarith only [hη_lt]
  have h1mε_pos : 0 < 1 - ε := by linarith only [hε_half]
  have hρ1mε_le_η : ρ * (1 - ε) ≤ η := by
    have hle1 : ρ * (1 - ε) ≤ 1 := by nlinarith only [hρ_lt, hρ_pos, h1mε_pos, hε_pos]
    simp only [η]
    nlinarith only [hδ0, hle1]
  set K := (1 / Real.tanh 1) * (max 1 ((r : ℝ) - 1)) + (s₀ : ℝ) + (max 1 ((r : ℝ) - 1))
  have htanh1_pos : 0 < Real.tanh 1 := tanh_one_pos
  have hK_pos : 0 < K := by
    have h1 : 0 < 1 / Real.tanh 1 := by positivity
    have h2 : (1 : ℝ) ≤ max 1 ((r : ℝ) - 1) := le_max_left _ _
    have h3 : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg s₀
    simp only [K]
    nlinarith only [h1, h2, h3]
  have hlog_o : (fun N : ℕ ↦ Real.log (N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (diff / 2)) := by
    have h := (isLittleO_log_rpow_atTop (by linarith only [hdiff_pos] : (0 : ℝ) < diff / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (diff / 2) := by
    filter_upwards [hlog_o.bound zero_lt_one, Filter.eventually_ge_atTop 2] with N hN hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hrpow_nn : 0 ≤ (N : ℝ) ^ (diff / 2) := Real.rpow_nonneg hNpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn,
      one_mul] at hN
    exact hN
  have hev_log_ge1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hpow_zero : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(diff / 2))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith only [hdiff_pos] : (0 : ℝ) < diff / 2)).comp tendsto_natCast_atTop_atTop
  have hinv_zero : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  set A := C₁ * K + C₂ * K ^ (1 - δ) + 1
  have hA_pos : 0 < A := by positivity
  have hev_small1 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-(diff / 2)) < c / (2 * A) :=
    hpow_zero.eventually (gt_mem_nhds (by positivity : 0 < c / (2 * A)))
  have hev_small2 : ∀ᶠ N : ℕ in Filter.atTop,
      2 * C₀ * (N : ℝ)⁻¹ + C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ) < c / 2 := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 2 * C₀ * (N : ℝ)⁻¹ + C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ))
        Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun N : ℕ ↦ 2 * C₀ * (N : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa using hinv_zero.const_mul (2 * C₀)
      have ht2 : Filter.Tendsto (fun N : ℕ ↦ C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ)) Filter.atTop (nhds 0) := by
        have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp tendsto_natCast_atTop_atTop
        simpa using h3.const_mul (C₀ ^ 2)
      simpa using ht1.add ht2
    exact h1.eventually (gt_mem_nhds (by linarith only [hc_pos] : 0 < c / 2))
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop,
      N ≥ max N₁ 3 ∧
      (1 : ℝ) ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ (N : ℝ) ^ (diff / 2) ∧
      (N : ℝ) ^ (-(diff / 2)) < c / (2 * A) ∧
      2 * C₀ * (N : ℝ)⁻¹ + C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ) < c / 2 :=
    (Filter.eventually_ge_atTop (max N₁ 3)).and
      (hev_log_ge1.and (hev_log.and (hev_small1.and hev_small2)))
  obtain ⟨N, hNge, hlog_ge1, hlogN, hsm1, hsm2⟩ := hev_all.exists
  have hN1 : N ≥ N₁ := le_trans (le_max_left _ _) hNge
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hineq := hN₁ N hN1
  dsimp only at hineq
  have hexp_eq : Real.exp (2 * α * (((1 - ε) / lamL) * Real.log (N : ℝ))) =
      (N : ℝ) ^ (ρ * (1 - ε)) := by
    rw [Real.rpow_def_of_pos hNpos]
    congr 1; simp only [ρ]; ring
  rw [hexp_eq] at hineq
  set P := (N : ℝ) ^ (ρ * (1 - ε)) * Real.log (N : ℝ)
  set sN := (s₀ : ℝ) + ((r : ℝ) - 1) * ((1 / Real.tanh 1) * P + 1)
  have hsN_eq : (s₀ : ℝ) + ((r : ℝ) - 1) *
      ((1 / Real.tanh 1) * (N : ℝ) ^ (ρ * (1 - ε)) * Real.log (N : ℝ) + 1) = sN := by
    simp only [sN, P]; ring
  rw [hsN_eq] at hineq
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ρ * (1 - ε)) :=
    Real.one_le_rpow hNge1 (mul_nonneg hρ_pos.le h1mε_pos.le)
  have hP_ge1 : 1 ≤ P := by
    simp only [P]
    exact one_le_mul_of_one_le_of_one_le hpow_ge1 hlog_ge1
  have hsN_nn : 0 ≤ sN := by
    simp only [sN]
    have h1 : 0 ≤ (r : ℝ) - 1 := by linarith only [hr_ge1]
    have h2 : 0 ≤ (1 / Real.tanh 1) * P + 1 := by
      have : 0 ≤ 1 / Real.tanh 1 := by positivity
      nlinarith only [this, hP_ge1]
    have h3 : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg s₀
    nlinarith only [h1, h2, h3]
  have hsN_le : sN ≤ K * P := by
    have hr_le : (r : ℝ) - 1 ≤ max 1 ((r : ℝ) - 1) := le_max_right _ _
    have hs0_nn : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg s₀
    have ht1_nn : 0 ≤ 1 / Real.tanh 1 := by positivity
    have hmax_nn : 0 ≤ max 1 ((r : ℝ) - 1) := le_trans zero_le_one (le_max_left _ _)
    have h1 : ((r : ℝ) - 1) * ((1 / Real.tanh 1) * P) ≤
        max 1 ((r : ℝ) - 1) * ((1 / Real.tanh 1) * P) :=
      mul_le_mul_of_nonneg_right hr_le (mul_nonneg ht1_nn (by linarith only [hP_ge1]))
    have h2 : ((r : ℝ) - 1) * 1 ≤ max 1 ((r : ℝ) - 1) * P := by
      calc ((r : ℝ) - 1) * 1 ≤ max 1 ((r : ℝ) - 1) * 1 := by linarith only [hr_le]
        _ ≤ max 1 ((r : ℝ) - 1) * P := mul_le_mul_of_nonneg_left hP_ge1 hmax_nn
    have h3 : (s₀ : ℝ) ≤ (s₀ : ℝ) * P := le_mul_of_one_le_right hs0_nn hP_ge1
    have hrew : K * P = max 1 ((r : ℝ) - 1) * ((1 / Real.tanh 1) * P) +
        (s₀ : ℝ) * P + max 1 ((r : ℝ) - 1) * P := by simp only [K]; ring
    have hsN_rew : sN = (s₀ : ℝ) + ((r : ℝ) - 1) * ((1 / Real.tanh 1) * P) + ((r : ℝ) - 1) * 1 := by
      simp only [sN]; ring
    linarith only [h1, h2, h3, hrew, hsN_rew]
  have hsN_le2 : sN ≤ K * (N : ℝ) ^ (ρ * (1 - ε) + diff / 2) := by
    calc sN ≤ K * P := hsN_le
      _ ≤ K * ((N : ℝ) ^ (ρ * (1 - ε)) * (N : ℝ) ^ (diff / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hK_pos.le
          exact mul_le_mul_of_nonneg_left hlogN (Real.rpow_nonneg hNpos.le _)
      _ = K * (N : ℝ) ^ (ρ * (1 - ε) + diff / 2) := by
          rw [← Real.rpow_add hNpos]
  have hterm1 : C₁ * sN ≤ C₁ * K * (N : ℝ) ^ (1 - ε - diff / 2) := by
    have hexp_le : ρ * (1 - ε) + diff / 2 ≤ 1 - ε - diff / 2 := by
      simp only [diff]; linarith only [hρ1mε_le_η]
    calc C₁ * sN ≤ C₁ * (K * (N : ℝ) ^ (ρ * (1 - ε) + diff / 2)) :=
          mul_le_mul_of_nonneg_left hsN_le2 hC₁
      _ = C₁ * K * (N : ℝ) ^ (ρ * (1 - ε) + diff / 2) := by ring
      _ ≤ C₁ * K * (N : ℝ) ^ (1 - ε - diff / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hexp_le) (by positivity)
  have hterm2 : C₂ * (N : ℝ) ^ δ * sN ^ (1 - δ) ≤
      C₂ * K ^ (1 - δ) * (N : ℝ) ^ (1 - ε - diff / 2) := by
    have h1mδ : 0 ≤ 1 - δ := by linarith only [hδ1]
    have hsN_pow : sN ^ (1 - δ) ≤ K ^ (1 - δ) * (N : ℝ) ^ ((ρ * (1 - ε) + diff / 2) * (1 - δ)) := by
      calc sN ^ (1 - δ)
          ≤ (K * (N : ℝ) ^ (ρ * (1 - ε) + diff / 2)) ^ (1 - δ) :=
            Real.rpow_le_rpow hsN_nn hsN_le2 h1mδ
        _ = K ^ (1 - δ) * ((N : ℝ) ^ (ρ * (1 - ε) + diff / 2)) ^ (1 - δ) :=
            Real.mul_rpow hK_pos.le (Real.rpow_nonneg hNpos.le _)
        _ = K ^ (1 - δ) * (N : ℝ) ^ ((ρ * (1 - ε) + diff / 2) * (1 - δ)) := by
            rw [← Real.rpow_mul hNpos.le]
    have hexp_le2 : δ + (ρ * (1 - ε) + diff / 2) * (1 - δ) ≤ 1 - ε - diff / 2 := by
      have h1 : δ + (ρ * (1 - ε) + diff / 2) * (1 - δ) = η + (diff / 2) * (1 - δ) := by
        simp only [η]; ring
      have h2 : (diff / 2) * (1 - δ) ≤ diff / 2 := by nlinarith only [hdiff_pos, hδ0]
      simp only [diff] at h2 ⊢
      linarith only [h1, h2]
    calc C₂ * (N : ℝ) ^ δ * sN ^ (1 - δ)
        ≤ C₂ * (N : ℝ) ^ δ * (K ^ (1 - δ) * (N : ℝ) ^ ((ρ * (1 - ε) + diff / 2) * (1 - δ))) :=
          mul_le_mul_of_nonneg_left hsN_pow (mul_nonneg hC₂ (Real.rpow_nonneg hNpos.le _))
      _ = C₂ * K ^ (1 - δ) * ((N : ℝ) ^ δ * (N : ℝ) ^ ((ρ * (1 - ε) + diff / 2) * (1 - δ))) := by ring
      _ = C₂ * K ^ (1 - δ) * (N : ℝ) ^ (δ + (ρ * (1 - ε) + diff / 2) * (1 - δ)) := by
          rw [← Real.rpow_add hNpos]
      _ ≤ C₂ * K ^ (1 - δ) * (N : ℝ) ^ (1 - ε - diff / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hexp_le2) (by positivity)
  have hN1mε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - ε) := Real.one_le_rpow hNge1 h1mε_pos.le
  have hN1mε_pos : 0 < (N : ℝ) ^ (1 - ε) := by linarith only [hN1mε_ge1]
  have hterm12 : C₁ * sN + C₂ * (N : ℝ) ^ δ * sN ^ (1 - δ) < (c / 2) * (N : ℝ) ^ (1 - ε) := by
    have hsum_le : C₁ * sN + C₂ * (N : ℝ) ^ δ * sN ^ (1 - δ) ≤
        A * (N : ℝ) ^ (1 - ε - diff / 2) := by
      have hpos_rpow : 0 ≤ (N : ℝ) ^ (1 - ε - diff / 2) := Real.rpow_nonneg hNpos.le _
      have hrew : A * (N : ℝ) ^ (1 - ε - diff / 2) =
          C₁ * K * (N : ℝ) ^ (1 - ε - diff / 2) +
          C₂ * K ^ (1 - δ) * (N : ℝ) ^ (1 - ε - diff / 2) +
          (N : ℝ) ^ (1 - ε - diff / 2) := by simp only [A]; ring
      linarith only [hterm1, hterm2, hpos_rpow, hrew]
    have hsplit_pow : (N : ℝ) ^ (1 - ε - diff / 2) =
        (N : ℝ) ^ (-(diff / 2)) * (N : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hsplit_pow] at hsum_le
    have hA_mul : A * (N : ℝ) ^ (-(diff / 2)) < c / 2 := by
      have := mul_lt_mul_of_pos_left hsm1 hA_pos
      have heq : A * (c / (2 * A)) = c / 2 := by field_simp [hA_pos.ne']
      linarith only [this, heq]
    have hmul2 : A * (N : ℝ) ^ (-(diff / 2)) * (N : ℝ) ^ (1 - ε) < (c / 2) * (N : ℝ) ^ (1 - ε) :=
      mul_lt_mul_of_pos_right hA_mul hN1mε_pos
    have hmul_assoc : A * ((N : ℝ) ^ (-(diff / 2)) * (N : ℝ) ^ (1 - ε)) =
        A * (N : ℝ) ^ (-(diff / 2)) * (N : ℝ) ^ (1 - ε) := by ring
    linarith only [hsum_le, hmul2, hmul_assoc]
  have hterm3 : 2 * C₀ * (N : ℝ)⁻¹ + C₀ ^ 2 * (N : ℝ) ^ (-3 : ℝ) < (c / 2) * (N : ℝ) ^ (1 - ε) := by
    have : c / 2 ≤ (c / 2) * (N : ℝ) ^ (1 - ε) := le_mul_of_one_le_right (by linarith only [hc_pos]) hN1mε_ge1
    linarith only [hsm2, this]
  linarith only [hineq, hterm12, hterm3]

end ThermalTruncation

end KrylovChaos
