/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import KrylovChaos.AnalyticStripAndSmearing
import KrylovChaos.HighTempReversePoincare
import KrylovChaos.Milestone1CoreRemediation
import KrylovChaos.Milestone1Majorana

/-!
# Multi-Site Conditioning (Eq. 7.10), Multi-Type Polymer Sums (Eq. A.4), and Majorana Theorem 1.2

This module provides:
1. **Lemma 7.3(1) (Literal Multi-Site Eq. 7.10)**: `partialTraceSubset U A = (∏_{x ∈ U} E_x) A`,
   `subsetTrivialSubmodule N U = V_{(U^c)}`, and the two-step inequality
   `‖(1 - E_U) A‖_{s,s'}² ≤ 9^{|U|} ‖(1 - P_{U,0}^{(s,s')}) A‖_{s,s'}² ≤ 9^{|U|} ∑_{x ∈ U} ‖(1 - P_{x,0}^{(s,s')}) A‖_{s,s'}²`.
2. **Lemma A.3 (Literal Multi-Type Connected-Polymer Sum Eq. A.4)**: the multi-type
   connected-polymer-to-tree bridge
   `∑_{γ ⊆ F connected, y ∈ U_γ} ∏_{e ∈ γ} μ(e) ≤ ∑_{e ∈ F, y ∈ supp e} multiTypeTreeSum F supp μ F.card e ≤ c₀`.
3. **Majorana Fermion Lemma 2.1(2)–(3) & Theorem 1.2(a)–(c)**: concrete `heisenbergEvol`
   cluster bound (`lemma_2_1_majorana_exp_bound`), Majorana thermodynamic-limit spectral
   strip (`theorem_1_2a_majorana_family_holoStrip`), Lanczos rate bound (`theorem_1_2b_majorana_rate_bound`),
   and Majorana three-way OTOC strip analyticity (`theorem_1_2c_majorana_otoc_strip`).
-/

namespace KrylovChaos

open scoped BigOperators
open Matrix Filter Topology MeasureTheory

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := le_trans hfa (hle a (Finset.mem_insert_self a t))
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      hft hga

/-! ### 1. Lemma 7.3(1): Multi-Site Partial Trace `E_U` and Literal Eq. (7.10) -/

/-- Subspace `𝒱_{(U^c)} ⊆ QubitOp N` of operators acting trivially on every site `x ∈ U`. -/
def subsetTrivialSubmodule (N : ℕ) (U : Finset (Fin N)) : Submodule ℂ (QubitOp N) :=
  Submodule.span ℂ { P : QubitOp N | ∃ a : Fin N → Fin 4, (∀ x ∈ U, a x = 0) ∧ P = pauliString a }

/-- Multi-site normalized conditional expectation `E_U(A) = (∏_{x ∈ U} E_x)(A)` expressed via the
orthogonal Pauli-string projection onto `𝒱_{(U^c)}`. -/
noncomputable def partialTraceSubset {N : ℕ} (U : Finset (Fin N)) (A : QubitOp N) : QubitOp N :=
  ∑ a : Fin N → Fin 4,
    if (∀ x ∈ U, a x = 0) then ((2 ^ N : ℂ)⁻¹ * (pauliString a * A).trace) • pauliString a else 0

lemma partialTraceSubset_add {N : ℕ} (U : Finset (Fin N)) (A B : QubitOp N) :
    partialTraceSubset U (A + B) = partialTraceSubset U A + partialTraceSubset U B := by
  unfold partialTraceSubset
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rw [Matrix.mul_add, Matrix.trace_add, mul_add, add_smul]
  · simp

lemma partialTraceSubset_sub {N : ℕ} (U : Finset (Fin N)) (A B : QubitOp N) :
    partialTraceSubset U (A - B) = partialTraceSubset U A - partialTraceSubset U B := by
  unfold partialTraceSubset
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rw [Matrix.mul_sub, Matrix.trace_sub, mul_sub, sub_smul]
  · simp

lemma partialTraceSubset_smul {N : ℕ} (U : Finset (Fin N)) (c : ℂ) (A : QubitOp N) :
    partialTraceSubset U (c • A) = c • partialTraceSubset U A := by
  unfold partialTraceSubset
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]; congr 1; ring
  · simp

lemma pauliString_trace_mul_eq {N : ℕ} (a b : Fin N → Fin 4) :
    (pauliString a * pauliString b).trace = if a = b then (2 ^ N : ℂ) else 0 := by
  unfold pauliString
  rw [kronOp_mul, kronOp_trace]
  have h1 : ∀ α β : Fin 4, (pauliMat α * pauliMat β).trace = if α = β then (2 : ℂ) else 0 := by
    intro α β; fin_cases α <;> fin_cases β <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliMat] <;> ring
  simp_rw [h1]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

lemma partialTraceSubset_pauliString {N : ℕ} (U : Finset (Fin N)) (b : Fin N → Fin 4) :
    partialTraceSubset U (pauliString b) =
      if (∀ x ∈ U, b x = 0) then pauliString b else 0 := by
  unfold partialTraceSubset
  have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  have hterm : ∀ a : Fin N → Fin 4,
      (if (∀ x ∈ U, a x = 0) then ((2 ^ N : ℂ)⁻¹ * (pauliString a * pauliString b).trace) • pauliString a else 0) =
      if a = b then (if (∀ x ∈ U, b x = 0) then pauliString b else 0) else 0 := by
    intro a
    rw [pauliString_trace_mul_eq]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, inv_mul_cancel₀ h2ne, one_smul]
    · simp [hab]
  simp_rw [hterm]; simp

lemma partialTraceSubset_eq_self_of_mem {N : ℕ} {U : Finset (Fin N)} {B : QubitOp N}
    (hB : B ∈ subsetTrivialSubmodule N U) :
    partialTraceSubset U B = B := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
  · rintro _ ⟨a, ha, rfl⟩
    rw [partialTraceSubset_pauliString, if_pos ha]
  · unfold partialTraceSubset; simp
  · intro X Y _ _ hX hY; rw [partialTraceSubset_add, hX, hY]
  · intro c X _ hX; rw [partialTraceSubset_smul, hX]

lemma partialTraceSubset_empty {N : ℕ} (A : QubitOp N) :
    partialTraceSubset ∅ A = A := by
  have hmem : A ∈ subsetTrivialSubmodule N ∅ := by
    rw [pauli_expansion_concrete A]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨a, by simp, rfl⟩
  exact partialTraceSubset_eq_self_of_mem hmem

lemma partialTraceSubset_insert {N : ℕ} (x : Fin N) (U : Finset (Fin N)) (A : QubitOp N) :
    partialTraceSubset (insert x U) A = partialTraceSite x (partialTraceSubset U A) := by
  -- Both sides are linear; verify on the Pauli-string basis.
  rw [pauli_expansion_concrete A]
  have hlinL : ∀ (s : Finset (Fin N → Fin 4)) (c : (Fin N → Fin 4) → ℂ),
      partialTraceSubset (insert x U) (∑ a ∈ s, c a • pauliString a) =
        ∑ a ∈ s, c a • partialTraceSubset (insert x U) (pauliString a) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => unfold partialTraceSubset; simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, partialTraceSubset_add,
        partialTraceSubset_smul, ih]
  have hlinR1 : ∀ (s : Finset (Fin N → Fin 4)) (c : (Fin N → Fin 4) → ℂ),
      partialTraceSubset U (∑ a ∈ s, c a • pauliString a) =
        ∑ a ∈ s, c a • partialTraceSubset U (pauliString a) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => unfold partialTraceSubset; simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, partialTraceSubset_add,
        partialTraceSubset_smul, ih]
  have hlinR2 : ∀ (s : Finset (Fin N → Fin 4)) (f : (Fin N → Fin 4) → QubitOp N),
      partialTraceSite x (∑ a ∈ s, f a) = ∑ a ∈ s, partialTraceSite x (f a) := by
    intro s f
    unfold partialTraceSite
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hlinL, hlinR1, hlinR2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpt_smul : ∀ (c : ℂ) (X : QubitOp N), partialTraceSite x (c • X) = c • partialTraceSite x X := by
    intro c X; unfold partialTraceSite
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum, smul_comm]
  rw [hpt_smul]
  congr 1
  rw [partialTraceSubset_pauliString, partialTraceSubset_pauliString]
  by_cases hU : ∀ y ∈ U, a y = 0
  · rw [if_pos hU]
    by_cases hax : a x = 0
    · have hmem : ∀ y ∈ insert x U, a y = 0 := by
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyU; exact hax; exact hU y hyU
      rw [if_pos hmem]
      symm
      unfold partialTraceSite
      have hterm_eq : ∀ α : Fin 4, pauliSite x α * pauliString a * pauliSite x α = pauliString a := by
        intro α
        unfold pauliSite pauliString
        rw [kronOp_mul, kronOp_mul]
        congr 1; funext y
        by_cases hy : y = x
        · subst hy
          rw [Function.update_self, hax]
          have hsq : pauliMat α * pauliMat 0 * pauliMat α = pauliMat 0 := by
            fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
              simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
          exact hsq
        · rw [Function.update_of_ne hy]
          have hp0 : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
          rw [hp0, Matrix.one_mul, Matrix.mul_one]
      simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
    · have hnot : ¬ ∀ y ∈ insert x U, a y = 0 := fun h ↦ hax (h x (Finset.mem_insert_self x U))
      rw [if_neg hnot]
      -- `partialTraceSite x (pauliString a) = 0` when `a x ≠ 0`.
      symm
      unfold partialTraceSite pauliString pauliSite
      have hp0 : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
      have hsum_single : ∑ α : Fin 4, pauliMat α * pauliMat (a x) * pauliMat α = 0 := by
        have hax' : a x = 1 ∨ a x = 2 ∨ a x = 3 := by
          generalize h : a x = b; fin_cases b
          · exact absurd h hax
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hax' with h1 | h2 | h3
        · rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_four, pauliMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        · rw [h2]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_four, pauliMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        · rw [h3]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_four, pauliMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hfact : ∀ (p q : QubitIdx N) (α : Fin 4),
          (pauliSite x α * pauliString a * pauliSite x α) p q =
          (pauliMat α * pauliMat (a x) * pauliMat α) (p x) (q x) *
            ∏ y ∈ Finset.univ.erase x, pauliMat (a y) (p y) (q y) := by
        intro p q α
        unfold pauliSite pauliString
        rw [kronOp_mul, kronOp_mul]
        simp only [kronOp, Matrix.of_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        congr 1
        · rw [Function.update_self]
        · refine Finset.prod_congr rfl fun y hy ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hy).1, hp0, Matrix.one_mul, Matrix.mul_one]
      ext p q
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, smul_eq_mul]
      change (1 / 4 : ℂ) * (∑ α : Fin 4, (pauliSite x α * pauliString a * pauliSite x α) p q) = 0
      simp_rw [hfact p q, ← Finset.sum_mul]
      have h0entry : (∑ α : Fin 4, (pauliMat α * pauliMat (a x) * pauliMat α) (p x) (q x)) = 0 := by
        have := congr_fun (congr_fun hsum_single (p x)) (q x)
        simpa [Matrix.sum_apply] using this
      rw [h0entry, zero_mul, mul_zero]
  · have hnot : ¬ ∀ y ∈ insert x U, a y = 0 := fun h ↦ hU fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
    rw [if_neg hU, if_neg hnot]
    unfold partialTraceSite; simp

/-- Multi-site replaced product operator `P̃_{s, U → I} = ⊗_y (if y ∈ U then I else P_{s_y})`. -/
noncomputable def globalDepolPReplaceSet {N : ℕ} (s : Fin N → Fin 6) (U : Finset (Fin N)) :
    QubitOp N :=
  kronOp (fun y ↦ if y ∈ U then (1 : Matrix (Fin 2) (Fin 2) ℂ) else depolP (s y))

/-- **Multi-Site Operator Conditioning**: replacing all sites `x ∈ U` by `I` rescales the
product depolarized norm squared by at most `[(1/16)^{|U|}, (9/16)^{|U|}]`. -/
lemma lemma_7_3_multisite_conditioning {N : ℕ} (s s' : Fin N → Fin 6) (U : Finset (Fin N))
    (Y : QubitOp N) :
    (1 / 16 : ℝ) ^ U.card *
        (Matrix.trace (globalDepolPReplaceSet s U * Yᴴ * globalDepolPReplaceSet s' U * Y)).re ≤
      prodDepolNormSq s s' Y ∧
    prodDepolNormSq s s' Y ≤
      (9 / 16 : ℝ) ^ U.card *
        (Matrix.trace (globalDepolPReplaceSet s U * Yᴴ * globalDepolPReplaceSet s' U * Y)).re := by
  -- Helper: single-site replacement on an arbitrary `U` with `x ∉ U`.
  have hstep : ∀ (V : Finset (Fin N)) (x : Fin N) (hx : x ∉ V),
      (1 / 16 : ℝ) *
        (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
          globalDepolPReplaceSet s' (insert x V) * Y)).re ≤
        (Matrix.trace (globalDepolPReplaceSet s V * Yᴴ * globalDepolPReplaceSet s' V * Y)).re ∧
      (Matrix.trace (globalDepolPReplaceSet s V * Yᴴ * globalDepolPReplaceSet s' V * Y)).re ≤
        (9 / 16 : ℝ) *
          (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
            globalDepolPReplaceSet s' (insert x V) * Y)).re := by
    intro V x hx
    let rep : (Fin N → Fin 6) → Matrix (Fin 2) (Fin 2) ℂ → QubitOp N := fun t M ↦
      kronOp (fun y ↦ if y = x then M else if y ∈ V then (1 : Matrix (Fin 2) (Fin 2) ℂ) else depolP (t y))
    have hrep_add : ∀ (t : Fin N → Fin 6) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ),
        rep t (M₁ + M₂) = rep t M₁ + rep t M₂ := by
      intro t M₁ M₂; ext p q
      simp only [rep, kronOp, Matrix.of_apply, Matrix.add_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ (if y = x then M₁ + M₂ else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) (Finset.mem_univ x)]
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ (if y = x then M₁ else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) (Finset.mem_univ x)]
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ (if y = x then M₂ else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) (Finset.mem_univ x)]
      have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          (∏ y ∈ Finset.univ.erase x, (if y = x then M else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) =
          ∏ y ∈ Finset.univ.erase x, (if y ∈ V then 1 else depolP (t y)) (p y) (q y) := fun M ↦
        Finset.prod_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
      rw [h1, h1, h1]; simp only [↓reduceIte, Matrix.add_apply]; ring
    have hrep_smul : ∀ (t : Fin N → Fin 6) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        rep t (c • M) = c • rep t M := by
      intro t c M; ext p q
      simp only [rep, kronOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ (if y = x then c • M else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) (Finset.mem_univ x)]
      rw [← Finset.mul_prod_erase Finset.univ (fun y ↦ (if y = x then M else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) (Finset.mem_univ x)]
      have h1 : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
          (∏ y ∈ Finset.univ.erase x, (if y = x then K else if y ∈ V then 1 else depolP (t y)) (p y) (q y)) =
          ∏ y ∈ Finset.univ.erase x, (if y ∈ V then 1 else depolP (t y)) (p y) (q y) := fun K ↦
        Finset.prod_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
      rw [h1, h1]; simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]; ring
    have hrep_sq : ∀ (t : Fin N → Fin 6) (M : Matrix (Fin 2) (Fin 2) ℂ), Mᴴ = M →
        rep t (M * M) =
          (kronOp (fun y ↦ if y = x then M else if y ∈ V then 1 else depolPHalf (t y)))ᴴ *
          kronOp (fun y ↦ if y = x then M else if y ∈ V then 1 else depolPHalf (t y)) := by
      intro t M hMh
      rw [kronOp_conjTranspose, kronOp_mul]; dsimp only [rep]; congr 1; funext y
      by_cases hy : y = x
      · subst hy; simp [hMh]
      · by_cases hyV : y ∈ V <;> simp [hy, hyV, depolPHalf_herm, depolPHalf_sq]
    have hrep_V : ∀ t : Fin N → Fin 6, rep t (depolP (t x)) = globalDepolPReplaceSet t V := by
      intro t; dsimp only [rep]; unfold globalDepolPReplaceSet; congr 1; funext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]
    have hrep_ins : ∀ t : Fin N → Fin 6, rep t 1 = globalDepolPReplaceSet t (insert x V) := by
      intro t; dsimp only [rep]; unfold globalDepolPReplaceSet; congr 1; funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    have hrep_one_sq : ∀ t : Fin N → Fin 6, ∃ L : QubitOp N, rep t 1 = Lᴴ * L := fun t ↦
      ⟨_, by simpa [Matrix.mul_one] using hrep_sq t 1 Matrix.conjTranspose_one⟩
    have hrep_dep_sq : ∀ t : Fin N → Fin 6, ∃ L : QubitOp N, rep t (depolP (t x)) = Lᴴ * L := fun t ↦
      ⟨_, by simpa [depolPHalf_sq] using hrep_sq t (depolPHalf (t x)) (depolPHalf_herm (t x))⟩
    have hlow_L : ∀ R : QubitOp N,
        (1 / 4 : ℝ) * (Matrix.trace (rep s 1 * Yᴴ * (Rᴴ * R) * Y)).re ≤
          (Matrix.trace (rep s (depolP (s x)) * Yᴴ * (Rᴴ * R) * Y)).re := by
      intro R
      rw [depolP_sub_quarter (s x), hrep_add, hrep_smul, hrep_smul,
        Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have h1 : (Matrix.trace (((1 / 4 : ℂ) • rep s 1) * Yᴴ * (Rᴴ * R) * Y)).re =
          (1 / 4 : ℝ) * (Matrix.trace (rep s 1 * Yᴴ * (Rᴴ * R) * Y)).re := by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      have h2 : 0 ≤ (Matrix.trace (((1 / 8 : ℂ) • rep s ((1 + signedPauli (s x)) * (1 + signedPauli (s x)))) *
          Yᴴ * (Rᴴ * R) * Y)).re := by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        refine mul_nonneg (by norm_num) ?_
        have hMh : (1 + signedPauli (s x))ᴴ = 1 + signedPauli (s x) := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, signedPauli_herm]
        rw [hrep_sq s _ hMh]; exact trace_quad_nonneg _ R Y
      linarith
    have hlow_R : ∀ L : QubitOp N,
        (1 / 4 : ℝ) * (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' 1 * Y)).re ≤
          (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' (depolP (s' x)) * Y)).re := by
      intro L
      rw [depolP_sub_quarter (s' x), hrep_add, hrep_smul, hrep_smul,
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have h1 : (Matrix.trace ((Lᴴ * L) * Yᴴ * ((1 / 4 : ℂ) • rep s' 1) * Y)).re =
          (1 / 4 : ℝ) * (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' 1 * Y)).re := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      have h2 : 0 ≤ (Matrix.trace ((Lᴴ * L) * Yᴴ * ((1 / 8 : ℂ) •
          rep s' ((1 + signedPauli (s' x)) * (1 + signedPauli (s' x)))) * Y)).re := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        refine mul_nonneg (by norm_num) ?_
        have hMh : (1 + signedPauli (s' x))ᴴ = 1 + signedPauli (s' x) := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, signedPauli_herm]
        rw [hrep_sq s' _ hMh]; exact trace_quad_nonneg L _ Y
      linarith
    have hup_L : ∀ R : QubitOp N,
        (Matrix.trace (rep s (depolP (s x)) * Yᴴ * (Rᴴ * R) * Y)).re ≤
          (3 / 4 : ℝ) * (Matrix.trace (rep s 1 * Yᴴ * (Rᴴ * R) * Y)).re := by
      intro R
      have h34 := congr_arg (rep s) (three_quarter_sub_depolP (s x))
      rw [hrep_smul, hrep_add, hrep_smul] at h34
      have htr : (Matrix.trace (((3 / 4 : ℂ) • rep s 1) * Yᴴ * (Rᴴ * R) * Y)).re =
          (Matrix.trace (rep s (depolP (s x)) * Yᴴ * (Rᴴ * R) * Y)).re +
          (Matrix.trace (((1 / 8 : ℂ) • rep s ((1 - signedPauli (s x)) * (1 - signedPauli (s x)))) *
            Yᴴ * (Rᴴ * R) * Y)).re := by
        rw [h34, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have h1 : (Matrix.trace (((3 / 4 : ℂ) • rep s 1) * Yᴴ * (Rᴴ * R) * Y)).re =
          (3 / 4 : ℝ) * (Matrix.trace (rep s 1 * Yᴴ * (Rᴴ * R) * Y)).re := by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      have h2 : 0 ≤ (Matrix.trace (((1 / 8 : ℂ) • rep s ((1 - signedPauli (s x)) * (1 - signedPauli (s x)))) *
          Yᴴ * (Rᴴ * R) * Y)).re := by
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        refine mul_nonneg (by norm_num) ?_
        have hMh : (1 - signedPauli (s x))ᴴ = 1 - signedPauli (s x) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, signedPauli_herm]
        rw [hrep_sq s _ hMh]; exact trace_quad_nonneg _ R Y
      linarith
    have hup_R : ∀ L : QubitOp N,
        (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' (depolP (s' x)) * Y)).re ≤
          (3 / 4 : ℝ) * (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' 1 * Y)).re := by
      intro L
      have h34 := congr_arg (rep s') (three_quarter_sub_depolP (s' x))
      rw [hrep_smul, hrep_add, hrep_smul] at h34
      have htr : (Matrix.trace ((Lᴴ * L) * Yᴴ * ((3 / 4 : ℂ) • rep s' 1) * Y)).re =
          (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' (depolP (s' x)) * Y)).re +
          (Matrix.trace ((Lᴴ * L) * Yᴴ * ((1 / 8 : ℂ) •
            rep s' ((1 - signedPauli (s' x)) * (1 - signedPauli (s' x)))) * Y)).re := by
        rw [h34, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have h1 : (Matrix.trace ((Lᴴ * L) * Yᴴ * ((3 / 4 : ℂ) • rep s' 1) * Y)).re =
          (3 / 4 : ℝ) * (Matrix.trace ((Lᴴ * L) * Yᴴ * rep s' 1 * Y)).re := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      have h2 : 0 ≤ (Matrix.trace ((Lᴴ * L) * Yᴴ * ((1 / 8 : ℂ) •
          rep s' ((1 - signedPauli (s' x)) * (1 - signedPauli (s' x)))) * Y)).re := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        refine mul_nonneg (by norm_num) ?_
        have hMh : (1 - signedPauli (s' x))ᴴ = 1 - signedPauli (s' x) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, signedPauli_herm]
        rw [hrep_sq s' _ hMh]; exact trace_quad_nonneg L _ Y
      linarith
    rcases hrep_one_sq s with ⟨L1, hL1⟩
    rcases hrep_one_sq s' with ⟨R1, hR1⟩
    rcases hrep_dep_sq s with ⟨Ld, hLd⟩
    rcases hrep_dep_sq s' with ⟨Rd, hRd⟩
    rw [← hrep_V s, ← hrep_V s', ← hrep_ins s, ← hrep_ins s']
    constructor
    · have ha := hlow_L Rd; rw [← hRd] at ha
      have hb := hlow_R L1; rw [← hL1] at hb
      linarith
    · have ha := hup_L Rd; rw [← hRd] at ha
      have hb := hup_R L1; rw [← hL1] at hb
      linarith
  -- Induct on `U`.
  induction U using Finset.induction_on with
  | empty =>
    have hempty : ∀ t : Fin N → Fin 6, globalDepolPReplaceSet t ∅ = globalDepolP N t := fun t ↦ by
      unfold globalDepolPReplaceSet globalDepolP; simp
    simp only [Finset.card_empty, pow_zero, one_mul, hempty]
    exact ⟨le_rfl, le_rfl⟩
  | insert x V hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ, pow_succ]
    have hs := hstep V x hx
    constructor
    · calc (1 / 16 : ℝ) ^ V.card * (1 / 16 : ℝ) *
              (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
                globalDepolPReplaceSet s' (insert x V) * Y)).re
          = (1 / 16 : ℝ) ^ V.card * ((1 / 16 : ℝ) *
              (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
                globalDepolPReplaceSet s' (insert x V) * Y)).re) := by ring
        _ ≤ (1 / 16 : ℝ) ^ V.card *
              (Matrix.trace (globalDepolPReplaceSet s V * Yᴴ *
                globalDepolPReplaceSet s' V * Y)).re :=
            mul_le_mul_of_nonneg_left hs.1 (by positivity)
        _ ≤ prodDepolNormSq s s' Y := ih.1
    · calc prodDepolNormSq s s' Y
          ≤ (9 / 16 : ℝ) ^ V.card *
              (Matrix.trace (globalDepolPReplaceSet s V * Yᴴ *
                globalDepolPReplaceSet s' V * Y)).re := ih.2
        _ ≤ (9 / 16 : ℝ) ^ V.card * ((9 / 16 : ℝ) *
              (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
                globalDepolPReplaceSet s' (insert x V) * Y)).re) :=
            mul_le_mul_of_nonneg_left hs.2 (by positivity)
        _ = (9 / 16 : ℝ) ^ V.card * (9 / 16 : ℝ) *
              (Matrix.trace (globalDepolPReplaceSet s (insert x V) * Yᴴ *
                globalDepolPReplaceSet s' (insert x V) * Y)).re := by ring

set_option maxHeartbeats 800000 in
private lemma partialTraceSubset_comm_kron {N : ℕ} (U : Finset (Fin N))
    (M₁ M₂ : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (hM₁ : ∀ x ∈ U, M₁ x = 1) (hM₂ : ∀ x ∈ U, M₂ x = 1) (X : QubitOp N) :
    kronOp M₁ * partialTraceSubset U X * kronOp M₂ =
      partialTraceSubset U (kronOp M₁ * X * kronOp M₂) := by
  induction U using Finset.induction_on generalizing X with
  | empty => simp [partialTraceSubset_empty]
  | insert x V hx ih =>
    rw [partialTraceSubset_insert, partialTraceSubset_insert]
    have hcomm_site : ∀ Z : QubitOp N,
        kronOp M₁ * partialTraceSite x Z * kronOp M₂ =
          partialTraceSite x (kronOp M₁ * Z * kronOp M₂) := by
      intro Z
      unfold partialTraceSite
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have h1 : kronOp M₁ * pauliSite x α = pauliSite x α * kronOp M₁ := by
        unfold pauliSite pauliString
        rw [kronOp_mul, kronOp_mul]; congr 1; funext y
        by_cases hy : y = x
        · subst hy; rw [hM₁ y (Finset.mem_insert_self y V), Matrix.one_mul, Matrix.mul_one]
        · rw [Function.update_of_ne hy]
          have hp0 : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
          rw [hp0, Matrix.mul_one, Matrix.one_mul]
      have h2 : pauliSite x α * kronOp M₂ = kronOp M₂ * pauliSite x α := by
        unfold pauliSite pauliString
        rw [kronOp_mul, kronOp_mul]; congr 1; funext y
        by_cases hy : y = x
        · subst hy; rw [hM₂ y (Finset.mem_insert_self y V), Matrix.one_mul, Matrix.mul_one]
        · rw [Function.update_of_ne hy]
          have hp0 : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
          rw [hp0, Matrix.mul_one, Matrix.one_mul]
      calc kronOp M₁ * (pauliSite x α * Z * pauliSite x α) * kronOp M₂
          = (kronOp M₁ * pauliSite x α) * Z * (pauliSite x α * kronOp M₂) := by
            simp only [Matrix.mul_assoc]
        _ = (pauliSite x α * kronOp M₁) * Z * (kronOp M₂ * pauliSite x α) := by rw [h1, h2]
        _ = pauliSite x α * (kronOp M₁ * Z * kronOp M₂) * pauliSite x α := by
            simp only [Matrix.mul_assoc]
    rw [hcomm_site, ih (fun y hy ↦ hM₁ y (Finset.mem_insert_of_mem hy))
      (fun y hy ↦ hM₂ y (Finset.mem_insert_of_mem hy))]

private lemma partialTraceSubset_self_adj {N : ℕ} (U : Finset (Fin N)) (A B : QubitOp N) :
    hsInner (partialTraceSubset U A) B = hsInner A (partialTraceSubset U B) := by
  unfold hsInner partialTraceSubset
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · rw [Matrix.conjTranspose_smul, pauliString_herm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hstar : star ((2 ^ N : ℂ)⁻¹ * (pauliString a * A).trace) =
        (2 ^ N : ℂ)⁻¹ * (Aᴴ * pauliString a).trace := by
      have h2 : star (2 : ℂ) = (2 : ℂ) := by simp
      rw [star_mul', star_inv₀, star_pow, h2, ← Matrix.trace_conjTranspose,
        Matrix.conjTranspose_mul, pauliString_herm, mul_comm]
    rw [hstar]; ring
  · simp

set_option maxHeartbeats 800000 in
/-- Under the replaced metric `P̃_{s, U → I}, P̃_{s', U → I}`, the multi-site operator
`1 - E_U` is contractive (an orthogonal projection). -/
lemma globalDepolPReplaceSet_sub_partialTrace_le {N : ℕ} (s s' : Fin N → Fin 6)
    (U : Finset (Fin N)) (Y : QubitOp N) :
    (Matrix.trace (globalDepolPReplaceSet s U * (Y - partialTraceSubset U Y)ᴴ *
        globalDepolPReplaceSet s' U * (Y - partialTraceSubset U Y))).re ≤
      (Matrix.trace (globalDepolPReplaceSet s U * Yᴴ * globalDepolPReplaceSet s' U * Y)).re := by
  let L : QubitOp N := kronOp (fun y ↦ if y ∈ U then 1 else depolPHalf (s y))
  let R : QubitOp N := kronOp (fun y ↦ if y ∈ U then 1 else depolPHalf (s' y))
  have hLh : Lᴴ = L := by
    dsimp only [L]; rw [kronOp_conjTranspose]; congr 1; funext y
    by_cases hy : y ∈ U <;> simp [hy, depolPHalf_herm]
  have hRh : Rᴴ = R := by
    dsimp only [R]; rw [kronOp_conjTranspose]; congr 1; funext y
    by_cases hy : y ∈ U <;> simp [hy, depolPHalf_herm]
  have hLsq : L * L = globalDepolPReplaceSet s U := by
    dsimp only [L]; rw [kronOp_mul]; unfold globalDepolPReplaceSet; congr 1; funext y
    by_cases hy : y ∈ U <;> simp [hy, depolPHalf_sq]
  have hRsq : R * R = globalDepolPReplaceSet s' U := by
    dsimp only [R]; rw [kronOp_mul]; unfold globalDepolPReplaceSet; congr 1; funext y
    by_cases hy : y ∈ U <;> simp [hy, depolPHalf_sq]
  have htr_hs : ∀ X : QubitOp N,
      (Matrix.trace (globalDepolPReplaceSet s U * Xᴴ * globalDepolPReplaceSet s' U * X)).re =
        hsNormSq (R * X * L) := by
    intro X
    unfold hsNormSq hsInner
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hLh, hRh, ← hLsq, ← hRsq]
    congr 1
    calc Matrix.trace ((L * L) * Xᴴ * (R * R) * X)
        = Matrix.trace (L * (L * Xᴴ * R * R * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((L * Xᴴ * R * R * X) * L) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (L * (Xᴴ * R) * (R * X * L)) := by simp only [Matrix.mul_assoc]
  rw [htr_hs, htr_hs]
  set Z : QubitOp N := R * Y * L
  have hZ_sub : R * (Y - partialTraceSubset U Y) * L = Z - partialTraceSubset U Z := by
    dsimp only [Z]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    exact partialTraceSubset_comm_kron U _ _ (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx]) Y
  rw [hZ_sub]
  have hpyth : hsNormSq Z = hsNormSq (partialTraceSubset U Z) + hsNormSq (Z - partialTraceSubset U Z) := by
    have horth : hsInner (partialTraceSubset U Z) (Z - partialTraceSubset U Z) = 0 := by
      have hidem : partialTraceSubset U (partialTraceSubset U Z) = partialTraceSubset U Z := by
        refine partialTraceSubset_eq_self_of_mem ?_
        unfold partialTraceSubset
        refine Submodule.sum_mem _ fun a _ ↦ ?_
        split_ifs with ha
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
        · exact Submodule.zero_mem _
      rw [partialTraceSubset_self_adj, partialTraceSubset_sub, hidem, sub_self]
      unfold hsInner; simp
    have hsplit : Z = partialTraceSubset U Z + (Z - partialTraceSubset U Z) := by abel
    conv_lhs => rw [hsplit]
    unfold hsNormSq hsInner
    have h1 : ((partialTraceSubset U Z + (Z - partialTraceSubset U Z))ᴴ *
        (partialTraceSubset U Z + (Z - partialTraceSubset U Z))).trace =
        ((partialTraceSubset U Z)ᴴ * partialTraceSubset U Z).trace +
        ((partialTraceSubset U Z)ᴴ * (Z - partialTraceSubset U Z)).trace +
        ((Z - partialTraceSubset U Z)ᴴ * partialTraceSubset U Z).trace +
        ((Z - partialTraceSubset U Z)ᴴ * (Z - partialTraceSubset U Z)).trace := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]; ring
    rw [h1]
    have horth' : ((Z - partialTraceSubset U Z)ᴴ * partialTraceSubset U Z).trace = 0 := by
      have hconj := congr_arg star horth
      unfold hsInner at hconj
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hconj
      simpa using hconj
    have horth_tr : ((partialTraceSubset U Z)ᴴ * (Z - partialTraceSubset U Z)).trace = 0 := horth
    rw [horth_tr, horth']
    simp
  have hnn : 0 ≤ hsNormSq (partialTraceSubset U Z) := by
    unfold hsNormSq hsInner
    have := trace_quad_nonneg (1 : QubitOp N) (1 : QubitOp N) (partialTraceSubset U Z)
    simpa using this
  linarith

/-- **Lemma 7.3(1) — Literal Multi-Site Eq. (7.10)**:
For every `s, s' : Fin N → Fin 6`, every subset `U : Finset (Fin N)`, and every `A : QubitOp N`:
1. `prodDepolNormSq s s' (A - partialTraceSubset U A) ≤ 9 ^ U.card * prodDepolDistSq s s' (subsetTrivialSubmodule N U) A`
2. `prodDepolDistSq s s' (subsetTrivialSubmodule N U) A ≤ ∑ x ∈ U, prodDepolDistSq s s' (singleSiteTrivialSubmodule N x) A`
3. Combined: `prodDepolNormSq s s' (A - partialTraceSubset U A) ≤ 9 ^ U.card * ∑ x ∈ U, prodDepolDistSq s s' (singleSiteTrivialSubmodule N x) A`. -/
theorem lemma_7_3_part1_eq_7_10 {N : ℕ} (s s' : Fin N → Fin 6) (U : Finset (Fin N)) (A : QubitOp N) :
    prodDepolNormSq s s' (A - partialTraceSubset U A) ≤
      (9 : ℝ) ^ U.card * prodDepolDistSq s s' (subsetTrivialSubmodule N U) A ∧
    prodDepolDistSq s s' (subsetTrivialSubmodule N U) A ≤
      ∑ x ∈ U, prodDepolDistSq s s' (singleSiteTrivialSubmodule N x) A ∧
    prodDepolNormSq s s' (A - partialTraceSubset U A) ≤
      (9 : ℝ) ^ U.card * ∑ x ∈ U, prodDepolDistSq s s' (singleSiteTrivialSubmodule N x) A := by
  -- Part 1: `‖(1 - E_U) A‖_{s,s'}² ≤ 9^{|U|} dist²(A, V_{(U^c)})`.
  have h1 : prodDepolNormSq s s' (A - partialTraceSubset U A) ≤
      (9 : ℝ) ^ U.card * prodDepolDistSq s s' (subsetTrivialSubmodule N U) A := by
    have hbound_B : ∀ B ∈ subsetTrivialSubmodule N U,
        prodDepolNormSq s s' (A - partialTraceSubset U A) ≤
          (9 : ℝ) ^ U.card * prodDepolNormSq s s' (A - B) := by
      intro B hB
      have hsame : (A - B) - partialTraceSubset U (A - B) = A - partialTraceSubset U A := by
        rw [partialTraceSubset_sub, partialTraceSubset_eq_self_of_mem hB]; abel
      rw [← hsame]
      have hc1 := (lemma_7_3_multisite_conditioning s s' U ((A - B) - partialTraceSubset U (A - B))).2
      have hcontr := globalDepolPReplaceSet_sub_partialTrace_le s s' U (A - B)
      have hc2 := (lemma_7_3_multisite_conditioning s s' U (A - B)).1
      calc prodDepolNormSq s s' ((A - B) - partialTraceSubset U (A - B))
          ≤ (9 / 16 : ℝ) ^ U.card *
              (Matrix.trace (globalDepolPReplaceSet s U *
                ((A - B) - partialTraceSubset U (A - B))ᴴ *
                globalDepolPReplaceSet s' U *
                ((A - B) - partialTraceSubset U (A - B)))).re := hc1
        _ ≤ (9 / 16 : ℝ) ^ U.card *
              (Matrix.trace (globalDepolPReplaceSet s U * (A - B)ᴴ *
                globalDepolPReplaceSet s' U * (A - B))).re :=
            mul_le_mul_of_nonneg_left hcontr (by positivity)
        _ = (9 : ℝ) ^ U.card * ((1 / 16 : ℝ) ^ U.card *
              (Matrix.trace (globalDepolPReplaceSet s U * (A - B)ᴴ *
                globalDepolPReplaceSet s' U * (A - B))).re) := by
            rw [← mul_assoc, ← mul_pow]; congr 2; norm_num
        _ ≤ (9 : ℝ) ^ U.card * prodDepolNormSq s s' (A - B) :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h9pos : (0 : ℝ) < (9 : ℝ) ^ U.card := by positivity
    have hdiv : ((9 : ℝ) ^ U.card)⁻¹ * prodDepolNormSq s s' (A - partialTraceSubset U A) ≤
        prodDepolDistSq s s' (subsetTrivialSubmodule N U) A := by
      unfold prodDepolDistSq
      apply le_csInf
      · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
      · rintro r ⟨B, hB, rfl⟩
        rw [inv_mul_le_iff₀ h9pos]
        exact hbound_B B hB
    exact (inv_mul_le_iff₀ h9pos).mp hdiv
  -- Part 2: `dist²(A, V_{(U^c)}) ≤ ∑_{x ∈ U} dist²(A, V_{(x)})` via `prodDepolBasis`.
  have h2 : prodDepolDistSq s s' (subsetTrivialSubmodule N U) A ≤
      ∑ x ∈ U, prodDepolDistSq s s' (singleSiteTrivialSubmodule N x) A := by
    let c : (Fin N → Fin 4) → ℂ := fun a ↦ prodDepolInner s s' (prodDepolBasis s s' a) A
    let B : QubitOp N := ∑ a : Fin N → Fin 4,
      (if (∀ x ∈ U, a x = 0) then c a else 0) • prodDepolBasis s s' a
    have hB_mem : B ∈ subsetTrivialSubmodule N U := by
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      split_ifs with ha
      · refine Submodule.smul_mem _ _ ?_
        have hmem_all : ∀ x ∈ U, prodDepolBasis s s' a ∈ singleSiteTrivialSubmodule N x :=
          fun x hx ↦ prodDepolBasis_mem_singleSiteTrivial s s' x (ha x hx)
        rw [pauli_expansion_concrete (prodDepolBasis s s' a)]
        refine Submodule.sum_mem _ fun b _ ↦ ?_
        by_cases hb : ∀ x ∈ U, b x = 0
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
        · push Not at hb
          rcases hb with ⟨x, hxU, hbx⟩
          have hzero : (2 ^ N : ℂ)⁻¹ * (pauliString b * prodDepolBasis s s' a).trace = 0 := by
            have htr0 : ∀ Z ∈ singleSiteTrivialSubmodule N x, (pauliString b * Z).trace = 0 := by
              intro Z hZ
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
              · rintro _ ⟨d, hdx, rfl⟩
                rw [pauliString_trace_mul_eq, if_neg]
                intro heq; subst heq; exact hbx hdx
              · simp
              · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.trace_add, hX, hY, add_zero]
              · intro k X _ hX; rw [Matrix.mul_smul, Matrix.trace_smul, hX, smul_zero]
            rw [htr0 _ (hmem_all x hxU), mul_zero]
          have hterm0 : ((1 / (2 : ℂ) ^ N) * (pauliString b * prodDepolBasis s s' a).trace) • pauliString b = 0 := by
            rw [one_div, hzero, zero_smul]
          rw [hterm0]; exact Submodule.zero_mem (subsetTrivialSubmodule N U)
      · rw [zero_smul]; exact Submodule.zero_mem _
    have hAB : A - B = ∑ a : Fin N → Fin 4,
        (if (∀ x ∈ U, a x = 0) then 0 else c a) • prodDepolBasis s s' a := by
      conv_lhs => rw [prodDepolBasis_expand s s' A]
      dsimp only [B, c]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    have hdist_le : prodDepolDistSq s s' (subsetTrivialSubmodule N U) A ≤ prodDepolNormSq s s' (A - B) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact prodDepolNormSq_nonneg _ _ _⟩ ⟨B, hB_mem, rfl⟩
    rw [hAB, prodDepolNormSq_expand] at hdist_le
    refine le_trans hdist_le ?_
    simp_rw [prodDepolDistSq_singleSite_eq]
    calc ∑ a : Fin N → Fin 4, ‖if ∀ x ∈ U, a x = 0 then (0 : ℂ) else c a‖ ^ 2
        ≤ ∑ a : Fin N → Fin 4, ∑ x ∈ U, if a x ≠ 0 then ‖c a‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : ∀ x ∈ U, a x = 0
          · rw [if_pos ha, norm_zero, zero_pow two_ne_zero]
            exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity
          · rw [if_neg ha]
            push Not at ha
            rcases ha with ⟨x₀, hx₀U, hx₀ne⟩
            calc ‖c a‖ ^ 2
                = if a x₀ ≠ 0 then ‖c a‖ ^ 2 else 0 := (if_pos hx₀ne).symm
              _ ≤ ∑ x ∈ U, if a x ≠ 0 then ‖c a‖ ^ 2 else 0 :=
                  Finset.single_le_sum (f := fun x ↦ if a x ≠ 0 then ‖c a‖ ^ 2 else 0)
                    (fun x _ ↦ by split_ifs <;> positivity) hx₀U
      _ = ∑ x ∈ U, ∑ a : Fin N → Fin 4, if a x ≠ 0 then ‖c a‖ ^ 2 else 0 := Finset.sum_comm
      _ = ∑ x ∈ U, ∑ a ∈ Finset.univ.filter (fun a : Fin N → Fin 4 ↦ a x ≠ 0), ‖c a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
  exact ⟨h1, h2, le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))⟩

/-! ### 2. Lemma A.3: Multi-Type Connected-Polymer-to-Tree Bridge (Literal Eq. A.4) -/

/-- Support of a multi-type polymer `γ : Finset ι` under `supp : ι → Finset (Fin N)`. -/
def multiTypePolySupp {N : ℕ} {ι : Type*} (supp : ι → Finset (Fin N)) (γ : Finset ι) :
    Finset (Fin N) :=
  γ.biUnion supp

/-- Connectivity of a multi-type polymer `γ : Finset ι`: nonempty and admits no nontrivial
support-disjoint bipartition. -/
def isConnectedMultiPolymer {N : ℕ} {ι : Type*} [DecidableEq ι]
    (supp : ι → Finset (Fin N)) (γ : Finset ι) : Prop :=
  γ.Nonempty ∧
    ∀ γ₁ γ₂ : Finset ι, γ₁.Nonempty → γ₂.Nonempty → γ₁ ∪ γ₂ = γ →
      Disjoint γ₁ γ₂ → (multiTypePolySupp supp γ₁ ∩ multiTypePolySupp supp γ₂).Nonempty

/-- Finset of all connected multi-type polymers `γ ⊆ F`. -/
noncomputable def multiTypeConnectedPolymers {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N)) : Finset (Finset ι) := by
  classical
  exact F.powerset.filter (fun γ ↦ isConnectedMultiPolymer supp γ)

/-- Multi-type polymer-to-tree bridge: for any `F : Finset ι` with nonempty supports and
nonnegative weights `μ`, the sum of `∏ e ∈ γ, μ e` over connected polymers `γ ⊆ F`
containing `e₀` of cardinality `≤ h + 1` is bounded by `multiTypeTreeSum F supp μ h e₀`. -/
theorem sum_multiTypeConnectedPolymers_le_treeSum {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N))
    (hne : ∀ e ∈ F, (supp e).Nonempty)
    (μ : ι → ℝ) (hμ_nn : ∀ e ∈ F, 0 ≤ μ e) :
    ∀ h : ℕ, ∀ e₀ ∈ F,
      ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ h + 1),
          ∏ e ∈ γ, μ e ≤
        multiTypeTreeSum F supp μ h e₀ := by
  classical
  have hcomp_decomp : ∀ S : Finset ι, S ⊆ F →
      ∃ I : Finset (Finset ι),
        (∀ C ∈ I, C ∈ multiTypeConnectedPolymers F supp) ∧
        (∀ C₁ ∈ I, ∀ C₂ ∈ I, C₁ ≠ C₂ →
          Disjoint (multiTypePolySupp supp C₁) (multiTypePolySupp supp C₂)) ∧
        I.biUnion id = S := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSF
      by_cases hS : S = ∅
      · subst hS; exact ⟨∅, by simp, by simp, by simp⟩
      · by_cases hconn : isConnectedMultiPolymer supp S
        · refine ⟨{S}, ?_, by simp, by simp⟩
          intro C hC; rw [Finset.mem_singleton.mp hC]
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSF, hconn⟩
        · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
          unfold isConnectedMultiPolymer at hconn
          push Not at hconn
          rcases hconn hSne with ⟨S₁, S₂, hS₁ne, hS₂ne, hU, hdisj, hsupp_empty⟩
          have hsupp_disj : Disjoint (multiTypePolySupp supp S₁) (multiTypePolySupp supp S₂) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hsupp_empty
          have hS₁ss : S₁ ⊂ S := by
            rw [← hU]; refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
            intro heq
            rcases hS₂ne with ⟨e, he⟩
            have he1 : e ∈ S₁ := by rw [heq]; exact Finset.mem_union_right _ he
            exact Finset.disjoint_left.mp hdisj he1 he
          have hS₂ss : S₂ ⊂ S := by
            rw [← hU]; refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
            intro heq
            rcases hS₁ne with ⟨e, he⟩
            have he2 : e ∈ S₂ := by rw [heq]; exact Finset.mem_union_left _ he
            exact Finset.disjoint_left.mp hdisj he he2
          rcases ih S₁ hS₁ss (Finset.Subset.trans hS₁ss.subset hSF) with ⟨I₁, hI₁c, hI₁d, hI₁u⟩
          rcases ih S₂ hS₂ss (Finset.Subset.trans hS₂ss.subset hSF) with ⟨I₂, hI₂c, hI₂d, hI₂u⟩
          refine ⟨I₁ ∪ I₂, ?_, ?_, ?_⟩
          · intro C hC; rcases Finset.mem_union.mp hC with h1 | h2
            · exact hI₁c C h1
            · exact hI₂c C h2
          · intro C₁ hC₁ C₂ hC₂ hneC
            have hsub1 : ∀ C ∈ I₁, multiTypePolySupp supp C ⊆ multiTypePolySupp supp S₁ := by
              intro C hC x hx
              rcases Finset.mem_biUnion.mp hx with ⟨e, heC, hxe⟩
              exact Finset.mem_biUnion.mpr ⟨e, by rw [← hI₁u]; exact Finset.mem_biUnion.mpr ⟨C, hC, heC⟩, hxe⟩
            have hsub2 : ∀ C ∈ I₂, multiTypePolySupp supp C ⊆ multiTypePolySupp supp S₂ := by
              intro C hC x hx
              rcases Finset.mem_biUnion.mp hx with ⟨e, heC, hxe⟩
              exact Finset.mem_biUnion.mpr ⟨e, by rw [← hI₂u]; exact Finset.mem_biUnion.mpr ⟨C, hC, heC⟩, hxe⟩
            rcases Finset.mem_union.mp hC₁ with h1a | h1b <;>
              rcases Finset.mem_union.mp hC₂ with h2a | h2b
            · exact hI₁d C₁ h1a C₂ h2a hneC
            · exact hsupp_disj.mono (hsub1 C₁ h1a) (hsub2 C₂ h2b)
            · exact (hsupp_disj.mono (hsub1 C₂ h2a) (hsub2 C₁ h1b)).symm
            · exact hI₂d C₁ h1b C₂ h2b hneC
          · rw [Finset.union_biUnion, hI₁u, hI₂u, hU]
  intro h
  induction h with
  | zero =>
    intro e₀ he₀
    rw [multiTypeTreeSum]
    have hsub : (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ 1) ⊆ {{e₀}} := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨_, he₀γ, hcard⟩
      rw [Finset.mem_singleton]
      have h1 : γ.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨e₀, he₀γ⟩)
      rcases Finset.card_eq_one.mp h1 with ⟨e', rfl⟩
      rw [Finset.mem_singleton.mp he₀γ]
    calc ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ 1), ∏ e ∈ γ, μ e
        ≤ ∑ γ ∈ ({{e₀}} : Finset (Finset ι)), ∏ e ∈ γ, μ e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ hγ _ ↦ by
            rw [Finset.mem_singleton.mp hγ, Finset.prod_singleton]; exact hμ_nn e₀ he₀
      _ = μ e₀ := by simp
  | succ h ih =>
    intro e₀ he₀
    rw [multiTypeTreeSum]
    let N₀ : Finset ι := F.filter (fun e' ↦ (supp e₀ ∩ supp e').Nonempty)
    let Fam : ι → Finset (Finset ι) := fun e' ↦
      (multiTypeConnectedPolymers F supp).filter (fun C ↦ e' ∈ C ∧ C.card ≤ h + 1)
    let dom := (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ h + 2)
    let target := N₀.powerset.sigma (fun T ↦ T.pi Fam)
    let rep : Finset ι → ι := fun C ↦
      if hneCN : (C ∩ N₀).Nonempty then hneCN.choose else e₀
    have hmap : ∀ γ ∈ dom,
        ∃ p ∈ target, (∏ e ∈ γ, μ e = μ e₀ * ∏ e' ∈ p.1.attach, ∏ e ∈ p.2 e'.1 e'.2, μ e) ∧
          γ = insert e₀ (p.1.attach.biUnion fun e' ↦ p.2 e'.1 e'.2) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγc, he₀γ, hcardγ⟩
      have hγF : γ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hγc).1
      rcases hcomp_decomp (γ.erase e₀) (Finset.Subset.trans (Finset.erase_subset _ _) hγF) with
        ⟨I, hIc, hId, hIu⟩
      have hhits : ∀ C ∈ I, (C ∩ N₀).Nonempty ∧ C ∈ Fam (rep C) := by
        intro C hCI
        have hCsub_erase : C ⊆ γ.erase e₀ := fun e he ↦ by
          rw [← hIu]; exact Finset.mem_biUnion.mpr ⟨C, hCI, he⟩
        have hCsub_γ : C ⊆ γ := Finset.Subset.trans hCsub_erase (Finset.erase_subset _ _)
        have hCconn : isConnectedMultiPolymer supp C := (Finset.mem_filter.mp (hIc C hCI)).2
        have hCne : C.Nonempty := hCconn.1
        have hCF : C ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp (hIc C hCI)).1
        have hhit : (C ∩ N₀).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj_e₀ : Disjoint (multiTypePolySupp supp C) (supp e₀) := by
            rw [Finset.disjoint_left]
            intro x hxC hxe₀
            rcases Finset.mem_biUnion.mp hxC with ⟨e, heC, hxe⟩
            have heN₀ : e ∈ N₀ := Finset.mem_filter.mpr ⟨hCF heC, ⟨x, Finset.mem_inter.mpr ⟨hxe₀, hxe⟩⟩⟩
            have : e ∈ C ∩ N₀ := Finset.mem_inter.mpr ⟨heC, heN₀⟩
            rw [hempty] at this; exact Finset.notMem_empty e this
          have hdisj_rest : Disjoint (multiTypePolySupp supp C) (multiTypePolySupp supp (γ \ C)) := by
            rw [Finset.disjoint_left]
            intro x hxC hxr
            rcases Finset.mem_biUnion.mp hxr with ⟨e, heR, hxe⟩
            rcases Finset.mem_sdiff.mp heR with ⟨heγ, henotC⟩
            by_cases hee₀ : e = e₀
            · subst hee₀; exact Finset.disjoint_left.mp hdisj_e₀ hxC hxe
            · have he_er : e ∈ γ.erase e₀ := Finset.mem_erase.mpr ⟨hee₀, heγ⟩
              rw [← hIu] at he_er
              rcases Finset.mem_biUnion.mp he_er with ⟨C', hC'I, heC'⟩
              have hneCC' : C ≠ C' := fun h ↦ henotC (h ▸ heC')
              exact Finset.disjoint_left.mp (hId C hCI C' hC'I hneCC') hxC
                (Finset.mem_biUnion.mpr ⟨e, heC', hxe⟩)
          have hγconn := (Finset.mem_filter.mp hγc).2
          have hrest_ne : (γ \ C).Nonempty :=
            ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀γ, fun h ↦ (Finset.mem_erase.mp (hCsub_erase h)).1 rfl⟩⟩
          have hne_inter := hγconn.2 C (γ \ C) hCne hrest_ne (Finset.union_sdiff_of_subset hCsub_γ)
            Finset.disjoint_sdiff
          rcases hne_inter with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
          exact Finset.disjoint_left.mp hdisj_rest hx1 hx2
        refine ⟨hhit, Finset.mem_filter.mpr ⟨hIc C hCI, ?_, ?_⟩⟩
        · have hmem : rep C ∈ C ∩ N₀ := by dsimp only [rep]; rw [dif_pos hhit]; exact hhit.choose_spec
          exact (Finset.mem_inter.mp hmem).1
        · have hcle : C.card ≤ (γ.erase e₀).card := Finset.card_le_card hCsub_erase
          have her : (γ.erase e₀).card = γ.card - 1 := Finset.card_erase_of_mem he₀γ
          omega
      have hinj_rep : Set.InjOn rep (I : Set (Finset ι)) := by
        intro C₁ hC₁ C₂ hC₂ heq
        by_contra hneC
        have h1 : rep C₁ ∈ C₁ ∩ N₀ := by
          have hh := (hhits C₁ hC₁).1; dsimp only [rep]; rw [dif_pos hh]; exact hh.choose_spec
        have h2 : rep C₂ ∈ C₂ ∩ N₀ := by
          have hh := (hhits C₂ hC₂).1; dsimp only [rep]; rw [dif_pos hh]; exact hh.choose_spec
        rw [← heq] at h2
        have hrF : rep C₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1
        rcases hne (rep C₁) hrF with ⟨x, hx⟩
        exact Finset.disjoint_left.mp (hId C₁ hC₁ C₂ hC₂ hneC)
          (Finset.mem_biUnion.mpr ⟨rep C₁, (Finset.mem_inter.mp h1).1, hx⟩)
          (Finset.mem_biUnion.mpr ⟨rep C₁, (Finset.mem_inter.mp h2).1, hx⟩)
      let T : Finset ι := I.image rep
      have hTsub : T ⊆ N₀ := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨C, hCI, rfl⟩
        have hh := (hhits C hCI).1
        have hmem : rep C ∈ C ∩ N₀ := by dsimp only [rep]; rw [dif_pos hh]; exact hh.choose_spec
        exact (Finset.mem_inter.mp hmem).2
      let g : ∀ e' ∈ T, Finset ι := fun e' he' ↦ (Finset.mem_image.mp he').choose
      have hg_spec : ∀ (e' : ι) (he' : e' ∈ T), g e' he' ∈ I ∧ rep (g e' he') = e' :=
        fun e' he' ↦ (Finset.mem_image.mp he').choose_spec
      have hg_mem : g ∈ T.pi Fam := by
        refine Finset.mem_pi.mpr fun e' he' ↦ ?_
        have hs := hg_spec e' he'
        have h1 := (hhits (g e' he') hs.1).2
        rwa [hs.2] at h1
      have hT_bij : ∀ C ∈ I, ∃ (e' : ι) (he' : e' ∈ T), g e' he' = C := by
        intro C hCI
        refine ⟨rep C, Finset.mem_image.mpr ⟨C, hCI, rfl⟩, ?_⟩
        have hs := hg_spec (rep C) (Finset.mem_image.mpr ⟨C, hCI, rfl⟩)
        exact hinj_rep hs.1 hCI hs.2
      have hI_disj : Set.PairwiseDisjoint (I : Set (Finset ι)) id := by
        intro C₁ hC₁ C₂ hC₂ hneC
        change Disjoint C₁ C₂
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have heF : e ∈ F := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hIc C₁ hC₁)).1) he₁
        rcases hne e heF with ⟨x, hx⟩
        exact Finset.disjoint_left.mp (hId C₁ hC₁ C₂ hC₂ hneC)
          (Finset.mem_biUnion.mpr ⟨e, he₁, hx⟩) (Finset.mem_biUnion.mpr ⟨e, he₂, hx⟩)
      have hbiUnion_eq : (T.attach.biUnion fun e' ↦ g e'.1 e'.2) = γ.erase e₀ := by
        rw [← hIu]
        ext e; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, id_eq]
        constructor
        · rintro ⟨e', he', he⟩; exact ⟨g e' he', (hg_spec e' he').1, he⟩
        · rintro ⟨C, hCI, he⟩
          rcases hT_bij C hCI with ⟨e', he', hge⟩
          exact ⟨e', he', hge.symm ▸ he⟩
      refine ⟨⟨T, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hTsub, hg_mem⟩, ?_, ?_⟩
      · have hprod_er : ∏ e ∈ γ.erase e₀, μ e = ∏ e' ∈ T.attach, ∏ e ∈ g e'.1 e'.2, μ e := by
          rw [← hIu, Finset.prod_biUnion hI_disj]
          symm
          refine Finset.prod_bij (fun (e' : {x // x ∈ T}) _ ↦ g e'.1 e'.2)
            (fun e' _ ↦ (hg_spec e'.1 e'.2).1)
            (fun a _ b _ hab ↦ Subtype.ext (by rw [← (hg_spec a.1 a.2).2, ← (hg_spec b.1 b.2).2, hab]))
            (fun C hCI ↦ by rcases hT_bij C hCI with ⟨e', he', hge⟩; exact ⟨⟨e', he'⟩, Finset.mem_attach _ _, hge⟩)
            (fun _ _ ↦ rfl)
        rw [← Finset.mul_prod_erase γ μ he₀γ, hprod_er]
      · rw [hbiUnion_eq, Finset.insert_erase he₀γ]
    let φ : Finset ι → Sigma (fun T : Finset ι ↦ ∀ e' ∈ T, Finset ι) := fun γ ↦
      if hγ : γ ∈ dom then (hmap γ hγ).choose else ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    have hφ_mem : ∀ γ ∈ dom, φ γ ∈ target := fun γ hγ ↦ by
      dsimp only [φ]; rw [dif_pos hγ]; exact (hmap γ hγ).choose_spec.1
    have hφ_inj : Set.InjOn φ (dom : Set (Finset ι)) := by
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h1 := (hmap γ₁ hγ₁).choose_spec.2.2
      have h2 := (hmap γ₂ hγ₂).choose_spec.2.2
      have heq' : (hmap γ₁ (Finset.mem_coe.mp hγ₁)).choose = (hmap γ₂ (Finset.mem_coe.mp hγ₂)).choose := by
        dsimp only [φ] at heq; rwa [dif_pos (Finset.mem_coe.mp hγ₁), dif_pos (Finset.mem_coe.mp hγ₂)] at heq
      rw [h1, h2, heq']
    have hsum_dom : ∑ γ ∈ dom, ∏ e ∈ γ, μ e ≤
        μ e₀ * ∑ p ∈ target, ∏ e' ∈ p.1.attach, ∏ e ∈ p.2 e'.1 e'.2, μ e := by
      rw [Finset.mul_sum]
      calc ∑ γ ∈ dom, ∏ e ∈ γ, μ e
          = ∑ γ ∈ dom, μ e₀ * ∏ e' ∈ (φ γ).1.attach, ∏ e ∈ (φ γ).2 e'.1 e'.2, μ e := by
            refine Finset.sum_congr rfl fun γ hγ ↦ ?_
            have hspec := (hmap γ hγ).choose_spec.2.1
            have hφeq : φ γ = (hmap γ hγ).choose := by dsimp only [φ]; rw [dif_pos hγ]
            generalize hp : φ γ = p
            rw [hp] at hφeq
            subst hφeq
            exact hspec
        _ = ∑ p ∈ dom.image φ, μ e₀ * ∏ e' ∈ p.1.attach, ∏ e ∈ p.2 e'.1 e'.2, μ e := by
            rw [Finset.sum_image hφ_inj]
        _ ≤ ∑ p ∈ target, μ e₀ * ∏ e' ∈ p.1.attach, ∏ e ∈ p.2 e'.1 e'.2, μ e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) ?_
            intro p hp _
            refine mul_nonneg (hμ_nn e₀ he₀) (Finset.prod_nonneg fun e' _ ↦ Finset.prod_nonneg fun e he ↦ ?_)
            have hp2 := Finset.mem_pi.mp (Finset.mem_sigma.mp hp).2 e'.1 e'.2
            have hCF : p.2 e'.1 e'.2 ⊆ F :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1
            exact hμ_nn e (hCF he)
    have hfactor : ∑ p ∈ target, ∏ e' ∈ p.1.attach, ∏ e ∈ p.2 e'.1 e'.2, μ e =
        ∏ e' ∈ N₀, (1 + ∑ C ∈ Fam e', ∏ e ∈ C, μ e) := by
      dsimp only [target]
      rw [Finset.sum_sigma, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_sum]
    rw [hfactor] at hsum_dom
    refine le_trans hsum_dom (mul_le_mul_of_nonneg_left ?_ (hμ_nn e₀ he₀))
    refine prod_le_prod_nonneg N₀ _ _ (fun e' he' ↦ ?_) (fun e' he' ↦ ?_)
    · have hnn : 0 ≤ ∑ C ∈ Fam e', ∏ e ∈ C, μ e :=
        Finset.sum_nonneg fun C hC ↦ Finset.prod_nonneg fun e he ↦
          hμ_nn e (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 he)
      linarith
    · linarith [ih e' (Finset.mem_filter.mp he').1]

set_option maxHeartbeats 800000 in
/-- **Lemma A.3 — Sharp Multi-Type Connected-Polymer Sum Eq. (A.4) (`≤ Φ`)**:
For any finite multi-type hypergraph `F : Finset ι` with nonempty supports `supp : ι → Finset (Fin N)`
and nonnegative weights `μ : ι → ℝ` satisfying the heterogeneous pinning condition
`∀ y, ∑ e ∈ F.filter (fun e ↦ y ∈ supp e), μ e * exp(c₀ |supp e|) ≤ Φ` with `Φ ≤ c₀`:
for every site `y : Fin N`,
`∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ), ∏ e ∈ γ, μ e ≤ Φ`. -/
theorem lemma_A_3_multiType_connected_polymer_sum_eq_A4 {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N))
    (hne : ∀ e ∈ F, (supp e).Nonempty)
    (μ : ι → ℝ) (hμ_nn : ∀ e ∈ F, 0 ≤ μ e) {c₀ Φ : ℝ} (hc₀ : 0 ≤ c₀) (hΦ_le : Φ ≤ c₀)
    (hpin : ∀ y : Fin N,
      ∑ e ∈ F.filter (fun e ↦ y ∈ supp e), μ e * Real.exp (c₀ * ((supp e).card : ℝ)) ≤ Φ)
    (y : Fin N) :
    ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
        ∏ e ∈ γ, μ e ≤ Φ := by
  classical
  have hpin_c0 : ∀ y' : Fin N,
      ∑ e ∈ F.filter (fun e ↦ y' ∈ supp e), μ e * Real.exp (c₀ * ((supp e).card : ℝ)) ≤ c₀ :=
    fun y' ↦ le_trans (hpin y') hΦ_le
  have htree := lemma_A_3_multiType_unordered_tree_sum F supp μ hμ_nn hc₀ hpin_c0 F.card
  have hbridge := sum_multiTypeConnectedPolymers_le_treeSum F supp hne μ hμ_nn F.card
  calc ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
          ∏ e ∈ γ, μ e
      ≤ ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e),
          ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1),
            ∏ e ∈ γ, μ e := by
        have hstep : ∀ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
            ∏ e ∈ γ, μ e ≤
              ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e),
                if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1)
                then ∏ e ∈ γ, μ e else 0 := by
          intro γ hγ
          rcases Finset.mem_filter.mp hγ with ⟨hγc, hyγ⟩
          rcases Finset.mem_biUnion.mp hyγ with ⟨e₀, he₀γ, hye₀⟩
          have hγF : γ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hγc).1
          have he₀F : e₀ ∈ F.filter (fun e ↦ y ∈ supp e) := Finset.mem_filter.mpr ⟨hγF he₀γ, hye₀⟩
          have hcard : γ.card ≤ F.card + 1 := Nat.le_succ_of_le (Finset.card_le_card hγF)
          have hmem : γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1) :=
            Finset.mem_filter.mpr ⟨hγc, he₀γ, hcard⟩
          calc ∏ e ∈ γ, μ e
              = if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1)
                then ∏ e ∈ γ, μ e else 0 := (if_pos hmem).symm
            _ ≤ ∑ e₁ ∈ F.filter (fun e ↦ y ∈ supp e),
                  if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₁ ∈ γ ∧ γ.card ≤ F.card + 1)
                  then ∏ e ∈ γ, μ e else 0 :=
                Finset.single_le_sum
                  (f := fun e₁ ↦ if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₁ ∈ γ ∧ γ.card ≤ F.card + 1)
                    then ∏ e ∈ γ, μ e else 0)
                  (fun e₁ _ ↦ by
                    split_ifs
                    · exact Finset.prod_nonneg fun e he ↦ hμ_nn e (hγF he)
                    · exact le_rfl) he₀F
        calc ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
                ∏ e ∈ γ, μ e
            ≤ ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
                ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e),
                  if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1)
                  then ∏ e ∈ γ, μ e else 0 := Finset.sum_le_sum hstep
          _ = ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e),
                ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
                  if γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1)
                  then ∏ e ∈ γ, μ e else 0 := Finset.sum_comm
          _ ≤ ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e),
                ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ e₀ ∈ γ ∧ γ.card ≤ F.card + 1),
                  ∏ e ∈ γ, μ e := by
              refine Finset.sum_le_sum fun e₀ _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ ↦ (Finset.mem_filter.mp hγ).2) ?_
              intro γ hγ _
              have hγF : γ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
              exact Finset.prod_nonneg fun e he ↦ hμ_nn e (hγF he)
    _ ≤ ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e), multiTypeTreeSum F supp μ F.card e₀ :=
        Finset.sum_le_sum fun e₀ he₀ ↦ hbridge e₀ (Finset.mem_filter.mp he₀).1
    _ ≤ ∑ e₀ ∈ F.filter (fun e ↦ y ∈ supp e), μ e₀ * Real.exp (c₀ * ((supp e₀).card : ℝ)) :=
        Finset.sum_le_sum fun e₀ he₀ ↦ htree e₀ (Finset.mem_filter.mp he₀).1
    _ ≤ Φ := hpin y

/-- **Lemma A.3 — Multi-Type Connected-Polymer Sum (`Φ = c₀` specialization)**. -/
theorem lemma_A_3_multiType_connected_polymer_sum {N : ℕ} {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (supp : ι → Finset (Fin N))
    (hne : ∀ e ∈ F, (supp e).Nonempty)
    (μ : ι → ℝ) (hμ_nn : ∀ e ∈ F, 0 ≤ μ e) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hpin : ∀ y : Fin N,
      ∑ e ∈ F.filter (fun e ↦ y ∈ supp e), μ e * Real.exp (c₀ * ((supp e).card : ℝ)) ≤ c₀)
    (y : Fin N) :
    ∑ γ ∈ (multiTypeConnectedPolymers F supp).filter (fun γ ↦ y ∈ multiTypePolySupp supp γ),
        ∏ e ∈ γ, μ e ≤ c₀ :=
  lemma_A_3_multiType_connected_polymer_sum_eq_A4 F supp hne μ hμ_nn hc₀ le_rfl hpin y

/-! ### 3. Majorana Fermion Setting: Lemma 2.1(2)–(3) `heisenbergEvol` & Theorem 1.2(a)–(c) -/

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
lemma adPowMat_eq_sum_causal_majorana {n : ℕ} (E : Finset (Finset (Fin (2 * n))))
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
      rw [adPowMat_eq_sum_causal_majorana E h hsupp hW k]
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

/-- **Lemma 2.1(2)–(3) (Concrete Majorana `heisenbergEvol` Bound at `-i κ'`)**:
Specialization of `lemma_2_1_majorana_exp_bound_complex` to `z = -i κ'` (`0 ≤ κ' < κ`). -/
theorem lemma_2_1_majorana_exp_bound {n r sW : ℕ} (hr : 2 ≤ r)
    (E : Finset (Finset (Fin (2 * n)))) (hcard : ∀ X ∈ E, X.card ≤ r)
    (h : Finset (Fin (2 * n)) → QubitOp n)
    (hsupp : ∀ X, h X ∈ majoranaEvenSupportedSubmodule n X)
    (hH : (∑ X ∈ E, h X).IsHermitian)
    {Jsite : ℝ} (hJ : 0 < Jsite)
    (hsite : ∀ x : Fin (2 * n), ∑ X ∈ E.filter (fun X ↦ x ∈ X), opNorm (h X) ≤ Jsite)
    {U₀ : Finset (Fin (2 * n))} (hU₀ : U₀.card ≤ sW)
    {W : QubitOp n} (hW : W ∈ majoranaSupportedSubmodule n U₀)
    {κ' : ℝ} (hκ'0 : 0 ≤ κ')
    (hκ'_lt : κ' < 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    opNorm (heisenbergEvol hH (-(Complex.I * (κ' : ℂ))) W) ≤
      opNorm W * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
  have hnorm : ‖-(Complex.I * (κ' : ℂ))‖ = κ' := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hκ'0]
  have hz_lt : ‖-(Complex.I * (κ' : ℂ))‖ < 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite) := by
    rwa [hnorm]
  simpa [hnorm] using
    lemma_2_1_majorana_exp_bound_complex hr E hcard h hsupp hH hJ hsite hU₀ hW hz_lt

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

/-- **Theorem 1.2(a) — Concrete Majorana Thermodynamic-Limit Spectral Strip & Eq. (1.15)**:
For any uniform even-parity `r`-local Majorana family `(H_N, W_N)` with weak spectral limit `μ`:
1. `∫ ω, exp((β/2 + κ') |ω|) ∂μ ≤ 2 C_W² (1 - κ'/κ)^{-sW/(r-1)}` for all `0 ≤ κ' < κ`, and
2. `((β/2 + κ : ℝ) : EReal) ≤ holoStripHalfWidth μ`. -/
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
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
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
  have hexp_all : ∀ κ' : ℝ, 0 ≤ κ' → κ' < κ →
      Integrable (fun ω : ℝ ↦ Real.exp ((β / 2 + κ') * |ω|)) μ ∧
      ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂μ ≤
        2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
    intro κ' hκ'0 hκ'_lt
    set M : ℝ := 2 * C_W ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ)))
    have h1sub : 0 < 1 - κ' / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ'_lt
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg h1sub.le _)
    refine integral_exp_abs_le_of_weak_limit
      (fun n ↦ concreteWightmanSpectralMeasure (hH n) β (W n)) μ hweak (by linarith) hM_nn fun n ↦ ?_
    refine ⟨integrable_concreteWightmanSpectralMeasure (hH n) β (W n) _, ?_⟩
    rw [integral_concreteWightmanSpectralMeasure (hH n) β (W n)]
    have h52 := theorem_1_2a_concrete_eq52_trace_bound (hH n) (hWherm n) β κ'
    have h53 := theorem_1_2a_concrete_eq53_opNorm_bound (hH n) β κ' (W n)
    have h54 := lemma_2_1_majorana_exp_bound hr (E n) (hcard n) (h n) (hsupp n) (hH n)
      hJ (hsite n) (hU₀ n) (hW n) hκ'0 hκ'_lt
    dsimp only at h54
    have hsq : (opNorm (W n)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W n), hW_norm n]
    calc ∑ a : QubitIdx n, ∑ b : QubitIdx n,
            wightmanSpectralWeight (hH n) β (W n) a b *
              Real.exp ((β / 2 + κ') * |(hH n).eigenvalues a - (hH n).eigenvalues b|)
        ≤ 2 * (opNorm (W n) * opNorm (heisenbergEvol (hH n) (-(Complex.I * (κ' : ℂ))) (W n))) := by
          linarith
      _ ≤ 2 * (opNorm (W n) * (opNorm (W n) * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h54 (opNorm_nonneg _)) (by norm_num)
      _ = 2 * (opNorm (W n)) ^ 2 * (1 - κ' / κ) ^ (-((sW : ℝ) / ((r - 1 : ℕ) : ℝ))) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub.le _)
  refine ⟨hexp_all, ?_⟩
  have hle_all : ∀ κ' : ℝ, 0 < κ' → κ' < κ → ((β / 2 + κ' : ℝ) : EReal) ≤ holoStripHalfWidth μ := by
    intro κ' hκ'_pos hκ'_lt
    have hhint_exp := (hexp_all κ' hκ'_pos.le hκ'_lt).1
    have hhint_cosh : Integrable (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ') * ω)) μ := by
      refine hhint_exp.mono' (by fun_prop : Continuous (fun ω : ℝ ↦ Real.cosh ((β / 2 + κ') * ω))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
      have h1 : (β / 2 + κ') * ω ≤ (β / 2 + κ') * |ω| :=
        mul_le_mul_of_nonneg_left (le_abs_self ω) (by linarith)
      have h2 : -((β / 2 + κ') * ω) ≤ (β / 2 + κ') * |ω| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs ω) (by linarith)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hR_pos : 0 < β / 2 + κ' := by linarith
    exact le_sSup ⟨β / 2 + κ', rfl, hR_pos,
      fun z : ℂ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * z * (ω : ℂ)) ∂μ,
      wightmanAutocorr_measure_differentiableOn_strip μ hR_pos hhint_cosh, fun _ ↦ rfl⟩
  by_contra hlt
  push Not at hlt
  cases hval : holoStripHalfWidth μ using EReal.rec with
  | bot =>
    have h1 := hle_all (κ / 2) (by linarith) (by linarith)
    rw [hval] at h1; exact absurd h1 (by simp)
  | top =>
    rw [hval] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe w =>
    rw [hval, EReal.coe_lt_coe_iff] at hlt
    set κ' : ℝ := max (κ / 2) ((w - β / 2 + κ) / 2)
    have hκ'_pos : 0 < κ' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hκ'_lt : κ' < κ := max_lt (by linarith) (by linarith)
    have hle := hle_all κ' hκ'_pos hκ'_lt
    rw [hval, EReal.coe_le_coe_iff] at hle
    have hge : (w - β / 2 + κ) / 2 ≤ κ' := le_max_right _ _
    linarith

/-- **Theorem 1.2(b) — Majorana Lanczos Rate Bound**:
Directly chains `theorem_1_2a_majorana_family_holoStrip` with `theorem_1_2b_from_holoStripHalfWidth_ereal`. -/
theorem theorem_1_2b_majorana_rate_bound {r sW : ℕ} (hr : 2 ≤ r)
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
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hweak : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫ ω, f ω ∂(concreteWightmanSpectralMeasure (hH n) β (W n)))
        atTop (nhds (∫ ω, f ω ∂μ)))
    (b : ℕ → ℝ) (hb_pos : ∀ k ≥ 1, 0 < b k)
    (hmom_eq : ∀ k : ℕ,
      ((jacobiMat (2 * k + 1) b) ^ (2 * k)) ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ =
        ∫ ω : ℝ, ω ^ (2 * k) ∂μ) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
    (piDivEReal (holoStripHalfWidth μ) ≤ ((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal)) ∧
    (((2 * Real.pi / (β + 2 * κ) : ℝ) : EReal) < ((2 * Real.pi / β : ℝ) : EReal)) := by
  intro κ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have h12a := theorem_1_2a_majorana_family_holoStrip hr hJ hβ.le hCW E hcard h hsupp hH hsite
    U₀ hU₀ W hWherm hW hW_norm μ hweak
  have hr₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ Integrable (fun ω : ℝ ↦ Real.cosh (r₀ * ω)) μ := by
    refine ⟨β / 2, by linarith, ?_⟩
    have hexp := (h12a.1 0 le_rfl hκ_pos).1
    refine hexp.mono' (by fun_prop : Continuous (fun ω : ℝ ↦ Real.cosh ((β / 2) * ω))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq, add_zero]
    have h1 : (β / 2) * ω ≤ (β / 2) * |ω| := mul_le_mul_of_nonneg_left (le_abs_self ω) (by linarith)
    have h2 : -((β / 2) * ω) ≤ (β / 2) * |ω| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs ω) (by linarith)
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  exact theorem_1_2b_from_holoStripHalfWidth_ereal μ b hβ hκ_pos h12a.2 hr₀ hb_pos hmom_eq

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
    let L : EReal := 2 * Filter.liminf (fun k : ℕ ↦ ((b_inf k / (k : ℝ) : ℝ) : EReal)) Filter.atTop
    (L ≤ piDivEReal (holoStripHalfWidth μ)) ∧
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

/-- **Theorem 1.2(c) — Majorana Thermodynamic-Limit OTOC Strip Analyticity & Three-Way Eq. (1.17)**:
For any uniform even-parity `r`-local Majorana family `(H_n, W_n, V_n)`, `F_real` extends
holomorphically to `{|Im z| < β / 4 + κ / 2}` with locally uniform convergence and the full
three-way thermodynamic-limit Eq. (1.17) bound. -/
theorem theorem_1_2c_majorana_otoc_strip {r sW sV : ℕ} (hr : 2 ≤ r)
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
          min (C_V ^ 2 * Filter.liminf (fun n ↦ concreteWightmanNormAtShift (hH n) β (W n) τ 0) atTop)
            (min (C_W ^ 2 * Filter.liminf (fun n ↦ concreteWightmanNormAtShift (hH n) β (V n) (-τ) 0) atTop)
              (Filter.liminf (fun n ↦ concreteTimeOrderedT (hH n) β (W n) (V n) t τ) atTop))) := by
  intro κ S
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  have hshift_maj : ∀ (sO : ℕ) (C_O : ℝ) (hCO : 0 ≤ C_O)
      (U_O : (n : ℕ) → Finset (Fin (2 * n))) (hUO : ∀ n, (U_O n).card ≤ sO)
      (O : (n : ℕ) → QubitOp n) (hOherm : ∀ n, (O n).IsHermitian)
      (hO : ∀ n, O n ∈ majoranaSupportedSubmodule n (U_O n)) (hO_norm : ∀ n, opNorm (O n) ≤ C_O)
      (R : ℝ), |R| < S →
      ∃ B : ℝ, ∀ n, ∀ τ : ℝ, |τ| ≤ |R| → concreteWightmanNormAtShift (hH n) β (O n) τ 0 ≤ B := by
    intro sO C_O hCO U_O hUO O hOherm hO hO_norm R hR
    set κ' : ℝ := max 0 (2 * |R| - β / 2)
    have hκ'0 : 0 ≤ κ' := le_max_left _ _
    have hκ'_lt : κ' < κ := by
      dsimp only [κ', S] at hR ⊢
      exact max_lt hκ_pos (by linarith)
    have h1sub : 0 < 1 - κ' / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ'_lt
    refine ⟨4 * C_O ^ 2 * (1 - κ' / κ) ^ (-((sO : ℝ) / ((r - 1 : ℕ) : ℝ))), fun n τ hτ ↦ ?_⟩
    have h2τ : 2 * |τ| ≤ β / 2 + κ' := by
      have : 2 * |R| - β / 2 ≤ κ' := le_max_right _ _
      linarith
    have hle_cosh := concreteWightmanNormAtShift_le_two_cosh (hH n) (hOherm n) β τ
    have hcosh_le_exp : ∫ ω : ℝ, Real.cosh (2 * τ * ω) ∂(concreteWightmanSpectralMeasure (hH n) β (O n)) ≤
        ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂(concreteWightmanSpectralMeasure (hH n) β (O n)) := by
      refine integral_mono (integrable_concreteWightmanSpectralMeasure (hH n) β (O n) _)
        (integrable_concreteWightmanSpectralMeasure (hH n) β (O n) _) fun ω ↦ ?_
      rw [Real.cosh_eq]
      have h1 : 2 * τ * ω ≤ (β / 2 + κ') * |ω| := by
        calc 2 * τ * ω ≤ |2 * τ * ω| := le_abs_self _
          _ = 2 * |τ| * |ω| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ (β / 2 + κ') * |ω| := mul_le_mul_of_nonneg_right h2τ (abs_nonneg ω)
      have h2 : -(2 * τ * ω) ≤ (β / 2 + κ') * |ω| := by
        calc -(2 * τ * ω) ≤ |2 * τ * ω| := neg_le_abs _
          _ = 2 * |τ| * |ω| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ (β / 2 + κ') * |ω| := mul_le_mul_of_nonneg_right h2τ (abs_nonneg ω)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hrhs_eq : ∫ ω : ℝ, Real.exp ((β / 2 + κ') * |ω|) ∂(concreteWightmanSpectralMeasure (hH n) β (O n)) =
        ∑ a : QubitIdx n, ∑ b : QubitIdx n,
          wightmanSpectralWeight (hH n) β (O n) a b *
            Real.exp ((β / 2 + κ') * |(hH n).eigenvalues a - (hH n).eigenvalues b|) := by
      rw [integral_concreteWightmanSpectralMeasure (hH n) β (O n)]; simp only [smul_eq_mul]
    have h52 := theorem_1_2a_concrete_eq52_trace_bound (hH n) (hOherm n) β κ'
    have h53 := theorem_1_2a_concrete_eq53_opNorm_bound (hH n) β κ' (O n)
    have h54 := lemma_2_1_majorana_exp_bound hr (E n) (hcard n) (h n) (hsupp n) (hH n)
      hJ (hsite n) (hUO n) (hO n) hκ'0 hκ'_lt
    dsimp only at h54
    have hsq : (opNorm (O n)) ^ 2 ≤ C_O ^ 2 := by nlinarith [opNorm_nonneg (O n), hO_norm n]
    have hbd : ∑ a : QubitIdx n, ∑ b : QubitIdx n,
        wightmanSpectralWeight (hH n) β (O n) a b *
          Real.exp ((β / 2 + κ') * |(hH n).eigenvalues a - (hH n).eigenvalues b|) ≤
        2 * C_O ^ 2 * (1 - κ' / κ) ^ (-((sO : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
      calc _ ≤ 2 * (opNorm (O n) * opNorm (heisenbergEvol (hH n) (-(Complex.I * (κ' : ℂ))) (O n))) := by linarith
        _ ≤ 2 * (opNorm (O n) * (opNorm (O n) * (1 - κ' / κ) ^ (-((sO : ℝ) / ((r - 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h54 (opNorm_nonneg _)) (by norm_num)
        _ = 2 * (opNorm (O n)) ^ 2 * (1 - κ' / κ) ^ (-((sO : ℝ) / ((r - 1 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * C_O ^ 2 * (1 - κ' / κ) ^ (-((sO : ℝ) / ((r - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1sub.le _)
    linarith
  refine theorem_1_2c_general_otoc_strip_three_way hS_pos hCW hCV
    (fun n ↦ ∑ X ∈ E n, h n X) W V hH hWherm hVherm hW_norm hV_norm ?_ ?_ ?_ F_real hreal_lim
  · intro K hKcomp hKsub
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne
        (continuous_abs.comp Complex.continuous_im).continuousOn
      rcases hshift_maj sW C_W hCW U_W hUW W hWherm hW hW_norm z₀.im (hKsub hz₀K) with ⟨B, hB⟩
      refine ⟨C_V ^ 2 * B, fun n z hz ↦ ?_⟩
      have hdecomp : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
      rw [hdecomp]
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β z.re z.im).1
      have hVsq : (opNorm (V n)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V n), hV_norm n]
      exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
        (mul_le_mul_of_nonneg_left (hB n z.im (hz₀max hz)) (sq_nonneg C_V)))
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact ⟨0, by simp⟩
  · intro τ hτ
    rcases hshift_maj sW C_W hCW U_W hUW W hWherm hW hW_norm τ hτ with ⟨B, hB⟩
    exact ⟨B, fun n ↦ hB n τ le_rfl⟩
  · intro τ hτ
    rcases hshift_maj sV C_V hCV U_V hUV V hVherm hV hV_norm τ hτ with ⟨B, hB⟩
    exact ⟨B, fun n ↦ hB n (-τ) (by rw [abs_neg])⟩

/-- **Theorem 1.2(c) — Majorana General Strip `S_OTOC = (1/2) max(r_W, r_V)` Extension with `EReal` 3-Way Eq. (1.17)**:
Extends Majorana thermodynamic-limit OTOC analyticity to the full strip `S_OTOC = halfEReal (max r_W r_V)`
(satisfying `β/4 + κ/2 ≤ S_OTOC`) and establishes the three-way `EReal` `Filter.liminf` bound Eq. (1.17)
uniformly throughout `stripEReal S_OTOC`. -/
theorem theorem_1_2c_majorana_general_otoc_strip {r sW sV : ℕ} (hr : 2 ≤ r)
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
    (hshiftW_unif : ∀ R : ℝ, 0 < R → (R : EReal) < halfEReal (holoStripHalfWidth μ_W) →
      ∃ B : ℝ, ∀ n, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH n) β (W n) τ 0 ≤ B)
    (hshiftV_unif : ∀ R : ℝ, 0 < R → (R : EReal) < halfEReal (holoStripHalfWidth μ_V) →
      ∃ B : ℝ, ∀ n, ∀ τ : ℝ, |τ| ≤ R → concreteWightmanNormAtShift (hH n) β (V n) (-τ) 0 ≤ B)
    (F_real : ℝ → ℂ)
    (hreal_lim : ∀ t : ℝ, Tendsto (fun n ↦ concreteOTOC (hH n) β (W n) (V n) (t : ℂ))
      atTop (nhds (F_real t))) :
    let κ : ℝ := 1 / (2 * ((r - 1 : ℕ) : ℝ) * Jsite)
    let rW : EReal := holoStripHalfWidth μ_W
    let rV : EReal := holoStripHalfWidth μ_V
    let S_OTOC : EReal := halfEReal (max rW rV)
    let F : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ concreteOTOC (hH n) β (W n) (V n) z)
    ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC ∧
    DifferentiableOn ℂ F (stripEReal S_OTOC) ∧
    (∀ t : ℝ, F (t : ℂ) = F_real t) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ concreteOTOC (hH n) β (W n) (V n) z) F atTop
      (stripEReal S_OTOC) ∧
    (∀ (t τ : ℝ), ((|τ| : ℝ) : EReal) < S_OTOC →
      ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) ≤
        min (Filter.liminf (fun n ↦ ((C_V ^ 2 * concreteWightmanNormAtShift (hH n) β (W n) τ 0 : ℝ) : EReal)) atTop)
          (min (Filter.liminf (fun n ↦ ((C_W ^ 2 * concreteWightmanNormAtShift (hH n) β (V n) (-τ) 0 : ℝ) : EReal)) atTop)
            (Filter.liminf (fun n ↦ ((concreteTimeOrderedT (hH n) β (W n) (V n) t τ : ℝ) : EReal)) atTop))) := by
  intro κ rW rV S_OTOC F
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    positivity
  have hrW_ge : ((β / 2 + κ : ℝ) : EReal) ≤ rW :=
    (theorem_1_2a_majorana_family_holoStrip hr hJ hβ hCW E hcard h hsupp hH hsite
      U_W hUW W hWherm hW hW_norm μ_W hweakW).2
  have hrV_ge : ((β / 2 + κ : ℝ) : EReal) ≤ rV :=
    (theorem_1_2a_majorana_family_holoStrip hr hJ hβ hCV E hcard h hsupp hH hsite
      U_V hUV V hVherm hV hV_norm μ_V hweakV).2
  have hSW_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ halfEReal rW := by
    have h1 := halfEReal_mono hrW_ge
    rw [halfEReal_coe] at h1
    convert h1 using 2; ring
  have hSV_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ halfEReal rV := by
    have h1 := halfEReal_mono hrV_ge
    rw [halfEReal_coe] at h1
    convert h1 using 2; ring
  have hSW_pos : (0 : EReal) < halfEReal rW :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) hSW_ge
  have hSV_pos : (0 : EReal) < halfEReal rV :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) hSV_ge
  have hS_ge : ((β / 4 + κ / 2 : ℝ) : EReal) ≤ S_OTOC := by
    dsimp only [S_OTOC]; rw [halfEReal_max]; exact le_trans hSW_ge (le_max_left _ _)
  have hW_ext := theorem_1_2c_one_sided_W_strip hSW_pos hCV
    (fun n ↦ ∑ X ∈ E n, h n X) W V hH hWherm hVherm hV_norm hshiftW_unif F_real hreal_lim
  have hV_ext := theorem_1_2c_one_sided_V_strip hSV_pos hCW
    (fun n ↦ ∑ X ∈ E n, h n X) W V hH hWherm hVherm hW_norm hshiftV_unif F_real hreal_lim
  have hlu : TendstoLocallyUniformlyOn (fun n z ↦ concreteOTOC (hH n) β (W n) (V n) z) F atTop
      (stripEReal S_OTOC) := by
    rcases le_total (halfEReal rW) (halfEReal rV) with hle | hle
    · have heq : S_OTOC = halfEReal rV := by dsimp only [S_OTOC]; rw [halfEReal_max, max_eq_right hle]
      rw [heq]; exact hV_ext.2.2.1
    · have heq : S_OTOC = halfEReal rW := by dsimp only [S_OTOC]; rw [halfEReal_max, max_eq_left hle]
      rw [heq]; exact hW_ext.2.2.1
  refine ⟨hS_ge, ?_, hW_ext.2.1, hlu, ?_⟩
  · have hU : stripEReal S_OTOC = stripEReal (halfEReal rW) ∪ stripEReal (halfEReal rV) := by
      dsimp only [S_OTOC]; rw [halfEReal_max, stripEReal_max]
    rw [hU]
    intro z hz
    rcases hz with hzW | hzV
    · exact ((hW_ext.1 z hzW).differentiableAt ((isOpen_stripEReal _).mem_nhds hzW)).differentiableWithinAt
    · exact ((hV_ext.1 z hzV).differentiableAt ((isOpen_stripEReal _).mem_nhds hzV)).differentiableWithinAt
  · intro t τ hτ
    have hz_mem : ((t : ℂ) + Complex.I * (τ : ℂ)) ∈ stripEReal S_OTOC := by
      simpa [stripEReal] using hτ
    have hpt : Tendsto (fun n ↦ concreteOTOC (hH n) β (W n) (V n) ((t : ℂ) + Complex.I * (τ : ℂ)))
        atTop (nhds (F ((t : ℂ) + Complex.I * (τ : ℂ)))) :=
      hlu.tendsto_at hz_mem
    have hnorm_ereal : Tendsto (fun n ↦ ((‖concreteOTOC (hH n) β (W n) (V n) ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal))
        atTop (nhds ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hpt.norm
    have hlim_eq : ((‖F ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal) =
        Filter.liminf (fun n ↦ ((‖concreteOTOC (hH n) β (W n) (V n) ((t : ℂ) + Complex.I * (τ : ℂ))‖ : ℝ) : EReal)) atTop :=
      hnorm_ereal.liminf_eq.symm
    rw [hlim_eq]
    refine le_min ?_ (le_min ?_ ?_)
    · refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_)
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β t τ).1
      have hVsq : (opNorm (V n)) ^ 2 ≤ C_V ^ 2 := by nlinarith [opNorm_nonneg (V n), hV_norm n]
      exact le_trans h3 (mul_le_mul_of_nonneg_right hVsq (gibbsWightmanNormSq_nonneg _ _))
    · refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_)
      have h3 := (concreteOTOC_three_way_eq_1_17 (hH n) (hWherm n) (hVherm n) β t τ).2.1
      have hWsq : (opNorm (W n)) ^ 2 ≤ C_W ^ 2 := by nlinarith [opNorm_nonneg (W n), hW_norm n]
      exact le_trans h3 (mul_le_mul_of_nonneg_right hWsq (gibbsWightmanNormSq_nonneg _ _))
    · refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_)
      exact concreteOTOC_norm_le_timeOrderedT (hH n) (hWherm n) (hVherm n) β t τ

end KrylovChaos
