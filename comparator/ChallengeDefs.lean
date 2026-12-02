/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Locked Challenge Definitions for `KrylovChaos`

Self-contained transparent definitions (using only Lean core and Mathlib)
referenced by the locked headline theorem signatures in `Challenge.lean`.
-/

namespace ChallengeDefs

open Matrix MeasureTheory

/-- Inverse locality scale `κ := (2 (r - 1) J_site)⁻¹`. -/
noncomputable def invLocalityScale (r : ℕ) (Jsite : ℝ) : ℝ :=
  1 / (2 * ((r : ℝ) - 1) * Jsite)

/-- High-temperature weak-coupling threshold `β_wc := (4 · 6^r · e^2 · r · J_site)⁻¹`. -/
noncomputable def betaWC (r : ℕ) (Jsite : ℝ) : ℝ :=
  1 / (4 * (6 : ℝ) ^ r * Real.exp 2 * (r : ℝ) * Jsite)

/-- Characteristic curve auxiliary `u(t) = tanh(θ₀/4) e^{-2αt}`. -/
noncomputable def charU (α θ₀ t : ℝ) : ℝ :=
  Real.tanh (θ₀ / 4) * Real.exp (-2 * α * t)

/-- Characteristic curve `θ(t) = 2 ln((1 + u(t))/(1 - u(t)))`. -/
noncomputable def charTheta (α θ₀ t : ℝ) : ℝ :=
  2 * Real.log ((1 + charU α θ₀ t) / (1 - charU α θ₀ t))

/-- Finite-chain Krylov complexity `K_{Nmax}(t) := ∑_{n=0}^{Nmax} n φ_n(t)²`. -/
noncomputable def finiteKrylovComplexity (Nmax : ℕ) (φ : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Nmax + 1), (n : ℝ) * (φ n t) ^ 2

/-- Hilbert–Schmidt squared norm `‖A‖_HS² := Re Tr(A† A)`. -/
def hsNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * A)).re

/-- Single-site parameter `σ(m) = √(1 - m²)`. -/
noncomputable def prodSigma (m : ℝ) : ℝ := Real.sqrt (1 - m ^ 2)

/-- Single-site parameter `q(m) = √((1 + m)/2) - √((1 - m)/2)`. -/
noncomputable def prodQ (m : ℝ) : ℝ :=
  Real.sqrt ((1 + m) / 2) - Real.sqrt ((1 - m) / 2)

/-- Single-site `4 × 4` thermal-size matrix `M_x` in the Pauli basis `{I, X, Y, Z}`. -/
noncomputable def singleSiteM (m : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 0
  | 1, 1 => 1 - (prodQ m) ^ 2 / 2
  | 2, 2 => 1 - (prodQ m) ^ 2 / 2
  | 3, 3 => prodSigma m
  | 0, 3 => m / 2
  | 3, 0 => m / 2
  | _, _ => 0

/-- Hamming weight `|a|` of a Pauli string `a : Fin N → Fin 4`. -/
def stringWeight {N : ℕ} (a : Fin N → Fin 4) : ℕ :=
  (Finset.univ.filter (fun x : Fin N ↦ a x ≠ 0)).card

/-- Discrete Hubbard–Stratonovich coupling `φ(u) := (1/2) ln(e^{2u} + √(e^{4u} - 1))`. -/
noncomputable def hsPhi (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Real.exp (2 * u) + Real.sqrt (Real.exp (4 * u) - 1))

/-- Pairwise compatibility of a finite polymer subset `I`. -/
abbrev isCompatPolymer {Γ : Type*} (incompat : Γ → Γ → Prop) (I : Finset Γ) : Prop :=
  ∀ γ₁ ∈ I, ∀ γ₂ ∈ I, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂

/-- Finite-volume polymer partition function `Z(Λ) = ∑_{I ⊆ Λ, compat} ∏_{γ ∈ I} w(γ)`. -/
noncomputable def polymerZ {Γ : Type*} [DecidableEq Γ]
    (incompat : Γ → Γ → Prop) [DecidableRel incompat]
    (w : Γ → ℂ) (Λ : Finset Γ) : ℂ :=
  ∑ I ∈ Λ.powerset.filter (fun I ↦ isCompatPolymer incompat I), ∏ γ ∈ I, w γ

/-- Kotecký–Preiss effective activity `r(γ) = ‖w γ‖ e^{a γ}`. -/
noncomputable def kpActivity {Γ : Type*} (w : Γ → ℂ) (a : Γ → ℝ) (γ : Γ) : ℝ :=
  ‖w γ‖ * Real.exp (a γ)

/-- Symmetric `D × D` tridiagonal double-well matrix `ℒ(E_B)` from Section 9 / Appendix B. -/
def doubleWellTridiag (D : ℕ) (E_B : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.val = 0 ∨ i.val = D - 1 then 0 else E_B)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

lemma doubleWellTridiag_isHermitian (D : ℕ) (E_B : ℝ) :
    (doubleWellTridiag D E_B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, doubleWellTridiag, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Spatial reflection (parity) matrix `P_{ij} = δ_{i + j, D - 1}` on `ℝ^D`. -/
def parityMat (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if i.val + j.val + 1 = D then 1 else 0

/-- Concrete `D × D` real symmetric tridiagonal Jacobi matrix. -/
def jacobiMat (D : ℕ) (b : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then b (i.1 + 1)
    else if i.1 = j.1 + 1 then b (j.1 + 1)
    else 0

/-- Maximal holomorphic strip half-width `r_W` of the Fourier–Stieltjes transform of `μ`. -/
noncomputable def holoStripHalfWidth (μ : Measure ℝ) : EReal :=
  sSup { r : EReal | ∃ R : ℝ, r = (R : EReal) ∧ 0 < R ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < R} ∧
      ∀ t : ℝ, F (t : ℂ) = ∫ ω : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) ∂μ }

/-- Extended-real quotient `π / r` for `r : EReal`. -/
noncomputable def piDivEReal (r : EReal) : EReal :=
  if r = ⊤ then (0 : EReal) else if r = ⊥ then ⊤ else ((Real.pi / r.toReal : ℝ) : EReal)

/-- Classical spin configuration `z ∈ {-1, +1}^N` encoded as `Fin N → Bool`. -/
abbrev SpinConfig (N : ℕ) := Fin N → Bool

/-- Spin value `±1` for `b : Bool`. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Flip spin at coordinate `i`. -/
def flipSpin {N : ℕ} (z : SpinConfig N) (i : Fin N) : SpinConfig N :=
  Function.update z i (!(z i))

/-- Undirected edge `{i, j}` with `i < j`. -/
abbrev IsingEdge (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

/-- Classical Ising Hamiltonian `H(σ) = -∑_{i < j} J_{ij} σ_i σ_j - ∑_i h_i σ_i`. -/
def isingHamiltonianStrict {N : ℕ} (J : Fin N → Fin N → ℝ) (hfield : Fin N → ℝ)
    (σ : SpinConfig N) : ℝ :=
  -(∑ e : IsingEdge N, J e.1.1 e.1.2 * spinVal (σ e.1.1) * spinVal (σ e.1.2)) -
  ∑ i : Fin N, hfield i * spinVal (σ i)

/-- Classical Ising Gibbs measure `μ_{β,J,h}(σ) = exp(-β H(σ)) / Z`. -/
noncomputable def isingGibbsMeasure {N : ℕ} (β : ℝ) (J : Fin N → Fin N → ℝ)
    (hfield : Fin N → ℝ) (σ : SpinConfig N) : ℝ :=
  Real.exp (-β * isingHamiltonianStrict J hfield σ) /
    ∑ τ : SpinConfig N, Real.exp (-β * isingHamiltonianStrict J hfield τ)

/-- Single-site conditional expectation `E_μ[f | σ_{-i}]`. -/
noncomputable def condExpSite {N : ℕ} (μ : SpinConfig N → ℝ) (i : Fin N)
    (f : SpinConfig N → ℝ) (z : SpinConfig N) : ℝ :=
  (μ z * f z + μ (flipSpin z i) * f (flipSpin z i)) / (μ z + μ (flipSpin z i))

/-- Classical Glauber Dirichlet form `ℰ_μ(f) = ∑_i ∑_z μ(z) (f(z) - E_μ[f | z_{-i}])²`. -/
noncomputable def glauberDirichlet {N : ℕ} (μ : SpinConfig N → ℝ) (f : SpinConfig N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ z : SpinConfig N, μ z * (f z - condExpSite μ i f z) ^ 2

/-- Subspace of multilinear spin functions of degree `≤ k`. -/
def classicalDegreeSubspace (N k : ℕ) : Submodule ℝ (SpinConfig N → ℝ) :=
  Submodule.span ℝ { g : SpinConfig N → ℝ |
    ∃ S : Finset (Fin N), S.card ≤ k ∧ g = fun z ↦ ∏ i ∈ S, spinVal (z i) }

/-- Squared `L²(μ)` distance from `f` to `classicalDegreeSubspace N k`. -/
noncomputable def distSqDegree {N : ℕ} (μ : SpinConfig N → ℝ) (k : ℕ)
    (f : SpinConfig N → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ g ∈ classicalDegreeSubspace N k,
    r = ∑ z : SpinConfig N, μ z * (f z - g z) ^ 2 }

/-- Classical degree-filtration Dirichlet form `Q_μ(f) = ∑_{k=0}^{N-1} d_{L²(μ)}(f, V_k)²`. -/
noncomputable def degreeFiltrationQ {N : ℕ} (μ : SpinConfig N → ℝ) (f : SpinConfig N → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, distSqDegree μ k f

/-- Computational basis index type `Fin N → Fin 2` for `N`-qubit Hilbert space `(ℂ²)^{⊗ N}`. -/
abbrev QubitIdx (N : ℕ) := Fin N → Fin 2

/-- The concrete `2^N × 2^N` operator algebra on `N` qubits `(ℂ²)^{⊗ N}`. -/
abbrev QubitOp (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Kronecker tensor product `⊗_{x : Fin N} M_x` acting on `(ℂ²)^{⊗ N}`. -/
def kronOp {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : QubitOp N :=
  Matrix.of fun i j ↦ ∏ x : Fin N, M x (i x) (j x)

/-- Concrete `N`-qubit Pauli string `P_a = ⊗_{x=1}^N σ_{a_x}`. -/
def pauliString {N : ℕ} (a : Fin N → Fin 4) : QubitOp N :=
  kronOp (fun x ↦ pauliMat (a x))

/-- Single-site Pauli operator `σ_x^α` acting on site `x` and as identity elsewhere. -/
def pauliSite {N : ℕ} (x : Fin N) (α : Fin 4) : QubitOp N :=
  pauliString (Function.update (fun _ ↦ (0 : Fin 4)) x α)

/-- Normalized single-site trace-averaging superoperator `ℰ_x(A) = (1/4) ∑_{α=0}^3 σ_x^α A σ_x^α`. -/
noncomputable def partialTraceSite {N : ℕ} (x : Fin N) (A : QubitOp N) : QubitOp N :=
  (1 / 4 : ℂ) • ∑ α : Fin 4, pauliSite x α * A * pauliSite x α

/-- Single-site operator-size superoperator `𝒮_x(A) = A - ℰ_x(A)`. -/
noncomputable def siteSizeOp {N : ℕ} (x : Fin N) (A : QubitOp N) : QubitOp N :=
  A - partialTraceSite x A

/-- Concrete ascending locality filtration `𝒱_s ⊆ QubitOp N` spanned by Pauli strings of weight `≤ s`. -/
def filtrationSubmodule (N s : ℕ) : Submodule ℂ (QubitOp N) :=
  Submodule.span ℂ {P : QubitOp N | ∃ a : Fin N → Fin 4, stringWeight a ≤ s ∧ P = pauliString a}

/-- Subspace of `QubitOp N` spanned by Pauli strings supported inside `U`. -/
def supportedOn {N : ℕ} (U : Finset (Fin N)) : Submodule ℂ (QubitOp N) :=
  Submodule.span ℂ { P : QubitOp N | ∃ a : Fin N → Fin 4, (∀ x ∉ U, a x = 0) ∧ P = pauliString a }

/-- Subspace of `N`-qubit operators acting trivially on site `x`. -/
def singleSiteTrivialSubmodule (N : ℕ) (x : Fin N) : Submodule ℂ (QubitOp N) :=
  Submodule.span ℂ { P : QubitOp N | ∃ a : Fin N → Fin 4, a x = 0 ∧ P = pauliString a }

/-- View `A : QubitOp N` as a continuous linear operator on `EuclideanSpace ℂ (QubitIdx N)`. -/
noncomputable def opToCLM {N : ℕ} (A : QubitOp N) :
    EuclideanSpace ℂ (QubitIdx N) →L[ℂ] EuclideanSpace ℂ (QubitIdx N) :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (QubitIdx N) ℂ).symm.toLinearMap.comp
      (A.toLin'.comp (EuclideanSpace.equiv (QubitIdx N) ℂ).toLinearMap))

/-- Spectral / operator norm `‖A‖_op` on `QubitOp N`. -/
noncomputable def opNorm {N : ℕ} (A : QubitOp N) : ℝ := ‖opToCLM A‖

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Finite-dimensional Wightman inner product `(A | B)_β^W = Tr(ρ^{1/2} A† ρ^{1/2} B)`. -/
def wightmanInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρHalf A B : Matrix ι ι ℂ) : ℂ :=
  (ρHalf * Aᴴ * ρHalf * B).trace

/-- Wightman-to-Hilbert–Schmidt isometry `𝒥_β(A) = ρ^{1/4} A ρ^{1/4}`. -/
def jBeta {ι : Type*} [Fintype ι] [DecidableEq ι] (ρQuarter A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρQuarter * A * ρQuarter

/-- Spectral functional calculus `f(H) = U diag(f(λ_i)) Uᴴ` for Hermitian `H : QubitOp N`. -/
noncomputable def hermFunc {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (f : ℝ → ℂ) : QubitOp N :=
  let U : QubitOp N := (hH.eigenvectorUnitary : QubitOp N)
  U * Matrix.diagonal (fun i ↦ f (hH.eigenvalues i)) * Uᴴ

/-- Partition function `Z(β) = ∑_i exp(-β E_i)` for Hermitian `H : QubitOp N`. -/
noncomputable def gibbsPartitionFn {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  ∑ i : QubitIdx N, Real.exp (-β * hH.eigenvalues i)

/-- Concrete `ρ_β^{1/2} = exp(-(β/2) H) / √Z(β)` on `QubitOp N`. -/
noncomputable def gibbsRhoHalf {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) : QubitOp N :=
  ((Real.sqrt (gibbsPartitionFn hH β))⁻¹ : ℂ) •
    hermFunc hH (fun E ↦ (Real.exp (-(β / 2) * E) : ℂ))

/-- Concrete `ρ_β^{1/4} = exp(-(β/4) H) / Z(β)^{1/4}` on `QubitOp N`. -/
noncomputable def gibbsRhoQuarter {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) : QubitOp N :=
  (((gibbsPartitionFn hH β) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
    hermFunc hH (fun E ↦ (Real.exp (-(β / 4) * E) : ℂ))

/-- Concrete `ρ_β^{-1/4} = Z(β)^{1/4} exp((β/4) H)` on `QubitOp N`. -/
noncomputable def gibbsRhoQuarterInv {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) :
    QubitOp N :=
  (((gibbsPartitionFn hH β) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
    hermFunc hH (fun E ↦ (Real.exp ((β / 4) * E) : ℂ))

/-- Complex-time propagator `U(z) = exp(i z H)` on `QubitOp N`. -/
noncomputable def complexPropagator {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (z : ℂ) :
    QubitOp N :=
  hermFunc hH (fun E ↦ Complex.exp (Complex.I * z * (E : ℂ)))

/-- Complex-time Heisenberg evolution `A(z) = exp(i z H) A exp(-i z H)`. -/
noncomputable def heisenbergEvol {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (z : ℂ) (A : QubitOp N) : QubitOp N :=
  complexPropagator hH z * A * complexPropagator hH (-z)

/-- Wightman spectral weight `w_{ab} = Z(β)⁻¹ exp(-(β/2)(E_a + E_b)) |O_{ab}|²`. -/
noncomputable def wightmanSpectralWeight {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (a b : QubitIdx N) : ℝ :=
  let U : QubitOp N := (hH.eigenvectorUnitary : QubitOp N)
  (gibbsPartitionFn hH β)⁻¹ *
    Real.exp (-(β / 2) * (hH.eigenvalues a + hH.eigenvalues b)) *
    ‖(Uᴴ * O * U) a b‖ ^ 2

/-- Concrete Wightman spectral measure on `ℝ` built from `wightmanSpectralWeight`. -/
noncomputable def concreteWightmanSpectralMeasure {N : ℕ} {H : QubitOp N}
    (hH : H.IsHermitian) (β : ℝ) (W : QubitOp N) : Measure ℝ :=
  ∑ a : QubitIdx N, ∑ b : QubitIdx N,
    ENNReal.ofReal (wightmanSpectralWeight hH β W a b) •
      Measure.dirac (hH.eigenvalues a - hH.eigenvalues b)

/-- Concrete Wightman inner product `(A | B)_β^W` for `H, β`. -/
noncomputable def concreteGibbsWightmanInner {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A B : QubitOp N) : ℂ :=
  wightmanInner (gibbsRhoHalf hH β) A B

/-- Concrete Wightman squared norm `‖A‖_{β,W}²` for `H, β`. -/
noncomputable def concreteGibbsWightmanNormSq {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp N) : ℝ :=
  (concreteGibbsWightmanInner hH β A A).re

/-- Concrete summed Wightman squared commutator `C_W(A) = (1/8) ∑_{x,α} ‖[A, σ_x^α]‖_{β,W}²`. -/
noncomputable def concreteOtocCW {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp N) : ℝ :=
  (1 / 8 : ℝ) * ∑ x : Fin N, ∑ α : Fin 3,
    concreteGibbsWightmanNormSq hH β (matComm A (pauliSite x α.succ))

/-- Concrete complex-time OTOC `F_{β,N}(z) = Tr((ρ_β^{1/4} W(z) ρ_β^{1/4} V)²)`. -/
noncomputable def concreteOTOC {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W V : QubitOp N) (z : ℂ) : ℂ :=
  let A := jBeta (gibbsRhoQuarter hH β) (heisenbergEvol hH z W) * V
  Matrix.trace (A * A)

/-- Analytically continued Wightman autocorrelation function `C_{β,W,N}^W(z) = (W | W(z))_β^W`. -/
noncomputable def concreteWightmanAutocorr {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W : QubitOp N) (z : ℂ) : ℂ :=
  concreteGibbsWightmanInner hH β W (heisenbergEvol hH z W)

/-- Concrete shifted Wightman squared norm `‖W(t + i τ)‖_{β,W}²`. -/
noncomputable def concreteWightmanNormAtShift {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W : QubitOp N) (τ t : ℝ) : ℝ :=
  concreteGibbsWightmanNormSq hH β (heisenbergEvol hH ((t : ℂ) + Complex.I * (τ : ℂ)) W)

/-- Concrete time-ordered thermal correlator `T_{τ,N}(t)` from Eq. (1.17). -/
noncomputable def concreteTimeOrderedT {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W V : QubitOp N) (t τ : ℝ) : ℝ :=
  (gibbsRhoQuarter hH β *
    heisenbergEvol hH ((t : ℂ) - Complex.I * (τ : ℂ)) W *
    gibbsRhoHalf hH β *
    heisenbergEvol hH ((t : ℂ) + Complex.I * (τ : ℂ)) W *
    gibbsRhoQuarter hH β * (V * V)).trace.re

/-- Linear equivalence identifying `QubitOp N` with `EuclideanSpace ℂ (QubitIdx N × QubitIdx N)`. -/
noncomputable def qubitOpToHS (N : ℕ) :
    QubitOp N ≃ₗ[ℂ] EuclideanSpace ℂ (QubitIdx N × QubitIdx N) where
  toFun A := WithLp.toLp 2 (fun p : QubitIdx N × QubitIdx N ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ (WithLp.ofLp v) (i, j))
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext p; rfl

/-- Concrete Wightman orthogonal projector onto `S : Submodule ℂ (QubitOp N)`. -/
noncomputable def concreteWightmanSubspaceProj {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (S : Submodule ℂ (QubitOp N)) : QubitOp N →ₗ[ℂ] QubitOp N :=
  let jLin : QubitOp N →ₗ[ℂ] QubitOp N :=
    { toFun := fun A ↦ jBeta (gibbsRhoQuarter hH β) A
      map_add' := fun A B ↦ by unfold jBeta; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by unfold jBeta; simp [Matrix.mul_smul, Matrix.smul_mul] }
  let jInvLin : QubitOp N →ₗ[ℂ] QubitOp N :=
    { toFun := fun A ↦ jBeta (gibbsRhoQuarterInv hH β) A
      map_add' := fun A B ↦ by unfold jBeta; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by unfold jBeta; simp [Matrix.mul_smul, Matrix.smul_mul] }
  let K : Submodule ℂ (EuclideanSpace ℂ (QubitIdx N × QubitIdx N)) :=
    S.map ((qubitOpToHS N).toLinearMap.comp jLin)
  letI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  jInvLin.comp ((qubitOpToHS N).symm.toLinearMap.comp
    ((K.starProjection.toLinearMap).comp ((qubitOpToHS N).toLinearMap.comp jLin)))

/-- Concrete Wightman filtration superoperator `𝒬^{(β)} = ∑_{s=0}^{N-1} (1 - Π_s^{(β)})` (Eq. 1.6). -/
noncomputable def concreteWightmanQ {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) : QubitOp N →ₗ[ℂ] QubitOp N :=
  ∑ s ∈ Finset.range N, (LinearMap.id - concreteWightmanSubspaceProj hH β (filtrationSubmodule N s))

/-- Concrete quantum Glauber generator `𝒬̃^{(β)} = ∑_{x=1}^N (1 - P_{x,0}^{(β)})` (Eq. 1.7). -/
noncomputable def concreteQuantumGlauberGen {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) : QubitOp N →ₗ[ℂ] QubitOp N :=
  ∑ x : Fin N, (LinearMap.id - concreteWightmanSubspaceProj hH β (singleSiteTrivialSubmodule N x))

/-- All-temperature 1D Araki constant `M_{1D}(β, r, J)`. -/
noncomputable def araki1DM (β : ℝ) (r : ℕ) (J : ℝ) : ℝ :=
  Real.exp ((r : ℝ) * J * |β| * (1 + Real.exp ((r : ℝ) * J * |β|)))


/-- Gaussian-smeared spectral measure `dμ_σ(ω) = exp(-σ² ω²) dμ(ω)` (Prop. 9.1(1)). -/
noncomputable def gaussianSmearedMeasure (μ : Measure ℝ) (σ : ℝ) : Measure ℝ :=
  μ.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (-(σ ^ 2) * ω ^ 2)))

/-- Support of a multi-type polymer `γ : Finset ι` under `supp : ι → Finset (Fin N)`. -/
def multiTypePolySupp {N : ℕ} {ι : Type*} (supp : ι → Finset (Fin N)) (γ : Finset ι) :
    Finset (Fin N) :=
  γ.biUnion supp

/-- Connectivity of a multi-type polymer `γ : Finset ι`. -/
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

/-- Concrete shifted-Pauli Wightman commutator sum `I(A) = (1/8) ∑_{x,α} ‖[A, σ_x^α(-i β/4)]‖_{β,W}²`. -/
noncomputable def concreteOtocI {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp N) : ℝ :=
  (1 / 8 : ℝ) * ∑ x : Fin N, ∑ α : Fin 3,
    concreteGibbsWightmanNormSq hH β
      (matComm A (heisenbergEvol hH (-Complex.I * ((β / 4 : ℝ) : ℂ)) (pauliSite x α.succ)))

/-- Extended-real half-width `r / 2` preserving `⊤` and `⊥`. -/
noncomputable def halfEReal (r : EReal) : EReal :=
  if r = ⊤ then ⊤ else if r = ⊥ then ⊥ else ((r.toReal / 2 : ℝ) : EReal)

/-- Open complex strip `{z : ℂ | |Im z| < S}` for `S : EReal` (with `stripEReal ⊤ = Set.univ`). -/
def stripEReal (S : EReal) : Set ℂ :=
  {z : ℂ | ((|z.im| : ℝ) : EReal) < S}

/-- Hilbert–Schmidt inner product `⟨A, B⟩_HS = Tr(A† B)`. -/
def hsInner {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (Aᴴ * B)

/-- Total Hilbert–Schmidt operator-size superoperator `𝒮(M) = ∑_x 𝒮_x(M)`. -/
noncomputable def totalSizeOp {N : ℕ} (M : QubitOp N) : QubitOp N :=
  ∑ x : Fin N, siteSizeOp x M

/-- Concrete Gibbs density matrix `ρ_β = exp(-β H) / Z(β)` on `QubitOp N`. -/
noncomputable def gibbsRho {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) : QubitOp N :=
  ((gibbsPartitionFn hH β)⁻¹ : ℂ) • hermFunc hH (fun E ↦ (Real.exp (-β * E) : ℂ))

/-- Concrete thermal-subtracted Hilbert–Schmidt operator size `𝒮_β(A)` (Eq. 1.9). -/
noncomputable def concreteMssThermalSize {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp N) : ℝ :=
  (hsInner (jBeta (gibbsRhoQuarter hH β) A) (totalSizeOp (jBeta (gibbsRhoQuarter hH β) A))).re -
  (hsInner (gibbsRhoHalf hH β) (totalSizeOp (gibbsRhoHalf hH β))).re

/-- Concrete static thermal-size supremum `Λ_β^{MSS}(s)` (Eq. 1.11). -/
noncomputable def concreteLambdaMSS {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (s : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ A ∈ filtrationSubmodule N s,
    concreteGibbsWightmanNormSq hH β A = 1 ∧ r = concreteMssThermalSize hH β A }

/-- Concrete Wightman Lanczos recursion state `(𝒪_n, 𝒪_{n-1}, b_n)` on `QubitOp N` (Eq. 2.6). -/
noncomputable def concreteLanczosState {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) : ℕ → QubitOp N × QubitOp N × ℝ
  | 0 =>
    let nrm := Real.sqrt (concreteGibbsWightmanNormSq hH β O)
    (if nrm = 0 then 0 else ((nrm⁻¹ : ℝ) : ℂ) • O, 0, 0)
  | n + 1 =>
    let (On, Oprev, bn) := concreteLanczosState hH β O n
    let Anext := matComm H On - (bn : ℂ) • Oprev
    let bnext := Real.sqrt (concreteGibbsWightmanNormSq hH β Anext)
    (if bnext = 0 then 0 else ((bnext⁻¹ : ℝ) : ℂ) • Anext, On, bnext)

/-- Concrete `n`-th Wightman Krylov basis operator `𝒪_n^{(β)}` (Eq. 2.6). -/
noncomputable def concreteLanczosOp {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) : QubitOp N :=
  (concreteLanczosState hH β O n).1

/-- Concrete `n`-th Wightman Lanczos coefficient `b_{n,T}^{(W)}` (Eq. 2.6). -/
noncomputable def concreteLanczosCoeff {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) : ℝ :=
  (concreteLanczosState hH β O n).2.2

/-- Concrete Krylov wavefunction `φ_n^{(β)}(t) = (-i)^n (𝒪_n^{(β)} | 𝒪(t))_β^W`. -/
noncomputable def concreteKrylovWavefn {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (n : ℕ) (t : ℝ) : ℂ :=
  (-Complex.I) ^ n * concreteGibbsWightmanInner hH β (concreteLanczosOp hH β O n)
    (heisenbergEvol hH (t : ℂ) O)

/-- Concrete Krylov complexity `K_β^W(t) = ∑_{n < 4^N} n |φ_n^{(β)}(t)|²`. -/
noncomputable def concreteKrylovComplexity {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (O : QubitOp N) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (4 ^ N), (n : ℝ) * ‖concreteKrylovWavefn hH β O n t‖ ^ 2

/-- Jordan–Wigner Pauli-string word for the `j`-th Majorana mode on `n` qubits. -/
def jwWord (n : ℕ) (j : Fin (2 * n)) : Fin n → Fin 4 :=
  fun x ↦
    if x.1 < j.1 / 2 then 3
    else if x.1 = j.1 / 2 then (if j.1 % 2 = 0 then 1 else 2)
    else 0

/-- Normalized Majorana probe `V_j = √2 γ_j` as a concrete Pauli string on `QubitOp n`. -/
def majoranaProbe (n : ℕ) (j : Fin (2 * n)) : QubitOp n :=
  pauliString (jwWord n j)

/-- Global fermion parity operator `P = Z_0 ⊗ ⋯ ⊗ Z_{n-1}` on `QubitOp n`. -/
def fermionParityOp (n : ℕ) : QubitOp n :=
  pauliString (fun _ ↦ 3)

/-- Ordered Majorana string `M_Q = V_{j_1} ⋯ V_{j_{|Q|}}`. -/
def majoranaString (n : ℕ) (Q : Finset (Fin (2 * n))) : QubitOp n :=
  (Q.sort (· ≤ ·)).foldr (fun j acc ↦ majoranaProbe n j * acc) 1

/-- Majorana filtration subspace `𝒱_s^{Maj} = span { M_Q | |Q| ≤ s }`. -/
def majoranaFiltrationSubmodule (n s : ℕ) : Submodule ℂ (QubitOp n) :=
  Submodule.span ℂ { M : QubitOp n | ∃ Q : Finset (Fin (2 * n)), Q.card ≤ s ∧ M = majoranaString n Q }

/-- Even-parity Majorana filtration subspace `𝒱_r^{Maj, even}`. -/
def majoranaEvenFiltrationSubmodule (n r : ℕ) : Submodule ℂ (QubitOp n) :=
  Submodule.span ℂ { M : QubitOp n | ∃ P : Finset (Fin (2 * n)),
    P.card ≤ r ∧ Even P.card ∧ M = majoranaString n P }

/-- Majorana operators supported on a subset `U ⊆ {0, …, 2n-1}` of Majorana modes. -/
def majoranaSupportedSubmodule (n : ℕ) (U : Finset (Fin (2 * n))) : Submodule ℂ (QubitOp n) :=
  Submodule.span ℂ { M : QubitOp n | ∃ Q : Finset (Fin (2 * n)), Q ⊆ U ∧ M = majoranaString n Q }

/-- Even-parity Majorana operators supported on `U ⊆ {0, …, 2n-1}`. -/
def majoranaEvenSupportedSubmodule (n : ℕ) (U : Finset (Fin (2 * n))) : Submodule ℂ (QubitOp n) :=
  Submodule.span ℂ { M : QubitOp n | ∃ Q : Finset (Fin (2 * n)), Q ⊆ U ∧ Even Q.card ∧ M = majoranaString n Q }

/-- Single-mode even-sector Majorana size projector `(1/2)(M - V_j M V_j)`. -/
noncomputable def majoranaModeSizeOp (n : ℕ) (j : Fin (2 * n)) (M : QubitOp n) : QubitOp n :=
  (1 / 2 : ℂ) • (M - majoranaProbe n j * M * majoranaProbe n j)

/-- Total even-sector `2n`-mode Majorana size superoperator. -/
noncomputable def majoranaTotalSizeOp (n : ℕ) (M : QubitOp n) : QubitOp n :=
  ∑ j : Fin (2 * n), majoranaModeSizeOp n j M

/-- Single-mode odd-sector Majorana size projector `(1/2)(M + V_j M V_j)`. -/
noncomputable def majoranaOddModeSizeOp (n : ℕ) (j : Fin (2 * n)) (M : QubitOp n) : QubitOp n :=
  (1 / 2 : ℂ) • (M + majoranaProbe n j * M * majoranaProbe n j)

/-- Total odd-sector `2n`-mode Majorana size superoperator. -/
noncomputable def majoranaOddTotalSizeOp (n : ℕ) (M : QubitOp n) : QubitOp n :=
  ∑ j : Fin (2 * n), majoranaOddModeSizeOp n j M

/-- Even-parity projection `M_even = (1/2)(M + P M P)`. -/
noncomputable def evenPart (n : ℕ) (M : QubitOp n) : QubitOp n :=
  (1 / 2 : ℂ) • (M + fermionParityOp n * M * fermionParityOp n)

/-- Odd-parity projection `M_odd = (1/2)(M - P M P)`. -/
noncomputable def oddPart (n : ℕ) (M : QubitOp n) : QubitOp n :=
  (1 / 2 : ℂ) • (M - fermionParityOp n * M * fermionParityOp n)

/-- Parity-aware Majorana operator-size superoperator `𝒮_Maj`. -/
noncomputable def majoranaParitySizeOp (n : ℕ) (M : QubitOp n) : QubitOp n :=
  majoranaTotalSizeOp n (evenPart n M) + majoranaOddTotalSizeOp n (oddPart n M)

/-- Concrete parity-aware Majorana thermal-subtracted operator size `𝒮_β^{Maj}(A)`. -/
noncomputable def concreteMajoranaThermalSize {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp n) : ℝ :=
  (hsInner (jBeta (gibbsRhoQuarter hH β) A) (majoranaParitySizeOp n (jBeta (gibbsRhoQuarter hH β) A))).re -
  (hsInner (gibbsRhoHalf hH β) (majoranaParitySizeOp n (gibbsRhoHalf hH β))).re

/-- Concrete Majorana static thermal-size supremum `Λ_β^{MSS,Maj}(s)`. -/
noncomputable def concreteMajoranaLambdaMSS {n : ℕ} {H : QubitOp n} (hH : H.IsHermitian)
    (β : ℝ) (s : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ A : QubitOp n, A ∈ majoranaFiltrationSubmodule n s ∧
    concreteGibbsWightmanNormSq hH β A = 1 ∧ x = concreteMajoranaThermalSize hH β A }

/-- Perturbed density matrix `ρ_A = (𝒥_β A)ᴴ (𝒥_β A)`. -/
noncomputable def rhoO_op {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian) (β : ℝ) (O : QubitOp N) :
    QubitOp N :=
  (jBeta (gibbsRhoQuarter hH β) O)ᴴ * jBeta (gibbsRhoQuarter hH β) O

/-- Thermal background operator `ℬ_β` (Eq. 6.4). -/
noncomputable def thermalBackgroundOp {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) : QubitOp N :=
  ((1 / 8 : ℝ) : ℂ) • ∑ x : Fin N, ∑ α : Fin 3,
    let Δ := heisenbergEvol hH (-Complex.I * ((β / 2 : ℝ) : ℂ)) (pauliSite x α.succ) -
      pauliSite x α.succ
    Δ * Δᴴ

/-- Exact background-fluctuation term `III(A) = Re Tr((ρ_A - ρ_β) ℬ_β)` (Eq. 6.6). -/
noncomputable def shiftedThermalSizeIII {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (A : QubitOp N) : ℝ :=
  (((rhoO_op hH β A - gibbsRho hH β) * thermalBackgroundOp hH β).trace).re

/-- Explicit background-decoupling constant `C₂(r, s₀, C_O)`. -/
noncomputable def bgDecouplingC2 (r s₀ : ℕ) (C_O : ℝ) : ℝ :=
  4 * Real.sqrt 2 * (2 * Real.log (C_O * (2 : ℝ) ^ (s₀ + 1)) + 1) * (12 * Real.exp 1 * (r : ℝ))

/-- Wightman Lyapunov exponent `λ_{L,T}^{(W)}` defined via `sSup` over scrambling-time admissible rates. -/
noncomputable def wightmanLyapunovSup {E : (N : ℕ) → Finset (Finset (Fin N))}
    {h : (N : ℕ) → Finset (Fin N) → QubitOp N}
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian) (β : ℝ) (O : (N : ℕ) → QubitOp N) : ℝ :=
  sSup { lam : ℝ | 0 < lam ∧ ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
    ∀ N ≥ N₁,
      let tN := ((1 - ε) / lam) * Real.log (N : ℝ)
      c * (N : ℝ) ^ (1 - ε) ≤
        concreteOtocCW (hH N) β (heisenbergEvol (hH N) (tN : ℂ) (O N)) }

/-- MSS Lyapunov exponent `λ_{L,T}^{(MSS)}` defined via `sSup` over scrambling-time admissible rates. -/
noncomputable def mssLyapunovSup {E : (N : ℕ) → Finset (Finset (Fin N))}
    {h : (N : ℕ) → Finset (Fin N) → QubitOp N}
    (hH : ∀ N, (∑ Z ∈ E N, h N Z).IsHermitian) (β : ℝ) (O : (N : ℕ) → QubitOp N) : ℝ :=
  sSup { lam : ℝ | 0 < lam ∧ ∀ ε₀ > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ c > 0, ∃ N₁ : ℕ,
    ∀ N ≥ N₁,
      let tN := ((1 - ε) / lam) * Real.log (N : ℝ)
      c * (N : ℝ) ^ (1 - ε) ≤
        concreteMssThermalSize (hH N) β (heisenbergEvol (hH N) (tN : ℂ) (O N)) }


/-- Normalized 1D Gaussian kernel `g_σ(s) = exp(-s² / (2 σ²)) / (√(2π) σ)`. -/
noncomputable def gaussianKernel (σ s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi) * σ)

/-- Bochner-integral Gaussian time-smeared operator `W_σ = ∫ g_σ(s) W(s) ds`. -/
noncomputable def gaussianSmearBochner {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (σ : ℝ) (O : QubitOp N) : QubitOp N :=
  fun i j ↦ ∫ s : ℝ, ((gaussianKernel σ s : ℝ) : ℂ) * (heisenbergEvol hH (s : ℂ) O) i j

/-- Concrete two-time thermal OTOC
`F_{W,V}(t₁, t₂) = Tr(J_β(W(t₁)) V J_β(W(t₂)) V)` on `QubitOp N`. -/
noncomputable def concreteTwoTimeOTOC {N : ℕ} {H : QubitOp N} (hH : H.IsHermitian)
    (β : ℝ) (W V : QubitOp N) (t₁ t₂ : ℝ) : ℂ :=
  Matrix.trace ((jBeta (gibbsRhoQuarter hH β) (heisenbergEvol hH (t₁ : ℂ) W) * V) *
    (jBeta (gibbsRhoQuarter hH β) (heisenbergEvol hH (t₂ : ℂ) W) * V))

/-- All-zero computational basis string `0⋯0 : QubitIdx N`. -/
def allZeroIdx (N : ℕ) : QubitIdx N := fun _ ↦ 0

/-- The unique peak basis state `|1⟩_{x₀} ⊗ |0⋯0⟩_{y ≠ x₀}` in Eq. (9.1). -/
def eq91PeakIdx (N : ℕ) (x₀ : Fin N) : QubitIdx N :=
  Function.update (allZeroIdx N) x₀ 1

/-- Diagonal probabilities of the exact Eq. (9.1) qubit-`x₀`-conditioned bimodal state `ρ_ε`. -/
noncomputable def eq91BimodalProb (N : ℕ) (x₀ : Fin N) (ε : ℝ) (s : QubitIdx N) : ℝ :=
  if s x₀ = 0 then 1 / (2 : ℝ) ^ N
  else if s = eq91PeakIdx N x₀ then (1 - ε) / 2 + ε / (2 : ℝ) ^ N
  else ε / (2 : ℝ) ^ N

/-- Static thermal-size supremum `Λ_{ρ_ε}^{MSS}(s)` for the Eq. (9.1) bimodal state `ρ_ε`. -/
noncomputable def eq91BimodalLambdaMSS (N : ℕ) (x₀ : Fin N) (ε : ℝ) (s : ℕ) : ℝ :=
  let ρHalf : QubitOp N := Matrix.diagonal (fun idx ↦ (Real.sqrt (eq91BimodalProb N x₀ ε idx) : ℂ))
  let ρQuarter : QubitOp N :=
    Matrix.diagonal (fun idx ↦ (Real.sqrt (Real.sqrt (eq91BimodalProb N x₀ ε idx)) : ℂ))
  sSup { r : ℝ | ∃ A ∈ filtrationSubmodule N s,
    (wightmanInner ρHalf A A).re = 1 ∧
    r = (hsInner (jBeta ρQuarter A) (totalSizeOp (jBeta ρQuarter A))).re -
        (hsInner ρHalf (totalSizeOp ρHalf)).re }


/-- Exact 1-local witness `A = √2 |1⟩⟨1|_{x₀} = (√2 / 2) (I - Z_{x₀}) ∈ filtrationSubmodule N 1`. -/
noncomputable def eq91WitnessOp {N : ℕ} (x₀ : Fin N) : QubitOp N :=
  (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ((1 : QubitOp N) - pauliSite x₀ 3)

end ChallengeDefs
