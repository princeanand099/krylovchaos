# Proof Architecture & Dependency Graph

All **86** library modules imported in `KrylovChaos.lean` (**87** `.lean` files under `KrylovChaos/` including `AuditAxioms.lean`) build strictly on standard Mathlib `v4.35.0` with **0 `sorry`s** and **0 custom axioms**, verified across **346** headline theorems in `KrylovChaos/AuditAxioms.lean` and **51** locked headline theorems in `comparator/`.

## Dependency Layers

1. **Layer 0 — Foundations & Operator Algebras**:
   - `Basic.lean`, `WightmanIsometry.lean`, `QubitAlgebra.lean`, `MajoranaAlgebra.lean`, `ManyBodySetup.lean`, `GibbsConstruction.lean`, `SupportAndDualFrame.lean`, `WightmanProjectors.lean`, `OperatorBridges.lean`.
2. **Layer 1 — Krylov Dynamics & Static Reduction (Sections 1–4)**:
   - `KrylovTail.lean`, `CarlemanJacobi.lean`, `JacobiSemigroup.lean`, `InfiniteChainLimit.lean`, `Milestone1InfiniteChain.lean`, `InfiniteChainUnconditional.lean`, `Filtration.lean`, `OperatorGlauberAndLanczosFiltration.lean`, `ProductState.lean`, `ProductStateDerivation.lean`, `ProductStateMultiSite.lean`, `ProductStateLambdaMSS.lean`, `Theorem11bConcrete.lean`, `Milestone1CoreRemediation.lean`, `Milestone1Majorana.lean`, `EndToEndTheorems.lean`, `ConcreteEndToEndWiring.lean`.
3. **Layer 2 — Spectral Analyticity, Meixner Moments & OTOC Strips (Section 5)**:
   - `CausalExpansion.lean`, `CausalNormBounds.lean`, `SpectralDyck.lean`, `LanczosMoments.lean`, `MeixnerMomentIdentity.lean`, `SpectralMeasure.lean`, `VitaliAnalytic.lean`, `ThermodynamicKMS.lean`, `Milestone2AnalyticFoundations.lean`, `Milestone2SpectralAndVitali.lean`, `Theorem12Concrete.lean`, `TimeOrderedOTOC.lean`, `ConcreteSpectralStrip.lean`, `ConcreteOTOCStrip.lean`, `AnalyticStripAndSmearing.lean`.
4. **Layer 3 — High-Temperature Cluster Expansion, Reverse Poincaré & Chaos Bound (Sections 6–7 & Appendix A)**:
   - `PolymerTrees.lean`, `KoteckyPreiss.lean`, `ConcreteCombinatorics.lean`, `GlauberDecoupling.lean`, `DepolarizedFrame.lean`, `HighTempConditioning.lean`, `HighTempReversePoincare.lean`, `PolymerExpansionConcrete.lean`, `Lemma72Concrete.lean`, `HighTempParams.lean`, `HighTempSharpBounds.lean`, `ShiftedThermalSize.lean`, `MultiSiteCommutator.lean`, `ShiftedCommutatorAndThm13c.lean`, `HighTempPolymerZ.lean`, `ProductExpCumulant.lean`, `HighTempCumulant.lean`, `ClusterCumulantAndDecoupling.lean`, `EntropicDecoupling.lean`, `HighTempChaosBound.lean`, `HighTempChaosFull.lean`, `AllTimeLiebRobinson.lean`, `Cor65LatticeBound.lean`, `Milestone3Bridges.lean`, `Milestone3Sections678.lean`, `MultiSiteConditioningAndPolymers.lean`.
5. **Layer 4 — 1D All-Temperature Araki & Classical Ising (Section 8)**:
   - `ArakiOneDim.lean`, `Araki1DConcrete.lean`, `ArakiOneDimAllTemp.lean`, `ClassicalIsing.lean`, `ClassicalIsingConcrete.lean`.
6. **Layer 5 — Structural Necessity, Double-Well Tunneling, Extensions & Verification (Section 9, Appendix B & Audit)**:
   - `StructuralNecessity.lean`, `Milestone4StructuralNecessity.lean`, `Milestone4Section9AppB.lean`, `SpectralSmearingAndDoubleWell.lean`, `GaussianSmearingBridge.lean`, `BimodalExact.lean`, `BimodalFullRank.lean`, `DoubleWellTunneling.lean`, `DoubleWellKrylovLimit.lean`, `Section9EndToEnd.lean`, `MainTheoremPackaging.lean`, `TightenedTheoremPackaging.lean`, `LatticeAndAsymptoticExtensions.lean`, `SanityChecks.lean`, `AuditAxioms.lean`.

## Parallel Proof Routes & Leaf Extension Modules

- **`EntropicDecoupling.lean` vs. `ProductExpCumulant.lean`**: `EntropicDecoupling.lean` proves the unconditional entropic background decoupling bound (`prop_6_4_part2_unconditional`, `prop_6_4_part2_extended`) via the sharper Golden–Thompson-free variational route through `HighTempCumulant.lean` (`lemma_6_3_combined_cumulant_bound`). `ProductExpCumulant.lean` is a dedicated standalone verification of literal manuscript Eq. (6.3) (`lemma_6_3_product_exp_cumulant_bound`, `normalizedTrace_exp_mul_exp_eq_polymerZ`).
- **`MultiSiteConditioningAndPolymers.lean` & `LatticeAndAsymptoticExtensions.lean`**: Leaf packaging and extension modules providing literal multi-site conditioning Eq. (7.10), sharpened Eq. (A.4) (`≤ Φ`), Majorana Lemma 2.1(2)–(3) (arbitrary `z : ℂ` and `±i τ/4`) and Theorems 1.2(a)–(c), concrete `Λ ⊂ ℤ^d` Corollary 6.5 (`cor_6_5_all_time_Zd_lattice`), Lemma B.1(1) eigenvalue simplicity (`doubleWellTridiag_eigenvalues_injective`), combined complex-norm Gaussian smearing, and junk-value-free `EReal` `Filter.limsup` bounds.
