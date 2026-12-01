# Proof Architecture

1. **Operator-Algebraic and Gibbs Foundations (Section 2)**
   - `Basic`, `WightmanIsometry`, `QubitAlgebra`, `MajoranaAlgebra`, `ManyBodySetup`, `GibbsConstruction`, `SupportAndDualFrame`, `WightmanProjectors`, and `OperatorBridges` define the inverse locality scale $\kappa$, weak-coupling threshold $\beta_{\mathrm{wc}}$, $N$-qubit and Majorana algebras, spectral functional calculus, Wightman inner product and isometry $\mathcal{J}_\beta$, orthogonal subspace projectors, and Propositions 2.2–2.3.

2. **Krylov Dynamics, Filtration Dominance, and Static Reduction (Sections 1, 3, and 4)**
   - `KrylovTail`, `CarlemanJacobi`, `JacobiSemigroup`, `InfiniteChainLimit`, `Milestone1InfiniteChain`, and `InfiniteChainUnconditional` prove Lemma 3.1, Carleman's $\ell^2$-uniqueness criterion, and Theorem 1.1(a) on finite and infinite chains.
   - `Filtration`, `OperatorGlauberAndLanczosFiltration`, `ProductState`, `ProductStateDerivation`, `ProductStateMultiSite`, `ProductStateLambdaMSS`, `Theorem11bConcrete`, `Milestone1CoreRemediation`, `Milestone1Majorana`, `EndToEndTheorems`, and `ConcreteEndToEndWiring` prove Proposition 4.1, Lemma 4.2, Proposition 4.3, and Theorem 1.1(b).

3. **Spectral Decay, Dyck-Path Comparison, and Complex-Time OTOC Analyticity (Section 5)**
   - `CausalExpansion`, `CausalNormBounds`, `SpectralDyck`, `LanczosMoments`, `MeixnerMomentIdentity`, `SpectralMeasure`, `VitaliAnalytic`, `ThermodynamicKMS`, `Milestone2AnalyticFoundations`, `Milestone2SpectralAndVitali`, `Theorem12Concrete`, `TimeOrderedOTOC`, `ConcreteSpectralStrip`, `ConcreteOTOCStrip`, and `AnalyticStripAndSmearing` prove Lemma 2.1, Lemma 5.1, the $\eta = 1$ Meixner $\mathrm{sech}$ moment identity, Vitali normal-family convergence, and Theorem 1.2(a)–(c).

4. **High-Temperature Cluster Expansion, Reverse Poincaré, and Chaos Bounds (Sections 6–7 and Appendix A)**
   - `PolymerTrees`, `KoteckyPreiss`, `ConcreteCombinatorics`, `PolymerExpansionConcrete`, `HighTempPolymerZ`, `ProductExpCumulant`, `HighTempCumulant`, `ClusterCumulantAndDecoupling`, and `MultiSiteConditioningAndPolymers` prove Lemmas A.1–A.3, Kotecký–Preiss convergence, and Lemma 6.3 (with `EntropicDecoupling` using the variational route via `HighTempCumulant` and `ProductExpCumulant` providing the standalone Eq. 6.3 product-exponential bound).
   - `GlauberDecoupling`, `DepolarizedFrame`, `HighTempConditioning`, `HighTempReversePoincare`, `Lemma72Concrete`, `HighTempParams`, `HighTempSharpBounds`, `ShiftedThermalSize`, `MultiSiteCommutator`, `ShiftedCommutatorAndThm13c`, `EntropicDecoupling`, `HighTempChaosBound`, `HighTempChaosFull`, `AllTimeLiebRobinson`, `Cor65LatticeBound`, `Milestone3Bridges`, and `Milestone3Sections678` prove Lemma 6.1, Propositions 6.2 and 6.4, Corollary 6.5, Lemmas 7.1–7.3, and Theorem 1.3(a)–(c).

5. **All-Temperature Regimes (Section 8)**
   - `ArakiOneDim`, `Araki1DConcrete`, and `ArakiOneDimAllTemp` prove the 1D finite-range complex-time expansional bound and Proposition 8.1.
   - `ClassicalIsing` and `ClassicalIsingConcrete` prove Lemma 8.2 and Proposition 8.3.

6. **Structural Necessity, Double-Well Tunneling, and Packaging (Section 9 and Appendix B)**
   - `StructuralNecessity`, `Milestone4StructuralNecessity`, `Milestone4Section9AppB`, `SpectralSmearingAndDoubleWell`, `GaussianSmearingBridge`, `BimodalExact`, `BimodalFullRank`, `DoubleWellTunneling`, `DoubleWellKrylovLimit`, and `Section9EndToEnd` prove Proposition 9.1(1)–(3) and Lemma B.1.
   - `MainTheoremPackaging`, `TightenedTheoremPackaging`, `LatticeAndAsymptoticExtensions`, and `AuditRemediation` assemble the headline statements, Majorana extensions, lattice Corollary 6.5 instantiation, eigenvalue simplicity, extended-real asymptotic bounds, and tightened OTOC/Lyapunov endpoints.

7. **Verification**
   - `SanityChecks` instantiates the main theorems on small concrete systems ($N = 2, 4$, $D = 4$, $r = 2$).
   - `AuditAxioms` prints axiom dependencies for 356 declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), 21 locked concrete headline statements (`Challenge.lean`), and proofs (`Solution.lean`) checked by `lake comparator`.
