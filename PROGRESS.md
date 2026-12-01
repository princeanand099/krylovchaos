# Module Inventory

88 library modules under `KrylovChaos/` (87 imported in `KrylovChaos.lean` plus `KrylovChaos/AuditAxioms.lean`), together with standalone comparator modules under `comparator/`.

| Module | Contents |
| :--- | :--- |
| `KrylovChaos.Basic` | `invLocalityScale`, `betaWC`, Catalan and factorial bounds, elementary real inequalities |
| `KrylovChaos.WightmanIsometry` | `wightmanInner`, `jBeta`, Liouvillian self-adjointness, Propositions 2.2–2.3 |
| `KrylovChaos.QubitAlgebra` | `QubitOp`, `pauliString`, `pauliSite`, `partialTraceSite`, `siteSizeOp`, Eq. (2.8) |
| `KrylovChaos.MajoranaAlgebra` | Concrete $2^n$-dimensional Majorana operators, CAR relations, parity grading |
| `KrylovChaos.ManyBodySetup` | Local Hamiltonian sums, support submodules, bimodal state definitions |
| `KrylovChaos.GibbsConstruction` | `hermFunc`, `gibbsPartitionFn`, `gibbsRhoHalf`, `gibbsRhoQuarter`, `heisenbergEvol` |
| `KrylovChaos.SupportAndDualFrame` | `supportedOn`, operator norm `opNorm`, single-site dual frame algebra |
| `KrylovChaos.WightmanProjectors` | `lemma_4_2_operator_thermal_size_truncation`, operator-level Wightman projection bounds |
| `KrylovChaos.OperatorBridges` | Algebraic bridges between abstract and concrete operator spaces |
| `KrylovChaos.KrylovTail` | `charU`, `charTheta`, Lemma 3.1, finite-chain and Fatou Krylov tail and complexity bounds |
| `KrylovChaos.CarlemanJacobi` | `carleman_deficiency_zero`, Carleman uniqueness for tridiagonal Jacobi operators |
| `KrylovChaos.JacobiSemigroup` | Finite-truncation unitary propagator and ODE generation on `Fin (Nmax + 1)` |
| `KrylovChaos.InfiniteChainLimit` | Convergence of finite-truncation Krylov wavefunctions to the infinite-chain solution |
| `KrylovChaos.Milestone1InfiniteChain` | Infinite-chain ODE satisfaction, normalization, and Carleman uniqueness |
| `KrylovChaos.InfiniteChainUnconditional` | `theorem_1_1a_infinite_chain_complete`, `theorem_1_1a_infinite_chain_complete_ereal` |
| `KrylovChaos.Filtration` | `prop_4_1_krylov_filtration`, `lemma_4_2_thermal_size_truncation`, `theorem_1_1b_static_reduction` |
| `KrylovChaos.OperatorGlauberAndLanczosFiltration` | Concrete Lanczos filtration containment and operator-level Glauber identities |
| `KrylovChaos.ProductState` | `prodSigma`, `prodQ`, `singleSiteM`, `prop_4_3_product_state_static_bound` |
| `KrylovChaos.ProductStateDerivation` | Gram–Schmidt Wightman basis and single-site matrix elements for product states |
| `KrylovChaos.ProductStateMultiSite` | Multi-site product-state thermal-size reduction |
| `KrylovChaos.ProductStateLambdaMSS` | `prop_4_3_lambdaMSS_product_state`, `prop_4_3_lambdaMSS_general_product_state` |
| `KrylovChaos.Theorem11bConcrete` | Operator-level Theorem 1.1(b) on `QubitOp N` |
| `KrylovChaos.Milestone1CoreRemediation` | Core Section 2–4 wiring and norm bridges |
| `KrylovChaos.Milestone1Majorana` | Majorana filtration containment and Theorem 1.1(b) |
| `KrylovChaos.EndToEndTheorems` | Early end-to-end packaging of Sections 3–4 |
| `KrylovChaos.ConcreteEndToEndWiring` | Concrete operator-level Proposition 4.1, Lemma 4.2, and exact infinite-chain constant |
| `KrylovChaos.CausalExpansion` | Ordered causal commutator sequences $\mathcal{C}_k(U)$ |
| `KrylovChaos.CausalNormBounds` | `lemma_2_1_causal_norm_sum`, `lemma_2_1_single_site_exp_bound`, `lemma_2_1_r_local_exp_bound` |
| `KrylovChaos.SpectralDyck` | `theorem_1_2a_laplace_identity`, `theorem_1_2a_even_exp_moment`, Lemma 5.1, `theorem_1_2b_lanczos_rate_bound` |
| `KrylovChaos.LanczosMoments` | `jacobiMat`, Dyck-path expansion of tridiagonal matrix moments |
| `KrylovChaos.MeixnerMomentIdentity` | Exact $\eta = 1$ Meixner $\mathrm{sech}$ spectral measure and Euler secant moment identity |
| `KrylovChaos.SpectralMeasure` | `theorem_1_2b_zero_laundering`, `EReal`-valued `theorem_1_2b_liminf_unconditional`, finite-volume Fourier–Stieltjes representation |
| `KrylovChaos.VitaliAnalytic` | `vitali_power_series_convergence`, local uniform convergence of holomorphic families |
| `KrylovChaos.ThermodynamicKMS` | Weak-limit spectral measure bounds and strip analyticity helpers |
| `KrylovChaos.Milestone2AnalyticFoundations` | Parametric integral holomorphy and dominated convergence for spectral strips |
| `KrylovChaos.Milestone2SpectralAndVitali` | Montel/Vitali strip extension and Cauchy derivative estimates |
| `KrylovChaos.Theorem12Concrete` | Concrete finite-volume Theorem 1.2(a)–(b) estimates |
| `KrylovChaos.TimeOrderedOTOC` | `concreteTimeOrderedT`, `concreteOTOC_norm_le_timeOrderedT`, `theorem_1_2c_concrete_eq_1_17` |
| `KrylovChaos.ConcreteSpectralStrip` | `concreteWightmanSpectralMeasure`, `holoStripHalfWidth`, `theorem_1_2a_concrete_family_holoStrip` |
| `KrylovChaos.ConcreteOTOCStrip` | Thermodynamic-limit OTOC strip analyticity |
| `KrylovChaos.AnalyticStripAndSmearing` | `theorem_1_2a_concrete_family_exp_bound`, `theorem_1_2c_general_otoc_strip_complete`, `prop_9_1_part1_infinite_vol_entire` |
| `KrylovChaos.PolymerTrees` | Plane-tree, Cayley root-reversal, and unordered spanning-tree estimates (Lemmas A.1–A.3) |
| `KrylovChaos.KoteckyPreiss` | `polymerZ`, `kpActivity`, `kotecky_preiss_convergence` |
| `KrylovChaos.ConcreteCombinatorics` | Concrete hypergraph tree and Catalan counting (`catalanRec_le_four_pow`) |
| `KrylovChaos.GlauberDecoupling` | Lemma 6.1, Proposition 6.2, and Proposition 6.4 decoupling algebra |
| `KrylovChaos.DepolarizedFrame` | Six-element depolarized projective $2$-design frame (Lemma 7.1) and Theorem 1.3(b) constants |
| `KrylovChaos.HighTempConditioning` | Product-space conditioning bounds for depolarized mixtures |
| `KrylovChaos.HighTempReversePoincare` | Concrete reverse-Poincaré assembly on `QubitOp N` |
| `KrylovChaos.PolymerExpansionConcrete` | Concrete polymer expansion of $\rho_{\beta/2}$ in the depolarized $2$-design basis |
| `KrylovChaos.Lemma72Concrete` | Positive convex separability of $\rho_{\beta/2}$ (Lemma 7.2) and Theorem 1.3(a) |
| `KrylovChaos.HighTempParams` | `highTempBetaWC`, parameter discharge for Lemma 7.2 and Theorem 1.3 |
| `KrylovChaos.HighTempSharpBounds` | `prop_6_2_sharp_r_local_high_temp`, `lemma_2_1_qubit_exp_bound`, `theorem_1_1b_family_concrete_qubit_bounded_s`, `theorem_1_1b_family_majorana_2n_normalized`, `prop_6_4_part2_extended` |
| `KrylovChaos.ShiftedThermalSize` | Three-term decomposition $\mathcal{S}_\beta(A) = \mathrm{I}(A) + \mathrm{II}(A) + \mathrm{III}(A)$ |
| `KrylovChaos.MultiSiteCommutator` | Multi-site causal commutator expansion of $\sigma_i^\alpha(-i\beta/4)$ |
| `KrylovChaos.ShiftedCommutatorAndThm13c` | `theorem_1_3b_otocI_unconditional`, $\mathrm{I}(A) \le 216 (A \mid \mathcal{Q}^{(\beta)} \mid A)_\beta^W$, Theorem 1.3(c) scaffolding |
| `KrylovChaos.HighTempPolymerZ` | Complex-parameter polymer partition function analyticity and Schwarz-lemma bound |
| `KrylovChaos.ProductExpCumulant` | `normalizedTrace_exp_mul_exp_eq_polymerZ`, `lemma_6_3_product_exp_cumulant_bound` (Eq. 6.3) |
| `KrylovChaos.HighTempCumulant` | Combined-exponential cumulant bound used in the variational decoupling route |
| `KrylovChaos.ClusterCumulantAndDecoupling` | Cluster cumulant bridge to background thermal-size concentration |
| `KrylovChaos.EntropicDecoupling` | `gibbs_variational_bound_psd`, `prop_6_4_part2_unconditional` (Eq. 6.7) |
| `KrylovChaos.HighTempChaosBound` | Asymptotic Lyapunov exponent reduction for Theorem 1.3(c) |
| `KrylovChaos.HighTempChaosFull` | `kms_rate_bound_from_thermo_limit_spectral_measure`, `theorem_1_3c_full_with_kms_discharge` |
| `KrylovChaos.AllTimeLiebRobinson` | All-time Duhamel Lieb–Robinson commutator bound |
| `KrylovChaos.Cor65LatticeBound` | `cor_6_5_all_time_eq_6_10` (Corollary 6.5) |
| `KrylovChaos.Milestone3Bridges` | Section 6–8 interface bridges |
| `KrylovChaos.Milestone3Sections678` | Consolidated Section 6–8 theorem assembly |
| `KrylovChaos.MultiSiteConditioningAndPolymers` | `lemma_7_3_part1_eq_7_10`, `lemma_A_3_multiType_connected_polymer_sum_eq_A4`, Majorana Lemma 2.1 and Theorems 1.2(a)–(c) |
| `KrylovChaos.ArakiOneDim` | `araki_1d_entire_expansional`, abstract 1D entire expansional estimate |
| `KrylovChaos.Araki1DConcrete` | Concrete 1D spin-chain causal expansion |
| `KrylovChaos.ArakiOneDimAllTemp` | `araki1DM`, all-temperature 1D imaginary-time norm bound and Proposition 8.1 |
| `KrylovChaos.ClassicalIsing` | `hsPhi`, `lemma_8_2_hubbard_stratonovich_identity`, `prop_8_3_product_bernoulli_reverse_poincare` |
| `KrylovChaos.ClassicalIsingConcrete` | `prodBernoulli`, `glauberDirichlet`, `degreeFiltrationQ`, `prop_8_3_concrete_convex_mixture_reverse_poincare` |
| `KrylovChaos.StructuralNecessity` | Gaussian kernel bound, `prop_9_1_no_linear_lower_bound`, Neumann tail sum |
| `KrylovChaos.Milestone4StructuralNecessity` | Section 9 obstruction helpers |
| `KrylovChaos.Milestone4Section9AppB` | Double-well spectral and Gaussian smearing foundations |
| `KrylovChaos.SpectralSmearingAndDoubleWell` | `wightmanSpectralWeight`, `prop_9_1_wightman_norm_eq_spectral_sum`, double-well Neumann decay helpers |
| `KrylovChaos.GaussianSmearingBridge` | `gaussianSmearBochner_eq_gaussianSmear`, `gaussianSmearBochner_spectral_weight`, normalized geometric-mean bound |
| `KrylovChaos.BimodalExact` | Exact Pauli-basis computation of Eq. (9.1) bimodal operator size |
| `KrylovChaos.BimodalFullRank` | Full-rank perturbation $\rho_\varepsilon = (1-\varepsilon)\rho + \varepsilon I/2^N$ |
| `KrylovChaos.DoubleWellTunneling` | Schur-complement ground-state pair $(\phi_+, \phi_-)$, parity, Eq. (B.1)–(B.2) |
| `KrylovChaos.DoubleWellKrylovLimit` | Explicit 2D Lanczos basis (`doubleWell_lanczos_2d_basis`), $O(E_B^{-2})$ rates, and `prop_9_1_part3_doubleWell_end_to_end_eq_9_3` |
| `KrylovChaos.Section9EndToEnd` | Consolidated Section 9 & Appendix B theorems |
| `KrylovChaos.MainTheoremPackaging` | `iteratedDeriv_holo_eq_spectral_moment`, Theorem 1.2(b)–(c), Theorem 1.3(a), Propositions 8.1 and 8.3 |
| `KrylovChaos.TightenedTheoremPackaging` | `lambdaMSS_eq_sSup_hermitian`, `theorem_1_3b_static_high_temp`, `theorem_1_3b_high_temp_clean`, `theorem_1_3c_sSup_lyapunov_bound`, `prop_9_1_part2_eq91_violates_H2_eventually` |
| `KrylovChaos.LatticeAndAsymptoticExtensions` | `theorem_1_2b_majorana_family_rate_bound`, `cor_6_5_all_time_Zd_lattice`, `doubleWellTridiag_eigenvalues_injective`, `prop_9_1_part1_geom_mean_sqrt_n_normalized_no_b0`, `theorem_1_1a_limsup_rate_bound_nonneg_ereal` |
| `KrylovChaos.AuditRemediation` | `prop_9_1_part1_concrete_2d_otoc_scrambling_window_isLittleO`, `prop_9_1_part1_liminf_zero_from_gaussian_measure_normalized_no_b0`, `theorem_1_2b_from_holoStripHalfWidth_ereal_nonneg_beta`, `theorem_1_2c_concrete_eq_1_15_even_tau`, `theorem_1_2c_general_otoc_strip_tightened`, `theorem_1_3c_unified_complete`, `lemma_8_2_ising_hs_mixture_eq_8_3` |
| `KrylovChaos.SanityChecks` | Instantiation checks on concrete small-volume systems ($N = 2, 4$, $D = 4$, $r = 2$) |
| `KrylovChaos.AuditAxioms` | `#print axioms` audit across 356 declarations |
