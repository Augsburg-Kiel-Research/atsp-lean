# Approximating asymmetric tours and paths in Lean

[Paper](https://hexagonmath.org/2612.12539v1) · [Main theorems](Solution.lean) · [Proof guide](DEVELOPMENT.md) · [Build instructions](#build-and-check) · [CI results](https://github.com/Augsburg-Kiel-Research/atsp-lean/actions/workflows/lean.yml) · [Citation](CITATION.cff)

This repository formalizes the three main theorems of Klaus Jansen, Tobias Mömke and Corinna Wambsganz, [*Approximating asymmetric tours and paths*, Hexagon 2612.12539v1](https://hexagonmath.org/2612.12539v1). All section and result numbers refer to that version.

**Lean proves all three approximation bounds and deterministic polynomial time and space in the binary input length.** The proofs cover zero-cost instances and the finite-size improvement. For each fixed rational $ε>0$, one path meets both path bounds.

| Target | Comparison for a directed rational metric | Status |
| --- | --- | --- |
| Theorem 1 | Tour cost at most $5.664071 P$, with the finite-size bound $\min\{\lfloor\log_2 n\rfloor,5.664071-7.755/n\}P$ for $n\ge 2$ | Bound and running time proved |
| Theorem 2 | For fixed rational $\varepsilon>0$, path cost at most $(5.664071+\varepsilon)\mathrm{OPT}_{s,t}$ | Bound and running time proved |
| Theorem 3 | Path cost at most $8.995130 P_{s,t}$ | Bound and running time proved |

Here $P$ and $P_{s,t}$ are the values of the circulation and path relaxations. Lean proves the same bounds for rational and real arc amounts. The path endpoints are prescribed. Each machine receives just the vertex count, the endpoints and the row-major matrix of rational costs. It outputs the internal vertices in traversal order. The root is given twice for tours.

## Machine statements

The three statements in [Solution.lean](Solution.lean) quantify over deterministic multitape machines. Each machine works for every admissible input size. Both its time and its space are bounded by polynomials in the number of input bits.

| Declaration in ATSP.Palomar | Result | Main proof |
| --- | --- | --- |
| `binaryTour` | Full finite-size tour bound for $n\ge 2$ | [PlanTime.binary_tour](ATSP/Runtime/PlanBinary.lean) |
| `binaryPath` | One path with both guarantees, for each fixed $ε>0$ in $\mathbb{Q}$ | [ReturnTime.binary_path](ATSP/Runtime/ReturnTimeBinary.lean) |
| `binarySharp` | Path LP bound without an accuracy parameter | [ReturnTime.binary_sharp](ATSP/Runtime/ReturnTimeBinary.lean) |

The statements use the cost of the same list that the machine writes. The input contains no LP solution or advice. The [binary tour-to-path reduction](ATSP/Runtime/PlanBinary.lean) also proves Theorem 2 separately. These are machine existence and correctness proofs. The repository does not distribute a compiled solver.

## Checked results

Import [ATSP](ATSP.lean). The definitions in [Basic](ATSP/Basic.lean) allow asymmetric and zero costs, use outflow minus inflow, and impose no unit degree constraint on a circulation.

| Lean declaration | What it proves |
| --- | --- |
| [ATSP.RealLP.finite_tour_spec and joint_bound](ATSP/Real/Bounds.lean) | The finite-size tour algorithm and the simultaneous path guarantee compete with every real LP solution. Costs remain rational. |
| [ATSP.RealLP.binary_optimum](ATSP/Real/Optimum.lean) | One multitape machine computes a rational point attaining the real LP optimum in polynomial time and space, for both tours and paths. |
| [ATSP.Runtime.Flat.binary_primal](ATSP/Runtime/FlatMachine.lean) | Starting from a binary directed metric and two vertices, one multitape machine computes an optimal rational circulation for equal terminals and an optimal rational path LP solution otherwise. Time and space are polynomial in the input length. |
| [ATSP.Runtime.Pricing.binary_prices](ATSP/Runtime/PriceMachine.lean) | Starting from a binary metric, solve both LPs and output the two answer vectors and the complete sparse price table. The table has at most $n^2$ entries. |
| [ATSP.Runtime.Halving.binary](ATSP/Runtime/AssignmentTime.lean) | Compute the logarithmic tour in polynomial time and space, including the assignments, active sets, Euler traversal and shortcut. |
| [ATSP.Runtime.DP.binary_transfer](ATSP/Runtime/DPBinary.lean) | A polynomial-time tour routine with fixed factor $α ≥ 1$ gives a polynomial-time prescribed-path routine with factor $α+ε$ for each fixed rational $ε > 0$. The bound includes all subset calls. |
| [ATSP.Runtime.Process.Journal.run_time](ATSP/Runtime/VisitRun.lean) | Implement the adaptive schedule given a polynomial-time walk selector. First visits determine the exact split vectors without storing a table indexed by all subsets. |
| [ATSP.Runtime.numberedSharpPath_spec](ATSP/Runtime/ReturnJoint.lean) | Compute the path of Theorem 3 and prove its bound against every rational or real feasible path flow. |
| [ATSP.Runtime.Return.joint_spec](ATSP/Runtime/ReturnJoint.lean) | Apply the two improvement steps with a subset tour solver satisfying the tour LP bound. Both guarantees hold for the resulting path. |
| [ATSP.Runtime.PathPack.run_spec](ATSP/Runtime/PathPair.lean) | From a numbered metric and distinct endpoints, compute an optimal path LP point, compatible prices and the two price-disjoint interval paths of Lemma 13, including both bounds in (27). |
| [ATSP.Runtime.MetricTape.compute](ATSP/Runtime/Numbered.lean) | Use the tour branch for equal endpoints and the path reduction for distinct endpoints. The output fits within the input length. |
| [ATSP.Runtime.finiteTour_spec](ATSP/Runtime/FiniteTour.lean) | The actual tour returned on a numbered instance with at least two vertices meets the full finite-size coefficient. |
| [ATSP.Runtime.logarithmicTour_spec](ATSP/Runtime/AssignmentTour.lean) | Compute loopless covers by minimum-cost assignment. [AssignmentBudget](ATSP/Runtime/AssignmentBudget.lean) bounds the aggregate solver instruction count. |
| [ATSP.Runtime.largeTour_spec](ATSP/Runtime/LargeTour.lean) | Search a polynomial list of pairs and triples of [interval routes](ATSP/Runtime/SeedRoutes.lean) for a [seed](ATSP/Runtime/SeedSearch.lean) satisfying (23), then round with the same prices. |
| [ATSP.Runtime.MetricTape](ATSP/Runtime/MetricTape.lean) | Encode the input and answer across all vertex counts. Bound the dimension, capacities, coefficient widths and Hamiltonian output by the binary input length. |
| [ATSP.Runtime.Tape.binary_optimizer](ATSP/Runtime/TapeOptimum.lean) | Maximize a signed rational linear objective in polynomial time and space. The flag distinguishes a maximizing point from absence of a maximizer. |
| [ATSP.Runtime.Tape.binary_solver](ATSP/Runtime/TapeMachine.lean) | One multitape machine solves signed rational inequalities in polynomial time and space. Includes clearing denominators, constructing the bounded homogeneous system and decoding the signed vector. |
| [ATSP.Runtime.solvePath_spec](ATSP/Runtime/SolvePath.lean) | The prescribed-path algorithm invokes the ordered tour solver on its subsets. Its path meets the Theorem 2 bound for every positive rational tolerance. |
| [ATSP.Runtime.solveTour_spec](ATSP/Runtime/SolveTour.lean) | Given a full vertex list and an LP ordering convention, the returned tour costs at most 5.664071 times every feasible circulation cost. |
| [ATSP.Runtime.Gate.factory](ATSP/Runtime/GateFactory.lean) | Construct the active and stopped local plans from the winning trial. [Exact tariffs](ATSP/Runtime/GateCompare.lean) preserve the fractional budget. |
| [ATSP.Runtime.OfferLP.solve_spec](ATSP/Runtime/OfferSolve.lean) | Decide a branch of the local plan LP, returning the actual gate amounts when feasible. |
| [ATSP.Runtime.Compile.binary_solver](ATSP/Runtime/CompileTime.lean) | Bound time and space for the circulation solver starting from the compiled minimum-cost flow matrix, with parameters for the original graph and bit bounds. |
| [ATSP.seed_bound](ATSP/SeedBound.lean) | Proposition 3, equation (22), with maximum internal toll, exact scale product for the new witness, and local coefficient $3.585+10^{-8}$. |
| [ATSP.Runtime.Process.deletions_spec](ATSP/Runtime/Deletions.lean) | Starting with the metric, a nonempty seed set and complete orders, compute the adaptive schedule. Every selected walk stays valid after the subtree adjustments. |
| [ATSP.Runtime.Pivot.adequate](ATSP/Runtime/Generate.lean) | The computed special-walk list meets the polynomial size bound and contains a successful candidate whenever the certificate excludes failure. |
| [ATSP.Runtime.Pivot.lists_spec](ATSP/Runtime/Lists.lean) | Compute the two path lists of Lemma 6 with one LP call per pivot. |
| [ATSP.Runtime.Flow.binary_solver](ATSP/Runtime/FlowSolver.lean) | A deterministic multitape machine solves the compiled minimum-cost flow instance in polynomial time and space. Restoring the labelled circulation gives an optimum. |
| [ATSP.Runtime.Initial.tour and path](ATSP/Runtime/Initial.lean) | Two LP calls compute an optimal primal solution and compatible prices for either relaxation. [Output size](ATSP/Runtime/BoxSizeInitial.lean) bounds the actual results. |
| [ATSP.Runtime.Reach.locate_spec](ATSP/Runtime/Owner.lean) | Compute the next maximal block and its owner using two searches and the active shore list. |
| [ATSP.Runtime.Paths.compact_test](ATSP/Runtime/Needs.lean) | Decide when the block needs a special walk, using [shortest paths](ATSP/Runtime/Shortest.lean) and [compact toll sums](ATSP/Runtime/Sparse.lean). |
| [ATSP.Runtime.Paths.interval_spec](ATSP/Runtime/NormalizeBlocks.lean) | Construct a simple interval walk inside the selected block. |
| [ATSP.Runtime.SplitLP.ready](ATSP/Runtime/SplitLP.lean) | Compute the initial split at an opened region with a signed inequality solver. |
| [ATSP.Runtime.BoxLP.solve_spec](ATSP/Runtime/BoxAnswer.lean) | Decide feasibility of signed rational inequalities and recover a solution by calling the [multitape kernel solver](ATSP/Runtime/Hom/Solver.lean). [BoxTape](ATSP/Runtime/BoxTape.lean) bounds the encoded query length. |
| [ATSP.Runtime.SeedLP.solve](ATSP/Runtime/SeedLP.lean) | Given an exact inequality solver, compute the maximum internal circulation of Proposition 3 with two rows per arc and two per vertex. |
| [ATSP.Path.Rooted.compulsory_path](ATSP/Path/Compulsory.lean) | Proposition 4 with the two compulsory returns compared before rounding, giving the factor $19/2$. |
| [ATSP.Prices.Compact.after_initial](ATSP/Runtime/PriceSolve.lean) | A second compact LP recovers strongly connected laminar prices from any optimal initial LP answer, using at most $n^2$ level sets. |
| [ATSP.Runtime.Compact.low_solver](ATSP/Runtime/Compact.lean) | One compact feasibility LP gives the simultaneous adjustment of Lemma 3. |
| [ATSP.path_bound and ATSP.joint_bound](ATSP/Joint.lean) | Theorem 3 and Appendix I.7. One prescribed path satisfies both path guarantees. |
| [ATSP.Path.Short.equal_ports](ATSP/Path/Sharp.lean) | Proposition 6, the 9.188194 bound with equal participation. |
| [ATSP.Reduction.polynomial_execution](ATSP/Reduction/Polynomial.lean) | Polynomial bound for fixed accuracy on the counted operations of the reduction, including calls to a supplied solver. |
| [ATSP.finite_tour_bound and ATSP.tour_bound](ATSP/Approximation.lean) | A single Hamiltonian tour satisfies the Theorem 1 bound against every feasible LP point. |
| [ATSP.prescribed_bound](ATSP/Approximation.lean) | The path produced by the reduction with a choice of subset tours meets the Theorem 2 bound against every spanning walk. |
| [ATSP.Reduction.algorithm_of_lp](ATSP/Reduction/Algorithm.lean) | The tour-to-path algorithm uses a supplied tour solver, the input enumeration, endpoints and accuracy. |
| [ATSP.Scaled.Observation.uniform](ATSP/Scaled/Uniform.lean) | Connectivity at a common scale for both tours and paths, with marked entry and exit balance and both reservation sides. |
| [ATSP.Path.Rooted.scale_two_path](ATSP/Path/Double.lean) | The 9.25 path LP bound, with two distinct prescribed endpoints. |
| [ATSP.Deletion.scale_two_tour](ATSP/Deletion/Six.lean) | The factor-six tour bound, including the two rounded orientations, connectivity and shortcutting. |
| [ATSP.Cover.logarithmic](ATSP/Cover/Finite.lean) | For any finite directed metric and any root there is one tour bounded by $\lfloor\log_2 n\rfloor$ times every feasible circulation cost. |
| [ATSP.Cover.through_63_tour](ATSP/Cover/Small.lean) | The logarithmic term yields the full numerical guarantee of Theorem 1 for $2\le n\le 63$. |
| [ATSP.exists_min_cycleCover](ATSP/Split/Cover.lean) | Lemma 9 with a minimum-cost loopless cycle cover on each subset. The proof uses assignment prices and independent flows. |
| [ATSP.Prices.tour and ATSP.Prices.path](ATSP/LP/Optima.lean) | Both relaxations admit optima with laminar prices on strongly connected tight shores. |
| [ATSP.Rank.exists_labelled_split](ATSP/Network/RankQuotient.lean) | Lemma 1 lifts the forward and complementary reverse split to the original labels. |
| [ATSP.Subtree.adjust](ATSP/Network/Excursion.lean) | Lemma 3 with all divergences and all entries outside the block fixed. A single split handles every subset. |
| [ATSP.Deletion.ordinary and Schedule.identity](ATSP/Deletion/Schedule.lean) | A sequence of simple diameter-pair walks satisfies (3). The number of steps is at most the initial number of unvisited vertices. |
| [ATSP.Cover.Interval.priced_seed](ATSP/Cover/Routes.lean) | For $n\ge14$, a closed support walk with at most $3n$ arcs gives (23) for an optimal LP solution. |
| [ATSP.Network.euler_spec](ATSP/Network/Euler.lean) | Directed Euler traversal with exact arc counts for balanced input or prescribed endpoints. |
| [ATSP.tourFeasible_iff_rootFlows](ATSP/LP/RootFlows.lean) | For any fixed root, independent rational unit flows to the other vertices replace all nontrivial cut inequalities in (1). |
| [ATSP.pathFeasible_iff_closePath](ATSP/LP/Path.lean) | For distinct terminals and nonnegative amounts, adding one artificial return unit turns (2) into (1) in both directions. |
| [ATSP.Network.round](ATSP/Network/Rounding.lean) | A feasible rational circulation with integral lower and upper bounds admits an integral circulation of no greater signed rational cost. Parallel arcs have distinct labels. |
| [ATSP.shortcut_spec](ATSP/Shortcut.lean) | A spanning walk can be shortened to a Hamiltonian path or anchored tour while preserving its endpoints. |
| [ATSP.Certificate.infeasible](ATSP/Certificate/Affine.lean) | A nonnegative row combination with positive minimum on the unit box rules out a simultaneous solution. |
| [ATSP.Certificate.PathBound.combine](ATSP/Certificate/PathBound.lean) | The inequalities in Appendix I.6 imply the stated numerical factor, including at zero LP value. The graph inequalities are discharged in the path proof. |

[Path.path_plans](ATSP/Path/Candidates.lean) bounds the two path return plans. [Path.Rooted.path_of_scaled](ATSP/Path/Double.lean) reduces the 8.995130 guarantee to a weighted family of scaled regional networks. [Short.selection](ATSP/Path/SelectPath.lean) supplies the required scale and orientation. [Reduction.Transfer](ATSP/Reduction/Transfer.lean) proves the improvement step using the bounded-width decomposition of [Lemma 12](ATSP/Reduction/Geometry.lean).

## Algorithms on numbered vertices

For a metric `c : DirectedMetric (Fin n)`, the following declarations give the actual output list. The endpoint arguments are implicit in the underlying walk convention, so the returned list contains the intermediate vertices.

| Call | Correctness theorem | Bound |
| --- | --- | --- |
| [Runtime.finiteTour c r](ATSP/Runtime/FiniteTour.lean) | `Runtime.finiteTour_spec` | $\min\{\lfloor\log_2 n\rfloor,5.664071-7.755/n\}P$ for $n\ge 2$ |
| [Runtime.numberedTour c r](ATSP/Runtime/SolveTour.lean) | `Runtime.numberedTour_spec` | $5.664071 P$ |
| [Runtime.numberedPath c s t ε](ATSP/Runtime/SolvePath.lean) | `Runtime.numberedPath_spec` | $(5.664071+\varepsilon)\mathrm{OPT}_{s,t}$ for distinct endpoints and positive rational accuracy |
| [Runtime.numberedSharpPath c s t](ATSP/Runtime/ReturnJoint.lean) | `Runtime.numberedSharpPath_spec` | $8.995130 P_{s,t}$ for distinct endpoints |

The LP orders are derived from the numbered vertices. Each subset tour uses the restriction of the same order. These algorithms prioritize a checkable derivation. The dense matrices and the theoretical solver have very high overhead even on small instances.

The [sharp path algorithm](ATSP/Runtime/ReturnSolve.lean) rounds both return plans and compares the resulting paths. The [joint construction](ATSP/Runtime/ReturnJoint.lean) uses that path as the initial solution for two improvement calls. The [proof guide](DEVELOPMENT.md) traces the time bounds from the input through the final shortcut.

## Numerical witness

The Hexagon v1 source archive lacked the numerical attachment described in Appendix M. We generated a [replacement witness](certificates/tour/README.md) with the same number of intervals and pivot combinations. The parameters and multipliers differ. Both evaluation modes of the independent Python checker agree on all 6,975 rational inequalities.

The default build includes the full [kernel proof of Proposition 2](ATSP/Certificate/Tour/Application.lean). It checks 279 scale rows, 49 pivot combinations and 25 affine cases per row. The [71 generated Lean sources](ATSP/Certificate/Tour/Replay) are already in the repository. No Python process or external solver is needed by Lean.

## Verification and citation

[Challenge.lean](Challenge.lean) states the 18 Palomar targets in [comparator.json](comparator.json) using Mathlib and CSLib. Only this statement file contains deliberate `sorry` placeholders. [Solution.lean](Solution.lean) proves the same statements independently. The [formalization metadata](formalization.yaml) describes the scope of the comparison and where the proofs differ from the paper.

Please cite the [Hexagon paper](https://hexagonmath.org/2612.12539v1) and the version of the Lean formalization you use. [CITATION.cff](CITATION.cff) gives the bibliographic details. The [Zenodo metadata](.zenodo.json) identifies the software as a supplement to the paper.

## Build and check

Install Git, [Elan](https://github.com/leanprover/elan) and Bash. To check the formalization from a fresh checkout, run

```bash
git clone https://github.com/Augsburg-Kiel-Research/atsp-lean.git
cd atsp-lean
lake exe cache get ATSP Solution Challenge
./verify.sh
```

The optional cache step fetches only the Mathlib dependencies of the library and the two comparison modules. The first build includes all 70 numerical batches and can take over an hour. On a memory-constrained machine, set `export LEAN_NUM_THREADS=2` first.

The script runs `lake build`, [regression examples](Tests.lean) and an [axiom audit](Audit.lean) that imports private declarations too. It rejects dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`.

To compare the 18 statements and replay their proofs on a supported Linux host, run

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

Use the committed [toolchain](lean-toolchain) and [manifest](lake-manifest.json). The only direct Lake dependency is CSLib Frontier. Import individual modules to keep builds small.

## License

The code in this repository is licensed under [Apache 2.0](LICENSE). The [third-party notices](THIRD_PARTY.md) describe the adaptations from WTAP and SAP and the use of the DSA witness-table method. Upstream dependencies retain their own licenses. The manuscript is hosted separately on Hexagon.
