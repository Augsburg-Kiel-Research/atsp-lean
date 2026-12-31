# Third-party notices

## Exact homogeneous feasibility

[Binary rounding for the weighted tree augmentation Cut LP](https://github.com/Alimi-Moemke-Research/wtap-lean/tree/6df0fc79ac653f3561065491e1ebe4af4421e2c4/Uniform/Frontier), by Morteza Alimi, Jarosław Byrka and Tobias Mömke, is distributed under [Apache-2.0](https://github.com/Alimi-Moemke-Research/wtap-lean/blob/6df0fc79ac653f3561065491e1ebe4af4421e2c4/LICENSE). This repository includes the [license text](LICENSE).

The files in [ATSP/Runtime/Hom](ATSP/Runtime/Hom) adapt the exact homogeneous solver at that revision. We grouped the relevant parts, removed WTAP-specific interfaces and diagnostic commands, and adjusted imports, scopes and proofs. The original WTAP namespace identifies the adapted results. The table gives the upstream module names under `Uniform/Frontier`.

| Local file | Source modules |
| --- | --- |
| Kernel.lean | AlternativeMatrix, AlternativeMargin, Alternative, HomCore, HomDecisionMath and HomPruneMath. The shared definitions and lemmas come from Interface, FeasibleSpec, Compress, Codec, Rank, BreaksTime, LPOrder, DecisionInput, Prune and PruneTime. |
| Projection.lean | Projection, ProjectionTime, LinearField, First, RescaleCore and RescaleSpec |
| Separator.lean | Inner, InnerSpec, InnerTime, OuterScale, OuterLoop, OuterTime and Outer |
| Solver.lean | HomDecisionMatrix, HomDecision, HomPrune, HomPruneSpec, HomRecoveryMath, HomRecoveryLinear and HomSolve |

## Lean dependencies

The [Lake manifest](lake-manifest.json) pins dependencies. Their source and license files remain with the upstream packages. See [DEVELOPMENT.md](DEVELOPMENT.md) for the roles of the imported libraries.

## Polynomial time on encoded data

The original ten modules under [ATSP/Machine](ATSP/Machine) adapt the generic parts of the
[uniform storage allocation formalization](https://github.com/Augsburg-Kiel-Research/sap-lean/tree/9aa75ab745901ca9045f80d2f3918f0e012fb70d/SAP)
by Klaus Jansen and Tobias Mömke, released under
[Apache-2.0](https://github.com/Augsburg-Kiel-Research/sap-lean/blob/9aa75ab745901ca9045f80d2f3918f0e012fb70d/LICENSE).
The adapted Runtime modules retain their upstream filenames. RuntimePairs.lean extends these modules with ordered products and selection. Argmax.lean
derives from QuantitativeTimeArgmax.lean. We changed the namespace,
replaced storage-specific imports with direct library imports, and isolated
the generic theorems from the scheduling algorithms.

The witness tables follow the method used by Klaus Jansen and Tobias Mömke
in the [dynamic storage allocation implementation](https://github.com/Augsburg-Kiel-Research/dsa-lean/blob/d91880968451c3901c3727b8f514c1f8eb134efd/DSA/SweepTapeRun.lean).
The ATSP implementation keeps directed paths and charges their costs in
the original metric. The DSA and SAP developments both use the same
multitape model from CSLib Frontier.
