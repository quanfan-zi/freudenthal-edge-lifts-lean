# Freudenthal edge lifts in Lean 4

This repository accompanies the paper [**The Scott-Vogelius element is inf-sup stable on Freudenthal meshes for $k \ge 4$**](https://arxiv.org/abs/2609.25690) by Siqi Ding, Pingbing Ming, Haijun Yu, and Quanfan Zhu (arXiv:2609.25690). The paper proves inf-sup stability of the three-dimensional Scott-Vogelius element on Freudenthal meshes for every velocity degree $k \ge 4$ through explicit local lifting operators and moment repairs.

Formalization of the algebraic and local geometric properties of polynomial edge lifts and moment repairs on seven Freudenthal reference configurations.

The code uses actual Cartesian vector polynomials, convex-hull tetrahedra, ordinary polynomial divergence, and Lebesgue cell integrals.

## Main results

| Entry point | Result |
| --- | --- |
| [Lemma4_1](LeanProject/Lemma4_1.lean) | Quartic preliminary lifts for compatible cubic endpoint-zero edge data. |
| [Lemma4_2](LeanProject/Lemma4_2.lean) | Higher-order lifts with degree and exact edge-star support, for k >= 5. |
| [Theorem4_3](LeanProject/Theorem4_3.lean) | Preliminary lifts for k >= 4, including all required edge traces and zero total moment. |
| [Section4_4](LeanProject/Section4_4.lean) | Quartic moment repair and corrected fields with zero moment on every cell. |
| [Lemma4_5](LeanProject/Lemma4_5.lean) | Quintic domino repair using chain prefix sums, for k >= 5. |
| [Theorem4_7](LeanProject/Theorem4_7.lean) | Corrected reference edge operators for all seven configurations and every k >= 4. |

The full compatible polynomial input space is formalized, together with its unique endpoint/remainder decomposition. Outputs satisfy degree bounds, agreement on cell intersections, zero outer boundary values, the stated support conditions, and the required divergence traces and moments.

## Scope

These are the algebraic and local geometric versions of the results. Sobolev-space identification, norm estimates, global mesh assembly, and the full-space rank-deficiency assertion in Remark 4.6 are outside the current formalization. The higher-order implementation proves the required properties; equality with every displayed formula in the manuscript is not asserted. Fixed ambient patches and explicit support predicates represent the smaller preliminary and edge-star supports.

## Build

The project is pinned to **Lean 4.30.0** and **Mathlib v4.30.0**. With Lean's `elan` toolchain manager available, run:

```sh
git clone https://github.com/quanfan-zi/freudenthal-edge-lifts-lean.git
cd freudenthal-edge-lifts-lean/LeanProject
lake exe cache get
lake build
```

The Lake project lives in `LeanProject/`. Its `srcDir := ".."` preserves the existing `LeanProject.*` module names. Dependency versions are recorded in `LeanProject/lake-manifest.json`.

Each main entry point includes `#print axioms` commands. The verified main theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`; the active sources contain no `sorry`, `admit`, additional project axioms, or `native_decide`.

## Source layout

- `LeanProject/QuarticLiftRepair.lean`: geometric, polynomial, divergence, trace, and moment definitions.
- `LeanProject/QuarticProof/`: concrete quartic constructions and their proofs.
- `LeanProject/AlgebraicProof/`: polynomial decomposition, all-degree lifts, integral identities, domino chains, and final operator properties.
- [Chinese project guide](LeanProject/README.md): detailed theorem index and proof-module map.

The repository contains source and documentation only. Build caches, downloaded dependencies, local toolchains, and manuscript files are excluded.
