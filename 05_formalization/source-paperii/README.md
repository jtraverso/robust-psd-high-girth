# Paper II dependency and new high-girth corollaries

The original Lean sources in `upstream/MatchingPolytope/` are pinned to Paper II at commit `77e713e7bc10c748ca9b82ef9815560de33c54c6`.

`SOURCE_MANIFEST.json` records all 25 Git blob hashes. Each local original was checked against its Git blob hash. The repository's Apache 2.0 license is retained as `LICENSE`.

The project compiles the 12 modules in the required import closure under `formal/paperii-compat/MatchingPolytope/`. The other 13 original modules are retained only in the archive. `formal/PAPERII_COMPAT_MANIFEST.json` identifies both groups. The only changes to those copies are the import replacements in `compat-imports.patch`: the three global imports of Mathlib were replaced with specific imports. No theorem, definition, proof, or mathematical assumption in the imported dependency was changed. The required proof chain with both the original imports and the directed-import version compiled successfully under the project's pinned Lean 4.35.0-rc3 / mathlib revision.

The dependency includes the complete perfect matching and full matching polytope proofs. In particular, `MatchingPolytope.edmonds_matching_polytope` is a theorem with a proof, and `PSDEdmonds.power_convexHull_eq_matchingPolytope` derives the PSD-powered image identity from that theorem and the actual PSD moment and row inequalities. The identity is not supplied as an assumption.

The new project modules are:

- `PSDHighGirth.Graph.GirthConsequences`: girth at least four excludes triangles; an induced graph on fewer than g vertices is acyclic when the ambient girth is at least g.
- `PSDHighGirth.PaperII`: conversion between unordered graph-edge coordinates and the ordered-pair coordinates used throughout the new paper; identification of their full matching polytopes; explicit matrix definition of the powered image and its convex hull identity.
- `PSDHighGirth.DegreeRelaxation`: the degree-only linear relaxation, actual affine inequalities, and the two containments giving relative error at most 1/(g−1), hence at most 2/g.
- `PSDHighGirth.Graph.CubicCounts`: the handshake count of edges and the exact count 5|V|/2 of nonnegativity and vertex-degree inequalities in a cubic graph.
- `PSDHighGirth.PaperIICorollaries`: the powered-image identity and LP approximation together in the same coordinates as the main lower-bound theorems.

For the LP bound, the proof handles odd sets smaller than g by coloring the acyclic induced graph with two colors and charging each internal edge to either side. Larger odd sets are handled by summing vertex-degree constraints and multiplying by (g−1)/g. All graph, parity, counting, and convex-hull steps are proved in Lean.

The final exported declarations have only Lean's standard logical axioms (`propext`, `Classical.choice`, and `Quot.sound`). There are no added axioms, admitted proofs, or external lower-bound hypotheses in these modules.
