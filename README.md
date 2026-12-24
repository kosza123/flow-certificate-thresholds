# Extremal spanning trees for a given edge count

Filip Majchrzak · [ORCID](https://orcid.org/0009-0007-3475-8900) · SAPIO MORPHEUS

[Statement](delta5/Challenge.lean) · [Proof entry points](delta5/Solution.lean) · [Paper and original Lean archive](https://doi.org/10.5281/zenodo.25027732)

Kenyon asked which multigraphs with a given number of edges have the most spanning trees. Fix a nonnegative integer *m* and let *T(m)* be the maximum among finite undirected loopless multigraphs with *m* labelled edges. The number of vertices is free.

1. **Every maximiser has maximum degree at most five.** Parallel edges count separately. The formal argument uses an inverse pinned Laplacian to compare moving an edge and splitting a vertex. At degree at least six, averaging over triples of incident edges forces an improving split if the edge moves fail to improve. See [Stage A](delta5/Delta5/StageA.lean) and [the final argument](delta5/Delta5/Final.lean).
2. **A simple maximiser exists exactly when *m* differs from two and four.** At zero edges a single vertex works. For two edges a pair of parallel edges beats every simple graph. For four edges a triangle with one edge doubled has five trees, exceeding the simple maximum of four. For all *m* at least five the proof removes parallel pairs while preserving optimality. This is an existence statement. Other maximisers may contain parallel edges. See [the reduction](delta5/KStruct/Simple.lean).

A spanning tree is a set of edge labels that connects every pair of vertices and has cardinality one less than the number of vertices. The relation `Conn` uses the reflexive transitive closure of undirected adjacency. Distinct labels distinguish parallel edges. `Tmax` uses the natural-number supremum of all attainable counts. [Delta5/Tmax.lean](delta5/Delta5/Tmax.lean) proves nonemptiness, boundedness by 2ᵐ and attainment. The equalities on labels used by the formal statements are decidable for all finite types.

Both results quantify over all loopless competitors. They leave the planar restriction and the possibility of a stronger degree bound open. No assertions about enumerated small cases are compared. The two declarations in `Solution.lean` invoke `Delta5.degree_le_five_of_maxTrees` and `KStruct.simple_Tmax_iff` using definitions that agree by reduction. Their source theorems have the LaTeX labels `thm:delta5` and `thm:simple`. The paper's remark explains the use of triples in the formal proof for all degrees at least six.

## Sources and review

The project includes the proof development from the structural paper, v2.0.3, which retains the Lean archive v2.0.1. The earlier [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000110&version=1) concerns a different question about a sharp exponential bound. Both projects use the same labelled-edge conventions and matrix-tree machinery. Carles Marín's [Lemmas 6 and 10](https://doi.org/10.5281/zenodo.24561280) are background for the elementary structural restrictions. See [metadata](delta5/formalization.yaml) and [NOTICE](NOTICE) for provenance, AI contributions and limitations. No claim of priority or independent human review is made.

## Reproduction

In the `delta5` directory with Lean 4.37.0-rc1, use `lake exe cache get` and `lake build Challenge Solution`. The two deliberate holes in Challenge are statement templates. Solution contains both proofs. For Palomar use `comparator.json` and the complete submission workflow. Permitted axioms are propositional extensionality, classical choice and quotient soundness.

[Apache License 2.0](LICENSE)
