# Proper harmonic circle colourings of cubic graphs assembled from Wheatstone networks

Filip Majchrzak · [ORCID](https://orcid.org/0009-0007-3475-8900) · SAPIO MORPHEUS

[Statement](harmonic/Challenge.lean) · [Proof entry point](harmonic/Solution.lean) · [Source paper and checks archive](https://doi.org/10.5281/zenodo.25027772)

Theorem 9.37, in the explicit normal form of Remark 9.41, gives a proper harmonic circle colouring for a recursively defined family of cubic graphs. The Lean theorem is `PalomarHarmonic.phc_cubic_rat`.

Start with four named vertices. Replace each of the six edges by a chain. A **chain** is either a wire or a wire followed by a piece and a further chain. A **piece** is a diamond with ports *x*, *y* and middle vertices *a*, *b*. Its five links *xa*, *xb*, *ab*, *ay*, *by* are chains in their own right. Each occurrence has its own internal vertices. At the root, chain 12 must contain a piece. The other five chains, in order 13, 14, 34, 32, 42, may be wires. The order fixes how the ports attach. The resulting edges are undirected.

Every graph built this way is simple, every vertex has degree three, and rational labels *c(v)* exist with both properties below.

- Across every edge *uv*, the difference *c(u) − c(v)* is nonintegral.
- At every vertex *v*, the sum of *c(v) − c(u)* over incident edges is integral.

Reading the labels modulo one gives the colouring. The [arithmetic argument](harmonic/Wheatstone/Balanced.lean) handles balanced pieces. The [recursive construction](harmonic/Wheatstone/Nested.lean) selects compatible currents and potential differences. The [graph proof](harmonic/Wheatstone/Gluing.lean) glues these witnesses at the ports and checks the edge lists. No input carries a colouring witness.

## Scope and provenance

This comparison is confined to the fixed construction. Transport by arbitrary relabellings and chain reversal, the embedding of rational residues into the real circle and the earlier structural reductions of the paper are separate steps. The submission makes no claim to a formal proof of Theorem 9.38 in full or of the even-clique conjecture.

The [metadata](harmonic/formalization.yaml) and [NOTICE](NOTICE) identify the source, AI contributions and changes. The proof modules come from the original Lean development in the checks archive. The formalisation uses one rational representative per vertex and defines congruence by integrality of differences.

## Reproduction

In the `harmonic` directory with Lean 4.37.0-rc1, run `lake exe cache get` and `lake build Challenge Solution`. The two modules are compiled separately. Only the statement template in Challenge contains a deliberate hole. The Challenge includes the wire colouring definition so Lean generates the same pattern matcher on both sides of the comparison. The Solution invokes the proof in `Wheatstone.Net.RootK4.phc_cubic` over the rationals. For Palomar, use `comparator.json` with the full verification workflow. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

[Creative Commons Attribution 4.0 International](LICENSE)
