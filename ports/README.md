# Two-port substitution and inverse currents

[Filip Majchrzak](https://orcid.org/0009-0007-3475-8900) · [Paper, v1.1](https://doi.org/10.5281/zenodo.24497700) · [Statements](Challenge.lean) · [Solution](Solution.lean)

A tiny current in a resistor network is easy to multiply away in a formal
calculation but hard to realize in a new network with few edges. The question
here is how a sequence of actual resistor substitutions behaves. This is of
interest in extremal graph theory and in the study of squared rectangles,
where an edge current represents a square side after normalization.

## Five statements

1. **Möbius response.** Delete an observed edge e and solve the open network
   under two unit feeds, one across the ports and one across the endpoints of
   e. Let S and P be the respective voltage differences across those pairs and
   Q the voltage across e from the port feed. These two solutions are hypotheses.
   For distinct ports and positive resistances off e, replacing e by resistance
   r > 0 admits a solution with port voltage (Sr + SP − Q²)/(r + P) and signed
   current Q/(r + P). The predicate HasMob records existence for each r and
   positivity of both the numerator of the voltage and the denominator.
2. **Composition.** Replace e by a second two-port with distinct ports. If the
   two responses have matrix and signed scalar data (M, κ) and (M′, κ′), the
   composite admits data (MM′, κκ′). A suitably scaled and translated inner
   potential matches the outer potential at the glued vertices. These
   transmission matrix rules have classical precedents in circuit theory.
3. **Iteration.** Each gadget has unit resistance off the marked edge, distinct
   ports and a response law. Assume |κ| = 1. Nest k copies around a final unit
   edge, using the first copy as the outermost network. The chain has
   (|E| − 1)k + 1 unit resistors and admits a unit-feed solution. In every
   solution the magnitude on the innermost marked edge is 1/qₖ where qₖ is
   the positive second coordinate of Mᵏ(1,1). The case k = 0 gives one edge.
4. **Conditional growth.** Suppose |E| = m + 1 with m ≥ 1 and M has strictly
   positive entries and determinant one. Suppose also that Λ is at least one,
   exponentially bounded and supermultiplicative on positive integers. The
   additional hypothesis hbridge requires Λ(mk + 1) to dominate the inverse
   current of every such chain. The limit of Λ(n)^(1/n) then exists and is at
   least λ^(1/m), with λ = (tr M + √((tr M)² − 4))/2. A two-term recurrence
   gives growth of the denominators. A Fekete argument provides the limit.
5. **Explicit witness.** The seven-vertex H7 in the Challenge has eleven edges.
   It admits normalized data with matrix rows (83, 94) and (98, 111), positive
   entries, determinant one, and λ = 97 + 56√3. Open-circuit potentials used
   in [the proof](TwoPort/H7.lean) supply the witness.

The application to planar networks with cofacial terminals still requires
proof of the embedding and domination hypotheses. Neither the matrix-tree
interpretation, the tiling equivalence, the transposition theorem, the
converse extremal characterization nor the paper's 23-edge numerical bound
is a claim of this comparison. The H7 witness establishes the circuit data
without asserting planarity.

## Provenance and reproduction

[TwoPort sources](https://github.com/kosza123/flow-certificate-thresholds/tree/62e3bf8e1d246ce3df570215317808881a2dc3ca/twoport/TwoPort) and
[the Fekete lemma](https://github.com/kosza123/flow-certificate-thresholds/tree/62e3bf8e1d246ce3df570215317808881a2dc3ca/PlanarCore/Fekete.lean)
are ported to Lean modules in this project, licensed under Apache-2.0.
Filip Majchrzak directed SAPIO MORPHEUS. An OpenAI agent found H7, Claude
agents prepared the original mathematical development and Lean proofs,
and OpenAI Codex prepared this port. Novelty is unknown. The recorded
review is self-assessment without external peer review.

From this directory use Lean 4.37.0-rc1, run `lake exe cache get` and
`lake build Challenge Solution`. The two modules are checked separately.
Only the statement template has intentional holes. The comparison allows
propext, Classical.choice and Quot.sound, as listed in `comparator.json`.
