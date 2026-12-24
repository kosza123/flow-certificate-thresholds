# Exact tolerance for two network flows

[Filip Majchrzak](https://orcid.org/0009-0007-3475-8900) · [Paper, Theorem 1](https://doi.org/10.5281/zenodo.25027726) · [Statement](Challenge.lean) · [Solution](Solution.lean)

Consider two minimum-cost circulation problems whose solutions must agree on every
observed arc. How much loss relative to their individual optima is necessary to
achieve agreement? The theorem gives the exact answer for the networks built here.
It connects sensitivity of network optimization to electrical currents, a quantity
accessible through a reduced Laplacian.

## What the statement specifies

The input multigraph has vertices numbered from 0 to n and q labelled unit-resistance
edges, with loops and parallel edges permitted. A certificate gives a permutation of
the two ends of each edge in the set of all darts, with one orbit per incident
vertex, face labels equal exactly on the orbits of rotation after flipping, and Euler
characteristic two. The certificate determines the oriented dual. The theorem assumes
connectivity and a nonzero current on edge e for a unit feed from s to t.
In particular s and t must be distinct. The edge orientations in both graphs are
reversed together wherever the original current is negative.

Each edge i has an observed arc joining two private nodes. In network A only the
primal connectors and a return arc from t to s are enabled. Its objective rewards
return flow. Network B enables only dual connectors and charges for observed flow
on e. Both networks retain all observed arcs. All enabled arcs have capacity one
and lower bound zero. Their shared additive tolerance is the least ε admitting a
feasible circulation in each network whose observed flows agree and whose respective
costs exceed the individual optima by at most ε.

## Why the formula holds

[Certificate.lean](PlanarCore/Certificate.lean) derives orthogonality and dual
connectivity from the dart data. The rank count uses the Euler equality to
identify the kernel of the reduced dual incidence matrix with the row space of
the primal matrix. [Network.lean](PlanarCore/Network.lean) proves that a common
observation with return flow r must be r times the nonnegative unit current.
The two cost gaps are then 1 − r and r times the absolute current on e.
Their maximum is smallest when they agree.
[Kirchhoff.lean](PlanarCore/Kirchhoff.lean) computes the signed current as N/D
by the adjugate formula, with D positive. Thus the least tolerance equals
|N|/(D + |N|). [Final.lean](PlanarCore/Final.lean) assembles the proof and
includes a separate worked example on a triangle with a pendant bridge.

The comparison makes no claim about the equivalence of topological planarity
and rotation certificates, the matrix-tree interpretation or minimization over
choices of s, t and e. The result is a special construction. Other network
pairs need not have this threshold.

## Source and verification

This is a module port of [the original proof](https://github.com/kosza123/flow-certificate-thresholds/tree/62e3bf8e1d246ce3df570215317808881a2dc3ca/PlanarCore),
including its mathematical definitions in the freestanding Challenge.
The source is licensed under Apache-2.0. Filip Majchrzak set the objectives
and directed SAPIO MORPHEUS. Claude agents wrote the original Lean development.
OpenAI Codex prepared the module and comparison port. Novelty is unknown.
The recorded review is self-assessment. There is no claim of external peer review.

From this directory use Lean 4.37.0-rc1, run `lake exe cache get` and then
`lake build Challenge Solution`. The two modules are built separately.
The single placeholder in Challenge fixes the statement. Solution invokes
the included proof. The Palomar workflow uses `comparator.json` to compare
the two, allowing only propext, Classical.choice and Quot.sound.
