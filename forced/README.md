# Forced-entry costs under paired uncertainty

This project formalizes Theorem 2 of Filip Majchrzak's
[preprint, version 1.3.0](https://doi.org/10.5281/zenodo.25062010).
It ports the [original Lean proof](https://github.com/kosza123/flow-certificate-thresholds/tree/62e3bf8e1d246ce3df570215317808881a2dc3ca/forced-entry-costs/lean)
to Lean 4.35.0 and adds a comparison statement.

A path uses each arc at most once in the ranked graph. For an interacting
pair, let u and v be the two indicators of arc use. Minimizing
θu + (β − θ)v over [0,β] gives βuv. The construction realizes these linear
terms simultaneously with a cost matrix where each parameter changes two
entries and the identity stays uniquely optimal. Forcing entry (t,s) links
the resulting excess assignment cost to a path from s to t.

## Verification

Run the following inside this directory with the pinned toolchain.

```sh
lake exe cache get
lake build Solution Challenge
```

The comparator target is `PalomarForced.exact_reduction`. Challenge provides
only the problem statement, including the walk predicate, cost definitions
and a deliberate proof hole. Solution gives the assignment explicitly
using `DagCycleAssignment.Adapter.exact_adapter` from AdapterMain and
`DagCycleAssignment.Subdivision.cost_return` from AdapterCost. Its proof
uses the Mathlib Birkhoff theorem. Both the per-scenario minimum and the
overall minimum are attained. The paper's hardness, approximation and
linear programming results are outside this comparison.

The author directed the project. OpenAI and Anthropic agents contributed
to the source development. OpenAI Codex adapted the modules and prepared
the comparison files. See `formalization.yaml` for provenance and scope.
