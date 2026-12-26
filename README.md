# A finite correction for Sidon sets

Filip Majchrzak · Lean 4.35.0

- [Manuscript with attribution and comparison to Moenius](manuscript/Sidon.pdf)
- [Statement and dependency guide](sidon/README.md)
- [Three Lean statements](sidon/Challenge.lean)
- [Solution](sidon/Solution.lean)
- [Source credits and changes](NOTICE)

This tree formalizes Theorems 1 and 2. It contains a refinement of a specific displayed bound in problem 5a. Moenius gives stronger large-size estimates in [earlier work](https://doi.org/10.5281/zenodo.25231692). The asymptotic coefficient is unchanged. The separate optimization certificates and the literature comparison are outside the three statements.

Use the pinned toolchain and dependencies in the sidon directory.

```bash
cd sidon
lake exe cache get
lake build Challenge Solution
```
