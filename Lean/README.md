# A finite correction for Sidon sets

Filip Majchrzak · [ORCID](https://orcid.org/0009-0007-3475-8900) · [English manuscript](article/Sidon.pdf) · [Source attribution](NOTICE)

**Scope.** This is a Lean 4 formalization and a pair of finite optimization certificates. The comparison with the Vos26 row of problem 5a concerns a specified formula. [Moenius](https://doi.org/10.5281/zenodo.25231692) already gives a stronger size bound for N ≥ 128 and a stronger diameter bound for k ≥ 483. See section 7. AI tools assisted with the research, implementation, checks and writing.

## What is proved

Let a = 2√2/3. For each integer N ≥ 1 and every nonempty Sidon subset of {1,…,N} of size k we have k ≤ √N + a√(k−1). Thus h(N) ≤ √N + 4/9 + a√(√N−7/9). For any finite integer Sidon set of k ≥ 2 marks the diameter is at least (k − a√(k−1))² − min(1,96/(k−1)). The correction is finite. The upper bound on the asymptotic constant C5a stays a.

The main proof needs no numerical WT certificate. It uses short differences and a refined version of the renewal proof in [Vos26](https://doi.org/10.5281/zenodo.25464862). See NOTICE for attribution. A separate set of files supplies optimal-scale estimates for fixed WT witnesses and also treats repeated differences.

## Reproduce

From the unpacked root, run the following. Python 3.10+ suffices for the three programs. All use the standard library. The shell check needs Bash, Lean via elan, network access for dependencies on a first installation, and space for Mathlib.

```bash
sha256sum -c SHA256SUMS
python3 verify.py
python3 compare.py
python3 -B benchmarks.py
lake update
lake exe cache get
lake env bash check.sh main
```

The main target proves the two theorems and the 1000-mark example. Run the separate certificate target or both targets with the commands below.

```bash
lake env bash check.sh wt
lake env bash check.sh all
```

The proof sources are compiled in dependency order into .check/. No precompiled Lean objects are distributed. Kernel reduction for the two 256-cell witnesses is relatively expensive. The local run used Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52, and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The local compiler used those already installed dependencies through LEAN_PATH. Downloading them on another machine may take longer. If the toolchain and dependencies are already in your environment, invoke bash check.sh directly. All declarations used by the final results depend at most on propext, Classical.choice and Quot.sound.

## Theorem map

| File in lean/ | Declaration or purpose |
|---|---|
| SidonAllN5a/Defs.lean | IsSidon, Erdos30.h, Erdos30.sidonConstant |
| Short.lean, ShortTable.lean, Small.lean | Short-difference estimate and exact small-cardinality closure |
| SidonAllN5a/Renewal.lean | Thirteen grid points, interpolation, dyadic bound |
| SidonAllN5a/SidonMain.lean | SidonAllN5a.AV26_raw, with all analytic assumptions proved |
| AllCore.lean, Endgame.lean | Short-density bound and algebraic closure |
| AllN.lean | Sidon.sharp_sqrt, Sidon.all_lengths, Sidon.strict_gain, Sidon.corrected |
| Residual.lean, Decay5.lean | Retained remainder and O(1/k) estimate |
| Diameter.lean | Sidon.shorter and Sidon.diameter_int, for arbitrary integer marks |
| Example.lean | Sidon.numerical_old and Sidon.numerical_new |
| ClassicalWT.lean | ClassicalWT.finite_coeff, finite_cutoff, continuous |
| Gamma.lean, Applied.lean | Sidon.profile_gamma, Sidon.gamma_diameter and interval_all |
| WTAudit.lean | Axiom report for the optimization track |

The Lean definition of Real.sqrt is total. The printed formulas use N ≥ 1 and k ≥ 1, with k ≥ 2 in the diameter statement. SidonInt uses uniqueness of nonzero ordered differences. IsSidon uses uniqueness of unordered sums. The elementary conversions used in the proof are explicit.

## Checks and boundaries

* logs/clean-main.txt and logs/clean-diameter.txt are consecutive clean builds of the main proof and the remainder using the pinned dependencies. logs/kernel-replay.txt records Lean's own replay for AllN and Diameter. It is an additional kernel check, not an external proof assistant.
* logs/M256.log and logs/final.log record the separate full kernel checks of the generated finite data. logs/relink-wt.txt records the compilation of the remaining WT modules reusing those two checked objects with identical basic definitions and input files. The distributed check script recompiles both witnesses from scratch.
* verify.py checks the 13 rational exponential bounds and two full sets of 513 knot inequalities with exact arithmetic, then regenerates both Lean witnesses byte for byte. It uses the two seed brackets proved in Lean. compare.py counts changes after integer rounding, separately from the Lean proof. Its full-range aggregate counts have not been formalized.
* The original authors' verifier was also run on the data in both directories. See logs/fullcheckM.txt and logs/fullcheckY.txt. Its printed floating point values summarize exact SymPy arithmetic. The source of that script is [verify.py](https://github.com/dcartermath/sidon-error/blob/ff5b032fc3745140549777a96a9ec3ba7f8dd954/verify.py), SHA-256 9cf0a64dd1b67c5c1dd03523e4cce1e9b7a951a222d4ca0c8b04e46b1ffcd75d.
* The final table compares necessary lengths for specified formulas. The separate integer checks take the cited formulas as inputs.
* The rational data were found numerically, then checked exactly. Numerical optimality, first publication, external review, contact with authors and acceptance by the optimization project are not claimed.
