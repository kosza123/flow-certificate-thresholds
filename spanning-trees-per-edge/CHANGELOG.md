# Changes

## Version 2.2 (30 November 2026)

Zenodo: [10.5281/zenodo.24683614](https://doi.org/10.5281/zenodo.24683614).

* **New in the paper: Section 11 "Four-regular planar graphs"** and an unnumbered remark after Corollary 4. For a
  connected loopless 4-regular planar multigraph with n >= 2 vertices and m = 2n edges,
  log tau <= n (log(27/8) - 2/81) + 3 log n + 2 (Proposition 22), so tau^(1/m) <= 1.8145... + o(1). The bound is of
  the type of McKay's upper bounds in terms of the numbers of short cycles (Theorems 3.8 and 3.12 of McKay 1983),
  applied to the faces; the self-contained proof uses the Ihara-Bass formula. For this class it closes about half of
  the gap between sqrt(27/8) and e^(2C/pi); it does not improve Corollary 4 for general planar graphs, and it is not
  formalised in Lean.
* **New files:** `verify/fourreg_check.py` and `verify/fourreg_check_multigraph.py` with their outputs: the trace
  identity, the face count N_k >= 2k #{faces of length k} and the bound on simple planar graphs and on planar
  multigraphs, and the limit for medial graphs of square grids.
* Unchanged: every earlier statement and proof, the numbering of all earlier sections and results, both Lean packages.

## Version 2.1.1 (27 November 2026)

Zenodo: [10.5281/zenodo.24579938](https://doi.org/10.5281/zenodo.24579938).

* **Paper: attribution stated separately.** McKay's paper "Spanning trees in regular graphs" (Europ. J. Combin. 4
  (1983) 149-160) was checked against the original, a copy of which was kindly provided by B. D. McKay; earlier
  versions quoted it through later papers. The paragraph after Corollary 3 now separates what McKay proved (the
  constant c_d, the upper bound for simple regular graphs, and the sharpness of c_d under his Condition (B), his
  Theorem 4.3) from what Lyons proved (convergence whenever the girth tends to infinity, the form used in
  Proposition 2). A new paragraph "What is due to whom" lists the contributions of McKay, Lyons and Banks, Breuer,
  Garza-Vargas, Seelig and Simon, and what is new in this paper as far as we could determine. The proof of
  Proposition 2 and Section 8 (Literature) were adjusted accordingly.
* Unchanged: every statement and proof, `verify/`, and both Lean packages (`lean/`, `lean-kenyon/`).

## Version 2.1.0 (26 November 2026)

Zenodo: [10.5281/zenodo.24562023](https://doi.org/10.5281/zenodo.24562023).

* **New in the paper: Remark "Exact arithmetic in resistor networks"** (after the corollary on currents). In a
  connected network of `m` unit resistors fed by a unit current, every node potential (measured from a terminal)
  and every branch current is a rational number whose denominator divides `tau(G)`; by Theorem 1 it has at most
  `ceil((m/2) log2(27/8))` binary digits, about `0.8774 m`. The proof is Cramer's rule for the reduced Laplacian.
  Not formalised.
* **Paper: independent reproduction.** A paragraph on the reproduction by Carles Marín (see below) and a revised
  "What has not been done".
* **Paper: Question (1)** now cites the exact values of `T(m)` and the extremal multigraphs for `m <= 22` computed
  by Marín (doi:10.5281/zenodo.24561280) and the structural results of the author's preliminary note
  (doi:10.5281/zenodo.24562316).
* **Paper: new subsection "Context and possible applications"**, which states the three consequences in
  neighbouring areas and says explicitly that no practical advantage in the design of real networks has been shown.
* **Lean: `Kenyon.numTrees_K4`** in `lean-kenyon/Kenyon/Examples.lean`: the complete graph on four vertices has
  16 spanning trees (a third example next to `numTrees_loop` and `numTrees_digon`), as suggested by Carles Marín.
  `scripts/PrintAxioms.lean` reports it, so `check.sh` now prints 40 axiom reports. No other Lean file changed. A
  new clean-room run, by an AI session that did not write the change (40 axiom reports, kernel replay of 29
  modules, three negative controls, SHA-256 of all 39 files), is recorded in
  `lean-kenyon/VERIFICATION_CLEANROOM_2.1.txt` with raw outputs in `lean-kenyon/logs_2.1/`; the run of version
  2.0.0 is kept in `lean-kenyon/VERIFICATION_CLEANROOM.txt` and `lean-kenyon/logs/`.
* Unchanged: the statements and proofs of the paper, `verify/`, and the Lean package of version 1 in `lean/`.

## After version 2.0.0 (GitHub only; not a new archived version)

* **26 November 2026: independent reproduction recorded in the README.** Carles Marín rebuilt `lean-kenyon/` at
  commit `b4c5b60` on Windows 11 with the unmodified `scripts/check.sh` (39 axiom reports, kernel replay of 29
  modules, the 39 recorded SHA-256 sums match), checked the axioms and the faithfulness of the definitions and of
  the two final statements, and tested the definition of `tau` with his own Lean-verified decider. Stated with his
  permission; he was assisted by an AI system (Claude). The paper, the Lean sources and the recorded verification
  are unchanged. His suggestions for a later version: an example such as K4 = 16 in `Kenyon/Examples.lean`, and a
  non-release-candidate Lean toolchain.

## Version 2.0.0 (25 November 2026)

Zenodo: [10.5281/zenodo.24523144](https://doi.org/10.5281/zenodo.24523144).

* **New: complete Lean 4 formalisation of the bound and of its sharpness** (directory
  `lean-kenyon/`). `Kenyon.kenyon_bound`: every finite multigraph with `m ≥ 1` edges satisfies
  `τ² · 8^m < 27^m`. `Kenyon.kenyon_sharp`: for every `0 < c < 27/8` there is a multigraph with
  `c^m < τ²`. These are Theorem 1 and Corollary 3 of the paper. Recorded clean-room run and raw
  outputs: `lean-kenyon/VERIFICATION_CLEANROOM.txt`, `lean-kenyon/logs/`.
* **New: Section 10 of the paper**, a second proof of Theorem 1 and a direct proof of the lower
  bound in Corollary 3. This is the route that Lean checks; it is also listed, with the names of
  the Lean theorems, in `lean-kenyon/PROOF_ROUTE.md`.
* The paper's title line, abstract, the paragraph on the status of verification, Appendix A and
  the statement on the use of AI are updated accordingly. Sections 2 to 9 of the paper are
  unchanged.
* Unchanged: the statements of the paper, the first proof (Sections 2 to 7), the literature
  section with its limits, `verify/`, and the Lean package of version 1 in `lean/`.
* Not formalised: Proposition 2 in its generality, Corollaries 4 and 5, the equality statement,
  and the lemmas of Sections 3 to 5 as stated there. See the paper and `lean-kenyon/README.md`.

## Version 1.0.0 (24 November 2026)

Zenodo: [10.5281/zenodo.24504455](https://doi.org/10.5281/zenodo.24504455).

The paper, the verification scripts and the Lean package `TreeEntropy` for the key inequality
(`lean/`). In this version the theorem as a whole was not machine-checked. The paper of version 1
is kept in `paper/v1.0.0/`.
