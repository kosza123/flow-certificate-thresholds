# Finite Sidon sets

**Filip Majchrzak** · [ORCID](https://orcid.org/0009-0007-3475-8900) · Sapio Morpheus · 26 December 2026

This branch contains two preprints with separate proofs and verification procedures. A Sidon set of integers has distinct positive differences. Write $h(N)$ for the largest size of a Sidon subset of the integers from $1$ to $N$, and $a=2\sqrt{2}/3$.

## An additive term of 0.308 for finite Sidon sets

[Read the paper](Sidon308/Sidon308.pdf) · [Proof and checkers](Sidon308/) · [Verification package](downloads/Sidon308-proof-and-checks.zip)

The preprint gives the following bound for every positive integer $N$.

$$
h(N)\le \sqrt N + a N^{1/4}+\frac{77}{250}.
$$

It varies a parameter in [Marlon Moenius's energy inequality](https://doi.org/10.5281/zenodo.25231692) and bounds a signed renewal error more closely. The additive term falls from $1/3$ to $0.308$. For a set of 1,000 elements, the resulting necessary interval length is 941,528, compared with 941,513 from the two earlier bounds combined.

The analytic argument is given in the paper. Two Python checkers use exact arithmetic for the numerical estimates, including all cardinalities through 8,192. The large-cardinality argument applies from 8,193 onward. This result has **no Lean formalization in this release**.

## A finite correction for Sidon sets

[Read the paper](Lean/article/Sidon.pdf) · [Lean 4.34.1 sources and proof map](Lean/) · [Verification package](downloads/Sidon-Lean-verification.zip)

For a nonempty Sidon set of $k$ elements in an interval of length $N$, the first theorem gives $k\le\sqrt N+a\sqrt{k-1}$. The second theorem bounds its diameter. The formalization adapts [Aleksei Voskresenskii's renewal proof](https://doi.org/10.5281/zenodo.25464862). See the [source credits](Lean/NOTICE) and Section 7 for the comparison with Moenius's stronger large-size estimates. A separate set of rational certificates addresses bounded difference multiplicities.

## Scope

Both preprints concern finite estimates. The upper bound on the asymptotic coefficient in [Terence Tao's optimization problem 5a](https://github.com/teorth/optimizationproblems/blob/main/constants/5a.md) remains $2\sqrt{2}/3$. Related work includes [Carter, O'Bryant and Tao](https://arxiv.org/abs/2610.36207v2).

AI tools assisted with the arguments, code, formalization, checks and writing. These are author preprints. Priority and external peer review remain unconfirmed. No endorsement by the cited authors is implied.

[SHA-256 checksums for both papers and verification packages](downloads/SHA256SUMS)
