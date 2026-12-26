# A finite correction for Sidon sets

Let $a=2\sqrt{2}/3$. A set of integers is **Sidon** if every unordered
pair has a different sum, allowing both entries of a pair to coincide.
Equivalently, every positive difference occurs at most once.

This Lean project checks the two bounds in Theorem 1 and the diameter
bound in Theorem 2 of [Filip Majchrzak's note](../manuscript/Sidon.pdf).
The [statement file](Challenge.lean) contains all definitions needed to
read them. The [solution](Solution.lean) supplies the three proofs.

## Interval size

For every integer $N\geq 1$ and every nonempty Sidon subset of
$\{1,\ldots,N\}$ with $k$ elements, `PalomarSidon.card_bound` gives

$$
k \leq \sqrt N + a\sqrt{k-1}.
$$

Write $h(N)$ for the largest possible size of such a set. In Lean,
`Erdos30.h` takes the maximum of the cardinalities after filtering the
power set of the interval by the Sidon property. Including the empty
subset leaves this maximum unchanged. Completing the square gives an
explicit estimate, `PalomarSidon.max_card_bound`,

$$
h(N) \leq \sqrt N + \frac49 + a\sqrt{\sqrt N - \frac79}.
$$

## Diameter

For an arbitrary Sidon set of $k\geq 2$ integers, including negative
marks, let $\Delta$ denote the largest mark minus the smallest. Then
`PalomarSidon.diameter_bound` states

$$
\Delta \geq (k-a\sqrt{k-1})^2 - \min\left(1,\frac{96}{k-1}\right).
$$

The formal nonemptiness hypothesis supplies a witness for the minimum
and maximum. It already follows from $k\geq2$. Translation places the
marks in an interval of length $\Delta+1$. The first theorem alone
allows an error of one. The second estimate makes that error tend to
zero. These are necessary bounds and provide no matching constructions.

## Relation to earlier results

The explicit interval bound is strictly smaller before rounding than
$\sqrt N + aN^{1/4}+4/9$, the all-length formula of
[Aleksei Voskresenskii](https://doi.org/10.5281/zenodo.25464862).
The change leaves the leading upper bound on the asymptotic constant
in [problem 5a](https://github.com/teorth/optimizationproblems/blob/main/constants/5a.md)
unchanged. Its exact value remains outside these results.

[Marlon Moenius](https://doi.org/10.5281/zenodo.25231692) gives
$\Delta>(k-a\sqrt{k-1})^2+2k/9$ for $k\geq483$ and
$h(N)\leq\sqrt N+aN^{1/4}+1/3$ for all positive integers $N$.
These estimates are stronger in the large-size regime. The present
comparison does not verify Moenius's results or the paper's separate
numerical optimization. No record or priority claim is made.

## Proof map

1. [Short](Short.lean) counts distinct differences between nearby
   marks in increasing order and bounds their sum at both ends.
   [ShortTable](ShortTable.lean) checks integers $2\leq k\leq29$
   by kernel reduction. The singleton case is immediate.
   For $k\geq30$, [Endgame](Endgame.lean) uses differences up to
   five positions apart to prove $N\geq600$ and
   $400N\geq289(k-1)^2$.
2. [SidonMain](SidonAllN5a/SidonMain.lean) combines the one-sided
   renewal estimate with a cubic autocorrelation bound and
   Cauchy–Schwarz. This part adapts Voskresenskii's Lean development,
   as detailed in [NOTICE](NOTICE). [Renewal](SidonAllN5a/Renewal.lean)
   bounds the renewal error on thirteen nodes in $[2,3]$ and between
   them, obtaining a coefficient of $27/5000$ in the dyadic estimate.
3. [Decay](Decay.lean) and [AlgebraLarge](AlgebraLarge.lean) bound the
   error while retaining the endpoint term $N-1$. [AllN](AllN.lean)
   proves the interval estimates. [Residual](Residual.lean) and
   [Decay5](Decay5.lean) retain a smaller remainder.
   [Diameter](Diameter.lean) translates integer marks and combines
   the two errors. The last proof in Solution derives the required
   difference property directly from the sum definition.

## Build and scope

With Lean 4.35.0 selected by elan, run these commands from this directory.

```sh
lake exe cache get
lake build Challenge Solution
```

Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The three deliberate `sorry` placeholders are confined to the independent
Challenge. The proof modules rely only on the usual Lean axioms
`propext`, `Classical.choice` and `Quot.sound`. The finite checks run
inside Lean. No external numerical certificates are needed.

Filip Majchrzak directed the project with AI assistance. OpenAI Codex
prepared the module port and comparison files. See
[formalization.yaml](formalization.yaml) for sources, process and review
status. No independent human peer review or endorsement is claimed.
The project uses the [Apache License 2.0](../LICENSE).
