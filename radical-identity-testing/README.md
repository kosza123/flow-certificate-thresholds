# Radical identity testing modulo random primes

Filip Majchrzak · SAPIO MORPHEUS

This project extends [Palomar entry PALOMAR-2026-12-03-000013, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000013&version=1) to cover
the Lean supplement of [*Radical identity testing is in coRP*, version 1.6.0](https://doi.org/10.5281/zenodo.25557363).
The [Challenge](Challenge.lean) contains the seven mathematical statements.
The [Solution](Solution.lean) invokes their proofs. The scope is a collection of theorems
underlying the randomized algorithm. The complexity classification itself remains outside
this formalization.

## What changes in this version

An integer circuit is evaluated on nonnegative real radicals. The algorithm rewrites those
radicals over a common basis with common degree `2^t D₀`, where `D₀` is odd. It tests the
result modulo candidate primes `p = Bk − 1` for `B = 2^max(t,2)`. An index is admissible
when p is prime and `gcd(p−1,D₀) = 1`. The finite field with p² elements then contains the
needed roots.

The three earlier statements are unchanged in mathematical content. The first is the prime
case of Besicovitch’s theorem on independence of products of radicals. The second gives root
existence under the arithmetic hypotheses of the test. The third, `rit_main_density_only_size`,
shows that a zero always maps to zero and that admissible candidates have root families.
For a nonzero input it gives at least `θK − 3σ·4^σ` detecting indices among `1,…,K` whenever
the admissible fraction is at least θ. A coherent presentation, restrictions on the basis
and explicit size bounds in σ remain hypotheses. The norm argument bounds the exceptional
primes that can erase a nonzero value.

Four further declarations in the same comparison give the following refinement.

1. `admissible_character_sum_norm_le` bounds the norm of the sum over admissible residue
   classes by one third of their number when the conductor has a prime divisor p ≥ 5.
   The Chinese remainder theorem splits off a nonprincipal factor at p. The allowed
   residues there are 2 through p−1, so that the local sum has norm one and the local
   class count is p−2. This theorem uses no prime distribution assumption.
2. `admissiblePrimeDensity_from_progressions` deduces lower bounds for the sum of log p
   and for the number of primes in the allowed classes from `ProgressionEstimate`.
   They have factor 1/4 of the indicated main terms, with a single power cutoff
   exponent C ≥ 12 uniform over the allowed moduli. For an exceptional quadratic
   character with no large prime in the conductor the conductor divides 24. A uniform
   gap below one for these bounded conductors follows from nonvanishing at one.
3. `basicSampler_density_from_progressions` supplies exactly the finite counting
   hypothesis of the algebraic result. In sampler notation the size is s = σ and
   the dyadic exponent is t. For `J = C(s+2)`, `K = 2^J` and `x = BK`, one may take
   `θ = 1/(2(s+1) log x)`. This theorem also proves `0 < log x < 0.751 J`.
4. `basicSampler_error_of_detection_count` proves the numerical inequality
   `(1−ρ)^(5(s+1)J) < 1/3` given those log bounds, the lower bound on the number of
   good indices, `J ≥ 12(s+2)` and `(4/5) good/K ≤ ρ ≤ 1`. Interpretation as a failure
   probability requires independent repetitions and the stated bound on one trial.

## Scope of verification

The uniform progression estimate specialized from [Thorner and Zaman, Corollary 1.4 and
Remark 1.5](https://doi.org/10.1007/s00209-023-03414-3) remains an explicit premise.
The Challenge spells out the possible exceptional zero and the error as well as the
quantifier order. No GRH premise occurs. The Lean files do not prove the external
analytic theorem, the specialization from its published formulation, or a full random
sampling model. The input normalization algorithm, primality testing and running time
are outside these statements. The finite fields use Mathlib’s `GaloisField p 2` and
the circuit presentation uses expression trees.

## Sources and reproduction

The earlier algebraic modules are from [the registered commit](https://github.com/kosza123/flow-certificate-thresholds/tree/dc4f3f40633e6cec0872672d59c0cfe1cff85d88/radical-identity-testing).
The eleven added proof modules derive from [the v1.6.0 supplement](https://doi.org/10.5281/zenodo.25557363).
The port introduces module headers, public imports, exposed sections and visibility changes
for helper definitions. Axiom reports move to `RitAxioms.lean`. The proof scripts use the
same arithmetic arguments as the published supplement. This tree contains the substantive
proofs, not just the comparison files. The source release records a Lean and con-leche
replay before this port. Those checks apply to the release and the prior entry only.

Lean 4.37.0-rc1 and Mathlib at commit `a6b5aff9c06c92731993815d424d92521d08d94c`
are pinned. From this directory run

```sh
lake exe cache get
lake build Rit Challenge Solution
bash scripts/check.sh
lake comparator --config comparator.json
```

The registry runs its own protected comparison. All seven intentional statement holes
are in the Challenge. The only permitted axioms for the proofs are propext, Quot.sound
and Classical.choice. The formalization metadata records AI assistance, provenance
and limits of the claims. No external human review or claim of priority is implied.
