# M8 · Lean 4 verification supplement

**Filip Majchrzak** · [Preprint and original certificate](https://github.com/kosza123/flow-certificate-thresholds/releases/tag/m8-15120-v1.0) · 31 December 2026

**Zenodo:** [doi:10.5281/zenodo.25862188](https://doi.org/10.5281/zenodo.25862188) (preprint, complete certificate, checkers and this supplement)

This supplement concerns the minimum least common multiple of a distinct covering system of the integers with smallest modulus 8. The preprint gives a computer-assisted exclusion of 15,120. **The complete certificate passed a new replay in Lean 4.** The kernel proofs establish the underlying rules and the implications below. The final minimum of 20,160 still has explicit hypotheses in Lean.

[Formal check log](evidence/formal.txt) · [Full replay result](evidence/replay.txt) · [Rejection tests](evidence/rejections.txt) · [Final statements](M8Lean.lean)

## What the kernel checked

| Claim | Lean source and scope |
|---|---|
| A system attaining 20,160 exists | [Cover20160](Cover20160.lean) and [Minimum](Minimum.lean) prove `M8Minimum.upper` without any certificate hypothesis. The 77 moduli are distinct, the least is 8, and the proof covers all integers, including negative ones. |
| A small set of possible lower periods suffices | [Density](Density.lean) proves the necessary counting inequality. [Candidates](Candidates.lean) checks that exactly 52 of 2,519 positive multiples of eight below 20,160 pass. The other 2,467 are excluded. [Reduction](Reduction.lean) proves that each survivor divides 15,120 or one of 34 listed periods. Adjoining one class with a larger multiple of the LCM preserves coverage. |
| A cover would force zero projected demand | [Fiber](Fiber.lean) proves the count of 73 eligible moduli, normalization at 8, the factorization into 432 fibres of size 35, and the demand lower bound. |
| The proof rules are sound | [Weight](Weight.lean) proves the weighted obstruction, monotonicity and certificate induction. [Orbits](Orbits.lean) proves validity of the digit permutations. [Root](Root.lean) gives a second formulation of the normalized root. [Link](Link.lean) instantiates the certificate rules with the canonical representatives. [Folding](Folding.lean) proves the two- and three-way sum identities used to aggregate gains. |
| Acceptance implies the exclusion | [Bytes](Bytes.lean) specifies a bounded recursive parser with exact natural-number arithmetic. For any byte array, `M8Bytes.exclusion_of_accepted` derives impossibility at 15,120 from acceptance by this specification. |

The most compact statement of the remaining obligations is [`M8Reduction.minimum_of_bytes`](Reduction.lean). It requires both

1. A proof of `M8Bytes.Accepted b` for a concrete byte array.
2. Proofs of the exclusions for the 34 periods in `M8Reduction.auxiliary`. These are supplied mathematically by the earlier work cited as [2] in the preprint and remain external to this formalization.

The optimized replay below gives computational evidence for the first premise. The specification uses mathematical representatives and finite sums. The optimized code uses packed states, arrays and a parallel traversal. Their equivalence and acceptance of the concrete file have **not** been proved in the kernel. The supplement therefore makes no claim of an unconditional kernel proof of the minimum. The formal modules use no proof placeholders or added axioms. The audit lists only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof.

## Reproduce the formal checks

Use Linux with Bash, a Lean installation managed by elan, Lake and GNU coreutils. The toolchain is Lean 4.34.1. The manifest pins mathlib and its dependencies. The first command retrieves the mathlib cache. The proof check needs no large tree file.

~~~bash
lake exe cache get
bash formal.sh
~~~

The script builds the 13 formal modules from source in a fresh directory, treats warnings as errors, displays the hypotheses and checks 32 axiom lists. A local cache at the pinned revision was used for the reported run.

## Reproduce the native verification

Download and extract [the original v1.0 archive](https://github.com/kosza123/flow-certificate-thresholds/archive/refs/tags/m8-15120-v1.0.zip). From this supplement directory, pass the location containing its `certificate/` directory. The native run needs Lean and leanc, Zstandard, Bash and GNU coreutils. It imports only Std. Allow several GB of RAM for compilation and the 1.30 GB expanded input.

~~~bash
bash verify.sh --test
bash verify.sh ../flow-certificate-thresholds-m8-15120-v1.0
~~~

Require exit status zero and the exact final line

~~~text
VERIFIED 8:0 calls 44994648 leaves 39533018 min_gap 1 bytes 1304647912
~~~

The run used [Replay.lean](Replay.lean) compiled with `leanc -O3 -march=native`, four Lean worker threads and the published stream. Concatenating the 18 parts produced the same bytes as the input used for this run. The nine rejection tests include missing bytes, a repeated modulus, zero weights, malformed parallel ranges and an invalid subtree submitted as a separate task.

| Input | SHA-256 |
|---|---|
| Compressed | `ba4eb7e457701033ed67e9fc6804a0b218e206b5fd9a0d5aba01326f26559398` |
| Expanded | `d044762b4f14124fe18fc38dc70c9ef3ee7612288071a5c65f6ce685374ee809` |

### Implementation details

- The executable regenerates branches, computes each weight gap and rejects a nonpositive gap. It reads a two-byte opcode followed, at leaves, by unsigned little-endian weights of 4, 1 or 2 bytes for codes 0, 1 or 2 respectively. It enforces full consumption, the byte count and the three expected tree statistics.
- [ranges.txt](ranges.txt) contains 7,597 optional half-open byte ranges, obtained from the v1.0 traversal. The caller computes the starting state of every task. Each task must verify one whole subtree and return exactly the proposed end. The main traversal verifies all remaining nodes. Append `--serial` to the archive command to ignore the scheduling hints.
- The mathematical proofs use natural numbers. The executable stores the gain table in binary64, using only exact integer values. A single weight is at most 2³² − 1. The bound 73 × 15,120 × (2³² − 1) < 2⁵³ from `M8Weight.leaf_bounds` covers the sum of all capacities. The program relies on ordinary IEEE 754 arithmetic, correct array indexing, the compiler and runtime. It calls no external proof checker.

## Attribution and reuse

AI tools assisted with formalization, implementation and writing. The v1.0 preprint and certificate remain unchanged. The earlier construction at 20,160 is credited to [Jiheng Zhang](https://arxiv.org/abs/2611.01282). The table and proof in [Cover20160.lean](Cover20160.lean) are Filip Majchrzak’s previously released certificate from [2] in the preprint, reused under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). New verification code is covered by the [Apache License 2.0](LICENSE). The original article and tree retain their CC BY 4.0 license. This is a computational and formal supplement to a preprint. External review remains welcome.
