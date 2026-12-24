# A distinct covering system of period 20160

Filip Majchrzak · [Source and Lean supplement, v1.1.0](https://doi.org/10.5281/zenodo.25570401)

[Statement](cover/Challenge.lean) · [Proof](cover/Solution.lean) · [Table and certificate](cover/Cover20160.lean)

A distinct covering system is a cover of the integers by congruences with different moduli. How small can the least common multiple of these moduli be if the smallest modulus is eight? The statement provides a constructive upper bound. The cited paper credits [J. Zhang](https://arxiv.org/abs/2611.01282) for an earlier construction at this period. We claim neither priority for this value nor an optimum. The paper's separate computer-assisted lower bounds are outside the formalization.

Each pair lists the modulus first. The proof checks that the 77 moduli are distinct and at least eight, with an explicit occurrence of eight. It computes the lcm recursively and proves the universal property of that operation. For the cover it checks 84 blocks of 240 residues, grouped into twelve proofs. As every modulus divides 20160, taking an integer modulo 20160 leaves its residue at each listed modulus unchanged. This establishes coverage even for negative integers. Kernel evaluation in the proof does not need the program that found the table.

The project includes the proof, with a module port and a new existential interface prepared by OpenAI Codex under Filip Majchrzak's direction. See LICENSE for CC BY 4.0. The comparison template in Challenge uses one intentional placeholder. The Solution constructs the list and proves its specification.

Run `lake build Challenge Solution` in the cover directory with the pinned Lean release.
