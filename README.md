# The minimum LCM for distinct covering systems with minimum modulus 8

**Filip Majchrzak** · [ORCID](https://orcid.org/0009-0007-3475-8900) · 31 December 2026 · Preprint v1.0

**Zenodo:** [doi:10.5281/zenodo.25862188](https://doi.org/10.5281/zenodo.25862188) (preprint, complete certificate, checkers and Lean supplement)

[Read the paper](M8-15120.pdf) · [Download the full verification package](https://github.com/kosza123/flow-certificate-thresholds/archive/refs/tags/m8-15120-v1.0.zip)

The paper gives a computer-assisted exclusion of period **15,120**. No choice of one congruence for each divisor of 15,120 that is at least 8 covers all the integers. Translation normalizes the congruence modulo 8 to zero. The certificate checks every remaining branch from that single starting condition.

Together with [Majchrzak's earlier exclusions](https://doi.org/10.5281/zenodo.25570401) and [Zhang's construction](https://arxiv.org/abs/2611.01282), this yields **L_min(8) = 20,160**. Those earlier results are separate dependencies of the corollary. The present certificate proves the exclusion for 15,120.

## Verify the certificate

Extract the complete ZIP on Linux. Use Bash, GNU C++17, GNU coreutils and Zstandard. The verifier runs offline and streams the tree without writing an uncompressed copy to disk.

~~~bash
bash verify.sh
~~~

Require a zero exit status and the final line

~~~text
VERIFIED 8:0 calls 44994648 leaves 39533018 min_gap 1
~~~

The minimum gap is measured in integer weight units. The checker verifies 39,533,018 strict inequalities and reconstructs all splits. No optimizer or historical list of cases is required. The optional command `bash verify.sh --plain` uses direct sums instead of the faster grouping by divisors. Both C++ programs use the same branching logic.

The 18 files under `certificate/` are pieces of **one** Zstandard stream. The script checks each piece against `CERTIFICATE.sha256`. To recover the SHA-256 of the expanded bytes separately, use

~~~bash
set -eo pipefail
export LC_ALL=C
cat certificate/m8.zst.part-??? | zstd -qdc | sha256sum
~~~

The expanded tree has 1,304,647,912 bytes. Its SHA-256 is `d044762b4f14124fe18fc38dc70c9ef3ee7612288071a5c65f6ce685374ee809`.

## Status and reuse

AI tools assisted with the mathematical argument, software and writing. This preprint has not undergone external peer review. Independent verification is welcome.

The article and certificate are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification software is distributed under [Apache-2.0](LICENSE).
