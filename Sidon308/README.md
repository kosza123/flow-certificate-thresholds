# An additive term of 0.308 for finite Sidon sets

Preprint v1.0 by Filip Majchrzak. The calculations use Moenius's energy method with a varying parameter in the finite regime, a signed Taylor bound until L = 12 and a separate large-size argument. The coefficient of N^(1/4) stays 2√2/3. The note includes the analytic argument, attribution and sources.

With standard Python 3.10+ and a shell with sha256sum, run the following in the unpacked directory.

```bash
sha256sum -c SHA256SUMS
python3 -IB verify_308.py
python3 -IB verify_independent.py
python3 -IB compare_formulas.py
```

Compare with verification.txt, independent.txt and comparison.txt. Leave assertions enabled. Both checkers use integer and rational arithmetic. The first uses a 2^20 denominator for the scale and the second uses 10^10. Their rational margins differ slightly. The minimum occurs at k = 135 and B = 15421 in both. The numerical checks take the analytic implications in the paper as mathematical inputs. This is separate from the Lean proofs. Neither priority nor optimality is established.

Section 1 uses the energy inequality of [Marlon Moenius](https://doi.org/10.5281/zenodo.25231692). The proof in Sections 4–5 sets out the underlying argument and its sources. AI assisted with the proof, code, checks and writing. No endorsement, collaboration or external review is implied.
