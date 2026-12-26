module

public import Diameter

/-!
# A finite correction for Sidon sets

A Sidon set has distinct unordered pair sums, including sums of repeated
elements. For integers this is equivalent to uniqueness of positive differences.
The first two bounds concern the interval from 1 through N. The last applies
to a finite set of integers anywhere on the line. All square roots, quotients
and final inequalities are over the reals.

These are the two inequalities of Theorem 1 and the diameter estimate of
Theorem 2 in Filip Majchrzak's note. They sharpen finite bounds and leave
the leading upper bound on the asymptotic constant in problem 5a unchanged.
-/

public section

namespace PalomarSidon

/-- Every nonempty Sidon subset of the interval satisfies this implicit
bound on its size, including a singleton. -/
theorem card_bound (N : ℕ) (_hN : 1 ≤ N) (A : Finset ℕ) (_hn : A.Nonempty)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ Real.sqrt N + (2 * Real.sqrt 2 / 3) * Real.sqrt ((A.card : ℝ) - 1) :=
  Sidon.sharp_sqrt N A hS hA

/-- An explicit bound on the maximum cardinality for each positive N. -/
theorem max_card_bound (N : ℕ) (_hN : 1 ≤ N) :
    (Erdos30.h N : ℝ) ≤ Real.sqrt N + 4 / 9 +
      (2 * Real.sqrt 2 / 3) * Real.sqrt (Real.sqrt N - 7 / 9) :=
  Sidon.all_lengths N

/-- The diameter is the largest mark minus the smallest. For k marks the
subtracted error is at most one and is at most 96 divided by k minus one. -/
theorem diameter_bound (A : Finset ℤ) (hS : IsSidon (A : Set ℤ))
    (hn : A.Nonempty) (hk : 2 ≤ A.card) :
    ((A.card : ℝ) - (2 * Real.sqrt 2 / 3) * Real.sqrt ((A.card : ℝ) - 1)) ^ 2 -
      min 1 (96 / ((A.card : ℝ) - 1)) ≤ ((A.max' hn - A.min' hn : ℤ) : ℝ) :=
  by
    have hu : SidonEnergy.SidonInt A := by
      intro a ha b hb c hc d hd hne he
      rcases hS a ha b hb d hd c hc he with h | h
      · exact False.elim (hne h.1)
      · exact ⟨h.1, h.2.symm⟩
    exact sub_le_iff_le_add.mpr (Sidon.diameter_int A hu hn hk)

end PalomarSidon
