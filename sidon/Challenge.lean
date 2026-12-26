/-
Definitions adapted from Aleksei Voskresenskii, copyright (c) 2026,
under the Apache License 2.0. See NOTICE for the source and changes.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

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

@[expose] public section

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

/-- Decide the Sidon property by checking all quadruples in the finite set. -/
instance instDecidableIsSidon {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Erdos30

/-- Let $h(N)$ be the maximum size of a Sidon set in $\{1, \dots, N\}$. -/
noncomputable abbrev h (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

end Erdos30

namespace PalomarSidon

/-- Every nonempty Sidon subset of the interval satisfies this implicit
bound on its size, including a singleton. -/
theorem card_bound (N : ℕ) (_hN : 1 ≤ N) (A : Finset ℕ) (_hn : A.Nonempty)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ Real.sqrt N + (2 * Real.sqrt 2 / 3) * Real.sqrt ((A.card : ℝ) - 1) :=
  by
    sorry

/-- An explicit bound on the maximum cardinality for each positive N. -/
theorem max_card_bound (N : ℕ) (_hN : 1 ≤ N) :
    (Erdos30.h N : ℝ) ≤ Real.sqrt N + 4 / 9 +
      (2 * Real.sqrt 2 / 3) * Real.sqrt (Real.sqrt N - 7 / 9) :=
  by
    sorry

/-- The diameter is the largest mark minus the smallest. For k marks the
subtracted error is at most one and is at most 96 divided by k minus one. -/
theorem diameter_bound (A : Finset ℤ) (hS : IsSidon (A : Set ℤ))
    (hn : A.Nonempty) (hk : 2 ≤ A.card) :
    ((A.card : ℝ) - (2 * Real.sqrt 2 / 3) * Real.sqrt ((A.card : ℝ) - 1)) ^ 2 -
      min 1 (96 / ((A.card : ℝ) - 1)) ≤ ((A.max' hn - A.min' hn : ℤ) : ℝ) :=
  by
    sorry

end PalomarSidon
