/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
Adaptation for Lean 4.34.1. Upstream definitions and proofs are unchanged.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Verbatim Sidon Set Definitions Aligned with `google-deepmind/formal-conjectures`

Verbatim definitions of `IsSidon`, `Finset.maxSidonSubsetCard`, `Erdos30.h`,
`Erdos30.sidonConstant` (Terence Tao's Optimization Constant `5a`), and `Green31.F`
matching `FormalConjecturesForMathlib/Combinatorics/Basic.lean`,
`FormalConjectures/ErdosProblems/30.lean`, and `FormalConjectures/GreensOpenProblems/31.lean`.
-/

@[expose] public section

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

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

open Filter

/-- Let $h(N)$ be the maximum size of a Sidon set in $\{1, \dots, N\}$. -/
noncomputable abbrev h (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- **Tao's optimization constant 5a / Sidon set constant**: the limit superior of
`(h N - √N) / N ^ (1/4)`. -/
noncomputable def sidonConstant : ℝ :=
  limsup (fun N : ℕ => ((h N : ℝ) - (N : ℝ).sqrt) / (N : ℝ) ^ (4⁻¹ : ℝ)) atTop

end Erdos30

namespace Green31

/-- Let $F(N)$ be the largest Sidon subset of $[N]$. -/
noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

end Green31
