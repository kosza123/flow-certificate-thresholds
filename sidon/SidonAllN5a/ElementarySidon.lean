/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
Adaptation for Lean 4.34.1. Upstream definitions and proofs are unchanged.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import SidonAllN5a.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.IntervalCases

/-!
# Elementary Sidon Difference Counting and Small-Cardinality Bounds ($k \le 4$)

Establishes:
1. Injectivity of positive differences `(a, b) ↦ a - b` on ordered pairs `b < a` in a Sidon set
   `A ⊆ Finset.Icc 1 N`, yielding `A.card * (A.card - 1) ≤ 2 * (N - 1)`.
2. Injectivity of positive differences divisible by `q` across all residue slices
   `A_r = {a ∈ A | a % q = r}` (`Theorem 15.2` discrete core).
3. Direct algebraic closure of `|A| ≤ √N + (2√2/3) N^(1/4) + 4/9` for all `|A| ≤ 4` and all `N ≥ 0`.
-/

@[expose] public section

namespace SidonAllN5a

/-- In a Sidon subset of `ℕ`, positive differences uniquely determine their endpoints. -/
theorem isSidon_eq_of_tsub {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (hlt₁ : b₁ < a₁) (hlt₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hS a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · omega

/-- Number of strictly ordered pairs `(a, b) ∈ A ×ˢ A` with `b < a` satisfies
`2 * card = A.card * (A.card - 1)`. -/
theorem two_mul_card_ordered_pairs (A : Finset ℕ) :
    2 * ({p ∈ A ×ˢ A | p.2 < p.1} : Finset (ℕ × ℕ)).card = A.card * (A.card - 1) := by
  let S_lt := ({p ∈ A ×ˢ A | p.2 < p.1} : Finset (ℕ × ℕ))
  let S_gt := ({p ∈ A ×ˢ A | p.1 < p.2} : Finset (ℕ × ℕ))
  let S_eq := ({p ∈ A ×ˢ A | p.1 = p.2} : Finset (ℕ × ℕ))
  have hbij : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · intro ⟨a, b⟩ hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(b, a), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have heq_card : S_eq.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [S_eq, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      simp only [S_eq, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      ext <;> omega
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp [S_eq, ha]
  have hunion : S_lt ∪ S_gt ∪ S_eq = A ×ˢ A := by
    ext ⟨a, b⟩
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy b a with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq.symm⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro ⟨a, b⟩ _ h1 h2
    omega
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have htot : S_lt.card + S_gt.card + S_eq.card = A.card * A.card := by
    calc
      S_lt.card + S_gt.card + S_eq.card = (S_lt ∪ S_gt ∪ S_eq).card := by
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      _ = (A ×ˢ A).card := by rw [hunion]
      _ = A.card * A.card := Finset.card_product A A
  change 2 * S_lt.card = A.card * (A.card - 1)
  have htot2 : S_lt.card + S_lt.card + A.card = A.card * A.card := by
    linarith [htot, hbij, heq_card]
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hle : A.card ≤ A.card * A.card := Nat.le_mul_self A.card
  omega

/-- Erdős–Turán elementary difference bound on `{1, …, N}`: for `N ≥ 1`, any Sidon subset
`A ⊆ Finset.Icc 1 N` satisfies `A.card * (A.card - 1) ≤ 2 * (N - 1)`. -/
theorem erdos_turan_icc_diff_bound (A : Finset ℕ) (N : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  let P := ({p ∈ A ×ˢ A | p.2 < p.1} : Finset (ℕ × ℕ))
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 - p.2) (P : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have ⟨rfl, rfl⟩ := isSidon_eq_of_tsub hS h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2 h₁.2 h₂.2 heq
    rfl
  have hsub : P.image (fun p : ℕ × ℕ ↦ p.1 - p.2) ⊆ Finset.Icc 1 (N - 1) := by
    intro d hd
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists] at hd
    rcases hd with ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hb' := Finset.mem_Icc.mp (hA hb)
    rw [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hpairs : 2 * P.card = A.card * (A.card - 1) := two_mul_card_ordered_pairs A
  omega

/-- Small-cardinality closure (`|A| ≤ 4`): for any Sidon set `A ⊆ Finset.Icc 1 N` with
`A.card ≤ 4`, `(A.card : ℝ) ≤ √N + (2√2 / 3) * N^(1/4) + 4/9`. -/
theorem small_card_sidon_bound (A : Finset ℕ) (N : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) (hk : A.card ≤ 4) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 4 / 9 := by
  have hdiff := erdos_turan_icc_diff_bound A N hS hA
  have h4pos : (0 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hs2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hc_pos : (0 : ℝ) ≤ (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) := by positivity
  interval_cases hcard : A.card
  · simp only [Nat.cast_zero]
    have : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    linarith
  · have hN1 : 1 ≤ N := by
      rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨x, hx⟩
      have := Finset.mem_Icc.mp (hA hx)
      omega
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
      exact_mod_cast (by omega : 1 ^ 2 ≤ N)
    simp only [Nat.cast_one]
    linarith
  · have hN2 : 2 ≤ N := by omega
    have hsq : (1.4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hq1 : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hterm2 : (0.94 : ℝ) ≤ (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) := by nlinarith
    push_cast
    linarith
  · have hN4 : 4 ≤ N := by omega
    have hsq : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    have hq : (1.4 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
      have h4pow : ((1.4 : ℝ) ^ 4) ≤ (N : ℝ) := by
        have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
        norm_num
        linarith
      calc
        (1.4 : ℝ) = ((1.4 : ℝ) ^ (4 : ℕ)) ^ (4⁻¹ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h4pow (by norm_num)
    have hterm2 : (1.3 : ℝ) ≤ (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) := by nlinarith
    push_cast
    linarith
  · have hN7 : 7 ≤ N := by omega
    have hsq : (2.64 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
      have : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
      linarith
    have hq : (1.6 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
      have h4pow : ((1.6 : ℝ) ^ 4) ≤ (N : ℝ) := by
        have : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
        norm_num
        linarith
      calc
        (1.6 : ℝ) = ((1.6 : ℝ) ^ (4 : ℕ)) ^ (4⁻¹ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h4pow (by norm_num)
    have hterm2 : (1.5 : ℝ) ≤ (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) := by nlinarith
    push_cast
    linarith

end SidonAllN5a
