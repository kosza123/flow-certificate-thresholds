import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatDivisors

/-!
# Exact density filter below 20160

There are 2519 positive multiples of eight in the search interval. A necessary
condition for distinct classes of minimum modulus eight to cover a period N
is that their total number of hits, including all eligible divisors, is at
least N. This file checks that exactly 52 periods satisfy that condition.

The numerical check uses complementary divisors, since 142² > 20160.
`density_sum` proves that this optimization computes exactly the original sum.
`reduce` gives the forward implication and `mem_candidates` the equivalence.
Surviving the density test alone does not assert existence of a cover.
-/

namespace M8Candidates

def candidates : List ℕ :=
  [2520, 3360, 3600, 3960, 4320, 4680, 5040, 5760, 6480, 6720, 7200, 7560,
   7920, 8400, 8640, 9240, 9360, 10080, 10560, 10800, 10920, 11088, 11520,
   11760, 11880, 12240, 12600, 12960, 13104, 13200, 13440, 13680, 14040,
   14280, 14400, 15120, 15840, 15960, 16200, 16560, 16632, 16800, 17160,
   17280, 17640, 18000, 18360, 18480, 18720, 19440, 19656, 19800]

/-- The two summands account for divisors below 142 and at least 142,
respectively. The dummy index zero contributes zero whenever `n` is positive. -/
def pair (n k : ℕ) : ℕ :=
  if n % k = 0 then (if 8 ≤ k then n / k else 0) + (if 142 ≤ n / k then k else 0)
  else 0

def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => total n k + pair n k

theorem total_eq (n k : ℕ) : total n k = ∑ j ∈ Finset.range k, pair n j := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Finset.sum_range_succ]

open Finset

private theorem complementary_lt {N d : ℕ} (h : N < 20160) (hd : 142 ≤ d) : N / d < 142 :=
  Nat.div_lt_of_lt_mul (by omega)

/-- Divisors starting at 142 are counted by the complementary divisor,
which is strictly smaller than 142 throughout the search range. -/
private theorem large_sum (N : ℕ) (hN : 0 < N) (h : N < 20160) :
    (∑ d ∈ ((Nat.divisors N).filter (fun d => 8 ≤ d)).filter
        (fun d => ¬ d < 142), N / d) =
    ∑ k ∈ (range 142).filter (fun k => k ∣ N ∧ 142 ≤ N / k), k := by
  apply sum_bij (fun d _ => N / d)
  · intro d hd
    obtain ⟨hd, hn⟩ := mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hl := Nat.le_of_not_gt hn
    refine mem_filter.mpr ⟨mem_range.mpr (complementary_lt h hl),
      Nat.div_dvd_of_dvd hdiv, ?_⟩
    rwa [Nat.div_div_self hdiv hN.ne']
  · intro d hd e he heq
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    have ediv := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    simpa only [Nat.div_div_self hdiv hN.ne', Nat.div_div_self ediv hN.ne'] using
      congrArg (N / ·) heq
  · intro k hk
    obtain ⟨_, hdiv, hl⟩ := mem_filter.mp hk
    refine ⟨N / k, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, by omega⟩, by omega⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv, hN.ne'⟩
    · exact Nat.div_div_self hdiv hN.ne'
  · exact fun _ _ => rfl

theorem density_sum (N : ℕ) (hN : 0 < N) (h : N < 20160) :
    (∑ d ∈ (Nat.divisors N).filter (fun d => 8 ≤ d), N / d) = total N 142 := by
  have small : ((Nat.divisors N).filter (fun d => 8 ≤ d)).filter (· < 142) =
      (range 142).filter (fun k => k ∣ N ∧ 8 ≤ k) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_range]
    constructor
    · rintro ⟨⟨⟨hd, _⟩, h8⟩, hl⟩
      exact ⟨hl, hd, h8⟩
    · rintro ⟨hl, hd, h8⟩
      exact ⟨⟨⟨hd, hN.ne'⟩, h8⟩, hl⟩
  rw [← sum_filter_add_sum_filter_not _ (· < 142), small, large_sum N hN h, total_eq,
    sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hd : N % k = 0 <;> simp [pair, Nat.dvd_iff_mod_eq_zero, hd]

private def keep (n : ℕ) : Bool := decide (n ≤ total n 142)

private def check (n : ℕ) : Bool :=
  if n = 0 then true else if keep n then candidates.contains n else true

/-- Sixty blocks of 42 multiples of eight include zero as a dummy first entry. -/
private def block (i : ℕ) : Bool :=
  (List.range' (8 * i * 42) 42 8).all check

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem blocks (i : ℕ) (h : i < 60) : block i = true := by
  iterate 60
    cases i
    · decide +kernel
    rename_i i
  omega

/-- The density constraint rules out every omitted multiple of eight. -/
theorem reduce (N : ℕ) (hN : 0 < N) (hm : 8 ∣ N) (h : N < 20160)
    (hs : N ≤ ∑ d ∈ (Nat.divisors N).filter (fun d => 8 ≤ d), N / d) :
    N ∈ candidates := by
  rw [density_sum N hN h] at hs
  have hk : keep N = true := decide_eq_true hs
  obtain ⟨k, rfl⟩ := hm
  have hi : k / 42 < 60 := by omega
  have hr : 8 * k ∈ List.range' (8 * (k / 42) * 42) 42 8 := by
    exact List.mem_range'.mpr ⟨k % 42, by omega, by omega⟩
  have hc := List.all_eq_true.mp (blocks _ hi) (8 * k) hr
  rw [check, ite_eq_right hN.ne', ite_eq_left hk] at hc
  exact List.contains_iff_mem.mp hc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pass : candidates.all (fun n =>
    decide (0 < n ∧ 8 ∣ n ∧ n < 20160) && keep n) = true := by decide +kernel

/-- Every period on the list really passes, and the list is exhaustive. -/
theorem mem_candidates (N : ℕ) : N ∈ candidates ↔
    0 < N ∧ 8 ∣ N ∧ N < 20160 ∧
    N ≤ ∑ d ∈ (Nat.divisors N).filter (fun d => 8 ≤ d), N / d := by
  constructor
  · intro hn
    obtain ⟨hv, hk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass N hn)
    obtain ⟨hN, hm, h⟩ := of_decide_eq_true hv
    refine ⟨hN, hm, h, ?_⟩
    rw [density_sum N hN h]
    exact of_decide_eq_true hk
  · rintro ⟨hN, hm, h, hs⟩
    exact reduce N hN hm h hs

theorem length_candidates : candidates.length = 52 := by decide +kernel

theorem nodup_candidates : candidates.Nodup := by decide +kernel

theorem card_candidates : candidates.toFinset.card = 52 :=
  (List.toFinset_card_of_nodup nodup_candidates).trans length_candidates

/-- All positive multiples of eight below 20160. -/
def periods : Finset ℕ :=
  (Finset.range 20160).filter fun n => 0 < n ∧ 8 ∣ n

theorem mem_periods {n : ℕ} : n ∈ periods ↔ 0 < n ∧ 8 ∣ n ∧ n < 20160 := by
  rw [periods, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h, hn, hd⟩ => ⟨hn, hd, h⟩, fun ⟨hn, hd, h⟩ => ⟨h, hn, hd⟩⟩

attribute [local irreducible] periods

theorem card_periods : periods.card = 2519 := by
  have he : (Finset.range 2519).card = periods.card := by
    apply Finset.card_bij (fun i _ => 8 * (i + 1))
    · intro i hi
      have h := Finset.mem_range.mp hi
      exact mem_periods.mpr ⟨by omega, dvd_mul_right _ _, by omega⟩
    · intro i _ j _ he
      omega
    · intro n hn
      obtain ⟨hp, ⟨k, rfl⟩, hl⟩ := mem_periods.mp hn
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [← he, Finset.card_range]

/-- Exactly 52 of the 2519 periods survive the necessary density condition. -/
theorem card_passing :
    (periods.filter fun n =>
      n ≤ ∑ d ∈ (Nat.divisors n).filter (fun d => 8 ≤ d), n / d).card = 52 := by
  have he : (periods.filter fun n =>
      n ≤ ∑ d ∈ (Nat.divisors n).filter (fun d => 8 ≤ d), n / d) = candidates.toFinset := by
    ext n
    rw [Finset.mem_filter, mem_periods, List.mem_toFinset, mem_candidates]
    exact ⟨fun ⟨⟨hp, hm, hl⟩, hs⟩ => ⟨hp, hm, hl, hs⟩,
      fun ⟨hp, hm, hl, hs⟩ => ⟨⟨hp, hm, hl⟩, hs⟩⟩
  rw [he, card_candidates]

end M8Candidates
