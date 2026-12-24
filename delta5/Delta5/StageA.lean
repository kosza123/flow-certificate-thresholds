module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Stage A: the real inequality behind `Δ ≤ 5`

For `d ≥ 6` and a real `d × d` array `g` with unit row sums, diagonal entries below `1`, and the
"edge move" inequality `(1 - g i i) * g j j ≤ 2 * g i j - (g i j)^2` for `i ≠ j`, some set `A` of
indices has cut weight `∑_{i ∈ A} ∑_{j ∉ A} g i j > 1`.

Route: summing the move inequality over `j ≠ i` and Cauchy–Schwarz give
`(d - 1) (S - g i i) ≤ 2 (d - 1) - (1 - g i i)` with `S = ∑ g i i`; summing over `i` gives
`S (d - 2) ≤ 2 d - 3`.  Averaging the cut weight over all `3`-element sets gives
`∑_{|A| = 3} cut A = C(d-2, 2) (d - S)`, which exceeds `C(d, 3)` for every `d ≥ 6`
(this reduces to `2 d² - 16 d + 27 > 0`).  Symmetry of `g` is not needed.
-/

open Finset

namespace Delta5

variable {d : ℕ}

/-- Cut weight of a set `A` of indices. -/
noncomputable def cut (g : Fin d → Fin d → ℝ) (A : Finset (Fin d)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j

/-- Summed move inequality plus Cauchy–Schwarz, for one index `i`. -/
lemma step_one (g : Fin d → Fin d → ℝ) (hrow : ∀ i, ∑ j, g i j = 1) (hdiag : ∀ i, g i i < 1)
    (hmove : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2) (i : Fin d) :
    ((d : ℝ) - 1) * ((∑ k, g k k) - g i i) ≤ 2 * ((d : ℝ) - 1) - (1 - g i i) := by
  set r := g i i with hr
  set S := ∑ k, g k k with hS
  set s := (univ : Finset (Fin d)).erase i with hs
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 i)
  have hs_card : (s.card : ℝ) = (d : ℝ) - 1 := by
    rw [hs, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hd1]
    simp
  have hsumS : ∑ j ∈ s, g j j = S - r := by
    have := add_sum_erase (univ : Finset (Fin d)) (fun k => g k k) (mem_univ i)
    rw [hs, hS, hr]; linarith
  have hsumrow : ∑ j ∈ s, g i j = 1 - r := by
    have := add_sum_erase (univ : Finset (Fin d)) (fun k => g i k) (mem_univ i)
    rw [hrow i] at this
    rw [hs, hr]; linarith
  have hsum : ∑ j ∈ s, (1 - r) * g j j ≤ ∑ j ∈ s, (2 * g i j - (g i j) ^ 2) := by
    apply sum_le_sum
    intro j hj
    exact hmove i j (ne_of_mem_erase hj).symm
  rw [← mul_sum, hsumS, sum_sub_distrib, ← mul_sum, hsumrow] at hsum
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun j => g i j) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
  rw [hsumrow, hs_card] at hcs
  set Q := ∑ j ∈ s, g i j ^ 2 with hQ
  have hpos : 0 < 1 - r := by have := hdiag i; rw [← hr] at this; linarith
  have hdnn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have h1 := mul_le_mul_of_nonneg_left hsum hdnn
  have h3 := mul_lt_mul_of_pos_left hcon hpos
  nlinarith [h1, hcs, h3]

/-- Averaging `step_one` over `i`: `S (d - 2) ≤ 2 d - 3`. -/
lemma trace_bound (g : Fin d → Fin d → ℝ) (hrow : ∀ i, ∑ j, g i j = 1)
    (hdiag : ∀ i, g i i < 1)
    (hmove : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2) (hd : 1 ≤ d) :
    (∑ k, g k k) * ((d : ℝ) - 2) ≤ 2 * (d : ℝ) - 3 := by
  have h := sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => step_one g hrow hdiag hmove i)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  set S := ∑ k, g k k
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (d : ℝ) * (S * ((d : ℝ) - 2) - (2 * (d : ℝ) - 3)) ≤ 0 := by nlinarith [h]
  by_contra hc
  have hc := lt_of_not_ge hc
  have := mul_pos hdpos (sub_pos.2 hc)
  linarith

/-- Number of `3`-element sets containing `i` and avoiding `j`. -/
lemma card_three_sets (i j : Fin d) (hij : i ≠ j) :
    ((univ.powersetCard 3).filter (fun A : Finset (Fin d) => i ∈ A ∧ j ∉ A)).card
      = (d - 2).choose 2 := by
  set s := ((univ : Finset (Fin d)).erase i).erase j with hs
  have hscard : s.card = d - 2 := by
    rw [hs, card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
    omega
  rw [← hscard, ← card_powersetCard]
  apply card_nbij' (fun A => A.erase i) (fun B => insert i B)
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hA ⊢
    obtain ⟨hcard, hi, hj⟩ := hA
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxi : x ≠ i := ne_of_mem_erase hx
      have hxA : x ∈ A := mem_of_mem_erase hx
      have hxj : x ≠ j := fun h => hj (h ▸ hxA)
      rw [hs]; exact mem_erase.2 ⟨hxj, mem_erase.2 ⟨hxi, mem_univ x⟩⟩
    · rw [card_erase_of_mem hi, hcard]
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hB ⊢
    obtain ⟨hsub, hcard⟩ := hB
    have hiB : i ∉ B := fun h => by
      have := hsub h; rw [hs] at this; simp at this
    have hjB : j ∉ B := fun h => by
      have := hsub h; rw [hs] at this; simp at this
    refine ⟨?_, mem_insert_self i B, ?_⟩
    · rw [card_insert_of_notMem hiB, hcard]
    · intro h
      rcases mem_insert.1 h with h | h
      · exact hij h.symm
      · exact hjB h
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard] at hA
    exact insert_erase hA.2.1
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hiB : i ∉ B := fun h => by
      have := hB.1 h; rw [hs] at this; simp at this
    exact erase_insert hiB

/-- Cut weight written as a double sum over all pairs. -/
lemma cut_eq_sum_ite (g : Fin d → Fin d → ℝ) (A : Finset (Fin d)) :
    cut g A = ∑ i, ∑ j, if (i ∈ A ∧ j ∉ A) then g i j else 0 := by
  unfold cut
  have h1 : ∀ i, ∑ j ∈ Aᶜ, g i j = ∑ j, if j ∉ A then g i j else 0 := by
    intro i
    rw [← sum_filter]
    congr 1
    ext x; simp
  calc ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j
      = ∑ i, if i ∈ A then ∑ j ∈ Aᶜ, g i j else 0 := by
        rw [← sum_filter]; congr 1; ext x; simp
    _ = ∑ i, ∑ j, if (i ∈ A ∧ j ∉ A) then g i j else 0 := by
        apply sum_congr rfl
        intro i _
        rw [h1 i]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi]

/-- Sum of the cut weights over all `3`-element sets. -/
lemma sum_cut_three (g : Fin d → Fin d → ℝ) (hrow : ∀ i, ∑ j, g i j = 1) :
    ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, cut g A
      = ((d - 2).choose 2 : ℝ) * ((d : ℝ) - ∑ k, g k k) := by
  simp_rw [cut_eq_sum_ite]
  rw [sum_comm]
  have inner : ∀ i j : Fin d,
      ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, (if (i ∈ A ∧ j ∉ A) then g i j else 0)
        = (if i = j then 0 else ((d - 2).choose 2 : ℝ)) * g i j := by
    intro i j
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [card_three_sets i j hij]
      simp [hij]
  calc ∑ i, ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3,
          ∑ j, (if (i ∈ A ∧ j ∉ A) then g i j else 0)
      = ∑ i, ∑ j, ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3,
          (if (i ∈ A ∧ j ∉ A) then g i j else 0) := by
        apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = ∑ i, ∑ j, (if i = j then 0 else ((d - 2).choose 2 : ℝ)) * g i j := by
        simp_rw [inner]
    _ = ∑ i, ((d - 2).choose 2 : ℝ) * (1 - g i i) := by
        apply sum_congr rfl
        intro i _
        have hsplit : ∑ j, (if i = j then 0 else ((d - 2).choose 2 : ℝ)) * g i j
            = ((d - 2).choose 2 : ℝ) * (∑ j, g i j) - ((d - 2).choose 2 : ℝ) * g i i := by
          have hpt : ∀ j, (if i = j then 0 else ((d - 2).choose 2 : ℝ)) * g i j
              = ((d - 2).choose 2 : ℝ) * g i j
                - (if i = j then ((d - 2).choose 2 : ℝ) * g i j else 0) := by
            intro j; split_ifs <;> ring
          simp_rw [hpt]
          rw [sum_sub_distrib, ← mul_sum, sum_ite_eq]
          simp
        rw [hsplit, hrow i]; ring
    _ = ((d - 2).choose 2 : ℝ) * ((d : ℝ) - ∑ k, g k k) := by
        rw [← mul_sum, sum_sub_distrib]
        simp

/-- `C(n + 4, 2) = (n + 4)(n + 3)/2` and `C(n + 6, 3) = (n + 6)(n + 5)(n + 4)/6`, as reals. -/
lemma choose_closed (n : ℕ) :
    ((n + 4).choose 2 : ℝ) = ((n : ℝ) + 4) * ((n : ℝ) + 3) / 2 ∧
    ((n + 6).choose 3 : ℝ) = ((n : ℝ) + 6) * ((n : ℝ) + 5) * ((n : ℝ) + 4) / 6 := by
  have h2 : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m =>
    Nat.cast_choose_two ℝ m
  refine ⟨?_, ?_⟩
  · rw [h2]; push_cast; ring
  · have h := Nat.add_one_mul_choose_eq (n + 5) 2
    have hc : (((n + 5 + 1) * (n + 5).choose 2 : ℕ) : ℝ) = (((n + 5 + 1).choose (2 + 1) * (2 + 1) : ℕ) : ℝ) := by
      rw [h]
    push_cast at hc
    rw [h2] at hc
    push_cast at hc
    have : ((n + 6).choose 3 : ℝ) = ((n + 5 + 1).choose (2 + 1) : ℕ) := by norm_num
    rw [this]
    linarith

/-- **Stage A.** -/
theorem exists_cut_gt_one (hd : 6 ≤ d) (g : Fin d → Fin d → ℝ)
    (hrow : ∀ i, ∑ j, g i j = 1)
    (hdiag : ∀ i, g i i < 1)
    (hmove : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2) :
    ∃ A : Finset (Fin d), 1 < ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j := by
  by_contra hno0
  have hno : ∀ A : Finset (Fin d), cut g A ≤ 1 := fun A => not_lt.mp (fun h => hno0 ⟨A, h⟩)
  have hS := trace_bound g hrow hdiag hmove (by omega)
  have hsum : ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, cut g A
      ≤ (((univ : Finset (Fin d)).powersetCard 3).card : ℝ) := by
    calc ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, cut g A
        ≤ ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, (1 : ℝ) :=
          sum_le_sum (fun A _ => hno A)
      _ = _ := by simp
  rw [sum_cut_three g hrow, card_powersetCard, card_univ, Fintype.card_fin] at hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have e1 : 6 + n - 2 = n + 4 := by omega
  rw [e1] at hsum
  obtain ⟨c2, c3⟩ := choose_closed n
  have c3' : (((6 + n).choose 3 : ℕ) : ℝ)
      = ((n : ℝ) + 6) * ((n : ℝ) + 5) * ((n : ℝ) + 4) / 6 := by
    rw [Nat.add_comm 6 n]; exact c3
  rw [c2, c3'] at hsum
  set S := ∑ k, g k k
  push_cast at hS hsum
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- With x = n + 6:  3(x-2)(x-3)(x-S) ≤ x(x-1)(x-2)  and  S(x-2) ≤ 2x-3  contradict x ≥ 6.
  have hS3 := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 3 * ((n : ℝ) + 3))
  have hpoly : 0 < ((n : ℝ) + 5) * (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3) := by positivity
  nlinarith [hsum, hS3, hpoly]

/-- Stage A in the form requested (with the symmetry hypothesis, which the proof does not use). -/
theorem exists_cut_gt_one_symm (hd : 6 ≤ d) (g : Fin d → Fin d → ℝ)
    (_hsymm : ∀ i j, g i j = g j i)
    (hrow : ∀ i, ∑ j, g i j = 1)
    (hdiag : ∀ i, g i i < 1)
    (hmove : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2) :
    ∃ A : Finset (Fin d), 1 < ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j :=
  exists_cut_gt_one hd g hrow hdiag hmove

end Delta5
