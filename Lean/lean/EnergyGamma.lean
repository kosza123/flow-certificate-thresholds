import Energy
import Mathlib.Data.Finset.Card

/-!
Finite energy estimate for sets whose nonzero ordered differences have
multiplicity at most g. The window function is the same as for Sidon sets.
-/

open Finset
noncomputable section
namespace GammaEnergy

def Golomb (A : Finset ℕ) (g : ℕ) : Prop :=
  ∀ n : ℤ, n ≠ 0 →
    ((A ×ˢ A).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card ≤ g

private def term (u : ℕ → ℝ) (M a s : ℕ) (i : ℕ × ℕ) : ℝ :=
  if s = i.2 + a*M + i.1 then u i.2 else 0

private def block (U : Finset ℕ) (u : ℕ → ℝ) (M a s : ℕ) : ℝ :=
  ∑ i ∈ range M ×ˢ U, term u M a s i

/-- Include exactly the diagonal pairs indexed by O. -/
private def reps (A O : Finset ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∨ p.1 ∈ O)

private theorem fiber_bound {A O : Finset ℕ} {g : ℕ}
    (hA : Golomb A g) (ho : O.card = g) (n : ℤ) :
    ((reps A O).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card ≤ g := by
  by_cases hn : n = 0
  · rw [← ho]
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      exact (mem_filter.mp hp').2.resolve_left (by omega)
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext he (by omega)
  · apply le_trans _ (hA n hn)
    exact card_le_card (fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)

private theorem unique_strip {M a b j l : ℕ} (ha : j < M) (hb : l < M)
    (he : a*M + j = b*M + l) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

/-- Fixing i=(j,r) and t forces one difference. The remaining data
(s,l) of each collision are then determined by the ordered pair. -/
private theorem bounded_collision (A O S : Finset ℕ) (u : ℕ → ℝ) (M g : ℕ)
    (hA : Golomb A g) (ho : O.card = g) (i : ℕ × ℕ) (t : ℕ)
    (hi : 0 ≤ u i.2) (ht : 0 ≤ u t) :
    ∑ x ∈ S ×ˢ reps A O, ∑ l ∈ range M,
      term u M x.2.1 x.1 i * term u M x.2.2 x.1 (l,t) ≤ (g:ℝ) * (u i.2 * u t) := by
  let C := (S ×ˢ reps A O) ×ˢ range M
  let P (x : (ℕ × ℕ × ℕ) × ℕ) :=
    x.1.1 = i.2 + x.1.2.1*M + i.1 ∧ x.1.1 = t + x.1.2.2*M + x.2
  classical
  have count : (C.filter P).card ≤ g := by
    by_cases h : (C.filter P).Nonempty
    · obtain ⟨⟨⟨s',q⟩,l'⟩, hy⟩ := h
      obtain ⟨hy,py⟩ := mem_filter.mp hy
      simp only [C, mem_product, mem_range] at hy
      simp only [P] at py
      apply le_trans _ (fiber_bound hA ho ((q.1 : ℤ) - (q.2 : ℤ)))
      apply card_le_card_of_injOn (fun x => x.1.2)
      · rintro ⟨⟨s,p⟩,l⟩ hx
        obtain ⟨hx,px⟩ := mem_filter.mp hx
        simp only [C, mem_product, mem_range] at hx
        simp only [P] at px
        have he : (p.1+q.2)*M + l' = (p.2+q.1)*M + l := by
          simp only [Nat.add_mul]
          omega
        have he' := unique_strip hy.2 hx.2 he
        have hdif : (p.1 : ℤ) - (p.2 : ℤ) = (q.1 : ℤ) - (q.2 : ℤ) := by omega
        exact mem_filter.mpr ⟨hx.1.2, hdif⟩
      · rintro ⟨⟨s,p⟩,l⟩ hx ⟨⟨r,z⟩,m⟩ hz he
        change p = z at he
        subst z
        have px := (mem_filter.mp hx).2
        have pz := (mem_filter.mp hz).2
        simp only [P] at px pz
        have hsr : s = r := by omega
        have hlm : l = m := by omega
        subst r
        subst m
        rfl
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  rw [← sum_product']
  calc
    _ = ∑ x ∈ C, if P x then u i.2 * u t else 0 := by
      refine sum_congr rfl fun x _ => ?_
      simp only [P, term]
      by_cases h : x.1.1 = i.2 + x.1.2.1*M + i.1
      · by_cases h' : x.1.1 = t + x.1.2.2*M + x.2
        · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (And.intro h h')]
        · rw [ite_eq_left h, ite_eq_right h', ite_eq_right (fun he => h' he.2), mul_zero]
      · simp only [h, false_and, ↓reduceIte, zero_mul]
    _ = ((C.filter P).card:ℝ) * (u i.2 * u t) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (mul_nonneg hi ht)

private theorem main_sum (A O U S : Finset ℕ) (u : ℕ → ℝ) (M g : ℕ)
    (hA : Golomb A g) (ho : O.card = g) (hu : ∀ r ∈ U, 0 ≤ u r)
    (hmass : ∑ r ∈ U, u r = 1) :
    ∑ s ∈ S, ∑ p ∈ reps A O, block U u M p.1 s * block U u M p.2 s ≤ (g:ℝ)*M := by
  rw [← sum_product']
  simp_rw [block, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range M ×ˢ U, ∑ t ∈ U, (g:ℝ) * (u i.2 * u t) := by
      refine sum_le_sum (fun i hi => ?_)
      simp_rw [sum_product_right (range M) U]
      rw [sum_comm]
      exact sum_le_sum (fun t ht =>
        bounded_collision A O S u M g hA ho i t (hu _ (mem_product.mp hi).2) (hu t ht))
    _ = _ := by
      simp_rw [← mul_sum, hmass, mul_one]
      rw [sum_product]
      simp [hmass]

private theorem column_bound (U S : Finset ℕ) (u : ℕ → ℝ) (M a j : ℕ) :
    ∑ s ∈ S, (∑ r ∈ U, term u M a s (j,r))^2 ≤ ∑ r ∈ U, u r ^ 2 := by
  calc
    _ = ∑ s ∈ S, ∑ r ∈ U, if s = r+a*M+j then u r ^ 2 else 0 := by
      refine sum_congr rfl (fun s _ => ?_)
      simp only [term]
      by_cases h : ∃ r ∈ U, s = r+a*M+j
      · obtain ⟨r, hr, hsr⟩ := h
        rw [sum_eq_single_of_mem r hr, sum_eq_single_of_mem r hr]
        · simp [hsr]
        · intro r' _ hn
          exact ite_eq_right (by omega)
        · intro r' _ hn
          exact ite_eq_right (by omega)
      · push Not at h
        rw [sum_eq_zero (fun r hr => ite_eq_right (h r hr)),
            sum_eq_zero (fun r hr => ite_eq_right (h r hr))]
        simp
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum (fun r _ => ?_)
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact sq_nonneg _

private theorem diagonal_bound (U S : Finset ℕ) (u : ℕ → ℝ) (M a : ℕ) (hM : 0 < M) :
    ∑ s ∈ S, block U u M a s ^ 2 ≤ (M:ℝ)^2 * ∑ r ∈ U, u r ^ 2 := by
  calc
    _ ≤ ∑ s ∈ S, (M:ℝ) * ∑ j ∈ range M, (∑ r ∈ U, term u M a s (j,r)) ^ 2 := by
      refine sum_le_sum (fun s _ => ?_)
      rw [block, sum_product]
      simpa using sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ))
        (fun j => ∑ r ∈ U, term u M a s (j,r))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Nat.cast_pos.mpr hM))
      simpa using sum_le_card_nsmul (range M)
        (fun j => ∑ s ∈ S, (∑ r ∈ U, term u M a s (j,r)) ^ 2)
        (∑ r ∈ U, u r ^ 2) (fun j _ => column_bound U S u M a j)

private theorem separate (A O : Finset ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ A, f a)^2 =
       (∑ p ∈ reps A O, f p.1 * f p.2) + ∑ a ∈ A \ O, f a^2 := by
  rw [sq, sum_mul_sum, ← sum_product']
  let pred := fun p : ℕ × ℕ => p.1 ≠ p.2 ∨ p.1 ∈ O
  have rest : (A ×ˢ A).filter (fun p => ¬ pred p) =
      (A \ O).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product, pred, not_or, not_not, mem_image, mem_sdiff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,hab,hao⟩
      exact ⟨a, ⟨ha,hao⟩, rfl, hab⟩
    · rintro ⟨x, ⟨hx,hxo⟩, rfl, rfl⟩
      exact ⟨⟨hx,hx⟩,rfl,hxo⟩
  rw [← sum_filter_add_sum_filter_not (A ×ˢ A) pred, rest, sum_image]
  · simp only [reps, pred, sq]
  · exact fun a _ b _ he => (Prod.mk.inj he).1

/-- Finite energy bound for nonzero difference multiplicity at most g. -/
theorem energy (A U S : Finset ℕ) (u : ℕ → ℝ) (M g : ℕ)
    (hA : Golomb A g) (hg : g ≤ A.card) (hM : 0 < M)
    (hu : ∀ r ∈ U, 0 ≤ u r) (hmass : ∑ r ∈ U, u r = 1) :
    ∑ s ∈ S, SidonEnergy.h A U u M s ^ 2 ≤
      (g:ℝ)*M + ((A.card:ℝ)-g) * (M:ℝ)^2 * ∑ r ∈ U, u r ^ 2 := by
  obtain ⟨O, hsub, ho⟩ := exists_subset_card_eq hg
  have hb (s : ℕ) : SidonEnergy.h A U u M s = ∑ a ∈ A, block U u M a s := by
    simp only [SidonEnergy.h, block, sum_product, term]
  simp_rw [hb, separate A O]
  rw [sum_add_distrib]
  apply add_le_add (main_sum A O U S u M g hA ho hu hmass)
  rw [sum_comm]
  have aux := sum_le_card_nsmul (A \ O)
    (fun a => ∑ s ∈ S, block U u M a s ^ 2)
    ((M:ℝ)^2 * ∑ r ∈ U, u r ^ 2) (fun a _ => diagonal_bound U S u M a hM)
  rw [card_sdiff_of_subset hsub, ho, nsmul_eq_mul, Nat.cast_sub hg, ← mul_assoc] at aux
  exact aux

end GammaEnergy
