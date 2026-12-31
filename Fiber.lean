import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq

/-!
# Projection of a cover of period 15120 onto the 432 fibres

Each modulus has one residue. Its gcd with 35 distinguishes whole-fibre,
row, column and single-cell assignments. The demand counts assignments with
multiplicity. To bound it we separately count the distinct occupied labels.
-/

namespace M8Fiber

open Finset

/-- All eligible moduli, including any added when extending a smaller family. -/
def D : Finset ℕ :=
  (Finset.range 15121).filter (fun d => 8 ≤ d ∧ d ∣ 15120)

theorem mem_D {d : ℕ} : d ∈ D ↔ 8 ≤ d ∧ d ∣ 15120 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h.2)

-- Use mem_D during proofs to avoid reducing a range of length 15121.
attribute [local irreducible] D

private theorem divisor_count_mul {m n : ℕ} (h : Nat.Coprime m n) :
    (Nat.divisors (m * n)).card = (Nat.divisors m).card * (Nat.divisors n).card := by
  rw [h.divisors_mul, card_map, card_attach, card_product]

/-- There are 80 divisors of 15120, exactly seven of them below 8. -/
theorem card_D : D.card = 73 := by
  have hcount : (Nat.divisors 15120).card = 80 := by
    rw [show 15120 = 16 * 27 * (5 * 7) by decide,
        divisor_count_mul (by decide : Nat.Coprime (16 * 27) (5 * 7)),
        divisor_count_mul (by decide : Nat.Coprime 16 27),
        divisor_count_mul (by decide : Nat.Coprime 5 7)]
    decide
  have hsmall : Icc 1 7 ⊆ Nat.divisors 15120 := by
    intro d hd
    have hc : ∀ i : Fin 8, 1 ≤ i.val → i.val ∣ 15120 := by decide
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨hc ⟨d, Nat.lt_succ_of_le hu⟩ hl, by decide⟩
  have hs : D = Nat.divisors 15120 \ Icc 1 7 := by
    ext d
    rw [mem_D, mem_sdiff, Nat.mem_divisors, mem_Icc]
    constructor
    · exact fun ⟨hl, hd⟩ => ⟨⟨hd, by decide⟩, by omega⟩
    · rintro ⟨⟨hd, _⟩, h⟩
      have := Nat.pos_of_dvd_of_pos hd (by decide)
      exact ⟨by omega, hd⟩
  rw [hs, card_sdiff_of_subset hsmall, hcount, Nat.card_Icc]

/-- Moduli of type `g` reaching fibre `x` after projection. -/
def hits (r : ℕ → ℕ) (x : Fin 432) (g : ℕ) : Finset ℕ :=
  D.filter (fun d => Nat.gcd d 35 = g ∧
    x.val % (d / Nat.gcd d 35) = r d % (d / Nat.gcd d 35))

/-- Truncated demand in one fibre. Natural subtraction implements positive parts. -/
def demand (r : ℕ → ℕ) (x : Fin 432) : ℕ :=
  if (hits r x 1).card = 0 then
    (5 - (hits r x 5).card) * (7 - (hits r x 7).card) - (hits r x 35).card
  else 0

/-- Cancelling 35 in the congruence `35 * 432 ≡ 35 * 0 [MOD d]`. -/
theorem projected_dvd {d : ℕ} (hd : d ∈ D) : d / Nat.gcd d 35 ∣ 432 := by
  obtain ⟨h8, hN⟩ := mem_D.mp hd
  have h : 35 * 432 ≡ 35 * 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hN
  exact Nat.modEq_zero_iff_dvd.mp (h.cancel_left_div_gcd (by omega))

theorem gcd_cases (d : ℕ) :
    Nat.gcd d 35 = 1 ∨ Nat.gcd d 35 = 5 ∨ Nat.gcd d 35 = 7 ∨ Nat.gcd d 35 = 35 := by
  have cases : ∀ g : Fin 36, g.val ∣ 35 →
      g.val = 1 ∨ g.val = 5 ∨ g.val = 7 ∨ g.val = 35 := by decide
  have hg := Nat.gcd_dvd_right d 35
  exact cases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg)⟩ hg

/-- Every cell admits a representative in the original period. -/
theorem lift_cell (x : Fin 432) (i j : ℕ) :
    ∃ z : Fin 15120, z.val ≡ x.val [MOD 432] ∧ z.val ≡ i [MOD 5] ∧ z.val ≡ j [MOD 7] := by
  have h₁ : Nat.Coprime 5 7 := by decide
  have h₂ : Nat.Coprime 432 35 := by decide
  obtain ⟨w, hi, hj⟩ := Nat.chineseRemainder h₁ i j
  let z := Nat.chineseRemainder h₂ x.val w
  have hz : z.val < 15120 :=
    Nat.chineseRemainder_lt_mul h₂ x.val w (by decide) (by decide)
  refine ⟨⟨z.val, hz⟩, z.property.1, ?_, ?_⟩
  · exact (z.property.2.of_dvd (by decide : 5 ∣ 35)).trans hi
  · exact (z.property.2.of_dvd (by decide : 7 ∣ 35)).trans hj

/-- Coordinates of a residue in the 432 fibres of size 5 × 7. -/
def coordinates (z : Fin 15120) : Fin 432 × Fin 5 × Fin 7 :=
  (⟨z.val % 432, Nat.mod_lt _ (by decide)⟩,
   ⟨z.val % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨z.val % 7, Nat.mod_lt _ (by decide)⟩)

/-- The CRT identification used in Section 2 is bijective. -/
theorem coordinates_bijective : Function.Bijective coordinates := by
  constructor
  · intro a b hab
    have hx : a.val ≡ b.val [MOD 432] := congrArg (fun p : Fin 432 × Fin 5 × Fin 7 => p.1.val) hab
    have hi : a.val ≡ b.val [MOD 5] := congrArg (fun p : Fin 432 × Fin 5 × Fin 7 => p.2.1.val) hab
    have hj : a.val ≡ b.val [MOD 7] := congrArg (fun p : Fin 432 × Fin 5 × Fin 7 => p.2.2.val) hab
    have hw : a.val ≡ b.val [MOD 35] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 7)).mp ⟨hi, hj⟩
    have hz : a.val ≡ b.val [MOD 15120] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 432 35)).mp ⟨hx, hw⟩
    exact Fin.ext (hz.eq_of_lt_of_lt a.isLt b.isLt)
  · rintro ⟨x, i, j⟩
    obtain ⟨z, hx, hi, hj⟩ := lift_cell x i.val j.val
    exact ⟨z, Prod.ext (Fin.ext (Eq.trans hx (Nat.mod_eq_of_lt x.isLt)))
      (Prod.ext (Fin.ext (Eq.trans hi (Nat.mod_eq_of_lt i.isLt)))
        (Fin.ext (Eq.trans hj (Nat.mod_eq_of_lt j.isLt))))⟩

/-- Row or column labels still available after all assignments of type `g`. -/
def surviving (r : ℕ → ℕ) (x : Fin 432) (g : ℕ) : Finset ℕ :=
  range g \ (hits r x g).image (fun d => r d % g)

/-- Remaining cells after deleting all labelled rows, columns and individual cells. -/
def remaining (r : ℕ → ℕ) (x : Fin 432) : Finset (ℕ × ℕ) :=
  if (hits r x 1).card = 0 then
    (surviving r x 5 ×ˢ surviving r x 7) \
      (hits r x 35).image (fun d => (r d % 5, r d % 7))
  else ∅

theorem surviving_bound (r : ℕ → ℕ) (x : Fin 432) (g : ℕ) :
    g - (hits r x g).card ≤ (surviving r x g).card := by
  let labels := (hits r x g).image (fun d => r d % g)
  calc
    _ ≤ g - labels.card := Nat.sub_le_sub_left card_image_le g
    _ = (range g).card - labels.card := by rw [card_range]
    _ ≤ _ := le_card_sdiff _ _

/-- Repeated labels can only increase the number of cells left over. -/
theorem demand_le_remaining (r : ℕ → ℕ) (x : Fin 432) :
    demand r x ≤ (remaining r x).card := by
  unfold demand remaining
  split
  · let cells := (hits r x 35).image (fun d => (r d % 5, r d % 7))
    let grid := surviving r x 5 ×ˢ surviving r x 7
    have hg : (5 - (hits r x 5).card) * (7 - (hits r x 7).card) ≤ grid.card := by
      rw [show grid.card = _ from card_product (surviving r x 5) (surviving r x 7)]
      exact Nat.mul_le_mul (surviving_bound r x 5) (surviving_bound r x 7)
    calc
      _ ≤ grid.card - (hits r x 35).card := Nat.sub_le_sub_right hg _
      _ ≤ grid.card - cells.card := Nat.sub_le_sub_left card_image_le _
      _ ≤ _ := le_card_sdiff _ _
  · exact Nat.zero_le _

/-- A class covering a point necessarily reaches its fibre. -/
theorem hit_of_class {r : ℕ → ℕ} {x : Fin 432} {d z : ℕ} (hd : d ∈ D)
    (hx : z ≡ x.val [MOD 432]) (hz : z ≡ r d [MOD d]) :
    d ∈ hits r x (Nat.gcd d 35) := by
  refine mem_filter.mpr ⟨hd, rfl, ?_⟩
  exact (hx.symm.of_dvd (projected_dvd hd)).trans
    (hz.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d 35)))

/-- Combining the projected residue with the residue modulo `gcd d 35`
recovers the original class. -/
theorem class_iff {r : ℕ → ℕ} {x : Fin 432} {d z : ℕ} (hd : d ∈ D)
    (hx : z ≡ x.val [MOD 432]) :
    z ≡ r d [MOD d] ↔ d ∈ hits r x (Nat.gcd d 35) ∧ z ≡ r d [MOD Nat.gcd d 35] := by
  constructor
  · intro hz
    exact ⟨hit_of_class hd hx hz, hz.of_dvd (Nat.gcd_dvd_left d 35)⟩
  · rintro ⟨hhit, hg⟩
    have hc : Nat.Coprime (d / Nat.gcd d 35) (Nat.gcd d 35) :=
      Nat.Coprime.of_dvd (projected_dvd hd) (Nat.gcd_dvd_right d 35) (by decide)
    have hm := (hx.of_dvd (projected_dvd hd)).trans (mem_filter.mp hhit).2.2
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm, hg⟩
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left d 35)] at h

/-- Each projected hit reaches at least one point of the fibre and conversely. -/
theorem hit_iff_reached {r : ℕ → ℕ} {x : Fin 432} {d : ℕ} (hd : d ∈ D) :
    d ∈ hits r x (Nat.gcd d 35) ↔
      ∃ z : Fin 15120, z.val ≡ x.val [MOD 432] ∧ z.val ≡ r d [MOD d] := by
  constructor
  · intro h
    obtain ⟨z, hx, hi, hj⟩ := lift_cell x (r d) (r d)
    have hw : z.val ≡ r d [MOD 35] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 7)).mp ⟨hi, hj⟩
    exact ⟨z, hx, (class_iff hd hx).mpr ⟨h, hw.of_dvd (Nat.gcd_dvd_right d 35)⟩⟩
  · rintro ⟨z, hx, hz⟩
    exact hit_of_class hd hx hz

private theorem label_eq {z i k d a : ℕ} (hi : i < k) (hz : z ≡ i [MOD k])
    (ha : z ≡ a [MOD d]) (hk : k ∣ d) : a % k = i :=
  Eq.trans (show a % k = i % k from (ha.symm.of_dvd hk).trans hz) (Nat.mod_eq_of_lt hi)

/-- A surviving labelled cell gives an actual uncovered residue modulo 15120. -/
theorem remaining_witness {r : ℕ → ℕ} {x : Fin 432} {i j : ℕ}
    (hij : (i, j) ∈ remaining r x) :
    ∃ z : Fin 15120, z.val ≡ x.val [MOD 432] ∧ z.val % 5 = i ∧ z.val % 7 = j ∧
      ∀ d ∈ D, z.val % d ≠ r d % d := by
  unfold remaining at hij
  split at hij
  case isFalse => exact False.elim (notMem_empty _ hij)
  case isTrue hwhole =>
    obtain ⟨hgrid, hcell⟩ := mem_sdiff.mp hij
    obtain ⟨hrow, hcol⟩ := mem_product.mp hgrid
    obtain ⟨hi, hrow⟩ := mem_sdiff.mp hrow
    obtain ⟨hj, hcol⟩ := mem_sdiff.mp hcol
    have hi' : i < 5 := mem_range.mp hi
    have hj' : j < 7 := mem_range.mp hj
    obtain ⟨z, hx, hzi, hzj⟩ := lift_cell x i j
    refine ⟨z, hx, Eq.trans hzi (Nat.mod_eq_of_lt hi'), Eq.trans hzj (Nat.mod_eq_of_lt hj'), ?_⟩
    intro d hd hz
    have hhit := hit_of_class (r := r) hd hx hz
    have hg := Nat.gcd_dvd_left d 35
    rcases gcd_cases d with h | h | h | h <;> rw [h] at hhit hg
    · exact (Nat.ne_of_gt (card_pos.mpr ⟨d, hhit⟩)) hwhole
    · exact hrow (mem_image.mpr ⟨d, hhit, label_eq hi' hzi hz hg⟩)
    · exact hcol (mem_image.mpr ⟨d, hhit, label_eq hj' hzj hz hg⟩)
    · refine hcell (mem_image.mpr ⟨d, hhit, Prod.ext ?_ ?_⟩)
      · exact label_eq hi' hzi hz (dvd_trans (by decide : 5 ∣ 35) hg)
      · exact label_eq hj' hzj hz (dvd_trans (by decide : 7 ∣ 35) hg)

/-- Actual uncovered residues in a fixed fibre, over a single period. -/
def uncovered (r : ℕ → ℕ) (x : Fin 432) : Finset ℕ :=
  (range 15120).filter (fun z => z ≡ x.val [MOD 432] ∧ ∀ d ∈ D, z % d ≠ r d % d)

/-- Section 2's lower bound, including the case of labels that coincide. -/
theorem demand_le_uncovered (r : ℕ → ℕ) (x : Fin 432) :
    demand r x ≤ (uncovered r x).card := by
  have hs : remaining r x ⊆ (uncovered r x).image (fun z => (z % 5, z % 7)) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨z, hx, hi, hj, hz⟩ := remaining_witness hij
    exact mem_image.mpr ⟨z.val, mem_filter.mpr ⟨mem_range.mpr z.isLt, hx, hz⟩, Prod.ext hi hj⟩
  exact (demand_le_remaining r x).trans ((card_le_card hs).trans card_image_le)

/-- The fibre inequality applied to a complete period of a cover. -/
theorem demand_zero (r : ℕ → ℕ)
    (h : ∀ z : Fin 15120, ∃ d ∈ D, z.val % d = r d % d) (x : Fin 432) :
    demand r x = 0 := by
  by_contra hn
  obtain ⟨z, hz⟩ := card_pos.mp
    (lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (demand_le_uncovered r x))
  obtain ⟨hlt, _, hu⟩ := mem_filter.mp hz
  obtain ⟨d, hd, heq⟩ := h ⟨z, mem_range.mp hlt⟩
  exact hu d hd heq

/-- Translating the cover by `-(r 8 % 8)` normalizes the residue at modulus 8. -/
theorem normalize (r : ℕ → ℕ) (h : ∀ z : ℕ, ∃ d ∈ D, z % d = r d % d) :
    ∃ a : ℕ → ℕ, a 8 = 0 ∧ ∀ z : ℕ, ∃ d ∈ D, z % d = a d % d := by
  let k := r 8 % 8
  have hk : k < 8 := Nat.mod_lt _ (by decide)
  let a := fun d => (r d + (15120 - k)) % d
  refine ⟨a, ?_, ?_⟩
  · change (r 8 + (15120 - k)) % 8 = 0
    omega
  · intro z
    obtain ⟨d, hd, hz⟩ := h (z + k)
    refine ⟨d, hd, ?_⟩
    have hshift : z + k + (15120 - k) ≡ r d + (15120 - k) [MOD d] :=
      Nat.ModEq.add_right _ hz
    rw [Nat.add_assoc, Nat.add_sub_of_le (by omega : k ≤ 15120)] at hshift
    have hN : 15120 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (mem_D.mp hd).2
    exact ((hN.add_left z).symm.trans hshift).trans (Nat.mod_modEq _ _).symm

/-- Any cover yields a normalized assignment with zero demand in every fibre. -/
theorem project_cover (r : ℕ → ℕ) (h : ∀ z : ℕ, ∃ d ∈ D, z % d = r d % d) :
    ∃ a : ℕ → ℕ, a 8 = 0 ∧ ∀ x : Fin 432, demand a x = 0 := by
  obtain ⟨a, ha, hc⟩ := normalize r h
  exact ⟨a, ha, demand_zero a (fun z => hc z.val)⟩

/-- Single-period formulation matching the quantifiers of Theorem 1. -/
theorem project_cover_finite (r : ℕ → ℕ)
    (h : ∀ z : Fin 15120, ∃ d ∈ D, z.val % d = r d % d) :
    ∃ a : ℕ → ℕ, a 8 = 0 ∧ ∀ x : Fin 432, demand a x = 0 := by
  apply project_cover r
  intro z
  obtain ⟨d, hd, heq⟩ := h ⟨z % 15120, Nat.mod_lt _ (by decide)⟩
  exact ⟨d, hd, (Nat.mod_mod_of_dvd z (mem_D.mp hd).2).symm.trans heq⟩

end M8Fiber
