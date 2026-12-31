import Weight
import Fiber
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
The binary and ternary folds in the native verifier, at the level of
mathematical sums. The same identity applies to all four channels.
-/

namespace M8Fold
open M8Weight

def bucket (f : Fin 432 → ℕ) (m r : ℕ) : ℕ :=
  ∑ x : Fin 432, if x.val % m = r then f x else 0

theorem top (f : Fin 432 → ℕ) (x : Fin 432) :
    bucket f 432 x.val = f x := by
  simp [bucket, Nat.mod_eq_of_lt (Fin.isLt _), Fin.val_inj]

theorem binary (f : Fin 432 → ℕ) (m r : ℕ) (hr : r < m) :
    bucket f m r = bucket f (2*m) r + bucket f (2*m) (r+m) := by
  unfold bucket
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  let y := x.val % (2*m)
  have he : x.val % m = y % m := (Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)).symm
  have hq : y / m < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mod_lt _ (by omega))
  have eq := Nat.mod_add_div y m
  rw [he]
  change (if y % m = r then f x else 0) =
    (if y = r then f x else 0) + (if y = r+m then f x else 0)
  have hl := Nat.mod_lt y (show 0 < m by omega)
  generalize y / m = k at hq eq
  rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> rw [h] at eq <;> simp only [Nat.mul_zero, Nat.mul_one] at eq <;>
    split_ifs <;> omega

theorem ternary (f : Fin 432 → ℕ) (m r : ℕ) (hr : r < m) :
    bucket f m r = bucket f (3*m) r + bucket f (3*m) (r+m) +
      bucket f (3*m) (r+2*m) := by
  unfold bucket
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  let y := x.val % (3*m)
  have he : x.val % m = y % m := (Nat.mod_mod_of_dvd _ (dvd_mul_left m 3)).symm
  have hq : y / m < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mod_lt _ (by omega))
  have eq := Nat.mod_add_div y m
  rw [he]
  change (if y % m = r then f x else 0) = (if y = r then f x else 0) +
    (if y = r+m then f x else 0) + (if y = r+2*m then f x else 0)
  have hl := Nat.mod_lt y (show 0 < m by omega)
  generalize y / m = k at hq eq
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h <;> rw [h] at eq <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.mul_two] at eq <;>
    split_ifs <;> omega

theorem fold_capacity (S : State) (w : Weight) (d : ℕ) :
    cap S w d = (Finset.range (period d)).sup
      (bucket (fun x => w x * (S x).gain (d.gcd 35)) (period d)) := rfl

theorem parent (m : ℕ) (hm : m ∣ 432) (h : m ≠ 432) :
    (if 2*m ∣ 432 then 2*m else 3*m) ∣ 432 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 432) hm
  have test : ∀ i ∈ Finset.range 433, i ∣ 432 → i ≠ 432 →
      (if 2*i ∣ 432 then 2*i else 3*i) ∣ 432 := by decide +kernel
  exact test m (Finset.mem_range.mpr (by omega)) hm h

end M8Fold

