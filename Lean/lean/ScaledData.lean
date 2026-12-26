import RealData
import Stretch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact mass, knot and energy formulas for a rescaled integer witness. -/

open Finset
namespace Sidon.Data
noncomputable section

def W (d : Data) (L i : ℕ) : ℕ → ℝ := Stretch.W L (d.X i)
def Z (d : Data) (L S i : ℕ) : ℕ → ℝ := Stretch.Z d.n L S (d.Y i)

variable {d : Data} {L S : ℕ}

theorem Valid.sumW (v : d.Valid) (hL : 0 < L) (i : ℕ) (hi : i < d.k) :
    ∑ r ∈ range (d.n*L), d.W L i r = 1 :=
  Stretch.W_mass _ hL (v.sumX i hi)

theorem Wnonneg (d : Data) (L i r : ℕ) : 0 ≤ d.W L i r :=
  div_nonneg (d.Xnonneg _ _) (Nat.cast_nonneg L)

theorem Znonneg (d : Data) (L S i s : ℕ) : 0 ≤ d.Z L S i s := by
  unfold Z Stretch.Z Stretch.pad
  split_ifs
  · exact d.Ynonneg _ _
  · exact zero_le_one
  · exact d.Ynonneg _ _

theorem Valid.Zmiddle (v : d.Valid) (hL : 0 < L) (hS : 2*d.n*L ≤ S)
    (i : ℕ) (hi : i < d.k) (s : ℕ) (h1 : d.n*L ≤ s) (h2 : s < S) :
    d.Z L S i s = 1 :=
  Stretch.Z_middle _ hL hS (v.mid i hi) s h1 h2

theorem Valid.WZ (v : d.Valid) (hL : 0 < L) (hS : 2*d.n*L ≤ S)
    (q : ℕ) (hq : q < S) :
    1 ≤ ∑ i ∈ range d.k, d.P i * ∑ r ∈ range (d.n*L), d.W L i r * d.Z L S i (r+q) :=
  Stretch.knots d.P d.X d.Y hL hS v.mid v.crossReal q hq

theorem Valid.Wenergy (v : d.Valid) (hL : 0 < L) :
    ∑ i ∈ range d.k, d.P i * ∑ r ∈ range (d.n*L), (d.W L i r)^2 =
      d.B / ((d.n:ℝ) * L) := by
  simp only [W, Stretch.W_sq d.n _ hL, ← mul_div_assoc, ← sum_div, v.Xenergy]
  ring

theorem Valid.Zenergy (v : d.Valid) (hL : 0 < L) (hS : 2*d.n*L ≤ S) :
    ∑ i ∈ range d.k, d.P i * ∑ s ∈ range (S+d.n*L), (d.Z L S i s)^2 =
      (S : ℝ) + d.A * ((d.n:ℝ) * L) := by
  simp only [Z, Stretch.Z_sq _ hL hS, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, v.sumP]
  have h : (∑ i ∈ range d.k, d.P i * ((L:ℝ) * ∑ l ∈ range (3*d.n), (d.Y i l)^2)) =
      (L:ℝ) * ((d.A+2)*(d.n:ℝ)) := by
    rw [← v.Yenergy, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h]
  ring

end
end Sidon.Data
