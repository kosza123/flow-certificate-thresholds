import Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Sidon
noncomputable section

theorem sumN_cast (n : ℕ) (f : ℕ → ℕ) :
    (↑(sumN n f) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, sum_range_succ, ih]

namespace Data

def P (d : Data) (i : ℕ) : ℝ := d.p i / (d.pd:ℝ)
def X (d : Data) (i j : ℕ) : ℝ := d.x i j / (d.xd:ℝ)
def Y (d : Data) (i j : ℕ) : ℝ := d.y i j / (d.yd:ℝ)
def A (d : Data) : ℝ := d.an / (d.ad:ℝ)
def B (d : Data) : ℝ := d.bn / (d.bd:ℝ)

variable {d : Data}

theorem Pnonneg (d : Data) (i : ℕ) : 0 ≤ d.P i := by unfold P; positivity
theorem Xnonneg (d : Data) (i j : ℕ) : 0 ≤ d.X i j := by unfold X; positivity
theorem Ynonneg (d : Data) (i j : ℕ) : 0 ≤ d.Y i j := by unfold Y; positivity

theorem Valid.sumP (v : d.Valid) : ∑ i ∈ range d.k, d.P i = 1 := by
  have hp := v.pdpos
  unfold P
  rw [← sum_div, ← sumN_cast, v.psum, div_self (by positivity)]

theorem Valid.sumX (v : d.Valid) (i : ℕ) (hi : i < d.k) :
    ∑ j ∈ range d.n, d.X i j = 1 := by
  have hx := v.xdpos
  unfold X
  rw [← sum_div, ← sumN_cast, v.xsum i hi, div_self (by positivity)]

theorem Valid.mid (v : d.Valid) (i : ℕ) (hi : i < d.k) (l : ℕ) (hl : l < d.n) :
    d.Y i (d.n+l) = 1 := by
  have hy := v.ydpos
  unfold Y
  rw [v.middle i hi l hl, div_self (by positivity)]

theorem Valid.crossReal (v : d.Valid) (j : ℕ) (hj : j ≤ 2*d.n) :
    1 ≤ ∑ i ∈ range d.k, d.P i * ∑ l ∈ range d.n, d.X i l * d.Y i (j+l) := by
  have hp := v.pdpos
  have hx := v.xdpos
  have hy := v.ydpos
  have hc : (d.mass : ℝ) ≤ (d.cross j : ℝ) := by exact_mod_cast v.knots j hj
  apply le_trans ((one_le_div (show (0:ℝ) < d.mass by unfold mass; positivity)).mpr hc)
  apply le_of_eq
  simp only [cross, mass, sumN_cast, Nat.cast_mul, P,X,Y, div_mul_div_comm, ← sum_div]
  ring

theorem Valid.adpos (v : d.Valid) : 0 < d.ad := by
  have hp := v.pdpos
  have hy := v.ydpos
  have hn := v.npos
  unfold ad; positivity

theorem Valid.bdpos (v : d.Valid) : 0 < d.bd := by
  have hp := v.pdpos
  have hx := v.xdpos
  unfold bd; positivity

theorem Valid.apos (v : d.Valid) : 0 < d.A := by
  have ha : 0 < d.an := Nat.sub_pos_of_lt v.ypos
  have hd := v.adpos
  unfold A; positivity

theorem Valid.bpos (v : d.Valid) : 0 < d.B := by
  have hb : 0 < d.bn := Nat.mul_pos v.npos v.xpos
  have hd := v.bdpos
  unfold B; positivity

theorem Valid.Yenergy (v : d.Valid) :
    ∑ i ∈ range d.k, d.P i * ∑ l ∈ range (3*d.n), (d.Y i l)^2 =
      (d.A + 2)*(d.n:ℝ) := by
  have hp := v.pdpos
  have hy := v.ydpos
  have hn := v.npos
  have eq : ∑ i ∈ range d.k, d.P i * ∑ l ∈ range (3*d.n), (d.Y i l)^2 =
      (d.energyY:ℝ) / (d.pd * (d.yd:ℝ)^2) := by
    simp only [energyY, sumN_cast, Nat.cast_mul, Nat.cast_pow, P,Y, div_pow, ← sum_div, div_mul_div_comm]
  rw [eq, A, an, Nat.cast_sub v.ypos.le, ad]
  push_cast
  field_simp
  ring

theorem Valid.Xenergy (v : d.Valid) :
    ∑ i ∈ range d.k, d.P i * ∑ l ∈ range d.n, (d.X i l)^2 = d.B / d.n := by
  have hn := v.npos
  have eq : ∑ i ∈ range d.k, d.P i * ∑ l ∈ range d.n, (d.X i l)^2 =
      (d.energyX:ℝ) / (d.bd:ℝ) := by
    simp only [bd, energyX, sumN_cast, Nat.cast_mul, Nat.cast_pow, P,X, div_pow, ← sum_div, div_mul_div_comm]
  rw [eq,B,bn,Nat.cast_mul]
  have h : (d.n:ℝ) ≠ 0 := by positivity
  field_simp

end Data
end
end Sidon
