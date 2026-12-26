import RealData
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact upper bounds from integer WT parameter certificates

Here `A = α/υ`, `B = υβ`. Hence the coefficient is `2√(AB)` and the
cutoff is `4(1+√(B/A))²`. Strict versions refer to the unrounded
energies. The two simultaneous non-strict bounds also give a usable
choice of scale for the diameter inequality.
-/

namespace Sidon.Data.Valid

variable {d : Data}

/-- Simultaneous bounds on both energies after choosing a rational scale. -/
theorem scaled (v : d.Valid) {cn cd rn rd : ℕ} (hcd : 0 < cd) (hrd : 0 < rd)
    (ar : d.an * rn * cd ≤ cn * d.ad * rd)
    (br : d.bn * cd * rd ≤ cn * rn * d.bd) :
    d.A * ((rn : ℝ)/rd) ≤ (cn : ℝ)/cd ∧ d.B ≤ ((cn : ℝ)/cd) * ((rn : ℝ)/rd) := by
  have ha := v.adpos
  have hb := v.bdpos
  constructor
  · rw [A, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    exact_mod_cast ar
  · rw [B, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    exact_mod_cast br

/-- Eliminate the auxiliary scale to bound the coefficient. -/
theorem coeff_le (v : d.Valid) {cn cd rn rd : ℕ}
    (hcn : 0 < cn) (hcd : 0 < cd) (_hrn : 0 < rn) (hrd : 0 < rd)
    (ar : d.an * rn * cd ≤ cn * d.ad * rd)
    (br : d.bn * cd * rd ≤ cn * rn * d.bd) :
    2 * Real.sqrt (d.A*d.B) ≤ 2 * ((cn : ℝ)/cd) := by
  obtain ⟨ha,hb⟩ := v.scaled hcd hrd ar br
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    d.A * d.B ≤ d.A * (((cn : ℝ)/cd) * ((rn : ℝ)/rd)) :=
      mul_le_mul_of_nonneg_left hb v.apos.le
    _ = d.A * ((rn : ℝ)/rd) * ((cn : ℝ)/cd) := by ring
    _ ≤ ((cn : ℝ)/cd) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ha (div_pos (by exact_mod_cast hcn)
        (by exact_mod_cast hcd)).le

/-- Direct strict certificate, without slack from an intermediate scale. -/
theorem coeff_lt (v : d.Valid) {cn cd : ℕ} (hcn : 0 < cn) (hcd : 0 < cd)
    (bound : 4 * d.an * d.bn * cd^2 < cn^2 * d.ad * d.bd) :
    2 * Real.sqrt (d.A*d.B) < (cn : ℝ)/cd := by
  have ha := v.adpos
  have hb := v.bdpos
  have h : (4 : ℝ) * d.an * d.bn * (cd : ℝ)^2 < (cn : ℝ)^2 * d.ad * d.bd := by
    exact_mod_cast bound
  rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply (Real.sqrt_lt' (by positivity)).mpr
  rw [A, B]
  field_simp
  linarith

/-- The two inequalities separately bound the ratio and the target cutoff. -/
theorem cutoff_lt (v : d.Valid) {rn rd m : ℕ} (hrn : 0 < rn) (hrd : 0 < rd)
    (ratio : d.bn * d.ad * rd^2 < rn^2 * d.an * d.bd)
    (cutoff : 4 * (rd + rn)^2 < m * rd^2) :
    4 * (1 + Real.sqrt (d.B/d.A))^2 < (m : ℝ) := by
  have ha := v.adpos
  have hb := v.bdpos
  have hn : 0 < d.an := Nat.sub_pos_of_lt v.ypos
  have hm : (d.bn : ℝ) * d.ad * (rd : ℝ)^2 < (rn : ℝ)^2 * d.an * d.bd := by
    exact_mod_cast ratio
  have ht : 4 * ((rd : ℝ) + rn)^2 < m * (rd : ℝ)^2 := by
    exact_mod_cast cutoff
  have h : Real.sqrt (d.B / d.A) < (rn : ℝ)/rd := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    rw [A,B]
    field_simp
    linarith
  calc
    4 * (1 + Real.sqrt (d.B/d.A))^2 < 4 * (1 + (rn : ℝ)/rd)^2 := by
      have hp := Real.sqrt_nonneg (d.B / d.A)
      have hd : 0 < (rn : ℝ)/rd := by positivity
      nlinarith
    _ < (m : ℝ) := by
      field_simp
      linarith

/-- As in `scaled`, with the denominator-first order in the packed data. -/
theorem scaled' (v : d.Valid) {cn cd rn rd : ℕ} (hcd : 0 < cd) (hrd : 0 < rd)
    (ar : d.an * rn * cd ≤ d.ad * rd * cn)
    (br : d.bn * cd * rd ≤ d.bd * cn * rn) :
    d.A * ((rn : ℝ)/rd) ≤ (cn : ℝ)/cd ∧ d.B ≤ ((cn : ℝ)/cd) * ((rn : ℝ)/rd) := by
  apply v.scaled hcd hrd
  · exact ar.trans_eq (by ring)
  · exact br.trans_eq (by ring)

/-- As in `coeff_le`, with the denominator-first order in the packed data. -/
theorem coeff_le' (v : d.Valid) {cn cd rn rd : ℕ}
    (hcn : 0 < cn) (hcd : 0 < cd) (hrn : 0 < rn) (hrd : 0 < rd)
    (ar : d.an * rn * cd ≤ d.ad * rd * cn)
    (br : d.bn * cd * rd ≤ d.bd * cn * rn) :
    2 * Real.sqrt (d.A*d.B) ≤ 2 * ((cn : ℝ)/cd) := by
  apply v.coeff_le hcn hcd hrn hrd
  · exact ar.trans_eq (by ring)
  · exact br.trans_eq (by ring)

end Sidon.Data.Valid
