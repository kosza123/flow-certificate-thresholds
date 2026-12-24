module

public import RitFree
public import RitMain

/-!
# An explicit height bound for the norm in the presentation ring

For `x ∈ Pres m D b = ℤ[T]/(T_j^D - b_j)` let `coordSize x` be the `ℓ¹`-norm of the coordinate
vector of `x` in the (unconditional) basis of reduced monomials `∏_j T_j ^ e_j`, `0 ≤ e_j < D`.

* `coordSize` is subadditive, `coordSize (k • x) = |k| · coordSize x`, and
  `coordSize (x * y) ≤ Π · coordSize x · coordSize y` with `Π = baseProd b = ∏_j max (b_j, 1)`.
* For a circuit `C` (expression tree with `size C` nodes), if every leaf `ℓ` satisfies
  `Π · coordSize ℓ ≤ Y` and `Y ≥ 2`, then `Π · coordSize (C.eval) ≤ Y ^ size C`.
* The matrix of multiplication by `x` in the reduced-monomial basis has entries bounded by
  `Π · coordSize x`, and a crude Leibniz bound `|det M| ≤ n! · B ^ n` gives
  `|N(x)| ≤ (D^m)! · (Π · coordSize x) ^ (D^m)`.
* `normSizeBound_circuitClass`: if `Π ≤ 2^y`, all circuit constants and all input monomials
  have size `≤ 2^y` (`y ≥ 1`) and `D ≤ 2^δ`, then
  `|N(circuitClass C c r)| ≤ 2 ^ (D^m · (m·δ + 2·y·size C))`.
No hypothesis of Besicovitch type is used.
-/

@[expose] public section

namespace Rit

open MvPolynomial Pres

-- `Circuit.size` and `Circuit.maxConst` are defined in `RitCircuit` (next to `Circuit.eval`).

/-- The base bound `∏_j max (b_j, 1)`. -/
def baseProd {m : ℕ} (b : Fin m → ℕ) : ℕ := ∏ j, max (b j) 1

variable {m D : ℕ} {b : Fin m → ℕ}

/-- `ℓ¹`-size of the coordinate vector in the basis of reduced monomials. -/
noncomputable def coordSize (hD : 0 < D) (x : Pres m D b) : ℕ :=
  ∑ e, ((presBasis hD).repr x e).natAbs

section coordSize

variable (hD : 0 < D)

theorem presBasis_apply (e : Fin m → Fin D) : presBasis (b := b) hD e = redMon m D b e := by
  simp [presBasis]

theorem coordSize_zero : coordSize hD (0 : Pres m D b) = 0 := by
  simp [coordSize]

theorem coordSize_add (x y : Pres m D b) :
    coordSize hD (x + y) ≤ coordSize hD x + coordSize hD y := by
  unfold coordSize
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [map_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

theorem coordSize_neg (x : Pres m D b) : coordSize hD (-x) = coordSize hD x := by
  simp [coordSize]

theorem coordSize_sub (x y : Pres m D b) :
    coordSize hD (x - y) ≤ coordSize hD x + coordSize hD y := by
  rw [sub_eq_add_neg, ← coordSize_neg hD y]; exact coordSize_add hD x (-y)

theorem coordSize_zsmul (k : ℤ) (x : Pres m D b) :
    coordSize hD (k • x) = k.natAbs * coordSize hD x := by
  unfold coordSize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]

theorem coordSize_sum_le {ι : Type*} (s : Finset ι) (f : ι → Pres m D b) :
    coordSize hD (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coordSize hD (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordSize_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coordSize_add hD _ _).trans (Nat.add_le_add_left ih _)

theorem coordSize_redMon (e : Fin m → Fin D) : coordSize hD (redMon m D b e) = 1 := by
  classical
  rw [coordSize, ← presBasis_apply hD, Module.Basis.repr_self, Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    rw [Finsupp.single_eq_of_ne hf, Int.natAbs_zero]
  · simp

theorem coord_le_coordSize (x : Pres m D b) (e : Fin m → Fin D) :
    ((presBasis hD).repr x e).natAbs ≤ coordSize hD x :=
  Finset.single_le_sum (f := fun e => ((presBasis hD).repr x e).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

theorem redMon_zero_eq_one : redMon m D b (fun _ => ⟨0, hD⟩) = 1 := by
  simp [redMon]

theorem coordSize_intCast (k : ℤ) : coordSize hD (k : Pres m D b) = k.natAbs := by
  have : (k : Pres m D b) = k • redMon m D b (fun _ => ⟨0, hD⟩) := by
    rw [redMon_zero_eq_one, zsmul_eq_mul, mul_one]
  rw [this, coordSize_zsmul, coordSize_redMon, mul_one]

/-- Reduction of an arbitrary monomial to a multiple of a reduced monomial. -/
theorem prod_T_pow_eq (u : Fin m → ℕ) :
    (∏ j, T m D b j ^ u j) =
      ((∏ j, b j ^ (u j / D) : ℕ) : ℤ) • redMon m D b (fun j => ⟨u j % D, Nat.mod_lt _ hD⟩) := by
  rw [zsmul_eq_mul, redMon, Int.cast_natCast, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_lhs => rw [← Nat.div_add_mod (u j) D]
  rw [pow_add, pow_mul, T_pow, Nat.cast_pow]

theorem coordSize_prod_T_pow (u : Fin m → ℕ) :
    coordSize hD (∏ j, T m D b j ^ u j) = ∏ j, b j ^ (u j / D) := by
  rw [prod_T_pow_eq hD, coordSize_zsmul, coordSize_redMon, mul_one, Int.natAbs_natCast]

theorem coordSize_redMon_mul (e f : Fin m → Fin D) :
    coordSize hD (redMon m D b e * redMon m D b f) ≤ baseProd b := by
  have : redMon m D b e * redMon m D b f = ∏ j, T m D b j ^ ((e j : ℕ) + f j) := by
    simp only [redMon, ← Finset.prod_mul_distrib, pow_add]
  rw [this, coordSize_prod_T_pow, baseProd]
  refine Finset.prod_le_prod fun j _ => ?_
  have h1 : ((e j : ℕ) + f j) / D ≤ 1 := by
    have := (e j).isLt; have := (f j).isLt
    have : ((e j : ℕ) + f j) / D < 2 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
    omega
  calc b j ^ (((e j : ℕ) + f j) / D) ≤ (max (b j) 1) ^ (((e j : ℕ) + f j) / D) :=
        Nat.pow_le_pow_left (le_max_left _ _) _
    _ ≤ (max (b j) 1) ^ 1 := Nat.pow_le_pow_right (lt_of_lt_of_le one_pos (le_max_right _ _)) h1
    _ = max (b j) 1 := pow_one _

theorem coordSize_mul_redMon (x : Pres m D b) (f : Fin m → Fin D) :
    coordSize hD (x * redMon m D b f) ≤ baseProd b * coordSize hD x := by
  conv_lhs => rw [← (presBasis hD).sum_repr x]
  rw [Finset.sum_mul]
  refine (coordSize_sum_le hD _ _).trans ?_
  rw [coordSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [smul_mul_assoc, coordSize_zsmul, presBasis_apply, mul_comm]
  exact Nat.mul_le_mul_right _ (coordSize_redMon_mul hD e f)

/-- Submultiplicativity up to the factor `Π = baseProd b`. -/
theorem coordSize_mul (x y : Pres m D b) :
    coordSize hD (x * y) ≤ baseProd b * coordSize hD x * coordSize hD y := by
  conv_lhs => rw [← (presBasis hD).sum_repr y]
  rw [Finset.mul_sum]
  refine (coordSize_sum_le hD _ _).trans ?_
  rw [show coordSize hD y = ∑ f, ((presBasis hD).repr y f).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [mul_smul_comm, coordSize_zsmul, presBasis_apply, mul_comm ((presBasis hD).repr y f).natAbs]
  exact Nat.mul_le_mul_right _ (coordSize_mul_redMon hD x f)

theorem coordSize_coherentInput {n : ℕ} (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ) (i : Fin n) :
    coordSize hD (coherentInput m c r (T m D b) i) = (c i).natAbs * ∏ j, b j ^ (r i j / D) := by
  rw [coherentInput, ← zsmul_eq_mul, coordSize_zsmul, coordSize_prod_T_pow]

end coordSize

/-! ### Circuits -/

theorem pow_add_pow_le {Y : ℕ} (hY : 2 ≤ Y) (a c : ℕ) : Y ^ a + Y ^ c ≤ Y ^ (a + c + 1) := by
  have h1 : Y ^ a ≤ Y ^ (a + c) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Y ^ c ≤ Y ^ (a + c) := Nat.pow_le_pow_right (by omega) (by omega)
  calc Y ^ a + Y ^ c ≤ 2 * Y ^ (a + c) := by omega
    _ ≤ Y * Y ^ (a + c) := Nat.mul_le_mul_right _ hY
    _ = Y ^ (a + c + 1) := by rw [pow_succ, mul_comm]

/-- **Size of a circuit value.** If every leaf has size at most `Y / Π` (`Y ≥ 2`), then the value
of the circuit has size at most `Y ^ size C / Π`. -/
theorem coordSize_eval_le (hD : 0 < D) (Y : ℕ) (hY : 2 ≤ Y) {n : ℕ} (v : Fin n → Pres m D b)
    (hv : ∀ i, baseProd b * coordSize hD (v i) ≤ Y) (C : Circuit n)
    (hc : baseProd b * C.maxConst ≤ Y) :
    baseProd b * coordSize hD (C.eval v) ≤ Y ^ C.size := by
  induction C with
  | const k =>
    simpa [Circuit.eval, Circuit.size, Circuit.maxConst, coordSize_intCast hD] using hc
  | input i => simpa [Circuit.eval, Circuit.size] using hv i
  | add C₁ C₂ ih₁ ih₂ =>
    have h1 := ih₁ ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans hc)
    have h2 := ih₂ ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hc)
    simp only [Circuit.eval, Circuit.size]
    calc baseProd b * coordSize hD (C₁.eval v + C₂.eval v)
        ≤ baseProd b * (coordSize hD (C₁.eval v) + coordSize hD (C₂.eval v)) :=
          Nat.mul_le_mul_left _ (coordSize_add hD _ _)
      _ ≤ Y ^ C₁.size + Y ^ C₂.size := by rw [Nat.mul_add]; omega
      _ ≤ _ := pow_add_pow_le hY _ _
  | sub C₁ C₂ ih₁ ih₂ =>
    have h1 := ih₁ ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans hc)
    have h2 := ih₂ ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hc)
    simp only [Circuit.eval, Circuit.size]
    calc baseProd b * coordSize hD (C₁.eval v - C₂.eval v)
        ≤ baseProd b * (coordSize hD (C₁.eval v) + coordSize hD (C₂.eval v)) :=
          Nat.mul_le_mul_left _ (coordSize_sub hD _ _)
      _ ≤ Y ^ C₁.size + Y ^ C₂.size := by rw [Nat.mul_add]; omega
      _ ≤ _ := pow_add_pow_le hY _ _
  | mul C₁ C₂ ih₁ ih₂ =>
    have h1 := ih₁ ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans hc)
    have h2 := ih₂ ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hc)
    simp only [Circuit.eval, Circuit.size]
    calc baseProd b * coordSize hD (C₁.eval v * C₂.eval v)
        ≤ baseProd b * (baseProd b * coordSize hD (C₁.eval v) * coordSize hD (C₂.eval v)) :=
          Nat.mul_le_mul_left _ (coordSize_mul hD _ _)
      _ = (baseProd b * coordSize hD (C₁.eval v)) * (baseProd b * coordSize hD (C₂.eval v)) := by
          ring
      _ ≤ Y ^ C₁.size * Y ^ C₂.size := Nat.mul_le_mul h1 h2
      _ ≤ Y ^ (C₁.size + C₂.size + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Determinant bound -/

/-- Crude Leibniz bound: `|det M| ≤ n! · B ^ n` when all entries satisfy `|M i j| ≤ B`. -/
theorem abs_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (B : ℤ)
    (h : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ B ^ Fintype.card ι := by
    intro σ
    have habs : |Equiv.Perm.sign σ • ∏ i, M (σ i) i| = |∏ i, M (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [habs, Finset.abs_prod]
    calc ∏ i, |M (σ i) i| ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h _ _)
      _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  calc ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- **Norm bound in the presentation ring.** -/
theorem natAbs_norm_le (hD : 0 < D) (x : Pres m D b) :
    (Algebra.norm ℤ x).natAbs ≤ (D ^ m).factorial * (baseProd b * coordSize hD x) ^ (D ^ m) := by
  classical
  rw [Algebra.norm_eq_matrix_det (presBasis hD)]
  have hcard : Fintype.card (Fin m → Fin D) = D ^ m := by simp
  have h := abs_det_le (Algebra.leftMulMatrix (presBasis hD) x)
    ((baseProd b * coordSize hD x : ℕ) : ℤ) (fun i j => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, presBasis_apply, ← Int.natCast_natAbs]
      exact_mod_cast (coord_le_coordSize hD _ i).trans (coordSize_mul_redMon hD x j))
  rw [hcard] at h
  have h' : ((Algebra.leftMulMatrix (presBasis hD) x).det.natAbs : ℤ) ≤
      (((D ^ m).factorial * (baseProd b * coordSize hD x) ^ (D ^ m) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast h'

/-- **Norm bound for a circuit value in the presentation ring.** -/
theorem natAbs_norm_circuitClass_le (hD : 0 < D) (Y : ℕ) (hY : 2 ≤ Y) {n : ℕ} (C : Circuit n)
    (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hin : ∀ i, baseProd b * ((c i).natAbs * ∏ j, b j ^ (r i j / D)) ≤ Y)
    (hc : baseProd b * C.maxConst ≤ Y) :
    (Algebra.norm ℤ (circuitClass (D := D) (b := b) C c r)).natAbs ≤
      (D ^ m).factorial * Y ^ (C.size * D ^ m) := by
  refine (natAbs_norm_le hD _).trans ?_
  rw [pow_mul]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  exact coordSize_eval_le hD Y hY _
    (fun i => by rw [coordSize_coherentInput]; exact hin i) C hc

/-- `n! ≤ 2 ^ (m·δ·n)` for `n = D ^ m` and `D ≤ 2 ^ δ`. -/
theorem factorial_pow_le {D m δ : ℕ} (hδ : D ≤ 2 ^ δ) :
    (D ^ m).factorial ≤ 2 ^ (D ^ m * (m * δ)) := by
  calc (D ^ m).factorial ≤ (D ^ m) ^ (D ^ m) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (m * δ)) ^ (D ^ m) := by
        apply Nat.pow_le_pow_left
        calc D ^ m ≤ (2 ^ δ) ^ m := Nat.pow_le_pow_left hδ m
          _ = 2 ^ (m * δ) := by rw [← pow_mul, mul_comm]
    _ = 2 ^ (D ^ m * (m * δ)) := by rw [← pow_mul, mul_comm]

/-- **Explicit height bound in the presentation ring.**
If `∏_j max (b_j, 1) ≤ 2^y`, every constant of `C` and every input monomial
`c_i ∏_j T_j^{r_ij}` has coordinate size at most `2^y` (`y ≥ 1`), and `D ≤ 2^δ`, then
`|N(circuitClass C c r)| ≤ 2 ^ (D^m · (m·δ + 2·y·size C))`. -/
theorem normSizeBound_circuitClass (hD : 0 < D) (y δ : ℕ) (hy : 1 ≤ y) (hδ : D ≤ 2 ^ δ)
    {n : ℕ} (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hb : baseProd b ≤ 2 ^ y) (hc : C.maxConst ≤ 2 ^ y)
    (hin : ∀ i, (c i).natAbs * ∏ j, b j ^ (r i j / D) ≤ 2 ^ y) :
    NormSizeBound (circuitClass (D := D) (b := b) C c r) (D ^ m * (m * δ + 2 * y * C.size)) := by
  have hY : 2 ≤ 2 ^ (2 * y) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYy : 2 ^ y * 2 ^ y = 2 ^ (2 * y) := by rw [← pow_add]; ring_nf
  have h := natAbs_norm_circuitClass_le hD (2 ^ (2 * y)) hY C c r
    (fun i => hYy ▸ Nat.mul_le_mul hb (hin i)) (hYy ▸ Nat.mul_le_mul hb hc)
  unfold NormSizeBound
  refine h.trans ?_
  calc (D ^ m).factorial * (2 ^ (2 * y)) ^ (C.size * D ^ m)
      ≤ 2 ^ (D ^ m * (m * δ)) * (2 ^ (2 * y)) ^ (C.size * D ^ m) :=
        Nat.mul_le_mul_right _ (factorial_pow_le hδ)
    _ = 2 ^ (D ^ m * (m * δ + 2 * y * C.size)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring

end Rit
