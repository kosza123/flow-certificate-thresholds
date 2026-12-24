module

public import RitRoots
public import RitBesicovitch
public import RitDensity

/-!
# Top-level theorem: assembly of F1–F5

Parameters of the algorithm: bases `b : Fin m → ℕ`, root degree `D = 2 ^ s * D0` with `D0` odd,
progression modulus `B' = 2 ^ (max s 2)`, candidates `p_k = B' * k - 1`, `k ∈ [1, K]`.
For an admissible candidate the trial evaluates the circuit at the coherent inputs built from a
family `z` of `D`-th roots of the `b_j` in the field with `p_k ^ 2` elements.

Hypotheses (all named and explicit):
* `BesicovitchInjective m D b _` (the external theorem of Besicovitch, injective form),
* `DensityHypothesis B' D0 K θ` (the external analytic density theorem, counting form),
* optionally `NormSizeBound x Λ` (the height bound `|N(x)| ≤ 2 ^ Λ`, not formalized here).
-/

@[expose] public section

namespace Rit

open Pres

/-- The field with `p ^ 2` elements used by a trial (`GaloisField p 2`). -/
abbrev Fp2 (p : ℕ) (hp : p.Prime) : Type := @GaloisField p ⟨hp⟩ 2

/-- The progression modulus `B' = max (2 ^ s) 4 = 2 ^ (max s 2)`. -/
def progModulus (s : ℕ) : ℕ := 2 ^ max s 2

theorem rootDegree_pos (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) : 0 < 2 ^ s * D0 :=
  Nat.mul_pos (pow_pos two_pos s) hD0.pos

theorem progModulus_pos (s : ℕ) : 0 < progModulus s := pow_pos two_pos _

/-- **Named hypothesis (height bound).** `|N(x)| ≤ 2 ^ Λ`. -/
def NormSizeBound {m D : ℕ} {b : Fin m → ℕ} (x : Pres m D b) (Λ : ℕ) : Prop :=
  (Algebra.norm ℤ x).natAbs ≤ 2 ^ Λ

theorem log_le_of_normSizeBound {m D : ℕ} {b : Fin m → ℕ} {x : Pres m D b} {Λ : ℕ}
    (h : NormSizeBound x Λ) : Nat.log 2 (Algebra.norm ℤ x).natAbs ≤ Λ := by
  rcases Nat.eq_zero_or_pos (Algebra.norm ℤ x).natAbs with h0 | hpos
  · rw [h0]; simp
  · exact (Nat.log_mono_right h).trans (by rw [Nat.log_pow one_lt_two])

/-- Every family satisfies the height bound with `Λ = |N(x)|` (so the hypothesis is always
satisfiable; its content is a good value of `Λ`). -/
theorem normSizeBound_trivial {m D : ℕ} {b : Fin m → ℕ} (x : Pres m D b) :
    NormSizeBound x (Algebra.norm ℤ x).natAbs :=
  (Nat.lt_two_pow_self).le

/-- **F1 for the algorithm's candidates.** For an admissible candidate `p = B' k - 1` every
integer has a `D`-th root in `GaloisField p 2`; hence root families for the bases exist. -/
theorem exists_root_family (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m : ℕ} (b : Fin m → ℕ) (k : ℕ)
    (hk : Admissible (progModulus s) D0 k) :
    ∃ z : Fin m → Fp2 (candidate (progModulus s) k) hk.1,
      ∀ j, z j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1) := by
  classical
  set p := candidate (progModulus s) k with hp
  have : Fact p.Prime := ⟨hk.1⟩
  let _ : Fintype (Fp2 p hk.1) := Fintype.ofFinite _
  have hK : Fintype.card (Fp2 p hk.1) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 two_ne_zero
  have hp2 : 2 ≤ p := hk.1.two_le
  have hdvd : 2 ^ s ∣ p + 1 := by
    have h1 : p + 1 = progModulus s * k := by
      simp only [hp, candidate] at hp2 ⊢; omega
    rw [h1]
    exact (pow_dvd_pow 2 (le_max_left s 2)).trans (dvd_mul_right _ _)
  have hroot : ∀ j, ∃ y : Fp2 p hk.1, y ^ (2 ^ s * D0) = (b j : Fp2 p hk.1) := by
    intro j
    obtain ⟨y, hy⟩ := exists_root_intCast (K := Fp2 p hk.1) hK s D0 hdvd hD0 hk.2 (b j : ℤ)
    exact ⟨y, by rw [hy, Int.cast_natCast]⟩
  choose z hz using hroot
  exact ⟨z, hz⟩

open Classical in
/-- **Nonzero side (F4 + F5).** Under `BesicovitchInjective` and `DensityHypothesis`, if the real
value is nonzero then `N(x) ≠ 0` and, for *every* choice of root families at the admissible
candidates, the number of `k ∈ [1, K]` at which the trial reports zero is at most
`(1 - θ) K + ⌊log₂ |N(x)|⌋`, and the number of `k` at which it reports nonzero is at least
`θ K - ⌊log₂ |N(x)|⌋`. -/
theorem rit_nonzero_side (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hB : BesicovitchInjective m (2 ^ s * D0) b (rootDegree_pos s hD0))
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (hreal : realValue (D := 2 ^ s * D0) (b := b) C c r ≠ 0)
    (z : ∀ k (hk : Admissible (progModulus s) D0 k),
      Fin m → Fp2 (candidate (progModulus s) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) :
    Algebra.norm ℤ (circuitClass (D := 2 ^ s * D0) (b := b) C c r) ≠ 0 ∧
    (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
        C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤
      (1 - θ) * K +
        Nat.log 2 (Algebra.norm ℤ (circuitClass (D := 2 ^ s * D0) (b := b) C c r)).natAbs ∧
    θ * K - Nat.log 2 (Algebra.norm ℤ (circuitClass (D := 2 ^ s * D0) (b := b) C c r)).natAbs ≤
      (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
        C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) := by
  classical
  have hD := rootDegree_pos s hD0
  set x := circuitClass (D := 2 ^ s * D0) (b := b) C c r with hx
  have hx0 : x ≠ 0 := class_ne_zero_of_real_ne_zero hD C c r hreal
  have hN : Algebra.norm ℤ x ≠ 0 := pres_norm_ne_zero hD hB hx0
  -- `Z k`: the trial at `k` reports zero.
  let Z : ℕ → Prop := fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
    C.eval (coherentInput m c r (z k hk)) ≠ 0
  have hZ : ∀ k ∈ Finset.Icc 1 K, Admissible (progModulus s) D0 k → Z k →
      (candidate (progModulus s) k : ℤ) ∣ Algebra.norm ℤ x := by
    intro k _ hk hZk
    have h0 : C.eval (coherentInput m c r (z k hk)) = 0 := by
      by_contra hne; exact hZk ⟨hk, hne⟩
    have : Fact (candidate (progModulus s) k).Prime := ⟨hk.1⟩
    let φ := Pres.lift (D := 2 ^ s * D0) (b := b) (z k hk) (hz k hk)
    have hφ : φ x = 0 := by rw [hx, lift_circuitClass]; exact h0
    exact pres_dvd_norm hD hB (F := Fp2 (candidate (progModulus s) k) hk.1)
      (candidate (progModulus s) k) φ hφ
  refine ⟨hN, ?_, ?_⟩
  · have h := count_wrong_zero_le (progModulus s) D0 K (progModulus_pos s) θ hdens _ hN Z hZ
    have hcongr : (Finset.Icc 1 K).filter (fun k => ¬ Admissible (progModulus s) D0 k ∨ Z k) =
        (Finset.Icc 1 K).filter Z := by
      apply Finset.filter_congr
      intro k _
      constructor
      · rintro (h | h)
        · rintro ⟨hk, _⟩; exact h hk
        · exact h
      · exact Or.inr
    rw [hcongr] at h
    exact h
  · have h := count_detect_ge (progModulus s) D0 K (progModulus_pos s) θ hdens _ hN Z hZ
    have hcongr : (Finset.Icc 1 K).filter (fun k => Admissible (progModulus s) D0 k ∧ ¬ Z k) =
        (Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
          C.eval (coherentInput m c r (z k hk)) ≠ 0) := by
      apply Finset.filter_congr
      intro k _
      simp only [Z, not_not]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [hcongr] at h
    exact h

open Classical in
/-- **Nonzero side for an arbitrary representation of the trial fields.** Same counting
statement as `rit_nonzero_side`, for any family of fields `F k` of characteristic `p_k` at the
admissible candidates (e.g. any concrete model of the field with `p_k ^ 2` elements, such as
`F_p[I]/(I^2+1)` once it is known to be a field). -/
theorem rit_nonzero_side_anyField (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hB : BesicovitchInjective m (2 ^ s * D0) b (rootDegree_pos s hD0))
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (hreal : realValue (D := 2 ^ s * D0) (b := b) C c r ≠ 0)
    (F : ℕ → Type*) [∀ k, Field (F k)]
    (hchar : ∀ k, Admissible (progModulus s) D0 k → CharP (F k) (candidate (progModulus s) k))
    (z : ∀ k, Admissible (progModulus s) D0 k → Fin m → F k)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ s * D0) = (b j : F k)) :
    θ * K - Nat.log 2 (Algebra.norm ℤ (circuitClass (D := 2 ^ s * D0) (b := b) C c r)).natAbs ≤
      (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
        C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) := by
  classical
  have hD := rootDegree_pos s hD0
  set x := circuitClass (D := 2 ^ s * D0) (b := b) C c r with hx
  have hN : Algebra.norm ℤ x ≠ 0 :=
    pres_norm_ne_zero hD hB (class_ne_zero_of_real_ne_zero hD C c r hreal)
  let Z : ℕ → Prop := fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
    C.eval (coherentInput m c r (z k hk)) ≠ 0
  have hZ : ∀ k ∈ Finset.Icc 1 K, Admissible (progModulus s) D0 k → Z k →
      (candidate (progModulus s) k : ℤ) ∣ Algebra.norm ℤ x := by
    intro k _ hk hZk
    have h0 : C.eval (coherentInput m c r (z k hk)) = 0 := by
      by_contra hne; exact hZk ⟨hk, hne⟩
    have := hchar k hk
    let φ := Pres.lift (D := 2 ^ s * D0) (b := b) (z k hk) (hz k hk)
    have hφ : φ x = 0 := by rw [hx, lift_circuitClass]; exact h0
    exact pres_dvd_norm hD hB (candidate (progModulus s) k) φ hφ
  have h := count_detect_ge (progModulus s) D0 K (progModulus_pos s) θ hdens _ hN Z hZ
  have hcongr : (Finset.Icc 1 K).filter (fun k => Admissible (progModulus s) D0 k ∧ ¬ Z k) =
      (Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
        C.eval (coherentInput m c r (z k hk)) ≠ 0) := by
    apply Finset.filter_congr
    intro k _
    simp only [Z, not_not]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hcongr] at h
  exact h

open Classical in
/-- **Top-level theorem (assembly of F1–F5).**
Under `BesicovitchInjective`, `DensityHypothesis` and the height bound `NormSizeBound x Λ`:
1. (zero side) if the real value of the circuit is zero, then for *every* prime `p` and *every*
   family of `D`-th roots of the bases in `GaloisField p 2`, the trial evaluates to zero;
2. (roots exist) for every admissible candidate `p_k`, root families exist in
   `GaloisField p_k 2`;
3. (nonzero side) if the real value is nonzero, then for every choice of root families, at
   least `θ K - Λ` of the `k ∈ [1, K]` are admissible and give a nonzero evaluation, and at most
   `(1 - θ) K + Λ` give the answer zero. -/
theorem rit_main (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hB : BesicovitchInjective m (2 ^ s * D0) b (rootDegree_pos s hD0))
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (Λ : ℕ) (hΛ : NormSizeBound (circuitClass (D := 2 ^ s * D0) (b := b) C c r) Λ) :
    (realValue (D := 2 ^ s * D0) (b := b) C c r = 0 →
      ∀ (p : ℕ) [Fact p.Prime] (w : Fin m → GaloisField p 2),
        (∀ j, w j ^ (2 ^ s * D0) = (b j : GaloisField p 2)) →
        C.eval (coherentInput m c r w) = 0) ∧
    (∀ k (hk : Admissible (progModulus s) D0 k),
      ∃ w : Fin m → Fp2 (candidate (progModulus s) k) hk.1,
        ∀ j, w j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) ∧
    (realValue (D := 2 ^ s * D0) (b := b) C c r ≠ 0 →
      ∀ (z : ∀ k (hk : Admissible (progModulus s) D0 k),
          Fin m → Fp2 (candidate (progModulus s) k) hk.1),
        (∀ k hk j, z k hk j ^ (2 ^ s * D0) =
          (b j : Fp2 (candidate (progModulus s) k) hk.1)) →
        θ * K - Λ ≤ (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ∧
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤ (1 - θ) * K + Λ) := by
  classical
  have hD := rootDegree_pos s hD0
  refine ⟨?_, ?_, ?_⟩
  · intro hreal p _ w hw
    exact zero_side hD hB C c r hreal w hw
  · intro k hk
    exact exists_root_family s hD0 b k hk
  · intro hreal z hz
    obtain ⟨_, hbad, hgood⟩ := rit_nonzero_side s hD0 b C c r hB K θ hdens hreal z hz
    have hlog : (Nat.log 2 (Algebra.norm ℤ (circuitClass (D := 2 ^ s * D0) (b := b)
        C c r)).natAbs : ℝ) ≤ Λ := by
      exact_mod_cast log_le_of_normSizeBound hΛ
    constructor
    · have h1 : θ * K - (Λ : ℝ) ≤ θ * K - (Nat.log 2 (Algebra.norm ℤ
          (circuitClass (D := 2 ^ s * D0) (b := b) C c r)).natAbs : ℝ) := by linarith
      exact h1.trans hgood
    · linarith

open Classical in
/-- **Top-level theorem, fraction form of the nonzero side.** For `K > 0`, the fraction of
`k ∈ [1, K]` that detect a nonzero value is at least `θ - Λ / K`. -/
theorem rit_main_fraction (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (hB : BesicovitchInjective m (2 ^ s * D0) b (rootDegree_pos s hD0))
    (K : ℕ) (hK : 0 < K) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (Λ : ℕ) (hΛ : NormSizeBound (circuitClass (D := 2 ^ s * D0) (b := b) C c r) Λ)
    (hreal : realValue (D := 2 ^ s * D0) (b := b) C c r ≠ 0)
    (z : ∀ k (hk : Admissible (progModulus s) D0 k),
      Fin m → Fp2 (candidate (progModulus s) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) :
    θ - (Λ : ℝ) / K ≤
      (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
        C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) / K := by
  classical
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have h := ((rit_main s hD0 b C c r hB K θ hdens Λ hΛ).2.2 hreal z hz).1
  rw [le_div_iff₀ hKR, sub_mul, div_mul_cancel₀ _ hKR.ne']
  exact h

open Classical in
/-- **Top-level theorem stated on the original radicals.** If the inputs `a_i ^ (1/d_i)` have a
coherent presentation over the bases `b_j` (with `D = 2 ^ s * D0`), then a zero value of
`C (a_1 ^ (1/d_1), …)` is accepted at every prime and every root choice, and a nonzero value is
detected at at least `θ K - Λ` candidates, for every choice of root families. -/
theorem rit_main_original (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (C : Circuit n) (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ)
    (hpres : IsCoherentPresentation (D := 2 ^ s * D0) (b := b) a d c e r)
    (hB : BesicovitchInjective m (2 ^ s * D0) b (rootDegree_pos s hD0))
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (Λ : ℕ) (hΛ : NormSizeBound (circuitClass (D := 2 ^ s * D0) (b := b) C c r) Λ) :
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) = 0 →
      ∀ (p : ℕ) [Fact p.Prime] (w : Fin m → GaloisField p 2),
        (∀ j, w j ^ (2 ^ s * D0) = (b j : GaloisField p 2)) →
        C.eval (coherentInput m c r w) = 0) ∧
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) ≠ 0 →
      ∀ (z : ∀ k (hk : Admissible (progModulus s) D0 k),
          Fin m → Fp2 (candidate (progModulus s) k) hk.1),
        (∀ k hk j, z k hk j ^ (2 ^ s * D0) =
          (b j : Fp2 (candidate (progModulus s) k) hk.1)) →
        θ * K - Λ ≤ (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ)) := by
  have hD := rootDegree_pos s hD0
  have heq := realValue_eq_original hD C hpres
  have hmain := rit_main s hD0 b C c r hB K θ hdens Λ hΛ
  refine ⟨fun h0 => hmain.1 (heq ▸ h0), fun hne z hz => (hmain.2.2 (heq ▸ hne) z hz).1⟩

end Rit
