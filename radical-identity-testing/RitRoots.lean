module

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# F1. Root existence in a field with `p ^ 2` elements

For a prime `p` with `2 ^ s ∣ p + 1`, an odd `D0` with `gcd (p - 1, D0) = 1`, every element
of `ZMod p` has a `(2 ^ s * D0)`-th root in any field with `p ^ 2` elements (in particular in
`GaloisField p 2`).  The zero element is included.

The proof isolates the exact divisibility fact used:
`gcd (2 ^ s * D0, (p - 1) * (p + 1)) ∣ p + 1`  (`gcd_rootDegree_dvd`).
-/

@[expose] public section

namespace Rit

open Polynomial

/-- In a finite cyclic group of order `e * f`, every `u` with `u ^ e = 1` is an `n`-th power
as soon as `gcd n (e * f)` divides `f`. -/
theorem exists_pow_eq_of_pow_eq_one {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (n e f : ℕ) (hcard : Nat.card G = e * f) (he : 0 < e) (hgcd : Nat.gcd n (e * f) ∣ f)
    (u : G) (hu : u ^ e = 1) : ∃ w : G, w ^ n = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = e * f := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  -- `g ^ (k * e) = 1`, hence `e * f ∣ k * e`, hence `f ∣ k`.
  have h1 : ((e * f : ℕ) : ℤ) ∣ k * e := by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_mul]
    simpa using hu
  have hfk : (f : ℤ) ∣ k := by
    have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
    have : (e : ℤ) * f ∣ e * k := by
      rw [mul_comm (e : ℤ) k]; exact_mod_cast h1
    exact (mul_dvd_mul_iff_left he').mp this
  -- Bezout for `d = gcd n (e * f)`.
  set d := Nat.gcd n (e * f) with hd
  have hdk : (d : ℤ) ∣ k := (Int.natCast_dvd_natCast.mpr hgcd).trans hfk
  obtain ⟨q, hq⟩ := hdk
  have hbez : (d : ℤ) = n * Nat.gcdA n (e * f) + (e * f : ℕ) * Nat.gcdB n (e * f) :=
    Nat.gcd_eq_gcd_ab n (e * f)
  refine ⟨g ^ (Nat.gcdA n (e * f) * q), ?_⟩
  have hgN : g ^ (((e * f : ℕ) : ℤ)) = 1 := by
    rw [← hord, zpow_natCast, pow_orderOf_eq_one]
  rw [← zpow_natCast, ← zpow_mul, hq, hbez]
  have : (Nat.gcdA n (e * f) * q * (n : ℤ)) =
      (n * Nat.gcdA n (e * f) + (e * f : ℕ) * Nat.gcdB n (e * f)) * q -
        ((e * f : ℕ) : ℤ) * (Nat.gcdB n (e * f) * q) := by ring
  rw [this, zpow_sub, zpow_mul (g) ((e * f : ℕ) : ℤ), hgN, one_zpow, inv_one, mul_one]

/-- The exact divisibility fact behind root existence:
`gcd (2 ^ s * D0) ((p - 1) * (p + 1)) ∣ p + 1` when `2 ^ s ∣ p + 1`, `D0` is odd and
`gcd (p - 1, D0) = 1`. -/
theorem gcd_rootDegree_dvd (p s D0 : ℕ) (hs : 2 ^ s ∣ p + 1) (hodd : Odd D0)
    (hcop : Nat.Coprime (p - 1) D0) :
    Nat.gcd (2 ^ s * D0) ((p - 1) * (p + 1)) ∣ p + 1 := by
  have h2D : Nat.Coprime (2 ^ s) D0 := Nat.Coprime.pow_left s (Nat.coprime_two_left.mpr hodd)
  -- split the gcd along the coprime factorization `2 ^ s * D0`
  have hsplit : Nat.gcd (2 ^ s * D0) ((p - 1) * (p + 1)) =
      Nat.gcd (2 ^ s) ((p - 1) * (p + 1)) * Nat.gcd D0 ((p - 1) * (p + 1)) := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ h2D, Nat.gcd_comm _ (2 ^ s), Nat.gcd_comm _ D0]
  have hodd' : Nat.gcd D0 ((p - 1) * (p + 1)) = Nat.gcd D0 (p + 1) :=
    Nat.Coprime.gcd_mul_left_cancel_right (p + 1) hcop
  rw [hsplit, hodd']
  have hA : Nat.gcd (2 ^ s) ((p - 1) * (p + 1)) ∣ p + 1 := (Nat.gcd_dvd_left _ _).trans hs
  have hB : Nat.gcd D0 (p + 1) ∣ p + 1 := Nat.gcd_dvd_right _ _
  have hcopAB : Nat.Coprime (Nat.gcd (2 ^ s) ((p - 1) * (p + 1))) (Nat.gcd D0 (p + 1)) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) h2D)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopAB hA hB

/-- **F1 (general form).**  Let `K` be a field with `p ^ 2` elements which is a `ZMod p`-algebra.
If `2 ^ s ∣ p + 1`, `D0` is odd and `gcd (p - 1, D0) = 1`, then every element of `ZMod p`
(zero included) is a `(2 ^ s * D0)`-th power in `K`. -/
theorem exists_root_of_card_sq {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (hK : Fintype.card K = p ^ 2) (s D0 : ℕ) (hs : 2 ^ s ∣ p + 1)
    (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0) (a : ZMod p) :
    ∃ z : K, z ^ (2 ^ s * D0) = algebraMap (ZMod p) K a := by
  classical
  have hn : 2 ^ s * D0 ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hodd.pos.ne'
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, zero_pow hn]⟩
  set y := algebraMap (ZMod p) K a with hy
  have hy0 : y ≠ 0 := by
    rw [hy]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr ha
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hyp : y ^ (p - 1) = 1 := by
    rw [hy, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
  let u : Kˣ := Units.mk0 y hy0
  have hu : u ^ (p - 1) = 1 := by
    ext; simp [u, hyp]
  have hcard : Nat.card Kˣ = (p - 1) * (p + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hK]
    have : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      cases p with
      | zero => omega
      | succ q => simp [pow_two]; ring_nf; omega
    exact this
  have he : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨w, hw⟩ := exists_pow_eq_of_pow_eq_one (2 ^ s * D0) (p - 1) (p + 1) hcard he
    (gcd_rootDegree_dvd p s D0 hs hodd hcop) u hu
  refine ⟨(w : K), ?_⟩
  have := congrArg Units.val hw
  simpa [u] using this

/-- **F1 (as requested).**  For a prime `p`, `t ≥ 2` with `p ≡ -1 (mod 2 ^ t)`, an odd `D0` with
`gcd (p - 1, D0) = 1`, every element of `ZMod p` is a `(2 ^ s * D0)`-th power in
`GaloisField p 2`, for every `s ≤ t`.  (The hypothesis `t ≥ 2` is not needed for existence; it
only guarantees `p ≡ 3 (mod 4)`, used by the algorithm for the representation `F_p[I]/(I^2+1)`.)
-/
theorem exists_root_galoisField (p : ℕ) [Fact p.Prime] (t : ℕ) (_ht : 2 ≤ t)
    (hpt : 2 ^ t ∣ p + 1) (D0 : ℕ) (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0)
    (s : ℕ) (hst : s ≤ t) (a : ZMod p) :
    ∃ z : GaloisField p 2, z ^ (2 ^ s * D0) = algebraMap (ZMod p) (GaloisField p 2) a := by
  classical
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 two_ne_zero
  exact exists_root_of_card_sq hK s D0 ((pow_dvd_pow 2 hst).trans hpt) hodd hcop a

/-- Corollary used later: every integer has a `(2 ^ s * D0)`-th root in a field with `p ^ 2`
elements of characteristic `p`, under the same hypotheses. -/
theorem exists_root_intCast {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (hK : Fintype.card K = p ^ 2) (s D0 : ℕ) (hs : 2 ^ s ∣ p + 1)
    (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0) (b : ℤ) :
    ∃ z : K, z ^ (2 ^ s * D0) = (b : K) := by
  obtain ⟨z, hz⟩ := exists_root_of_card_sq hK s D0 hs hodd hcop (b : ZMod p)
  exact ⟨z, by rw [hz, map_intCast]⟩

/-! ### F1b. The explicit root formula used by the algorithm

`z = c ^ u * w ^ ε` with `c ^ h = 1`, `D * u ≡ 1 (mod h)`, `w ^ B = -1`, `D = B * D0`, `D0` odd,
satisfies `z ^ D = (-1) ^ ε * c`.  This is a pure identity in any commutative ring. -/

theorem explicit_root_formula {F : Type*} [CommRing F] (B D0 h u ε : ℕ) (hD0 : Odd D0)
    (c w : F) (hc : c ^ h = 1) (hu : (B * D0) * u ≡ 1 [MOD h]) (hw : w ^ B = -1) :
    (c ^ u * w ^ ε) ^ (B * D0) = (-1) ^ ε * c := by
  have hcu : (c ^ u) ^ (B * D0) = c := by
    rw [← pow_mul, mul_comm u]
    -- `c ^ x` depends only on `x mod h`
    have : c ^ ((B * D0) * u) = c ^ (((B * D0) * u) % h) := by
      conv_lhs => rw [← Nat.mod_add_div ((B * D0) * u) h]
      rw [pow_add, pow_mul, hc, one_pow, mul_one]
    rw [this, hu]
    rcases Nat.lt_or_ge 1 h with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, pow_one]
    · interval_cases h <;> simp_all
  have hwD : w ^ (B * D0) = -1 := by
    rw [pow_mul, hw, hD0.neg_one_pow]
  rw [mul_pow, hcu, ← pow_mul, mul_comm ε, pow_mul, hwD, mul_comm]

/-- The common element `w` with `w ^ B = -1`: if `g ^ (M / 2) = -1` and `2 * B ∣ M`,
then `w = g ^ (M / (2 * B))` satisfies `w ^ B = -1`. -/
theorem common_root_neg_one {F : Type*} [Monoid F] [HasDistribNeg F] (M B : ℕ) (hB : 0 < B)
    (g : F) (hdiv : 2 * B ∣ M) (hg : g ^ (M / 2) = -1) : (g ^ (M / (2 * B))) ^ B = -1 := by
  rw [← pow_mul]
  obtain ⟨k, rfl⟩ := hdiv
  have h1 : 2 * B * k / (2 * B) = k := by
    rw [Nat.mul_div_cancel_left k (by omega)]
  have h2 : 2 * B * k / 2 = k * B := by
    rw [show 2 * B * k = 2 * (k * B) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h1]; rw [h2] at hg; exact hg

/-! ### F1c. Divisibility facts used by the explicit algorithm, and its correctness -/

/-- `2 * B ∣ p ^ 2 - 1` when `B ∣ p + 1` and `p` is odd (needed for `w = g ^ ((p^2-1)/(2B))`). -/
theorem two_mul_dvd_sq_sub_one {p B : ℕ} (hB : B ∣ p + 1) (hp : Odd p) : 2 * B ∣ p ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := hp
  have h : p ^ 2 - 1 = (p + 1) * (2 * k) := by
    subst hk; rw [show (2 * k + 1) ^ 2 = (2 * k + 1 + 1) * (2 * k) + 1 by ring]; omega
  rw [h, mul_comm 2 B]
  exact mul_dvd_mul hB (dvd_mul_right 2 k)

/-- For `p ≡ 3 (mod 4)`, `h = (p - 1) / 2` is odd. -/
theorem odd_half_of_mod_four {p : ℕ} (hp4 : p % 4 = 3) : Odd ((p - 1) / 2) := by
  refine ⟨(p - 3) / 4, ?_⟩
  omega

/-- For `p ≡ 3 (mod 4)` and `gcd (p - 1, D0) = 1`, the root degree `2 ^ s * D0` is invertible
modulo `h = (p - 1) / 2`. -/
theorem coprime_rootDegree_half {p : ℕ} (hp4 : p % 4 = 3) (s D0 : ℕ)
    (hcop : Nat.Coprime (p - 1) D0) : Nat.Coprime (2 ^ s * D0) ((p - 1) / 2) := by
  have hodd := odd_half_of_mod_four hp4
  have h1 : Nat.Coprime (2 ^ s) ((p - 1) / 2) :=
    Nat.Coprime.pow_left s (Nat.coprime_two_left.mpr hodd)
  have h2 : Nat.Coprime D0 ((p - 1) / 2) :=
    (hcop.symm).coprime_dvd_right (Nat.div_dvd_of_dvd (by omega))
  exact Nat.Coprime.mul_left h1 h2

/-- Existence of `u = D⁻¹ mod h`. -/
theorem exists_inverse_mod {D h : ℕ} (hcop : Nat.Coprime D h) : ∃ u, D * u ≡ 1 [MOD h] := by
  rcases Nat.lt_or_ge 1 h with h1 | h1
  · obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    refine ⟨u, ?_⟩
    rw [Nat.ModEq, hu.2, Nat.mod_eq_of_lt h1]
  · refine ⟨1, ?_⟩
    interval_cases h
    · simp [Nat.coprime_zero_right] at hcop; subst hcop; rfl
    · exact Nat.modEq_one

/-- Existence of the common element `w` with `w ^ (2 ^ s) = -1` in a field with `p ^ 2`
elements, whenever `2 ^ s ∣ p + 1` (F1 applied to `-1` with `D0 = 1`). -/
theorem exists_w {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (hK : Fintype.card K = p ^ 2) (s : ℕ) (hs : 2 ^ s ∣ p + 1) :
    ∃ w : K, w ^ (2 ^ s) = -1 := by
  obtain ⟨w, hw⟩ := exists_root_of_card_sq hK s 1 hs odd_one (Nat.coprime_one_right _) (-1)
  exact ⟨w, by simpa using hw⟩

/-- **F1c (correctness of the explicit root formula of the algorithm).**
Let `p ≡ 3 (mod 4)` be prime, `D = 2 ^ s * D0` with `D0` odd, `gcd (p - 1, D0) = 1`,
`h = (p - 1) / 2`, `u` with `D * u ≡ 1 (mod h)`, and `w` in a `ZMod p`-algebra `F` with
`w ^ (2 ^ s) = -1`.  For a nonzero residue `b`, put `ε = 0` if `b ^ h = 1` and `ε = 1`
otherwise, and `c = (-1) ^ ε * b`.  Then `z = c ^ u * w ^ ε` satisfies `z ^ D = b`. -/
theorem algorithm_root_correct {p : ℕ} [hp : Fact p.Prime] {F : Type*} [CommRing F]
    [Algebra (ZMod p) F] (hp4 : p % 4 = 3) (s D0 : ℕ) (hodd : Odd D0) (u : ℕ)
    (hu : (2 ^ s * D0) * u ≡ 1 [MOD (p - 1) / 2]) (w : F) (hw : w ^ (2 ^ s) = -1)
    (b : ZMod p) (hb : b ≠ 0) :
    (algebraMap (ZMod p) F (((-1) ^ (if b ^ ((p - 1) / 2) = 1 then 0 else 1) * b) ^ u) *
        w ^ (if b ^ ((p - 1) / 2) = 1 then 0 else 1)) ^ (2 ^ s * D0) =
      algebraMap (ZMod p) F b := by
  set h := (p - 1) / 2 with hh
  have hhodd : Odd h := odd_half_of_mod_four hp4
  have h2h : 2 * h = p - 1 := by omega
  -- `b ^ h = ± 1`
  have hsq : (b ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2h, ZMod.pow_card_sub_one_eq_one hb]
  have hpm : b ^ h = 1 ∨ b ^ h = -1 := mul_self_eq_one_iff.mp (by rw [← pow_two]; exact hsq)
  have : Fact (2 < p) := ⟨by omega⟩
  set ε := if b ^ h = 1 then 0 else 1 with hε
  set c := (-1 : ZMod p) ^ ε * b with hc
  have hch : c ^ h = 1 := by
    rcases hpm with h1 | h1
    · simp [hc, hε, h1]
    · have hne : b ^ h ≠ 1 := by rw [h1]; exact ZMod.neg_one_ne_one
      have hε1 : ε = 1 := by simp [hε, hne]
      rw [hc, hε1, pow_one, mul_pow, h1, hhodd.neg_one_pow]
      ring
  have key := explicit_root_formula (2 ^ s) D0 h u ε hodd (algebraMap (ZMod p) F c) w
    (by rw [← map_pow, hch, map_one]) hu hw
  rw [map_pow, key, hc, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

end Rit
