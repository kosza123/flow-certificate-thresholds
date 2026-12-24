module

public import RitResidueClasses

@[expose] public section

namespace RitPrimeDensity

/-- Each residue that is 1 modulo 8 is an odd square modulo any higher
power of two. This is the dyadic square-lifting step in §6. -/
theorem square_lift_from_eight {a : ℕ} (ha : a % 8 = 1) (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ b^2 ≡ a [MOD 8*2^n] := by
  induction n with
  | zero =>
    refine ⟨1,by decide,?_⟩
    change 1 = a%8
    exact ha.symm
  | succ n ih =>
    obtain ⟨b,hb,hmod⟩ := ih
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd.mp hmod)
    have hk' : (a : ℤ) - (b : ℤ)^2 = (8*(2 : ℤ)^n)*k := by
      exact_mod_cast hk
    by_cases h : k % 2 = 0
    · refine ⟨b,hb,Nat.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
      have hk₂ : k = 2*(k/2) := by omega
      push_cast
      rw [hk', pow_succ]
      nlinarith only [congrArg (fun z : ℤ => (8*(2 : ℤ)^n)*z) hk₂]
    · obtain ⟨v,hv⟩ := hb
      have hv' : (b : ℤ) = 2*(v : ℤ)+1 := by exact_mod_cast hv
      have hk₂ : k = 2*(k/2)+1 := by omega
      refine ⟨b+4*2^n,⟨v+2*2^n, by rw [hv]; ring⟩,
        Nat.modEq_iff_dvd.mpr ⟨k/2-(v : ℤ)-(2 : ℤ)^n,?_⟩⟩
      push_cast
      rw [pow_succ]
      calc
        _ = ((a : ℤ) - (b : ℤ)^2) -
            (8*(2 : ℤ)^n)*(b : ℤ) - 16*((2 : ℤ)^n)^2 := by ring
        _ = _ := by rw [hk', hv']; rw (occs := [1]) [hk₂]; ring

/-- For a quadratic character modulo 2^t*N with N odd, the dyadic portion
of the conductor divides 8. This does not require N to be squarefree. -/
theorem quadratic_conductor_dvd_eight_mul {t N : ℕ} (hN : Odd N)
    [NeZero (2^t*N)] (χ : DirichletCharacter ℂ (2^t*N))
    (hχ : χ^2 = 1) : χ.conductor ∣ 8*N := by
  by_cases ht : t ≤ 3
  · exact χ.conductor_dvd_level.trans
      (Nat.mul_dvd_mul_right (pow_dvd_pow (2 : ℕ) ht) N)
  have ht' : 3 ≤ t := by omega
  have hd : 8*N ∣ 2^t*N := Nat.mul_dvd_mul_right (pow_dvd_pow (2 : ℕ) ht') N
  have hcop : (2^t : ℕ).Coprime N := (Nat.coprime_two_left.mpr hN).pow_left _
  apply (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd).mp
  apply (DirichletCharacter.mem_conductorSet_iff χ).mpr
  refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr fun u hu => ?_
  have hmod : u.val.val ≡ 1 [MOD 8*N] := by
    rwa [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, ← ZMod.natCast_val,
      Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hu
  have h8 : u.val.val % 8 = 1 := hmod.of_dvd (dvd_mul_right 8 N)
  have heN : u.val.val ≡ 1 [MOD N] := hmod.of_dvd (dvd_mul_left N 8)
  obtain ⟨b,_,hbb⟩ := square_lift_from_eight h8 (t-3)
  have hexp : 8*2^(t-3) = (2 : ℕ)^t := by
    change 2^3*2^(t-3) = _
    rw [← pow_add]; congr 1; omega
  rw [hexp] at hbb
  let w := Nat.chineseRemainder hcop b 1
  have hwB : w.val^2 ≡ u.val.val [MOD 2^t] := (w.prop.1.pow _).trans hbb
  have hww : w.val^2 ≡ 1 [MOD N] := by simpa using w.prop.2.pow 2
  have hwN : w.val^2 ≡ u.val.val [MOD N] := hww.trans heN.symm
  have hw := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hwB,hwN⟩
  have hwu : (w.val : ZMod (2^t*N))^2 = u.val := by
    rw [← Nat.cast_pow]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hw).trans (ZMod.natCast_zmod_val u.val)
  have hunit : IsUnit (w.val : ZMod (2^t*N)) :=
    (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hwu.symm ▸ u.isUnit)
  rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← hwu,
    map_pow, ← χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), hχ, MulChar.one_apply hunit]

/-- If the odd squarefree part contributes no prime ≥ 5 to the conductor, the
bounded-conductor alternative of §6 is exactly divisibility by 24. -/
theorem conductor_dvd_twentyFour_of_no_large_prime {f N : ℕ} (hN : Odd N)
    (hs : Squarefree N) (hf : f ∣ 8*N)
    (hlarge : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ f) : f ∣ 24 := by
  have hn : N ≠ 0 := by obtain ⟨k,hk⟩ := hN; omega
  have hf0 : f ≠ 0 := ne_zero_of_dvd_ne_zero (by positivity : 8*N ≠ 0) hf
  have h2N : ¬2 ∣ N := fun h => (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr h)
  have hfn := (Nat.factorization_le_iff_dvd hf0 (by positivity : 8*N ≠ 0)).2 hf
  apply (Nat.factorization_le_iff_dvd hf0 (by decide : (24 : ℕ) ≠ 0)).1
  intro p
  have hb := hfn p
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply] at hb
  have h8 : (8 : ℕ).factorization = Finsupp.single 2 3 :=
    Nat.prime_two.factorization_pow (k := 3)
  have h24 : (24 : ℕ).factorization = Finsupp.single 2 3 + Finsupp.single 3 1 := by
    change (8*3 : ℕ).factorization = _
    rw [Nat.factorization_mul (by decide) (by decide), h8]
    congr 1
    exact (by decide : Nat.Prime 3).factorization
  rw [h8] at hb
  rw [h24, Finsupp.add_apply]
  by_cases hp : p = 2
  · subst p
    have hz : N.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2N
    simpa [hz] using hb
  by_cases h3 : p = 3
  · subst p
    have hN3 := hs.natFactorization_le_one 3
    simpa using hb.trans (show Finsupp.single (M := ℕ) 2 3 3 + N.factorization 3 ≤ 1 by
      simpa using hN3)
  suffices hh : f.factorization p = 0 by simp [hh]
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hpF : p ∈ f.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hpos.ne'
  have hpr := Nat.prime_of_mem_primeFactors hpF
  have h5 : 5 ≤ p := by
    have h2 := hpr.two_le
    by_contra! h
    have heq : p = 4 := by omega
    exact (by decide : ¬Nat.Prime 4) (heq ▸ hpr)
  exact hlarge p hpr h5 (Nat.dvd_of_mem_primeFactors hpF)

end RitPrimeDensity
