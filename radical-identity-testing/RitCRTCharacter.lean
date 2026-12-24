module

public import RitSamplingCombined

/-!
The CRT step in the exceptional-character average. A single prime factor
p ≥ 5 of the conductor suffices, so all other factors are kept together.
-/

@[expose] public section

namespace RitPrimeDensity

def crtRingEquiv {q m n : ℕ} (hq : q = m*n) (hc : m.Coprime n) :
    ZMod q ≃+* ZMod m × ZMod n := by
  subst q
  exact ZMod.chineseRemainder hc

noncomputable def rightCharacter {q m n : ℕ}
    (e : ZMod q ≃+* ZMod m × ZMod n) (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ n where
  toFun := fun j => χ (e.symm (1,j))
  map_one' := by change χ (e.symm 1) = 1; simp
  map_mul' := by
    intro x y
    rw [← map_mul, ← map_mul]
    simp
  map_nonunit' := by
    intro j hj
    apply MulChar.map_nonunit
    intro hu
    have hu' := hu.map e.toRingHom
    have hu'' := hu'.map (RingHom.snd (ZMod m) (ZMod n))
    exact hj (by simpa using hu'')

private theorem rightCharacter_ne_one {q m n : ℕ} [NeZero q]
    (hq : q = m*n) (hc : m.Coprime n) (χ : DirichletCharacter ℂ q)
    (hχ : ¬ χ.FactorsThrough m) :
    rightCharacter (crtRingEquiv hq hc) χ ≠ 1 := by
  let e := crtRingEquiv hq hc
  have hd : m ∣ q := hq ▸ dvd_mul_right m n
  intro htriv
  apply hχ
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).2
  intro u hu
  have hunit := MonoidHom.mem_ker.mp hu
  have hcast : ((ZMod.unitsMap hd) u : ZMod m) = (u.val.val : ZMod m) := by
    rw [ZMod.unitsMap_val, ← ZMod.cast_natCast hd u.val.val, ZMod.natCast_zmod_val]
  have hfst : (e u.val).1 = 1 := by
    calc
      _ = (u.val.val : ZMod m) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u.val]
        rw [map_natCast]
        rfl
      _ = _ := by rw [← hcast, hunit]; rfl
  have hpair : (1,(e u.val).2) = e u.val := Prod.ext hfst.symm rfl
  have hu₂ : IsUnit (e u.val).2 :=
     (u.isUnit.map e.toRingHom).map (RingHom.snd (ZMod m) (ZMod n))
  have heval : (rightCharacter e χ) (e u.val).2 = χ u.val := by
    change χ (e.symm (1,(e u.val).2)) = _
    rw [hpair, e.symm_apply_apply]
  apply MonoidHom.mem_ker.mpr
  rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← heval]
  change rightCharacter (crtRingEquiv hq hc) χ _ = 1
  rw [htriv, MulChar.one_apply hu₂]

private theorem rightCharacter_sum {p : ℕ} (hp : p.Prime)
    (ψ : DirichletCharacter ℂ p) (hψ : ψ ≠ 1) :
    (∑ a ∈ Finset.Ico 2 p, ψ (a : ZMod p)) = -1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hfull : (∑ a ∈ Finset.range p, ψ (a : ZMod p)) = ∑ z : ZMod p, ψ z := by
    apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod p))
    · intro a ha
      exact Finset.mem_univ _
    · intro x hx y hy he
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] using congrArg ZMod.val he
    · intro z hz
      exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intros
      rfl
  rw [Finset.sum_Ico_eq_sub _ hp.two_le, hfull, MulChar.sum_eq_zero_of_ne_one hψ]
  have hz : ψ 0 = 0 := by
    let _ : Fact p.Prime := ⟨hp⟩
    exact MulChar.map_nonunit ψ (by simp)
  have ho : ψ 1 = 1 := map_one ψ
  simp [Finset.sum_range_succ, hz, ho]

def crtClasses (q m n : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Finset.range q).filter fun a => a%m ∈ S ∧ a%n ∈ T

/-- CRT transports a weighted sum on representatives to the product of the
two finite local sets. The summand may be any function on ZMod q. -/
private theorem crt_sum {q m n : ℕ} (hq : q = m*n) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (S T : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n)
    {A : Type*} [AddCommMonoid A] (weight : ZMod q → A) :
    (∑ a ∈ crtClasses q m n S T, weight (a : ZMod q)) =
      ∑ b ∈ S, ∑ c ∈ T, weight ((crtRingEquiv hq hc).symm (b,c)) := by
  rw [← Finset.sum_product S T
    (fun bc : ℕ × ℕ => weight ((crtRingEquiv hq hc).symm ((bc.1 : ZMod m),(bc.2 : ZMod n))))]
  apply Finset.sum_bij (fun a _ => (a%m,a%n))
  · intro a ha
    exact Finset.mem_product.mpr (Finset.mem_filter.mp ha).2
  · intro a ha b hb heq
    have hab := (Nat.modEq_and_modEq_iff_modEq_mul hc).1
      (show a ≡ b [MOD m] ∧ a ≡ b [MOD n] from
        ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    change a % (m*n) = b % (m*n) at hab
    rw [← hq] at hab
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using hab
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    let r := Nat.chineseRemainder hc a b
    have hrm := r.prop.1
    have hrn := r.prop.2
    change r.val%m = a%m at hrm
    change r.val%n = b%n at hrn
    rw [Nat.mod_eq_of_lt (hS a ha)] at hrm
    rw [Nat.mod_eq_of_lt (hT b hb)] at hrn
    refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
      Prod.ext hrm hrn⟩
    · rw [hq]
      exact Nat.chineseRemainder_lt_mul hc a b hm.ne' hn.ne'
    · exact ⟨by rwa [hrm], by rwa [hrn]⟩
  · intro a _
    simp only [ZMod.natCast_mod]
    rw [← show (crtRingEquiv hq hc) (a : ZMod q) = ((a : ZMod m), (a : ZMod n)) from by
          rw [map_natCast]; rfl, RingEquiv.symm_apply_apply]

private theorem crt_character_sum {q m p : ℕ} [NeZero q] (hq : q = m*p)
    (hm : 0 < m) (hp : p.Prime) (hc : m.Coprime p)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < m)
    (χ : DirichletCharacter ℂ q) (hχ : ¬χ.FactorsThrough m) :
    (∑ a ∈ crtClasses q m p S (Finset.Ico 2 p), χ (a : ZMod q)) =
      -∑ b ∈ S, χ ((crtRingEquiv hq hc).symm (b,1)) := by
  let e := crtRingEquiv hq hc
  let ψ := rightCharacter e χ
  have hψ := rightCharacter_ne_one hq hc χ hχ
  rw [crt_sum hq hm hp.pos hc S (Finset.Ico 2 p) hS
    (fun _ ha => (Finset.mem_Ico.mp ha).2) χ, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have hval (c : ℕ) :
      χ (e.symm (b,c)) = χ (e.symm (b,1)) * ψ (c : ZMod p) := by
    change χ (e.symm (b,c)) = χ (e.symm (b,1)) * χ (e.symm (1,c))
    rw [← map_mul, ← map_mul]
    simp
  change (∑ c ∈ Finset.Ico 2 p, χ (e.symm (b,c))) = -χ (e.symm (b,1))
  simp_rw [hval]
  rw [← Finset.mul_sum, rightCharacter_sum hp ψ hψ, mul_neg, mul_one]

private theorem coprime_iff_of_modEq {a b d : ℕ} (h : a ≡ b [MOD d]) :
    a.Coprime d ↔ b.Coprime d := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a d, Nat.gcd_comm b d, Nat.gcd_rec d a, Nat.gcd_rec d b, h]

private theorem sub_one_rem_zero_iff {a p : ℕ} (ha : 1 ≤ a) (hp : 1 < p) :
    (a-1)%p = 0 ↔ a%p = 1 := by
  constructor
  · intro h
    have hh : a-1 ≡ 0 [MOD p] := by simpa [Nat.ModEq] using h
    have hh' := hh.add_right 1
    rw [Nat.sub_add_cancel ha, zero_add] at hh'
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using hh'
  · intro h
    have hh : a ≡ 1 [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using h
    have hh' := hh.sub ha (le_refl 1) (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD p])
    simpa [Nat.ModEq] using hh'

/-- Exactly the eligible classes split into the eligible classes for B*n
and the representatives 2,...,p-1 at the separated prime p. -/
private theorem admissible_split {B n p : ℕ} (hB : 2 ≤ B) (hn : 0 < n) (hp : p.Prime) :
    admissibleClasses B (n*p) =
      crtClasses (B*(n*p)) (B*n) p (admissibleClasses B n) (Finset.Ico 2 p) := by
  ext a
  let m := B*n
  have hm : 0 < m := Nat.mul_pos (by omega) hn
  have hBmod : a % (B*n) % B = a % B := Nat.mod_mod_of_dvd _ (dvd_mul_right B n)
  have han : a ≡ a%m [MOD m] := by simp [Nat.ModEq]
  by_cases haB : a % B = B-1
  · have ha : 1 ≤ a := by
      by_contra! h
      rw [show a=0 by omega, Nat.zero_mod] at haB
      omega
    have haM : 1 ≤ a%m := by
      have hh := hBmod.trans haB
      by_contra! h
      rw [show a%m=0 by omega, Nat.zero_mod] at hh
      omega
    have hsub := (han.of_dvd (dvd_mul_left n B)).sub ha haM (Nat.ModEq.refl 1)
    have hcop1 := coprime_iff_of_modEq hsub
    have hcop2 := coprime_iff_of_modEq han
    have hp0 : a.Coprime p ↔ a%p ≠ 0 := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    have hp1 : (a-1).Coprime p ↔ a%p ≠ 1 := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
        sub_one_rem_zero_iff ha hp.one_lt]
    have hpSet : (a%p ≠ 0 ∧ a%p ≠ 1) ↔ a%p ∈ Finset.Ico 2 p := by
      rw [Finset.mem_Ico]
      have := Nat.mod_lt a hp.pos
      omega
    simp only [admissibleClasses, crtClasses, Finset.mem_filter, Finset.mem_range,
      Nat.mod_lt a (show 0 < B*n from hm), hBmod, haB, true_and]
    rw [Nat.coprime_mul_iff_right (m := n) (n := p),
      show B*(n*p) = m*p from (Nat.mul_assoc B n p).symm,
      Nat.coprime_mul_iff_right, hcop1, hcop2, hp0, hp1, ← hpSet]
    dsimp [m]
    tauto
  · simp [admissibleClasses, crtClasses, haB]


/-- The nonprincipal local factor at a prime p ≥ 5 of the conductor
forces a bound of |A|/3, uniformly for the actual admissible classes. -/
theorem admissible_character_sum_norm_le {t N : ℕ} (ht : 2 ≤ t) (hN : Odd N)
    (hs : Squarefree N) [NeZero (2^t*N)]
    (χ : DirichletCharacter ℂ (2^t*N))
    (he : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ χ.conductor) :
    ‖∑ a ∈ admissibleClasses (2^t) N, χ (a : ZMod (2^t*N))‖ ≤
      ((admissibleClasses (2^t) N).card : ℝ) / 3 := by
  obtain ⟨p,hp,hp5,hpD⟩ := he
  have hpQ := hpD.trans χ.conductor_dvd_level
  have h2 : (2 : ℕ).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have hpn : p ∣ N := by
    rcases (hp.dvd_mul.mp hpQ) with h | h
    · exact False.elim (((hp.coprime_iff_not_dvd).mp (h2.pow_left t).symm) h)
    · exact h
  obtain ⟨n,hn⟩ := hpn
  have hNnp : N = n*p := hn.trans (Nat.mul_comm p n)
  clear hn
  subst N
  obtain ⟨hnp,hnSq,_⟩ := Nat.squarefree_mul_iff.mp hs
  have hnPos : 0 < n := Nat.pos_of_ne_zero hnSq.ne_zero
  let B : ℕ := 2^t
  let m := B*n
  let q := B*(n*p)
  let S := admissibleClasses B n
  let T := Finset.Ico 2 p
  have hB : 2 ≤ B :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t by omega)
  have hm : 0 < m := Nat.mul_pos (by omega) hnPos
  have hq : q = m*p := (Nat.mul_assoc B n p).symm
  have hc : m.Coprime p := (h2.pow_left t).mul_left hnp
  have hS (a : ℕ) (ha : a ∈ S) : a < m :=
    Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hχ : ¬ χ.FactorsThrough m := by
    intro he
    have hD := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
      ((DirichletCharacter.mem_conductorSet_iff χ).2 he)
    exact (hp.coprime_iff_not_dvd.mp hc.symm) (hpD.trans hD)
  have hsplit : admissibleClasses B (n*p) = crtClasses q m p S T :=
    admissible_split hB hnPos hp
  have hsum := crt_character_sum hq hm hp hc S hS χ hχ
  change ‖∑ a ∈ admissibleClasses B (n*p), χ (a : ZMod q)‖ ≤
    ((admissibleClasses B (n*p)).card : ℝ) / 3
  rw [hsplit, hsum]
  have hcard : (crtClasses q m p S T).card = S.card * (p-2) := by
    simpa [T, Finset.sum_const, nsmul_eq_mul] using
      (crt_sum hq hm hp.pos hc S T hS
        (fun _ ha => (Finset.mem_Ico.mp ha).2) (fun _ => (1 : ℕ)))
  let e := crtRingEquiv hq hc
  change ‖-∑ b ∈ S, χ (e.symm (b,1))‖ ≤ _
  calc
    _ = ‖∑ b ∈ S, χ (e.symm (b,1))‖ := norm_neg _
    _ ≤ (S.card : ℝ) := by
      simpa using
        (norm_sum_le_of_le (s := S) (n := fun _ => (1 : ℝ))
          (fun b _ => χ.norm_le_one (e.symm (b,1))))
    _ ≤ _ := by
      rw [hcard, Nat.cast_mul]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 3 ≤ p-2 by omega))
        (Nat.cast_nonneg _)

/-- The signed mean bound needed for the exceptional term. -/
theorem largeConductorMean : LargeConductorMean := by
  intro t N ht hN hs _ z he
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans
    (admissible_character_sum_norm_le ht hN hs z.character he)

/-- §6's exceptional-character dichotomy needs no analytic input. -/
theorem admissibleCharacterDichotomy : AdmissibleCharacterDichotomy :=
  admissibleCharacterDichotomy_of_largeConductorMean largeConductorMean

/-- All arithmetic of the admissible-prime estimate, from the explicit
Thorner–Zaman input. The proof uses no GRH assumption. -/
theorem admissiblePrimeDensity_from_progressions (hTZ : ProgressionEstimate) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ t N x : ℕ, 2 ≤ t → Odd N → Squarefree N →
      (2^t*N)^C ≤ x →
      let q := 2^t*N
      let classes := admissibleClasses (2^t) N
      (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
        (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
          (primesInClasses q x classes).card :=
  admissiblePrimeDensity_of_progressions hTZ admissibleCharacterDichotomy

/-- The mathematical sampler needs only the progressions estimate to
instantiate the exact `Rit.DensityHypothesis` of the published package. -/
theorem basicSampler_density_from_progressions (hTZ : ProgressionEstimate) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ s t D₀ : ℕ, Odd D₀ → 2^t*D₀ ≤ 2^s →
      let B := Rit.progModulus t
      let J := C*(s+2)
      let K := 2^J
      let x := B*K
      Rit.DensityHypothesis B D₀ K (samplerDensity s x) ∧
        0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751/1000 : ℝ)*J :=
  basicSampler_density hTZ admissibleCharacterDichotomy


end RitPrimeDensity
