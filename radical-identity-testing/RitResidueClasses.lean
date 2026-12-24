module

public import RitSamplingScale
public import Mathlib.Data.Nat.GCD.BigOperators

/-! Exact count of the actual residue classes in §6 and their lower fraction. -/

@[expose] public section

namespace RitPrimeDensity

private theorem residue_product_card {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (S T : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n) :
    ((Finset.range (m*n)).filter (fun a => a%m ∈ S ∧ a%n ∈ T)).card =
      S.card * T.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a % m, a % n))
  · intro a ha
    exact Finset.mem_product.mpr (Finset.mem_filter.mp ha).2
  · intro a ha b hb heq
    have hab := Nat.modEq_and_modEq_iff_modEq_mul hcop |>.1
      (show a ≡ b [MOD m] ∧ a ≡ b [MOD n] from
        ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    change a % (m*n) = b % (m*n) at hab
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using hab
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    let r := Nat.chineseRemainder hcop a b
    have hrm := r.prop.1
    have hrn := r.prop.2
    change r.val % m = a % m at hrm
    change r.val % n = b % n at hrn
    rw [Nat.mod_eq_of_lt (hS a ha)] at hrm
    rw [Nat.mod_eq_of_lt (hT b hb)] at hrn
    refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul hcop a b hm.ne' hn.ne'), ?_⟩, Prod.ext hrm hrn⟩
    exact ⟨by rwa [hrm], by rwa [hrn]⟩

def oddResidues (P : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ P, p)).filter fun a => ∀ p ∈ P, a % p ≠ 0 ∧ a % p ≠ 1

private theorem coprime_prime_prod {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ a ∈ S, a.Prime) (hpS : p ∉ S) : p.Coprime (∏ a ∈ S, a) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro a ha
  exact hp.coprime_iff_not_dvd.mpr fun h =>
    hpS (((Nat.prime_dvd_prime_iff_eq hp (hS a ha)).mp h).symm ▸ ha)

private theorem oddResidues_card (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    (oddResidues S).card = ∏ p ∈ S, (p-2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [oddResidues]
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hS' q (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
    let m := ∏ q ∈ S, q
    have hm : 0 < m := Finset.prod_pos fun q hq => (hS' q hq).1.pos
    let localSet := Finset.Ico 2 p
    have hcrt := residue_product_card hp.1.pos hm
      (coprime_prime_prod hp.1 (fun q hq => (hS' q hq).1) hpS)
      localSet (oddResidues S) (fun _ ha => (Finset.mem_Ico.mp ha).2)
      (fun _ ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have heq : oddResidues (insert p S) =
        (Finset.range (p*m)).filter (fun a => a%p ∈ localSet ∧ a%m ∈ oddResidues S) := by
      ext a
      simp only [oddResidues, Finset.mem_filter, Finset.prod_insert hpS,
        Finset.mem_range, Finset.forall_mem_insert, localSet, Finset.mem_Ico]
      have hlt : a % p < p := Nat.mod_lt _ hp.1.pos
      have hlt' : a % m < m := Nat.mod_lt _ hm
      have hrem : ∀ q ∈ S, a % m % q = a % q := by
        intro q hq
        exact Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hq)
      have hrest :
          (∀ q ∈ S, a % q ≠ 0 ∧ a % q ≠ 1) ↔
            ∀ q ∈ S, a % m % q ≠ 0 ∧ a % m % q ≠ 1 := by
        constructor <;> intro H q hq
        · simpa only [hrem q hq] using H q hq
        · simpa only [hrem q hq] using H q hq
      change (a < p*m ∧ (a%p ≠ 0 ∧ a%p ≠ 1) ∧ _) ↔
        (a < p*m ∧ (2 ≤ a%p ∧ a%p < p) ∧ a%m < m ∧ _)
      have hfirst : (a % p ≠ 0 ∧ a % p ≠ 1) ↔ 2 ≤ a % p ∧ a % p < p := by omega
      rw [hfirst, ← hrest]
      tauto
    rw [heq, hcrt, ih hS', Finset.prod_insert hpS]
    simp [localSet]

private theorem coprime_of_mod_eq {B a : ℕ} (hB : 2 ≤ B) (ha : a%B = B-1) :
    a.Coprime B := by
  have h : (B-1).Coprime B := by
    conv_rhs => rw [show B = B-1+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  unfold Nat.Coprime at h ⊢
  rwa [Nat.gcd_comm a B, Nat.gcd_rec B a, ha]

private theorem sub_one_mod_zero_iff {a p : ℕ} (ha : 1 ≤ a) (hp : 1 < p) :
    (a-1)%p = 0 ↔ a%p = 1 := by
  have hmod : a%p = ((a-1)%p+1)%p := by
    conv_lhs => rw [← Nat.sub_add_cancel ha]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  constructor
  · intro h
    simpa [h, Nat.mod_eq_of_lt hp] using hmod
  · intro h
    have hh := Nat.mod_lt (a-1) (by omega : 0 < p)
    by_contra hn
    by_cases hlt : (a-1)%p+1 < p
    · rw [Nat.mod_eq_of_lt hlt, h] at hmod
      omega
    · rw [show (a-1)%p+1 = p by omega, Nat.mod_self, h] at hmod
      omega

/-- CRT count for exactly the class set in RitPrimeDensity.admissibleClasses. -/
theorem admissibleClasses_card {t N : ℕ} (ht : 2 ≤ t) (hN : Odd N) (hs : Squarefree N) :
    (admissibleClasses (2^t) N).card = ∏ p ∈ N.primeFactors, (p-2) := by
  let B : ℕ := 2^t
  have hB : 2 ≤ B := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t by omega)
  have hn : 0 < N := by obtain ⟨k,hk⟩ := hN; omega
  have hP p (hp : p ∈ N.primeFactors) : p.Prime ∧ 3 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    by_contra! h
    have heq : p = 2 := by have := hpr.two_le; omega
    subst p
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hpd)
  have hcop : B.Coprime N := (Nat.coprime_two_left.mpr hN).pow_left _
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hcrt := residue_product_card (by omega : 0 < B) hn hcop {B-1}
    (oddResidues N.primeFactors) (by simp; omega)
    (fun _ ha => by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      rwa [hprod] at h)
  have hEq : admissibleClasses B N =
      (Finset.range (B*N)).filter (fun a => a%B ∈ ({B-1} : Finset ℕ) ∧
        a%N ∈ oddResidues N.primeFactors) := by
    ext a
    simp only [admissibleClasses, oddResidues, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton, hprod, Nat.mod_lt _ hn, true_and]
    refine and_congr_right fun _ => and_congr_right fun hab => ?_
    have ha : 1 ≤ a := by
      by_contra! hh
      rw [show a = 0 by omega, Nat.zero_mod] at hab
      omega
    have hg : a.Coprime B := coprime_of_mod_eq hB hab
    have hprodCoprime (b : ℕ) : b.Coprime N ↔ ∀ p ∈ N.primeFactors, b.Coprime p := by
      have hh := @Nat.coprime_prod_right_iff _ b N.primeFactors id
      simpa only [id_eq, hprod] using hh
    rw [Nat.coprime_mul_iff_right, and_iff_right hg, hprodCoprime (a-1), hprodCoprime a]
    constructor
    · intro H p hp
      have hpN := Nat.dvd_of_mem_primeFactors hp
      have hpp := (hP p hp).1
      rw [Nat.mod_mod_of_dvd _ hpN]
      refine ⟨?_, ?_⟩
      · exact fun hz => (hpp.coprime_iff_not_dvd.mp (H.2 p hp).symm)
          (Nat.dvd_of_mod_eq_zero hz)
      · exact fun hz => (hpp.coprime_iff_not_dvd.mp (H.1 p hp).symm)
          (Nat.dvd_of_mod_eq_zero ((sub_one_mod_zero_iff ha hpp.one_lt).2 hz))
    · intro H
      constructor <;> intro p hp
      · by_contra hno
        have hpp := (hP p hp).1
        have hd := hpp.dvd_iff_not_coprime.mpr (fun hh => hno hh.symm)
        exact (H p hp).2 (by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors hp)]
                             exact (sub_one_mod_zero_iff ha hpp.one_lt).1 (Nat.mod_eq_zero_of_dvd hd))
      · apply Nat.Coprime.symm
        apply (hP p hp).1.coprime_iff_not_dvd.mpr
        intro hd
        exact (H p hp).1 (by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors hp),
          Nat.mod_eq_zero_of_dvd hd])
  rw [hEq, hcrt, Finset.card_singleton, one_mul, oddResidues_card _ hP]

private theorem totient_prime_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hS' q (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Nat.totient_mul (coprime_prime_prod hp hS' hpS), Nat.totient_prime hp, ih hS']

private theorem prod_fraction_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    1 / ((S.card : ℝ)+1) ≤ ∏ p ∈ S, (((p-2 : ℕ) : ℝ) / ((p-1 : ℕ) : ℝ)) := by
  induction S using Finset.induction_on_max with
  | empty => norm_num
  | insert p S hmax ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hnot : p ∉ S := fun h => (Nat.lt_irrefl p) (hmax _ h)
    have hcard : S.card ≤ p-3 := by
      have hh := Finset.card_le_card (show S ⊆ Finset.Ico 3 p from
        fun q hq => Finset.mem_Ico.mpr ⟨hS q (Finset.mem_insert_of_mem hq), hmax q hq⟩)
      simpa using hh
    have hlocal :
        ((S.card : ℝ)+1) / ((S.card : ℝ)+2) ≤
          (((p-2 : ℕ) : ℝ) / ((p-1 : ℕ) : ℝ)) := by
      have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
      have hcardR : (S.card : ℝ)+3 ≤ p := by exact_mod_cast (show S.card+3 ≤ p by omega)
      have hd : (0 : ℝ) < (p : ℝ)-1 := by linarith
      have hdc : (0 : ℝ) < (S.card : ℝ)+2 := by positivity
      rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      exact (div_le_div_iff₀ hdc hd).2 (by nlinarith only [hcardR])
    rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot]
    push_cast
    have hpos : (0 : ℝ) < (S.card : ℝ)+1 := by positivity
    calc
      _ = (((S.card : ℝ)+1) / ((S.card : ℝ)+2)) * (1/((S.card : ℝ)+1)) := by
        have hdc : (0 : ℝ) < (S.card : ℝ)+2 := by positivity
        field_simp
        ring
      _ ≤ _ := mul_le_mul hlocal (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
        (one_div_nonneg.mpr hpos.le) (by positivity)

/-- The absolute CRT count gives exactly the density lower bound in §6. -/
theorem admissibleClasses_fraction {t N : ℕ} (ht : 2 ≤ t) (hN : Odd N) (hs : Squarefree N) :
    (2 : ℝ) / (((2^t : ℕ) : ℝ) * ((N.primeFactors.card : ℝ)+1)) ≤
      ((admissibleClasses (2^t) N).card : ℝ) / ((2^t*N).totient : ℝ) := by
  have hn : 0 < N := by obtain ⟨k,hk⟩ := hN; omega
  have hP p (hp : p ∈ N.primeFactors) : p.Prime ∧ 3 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    by_contra! h
    have heq : p = 2 := by have := hpr.two_le; omega
    subst p
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hTotN : N.totient = ∏ p ∈ N.primeFactors, (p-1) := by
    simpa only [Nat.prod_primeFactors_of_squarefree hs] using
      totient_prime_product N.primeFactors (fun p hp => (hP p hp).1)
  have hc : (2^t : ℕ).Coprime N := (Nat.coprime_two_left.mpr hN).pow_left _
  have hdyadic : Nat.totient (2^t) = 2^(t-1) := by
    rw [show t = (t-1)+1 by omega, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have htwo : (2 : ℝ)^t = 2 * (2 : ℝ)^(t-1) := by
    calc
      _ = (2 : ℝ)^((t-1)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ, mul_comm]
  rw [admissibleClasses_card ht hN hs, Nat.totient_mul hc, hdyadic, hTotN]
  push_cast
  change (2 : ℝ) / ((2 : ℝ)^t * ((N.primeFactors.card : ℝ)+1)) ≤
    (∏ p ∈ N.primeFactors, ((p-2 : ℕ) : ℝ)) /
      ((2 : ℝ)^(t-1) * ∏ p ∈ N.primeFactors, ((p-1 : ℕ) : ℝ))
  have hpos : (0 : ℝ) < (2 : ℝ)^(t-1) := by positivity
  rw [htwo]
  calc
    _ = (1 / ((N.primeFactors.card : ℝ)+1)) / ((2 : ℝ)^(t-1)) := by
      have hh : 0 < (N.primeFactors.card : ℝ)+1 := by positivity
      field_simp
    _ ≤ (∏ p ∈ N.primeFactors, ((p-2 : ℕ) : ℝ)) /
        (∏ p ∈ N.primeFactors, ((p-1 : ℕ) : ℝ)) / ((2 : ℝ)^(t-1)) := by
      rw [← Finset.prod_div_distrib]
      exact div_le_div_of_nonneg_right
        (prod_fraction_ge _ (fun p hp => (hP p hp).2)) hpos.le
    _ = _ := by rw [div_div, mul_comm _ ((2 : ℝ)^(t-1))]

/-- The number of odd prime factors is bounded by the binary size used for D. -/
theorem primeFactorCount_le_size {s D₀ : ℕ} (hD₀ : 0 < D₀) (hsize : D₀ ≤ 2^s) :
    (oddSquarefreeKernel D₀).primeFactors.card ≤ s := by
  have hset : (oddSquarefreeKernel D₀).primeFactors = D₀.primeFactors :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hset]
  have htwo : 2^D₀.primeFactors.card ≤ oddSquarefreeKernel D₀ := by
    unfold oddSquarefreeKernel
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    exact fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hrad := Nat.le_of_dvd hD₀ (Nat.prod_primeFactors_dvd D₀)
  by_contra! hh
  have := pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hh
  exact (not_lt_of_ge ((htwo.trans hrad).trans hsize)) this

end RitPrimeDensity
