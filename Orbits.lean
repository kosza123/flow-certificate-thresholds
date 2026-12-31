import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Basic

/-!
# Completeness of the branching rule in Section 4 of M8-15120.tex

An assignment records a witness fibre for each projected class. Its value for
index `d` only matters up to `proj d`. In particular residues modulo a divisor
of 432 can be represented by fibres in `Fin 432`. A demand is a function of
the **set of indices** reaching one fibre, so different indices with the same
residue still count separately. The one assumption on this function is that
adding indices cannot raise demand.

* `branch_iff` proves that every successful continuation can be replaced by
  one of the proposed children. The witness permutation can depend on the
  chosen live fibre. No invariance under collapsing an entire orbit is needed.
* `Path` constructs the required permutations and representatives in one
  digit tree, with digits indexed from the least significant end.
* `branch432` specializes the result to the demand formula and moduli
  dividing 15120. `Path.canonical_selects`, `Path.eq_canonical_of_selects`,
  `used2_iff`, `used3_iff`, and `representative_eq` give the numerical digit
  rule and CRT coefficients used by the checker.
-/

namespace M8Orbits

section Branching

variable {D X R : Type} (proj : D → X → R) (t : Set D → ℕ)

/-- Counts only those assignments already made in `S`. -/
def hits (S : Set D) (a : D → X) (x : X) : Set D :=
  {d | d ∈ S ∧ proj d x = proj d (a d)}

def Live (S : Set D) (a : D → X) (x : X) : Prop :=
  0 < t (hits proj S a x)

/-- A complete assignment extending `a` on `S`, with all final demands zero. -/
def Completes (S : Set D) (a b : D → X) : Prop :=
  (∀ d ∈ S, proj d (b d) = proj d (a d)) ∧
  ∀ x, t (hits proj Set.univ b x) = 0

/-- A permutation respecting every available precision and stabilizing the
already assigned projected classes setwise. -/
structure Stabilizes (S : Set D) (a : D → X) (e : Equiv.Perm X) : Prop where
  respects : ∀ d x y, proj d (e x) = proj d (e y) ↔ proj d x = proj d y
  fixes : ∀ d ∈ S, proj d (e (a d)) = proj d (a d)

variable {proj t} {S : Set D} {a b : D → X} {d : D} {e : Equiv.Perm X}

theorem Stabilizes.hits_eq (he : Stabilizes proj S a e) (x : X) :
    hits proj S a (e x) = hits proj S a x := by
  ext i
  change (i ∈ S ∧ proj i (e x) = proj i (a i)) ↔ (i ∈ S ∧ proj i x = proj i (a i))
  refine and_congr_right fun hi => ?_
  exact (he.fixes i hi) ▸ (he.respects i x (a i))

theorem Completes.transport (hb : Completes proj t S a b) (he : Stabilizes proj S a e) :
    Completes proj t S a (e ∘ b) := by
  constructor
  · intro i hi
    exact ((he.respects i (b i) (a i)).mpr (hb.1 i hi)).trans (he.fixes i hi)
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hm : hits proj Set.univ (e ∘ b) (e x) = hits proj Set.univ b x := by
      ext i
      exact and_congr Iff.rfl (he.respects i x (b i))
    rw [hm, hb.2 x]

variable [DecidableEq D]

/-- If the old choice at `d` hits no live fibre, *any* replacement works.
For each fibre losing this hit, the prefix already forces zero demand. -/
theorem Completes.replace_dead (ht : Antitone t) (hd : d ∉ S)
    (hb : Completes proj t S a b)
    (dead : ∀ x, proj d x = proj d (b d) → ¬ Live proj t S a x) (y : X) :
    Completes proj t S a (Function.update b d y) := by
  constructor
  · intro i hi
    have ne : i ≠ d := by rintro rfl; exact hd hi
    rw [Function.update_of_ne ne]
    exact hb.1 i hi
  · intro x
    by_cases h : proj d x = proj d (b d)
    · apply Nat.eq_zero_of_le_zero
      refine le_trans (ht ?_) (Nat.not_lt.mp (dead x h))
      rintro i ⟨hi, hix⟩
      have ne : i ≠ d := by rintro rfl; exact hd hi
      exact ⟨Set.mem_univ _, by rw [Function.update_of_ne ne, hb.1 i hi, hix]⟩
    · apply Nat.eq_zero_of_le_zero
      refine le_trans (ht ?_) (le_of_eq (hb.2 x))
      rintro i ⟨hi, hix⟩
      have ne : i ≠ d := by rintro rfl; exact h hix
      exact ⟨hi, by rw [Function.update_of_ne ne]; exact hix⟩

/-- Branch on all projections of live representatives. The hypothesis
`active` excludes an already solved node with no children. -/
theorem branch_iff (ht : Antitone t) (hd : d ∉ S)
    (active : ∃ x, Live proj t S a x)
    (rep : X → X)
    (move : ∀ x, Live proj t S a x → ∃ e, Stabilizes proj S a e ∧ e x = rep x) :
    (∃ b, Completes proj t S a b) ↔
      ∃ x, Live proj t S a x ∧
        ∃ b, Completes proj t (insert d S) (Function.update a d (rep x)) b := by
  constructor
  · rintro ⟨b, hb⟩
    have live_choice :
        ∃ x c, Live proj t S a x ∧ Completes proj t S a c ∧ proj d x = proj d (c d) := by
      by_cases h : ∃ x, Live proj t S a x ∧ proj d x = proj d (b d)
      · obtain ⟨x, hx, hc⟩ := h
        exact ⟨x, b, hx, hb, hc⟩
      · obtain ⟨x, hx⟩ := active
        refine ⟨x, Function.update b d x, hx, hb.replace_dead ht hd ?_ x, by simp⟩
        exact fun z hz hl => h ⟨z, hl, hz⟩
    obtain ⟨x, c, hx, hc, hdx⟩ := live_choice
    obtain ⟨e, he, hex⟩ := move x hx
    have hm := hc.transport he
    refine ⟨x, hx, e ∘ c, ?_, hm.2⟩
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hs
    · rw [Function.update_self, ← hex]
      exact (he.respects _ _ _).mpr hdx.symm
    · have ne : i ≠ d := by rintro rfl; exact hd hs
      rw [Function.update_of_ne ne]
      exact hm.1 i hs
  · rintro ⟨x, _, b, hb⟩
    refine ⟨b, ?_, hb.2⟩
    intro i hi
    have ne : i ≠ d := by rintro rfl; exact hd hi
    simpa only [Function.update_of_ne ne] using hb.1 i (Set.mem_insert_of_mem _ hi)

end Branching

/-- The first coordinate counts digits, the second is the size of the alphabet. -/
abbrev Path (height radix : ℕ) := Fin height → Fin radix

namespace Path

variable {h p : ℕ} {x y z w : Path h p} {k n : ℕ}

/-- Agreement at the first `k` positions, starting at position zero. -/
def Agree (k : ℕ) (x y : Path h p) : Prop :=
  ∀ i : Fin h, i.val < k → x i = y i

theorem Agree.refl (k : ℕ) (x : Path h p) : Agree k x x :=
  fun _ _ => rfl

theorem Agree.symm (ha : Agree k x y) : Agree k y x :=
  fun i hi => (ha i hi).symm

theorem Agree.trans (ha : Agree k x y) (hb : Agree k y z) : Agree k x z :=
  fun i hi => (ha i hi).trans (hb i hi)

theorem Agree.shorten (ha : Agree k x y) (hn : n ≤ k) : Agree n x y :=
  fun i hi => ha i (lt_of_lt_of_le hi hn)

theorem agree_succ :
    Agree (k + 1) x y ↔ Agree k x y ∧ ∀ i : Fin h, i.val = k → x i = y i := by
  constructor
  · intro a
    exact ⟨a.shorten (Nat.le_succ _), fun i hi => a i (by omega)⟩
  · rintro ⟨a, b⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
    · exact a i hi
    · exact b i hi

/-- Swap the two outgoing digits at all vertices on either path. At a
vertex common to neither path the local permutation is the identity. -/
noncomputable def exchange (x y z : Path h p) : Path h p := by
  classical
  exact fun i => if Agree i.val z x ∨ Agree i.val z y then
    Equiv.swap (x i) (y i) (z i) else z i

theorem exchange_left (x y : Path h p) : exchange x y x = y := by
  funext i
  simp only [exchange, ite_eq_left (Or.inl (Agree.refl i.val x)), Equiv.swap_apply_left]

theorem exchange_right (x y : Path h p) : exchange x y y = x := by
  funext i
  simp only [exchange, ite_eq_left (Or.inr (Agree.refl i.val y)), Equiv.swap_apply_right]

private theorem exchange_digit (a : Agree k z w) (i : Fin h) (hi : i.val = k) :
    exchange x y z i = exchange x y w i ↔ z i = w i := by
  subst k
  have guard : (Agree i.val z x ∨ Agree i.val z y) ↔
      (Agree i.val w x ∨ Agree i.val w y) :=
    or_congr ⟨a.symm.trans, a.trans⟩ ⟨a.symm.trans, a.trans⟩
  simp only [exchange]
  split
  · rename_i hz
    rw [ite_eq_left (guard.mp hz)]
    exact (Equiv.swap _ _).injective.eq_iff
  · rename_i hz
    rw [ite_eq_right (mt guard.mpr hz)]

/-- Every precision is preserved in both directions. -/
theorem exchange_agree (x y z w : Path h p) (k : ℕ) :
    Agree k (exchange x y z) (exchange x y w) ↔ Agree k z w := by
  induction k with
  | zero => simp [Agree]
  | succ k ih =>
    rw [agree_succ, agree_succ, ih]
    exact and_congr_right fun a =>
      forall_congr' fun i => forall_congr' fun hi => exchange_digit a i hi

theorem exchange_twice (x y : Path h p) : Function.Involutive (exchange x y) := by
  intro z
  funext i
  have l := exchange_agree x y z y i.val
  have r := exchange_agree x y z x i.val
  rw [exchange_right] at l
  rw [exchange_left] at r
  change exchange x y (exchange x y z) i = z i
  rw [exchange]
  have guard := (or_congr l r).trans or_comm
  split
  · rename_i h
    rw [exchange, ite_eq_left (guard.mp h), Equiv.swap_apply_self]
  · rename_i h
    rw [exchange, ite_eq_right (mt guard.mpr h)]

noncomputable def swapPaths (x y : Path h p) : Equiv.Perm (Path h p) :=
  ⟨exchange x y, exchange x y, exchange_twice x y, exchange_twice x y⟩

theorem swapPaths_apply (x y z : Path h p) : swapPaths x y z = exchange x y z := rfl

/-- If the two paths agree with a marked path `z` to exactly the same
precisions up to `n`, then swapping them stabilizes the marked class. -/
theorem exchange_fixes (he : ∀ k ≤ n, Agree k x z ↔ Agree k y z) :
    Agree n (exchange x y z) z := by
  intro i hi
  rw [exchange]
  split
  · rename_i guard
    have ei := he i.val (Nat.le_of_lt hi)
    have a : Agree i.val x z := guard.elim Agree.symm (fun b => ei.mpr b.symm)
    have b := ei.mp a
    have eq : z i = x i ↔ z i = y i := by
      have es := he (i.val + 1) hi
      rw [agree_succ, agree_succ, and_iff_right a, and_iff_right b] at es
      constructor
      · intro hx
        exact (es.mp (fun j hj => by rw [Fin.ext hj, hx]) i rfl).symm
      · intro hy
        exact (es.mpr (fun j hj => by rw [Fin.ext hj, hy]) i rfl).symm
    by_cases hz : z i = x i
    · rw [← hz, ← eq.mp hz, Equiv.swap_self, Equiv.refl_apply]
    · exact Equiv.swap_apply_of_ne_of_ne hz (mt eq.mpr hz)
  · rfl

/-- Each label consists of the precision and a witness for its class. -/
abbrev Labels (h p : ℕ) := Set (ℕ × Path h p)

variable (L : Labels h p)

/-- The edge with digit `b` leaving the length-`i` prefix of `x` is used. -/
def Used (x : Path h p) (i : Fin h) (b : Fin p) : Prop :=
  ∃ l ∈ L, i.val < l.1 ∧ Agree i.val x l.2 ∧ b = l.2 i

def Marked (x : Path h p) (i : Fin h) : Prop := Used L x i (x i)

def Earlier (x : Path h p) (i : Fin h) : Prop :=
  ∀ j : Fin h, j.val < i.val → Marked L x j

variable [NeZero p]

/-- Keep marked digits. At the first unused edge, take the least unused
sibling. All subsequent digits are zero. -/
noncomputable def canonical (x : Path h p) : Path h p := by
  classical
  exact fun i => if Earlier L x i then
    if hi : Marked L x i then x i
    else Fin.find (fun b => ¬ Used L x i b) ⟨x i, hi⟩
    else 0

variable {L} {i : Fin h} {l : ℕ × Path h p}

omit [NeZero p] in
theorem earlier_of_label (hl : l ∈ L) (hi : i.val < l.1) (a : Agree i.val x l.2) :
    Earlier L x i := by
  intro j hj
  exact ⟨l, hl, hj.trans hi, a.shorten hj.le, a j hj⟩

theorem canonical_marked (m : Marked L x i) : canonical L x i = x i := by
  have hmark := m
  obtain ⟨l, hl, hi, a, _⟩ := hmark
  rw [canonical, ite_eq_left (earlier_of_label hl hi a), dite_eq_left m]

theorem canonical_unused (e : Earlier L x i) (m : ¬ Marked L x i) :
    ¬ Used L x i (canonical L x i) := by
  rw [canonical, ite_eq_left e, dite_eq_right m]
  classical
  exact Fin.find_spec (p := fun b => ¬ Used L x i b) ⟨x i, m⟩

/-- Each marked path is matched to the same precision before and after
canonicalization. This also handles labels which stop at an internal vertex. -/
theorem canonical_agree (x : Path h p) (hl : l ∈ L) (hn : n ≤ l.1) :
    Agree n x l.2 ↔ Agree n (canonical L x) l.2 := by
  constructor
  · intro a i hi
    have m : Marked L x i := ⟨l, hl, hi.trans_le hn, a.shorten hi.le, a i hi⟩
    rw [canonical_marked m, a i hi]
  · intro b
    induction n with
    | zero => simp [Agree]
    | succ k ih =>
      have a := ih (by omega) (b.shorten (Nat.le_succ k))
      refine agree_succ.mpr ⟨a, ?_⟩
      intro i hi
      subst k
      have e := earlier_of_label hl hn a
      have bi := b i (Nat.lt_succ_self _)
      by_cases m : Marked L x i
      · exact (canonical_marked m).symm.trans bi
      · exact False.elim (canonical_unused e m ⟨l, hl, hn, a, bi⟩)

theorem swapPaths_fixes (x : Path h p) (hl : l ∈ L) :
    Agree l.1 (swapPaths x (canonical L x) l.2) l.2 :=
  exchange_fixes (fun _ hn => canonical_agree x hl hn)

theorem canonical_le (e : Earlier L x i) (m : ¬ Marked L x i)
    {b : Fin p} (hb : ¬ Used L x i b) : canonical L x i ≤ b := by
  classical
  rw [canonical, ite_eq_left e, dite_eq_right m]
  exact le_of_not_gt fun h =>
    Fin.find_min (p := fun b => ¬ Used L x i b) ⟨x i, m⟩ h hb

theorem canonical_mark_iff :
    Marked L (canonical L x) i ↔ Marked L x i := by
  constructor
  · rintro ⟨l, hl, hi, a, b⟩
    have hc : Agree (i.val + 1) (canonical L x) l.2 :=
      agree_succ.mpr ⟨a, fun j hj => by rw [Fin.ext hj, b]⟩
    have h := (canonical_agree x hl hi).mpr hc
    exact ⟨l, hl, hi, h.shorten (Nat.le_succ _), h i (Nat.lt_succ_self _)⟩
  · intro hm
    have hmark := hm
    obtain ⟨l, hl, hi, a, b⟩ := hmark
    exact ⟨l, hl, hi, (canonical_agree x hl hi.le).mp a, (canonical_marked hm).trans b⟩

theorem canonical_used_iff (b : Fin p) :
    Used L (canonical L x) i b ↔ Used L x i b := by
  constructor
  · rintro ⟨l, hl, hi, a, e⟩
    exact ⟨l, hl, hi, (canonical_agree x hl hi.le).mpr a, e⟩
  · rintro ⟨l, hl, hi, a, e⟩
    exact ⟨l, hl, hi, (canonical_agree x hl hi.le).mp a, e⟩

theorem canonical_idempotent (L : Labels h p) (x : Path h p) :
    canonical L (canonical L x) = canonical L x := by
  funext i
  have earlier : Earlier L (canonical L x) i ↔ Earlier L x i := by
    simp only [Earlier, canonical_mark_iff]
  by_cases e : Earlier L x i
  · by_cases m : Marked L x i
    · exact canonical_marked (canonical_mark_iff.mpr m)
    have ec := earlier.mpr e
    have mc := mt canonical_mark_iff.mp m
    exact le_antisymm (canonical_le ec mc mc)
      (canonical_le e m (mt (canonical_used_iff _).mpr (canonical_unused ec mc)))
  · have zero : ∀ y, ¬ Earlier L y i → canonical L y i = 0 := by
      intro y hy
      rw [canonical, ite_eq_right hy]
    rw [zero _ (mt earlier.mp e), zero _ e]

/-- Low digits of a natural number. -/
def digits (h p : ℕ) [NeZero p] (x : ℕ) : Path h p :=
  fun i => ⟨x / (p ^ i.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

theorem agree_digits_iff (a b : ℕ) (hn : n ≤ h) :
    Agree n (digits h p a) (digits h p b) ↔ a ≡ b [MOD p ^ n] := by
  induction n with
  | zero => simp [Agree, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    rw [agree_succ, ih (by omega)]
    constructor
    · rintro ⟨hk, ik⟩
      have hd : a / (p ^ k) % p = b / (p ^ k) % p :=
        congrArg Fin.val (ik ⟨k, hn⟩ rfl)
      change a % (p ^ k) = b % (p ^ k) at hk
      change a % (p ^ (k + 1)) = b % (p ^ (k + 1))
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul, hk, hd]
    · intro he
      refine ⟨he.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ k)), ?_⟩
      intro i hi
      apply Fin.ext
      change a / (p ^ i.val) % p = b / (p ^ i.val) % p
      rw [hi, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ]
      exact congrArg (· / (p ^ k)) he

end Path

/-- The two low-digit paths of a fibre modulo 432. -/
abbrev Coordinates := Path 4 2 × Path 3 3

def coords (x : Fin 432) : Coordinates :=
  (Path.digits 4 2 x, Path.digits 3 3 x)

/-- A pair of tree prefixes is exactly a single projected congruence. -/
theorem coords_iff (x y : Fin 432) {u v : ℕ} (hu : u ≤ 4) (hv : v ≤ 3) :
    (Path.Agree u (coords x).1 (coords y).1 ∧
     Path.Agree v (coords x).2 (coords y).2) ↔
    x.val % (2 ^ u * 3 ^ v) = y.val % (2 ^ u * 3 ^ v) := by
  unfold coords
  rw [Path.agree_digits_iff _ _ hu, Path.agree_digits_iff _ _ hv]
  exact Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide))

theorem coords_bijective : Function.Bijective coords := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have hc : x.val % 432 = y.val % 432 :=
      (coords_iff x y (le_refl 4) (le_refl 3)).mp (by
        rw [he]
        exact ⟨Path.Agree.refl _ _, Path.Agree.refl _ _⟩)
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hc
    exact Fin.ext hc
  · simp [Coordinates, Path, Fintype.card_prod]

noncomputable def encode : Fin 432 ≃ Coordinates :=
  Equiv.ofBijective coords coords_bijective

/-- The levels marked by `d` in the trees of heights four and three. -/
def prec2 (d : ℕ) : ℕ :=
  if 16 ∣ d then 4 else if 8 ∣ d then 3 else if 4 ∣ d then 2 else if 2 ∣ d then 1 else 0

def prec3 (d : ℕ) : ℕ :=
  if 27 ∣ d then 3 else if 9 ∣ d then 2 else if 3 ∣ d then 1 else 0

theorem prec2_le (d : ℕ) : prec2 d ≤ 4 := by
  unfold prec2
  split_ifs <;> decide

theorem prec3_le (d : ℕ) : prec3 d ≤ 3 := by
  unfold prec3
  split_ifs <;> decide

theorem projected_dvd {d : ℕ} (hd : d ∣ 15120) : d / d.gcd 35 ∣ 432 := by
  have hp := Nat.gcd_pos_of_pos_right d (by decide : 0 < 35)
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hp
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d 35), Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right d 35)]
  exact hd

private theorem projected_preserves_dvd {q : ℕ} (h : q.Coprime 35) (d : ℕ) :
    q ∣ d / d.gcd 35 ↔ q ∣ d := by
  constructor
  · exact fun hq => hq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d 35))
  · intro hq
    apply (h.of_dvd_right (Nat.gcd_dvd_right d 35)).dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d 35)]
    exact hq

set_option maxRecDepth 4096 in
private theorem decompose_small {m : ℕ} (hm : m ∣ 432) :
    m = 2 ^ prec2 m * 3 ^ prec3 m := by
  have all : ∀ i : Fin 433, i.val ∣ 432 →
      i.val = 2 ^ prec2 i.val * 3 ^ prec3 i.val := by decide
  exact all ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm

theorem period_eq {d : ℕ} (hd : d ∣ 15120) :
    d / d.gcd 35 = 2 ^ prec2 d * 3 ^ prec3 d := by
  have h := decompose_small (projected_dvd hd)
  unfold prec2 prec3 at *
  simpa only [projected_preserves_dvd (by decide : Nat.Coprime 16 35),
    projected_preserves_dvd (by decide : Nat.Coprime 8 35),
    projected_preserves_dvd (by decide : Nat.Coprime 4 35),
    projected_preserves_dvd (by decide : Nat.Coprime 2 35),
    projected_preserves_dvd (by decide : Nat.Coprime 27 35),
    projected_preserves_dvd (by decide : Nat.Coprime 9 35),
    projected_preserves_dvd (by decide : Nat.Coprime 3 35)] using h

section Concrete

variable {D : Type} (modulus : D → ℕ) (S : Set D) (a : D → Fin 432)

/-- The residue actually tested in a branch. -/
def project (d : D) (x : Fin 432) : ℕ :=
  x.val % (modulus d / (modulus d).gcd 35)

theorem project_iff (d : D) (hd : modulus d ∣ 15120) (x y : Fin 432) :
    project modulus d x = project modulus d y ↔
      Path.Agree (prec2 (modulus d)) (encode x).1 (encode y).1 ∧
      Path.Agree (prec3 (modulus d)) (encode x).2 (encode y).2 := by
  unfold project
  rw [period_eq hd]
  exact (coords_iff x y (prec2_le _) (prec3_le _)).symm

def labels2 : Path.Labels 4 2 :=
  (fun d => (prec2 (modulus d), (coords (a d)).1)) '' S

def labels3 : Path.Labels 3 3 :=
  (fun d => (prec3 (modulus d), (coords (a d)).2)) '' S

noncomputable def canonicalPair (z : Coordinates) : Coordinates :=
  (Path.canonical (labels2 modulus S a) z.1, Path.canonical (labels3 modulus S a) z.2)

noncomputable def representative (x : Fin 432) : Fin 432 :=
  encode.symm (canonicalPair modulus S a (encode x))

theorem representative_idempotent (x : Fin 432) :
    representative modulus S a (representative modulus S a x) = representative modulus S a x := by
  simp only [representative, Equiv.apply_symm_apply, canonicalPair, Path.canonical_idempotent]

/-- A *different* permutation may witness each representative. -/
noncomputable def orbitPerm (x : Fin 432) : Equiv.Perm (Fin 432) :=
  let z := encode x
  let y := canonicalPair modulus S a z
  let e := (Path.swapPaths z.1 y.1).prodCongr (Path.swapPaths z.2 y.2)
  encode.trans (e.trans encode.symm)

theorem orbitPerm_apply (x : Fin 432) :
    orbitPerm modulus S a x x = representative modulus S a x := by
  simp only [orbitPerm, Equiv.trans_apply, representative, Equiv.prodCongr_apply, Prod.map,
    Path.swapPaths_apply, Path.exchange_left]

theorem orbitPerm_stabilizes (hd : ∀ d, modulus d ∣ 15120) (x : Fin 432) :
    Stabilizes (project modulus) S a (orbitPerm modulus S a x) := by
  constructor
  · intro i z w
    rw [project_iff modulus i (hd i), project_iff modulus i (hd i)]
    simp only [orbitPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map,
      Path.swapPaths_apply, Path.exchange_agree]
  · intro i hi
    rw [project_iff modulus i (hd i)]
    simp only [orbitPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map]
    have h2 : (prec2 (modulus i), (encode (a i)).1) ∈ labels2 modulus S a := ⟨i, hi, rfl⟩
    have h3 : (prec3 (modulus i), (encode (a i)).2) ∈ labels3 modulus S a := ⟨i, hi, rfl⟩
    exact ⟨Path.swapPaths_fixes _ h2, Path.swapPaths_fixes _ h3⟩

theorem representative_hits (hd : ∀ d, modulus d ∣ 15120) (x : Fin 432) :
    hits (project modulus) S a (representative modulus S a x) = hits (project modulus) S a x := by
  rw [← orbitPerm_apply modulus S a x]
  exact (orbitPerm_stabilizes modulus S a hd x).hits_eq x

/-- A natural residue can be used as a fibre witness by reducing modulo 432. -/
def witness (r : ℕ) : Fin 432 := ⟨r % 432, Nat.mod_lt _ (by decide)⟩

theorem project_witness (d : D) (hd : modulus d ∣ 15120) (r : ℕ) :
    project modulus d (witness r) = r % (modulus d / (modulus d).gcd 35) :=
  Nat.mod_mod_of_dvd _ (projected_dvd hd)

variable [Fintype D]

/-- Number of indices of type `g` among those reaching a fibre. -/
noncomputable def count (H : Set D) (g : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun d => d ∈ H ∧ (modulus d).gcd 35 = g).card

/-- The actual demand from Section 2, evaluated on a fibre's hit set. -/
noncomputable def demand (H : Set D) : ℕ :=
  if count modulus H 1 = 0 then
    (5 - count modulus H 5) * (7 - count modulus H 7) - count modulus H 35
  else 0

theorem count_mono {H K : Set D} (h : H ⊆ K) (g : ℕ) :
    count modulus H g ≤ count modulus K g := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu, hH, hg⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu, h hH, hg⟩

theorem demand_antitone : Antitone (demand modulus) := by
  intro H K hk
  unfold demand
  split
  · rename_i h
    have hz : count modulus H 1 = 0 :=
      Nat.eq_zero_of_le_zero ((count_mono modulus hk 1).trans (le_of_eq h))
    rw [ite_eq_left hz]
    exact (Nat.sub_le_sub_right (Nat.mul_le_mul (Nat.sub_le_sub_left (count_mono modulus hk 5) _)
      (Nat.sub_le_sub_left (count_mono modulus hk 7) _)) _).trans
      (Nat.sub_le_sub_left (count_mono modulus hk 35) _)
  · exact Nat.zero_le _

/-- Distinct residues generated by live representatives. -/
def branches (d : D) : Set ℕ :=
  (fun x => project modulus d (representative modulus S a x)) ''
    {x | Live (project modulus) (demand modulus) S a x}

theorem mem_branches_lt (d : D) (hd : modulus d ∣ 15120) {r : ℕ}
    (hr : r ∈ branches modulus S a d) :
    r < modulus d / (modulus d).gcd 35 := by
  obtain ⟨x, _, rfl⟩ := hr
  exact Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (projected_dvd hd) (by decide))

variable [DecidableEq D]

/-- Convenient form with a fibre witness as the new assignment. -/
theorem branch432_witness (hd : ∀ d, modulus d ∣ 15120) (d : D) (free : d ∉ S)
    (active : ∃ x, Live (project modulus) (demand modulus) S a x) :
    (∃ b, Completes (project modulus) (demand modulus) S a b) ↔
      ∃ x, Live (project modulus) (demand modulus) S a x ∧
        ∃ b, Completes (project modulus) (demand modulus) (insert d S)
          (Function.update a d (representative modulus S a x)) b :=
  branch_iff (demand_antitone modulus) free active _ fun x _ =>
    ⟨orbitPerm modulus S a x, orbitPerm_stabilizes modulus S a hd x,
      orbitPerm_apply modulus S a x⟩

private theorem update_iff (d : D) {x y : Fin 432} (b : D → Fin 432)
    (e : project modulus d x = project modulus d y) :
    Completes (project modulus) (demand modulus) (insert d S) (Function.update a d x) b ↔
    Completes (project modulus) (demand modulus) (insert d S) (Function.update a d y) b := by
  unfold Completes
  apply and_congr_left'
  apply forall_congr'
  intro i
  by_cases hi : i = d
  · subst i
    simp only [Function.update_self, e]
  · simp only [Function.update_of_ne hi]

/-- Complete branching for the two prime-power trees of 432, with the
actual row, column, cell and whole-fibre demands. The child index is a
projected residue. Its witness can be used directly as the next assignment. -/
theorem branch432 (hd : ∀ d, modulus d ∣ 15120) (d : D) (free : d ∉ S)
    (active : ∃ x, Live (project modulus) (demand modulus) S a x) :
    (∃ b, Completes (project modulus) (demand modulus) S a b) ↔
      ∃ r ∈ branches modulus S a d,
        ∃ b, Completes (project modulus) (demand modulus) (insert d S)
          (Function.update a d (witness r)) b := by
  rw [branch432_witness modulus S a hd d free active]
  have helper : ∀ x, project modulus d (representative modulus S a x) =
      project modulus d (witness (project modulus d (representative modulus S a x))) := by
    intro x
    rw [project_witness modulus d (hd d)]
    exact (Nat.mod_mod _ _).symm
  constructor
  · rintro ⟨x, hx, b, hb⟩
    exact ⟨_, ⟨x, hx, rfl⟩, b, (update_iff modulus S a d b (helper x)).mp hb⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, b, hb⟩
    exact ⟨x, hx, b, (update_iff modulus S a d b (helper x)).mpr hb⟩

end Concrete

/-- Reassemble a digit path in increasing order of significance. -/
def read2 (t : Path 4 2) : ℕ :=
  (t 0).val + 2 * (t 1).val + 4 * (t 2).val + 8 * (t 3).val

def read3 (t : Path 3 3) : ℕ :=
  (t 0).val + 3 * (t 1).val + 9 * (t 2).val

theorem read2_encode (x : Fin 432) : read2 (encode x).1 = x.val % 16 := by
  change x.val / 1 % 2 + 2 * (x.val / 2 % 2) +
    4 * (x.val / 4 % 2) + 8 * (x.val / 8 % 2) = x.val % 16
  omega

theorem read3_encode (x : Fin 432) : read3 (encode x).2 = x.val % 27 := by
  change x.val / 1 % 3 + 3 * (x.val / 3 % 3) + 9 * (x.val / 9 % 3) = x.val % 27
  omega

theorem decode_eq (z : Coordinates) :
    (encode.symm z).val = (81 * read2 z.1 + 352 * read3 z.2) % 432 := by
  obtain ⟨x, rfl⟩ := encode.surjective z
  rw [Equiv.symm_apply_apply, read2_encode, read3_encode]
  omega

theorem prec2_iff (d : ℕ) (i : Fin 4) :
    i.val < prec2 d ↔ 2 ^ (i.val + 1) ∣ d := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rw [hi] <;> unfold prec2 <;> split_ifs <;> omega

theorem prec3_iff (d : ℕ) (i : Fin 3) :
    i.val < prec3 d ↔ 3 ^ (i.val + 1) ∣ d := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hi with hi | hi | hi <;> rw [hi] <;> unfold prec3 <;> split_ifs <;> omega

namespace Path

variable {h p : ℕ} {L : Labels h p} {x y : Path h p} {i : Fin h}

/-- The local digit rule with a prefix already chosen in `y`. -/
def Selects (L : Labels h p) (x y : Path h p) (i : Fin h) : Prop :=
  (Used L y i (x i) ∧ y i = x i) ∨
    (¬ Used L y i (x i) ∧ ¬ Used L y i (y i) ∧
      ∀ b, ¬ Used L y i b → y i ≤ b)

/-- Reapplying the local rule after a change of prefix gives zero
digits below an unmarked edge, as in the direct definition. -/
theorem canonical_selects [NeZero p] (L : Labels h p) (x : Path h p) (i : Fin h) :
    Selects L x (canonical L x) i := by
  simp only [Selects, canonical_used_iff]
  by_cases m : Marked L x i
  · exact Or.inl ⟨m, canonical_marked m⟩
  refine Or.inr ⟨m, ?_⟩
  by_cases e : Earlier L x i
  · exact ⟨canonical_unused e m, fun _ => canonical_le e m⟩
  have zero : canonical L x i = 0 := by rw [canonical, ite_eq_right e]
  rw [zero]
  refine ⟨?_, fun b _ => Fin.zero_le b⟩
  rintro ⟨l, hl, hi, ha, _⟩
  exact e (earlier_of_label hl hi ha)

private theorem used_congr (a : Agree i.val x y) (b : Fin p) :
    Used L x i b ↔ Used L y i b := by
  constructor
  · rintro ⟨l, hl, hi, ha, he⟩
    exact ⟨l, hl, hi, a.symm.trans ha, he⟩
  · rintro ⟨l, hl, hi, ha, he⟩
    exact ⟨l, hl, hi, a.trans ha, he⟩

private theorem selects_eq {z : Path h p} (a : Agree i.val y z) (hy : Selects L x y i)
    (hz : Selects L x z i) : y i = z i := by
  rcases hy with ⟨hy, ey⟩ | ⟨hy, my, by'⟩ <;> rcases hz with ⟨hz, ez⟩ | ⟨hz, mz, bz⟩
  · exact ey.trans ez.symm
  · exact False.elim (hz ((used_congr a _).mp hy))
  · exact False.elim (hy ((used_congr a _).mpr hz))
  · exact le_antisymm (by' _ (mt (used_congr a _).mp mz)) (bz _ (mt (used_congr a _).mpr my))

/-- The sequential rule uniquely determines the canonical path. -/
theorem eq_canonical_of_selects [NeZero p] (hy : ∀ i, Selects L x y i) :
    y = canonical L x := by
  have aux : ∀ k, Agree k y (canonical L x) := by
    intro k
    induction k with
    | zero => simp [Agree]
    | succ k ih =>
      refine agree_succ.mpr ⟨ih, ?_⟩
      intro i hi
      subst k
      exact selects_eq ih (hy i) (canonical_selects _ _ _)
  exact funext fun i => aux h i i.isLt

/-- Extending an already chosen prefix by a given digit, numerically. -/
theorem edge_iff [NeZero p] (a z : ℕ) (i : Fin h) (b : Fin p) :
    (Agree i.val (digits h p z) (digits h p a) ∧ b = digits h p a i) ↔
      z % (p ^ i.val) + p ^ i.val * b.val = a % (p ^ (i.val + 1)) := by
  rw [agree_digits_iff z a i.isLt.le, pow_succ, Nat.mod_mul]
  constructor
  · rintro ⟨he, rfl⟩
    change z % (p ^ i.val) = a % (p ^ i.val) at he
    rw [he]
    rfl
  · intro hn
    have he := congrArg (· % (p ^ i.val)) hn
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at he
    rw [he] at hn
    exact ⟨he, Fin.ext (Nat.eq_of_mul_eq_mul_left
      (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))) (Nat.add_left_cancel hn))⟩

end Path

section Marking

variable {D : Type} (modulus : D → ℕ) (S : Set D) (a : D → Fin 432)

/-- Binary entries of the numerical table of used edges. -/
theorem used2_iff (z : ℕ) (i : Fin 4) (b : Fin 2) :
    Path.Used (labels2 modulus S a) (Path.digits 4 2 z) i b ↔
      ∃ d ∈ S, 2 ^ (i.val + 1) ∣ modulus d ∧
        z % (2 ^ i.val) + 2 ^ i.val * b.val = (a d).val % (2 ^ (i.val + 1)) := by
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, hi, he⟩
    exact ⟨d, hd, (prec2_iff _ _).mp hi, (Path.edge_iff _ _ _ _).mp he⟩
  · rintro ⟨d, hd, hi, he⟩
    exact ⟨_, ⟨d, hd, rfl⟩, (prec2_iff _ _).mpr hi, (Path.edge_iff _ _ _ _).mpr he⟩

/-- Ternary entries of the numerical table of used edges. -/
theorem used3_iff (z : ℕ) (i : Fin 3) (b : Fin 3) :
    Path.Used (labels3 modulus S a) (Path.digits 3 3 z) i b ↔
      ∃ d ∈ S, 3 ^ (i.val + 1) ∣ modulus d ∧
        z % (3 ^ i.val) + 3 ^ i.val * b.val = (a d).val % (3 ^ (i.val + 1)) := by
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, hi, he⟩
    exact ⟨d, hd, (prec3_iff _ _).mp hi, (Path.edge_iff _ _ _ _).mp he⟩
  · rintro ⟨d, hd, hi, he⟩
    exact ⟨_, ⟨d, hd, rfl⟩, (prec3_iff _ _).mpr hi, (Path.edge_iff _ _ _ _).mpr he⟩

theorem representative_eq (x : Fin 432) :
    (representative modulus S a x).val =
      (81 * read2 (Path.canonical (labels2 modulus S a) (encode x).1) +
       352 * read3 (Path.canonical (labels3 modulus S a) (encode x).2)) % 432 :=
  decode_eq (canonicalPair modulus S a (encode x))

end Marking

end M8Orbits
