import Bytes
import Density
import Candidates

/-!
Logical dependencies of the LCM corollary. One can either assume the earlier
exclusions as in the paper or supply obstructions for the explicit 34 periods
below. No exclusions for those 34 periods are postulated as axioms.
-/

namespace M8Reduction
open M8Minimum M8Candidates

/-- All smaller candidates divide 15120 or one of these 34 periods. -/
def auxiliary : List ℕ :=
  [10080, 10560, 10800, 10920, 11088, 11520, 11760, 11880, 12240,
   12600, 12960, 13104, 13200, 13440, 13680, 14040, 14280, 14400,
   15840, 15960, 16200, 16560, 16632, 16800, 17160, 17280, 17640,
   18000, 18360, 18480, 18720, 19440, 19656, 19800]

theorem auxiliary_size : auxiliary.length = 34 ∧ auxiliary.Nodup ∧ 15120 ∉ auxiliary := by
  decide +kernel

theorem dominates : ∀ n ∈ candidates, n ∣ 15120 ∨ ∃ m ∈ auxiliary, n ∣ m := by
  decide +kernel

/-- This conclusion does not use a search tree or previous exclusions. -/
theorem candidate {N : ℕ} (h : Realized N) (hlt : N < 20160) : N ∈ candidates := by
  obtain ⟨r, hr⟩ := extend h (dvd_refl N)
  apply reduce N h.1 (eight_dvd h) hlt
  apply M8Density.necessary N h.1 r
  intro z
  obtain ⟨d,h8,hd,he⟩ := hr z
  exact ⟨d, Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩, h8, he⟩

/-- Adjoining a congruence with a larger modulus M preserves a cover
and makes its LCM exactly M whenever the old LCM divides M. -/
theorem multiple {N M : ℕ} (h : Realized N) (hm : N ∣ M) (hp : 0 < M) : Realized M := by
  by_cases he : N = M
  · exact he ▸ h
  have hn := Nat.lt_of_le_of_ne (Nat.le_of_dvd hp hm) he
  have h8 : 8 ≤ M := Nat.le_of_dvd hp (dvd_trans (eight_dvd h) hm)
  obtain ⟨hn', C, hd, hc, hmin, hl, hcover⟩ := h
  have fresh : M ∉ C.map Prod.fst := by
    intro ht
    have hg := (hl N).mp (dvd_refl N) M ht
    exact (Nat.not_le.mpr hn) (Nat.le_of_dvd hn' hg)
  refine ⟨hp, (M,0)::C, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fresh,hd⟩
  · intro m hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hp,h8⟩
    · exact hc m hx
  · obtain ⟨m,hm',he'⟩ := hmin
    exact ⟨m,List.mem_cons_of_mem _ hm',he'⟩
  · intro n
    constructor
    · intro hmn d hd'
      rcases List.mem_cons.mp hd' with rfl | h'
      · exact hmn
      · exact (hl n).mp (dvd_trans hm hmn) d h'
    · intro hs
      exact hs M (List.mem_cons_self ..)
  · intro x
    obtain ⟨q,hq,hq'⟩ := hcover x
    exact ⟨q,List.mem_cons_of_mem _ hq,hq'⟩

theorem minimum_of_exclusions (tree : RootTree) (others : ∀ m ∈ auxiliary, ¬ Realized m) :
    Minimum 20160 := by
  refine ⟨upper, fun N h => ?_⟩
  by_contra! hlt
  rcases dominates N (candidate h hlt) with hd | ⟨m, hm, hd⟩
  · exact exclude_divisors tree hd h
  · have pos : ∀ k ∈ auxiliary, 0 < k := by decide +kernel
    exact others m hm (multiple h hd (pos m hm))

theorem minimum_of_bytes {b : ByteArray} (hb : M8Bytes.Accepted b)
    (others : ∀ m ∈ auxiliary, ¬ Realized m) : Minimum 20160 :=
  minimum_of_exclusions (M8Bytes.tree_of_accepted hb) others

end M8Reduction
