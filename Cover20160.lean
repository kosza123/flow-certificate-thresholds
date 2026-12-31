module

public import Lean

/- Filip Majchrzak, CC BY 4.0. Module port from DOI 10.5281/zenodo.25570401. -/
@[expose] public section


/- A kernel-checked certificate for a distinct covering of period 20160. -/
namespace Cover20160

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def period : Nat := 20160

def classes : List (Nat × Nat) :=
  [
    (8, 2), (9, 2), (10, 1), (12, 0), (14, 3),
    (15, 10), (16, 14), (18, 5), (20, 3), (21, 9),
    (24, 4), (28, 27), (30, 7), (32, 6), (35, 19),
    (36, 32), (40, 13), (42, 39), (45, 17), (48, 40),
    (56, 7), (60, 49), (63, 36), (64, 54), (70, 29),
    (72, 44), (80, 16), (84, 21), (90, 35), (96, 16),
    (105, 12), (112, 35), (120, 73), (126, 57), (140, 79),
    (144, 8), (160, 64), (168, 153), (180, 89), (192, 22),
    (210, 75), (224, 91), (240, 80), (252, 237), (280, 69),
    (288, 86), (315, 267), (320, 128), (336, 102), (360, 233),
    (420, 319), (448, 342), (480, 352), (504, 405), (560, 166),
    (576, 278), (630, 15), (672, 630), (720, 368), (840, 33),
    (960, 928), (1008, 573), (1120, 1099), (1260, 179), (1344, 150),
    (1440, 944), (1680, 987), (2016, 1590), (2240, 2070), (2520, 393),
    (2880, 1797), (3360, 1995), (4032, 2262), (5040, 2085), (6720, 4758),
    (10080, 1077), (20160, 6117)
  ]

def covered (r : Nat) : Bool :=
  classes.any (fun m => r % m.1 == m.2)

def validClass (m : Nat × Nat) : Bool :=
  decide (m.2 < m.1 ∧ 8 ≤ m.1 ∧ m.1 ∣ period)

theorem tableValid : classes.all validClass = true := by decide +kernel

theorem distinctModuli : (classes.map Prod.fst).Nodup := by decide +kernel

theorem modulusEight : (8, 2) ∈ classes := by decide +kernel

theorem classCount : classes.length = 77 := by decide +kernel

private theorem eachClass (m : Nat × Nat) (hm : m ∈ classes) :
    m.2 < m.1 ∧ 8 ≤ m.1 ∧ m.1 ∣ period := by
  exact of_decide_eq_true (List.all_eq_true.mp tableValid m hm)

def listLcm : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.lcm d (listLcm ds)

theorem listLcmEqualsPeriod : listLcm (classes.map Prod.fst) = period := by
  decide +kernel

private theorem listLcm_dvd_iff (ds : List Nat) (n : Nat) :
    listLcm ds ∣ n ↔ ∀ d ∈ ds, d ∣ n := by
  induction ds with
  | nil => simp [listLcm]
  | cons d ds ih => simp [listLcm, Nat.lcm_dvd_iff, ih]

theorem periodSpec (n : Nat) :
    period ∣ n ↔ ∀ d ∈ classes.map Prod.fst, d ∣ n := by
  rw [← listLcmEqualsPeriod]
  exact listLcm_dvd_iff _ _

-- Chunks limit the recursion depth of the kernel's evaluation.
def chunk (i : Nat) : Bool :=
  (List.range' (240 * i) 240).all covered

private def group (i : Nat) : Bool :=
  (List.range' (7 * i) 7).all chunk

private theorem checkedGroup0 : group 0 = true := by decide +kernel
private theorem checkedGroup1 : group 1 = true := by decide +kernel
private theorem checkedGroup2 : group 2 = true := by decide +kernel
private theorem checkedGroup3 : group 3 = true := by decide +kernel
private theorem checkedGroup4 : group 4 = true := by decide +kernel
private theorem checkedGroup5 : group 5 = true := by decide +kernel
private theorem checkedGroup6 : group 6 = true := by decide +kernel
private theorem checkedGroup7 : group 7 = true := by decide +kernel
private theorem checkedGroup8 : group 8 = true := by decide +kernel
private theorem checkedGroup9 : group 9 = true := by decide +kernel
private theorem checkedGroup10 : group 10 = true := by decide +kernel
private theorem checkedGroup11 : group 11 = true := by decide +kernel

theorem finiteCoverage (i : Nat) (hi : i < 84) : chunk i = true := by
  have hc : i / 7 = 0 ∨ i / 7 = 1 ∨ i / 7 = 2 ∨ i / 7 = 3 ∨ i / 7 = 4 ∨ i / 7 = 5 ∨ i / 7 = 6 ∨ i / 7 = 7 ∨ i / 7 = 8 ∨ i / 7 = 9 ∨ i / 7 = 10 ∨ i / 7 = 11 := by omega
  have hg : group (i / 7) = true := by
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals simp only [h, checkedGroup0, checkedGroup1, checkedGroup2, checkedGroup3, checkedGroup4, checkedGroup5, checkedGroup6, checkedGroup7, checkedGroup8, checkedGroup9, checkedGroup10, checkedGroup11]
  have hm : i ∈ List.range' (7 * (i / 7)) 7 := by
    refine List.mem_range'.mpr ⟨i % 7, Nat.mod_lt _ (by decide), ?_⟩
    omega
  exact List.all_eq_true.mp hg i hm

theorem coversReduced (r : Nat) (hr : r < period) : covered r = true := by
  have hi : r / 240 < 84 := by unfold period at hr; omega
  have hc : chunk (r / 240) = true := finiteCoverage _ hi
  have hm : r ∈ List.range' (240 * (r / 240)) 240 := by
    refine List.mem_range'.mpr ⟨r % 240, Nat.mod_lt _ (by decide), ?_⟩
    omega
  exact List.all_eq_true.mp hc r hm

theorem coversEveryInteger (x : Int) :
    ∃ m ∈ classes, x % (m.1 : Int) = (m.2 : Int) := by
  have hp : (0 : Int) < (period : Int) := by decide
  let r := x % (period : Int)
  have hn : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hp)
  have hl : r < (period : Int) := Int.emod_lt_of_pos _ hp
  have hr : r.toNat < period := (Int.toNat_lt hn).mpr hl
  obtain ⟨m, hm, hmod⟩ := List.any_eq_true.mp (coversReduced r.toNat hr)
  have hd : (m.1 : Int) ∣ (period : Int) :=
    Int.ofNat_dvd.mpr (eachClass m hm).2.2
  have hnat : r.toNat % m.1 = m.2 := beq_iff_eq.mp hmod
  have hc : ((r.toNat : Int) % (m.1 : Int)) = (m.2 : Int) := by
    rw [← Int.natCast_emod, hnat]
  rw [Int.toNat_of_nonneg hn, show r = x % (period : Int) from rfl,
    Int.emod_emod_of_dvd x hd] at hc
  exact ⟨m, hm, hc⟩

/-- The exhibited table is a distinct cover, with minimum modulus 8
    and least common multiple 20160. -/
theorem auditedCover :
    classes.length = 77 ∧
    (classes.map Prod.fst).Nodup ∧
    (∀ m ∈ classes, m.2 < m.1 ∧ 8 ≤ m.1) ∧
    (∃ m ∈ classes, m.1 = 8) ∧
    (∀ n : Nat, 20160 ∣ n ↔ ∀ d ∈ classes.map Prod.fst, d ∣ n) ∧
    (∀ x : Int, ∃ m ∈ classes, x % (m.1 : Int) = (m.2 : Int)) := by
  refine ⟨classCount, distinctModuli, ?_, ⟨(8, 2), modulusEight, rfl⟩,
    periodSpec, coversEveryInteger⟩
  intro m hm
  obtain ⟨ha, hb, _⟩ := eachClass m hm
  exact ⟨ha, hb⟩



end Cover20160
