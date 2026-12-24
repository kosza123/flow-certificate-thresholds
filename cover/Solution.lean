module

public import Cover20160

/-!
# A distinct covering system of period 20160

The pairs mean (modulus, residue). All integers are covered. The divisibility
equivalence specifies the least common multiple of the moduli. This is an
existence result and makes no assertion of minimality among such systems.
-/

public section
namespace PalomarCover

/-- A system of 77 congruences with distinct moduli, least modulus 8
and least common multiple 20160 covers every integer. -/
theorem exists_cover :
    ∃ table : List (Nat × Nat),
    table.length = 77 ∧
    (table.map Prod.fst).Nodup ∧
    (∀ m ∈ table, m.2 < m.1 ∧ 8 ≤ m.1) ∧
    (∃ m ∈ table, m.1 = 8) ∧
    (∀ n : Nat, 20160 ∣ n ↔ ∀ d ∈ table.map Prod.fst, d ∣ n) ∧
    (∀ x : Int, ∃ m ∈ table, x % (m.1 : Int) = (m.2 : Int)) :=
  by
  exact ⟨Cover20160.classes, Cover20160.auditedCover⟩

end PalomarCover
