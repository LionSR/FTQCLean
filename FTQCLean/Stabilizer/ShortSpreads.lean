/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.SyndromeColumns

/-!
# Short self-orthogonal partial line spreads

These explicit matrices include each length in a complete residue
system modulo eight. They give the short final register in a
construction of sparse distance-three checks at arbitrary lengths.
The uniqueness, nonvanishing and commutation checks all run in the
Lean kernel. The length-six code has zero logical qubits.
-/

open FTQCLean.Cert.SyndromeColumns

namespace Symp.Checks

/-- A pure distance-three presentation with at most `r` independent
rows. Padding a smaller presentation with zero rows is allowed. -/
def Presented (n r : ℕ) : Prop :=
  ∃ g : Fin r → Symp (Fin n) F2, Separate g ∧ ∀ j k, form (g j) (g k) = 0

namespace Presented

theorem of_table {r : ℕ} {L : List Pair} (hc : check r L = true) : Presented L.length r :=
  ⟨_, check_sound hc⟩

/-- Six binary check coordinates suffice at lengths 6 through 17.
For optimal lengths see Yu et al., arXiv:0901.1968, Table I.
These are independently constructed witnesses. -/
theorem six {n : ℕ} (h₁ : 6 ≤ n) (h₂ : n ≤ 17) : Presented n 6 := by
  interval_cases n
  · exact of_table (L := [(3, 52), (7, 8), (25, 34), (21, 39), (28, 42), (19, 44)])
      (by decide +kernel)
  · exact of_table (L := [(14, 49), (25, 34), (15, 33), (3, 61), (27, 35), (9, 23), (5, 26)])
      (by decide +kernel)
  · exact of_table (L := [(3, 20), (25, 33), (5, 42), (2, 36), (16, 46), (10, 22), (8, 21),
      (14, 55)]) (by decide +kernel)
  · exact of_table (L := [(10, 18), (30, 46), (27, 42), (13, 33), (25, 32), (1, 16), (14, 51),
      (6, 26), (31, 39)]) (by decide +kernel)
  · exact of_table (L := [(24, 45), (6, 16), (1, 58), (5, 9), (25, 46), (21, 37), (15, 32),
      (18, 42), (19, 44), (27, 39)]) (by decide +kernel)
  · exact of_table (L := [(12, 23), (28, 47), (10, 21), (20, 35), (2, 24), (8, 32), (14, 50),
      (22, 44), (6, 56), (13, 16), (30, 33)]) (by decide +kernel)
  · exact of_table (L := [(13, 20), (3, 48), (8, 22), (19, 34), (18, 41), (1, 16), (2, 5),
      (27, 37), (15, 50), (24, 44), (10, 21), (14, 38)]) (by decide +kernel)
  · exact of_table (L := [(10, 23), (6, 41), (8, 37), (26, 35), (3, 4), (21, 34), (31, 39),
      (2, 28), (1, 24), (11, 53), (20, 36), (12, 32), (13, 38)]) (by decide +kernel)
  · exact of_table (L := [(4, 34), (12, 48), (18, 37), (5, 26), (22, 46), (25, 32), (10, 53),
      (13, 17), (6, 24), (3, 61), (7, 8), (9, 51), (27, 41), (14, 36)]) (by decide +kernel)
  · exact of_table (L := [(28, 37), (14, 48), (3, 32), (26, 39), (12, 34), (8, 52), (19, 44),
      (16, 43), (18, 42), (2, 25), (23, 33), (11, 20), (4, 17), (5, 24),
      (9, 38)]) (by decide +kernel)
  · exact of_table (L := [(3, 37), (15, 55), (25, 44), (8, 18), (5, 24), (16, 34), (27, 40),
      (13, 54), (6, 41), (14, 52), (11, 33), (30, 32), (9, 48), (12, 19),
      (2, 20), (7, 35)]) (by decide +kernel)
  · exact of_table (L := [(31, 38), (4, 8), (28, 41), (26, 43), (17, 37), (6, 40), (23, 42),
      (3, 13), (27, 35), (7, 59), (1, 18), (10, 48), (30, 44), (9, 54),
      (22, 33), (5, 34), (11, 36)]) (by decide +kernel)

end Presented
end Symp.Checks
