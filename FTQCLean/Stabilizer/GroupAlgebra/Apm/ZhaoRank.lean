/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoSymmetry

/-!
# Exact dimension of the 1152-site code in Table A1 of Zhao et al.

New certificate of the exact value `k = 580` in arXiv:2604.16209.
Only three of the twelve block columns are needed for a full-rank
minor. We compute a candidate right inverse in bit operations and
verify all its equations in the kernel using
`rank_allApm_ge_of_bitmask_rightInv`. No elimination algorithm or
external data need be trusted. A permutation identifies the two ranks.
-/

open Matrix

namespace ApmZhaoTableA1

open Scan

namespace Minor

/-- Rows of the minor, dropping the last row of layers one and two
with layers numbered from zero. -/
def row (i : ℕ) : Check :=
  if h : i < 191 then (⟨i / 96, by omega⟩, i) else (2, (i - 191 : ℕ))

/-- Column indices from 0 to 285, in blocks 1, 2 and 3 of the left
half. All unused sites map to the sentinel 286. -/
def column (p : Site) : ℕ :=
  let j := number p.1
  let y := p.2.val
  if j = 1 then y else if j = 2 ∧ y < 95 then 96 + y
  else if j = 3 ∧ y < 95 then 191 + y else 286

/-- A packed row of the selected check matrix augmented by the identity. -/
def start (i : ℕ) : ℕ :=
  let r := row i
  let f := fun j => column (j, (A r.1 j).eval r.2)
  let bit := fun j => if f j < 286 then 2 ^ f j else 0
  Nat.lor (2 ^ (286 + i)) (listXor (blockColumns.map bit))

/-- Find a candidate pivot at or below the diagonal. -/
def pivot (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.rec j (fun i prev =>
    let i := 285 - i
    bif Nat.ble j i && !(Nat.beq (Nat.land (m i) (2 ^ j)) 0) then i else prev) 286

/-- Swap the pivot into place and clear its bit in every other row. -/
def step (j : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  let p := pivot m j
  let v : ℕ := Nat.rec (m 0) (fun r _ => m (r + 1)) p
  let w := bif Nat.beq i p then m j else m i
  bif Nat.beq i j then v
  else bif Nat.beq (Nat.land w (2 ^ j)) 0 then w else Nat.xor w v

def reduced : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) start step 286

/-- Reduce the index before reading the row, allowing reuse of
intermediate rows during kernel evaluation. -/
def inverseRow (i : ℕ) : ℕ :=
  Nat.rec (reduced 0) (fun j _ => reduced (j + 1)) i

/-- Extend the candidate inverse by zero at the unused sites. -/
def right (p : Site) : ℕ :=
  let i := column p
  if i < 286 then Nat.shiftRight (inverseRow i) 286 else 0

set_option maxRecDepth 8192 in
theorem verified : ∀ t : Fin 286,
    listXor (blockColumns.map fun j =>
      right (j, (A (row t.val).1 j).eval (row t.val).2)) = 2 ^ t.val := by
  decide +kernel

end Minor

theorem rank_lower : 286 ≤ (kasaiApmHX 3 F G).rank :=
  rank_allApm_ge_of_bitmask_rightInv A blockColumns (by decide) mem_blockColumns
    (fun t => Minor.row t.val) Minor.right Minor.verified

private theorem dimension_identity :
    css.toStabCode.numLogical + (kasaiApmHX 3 F G).rank + (kasaiApmHZ 3 F G).rank = 1152 := by
  rw [css, CSSCode.kasaiApm, CSSCode.numLogical_ofCheck_add, card_qubits]

/-- Both check matrices have rank exactly 286. -/
theorem ranks : (kasaiApmHX 3 F G).rank = 286 ∧ (kasaiApmHZ 3 F G).rank = 286 := by
  have := dimension_identity
  have := numLogical_ge
  have := rank_lower
  have := rank_eq
  omega

/-- Table A1 of Zhao et al. for `P = 96`, exact number of logical qubits. -/
theorem numLogical_eq : css.toStabCode.numLogical = 580 := by
  have := dimension_identity
  have := ranks
  omega

end ApmZhaoTableA1
