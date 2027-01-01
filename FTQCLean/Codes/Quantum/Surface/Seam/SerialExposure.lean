/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.CircuitSupport

/-!
# Serial wait exposure and disjoint inherited-row batches

In the serial implementation every row read has its own wait on a given
patch site. A facing X at any such location changes the same next seam
detector. Bounded column weight therefore does not give bounded row weight.
The inherited row supports admit two disjoint checkerboard batches. Using
those batches physically requires parallel target wires and a new schedule.
-/

open Matrix Finset
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.CircuitNoise

variable {m : ℕ}

/-- One X on the facing data wire during a specified old target read. -/
def facingWait (j : OldZ m) (r : Row m) : RowFault j :=
  .read (some (.inl (Persistent.facing r))) (Pauli.ofX 1)

private theorem end_wait_data (j : OldZ m) (r : Row m) :
    (Bulk.dataPart (rowFrame (facingWait j r))).x = Persistent.dataBit r := by
  let f := facingWait j r
  have pass (qs : List (Data m)) : Bulk.evolve (Bulk.collect [f]) qs 1 = 1 := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have one : Pauli.cnotFun (some q) none (1 : Pauli (Option (Data m))) = 1 :=
        (PauliAut.cnot (some q) none (by simp)).val.map_one
      simpa only [Bulk.evolve,one,show (Bulk.collect [f]).after q = 1 by
        simp [f,facingWait,Bulk.collect,Bulk.Fault.after],one_mul] using ih
  have prep : (Bulk.collect [f]).prepared = 1 := by
    simp [f,facingWait,Bulk.collect,Bulk.Fault.prepared]
  change (Bulk.dataPart ((Bulk.collect [f]).atRead *
    Bulk.evolve (Bulk.collect [f]) _ (Bulk.collect [f]).prepared)).x = _
  rw [prep,pass,mul_one,Persistent.dataBit_single]
  funext v
  simp [f,facingWait,Bulk.collect,Bulk.Fault.atRead,Bulk.dataPart,Pauli.atSite,Pi.single_apply]

/-- The next seam detector is shared by every such physically distinct
wait, even if a different inherited row saw the data change earlier. -/
theorem wait_hits_next (j : OldZ m) (r : Row m) (later : Finset (OldZ m)) :
    Time.Detector.differences (rawDelta (facingWait j r) later (0 : Fin 2)) (1,.inr r) = 1 := by
  change rawDelta (facingWait j r) later (0 : Fin 2) 1 (.inr r) +
    rawDelta (facingWait j r) later (0 : Fin 2) 0 (.inr r) = 1
  simp only [rawDelta,show ¬ (1 : Fin 2) < 0 by decide,show (1 : Fin 2) ≠ 0 by decide,
    ite_false,lt_irrefl,ite_true,during,Sum.elim_inr,add_zero,stable,end_wait_data]
  exact (congrFun (Persistent.syndrome_bit r) r).trans (Pi.single_eq_same ..)

/-- A single detector sees a family of 2m(m+1) different charged read-layer
waits, one per row in a complete serial scan. This lower bound diverges
with the patch size although every single fault has bounded footprint. -/
theorem serial_fan_in (r : Row m) (suffix : OldZ m → Finset (OldZ m)) :
    #(univ.filter fun j : OldZ m => Time.Detector.differences
      (rawDelta (facingWait j r) (suffix j) (0 : Fin 2)) (1,.inr r) = 1) = 2 * (m + 1) * m := by
  simp [wait_hits_next,OldZ,Fintype.card_sum,Fintype.card_prod]
  ring

private def squareColor (q : Fin (m + 1) × Fin m) := (q.1.val + q.2.val) % 2

def rowColor (j : OldZ m) : Fin 2 := ⟨j.elim squareColor squareColor,by
  cases j <;> exact Nat.mod_lt _ (by decide)⟩

private theorem same_patch {a b : Fin (m + 1) × Fin m} (q : SurfaceQubit m)
    (color : squareColor a = squareColor b)
    (ha : hgpHZ (openRepCheck m) (openRepCheck m) a q ≠ 0)
    (hb : hgpHZ (openRepCheck m) (openRepCheck m) b q ≠ 0) : a = b := by
  rcases a with ⟨r,j⟩
  rcases b with ⟨t,k⟩
  change (r.val + j.val) % 2 = (t.val + k.val) % 2 at color
  rcases q with ⟨x,y⟩|⟨x,y⟩ <;>
    simp [hgpHZ_apply_inl,hgpHZ_apply_inr,openRepCheck] at ha hb <;>
    apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- Two distinct inherited rows of the same color have disjoint actual
CNOT data supports, across both patches and including their open ends. -/
theorem batch_disjoint (j k : OldZ m) (different : j ≠ k) (same : rowColor j = rowColor k) :
    Disjoint (F2.support (oldMask j)) (F2.support (oldMask k)) := by
  rw [Finset.disjoint_left]
  intro q hj hk
  rw [F2.mem_support] at hj hk
  have c := congrArg Fin.val same
  rcases j with a|a <;> rcases k with b|b <;> rcases q with (q|q)|q <;>
    simp only [oldMask,Persistent.zMask,Matrix.row_apply,surfaceMergeHZ,Matrix.of_apply] at hj hk
  all_goals first | exact (hj rfl).elim | exact (hk rfl).elim |
    exact different (congrArg _ (same_patch _ c hj hk))

end LatticeSurgery.Seam.CircuitNoise
