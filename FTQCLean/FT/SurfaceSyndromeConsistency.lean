/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeTerminal

/-!
# What the decoder must infer from a changed terminal report

No noisy report changes and the final syndrome equals H e. This input
to the minimum-weight decoder is identical to that of one final data
error e. Consistency alone forces the returned correction to have that
syndrome. The test applies at every repetition count.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Time

namespace MemoryDraw

variable {m : ℕ} (T : ℕ)

def terminalTape (s : Early.OldWord m) : Tape m T := ((0, s), 0)

def lastOnly (e : Early.Word m) : MemSlot m T → F2
  | .inl (i, q) => if i = Fin.last _ then e q else 0
  | .inr _ => 0

theorem last_final (e : Early.Word m) : FrameDem.final (lastOnly T e) = e := by
  funext q
  simp [FrameDem.final, Finset.sum_apply, FrameDem.data, lastOnly]

theorem last_record (e : Early.Word m) :
    FrameDem.record (capH m) (lastOnly T e) = memRecord 0 (capH m *ᵥ e) := by
  funext i c
  by_cases h : i.val < T + 1
  · have hz : FrameDem.acc (lastOnly T e) i = 0 := by
      apply sum_eq_zero
      intro j hj
      have ne : j ≠ Fin.last _ := by
        intro a
        have l := Fin.le_def.mp (mem_filter.mp hj).2
        rw [a, Fin.val_last] at l
        omega
      funext q
      simp [FrameDem.data, lastOnly, ne]
    simp [FrameDem.record, FrameDem.flipE, FrameDem.flip, lastOnly, memRecord, h, hz]
  · have k : i = Fin.last _ := Fin.ext (by rw [Fin.val_last]; omega)
    rw [k]
    simp [FrameDem.record, FrameDem.flipE, FrameDem.acc_last, last_final, memRecord]

theorem forced (e : Early.Word m) :
    capH m *ᵥ correctX (terminalTape T (capH m *ᵥ e)) = capH m *ᵥ e := by
  let f := lastOnly T e
  have k := FrameDem.syndrome_residual (memProblem m T).isMinWeight_minWeightDecoder.1 f
  rw [FrameDem.final_add, Matrix.mulVec_add] at k
  have d : FrameDem.detect T (memRecord 0 (capH m *ᵥ e)) = (memProblem m T).H *ᵥ f := by
    rw [← last_record, FrameDem.detect_record]
    rfl
  change capH m *ᵥ FrameDem.final ((memProblem m T).minWeightDecoder.decode
    (FrameDem.detect T (memRecord 0 (capH m *ᵥ e)))) = _
  rw [d]
  have h : FrameDem.final f = e := last_final T e
  rw [h] at k
  exact add_left_cancel (k.trans (F2.vec_add_self _).symm)

theorem no_phase (s : Early.OldWord m) : correctZ (terminalTape T s) = 0 := by
  have h : zDetect (0 : Fin (T + 1) → SurfaceMergeXCheck m → F2) 0 = 0 := by
    funext ⟨i, c⟩
    simp [zDetect, FrameDem.detect, zRecord]
  change FrameDem.final ((memZProblem m T).minWeightDecoder.decode (zDetect 0 0)) = _
  rw [h, decoder_zero]
  funext q
  simp [FrameDem.final, Finset.sum_apply, FrameDem.data]

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
