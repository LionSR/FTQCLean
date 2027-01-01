/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Teleportation

/-!
# A live memory operation

Input residuals and measurement displacements enter the two ends
of the existing extraction history. All intermediate pulses use the
physical two-basis memory circuit.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Inserting the two endpoint masks into an effective history

Only the first and the last data slots can change. In particular no
report flip is reinterpreted or erased. The statement also covers the
shortest history, with exactly one noisy round.
-/

section Edges

variable {P Q : Type} {T : ℕ}

def edges (f : FrameDem.Fault P Q T → F2) (a b : P → F2) : FrameDem.Fault P Q T → F2
  | .inl (j, q) => if j = 0 then f (.inl (j, q)) + a q else
      if j = Fin.last (T + 1) then f (.inl (j, q)) + b q else f (.inl (j, q))
  | .inr i => f (.inr i)

variable (f : FrameDem.Fault P Q T → F2) (a b : P → F2)

theorem edges_first : FrameDem.data (edges f a b) 0 = FrameDem.data f 0 + a := by
  funext q
  simp [FrameDem.data, edges]

theorem edges_last : FrameDem.data (edges f a b) (Fin.last (T + 1)) =
    FrameDem.data f (Fin.last (T + 1)) + b := by
  funext q
  simp [FrameDem.data, edges]

theorem edges_succ (i : Fin T) : FrameDem.data (edges f a b) i.succ.castSucc =
    FrameDem.data f i.succ.castSucc := by
  funext q
  simp [FrameDem.data, edges]

theorem edges_flip (i : Fin (T + 1)) :
    FrameDem.flip (edges f a b) i = FrameDem.flip f i := rfl

theorem edges_support (u : FrameDem.Fault P Q T) (hu : edges f a b u ≠ 0) :
    f u ≠ 0 ∨ (∃ q, u = .inl (0, q) ∧ a q ≠ 0) ∨
      (∃ q, u = .inl (Fin.last (T + 1), q) ∧ b q ≠ 0) := by
  by_cases hf : f u = 0
  · right
    rcases u with ⟨i, q⟩|j
    · simp only [edges, hf, zero_add] at hu
      split_ifs at hu with hi hi
      · exact .inl ⟨q, by rw [hi], hu⟩
      · exact .inr ⟨q, by rw [hi], hu⟩
      · contradiction
    · exact (hu hf).elim
  · exact .inl hf

end Edges

/-!
## A live pair of patches through all noisy memory rounds

An arbitrary input frame enters the first data slots. The error
induced by the Bell read enters the final data slots. The memory
detectors can therefore be used without modifying their definition.
-/

section History

open Memory Memory.Extraction Memory.Extraction.MemoryDraw

variable {m T : ℕ}

theorem kick_add {I : Type} [Fintype I] [DecidableEq I] (d a : Mask I) :
    Scales (kick d * pa a) (kick (d + a)) :=
  ((kick_pa d).right _).trans ((pa_mul d a).trans (pa_kick _))

noncomputable def rounds (x : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Memory.Reports m T) :=
  memRoundsXZ x z (fun j => (o j).1) (fun j => (o j).2)

theorem rounds_with (x : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Memory.Reports m T) (a b : Sheet m) (i : Fin (T + 1)) :
    Scales (rounds x z o i * pa a)
      (rounds (edges x a.1 b.1) (edges z a.2 b.2) o i) := by
  unfold rounds
  induction i using Fin.induction with
  | zero =>
    simp only [memRoundsXZ, Fin.induction_zero, edges_first, edges_flip]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (Time.synProj _)]
    exact ((kick_add (FrameDem.data x 0, FrameDem.data z 0) a).left _).left _
  | succ j ih =>
    simp only [memRoundsXZ, Fin.induction_succ, edges_succ, edges_flip] at ih ⊢
    rw [Matrix.mul_assoc, Matrix.mul_assoc (Time.synProj _), Matrix.mul_assoc (zph _),
      Matrix.mul_assoc (shift _)]
    exact (((ih.left _).left _).left _).left _

noncomputable def finish (x : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Memory.Reports m T) :=
  pa (FrameDem.data x (Fin.last (T + 1)), FrameDem.data z (Fin.last (T + 1))) *
    rounds x z o (Fin.last T)

theorem finish_with (x : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Memory.Reports m T) (a b : Sheet m) :
    Scales (pa b * (finish x z o * pa a))
      (finish (edges x a.1 b.1) (edges z a.2 b.2) o) := by
  rw [finish, finish, edges_last, edges_last, Matrix.mul_assoc]
  refine (pa_group ..).trans ?_
  rw [add_comm b]
  exact (rounds_with x z o a b _).left _

theorem physical_finish (f : MemoryDraw m T) (o : Memory.Reports m T) :
    Scales (beforeTerminal f o)
      (finish ((pairRound m).xHistory f) ((pairRound m).zHistory f) o) := by
  rw [beforeTerminal, through_eq, Matrix.mul_smul, Matrix.mul_smul, finish,
    Round.x_end, Round.z_end]
  refine ⟨F2.sign ℂ (totalPhase (signs f) (Fin.last T)), ?_⟩
  rw [pa, CodeGrowth.W, Matrix.mul_assoc]
  rfl

end History

/-!
## Protected memory with a live output

Only noisy extraction reports and destructive Bell words are recorded.
Correction uses the existing two full-history decoders. The effective
history used in the proof additionally includes the input frame and
the displacement induced by the Bell circuit.
-/

section Memory

open Memory.Extraction Memory.Extraction.MemoryDraw

abbrev EndDraw (m : ℕ) := Bell.Draw (Patches m)
abbrev MemTape (m T : ℕ) := Memory.Reports m T × Sheet m

variable {m T : ℕ}

noncomputable instance memTapeFintype : Fintype (MemTape m T) := instFintypeProd _ _

noncomputable def memDecode (o : Memory.Reports m T) (r : Sheet m) : Sheet m :=
  (correctX ((o, sz r), sx r), correctZ ((o, sz r), sx r))

noncomputable def memory (f : MemoryDraw m T) (d : EndDraw m) (r : MemTape m T) :=
  d.terminal (memDecode r.1) r.2 * beforeTerminal f r.1

theorem before_tp (f : MemoryDraw m T) : Kraus.IsTP (beforeTerminal f) :=
  tp_correct (tp_correct ((pairRound m).repeated f)
    (A := fun _ => zph (fun q => (finalMark f q).2)) (fun _ =>
      (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))))
      (A := fun _ => shift (fun q => (finalMark f q).1)) (fun _ =>
        (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

theorem memory_tp (f : MemoryDraw m T) (d : EndDraw m) : Kraus.IsTP (memory f d) :=
  tp_pair (before_tp f) (L := fun o => d.terminal (memDecode o)) (fun _ => d.terminal_tp _)

noncomputable def account (f : MemoryDraw m T) (a b : Sheet m) : Memory.Fault m T where
  x := F2.support (edges ((pairRound m).xHistory f) a.1 b.1)
  z := F2.support (edges ((pairRound m).zHistory f) a.2 b.2)

def memView (r : MemTape m T) : Memory.Tape m T := ((r.1, sz r.2), sx r.2)

theorem terminal_on (d : EndDraw m) (c : Sheet m → Sheet m) (r a : Sheet m)
    (K V : QubitOp (Patches m)) (h : Scales (pa d.arrive * (K * pa a)) V) :
    Scales (d.terminal c r * K * pa a) (pa d.release * (virtual (c r) r * V)) := by
  rw [Matrix.mul_assoc]
  refine ((d.terminal_scale c r).right _).trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact (h.left _).left _

theorem memory_scale (f : MemoryDraw m T) (d : EndDraw m) (a : Sheet m) (r : MemTape m T) :
    Scales (memory f d r * pa a)
      (pa d.release * (account f a d.arrive).step.op (memView r)) := by
  have k := (((physical_finish f r.1).right (pa a)).left (pa d.arrive)).trans
    (finish_with _ _ r.1 a d.arrive)
  have h := terminal_on d (memDecode r.1) r.2 a _ _ k
  simpa only [memory, account, Memory.Fault.step, memoryStepXZ, F2.indicator_support,
    memView, virtual, memDecode, correctX, correctZ, zMemKraus, memKraus,
    finish, pa, CodeGrowth.W, rounds, Matrix.mul_assoc] using h

end Memory

end LatticeSurgery.Seam.Parallel.Bell
