/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromePlan

/-!
# The fixed clock and fault records of repeated extraction

Each of the T + 1 noisy rounds has its own addresses. The remaining data
slot is the wait immediately before the perfect terminal syndrome. There
are no live target wires in that wait. The same address gives both Pauli
components throughout.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory.Layout

variable {P Z X : Type} {T : ℕ}

abbrev Ledger (P Z X : Type) (T : ℕ) := Frames P X Z T → Beat → Stamp

def frameOrder (P Z X : Type) (T : ℕ) :
    ((Fin (T + 1) × Vertex P Z X) ⊕ P) ≃ Frames P X Z T where
  toFun
    | .inl (i, .inl q) => .inl (i.castSucc, q)
    | .inl (i, .inr (.inl c)) => .inr (.inl (i, c))
    | .inl (i, .inr (.inr c)) => .inr (.inr (i, c))
    | .inr q => .inl (Fin.last _, q)
  invFun
    | .inl (i, q) => Fin.lastCases (motive := fun _ => _) (.inr q)
        (fun j => .inl (j, .inl q)) i
    | .inr (.inl (i, c)) => .inl (i, .inr (.inl c))
    | .inr (.inr (i, c)) => .inl (i, .inr (.inr c))
  left_inv := by
    rintro (⟨i, q|c|c⟩|q) <;> simp
  right_inv := by
    rintro (⟨i, q⟩|⟨i, c⟩|⟨i, c⟩)
    · induction i using Fin.lastCases <;> simp
    · rfl
    · rfl

def atRound (f : Ledger P Z X T) (i : Fin (T + 1)) : Pattern P Z X :=
  fun v => f (frameOrder P Z X T (.inl (i, v)))

def finalMark (f : Ledger P Z X T) (q : P) : F2 × F2 := (f (.inl (Fin.last _, q)) single).1

namespace Round

variable [Fintype P] [Fintype Z] [Fintype X]
variable [DecidableEq P] [DecidableEq Z] [DecidableEq X]

variable (R : Round P Z X) (f : Ledger P Z X T)

noncomputable def series (T : ℕ) : Plan (Frames P X Z T) :=
  ((R.plan.copies (Fin (T + 1))).sum (Plan.direct P)).rename (frameOrder P Z X T)

theorem active_round (i : Fin (T + 1)) (v : Vertex P Z X) :
    (R.series T).values f (frameOrder P Z X T (.inl (i, v))) =
      R.effective (atRound f i) v :=
  Plan.partRename ((R.plan.copies (Fin (T + 1))).sum (Plan.direct P))
    (frameOrder P Z X T) f (.inl (i, v))

theorem final_value (q : P) :
    (R.series T).values f (.inl (Fin.last _, q)) = finalMark f q :=
  Plan.partRename ((R.plan.copies (Fin (T + 1))).sum (Plan.direct P))
    (frameOrder P Z X T) f (.inr q)

noncomputable def xHistory (u : FrameDem.Fault P Z T) :=
  ((R.series T).values f (frameX u)).1

noncomputable def zHistory (u : FrameDem.Fault P X T) :=
  ((R.series T).values f (frameZ u)).2

theorem x_data (i : Fin (T + 1)) :
    FrameDem.data (R.xHistory f) i.castSucc = R.dataX (atRound f i) :=
  funext fun q => congrArg Prod.fst (R.active_round f i (.inl q))

theorem z_data (i : Fin (T + 1)) :
    FrameDem.data (R.zHistory f) i.castSucc = R.dataZ (atRound f i) :=
  funext fun q => congrArg Prod.snd (R.active_round f i (.inl q))

theorem z_report (i : Fin (T + 1)) :
    FrameDem.flip (R.xHistory f) i = R.zFlip (atRound f i) :=
  funext fun c => congrArg Prod.fst (R.active_round f i (.inr (.inl c)))

theorem x_report (i : Fin (T + 1)) :
    FrameDem.flip (R.zHistory f) i = R.xFlip (atRound f i) :=
  funext fun c => congrArg Prod.snd (R.active_round f i (.inr (.inr c)))

theorem x_end :
    FrameDem.data (R.xHistory f) (Fin.last (T + 1)) = fun q => (finalMark f q).1 :=
  funext fun q => congrArg Prod.fst (R.final_value f q)

theorem z_end :
    FrameDem.data (R.zHistory f) (Fin.last (T + 1)) = fun q => (finalMark f q).2 :=
  funext fun q => congrArg Prod.snd (R.final_value f q)

/-- Actual matrices in time order. Both check records are kept at every round. -/
noncomputable def run (r : Fin (T + 1) → (Z → F2) × (X → F2)) (i : Fin (T + 1)) :
    Matrix (P → F2) (P → F2) ℂ :=
  Fin.induction (motive := fun _ => Matrix (P → F2) (P → F2) ℂ)
    (R.record (atRound f 0) (r 0).1 (r 0).2)
    (fun j M => R.record (atRound f j.succ) (r j.succ).1 (r j.succ).2 * M) i

end Round

def totalPhase (a : Fin (T + 1) → F2) (i : Fin (T + 1)) : F2 :=
  Fin.induction (motive := fun _ => F2) (a 0) (fun j s => a j.succ + s) i

end LatticeSurgery.Seam.Parallel.Memory.Extraction
