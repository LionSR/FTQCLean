import FTQCLean.FT.AharonovBenOr.Gadget.Native.RecordedSchedule

/-! Regression tests for chronological advancement of the full raw tape. -/

open Matrix FTQCLean.HermitianRecordChronology
open FTQCLean.AharonovBenOr.NativeFlaggedSUM

noncomputable section

-- Input 4: chronological result (4 + 1) * 2 = 10, not 4 * 2 + 1.
example : runTape (n := 2) (T := fun _ => ℕ)
    (fun i k x => if i = 0 then x + k else x * k)
    (fun i => if i = 0 then 1 else 2) 4 = 10 := by
  decide

example (x : ℕ) :
    runTape (n := 0) (T := fun _ => Unit)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) x = x := rfl

example (A B : Matrix (Fin 2) (Fin 2) ℂ) (X : Hermitian 2) :
    runTape (n := 2) (T := fun _ => Unit)
      (fun i _ => sandwich (if i = 0 then A else B)) (fun _ => ()) X =
      sandwich (B * A) X := by
  change sandwich B (sandwich A X) = _
  exact sandwich_mul_same B A X
