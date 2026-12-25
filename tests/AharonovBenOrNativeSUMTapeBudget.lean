import FTQCLean.FT.AharonovBenOr.Gadget.Native.RecordedSchedule

/-! Boundary cases for signed tape and common feedback budgets. -/

open Matrix Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.NativeFlaggedSUM
open FTQCLean.AharonovBenOr.NativeSUMRawAlphabet
open FTQCLean.HermitianRecordChronology
open scoped Matrix BigOperators

noncomputable section

example {m : ℕ} (X : Hermitian m) :
    (∑ u : (_ : Fin 0) → Unit,
      (traceGauge m).size
        (tapeColumn (fun i _ => Fin.elim0 i) u X -
          tapeColumn (fun i _ => Fin.elim0 i) u X)) = 0 := by
  simp [(traceGauge m).zero]

example {m : ℕ} (X : Hermitian m) (A B : Unit → Matrix (Fin m) (Fin m) ℂ)
    (c : ℝ) (hc : 0 ≤ c) (hA : ∀ o, (A o)ᴴ * A o = 1) (hB : ∀ o, (B o)ᴴ * B o = 1)
    (h : ∀ X, (traceGauge m).size (sandwich (A ()) X - sandwich (B ()) X) ≤
      c * (traceGauge m).size X) :
    (∑ u : (_ : Fin 1) → Unit,
      (traceGauge m).size
        (tapeColumn (fun _ => A) u X - tapeColumn (fun _ => B) u X)) ≤
      c * (traceGauge m).size X := by
  simpa only [Fin.sum_univ_one] using tapeColumn_sub_le
    (n := 1) (T := fun _ => Unit) (fun _ => A) (fun _ => B)
    (fun _ => by simpa using hA ()) (fun _ => by simpa using hB ())
    (fun _ => c) (fun _ => hc) (fun _ Y => by simpa using h Y) X
