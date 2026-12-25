import FTQCLean.FT.AharonovBenOr.Gadget.Native.RecordedSchedule

/-! A selected slot writes only its own record bit. -/

open Matrix FTQCLean.HermitianRecordChronology
open FTQCLean.AharonovBenOr.NativeFlaggedSUM

noncomputable section

example {m : ℕ} (K : (Fin 2 → Bool) → Bool → Matrix (Fin m) (Fin m) ℂ)
    (x : (Fin 2 → Bool) → Hermitian m) (hx : ∀ u, u 1 ≠ false → x u = 0)
    (v : Fin 2 → Bool) (hv : v 1 = true) :
    routedStep K (fun u o => Function.update u 0 o) x v = 0 :=
  routed_update_preserves_blank 0 1 (by decide) false K x hx v (by simp [hv])

example {m : ℕ} (K : (Fin 2 → Bool) → Bool → Matrix (Fin m) (Fin m) ℂ)
    (x : (Fin 2 → Bool) → Hermitian m) (hx : ∀ u, u 0 ≠ false → x u = 0)
    (v : Fin 2 → Bool) (hv : v 0 = true) :
    routedStep K (fun u o => Function.update u 0 o) x v =
      sandwich (K (Function.update v 0 false) true) (x (Function.update v 0 false)) := by
  simpa only [hv] using routed_update_apply 0 false K x hx v
