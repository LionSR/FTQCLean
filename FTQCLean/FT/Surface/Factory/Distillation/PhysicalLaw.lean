/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Discarded

/-!
# The physical instrument satisfies the Hilbert-space round law

Use the measured parity record, the observed syndrome projector, the
actual normalized accepted output and the discarded syndrome vector.
The stochastic bound for the concrete node and the proof that its
private tapes are admissible appear in SurfaceFactoryRoundLaw.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

variable {m : ℕ} {Ω : Type}

namespace Occurrence

variable (o : Occurrence m)

noncomputable def replacement := (o.answer.getD (resetZero m)).ket

theorem accepted (h : o.Clear) (ha : o.answer.isSome = true) :
    ∃ c : ℂ, o.replacement =
      c • SurfaceDelivery.enc m (protocol132Kraus (1 + o.parity) *ᵥ o.input) := by
  have hs : o.syndrome = 0 := by
    by_contra ne
    rw [o.answer_eq h, ite_eq_right ne] at ha
    contradiction
  have hp : o.projected = protocol132Kraus (1 + o.parity) *ᵥ o.input := by
    rw [projected, hs, sector_zero, protocol132Kraus_eq, QRM15.decoder_mul_projector,
        Matrix.mulVec_mulVec]
  obtain ⟨c, hc⟩ := o.run_eq h
  refine ⟨((Real.sqrt (mass o.vec) : ℂ)⁻¹) * c, ?_⟩
  rw [replacement, o.answer_eq h, ite_eq_left hs]
  change normalized (testOp m true *ᵥ o.vec) = _
  rw [test_fix (o.encoded h), normalized, ite_eq_right o.vec_ne, ← hp, mul_smul, hc]

theorem rejected (h : o.Clear) (ha : o.answer.isSome = false) :
    ∃ c : ℂ, o.junk =
      c • (rejection o.syndrome *ᵥ (preProj (1 + o.parity) *ᵥ o.input)) := by
  refine o.junk_eq h ?_
  intro hs
  rw [o.answer_eq h, ite_eq_left hs] at ha
  contradiction

end Occurrence

noncomputable def physical (O : Ω → Occurrence m) : SurfaceDelivery.Round Ω m where
  acc t := (O t).answer.isSome
  b t := 1 + (O t).parity
  rd _ _ := readout m
  hrd _ _ := readout_exact m
  rej t := rejection (O t).syndrome
  hrej t := kills (O t).syndrome
  outA t := (O t).replacement
  junk t := (O t).junk

theorem physical_law (O : Ω → Occurrence m) {fail : Ω → Prop}
    (h : ∀ t, ¬ fail t → (O t).Clear) :
    (physical O).Law fail (fun u t => ((O t).child u).ket) := by
  intro t good
  cases ha : (O t).answer.isSome with
  | false =>
    obtain ⟨c, hc⟩ := (O t).rejected (h t good) ha
    exact ⟨c, fun he => (Bool.false_ne_true (ha.symm.trans he)).elim, fun _ => hc⟩
  | true =>
    obtain ⟨c, hc⟩ := (O t).accepted (h t good) ha
    exact ⟨c, fun _ => hc, fun he => (Bool.false_ne_true (he.symm.trans ha)).elim⟩

theorem nonzero {k : ℕ} (O : Fin k → Ω → Occurrence m) (t : Ω) :
    ¬ ZeroBranch (fun c => physical (O c)) t := by
  rintro ⟨c, _, hz⟩
  exact (O c t).junk_ne hz

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
