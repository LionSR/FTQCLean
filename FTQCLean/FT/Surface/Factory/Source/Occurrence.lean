/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Transcript
import FTQCLean.FT.Surface.Factory.Source.Wait

/-!
# A physical occurrence of a 15-to-1 attempt

Each occurrence keeps the actual child states after noisy storage,
the entire private candidate tape, its two acceptance tests and its
unnormalized output. The only restriction on a record is positive
conditional weight. The physical prior and its support law are kept
separate. A storage erasure vetoes the attempt even when its fallback
state passes both tests.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

variable {m : ℕ}

structure Occurrence (m : ℕ) where
  device : Addr → Device m
  held : QRM15Point → Option (Patch m)
  tape : (Hold.check device held).Tape
  live : 0 < (Hold.check device held).weight tape

namespace Occurrence

variable (o : Occurrence m)

def Clear : Prop := (∀ i, ¬ (o.device i).Bad) ∧ (∀ u, o.held u ≠ none)

noncomputable def child : Children m := fun u => (o.held u).getD (resetZero m)

noncomputable def answer := (Hold.check o.device o.held).value o.tape

noncomputable def record : (raw o.device o.child).Tape := o.tape.1

noncomputable def passedTest : Bool := o.tape.2

noncomputable def vec := (raw o.device o.child).run (encode m prep) o.record

noncomputable def syndrome := (round o.device o.child).value o.record.1

noncomputable def parity := reports o.device o.child o.record.1

noncomputable def input := prodVec fun u => readout m *ᵥ (o.child u).ket

noncomputable def projected :=
  sector o.syndrome *ᵥ (preProj (1 + o.parity) *ᵥ o.input)

theorem run_eq (h : o.Clear) : ∃ c : ℂ, o.vec = c • SurfaceDelivery.enc m o.projected := by
  obtain ⟨c, hc⟩ := round_run h.1 o.child o.record.1
  let q : Spectators m := o.record.2
  have h₁ : o.vec = (c * scalar q) •
      decodedKet m (result (post (translated (factors o.child) o.parity)) o.syndrome) := by
    let r := o.record
    change (raw o.device o.child).run (encode m prep) r = _
    unfold raw at r ⊢
    rw [Process.run_bind, hc, Process.run_smul, checked_full, mul_smul]
    exact congrArg (c • ·) (discard_decoded q _)
  have inp : prodVec (fun i => vector (factors o.child i)) = o.input := by
    simp_rw [factors_eq]
    rfl
  rw [normalized_sector, inp, decoded_smul] at h₁
  refine ⟨c * scalar q * ratio / scale m, ?_⟩
  rw [h₁, enc_eq, smul_smul, smul_smul, div_mul_cancel₀ _ (scale_ne m)]
  rfl

theorem encoded (h : o.Clear) : o.vec ∈ (surfaceCode m).toStabCode.codeSpace := by
  obtain ⟨c, hc⟩ := o.run_eq h
  rw [hc]
  exact Submodule.smul_mem _ _ (enc_mem _)

theorem positive : testOp m o.passedTest *ᵥ o.vec ≠ 0 := by
  have live := o.live
  rw [Hold.check_weight] at live
  let K := (raw o.device o.child).bind fun _ => test m
  let r : K.Tape := o.tape
  change 0 < mass (K.run (encode m prep) r) at live
  have ne : K.run (encode m prep) r ≠ 0 := mt (mass_eq_zero_iff _).mpr live.ne'
  unfold K at r ne
  rw [Process.run_bind] at ne
  exact ne

theorem pass (h : o.Clear) : o.passedTest = true := by
  have live := o.positive
  cases hw : o.passedTest with
  | false =>
    rw [hw] at live
    exact (live (test_kill (o.encoded h))).elim
  | true => rfl

theorem vec_ne : o.vec ≠ 0 := by
  intro hz
  exact o.positive (by rw [hz, Matrix.mulVec_zero])

theorem answer_eq (h : o.Clear) :
    o.answer = if o.syndrome = 0 then some (passed o.vec) else none := by
  classical
  have h₀ : o.answer = (candidate o.device o.child).value o.tape := ite_eq_left h.2
  rw [h₀]
  change (if decide (o.syndrome = 0) && o.passedTest then some (passed o.vec) else none) = _
  simp [o.pass h]

theorem projected_ne (h : o.Clear) : o.projected ≠ 0 := by
  intro he
  obtain ⟨c, hc⟩ := o.run_eq h
  apply o.vec_ne
  rw [hc, he, enc_eq]
  simp [decodedKet]

end Occurrence

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
