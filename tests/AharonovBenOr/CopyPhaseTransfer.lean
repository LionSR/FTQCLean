/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateFlags
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction
/-!
# Copy-clock acceptance and retained coherence

A target phase at the sole copying location over `ZMod 3` leaves the
zero-flag branch with a changed off-diagonal entry. The data, distinct
third block and reference marginal is nevertheless exact after discard.
-/

open Matrix
open FTQCLean.AharonovBenOr
open PrivateRejectionFlags RepeatedExtraction
open FTQCLean.AddressedFaultSupport

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev J := Fin 1
private abbrev W := DitWord J 3

private theorem fullSchedule : visits J = [] ++ [(0, 0)] := by
  rw [visits, show (Finset.univ : Finset (J × J)) = {(0, 0)} from by decide]
  simp

private def C : Set W := Set.univ

private theorem alwaysAccepts (w : W) : reject 3 C w = 0 :=
  reject_of_near 3 C w w (Set.mem_univ _) (by simp)

private def left : Input Bool J 3 := (false, 1)
private def right : Input Bool J 3 := (true, 0)

private def ψ (x : Input Bool J 3) : ℂ := if x = left ∨ x = right then 1 else 0
private def ρ : Matrix (Input Bool J 3) (Input Bool J 3) ℂ := vecMulVec ψ (star ψ)

-- The tested branch retains an actual relative phase on a joint pure input.
example :
    (KrausFamily.single (copyClockBranch 3 Bool C 0 [] [] 0 0 0 1)).map ρ
        (prepared 3 C left) (prepared 3 C right) ≠
      (KrausFamily.single (controlBranch 3 Bool C 0)).map ρ
        (prepared 3 C left) (prepared 3 C right) := by
  rw [copyClockBranch_map_on_image 3 C 0 [] [] 0 0 0 1 fullSchedule,
    controlBranch_map_on_image, alwaysAccepts, alwaysAccepts]
  have h : QuditPauli.phaseChar 3 1 ≠ 1 := by
    rw [← (QuditPauli.phaseChar 3).map_zero_eq_one]
    exact fun h => one_ne_zero (QuditPauli.phaseChar_injective 3 h)
  simpa [ρ, ψ, left, right, Matrix.vecMulVec_apply, Pi.zero_def] using h

-- A target clock occurring before the SUM transfers the negative exponent
-- to the source even when the copy target was not prepared in zero.
example :
    eval (addressedExtraction (p := 3) ([(0, 0)] : List (J × J))) * copyClock 3 0 0 0 1 =
      copyClock 3 0 0 (-1) 1 * eval (addressedExtraction [(0, 0)]) := by
  simpa using copyClock_before_sum (I := J) (J := J) 3 0 0 0 1

-- Replacing the SUM outright by the identity still gives the accepted bank
-- on the promised source code, although the raw output need not copy it.
open scoped Classical in
example :
    Matrix.diagonal (fun o : Output Bool J 3 => if flags 3 o.2 = 0 then (1 : ℂ) else 0) *
        prepareCopyReplacement 3 Bool C [] [] 1 = prepareCopyReplacement 3 Bool C [] [] 1 := by
  have h := prepareCopyReplacement_accepts (R := Bool) 3 C [] [] 0 0 fullSchedule 1 (one_mem _)
  have hcode : (Matrix.diagonal (fun x : Input Bool J 3 =>
      if x.2 ∈ C then (1 : ℂ) else 0)) = 1 := by
    simp [C]
  rwa [hcode, Matrix.mul_one, Matrix.mul_one] at h

-- With a nonzero native coupling and a live reference, the entire
-- unnormalized accepted marginal is invariant after the actual discard.
example (σ : Matrix (ControlInput Bool J 3) (ControlInput Bool J 3) ℂ) :
    traceProbeWorkspace 3 ((KrausFamily.single
      (nativeControl 3 Bool (1 : W) *
        copyClockBranch 3 (LiveData Bool J 3) C 0 [] [] 0 0 0 1)).map σ) =
    traceProbeWorkspace 3 ((KrausFamily.single
      (nativeControl 3 Bool (1 : W) * controlBranch 3 (LiveData Bool J 3) C 0)).map σ) :=
  copyClock_controlBranch_marginal 3 C 1 0 [] [] 0 0 0 1 fullSchedule σ
