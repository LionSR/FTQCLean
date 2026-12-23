/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Instrument

/-!
# Exact identification of the physical matrices at fixed work records

Both raw readouts are functions of their respective final work
configurations. Slicing by work therefore implements precisely the
two original projectors, including all amplitudes that interfered
upstream of these projectors.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault
open RecoveryResourceBoundary RecoveryLaneFault TwoBlockSumBoundary
open RepeatedExtraction (wordBasis)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

noncomputable local instance mvCode (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C
noncomputable local instance mvEnv : Fintype Env := inferInstance

theorem install_mulVec (C : LinearCode (ZMod p) I) (v : W → ℂ) :
    install (stock C) *ᵥ v =
      embeddedResource (halfTargetEmbedding C) (fun _ => targetAmplitude C) v := by
  classical
  funext y
  obtain ⟨⟨x, t⟩, rfl⟩ := (wordBasis (I := I) (J := I) (p := p)).symm.surjective y
  have he : (install (stock C) *ᵥ v) (wordBasis.symm (x, t)) = uniformBank C t * v x := by
    simp [Matrix.mulVec, dotProduct, install_ideal, Matrix.one_apply, ite_mul]
  rw [he, uniformBank_apply]
  by_cases h : ∀ i, t i ∈ C
  · rw [ite_eq_left h]
    exact (embeddedResource_on (halfTargetEmbedding C) (fun _ => targetAmplitude C) v x
      (fun i => ⟨t i, h i⟩)).symm
  · rw [ite_eq_right h, zero_mul]
    symm
    apply embeddedResource_off
    rintro ⟨⟨z, a⟩, ha⟩
    have hh : (fun i => (a i).val) = t := congrArg Prod.snd (wordBasis.symm.injective ha)
    exact h (fun i => (congrFun hh i) ▸ (a i).property)

/-- The physical matrices from delivered words to data slices. -/
def cut (b : W) (T : Matrix Out Out ℂ) (k : Env) : Matrix In W ℂ →ₗ[ℂ] Op :=
  (slice k).comp (post (T * basisInjection (attachTailEmbedding b)))

theorem cut_eval {R : Type} (b : W) (C : LinearCode (ZMod p) I)
    (A : Matrix In In ℂ) (T : Matrix Out Out ℂ) (k : Env) (v : R × W → ℂ) (r : R) :
    cut b T k (A * install (stock C)) *ᵥ (fun x => v (r, x)) =
      fun x => runHalfInput C b A T v (r, outputSplit.symm (x, k)) := by
  let L := T * basisInjection (attachTailEmbedding b)
  funext x
  change ((L * (A * install (stock C))) *ᵥ (fun y => v (r, y))) (outputSplit.symm (x, k)) =
    (fun z => runHalfInput C b A T v (r, z)) (outputSplit.symm (x, k))
  rw [runHalfInput_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, install_mulVec]

private theorem inverse_eval {R : Type} (M : Op) (v : R × Out → ℂ) (r : R) (k : Env) :
    M *ᵥ (fun x => v (r, outputSplit.symm (x, k))) =
      fun x => onData M v (r, outputSplit.symm (x, k)) := by
  funext y
  have hd : readData (outputSplit.symm (y, k)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, k))
  have hs (x : W) : setData (outputSplit.symm (y, k)) x = outputSplit.symm (x, k) := by
    funext ⟨i, t⟩
    by_cases h : t = .inr 0 <;> simp [setData, outputSplit, h]
  change _ = M.mulVec (fun x => v (r, setData (outputSplit.symm (y, k)) x))
    (readData (outputSplit.symm (y, k)))
  simp only [hd, hs]

variable {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

def stitched (c : I → (ZMod p)ˣ) (K L : Op) : Op :=
  (weightedFourierCircuit p c).adjoint.op * L * (weightedFourierCircuit p c).op * K

set_option maxHeartbeats 800000 in
-- Both large rectangular matrices specialize to their original scheduled operators.
/-- Matrix equality, before taking norms or summing over any records. -/
theorem stitched_eq (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (k l : Env) (bX bZ : W) :
    stitched c (cut bX (evalHistory TX.steps) k (evalHistory HX.steps * install (stock B)))
      (cut bZ (evalHistory TZ.steps) l (evalHistory HZ.steps * install (stock C))) =
      (selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ (earlierRaw k) (earlierRaw l)).submatrix
        (fun x => ((k, l), x)) id := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Unit × W → ℂ := fun y => (Pi.single j 1 : W → ℂ) y.2
  let U := weightedFourierCircuit p c
  let x := runHalfInput B bX (evalHistory HX.steps) (evalHistory TX.steps) v
  let y := wordAction U.op (keepEarlierPorts x)
  let z := runHalfInput C bZ (evalHistory HZ.steps) (evalHistory TZ.steps) y
  have hx := cut_eval bX B (evalHistory HX.steps) (evalHistory TX.steps) k v ()
  have hz := cut_eval bZ C (evalHistory HZ.steps) (evalHistory TZ.steps) l y ((), k)
  have hid : QuditPauli.toMatrix (⟨(0 : W), 0, 0⟩ : QuditPauli p I) = 1 :=
    map_one QuditPauli.toMatrix
  have hv : wordAction (1 : Op) v = v := by
    funext a
    exact congrFun (Matrix.one_mulVec _) a.2
  have hright (u : W) :
      (selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ (earlierRaw k) (earlierRaw l)).mulVec
          (fun x => v ((), x)) ((k, l), u) =
        onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) := by
    rw [selectedRecoveryMatrix_eval _ _ _ _ _ _ _ _ _ _ _ v () u (k, l)]
    simp only [selectedRecovery, LinearMap.comp_apply, hid, hv]
    change (if earlierRaw k = earlierRaw k ∧
        PrivateReports.readRaw (outputSplit.symm (u, l)) = earlierRaw l
      then onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) else 0) = _
    exact ite_eq_left ⟨rfl, rfl⟩
  let K := cut bX (evalHistory TX.steps) k (evalHistory HX.steps * install (stock B))
  let L := cut bZ (evalHistory TZ.steps) l (evalHistory HZ.steps * install (stock C))
  have hleft : stitched c K L *ᵥ (fun x => v ((), x)) =
      fun u => onData U.adjoint.op z (((), k), outputSplit.symm (u, l)) := by
    change (U.adjoint.op * L * U.op * K) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [show K *ᵥ (fun x => v ((), x)) = _ from hx]
    change U.adjoint.op *ᵥ (L *ᵥ (fun a => y (((), k), a))) = _
    rw [show L *ᵥ (fun a => y (((), k), a)) = _ from hz]
    exact inverse_eval U.adjoint.op z ((), k) l
  funext u
  exact (congrFun hleft u).trans (hright u).symm

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
