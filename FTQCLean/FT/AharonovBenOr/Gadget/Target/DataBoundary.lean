/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataGates

/-!
# Execution at the data boundary

The scheduled gate list ends with one location for every data site.
Reinterpreting those locations as Fourier gates leaves the chronological
prefix and every marked port unchanged. The identity holds on every
individual retained workspace label, with arbitrary earlier amplitudes.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault ManyBody

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Site" => PrivateReports.Site I p
local notation "Reg" => (fun _ : Site => ZMod p)
local notation "Steps" => List (Step Reg)
local notation "Op" => Matrix W W ℂ

variable (d : FourierDirection) (c : I → (ZMod p)ˣ)

local instance frameEnv : Fintype Env := inferInstance

def partialLayer (l : List I) : Op :=
  Matrix.piKronecker (fun i => if i ∈ l then d.factor (c i) else 1)

theorem partial_cons (i : I) (l : List I) (hi : i ∉ l) :
    partialLayer d c (i :: l) = partialLayer d c l * placeAt i (d.factor (c i)) := by
  rw [partialLayer, partialLayer, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [hi]
  · simp [hj]

theorem slice_site (i : I) (k : Env) (M : Matrix Out W ℂ) :
    slice k ((turn d c i).op * M) = placeAt i (d.factor (c i)) * slice k M := by
  ext y t
  let ψ : Unit × Out → ℂ := fun z => M z.2 t
  have he := congrFun (onData_placeAt i (d.factor (c i)) ψ)
    ((), outputSplit.symm (y, k))
  have hd : readData (outputSplit.symm (y, k)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, k))
  have hs (x : W) : setData (outputSplit.symm (y, k)) x = outputSplit.symm (x, k) := by
    funext ⟨j, r⟩
    by_cases h : r = .inr 0 <;> simp [setData, outputSplit, h]
  change ((placeAt i (d.factor (c i)) : Op) *ᵥ
    (fun x => M (setData (outputSplit.symm (y, k)) x) t))
      (readData (outputSplit.symm (y, k))) = _ at he
  simp only [hs, hd] at he
  exact he.symm

theorem slice_turns (l : List I) (hn : l.Nodup) (k : Env) (M : Matrix Out W ℂ) :
    slice k (AddressedFaultSupport.eval (l.map (turn d c)) * M) =
      partialLayer d c l * slice k M := by
  induction l generalizing M with
  | nil => simp [partialLayer, AddressedFaultSupport.eval, Matrix.piKronecker_one]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, AddressedFaultSupport.eval, Matrix.mul_assoc, ih hl, slice_site,
      partial_cons _ _ i l hi, Matrix.mul_assoc]

theorem slice_all (l : List I) (hn : l.Nodup) (ha : ∀ i, i ∈ l)
    (k : Env) (M : Matrix Out W ℂ) :
    slice k (AddressedFaultSupport.eval (l.map (turn d c)) * M) =
      fourierLayer d c * slice k M := by
  rw [slice_turns _ _ _ hn]
  simp [partialLayer, ha, fourierLayer]

theorem eval_append (u v : Steps) :
    evalHistory (u ++ v) = evalHistory v * evalHistory u := by
  induction u with
  | nil => simp [evalHistory]
  | cons a u ih => simp only [List.cons_append, evalHistory, ih, Matrix.mul_assoc]

theorem fault_append (u v : Steps) :
    faultPorts (u ++ v) = faultPorts u ∪ faultPorts v := by
  induction u with
  | nil => simp [faultPorts]
  | cons a u ih => cases a <;> simp only [List.cons_append, faultPorts, ih, union_assoc]

variable {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}

/-- Exactly one position for each of the data rotations. The original
wait list, including any repeated waits, is left in the prefix. -/
def positions (w : List Site) := w ++ (univ.toList.map (site (p := p)))

def turned (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) (w : List Site) :=
  tailWithWaits C q order w ++ univ.toList.map (turn d c)

theorem interpret {ws : List (PrivateReports.Site I p)} (H : TailHistory C q order (positions ws)) :
    ∃ (u x y : Steps), H.steps = u ++ x ∧ Match d c univ.toList x y ∧
      (u ++ y).map Step.gate = turned d c C q order ws ∧
      faultPorts (u ++ y) = faultPorts H.steps ∧
      ∀ (k : Env) (M : Matrix Out W ℂ),
        slice k (evalHistory (u ++ y) * M) =
          fourierLayer d c * slice k (evalHistory H.steps * M) := by
  have hs : H.steps.map Step.gate =
      tailWithWaits C q order ws ++ univ.toList.map (fun i => waitGate (site (p := p) i)) := by
    rw [H.schedule_eq]
    simp only [tailWithWaits, positions, List.map_append, List.map_map,
      Function.comp_def, List.append_assoc]
  obtain ⟨u, x, hu, hg, hx⟩ := List.map_eq_append_iff.mp hs
  obtain ⟨y, hy⟩ := realize d c _ x hx
  refine ⟨u, x, y, hu, hy, ?_, ?_, ?_⟩
  · rw [List.map_append, hg, hy.schedule.2]
    rfl
  · rw [hu, fault_append, fault_append, hy.ports]
  · intro k M
    rw [hu, eval_append, eval_append, hy.eval (nodup_toList _), Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, slice_all _ _ _ (nodup_toList _) (by simp)]

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame
