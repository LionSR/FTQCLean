/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HistoryMatch
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFault

/-!
# Physical Fourier locations at the two native data boundaries

Reserve one final position per data wire in each private tail. At this
position the real gate is the weighted Fourier or its inverse. Its
ideal-relative replacement is an addressed single-site matrix on a
wait slot in the error analysis. This is a bijection on arbitrary
complete local Kraus replacements, with the same labels and ports.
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

def site (i : I) : PrivateReports.Site I p := (i, .inr 0)

def turn (i : I) : Gate Reg where
  ports := {site i}
  op := placeAt (site i) (d.factor (c i))
  unitary := placeAt_mem_unitaryGroup (d.factor_unitary (c i))
  supported := placeAt_mem_supportedOperators _ _

def compensate (i : I) (K : KrausFamily Out Out) : KrausFamily Out Out :=
  ⟨K.Index, fun a => (turn d c i).opᴴ * K.op a⟩

theorem compensate_tp (i : I) (K : KrausFamily Out Out) (h : K.IsTP) :
    (compensate d c i K).IsTP := by
  let U := (turn d c i).op
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (turn d c i).unitary
  change ∑ a, (Uᴴ * K.op a)ᴴ * (Uᴴ * K.op a) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
  exact h

theorem compensate_ports (i : I) (K : KrausFamily Out Out)
    (h : ∀ a, K.op a ∈ ManyBody.supportedOperators Reg {site i}) (a : K.Index) :
    (compensate d c i K).op a ∈ ManyBody.supportedOperators Reg (waitGate (site i)).ports :=
  mul_mem (star_mem (turn d c i).supported) (h a)

theorem compensate_exact (i : I) (K : KrausFamily Out Out) (a : K.Index) :
    (turn d c i).op * (compensate d c i K).op a = K.op a := by
  change (turn d c i).op * ((turn d c i).opᴴ * K.op a) = _
  have hu : (turn d c i).op * (turn d c i).opᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (turn d c i).unitary
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Joint interpretation of the same location in the proof and in the
physical schedule. Both the clean/faulty choice and the ports coincide. -/
inductive Match : List I → Steps → Steps → Prop
  | nil : Match [] [] []
  | ideal (i : I) {l : List I} {x y : Steps} (h : Match l x y) :
    Match (i :: l) (.ideal (waitGate (site i)) :: x) (.ideal (turn d c i) :: y)
  | marked (i : I) (E : Matrix Out Out ℂ)
      (hE : E ∈ ManyBody.supportedOperators Reg {site i}) {l : List I} {x y : Steps}
      (h : Match l x y) :
    Match (i :: l) (.replaced (waitGate (site i)) E hE :: x)
      (.replaced (turn d c i) ((turn d c i).op * E)
        (mul_mem (turn d c i).supported hE) :: y)

theorem realize (l : List I) (x : Steps)
    (h : x.map Step.gate = l.map (fun i => waitGate (site i))) :
    ∃ y, Match d c l x y := by
  induction l generalizing x with
  | nil =>
    have hx : x = [] := by simpa using h
    exact hx.symm ▸ ⟨_, .nil⟩
  | cons i l ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      obtain ⟨ha, hx⟩ := List.cons.inj h
      obtain ⟨y, hy⟩ := ih x hx
      cases a with
      | ideal g =>
        change g = _ at ha
        subst g
        exact ⟨_, .ideal i hy⟩
      | replaced g E hE =>
        change g = _ at ha
        subst g
        exact ⟨_, .marked i E hE hy⟩

variable {d c} {l : List I} {x y : List (Step (fun _ : PrivateReports.Site I p => ZMod p))}

theorem Match.schedule (h : Match d c l x y) :
    x.map Step.gate = l.map (fun i => waitGate (site (p := p) i)) ∧
      y.map Step.gate = l.map (turn d c) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | ideal _ _ ih | marked _ _ _ _ ih =>
    exact ⟨congrArg (List.cons _) ih.1, congrArg (List.cons _) ih.2⟩

theorem Match.ports (h : Match d c l x y) :
    faultPorts (X := Reg) y = faultPorts (X := Reg) x := by
  induction h with
  | nil => rfl
  | ideal _ _ ih => exact ih
  | marked i _ _ _ ih => exact congrArg ({site i} ∪ ·) ih

theorem Match.avoids (h : Match d c l x y) (i : I) (hi : i ∉ l) :
    Commute (evalHistory x) (turn d c i).op := by
  induction h with
  | nil => exact Commute.one_left _
  | ideal j _ ih =>
    simp only [evalHistory, Step.op, waitGate, Matrix.mul_one]
    exact ih (fun h => hi (List.mem_cons_of_mem _ h))
  | marked j E hE _ ih =>
    have hij : site (p := p) j ≠ site i := fun h =>
      hi (List.mem_cons.mpr (.inl (congrArg Prod.fst h).symm))
    exact (ih (fun h => hi (List.mem_cons_of_mem _ h))).mul_left
      (commute_of_mem_supportedOperators_of_disjoint hE (turn d c i).supported
        (Finset.disjoint_singleton.mpr hij))

theorem Match.eval (h : Match d c l x y) (hn : l.Nodup) :
    evalHistory y = AddressedFaultSupport.eval (l.map (turn d c)) * evalHistory x := by
  induction h with
  | nil => exact (Matrix.one_mul _).symm
  | ideal i h ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    simp only [evalHistory, Step.op, List.map_cons, AddressedFaultSupport.eval,
      waitGate, Matrix.mul_one, ih hl, Matrix.mul_assoc, (h.avoids i hi).eq]
  | marked i _ _ h ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    simp only [evalHistory, Step.op, List.map_cons, AddressedFaultSupport.eval, ih hl,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evalHistory _) (turn d c i).op, (h.avoids i hi).eq,
      Matrix.mul_assoc]

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame
