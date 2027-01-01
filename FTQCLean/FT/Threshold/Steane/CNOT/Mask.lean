/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Rectangle

/-!
# Fixed physical records at a partially truncated CNOT

Each trailing bank either carries its actual three-round record or is delegated.
A delegated bank supplies the identity and has no local EC fault address.
Complementary banks compose to exactly one occurrence of each physical EC.
-/

open Matrix Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address Circuit)
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open QuantumCircuit (KrausGate)

namespace Steane713.Syndrome.CNOT

theorem blocks_comp (A B C D : EndBlock) :
    (blocks A B).comp (blocks C D) = blocks (A.comp C) (B.comp D) := by
  apply product_ext
  intro x y
  simp

theorem blocks_id : blocks .id .id = (LinearMap.id : EndPair) := by
  apply product_ext
  intro x y
  simp

structure Suffix where
  control : Option Transcript
  target : Option Transcript

namespace Suffix

def record (s : Suffix) (target : Bool) := if target then s.target else s.control

noncomputable def bank : Option Transcript → Circuit → EndBlock
  | none, _ => LinearMap.id
  | some r, c => r.branch c

noncomputable def run (s : Suffix) (c t : Circuit) : EndPair :=
  blocks (bank s.control c) (bank s.target t)

/-- Only retained banks have records in the branch. -/
def select (keep : Bool → Bool) (s : Boundary) : Suffix :=
  ⟨if keep false then some s.control else none, if keep true then some s.target else none⟩

theorem reassemble (keep : Bool → Bool) (s : Boundary) (c t : Circuit) :
    ((select (fun b => !(keep b)) s).run c t).comp ((select keep s).run c t) = s.run c t := by
  rw [run, run, blocks_comp]
  cases h : keep false <;> cases k : keep true <;> simp [select, h, k, bank, Boundary.run]

def accepts (s : Suffix) : Site → Prop
  | .inr (.inr (b, _)) => (s.record b).isSome = true
  | _ => True

def allowed (s : Suffix) : Path → Prop
  | .ideal => True
  | .fault l _ => s.accepts l

abbrev AllowedPath (s : Suffix) := {p : Path // s.allowed p}

end Suffix

/-- Physical path of one bank inside the output boundary. -/
def Path.output (p : Path) (target : Bool) : Circuit :=
  match p with
  | .fault (.inr (.inr (b, a))) F =>
    if b = target then .fault a.1 a.2.1 a.2.2 F else .ideal
  | _ => .ideal

theorem Path.ideal_output (t : Bool) : Path.ideal.output t = .ideal := rfl

theorem Path.inl_output (b : Bool) (a : Address) (F : Site.Error (.inl (b, a))) (t : Bool) :
    (Path.fault (.inl (b, a)) F).output t = .ideal := rfl

theorem Path.mid_output (i : Wire) (F : Site.Error (.inr (.inl i))) (t : Bool) :
    (Path.fault (.inr (.inl i)) F).output t = .ideal := rfl

theorem Path.trailing_eq (p : Path) (s : Boundary) :
    p.trailing s = s.run (p.output false) (p.output true) := by
  cases p with
  | ideal => rfl
  | fault l F =>
    rcases l with ⟨b, a⟩ | i | ⟨b, a⟩
    · rfl
    · rfl
    · cases b <;> rfl

namespace Suffix

noncomputable def branch (s : Suffix) (r : Boundary) (p : s.AllowedPath) : EndPair :=
  (s.run (p.val.output false) (p.val.output true)).comp
    (p.val.gate.matrix.mulVecLin.comp (p.val.leading r))

theorem kraus (s : Suffix) (r : Boundary) (p : s.AllowedPath)
    (j : p.val.gate.circuit.Index) (d : State) :
    s.branch r p d = s.run (p.val.output false) (p.val.output true)
      (reindex (p.val.gate.circuit.kraus KrausGate.ev j) *ᵥ p.val.leading r d) := by
  rw [p.val.gate.kraus_eq]
  rfl

/-- If a retained bank runs ideally, every slice on that output bank is encoded,
even when the input is arbitrary and the other bank is entangled or carries a fault. -/
theorem retained_code (s : Suffix) (r : Boundary) (p : s.AllowedPath) (b : Bool)
    (t : Transcript) (recorded : s.record b = some t) (clean : p.val.output b = .ideal)
    (d : State) (w : Word) :
    (fun x => s.branch r p d (if b then pack w x else pack x w)) ∈ code.codeSpace := by
  let v := p.val.gate.matrix *ᵥ p.val.leading r d
  cases b
  · change s.control = some t at recorded
    change (fun x => blocks (bank s.control (p.val.output false))
      (bank s.target (p.val.output true)) v (pack x w)) ∈ code.codeSpace
    rw [recorded, clean]
    exact t.ideal_code (fun u => bank s.target (p.val.output true) (fun y => v (pack u y)) w)
  · change s.target = some t at recorded
    let A := bank s.control (p.val.output false)
    change (fun x => blocks A (bank s.target (p.val.output true)) v (pack w x)) ∈ code.codeSpace
    rw [recorded, clean]
    have commute : blocks A (t.branch .ideal) =
        (blocks LinearMap.id (t.branch .ideal)).comp (blocks A LinearMap.id) := by
      simp [blocks_comp]
    change (fun x => blocks A (t.branch .ideal) v (pack w x)) ∈ code.codeSpace
    rw [commute]
    exact t.ideal_code (fun y => blocks A LinearMap.id v (pack w y))

/-- Reinsert only the delegated physical EC branches. This equality is on all
physical inputs and their unnormalized amplitudes. -/
theorem complete (keep : Bool → Bool) (s r : Boundary) (p : (select keep s).AllowedPath) :
    ((select (fun b => !(keep b)) s).run (p.val.output false) (p.val.output true)).comp
      ((select keep s).branch r p) = p.val.branch r s := by
  rw [branch, ← LinearMap.comp_assoc, reassemble, Path.branch, Path.trailing_eq]

end Suffix

end Steane713.Syndrome.CNOT
