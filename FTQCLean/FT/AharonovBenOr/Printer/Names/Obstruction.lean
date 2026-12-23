/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.TheoremSeven
import Mathlib.Tactic.DeriveCountable

/-!
# A gate set with a visible real parameter

Closed bit machines have finite descriptions, whereas a finite universal gate set can show a real
parameter in one readout.
-/

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

/-!
## Finite descriptions of closed bit machines
-/

/-- The instructions actually evaluated after closing a bit machine.
A label is encoded by an address. All functions in one instruction have
finite domain and codomain. -/
inductive Instruction (n : ℕ)
  | push (k : Lane) (a : Bool → Bool) (s : Instruction n)
  | peek (k : Lane) (a : Bool → Option Bool → Bool) (s : Instruction n)
  | pop (k : Lane) (a : Bool → Option Bool → Bool) (s : Instruction n)
  | load (a : Bool → Bool) (s : Instruction n)
  | branch (a : Bool → Bool) (s t : Instruction n)
  | goto (a : Bool → Fin n)
  | halt
  deriving Countable

def pack (e : L → Fin n) : Statement L → Instruction n
  | .push k a s => .push k a (pack e s)
  | .peek k a s => .peek k a (pack e s)
  | .pop k a s => .pop k a (pack e s)
  | .load a s => .load a (pack e s)
  | .branch a s t => .branch a (pack e s) (pack e t)
  | .goto f => .goto (e ∘ f)
  | .halt => .halt

def Instruction.read : Instruction n → Statement (Fin n)
  | .push k a s => .push k a s.read
  | .peek k a s => .peek k a s.read
  | .pop k a s => .pop k a s.read
  | .load a s => .load a s.read
  | .branch a s t => .branch a s.read t.read
  | .goto f => .goto f
  | .halt => .halt

abbrev ProgramCode := Σ n : ℕ, Fin n × (Fin n → Instruction n)

theorem countable_programs : Countable ProgramCode := by infer_instance

def program (B : FinitePrecision.BitTime.Block) : ProgramCode :=
  let e := Fintype.equivFin (Option B.Lab)
  ⟨_, e (some B.entry), fun i => pack e (B.bundle.m (e.symm i))⟩

/-!
## Renumbering the control preserves the machine trace
-/

def renameState (e : L → Fin n) (s : State L) : State (Fin n) :=
  ⟨s.l.map e, s.var, s.stk⟩

theorem pack_step (e : L → Fin n) (p : Statement L) (x : Bool) (s : Store) :
    renameState e (TM2.stepAux p x s) = TM2.stepAux (pack e p).read x s := by
  induction p generalizing x s with
  | push k a p h | peek k a p h | pop k a p h | load a p h =>
    simp only [TM2.stepAux, pack, Instruction.read, h]
  | branch a p q h k =>
    cases ha : a x <;> simp only [TM2.stepAux, pack, Instruction.read, ha,
      Bool.cond_true, Bool.cond_false, h, k]
  | goto | halt => rfl

def relocate (e : L ≃ Fin n) (P : L → Statement L) (i : Fin n) :=
  (pack e (P (e.symm i))).read

theorem rename_step (e : L ≃ Fin n) (P : L → Statement L) (c : Option (State L)) :
    (c.bind (TM2.step P)).map (renameState e) =
      (c.map (renameState e)).bind (TM2.step (relocate e P)) := by
  rcases c with _ | ⟨_ | i, x, s⟩
  · rfl
  · rfl
  change some (renameState e (TM2.stepAux (P i) x s)) =
    some (TM2.stepAux (relocate e P (e i)) x s)
  rw [relocate, Equiv.symm_apply_apply, pack_step]

def renamed (e : L ≃ Fin n) {P : L → Statement L} {x y : State L}
    (h : EvalsTo (TM2.step P) x (some y)) :
    EvalsTo (TM2.step (relocate e P)) (renameState e x) (some (renameState e y)) := by
  have he : Function.Semiconj (Option.map (renameState e))
      (fun c : Option (State L) => c.bind (TM2.step P))
      (fun c : Option (State (Fin n)) => c.bind (TM2.step (relocate e P))) :=
    rename_step e P
  refine ⟨h.steps, ?_⟩
  exact ((he.iterate_right h.steps) (some x)).symm.trans
    (congrArg (Option.map (renameState e)) h.evals_in_steps)

/-!
## Every timed output is also the unique output of a countable code
-/

def ProgramCode.Output (C : ProgramCode) (x y : Bits) :=
  Nonempty (EvalsTo (TM2.step (fun i => (C.2.2 i).read))
    (atLabel C.2.1 (store x [] [] [])) (some ⟨none, false, store y [] [] []⟩))

theorem ProgramCode.Output.unique {C : ProgramCode} {x y z : Bits}
    (h : C.Output x y) (g : C.Output x z) : y = z := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := g
  have he := LevelReduction.CircuitCode.terminal_unique a b rfl rfl
  exact congrArg (fun s : State (Fin C.1) => s.stk Lane.main) he

theorem program_outputs (B : FinitePrecision.BitTime.Block) {x y : Bits}
    (h : Nonempty (TM2OutputsInTime B.bundle x (some y) n)) :
    (program B).Output x y := by
  have hi : initList B.bundle x = atLabel (some B.entry) (store x [] [] []) := by
    rw [← closed_stack]
    rfl
  have he : haltList B.bundle y =
      (⟨none, false, store y [] [] []⟩ : State (Option B.Lab)) := by
    rw [← closed_stack]
    rfl
  unfold TM2OutputsInTime at h
  rw [Option.map_some, hi, he] at h
  obtain ⟨w⟩ := h
  exact ⟨renamed (Fintype.equivFin (Option B.Lab)) w.toEvalsTo⟩

end

end FTQCLean.AharonovBenOr.GateNames

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

/-!
## A gate family with a real parameter visible in a single readout
-/

section

open LevelReduction

def bias (x : ℝ) := (1 + Real.exp x)⁻¹

theorem bias_injective : Function.Injective bias := by
  intro x y h
  exact Real.exp_injective (add_left_cancel (inv_injective h : 1 + Real.exp x = 1 + Real.exp y))

theorem bias_bounds (x : ℝ) : 0 ≤ bias x ∧ bias x ≤ 1 := by
  unfold bias
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem distinct : high ≠ low := CSSGates.triple.unpack.symm.injective.ne
  (by decide : CSSGates.top ≠ CSSGates.origin)

def seed : States → ℂ := Pi.single high 1

def coin (x : ℝ) : States → ℂ :=
  Pi.single high (Real.sqrt (1 - bias x) : ℂ) + Pi.single low (Real.sqrt (bias x) : ℂ)

theorem seed_unit : star seed ⬝ᵥ seed = 1 := by
  simp [seed]

theorem coin_unit (x : ℝ) : star (coin x) ⬝ᵥ coin x = 1 := by
  have he : Real.sqrt (bias x) * Real.sqrt (bias x) = bias x :=
    Real.mul_self_sqrt (bias_bounds x).1
  have hf : Real.sqrt (1 - bias x) * Real.sqrt (1 - bias x) = 1 - bias x :=
    Real.mul_self_sqrt (sub_nonneg.mpr (bias_bounds x).2)
  simp [coin, dotProduct_add, distinct, Ne.symm distinct, ← Complex.ofReal_mul, he, hf]

def rotation (x : ℝ) : Gates :=
  ⟨Column.correction (seed - coin x) (star (seed - coin x) ⬝ᵥ seed),
    Column.correction_unitary (Column.identity seed_unit (coin_unit x))⟩

theorem amplitude (x : ℝ) :
    (rotation x).val low high = (Real.sqrt (bias x) : ℂ) := by
  have h : (rotation x).val *ᵥ seed = coin x :=
    Column.correction_moves seed_unit (coin_unit x)
  simpa [seed, coin, distinct.symm] using congrFun h low

end

/-!
## A finite inverse-closed universal source exposes the parameter in one tick
-/

section

open LevelReduction PolynomialDensity

def withCoin (x : ℝ) : Target.SetUp CSSGates.bit :=
  ⟨false, wires, insert (rotation x) (insert (rotation x)⁻¹ CSSGates.presentation.letters)⟩

theorem withCoin_finite (x : ℝ) : (withCoin x).letters.Finite :=
  (CSSGates.presentation_finite.insert _).insert _

theorem withCoin_valid (x : ℝ) : (withCoin x).Valid := by
  have h := CSSGates.presentation_valid
  refine ⟨h.alphabet_size, h.fan_in, ?_, ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact .inr (.inl rfl)
    · exact .inl (inv_inv _)
    exact .inr (.inr (h.universal.inverse _ hg))
  apply h.universal.projective.mono
  change Subgroup.closure _ ≤ Subgroup.closure _
  apply Subgroup.closure_mono
  rintro g (hg | hg)
  · exact .inl (.inr (.inr hg))
  exact .inr hg

def toss (x : ℝ) : Net (Target.source (withCoin x)) Unit wires wires :=
  Net.gate (G := Target.source (withCoin x)) ()
    (some (⟨rotation x, Set.mem_insert _ _⟩ : (withCoin x).letters))

theorem toss_timed (x : ℝ) : (toss x).Timed := trivial

local instance emptyStart : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

theorem read_entry {A Q : Ports} (U : Act Q A A) (i j : Wire A Q) :
    SupportedChannel.born id ((KrausFamily.single U).map (Entrance.density i)) j =
    (U j i * star (U j i)).re := by
  rw [KrausFamily.map_single, Entrance.density_formula, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul]
  simp [SupportedChannel.born, SupportedChannel.mass, Finset.sum_filter, Matrix.mul_apply,
    loadWord]

theorem read_source {Q : Ports} (W : Target.SetUp Q) (U : W.letters)
    (i j : Wire W.arity Q) :
    Entrance.expected (Net.gate (G := Target.source W) () (some U)) i id j =
    (U.val.val j i * star (U.val.val j i)).re :=
  read_entry U.val.val i j

theorem toss_probability (x : ℝ) : Entrance.expected (toss x) high id low = bias x := by
  refine (read_entry (rotation x).val high low).trans ?_
  rw [amplitude]
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (bias_bounds x).1]

end

end

end FTQCLean.AharonovBenOr.GateNames

end
