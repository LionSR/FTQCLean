/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Gadgets
import FTQCLean.FT.Tower.CompileWellFormed

/-!
# Well-formedness of the gadgets of the Steane code

The gadgets of the Steane code (`FTQCLean.Tower.Steane.steane`) are well formed in
the sense of `FTQCLean.Tower.Gadgets.IsWellFormed` (Gottesman, Definition 10.1): every ancilla
is prepared first and not used after it is measured, the data qubits of a preparation are
prepared first, and no other gate fragment, nor error correction, prepares or measures a data
qubit it should not. Every condition is a finite check on the instruction lists, evaluated by
the kernel.

## Main statements

* `FTQCLean.Tower.Steane.steane_isWellFormed`: the gadgets are well formed.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

theorem steane_gate_anc (k : Kind) (a : Fin 14) : (gateFrag k).QubitWF (.inr a) := by
  revert a
  unfold Frag.QubitWF Kind.MayPrecede
  cases k <;> decide +kernel

theorem steane_ec_anc (e : Fin 35) : ecFrag.QubitWF (.inr e) := by
  revert e
  unfold Frag.QubitWF Kind.MayPrecede
  decide +kernel

theorem steane_gate_data (k : Kind) (x : Fin k.arity × Fin 7) :
    (gateFrag k).order.Pairwise fun l l' => .inl x ∈ ((gateFrag k).op l).support →
      .inl x ∈ ((gateFrag k).op l').support →
        Kind.MayPrecede ((gateFrag k).op l).kind ((gateFrag k).op l').kind := by
  revert x
  unfold Kind.MayPrecede
  cases k <;> decide +kernel

theorem steane_gate_prep (k : Kind) (hk : k.IsPrep) (x : Fin k.arity × Fin 7) : ∃ l,
    (gateFrag k).order.find? (fun l => .inl x ∈ ((gateFrag k).op l).support) = some l ∧
      ((gateFrag k).op l).kind.IsPrep := by
  revert hk x
  cases k <;> decide +kernel

theorem steane_gate_not_prep (k : Kind) (hk : ¬k.IsPrep) (l : (gateFrag k).Loc)
    (x : Fin k.arity × Fin 7) :
    .inl x ∈ ((gateFrag k).op l).support → ¬((gateFrag k).op l).kind.IsPrep := by
  revert hk l x
  cases k <;> decide +kernel

theorem steane_gate_not_meas (k : Kind) (hk : ¬k.IsMeas) (l : (gateFrag k).Loc)
    (x : Fin k.arity × Fin 7) :
    .inl x ∈ ((gateFrag k).op l).support → ¬((gateFrag k).op l).kind.IsMeas := by
  revert hk l x
  cases k <;> decide +kernel

theorem steane_ec_data (l : ecFrag.Loc) (b : Fin 7) :
    .inl b ∈ (ecFrag.op l).support → ¬(ecFrag.op l).kind.IsPrep ∧ ¬(ecFrag.op l).kind.IsMeas := by
  revert l b
  decide +kernel

/-- **The gadgets of the Steane code are well formed.** -/
theorem steane_isWellFormed : steane.IsWellFormed where
  gate_anc := steane_gate_anc
  ec_anc := steane_ec_anc
  gate_data := steane_gate_data
  gate_prep := steane_gate_prep
  gate_not_prep := steane_gate_not_prep
  gate_not_meas := steane_gate_not_meas
  ec_data := steane_ec_data

end FTQCLean.Tower.Steane
