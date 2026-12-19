/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCSkel.FT.Generic.KitUnivFrag

/-!
# The injection gadget of the Steane kit

The gadget of the injection of a magic state is the encoder `MemEC.injOp` of the injected
state on the data qubits. It is not fault tolerant; without faults it prepares the encoded
magic state. Its only location of fragile shape is the injection of the physical magic state.

## Main statements

* `SteaneKit.steane_inj`: the injection gadget is correct without faults.
* `SteaneKit.isInj_ec`, `isInj_gsh`, `card_isInj_gsh`: the fragile shapes in the gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3, 13.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

/-- The fragile shapes: the injections. -/
def isInj : SSh u → Bool
  | .inj _ => true
  | _ => false

-- SKEL unit=g14.ks_inj size=L route=without faults every location is ideal (IdealCM with
--   RegLocal: the instrument of the location times an environment operator), so the operator of
--   a path is the product of the instruments of injOp, the encoder of |A⟩ applied to
--   |0…A…0⟩ after discarding the data qubits (main: MemEC.injOp and the zero-fault computation
--   of the injection rectangle, FTQCLean/FT/ExRec/HilbertMemoryInjRect.lean, whose algebra on
--   the seven data qubits is reused through the slices); the discarding is treated as in
--   steane_prep (GadIdeal directly, the hidden outcome x of |A⟩⟨x|)
/-- **The injection gadget is correct without faults** (Gottesman, Section 13.3). -/
theorem steane_inj (h : u) (p : (alphabet u).P (SSh.inj h : SSh u)) :
    (steaneKit u).GadFT0 1 (SSh.inj h : SSh u) p := by
  sorry

/-- The shape of a location that is not an injection is not an injection. -/
theorem isInj_shOf {α R : Type} (a : QOp α R) (h : InjOK u a) (ha : NotInj a) :
    isInj (shOf a h) = false := by
  cases a with
  | inj q => exact absurd rfl (ha q)
  | _ => rfl

/-- A location placed with one slot of memory per qubit is an injection only if the location
is. -/
theorem notInj_slotOp {α R V : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)
    (a : QOp α R) (h : NotInj a) : NotInj (slotOp ι rd a) := by
  intro x e
  cases a with
  | inj a => exact h a rfl
  | _ => cases e

/-- The EC gadget has no injection. -/
theorem isInj_ec (i : Fin ((steaneKit u).ne + 2)) : isInj ((steaneKit u).ec.sh i) = false :=
  isInj_shOf _ _ (notInj_slotOp _ _ _ (notInj_ecOp i.val))

/-- A location of the gadget of a measurement is not an injection. -/
theorem notInj_measG {P : Type} (x : Bool) (i : ℕ) : NotInj (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine notInj_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> intro _ e <;> cases e
  · exact notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_vOp _))
  · intro _ e
    cases e

/-- The gadgets of the shapes other than the injection have no injection. -/
theorem isInj_gsh (σ : SSh u) (hσ : isInj σ = false) (i : Fin ((steaneKit u).ng σ + 2)) :
    isInj ((steaneKit u).gsh σ i) = false := by
  refine isInj_shOf _ _ ?_
  cases σ with
  | prep => exact notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_vOp _))
  | measZ => exact notInj_measG false _
  | measX => exact notInj_measG true _
  | inj _ => exact absurd hσ (by simp [isInj])
  | _ => intro _ e; cases e

/-- The locations of the encoder of an injected state other than the location `1` are not
injections. -/
theorem notInj_injOp {R : Type} {t : ℕ} (ht : t ≠ 1) : NotInj (injOp t : QOp (Fin 7) R) := by
  unfold injOp
  split
  all_goals first
    | exact notInj_encOp _
    | exact absurd rfl ht
    | (intro _ e; cases e)

/-- The gadget of a shape has at most one injection. -/
theorem card_isInj_gsh (σ : SSh u) :
    #{i : Fin ((steaneKit u).ng σ + 2) | isInj ((steaneKit u).gsh σ i) = true} ≤ 1 := by
  cases hσ : isInj σ
  · simp [isInj_gsh σ hσ]
  · refine Finset.card_le_one.2 fun i hi j hj => Fin.ext ?_
    cases σ with
    | inj h =>
      have key : ∀ k : Fin ((steaneKit u).ng (.inj h) + 2),
          isInj ((steaneKit u).gsh (.inj h) k) = true → k.val = 1 := fun k hk => by
        by_contra hne
        have h2 : isInj ((steaneKit u).gsh (.inj h) k) = false :=
          isInj_shOf _ _ (notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_injOp hne)))
        rw [h2] at hk
        cases hk
      rw [key i (mem_filter.1 hi).2, key j (mem_filter.1 hj).2]
    | _ => simp [isInj] at hσ

end SteaneKit

end HilbertMB
