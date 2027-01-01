/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.Reg

/-!
# Gadget tables of a stabilizer code from registers to registers (Definition 10.5)

A block of a code with `k` logical qubits encodes a register of `k` qubits. When the qubits of the
block are encoded again, their registers have to be blocks of the same kind: the level below
encodes registers of qubits as well. So a level of the concatenation takes registers with the
qubits `Λ`: one block consists of a copy of the code for every `l : Λ`, its physical registers are
the qubits with the same number in all the copies, and it encodes the register `Λ × Fin k`.

The copies form the stabilizer code `S.blockPower Λ`. A fault acts on whole registers, that is on
the qubits with the same number in all the copies at once. The code `S.blockPower Λ` corrects such
errors as `S` corrects errors of single qubits: the errors are counted in columns, and the distance
in columns is that of `S` (`StabCode.colDistGE_blockPower`). The gadgets are those of
`StabKit.frameTable` for the code `S.blockPower Λ`.

## Main definitions

* `StabKit.laneE`: the qubits of a block of the copies as qubits of registers.
* `StabKit.laneTable`: the gadget table from the registers `Λ × Fin k` to the registers `Λ`.

## Main statements

* `StabKit.laneTable_isFTF`, `laneTable_isFT`: it is fault tolerant (Gottesman, **Theorem 13.3** for
  the levels of a concatenation).
* `StabKit.laneTable_fragLocal`: a gadget prepares at most one magic state.
* `StabKit.laneTable_inTimeSteps`: the gadgets run in time steps with a wait location on every idle
  register (Definition 10.1).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.1.4, 12.4, 13.4, Definition 10.5, Theorem 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open KitMeas SteaneKit Kit

/-- **The qubits of a block of the copies `Λ` of a code as qubits of registers**: a register holds
the qubits with the same number in all the copies. -/
def laneE (Λ ι : Type) : LA (Λ × ι) Λ ≃ LA ι × Λ where
  toFun
    | .inl p => (.inl (p.1, p.2.2), p.2.1)
    | .inr (.inl p) => (.inr (.inl (p.1, p.2.2)), p.2.1)
    | .inr (.inr l) => (.inr (.inr ()), l)
  invFun
    | (.inl p, l) => .inl (p.1, (l, p.2))
    | (.inr (.inl p), l) => .inr (.inl (p.1, (l, p.2)))
    | (.inr (.inr _), l) => .inr (.inr l)
  left_inv v := by rcases v with v | v | v <;> rfl
  right_inv := by rintro ⟨v | v | v, l⟩ <;> rfl

/-- The registers of the qubits of a block of the copies. -/
theorem fst_laneE (Λ ι : Type) :
    (fun v => (laneE Λ ι v).1) = lcl Prod.snd fun _ => () := by
  funext v
  rcases v with v | v | v <;> rfl

/-- **The qubit of the wait locations of a register** of a block of the copies. -/
noncomputable def laneRep (Λ ι : Type) [Nonempty Λ] (c : LA ι) : LA (Λ × ι) Λ :=
  (laneE Λ ι).symm (c, Classical.arbitrary Λ)

/-- The register of the qubit of the wait locations of a register. -/
theorem lcl_laneRep (Λ ι : Type) [Nonempty Λ] (c : LA ι) :
    lcl Prod.snd (fun _ => ()) (laneRep Λ ι c) = c := by
  rw [← fst_laneE]
  exact congrArg Prod.fst ((laneE Λ ι).apply_symm_apply _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] [Nonempty Λ]

/-- **The data of the gadgets for the copies `Λ` of a stabilizer code**: logical operators, a basis
of generators, a table of corrections with errors in as few columns as possible and an encoded
`|0⟩`. -/
theorem exists_frame_lane {lam : Type} [Fintype lam] [Nonempty lam]
    (hk : Fintype.card lam = S.numLogical) :
    ∃ F : (S.blockPower Λ).Frame (Λ × lam) (Fin (S.blockPower Λ).rank),
      F.IsMinCol (Prod.snd : Λ × ι → ι) ∧ Nonempty F.toLogicalFrame.ZeroState ∧
        Nonempty (Λ × ι) := by
  classical
  obtain ⟨F₀, -, -, ⟨i₀⟩⟩ := exists_frame_of_card hk
  obtain ⟨gen, hgen⟩ := (S.blockPower Λ).exists_isBasis
  obtain ⟨F, -, -, hF⟩ := StabCode.exists_frame_col hgen (F₀.toLogicalFrame.blockPower Λ)
    (Prod.snd : Λ × ι → ι)
  exact ⟨F, hF, F.toLogicalFrame.nonempty_zeroState, ⟨(Classical.arbitrary Λ, i₀)⟩⟩

variable (Λ) in
/-- **The gadget table of a stabilizer code from registers to registers** (Gottesman,
Definition 10.5, Chapters 12 and 13), for registers with the qubits `Λ`: a block encodes the
register of the logical qubits of a copy of the code for every qubit of `Λ`. The gadgets run in time
steps, with a wait location on every idle register (Definition 10.1). -/
noncomputable def laneTable (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    Kit ((alph u fun _ => ()).reg (Λ × Fin S.numLogical)) ((alph u fun _ => ()).reg Λ) (LA ι)
      (Fin (2 * waitLen (2 * cL (Λ × ι) (Fin (S.blockPower Λ).rank) t)
        (Fintype.card (LA ι))) → F2)
      (LR (Fin (S.blockPower Λ).rank) (Λ × ι) (Λ × Fin S.numLogical) Λ) :=
  haveI : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)
  (frameTable (U := Λ) (Prod.snd : Λ × ι → ι) (fun _ => ()) h.choose h.choose_spec.2.1.some t
    h.choose_spec.2.2.some (Classical.arbitrary Λ) (laneRep Λ ι) u).regroup (laneE Λ ι)

/-- **The gadgets from registers to registers of a stabilizer code of distance at least `2 t + 1`
are fault tolerant** (Gottesman, Theorem 13.3, Definition 10.5), those of the magic states being
correct without faults. -/
theorem laneTable_isFTF (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    (laneTable Λ hk t u).IsFTF t fun σ => isInj σ.1 := by
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := frameTable_isFTFOn (U := Λ)
    (z₀ := (exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)).choose_spec.2.1.some)
    (i₀ := (exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)).choose_spec.2.2.some)
    (u₀ := Classical.arbitrary Λ) (u := u)
    (exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)).choose_spec.1
    (StabCode.colDistGE_blockPower hd) (lcl_laneRep Λ ι)
  rw [← fst_laneE] at h
  exact h.isFTF_regroup

/-- **Without the magic state the gadgets from registers to registers are fault tolerant**
(Gottesman, Theorem 13.3, Definition 10.5). -/
theorem laneTable_isFT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) {u : Prop}
    (hu : ¬u) : (laneTable Λ hk t u).IsFT t :=
  (laneTable_isFTF hk hd u).isFT _ fun σ => isInj_eq_false hu σ.1

/-- The magic state is prepared at most once in a gadget. -/
theorem laneTable_fragLocal (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (laneTable Λ hk t u).FragLocal (fun σ => isInj σ.1) fun σ => isInj σ.1 :=
  (frameTable_fragLocal _ _ _ _ _ _ _ _ _).regroup _

/-- **The gadgets run in time steps with every register in a location** (Gottesman,
Definition 10.1). -/
theorem laneTable_inTimeSteps (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (laneTable Λ hk t u).InTimeSteps id := by
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)
  have h1 := frameTable_inTimeSteps (U := Λ) (F := h.choose) (z₀ := h.choose_spec.2.1.some)
    (t := t) (i₀ := h.choose_spec.2.2.some) (u₀ := Classical.arbitrary Λ) (u := u)
    (lcl_laneRep Λ ι)
  rw [← fst_laneE] at h1
  exact h1.regroup (laneE Λ ι)

/-- The size of the extended rectangles of the table. -/
theorem recSize_laneTable_le (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    (laneTable Λ hk t u).recSize t ≤
      6 * waitLen (2 * cL (Λ × ι) (Fin (S.blockPower Λ).rank) t) (Fintype.card (LA ι)) :=
  have : Nonempty (Fin S.numLogical) := ⟨⟨0, hk⟩⟩
  have h := exists_frame_lane (Λ := Λ) (S := S) (Fintype.card_fin _)
  recSize_frameTable_le (U := Λ) (Prod.snd : Λ × ι → ι) (fun _ => ()) h.choose
    h.choose_spec.2.1.some t h.choose_spec.2.2.some (Classical.arbitrary Λ) (laneRep Λ ι) u

end StabKit

end HilbertMB
