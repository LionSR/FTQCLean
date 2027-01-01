/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.PostPrep
import FTQCLean.FT.Tower.Gadgets.Locality
import FTQCLean.FT.Tower.Certificates.Tracking

/-!
# Steane error correction with verified ancillas for the `[[17, 1, 5]]` color code

The error-correction fragment of the `[[17, 1, 5]]` gadgets: Steane error correction (Gottesman,
Section 12.3.1, phase correction first as in Table 12.1) whose ancillas are the verified
preparations `D5.zeroFrag` (`|0̄⟩`) and `D5.plusFrag` (`|+̄⟩`) of
`FTQCLean.FT.Tower.Codes.D5.PostPrep` (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7). The fragment acts on the data block `Fin 17` and `136` ancillas:

* the preparation of `|0̄⟩` on the ancillas `0`–`67` (its output block on `0`–`16`,
  `D5.zEmb`), then the preparation of `|+̄⟩` on the ancillas `68`–`135` (its output block on
  `68`–`84`, `D5.pEmb`);
* then, column by column (`D5.colE`: the data qubit `i`, the qubit `i` of the `|0̄⟩` block and
  the qubit `i` of the `|+̄⟩` block), a `CNOT` from the `|0̄⟩` ancilla to the data, an `X`
  measurement of that ancilla, a `CNOT` from the data to the `|+̄⟩` ancilla and a `Z` measurement
  of that ancilla (`D5.tOp`).

The locations are those of the two preparations and the `68` locations `(i, k)` of the columns
(`D5.ELoc`, `680` in all). The rule `D5.ruleEC` reads the syndromes of the two strings of
outcomes and corrects by the coset-leader decoder `D5.synDec` (`X` measurement: the `Z`
correction; `Z` measurement: the `X` correction); the tracked frame is `D5.ecTrack`. The
selected locations are the locations of the two verified preparations (`D5.ecSel`), and a
branch is accepted when both preparations pass their verification (`D5.ecAcc`, with the
acceptance rule `D5.accRule` of the preparations).

* `D5.ecFrag`, `D5.ruleEC`, `D5.ecTrack`, `D5.ecSel`, `D5.ecAcc`;
* `D5.ecAcc_zero`: the fault-free ancillas are accepted;
* `D5.three_le_card_ecSel`: at least three selected locations.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.3.1
(Table 12.1), Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7.
-/

open Finset PauliFrame Matrix

namespace FTQCLean.Tower.D5

open Reflect

/-! ### Qubits -/

/-- The qubits of error correction: the data block and `136` ancillas. -/
abbrev EQ : Type := Fin 17 ⊕ Fin 136

/-- The qubits of the preparation of `|0̄⟩` inside error correction: the ancillas `0`–`67`, the
output block first. -/
def zEmb : (Fin 1 × Fin 17 ⊕ Fin 51) ↪ EQ where
  toFun q := match q with
    | .inl p => .inr ⟨p.2.val, by have := p.2.isLt; omega⟩
    | .inr a => .inr ⟨17 + a.val, by have := a.isLt; omega⟩
  inj' := by
    rintro (⟨i, b⟩ | a) (⟨j, c⟩ | d) h <;> simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    · rw [Subsingleton.elim i j, Fin.ext h]
    · have := b.isLt; omega
    · have := c.isLt; omega
    · rw [Fin.ext (by omega : a.val = d.val)]

/-- The qubits of the preparation of `|+̄⟩` inside error correction: the ancillas `68`–`135`, the
output block first. -/
def pEmb : (Fin 1 × Fin 17 ⊕ Fin 51) ↪ EQ where
  toFun q := match q with
    | .inl p => .inr ⟨68 + p.2.val, by have := p.2.isLt; omega⟩
    | .inr a => .inr ⟨85 + a.val, by have := a.isLt; omega⟩
  inj' := by
    rintro (⟨i, b⟩ | a) (⟨j, c⟩ | d) h <;> simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    · rw [Subsingleton.elim i j, Fin.ext (by omega : b.val = c.val)]
    · have := b.isLt; omega
    · have := c.isLt; omega
    · rw [Fin.ext (by omega : a.val = d.val)]

/-- The column `i` of Steane error correction: the data qubit `i`, the qubit `i` of the
`|0̄⟩` ancilla and the qubit `i` of the `|+̄⟩` ancilla. -/
def colE (i : Fin 17) : Fin 3 ↪ EQ where
  toFun := ![.inl i, .inr ⟨i.val, by omega⟩, .inr ⟨68 + i.val, by omega⟩]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢

@[simp] theorem zEmb_inl (p : Fin 1 × Fin 17) :
    zEmb (.inl p) = .inr ⟨p.2.val, by have := p.2.isLt; omega⟩ := rfl

@[simp] theorem zEmb_inr (a : Fin 51) : zEmb (.inr a) = .inr ⟨17 + a.val, by omega⟩ := rfl

@[simp] theorem pEmb_inl (p : Fin 1 × Fin 17) :
    pEmb (.inl p) = .inr ⟨68 + p.2.val, by have := p.2.isLt; omega⟩ := rfl

@[simp] theorem pEmb_inr (a : Fin 51) : pEmb (.inr a) = .inr ⟨85 + a.val, by omega⟩ := rfl

/-- The qubits of the column `i`: the data qubit `i` and the qubits `i` of the two ancillas. -/
theorem colE_apply (i : Fin 17) (a : Fin 3) :
    colE i a = ![.inl i, .inr ⟨i.val, by omega⟩, .inr ⟨68 + i.val, by omega⟩] a := rfl

/-- The second qubit of a column is a qubit of the `|0̄⟩` ancilla. -/
theorem colE_one (i : Fin 17) : colE i 1 = zEmb (.inl (0, i)) := rfl

/-- The third qubit of a column is a qubit of the `|+̄⟩` ancilla. -/
theorem colE_two (i : Fin 17) : colE i 2 = pEmb (.inl (0, i)) := rfl

/-- The first qubit of a column is a data qubit. -/
theorem colE_zero (i : Fin 17) : colE i 0 = .inl i := rfl

/-- The qubits of the two preparations are disjoint. -/
theorem zEmb_ne_pEmb (a b : Fin 1 × Fin 17 ⊕ Fin 51) : zEmb a ≠ pEmb b := by
  rcases a with ⟨_, a⟩ | a <;> rcases b with ⟨_, b⟩ | b <;> simp [Fin.ext_iff] <;> omega

/-- The data qubits are not qubits of the preparation of `|0̄⟩`. -/
theorem inl_ne_zEmb (i : Fin 17) (a : Fin 1 × Fin 17 ⊕ Fin 51) : (.inl i : EQ) ≠ zEmb a := by
  rcases a with _ | _ <;> simp

/-- The data qubits are not qubits of the preparation of `|+̄⟩`. -/
theorem inl_ne_pEmb (i : Fin 17) (a : Fin 1 × Fin 17 ⊕ Fin 51) : (.inl i : EQ) ≠ pEmb a := by
  rcases a with _ | _ <;> simp

/-- Distinct columns act on disjoint qubits. -/
theorem colE_ne_colE {i j : Fin 17} (h : i ≠ j) (a b : Fin 3) : colE i a ≠ colE j b := by
  intro e
  have h' : i.val ≠ j.val := Fin.val_ne_of_ne h
  fin_cases a <;> fin_cases b <;> simp [colE_apply, Fin.ext_iff] at e <;> omega

/-! ### The columns -/

/-- The operations of one column of Steane error correction, on the qubits `0` (data), `1`
(the `|0̄⟩` ancilla) and `2` (the `|+̄⟩` ancilla): `CNOT 1 → 0`, `X` measurement of `1`,
`CNOT 0 → 2`, `Z` measurement of `2` (Gottesman, Section 12.3.1, Table 12.1). -/
def tOp : Fin 4 → Op (Fin 3) :=
  ![⟨.cnot, (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 3)⟩, ⟨.measX, (⟨![1], by decide⟩ : Fin 1 ↪ Fin 3)⟩,
    ⟨.cnot, (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)⟩, ⟨.measZ, (⟨![2], by decide⟩ : Fin 1 ↪ Fin 3)⟩]

/-! ### The fragment -/

/-- The locations of error correction: those of the two verified preparations and the
locations `(i, k)` of the columns. -/
abbrev ELoc : Type := zeroFrag.Loc ⊕ plusFrag.Loc ⊕ (Fin 17 × Fin 4)

/-- The location `k` of the column `i`. -/
abbrev tl (i : Fin 17) (k : Fin 4) : ELoc := .inr (.inr (i, k))

/-- The operation at a location of error correction. -/
def ecOp : ELoc → Op EQ
  | .inl y => (zeroFrag.op y).map zEmb
  | .inr (.inl y) => (plusFrag.op y).map pEmb
  | .inr (.inr (i, k)) => (tOp k).map (colE i)

/-- The locations of the column `i`, in time order. -/
def chunk (i : Fin 17) : List ELoc := (List.finRange 4).map (tl i)

/-- The locations of the two preparations, in time order. -/
def prepOrder : List ELoc := zeroFrag.order.map .inl ++ plusFrag.order.map (.inr ∘ .inl)

/-- The locations of the columns, column after column. -/
def tailOrder : List ELoc := (List.finRange 17).flatMap chunk

/-- The locations of the two preparations are listed once each. -/
theorem nodup_prepOrder : prepOrder.Nodup := by
  refine List.nodup_append.2 ⟨zeroFrag.nodup.map Sum.inl_injective,
    plusFrag.nodup.map (Sum.inr_injective.comp Sum.inl_injective), ?_⟩
  intro a ha b hb e
  simp only [List.mem_map, Function.comp_apply] at ha hb
  obtain ⟨y, -, rfl⟩ := ha
  obtain ⟨z, -, rfl⟩ := hb
  cases e

/-- The locations of the columns are listed once each. -/
theorem nodup_tailOrder : tailOrder.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange 4).map fun _ _ h => by
    simpa [tl] using h, ?_⟩
  refine (List.nodup_finRange 17).imp fun {i j} hij => ?_
  rw [Function.onFun, List.disjoint_left]
  intro a ha hb
  simp only [chunk, List.mem_map, List.mem_finRange, true_and] at ha hb
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨k', e⟩ := hb
  simp only [tl, Sum.inr.injEq, Prod.mk.injEq] at e
  exact hij e.1.symm

/-- **The error-correction fragment of `[[17, 1, 5]]`** (Gottesman, Sections 12.3.1 and 13.1):
the two verified preparations, then Steane error correction column by column. -/
abbrev ecFrag : Frag EQ where
  Loc := ELoc
  op := ecOp
  order := prepOrder ++ tailOrder
  nodup := by
    refine List.nodup_append.2 ⟨nodup_prepOrder, nodup_tailOrder, ?_⟩
    intro a ha b hb e
    subst e
    simp only [prepOrder, List.mem_append, List.mem_map, Function.comp_apply] at ha
    simp only [tailOrder, chunk, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨i, -, k, -, rfl⟩ := hb
    rcases ha with ⟨y, -, e⟩ | ⟨y, -, e⟩ <;> cases e
  mem_order := by
    rintro (y | y | ⟨i, k⟩)
    · simp [prepOrder, zeroFrag.mem_order y]
    · simp [prepOrder, plusFrag.mem_order y]
    · simp only [prepOrder, tailOrder, chunk, List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inr ⟨i, List.mem_finRange _, k, List.mem_finRange _, rfl⟩

/-- The operations of the fragment. -/
theorem ecFrag_op (l : ELoc) : ecFrag.op l = ecOp l := rfl

/-! ### The rule -/

/-- The string of outcomes of the `X` measurements of the `|0̄⟩` ancilla (the phase record of
Gottesman, Table 12.1). -/
def strX (ρ : ELoc → F2) : Fin 17 → F2 := fun i => ρ (tl i 1)

/-- The string of outcomes of the `Z` measurements of the `|+̄⟩` ancilla (the bit-flip record of
Gottesman, Table 12.1). -/
def strZ (ρ : ELoc → F2) : Fin 17 → F2 := fun i => ρ (tl i 3)

/-- The syndromes of the two strings of outcomes, under the face matrix `H`. -/
def synEC : (ELoc → F2) →+ (Fin 8 → F2) × (Fin 8 → F2) where
  toFun ρ := (H *ᵥ strX ρ, H *ᵥ strZ ρ)
  map_zero' := by
    simp only [Prod.mk_eq_zero]
    exact ⟨mulVec_zero _, mulVec_zero _⟩
  map_add' ρ ρ' := by
    simp only [Prod.mk_add_mk, ← mulVec_add]
    rfl

/-- The decoder `D5.synDec` corrects nothing on the trivial syndrome. -/
theorem synDec_zero : synDec 0 = 0 := by
  funext i
  revert i
  decide

/-- **The rule of Steane error correction** (Gottesman, Section 12.3.1, eq. (12.40)): no
additive part; the syndrome of the `X` string gives the `Z` correction and the syndrome of the
`Z` string the `X` correction, both by the coset-leader decoder `synDec`. -/
def ruleEC : SynRule (ELoc → F2) ((Fin 8 → F2) × (Fin 8 → F2)) (Symp (Fin 17) F2) where
  lin := 0
  syn := synEC
  corr σ := Symp.mk (synDec σ.2) (synDec σ.1)
  corr_zero := by
    funext q
    rcases q with i | i <;> simp [synDec_zero]

/-- The correction of the rule: the decoded syndromes of the two strings of outcomes
(Gottesman, eq. (12.40)). -/
theorem ruleEC_eval (ρ : ELoc → F2) :
    ruleEC.eval ρ = Symp.mk (synDec (H *ᵥ strZ ρ)) (synDec (H *ᵥ strX ρ)) := by
  simp only [SynRule.eval, ruleEC, AddMonoidHom.zero_apply, zero_add]
  rfl

/-- **The tracked frame of error correction**: the propagated frame plus the rule `ruleEC`
read on the record plus the flip of the propagated frame (the form of `CSS.ChecksCoreW`). -/
def ecTrack (f : Symp (Fin 17) F2) (r : ecFrag.Loc → F2) : Symp (Fin 17) F2 :=
  restrictInl (ecFrag.outFrame (extendInl f) 0) + ruleEC.eval (r + ecFrag.flipIn (extendInl f) 0)

/-- On the error-free input the tracked frame is the correction of the rule. -/
theorem ecTrack_zero (r : ecFrag.Loc → F2) : ecTrack 0 r = ruleEC.eval r := by
  simp [ecTrack]

/-! ### Selection and acceptance -/

/-- The locations of the verified preparations. -/
def isPrepLoc : ELoc → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr _) => false

/-- **The selected locations of error correction**: those of the two verified ancilla
preparations (Gottesman, Section 13.1 and Section 14.5.2). -/
def ecSel (l : ecFrag.Loc) : Prop := isPrepLoc l = true

/-- Whether a location is selected is decidable. -/
instance : DecidablePred ecSel := fun l => inferInstanceAs (Decidable (isPrepLoc l = true))

/-- The faults of the preparation of `|0̄⟩`, read from the faults at the selected locations. -/
def selZ (g : {e // ecSel e} → Symp EQ F2) (y : zeroFrag.Loc) : Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2 :=
  Symp.comap zEmb (g ⟨.inl y, rfl⟩)

/-- The faults of the preparation of `|+̄⟩`, read from the faults at the selected locations. -/
def selP (g : {e // ecSel e} → Symp EQ F2) (y : plusFrag.Loc) : Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2 :=
  Symp.comap pEmb (g ⟨.inr (.inl y), rfl⟩)

/-- **The acceptance rule of the verified ancillas of error correction** (Gottesman,
Section 13.1): both preparations pass their verification (`accRule`), on the record flip of
the faults at their locations. -/
def ecAcc (g : {e // ecSel e} → Symp EQ F2) : Bool :=
  accRule zeroDets (zeroFrag.flipIn 0 (selZ g)) && accRule plusDets (plusFrag.flipIn 0 (selP g))

/-- **The fault-free ancillas are accepted** (Gottesman, Section 14.5.2). -/
theorem ecAcc_zero : ecAcc 0 = true := by
  have hz : selZ 0 = 0 := by funext y; simp [selZ]
  have hp : selP 0 = 0 := by funext y; simp [selP]
  simp only [ecAcc, hz, hp, Frag.flipIn_zero_zero]
  change (accRule zeroDets (0 : Fin zeroOps.length → F2) &&
    accRule plusDets (0 : Fin plusOps.length → F2)) = true
  rw [accRule_zero, accRule_zero]
  rfl

/-- **Error correction has at least three selected locations** (the hypothesis `hsizeE` of
`D5.levelReducesE`): the `306` locations of the preparation of `|0̄⟩` are selected. -/
theorem three_le_card_ecSel : 2 + 1 ≤ Fintype.card {e // ecSel e} := by
  have h : zeroOps.length = 306 := by decide +kernel
  have hc : Fintype.card zeroFrag.Loc = 306 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Fin zeroOps.length) = 306
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, h]
  refine le_trans (by omega : 2 + 1 ≤ Fintype.card zeroFrag.Loc)
    (Fintype.card_le_of_injective (fun y => (⟨.inl y, rfl⟩ : {e // ecSel e})) ?_)
  intro y y' e
  exact Sum.inl_injective (congrArg Subtype.val e)

end FTQCLean.Tower.D5
