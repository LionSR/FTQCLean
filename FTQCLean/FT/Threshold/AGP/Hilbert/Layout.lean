/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCand
import FTQCLean.FT.Threshold.CSSCircuit.SelectTrunc
import FTQCLean.FT.Threshold.AGP.Attempts.DropPlaceholders
import FTQCLean.FT.ExRec.Hilbert.Memory.Pad
import FTQCLean.FT.ExRec.Hilbert.PerBlock

/-!
# The blocks of the levels of the AGP tower

The levels of the tower of simulations of a CSS circuit (`AGP.Compile.towerSel`) are circuits
with classical control on their own qubits (`CSSTower.SelectCircuit.routedCM`). To compare the
level `k + 1` with the level `k` as a compiled level (Definition 10.6), the qubits of both levels
are placed in one system per block: the systems `Blk C (k + 1)` of the level `k + 1` are the
systems `Blk C k` of the level `k`, each with further systems `Wk C k = Fin 7 ⊕ Q_{k+1}`
(`Q_{k+1}` the qubits of the level `k + 1`). A qubit of the level `k + 1` goes to the block of
its owner, a qubit of the level `k` (`AGP.Compile.ownQN`): the data qubit `i` of the block of `q`
to the data position `Fin.rev i` of the block of `q`, every other qubit `a` to the system `a` of
the block of its owner. The systems of a block that no qubit occupies are padding, in `|0⟩` and
never acted on (`HilbertStrip.CMCircuit.pad`).

The level `k` is then the circuit with classical control of `towerSel C k`, truncated before its
placeholders (`AGP.Compile.towerCut`) and padded (`AGP.Compile.hC`); its blocks at a location are
its qubits over all the attempts (`CSSTower.SelectCircuit.candBlk`), placed
(`AGP.Compile.hBlk`), and its links those of the layout with per-block preparation and
measurement (`AGP.Compile.hΛ`).

## Main definitions

* `AGP.Compile.ownQN`: the qubit of the level `k` owning a qubit of the level `k + 1`.
* `AGP.Compile.liftEmb`: the placement of the qubits of the level `k + 1` in the blocks.
* `AGP.Compile.Blk`, `AGP.Compile.Wk`, `AGP.Compile.ιk`: the blocks of the levels and the
  placement of their qubits.
* `AGP.Compile.cutBlk`: the blocks of the first locations of a circuit with attempts, over all
  the attempts.
* `AGP.Compile.hC`, `AGP.Compile.hBlk`, `AGP.Compile.hΛ`: the padded truncated level `k`, its
  blocks and its layout.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk)
open HilbertStrip HilbertMB

variable {Out : Type}

/-! ### The owners of the qubits of the next level -/

/-- The first qubit of a location. -/
def opQ0 {Q : Type} : CSSTower.Op Q → Q
  | .prep q => q
  | .cnot a _ _ => a
  | .meas q => q
  | .wait q => q

theorem opQ0_mem_supp {Q : Type} (op : CSSTower.Op Q) : opQ0 op ∈ op.supp := by
  cases op <;> simp [opQ0, CSSTower.Op.supp]

section Owner

variable (D : SelectCircuit Out)

/-- The location of the label `l` of `D`. -/
noncomputable def opOf (l : D.L) : CSSTower.Op D.Q :=
  (Classical.choose (D.exists_mem_prog l)).2

theorem opOf_mem (l : D.L) : (l, opOf D l) ∈ D.prog := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (D.exists_mem_prog l)
  have e : (l, opOf D l) = Classical.choose (D.exists_mem_prog l) := Prod.ext h2.symm rfl
  rw [e]
  exact h1

variable {D} in
theorem opOf_eq {l : D.L} {op : CSSTower.Op D.Q} (h : (l, op) ∈ D.prog) : opOf D l = op :=
  CSSTower.Circuit.op_eq_of_mem (opOf_mem D l) h

/-- **The owner of a block of `FT(D)`**: the qubit `q` for the data block of `q`, the first qubit
of the location `l` for an ancilla block of the gadget of `l`, the qubit of the link `k` for an
ancilla block of the EC gadget of `k`. -/
noncomputable def ownBN : CSSTower.BN D.Q D.L (Lnk D.prog) → D.Q
  | Sum.inl q => q
  | Sum.inr (Sum.inl (l, _)) => opQ0 (opOf D l)
  | Sum.inr (Sum.inr (k, _, _)) => k.val.2

/-- **The owner of a qubit of `FT(D)` with attempts**: the owner of its block, for the qubits of
`FT(D)` and for their copies in the attempts. -/
noncomputable def ownQN (M : ℕ) : QN D.prog M → D.Q
  | Sum.inl b => ownBN D b.1
  | Sum.inr (_, _, b) => ownBN D b.1

/-- The data position of a qubit of `FT(D)` with attempts: `i` for the data qubit `i` of a data
block of `FT(D)`, none otherwise. -/
def dataPos {M : ℕ} : QN D.prog M → Option (Fin 7)
  | Sum.inl (Sum.inl _, i) => some i
  | _ => none

/-- **The system of a qubit of `FT(D)` in the block of its owner**: the data position `Fin.rev i`
for the data qubit `i` of a data block, the system `a` for any other qubit `a`. -/
def posW (M : ℕ) (a : QN D.prog M) : Fin 7 ⊕ QN D.prog M :=
  match dataPos D a with
  | some i => Sum.inl (Fin.rev i)
  | none => Sum.inr a

theorem eq_of_dataPos_eq_some {M : ℕ} {a : QN D.prog M} {i : Fin 7} (h : dataPos D a = some i) :
    a = Sum.inl (Sum.inl (ownQN D M a), i) := by
  rcases a with ⟨(q | _), i'⟩ | _ <;> simp_all [dataPos, ownQN, ownBN]

theorem posW_injective_of_ownQN {M : ℕ} {a a' : QN D.prog M} (ho : ownQN D M a = ownQN D M a')
    (hw : posW D M a = posW D M a') : a = a' := by
  unfold posW at hw
  cases h : dataPos D a with
  | none =>
    cases h' : dataPos D a' with
    | none => simpa [h, h'] using hw
    | some i' => simp [h, h'] at hw
  | some i =>
    cases h' : dataPos D a' with
    | none => simp [h, h'] at hw
    | some i' =>
      simp only [h, h', Sum.inl.injEq, Fin.rev_inj] at hw
      rw [eq_of_dataPos_eq_some D h, eq_of_dataPos_eq_some D h', ho, hw]

/-- **The placement of the qubits of `FT(D)` with attempts in the blocks**: a qubit goes to the
block of its owner, at its system there. -/
noncomputable def liftEmb {B : Type} (ι : D.Q ↪ B) (M : ℕ) :
    QN D.prog M ↪ B × (Fin 7 ⊕ QN D.prog M) where
  toFun a := (ι (ownQN D M a), posW D M a)
  inj' a a' h := by
    simp only [Prod.mk.injEq] at h
    exact posW_injective_of_ownQN D (ι.injective h.1) h.2

theorem liftEmb_apply {B : Type} (ι : D.Q ↪ B) (M : ℕ) (a : QN D.prog M) :
    liftEmb D ι M a = (ι (ownQN D M a), posW D M a) :=
  rfl

end Owner

/-! ### The blocks of the levels -/

section Blocks

variable (C : CSSTower.Circuit Out)

/-- **The systems of a block of the level `k + 1` beyond those of the level `k`**: seven data
positions, and one system per qubit of the level `k + 1`. -/
abbrev Wk (k : ℕ) : Type :=
  Fin 7 ⊕ (towerSel C (k + 1)).Q

/-- **The blocks of the level `k`**: the qubits of the level `0`, and at the level `k + 1` a block
of the level `k` with its further systems. -/
def Blk : ℕ → Type
  | 0 => (towerSel C 0).Q
  | k + 1 => Blk k × Wk C k

theorem blk_succ (k : ℕ) : Blk C (k + 1) = (Blk C k × Wk C k) :=
  rfl

/-- There are finitely many blocks. -/
@[instance_reducible]
noncomputable def instFintypeBlk : ∀ k, Fintype (Blk C k)
  | 0 => inferInstanceAs (Fintype (towerSel C 0).Q)
  | k + 1 => @instFintypeProd _ _ (instFintypeBlk k) (inferInstanceAs (Fintype (Wk C k)))

/-- Equality of blocks is decidable. -/
@[instance_reducible]
noncomputable def instDecEqBlk : ∀ k, DecidableEq (Blk C k)
  | 0 => inferInstanceAs (DecidableEq (towerSel C 0).Q)
  | k + 1 => @instDecidableEqProd _ _ (instDecEqBlk k) (inferInstanceAs (DecidableEq (Wk C k)))

attribute [instance] instFintypeBlk instDecEqBlk

/-- **The placement of the qubits of the level `k` in its blocks.** -/
noncomputable def ιk : ∀ k, (towerSel C k).Q ↪ Blk C k
  | 0 => Function.Embedding.refl _
  | k + 1 => liftEmb (towerSel C k) (ιk k) 2

theorem ιk_succ_apply (k : ℕ) (a : (towerSel C (k + 1)).Q) :
    ιk C (k + 1) a =
      ((ιk C k (ownQN (towerSel C k) 2 a), posW (towerSel C k) 2 a) : Blk C k × Wk C k) :=
  rfl

end Blocks

/-! ### The blocks of the first locations of a level -/

section CutBlk

variable (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length) {B : Type} (ι : D.Q ↪ B) {a : ℕ}
  (ha : a - 2 ≤ D.prog.length - 2)

/-- **The blocks of a location of the first `a` locations of `D`**: its qubits over all the
attempts, placed along `ι`. -/
noncomputable def cutBlk (j : Fin (a - 2 + 2)) : Finset B :=
  (D.candBlk h2 (CMCircuit.truncEmb ha j)).map ι

end CutBlk

/-! ### The padded truncated levels -/

section Levels

variable {C : CSSTower.Circuit Out} (h2 : 2 ≤ (towerSel C 0).prog.length)

include h2 in
theorem two_le_length_towerSel (k : ℕ) : 2 ≤ (towerSel C k).prog.length :=
  (two_le_towerCut C h2 k).trans (towerCut_le_length C k)

variable (C) in
theorem towerCut_sub_le (k : ℕ) : towerCut C k - 2 ≤ (towerSel C k).prog.length - 2 :=
  Nat.sub_le_sub_right (towerCut_le_length C k) 2

variable (C) in
theorem towerKeep_sub_le (k : ℕ) : towerKeep C k - 2 ≤ towerCut C (k + 1) - 2 :=
  Nat.sub_le_sub_right (towerKeep_le_towerCut C k) 2

/-- **The level `k` of the tower, truncated before its placeholders and padded**: the circuit
with classical control of `towerSel C k`, its first `towerCut C k` locations, on the blocks
`Blk C k`. -/
noncomputable def hC (k : ℕ) :
    CMCircuit (towerCut C k - 2) (Blk C k → F2) ((towerSel C k).L → Bool) Out :=
  (((towerSel C k).routedCM (two_le_length_towerSel h2 k)).trunc (towerCut C k - 2)
    (towerCut_sub_le C k)).pad (ιk C k)

/-- **The level `k + 1` of the tower before the gadgets of the placeholders of the level `k`**,
padded. -/
noncomputable def hC' (k : ℕ) :
    CMCircuit (towerKeep C k - 2) (Blk C (k + 1) → F2) ((towerSel C (k + 1)).L → Bool) Out :=
  (hC h2 (k + 1)).trunc (towerKeep C k - 2) (towerKeep_sub_le C k)

/-- **The blocks of a location of the level `k`**: its qubits over all the attempts, placed. -/
noncomputable def hBlk (k : ℕ) (j : Fin (towerCut C k - 2 + 2)) : Finset (Blk C k) :=
  cutBlk (towerSel C k) (two_le_length_towerSel h2 k) (ιk C k) (towerCut_sub_le C k) j

/-- **The layout of the level `k`**: the layout with per-block preparation and measurement of its
blocks. -/
noncomputable def hΛ (k : ℕ) :
    Layout (towerCut C k - 2) (Blk C k) (Layout.ULink (hBlk h2 k)) :=
  Layout.ofUses (hBlk h2 k)

/-- **The blocks of a location of the level `k + 1` before the gadgets of the placeholders of the
level `k`.** -/
noncomputable def hBlk' (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) : Finset (Blk C (k + 1)) :=
  hBlk h2 (k + 1) (CMCircuit.truncEmb (towerKeep_sub_le C k) x)

end Levels

end Compile

end AGP
