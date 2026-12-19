/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadCode

/-!
# The measurement-free gadgets with classical wires (Section 15.3.1, Figures 15.4, 15.5)

Gottesman, Section 15.3.1 (pp. 287–290): the gadgets of a measurement-free protocol, written
as locations of a circuit with classical wires (`WLoc`), for the 7-qubit code on the qubits and
the repetition code of seven bits on the bits (`MFGad.mfCode`).

* **Gates** (`idle`, `cnot`, `had`), **classical gates** (`hold`, `reset`, `bgate`) and **Pauli
  gates controlled by bits** (`cpauli`): transversal, the column `i` acting on the data wires
  `i` of the blocks; the copy `i` of the repetition code controls the qubit `i`.
* **Error correction of a qubit** (`ecQ`): the measurement-free Steane EC gadget of
  `FTQCLean.FT.MFUniversal.WireMF` (Figure 15.5), every seven-qubit preparation replaced by the
  encoder of `|0̄⟩` from single-qubit preparations, Hadamard gates and `CNOT`s (`encL`).
* **Error correction of a bit** (`ecB`): two rounds; in each, every data bit is copied into
  seven private copies of the word, and every data bit is replaced by the majority of its own
  copy of the word. (After one round with a fault the seven majorities may differ if the input
  was far from the code; the second round makes the ECRP hold for every input.)
* **Preparation of `|0⟩`** (`prepG`): the verified preparation of `|0̄⟩` on the data wires.
* **Copy of a qubit onto a bit** (`copyG`, Figure 15.4): a verified `|0̄⟩` on an ancilla block,
  transversal `CNOT`s from the data, the ancilla copied into seven private records in the block
  of the bit, and the Hamming decoding of the record `j` added to the data bit `j`.

## Main definitions

* `MFGad.prep0`, `MFGad.encL`, `MFGad.vList`, `MFGad.ecQ`, `MFGad.ecB`.
* `MFGad.addAt`, `MFGad.xorG`, `MFGad.majG`, `MFGad.decG`: reversible gates on bits.
* `MFGad.prepG`, `MFGad.copyG`, `MFGad.gadL`, `MFGad.mfGad`, `MFGad.mfDom`.

## Main statements

* `MFGad.mfGad_wf`: the gadgets are well formed.
* `MFGad.mfGad_gad_mem_dom`, `MFGad.mfGad_ec_mem_dom`: their locations have gadgets.
* `MFGad.card_supp_gad_le`, `MFGad.card_supp_ec_le`: they act on at most `15` wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Section 13.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MemTower PauliFrame.TInjection MFSteane

namespace MFGad

/-! ### Reversible gates on bits -/

section Gates

variable {W : Type} [DecidableEq W]

/-- **The preparation of the qubit `q` in `|0⟩`.** -/
def prep0 (q : W) : WLoc W := WLoc.prep {q} fun s => if s.val q = 0 then 1 else 0

/-- The values of the bits `S` with `f` of the other bits added to the bit `c`. -/
def addAtFun (S : Finset W) (c : W) (f : (W → F2) → F2) (s : Lab S) : Lab S :=
  ⟨fun w => if w = c ∧ c ∈ S then s.val c + f (Function.update s.val c 0) else s.val w,
    fun w hw => by
      have hn : ¬(w = c ∧ c ∈ S) := fun h => hw (h.1 ▸ h.2)
      simpa only [hn, ite_false] using s.property w hw⟩

/-- Adding twice a function of the other bits to a bit changes nothing. -/
theorem addAtFun_involutive (S : Finset W) (c : W) (f : (W → F2) → F2) :
    Function.Involutive (addAtFun S c f) := by
  intro s
  have hval : ∀ w, (addAtFun S c f s).val w =
      if w = c ∧ c ∈ S then s.val c + f (Function.update s.val c 0) else s.val w := fun _ => rfl
  have hu : Function.update (addAtFun S c f s).val c 0 = Function.update s.val c 0 := by
    funext w
    by_cases hw : w = c
    · rw [hw, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hw, Function.update_of_ne hw, hval, ite_eq_right fun h => hw h.1]
  refine Subtype.ext (funext fun w => ?_)
  change (if w = c ∧ c ∈ S then (addAtFun S c f s).val c +
    f (Function.update (addAtFun S c f s).val c 0) else (addAtFun S c f s).val w) = s.val w
  by_cases hw : w = c ∧ c ∈ S
  · rw [ite_eq_left hw, hu, hval, ite_eq_left ⟨rfl, hw.2⟩, add_assoc, CharTwo.add_self_eq_zero,
      add_zero, hw.1]
  · rw [ite_eq_right hw, hval, ite_eq_right hw]

/-- **The reversible gate on the bits `S` adding `f` of the other bits to the bit `c`.** -/
def addAt (S : Finset W) (c : W) (f : (W → F2) → F2) : Equiv.Perm (Lab S) :=
  (addAtFun_involutive S c f).toPerm

/-- **The classical `CNOT`** from the bit `a` to the bit `c`. -/
def xorG (a c : W) : WLoc W := WLoc.bgate {a, c} (addAt {a, c} c fun σ => σ a)

/-- **The majority of the bits `T` added to the bit `d`.** -/
def majG (d : W) (T : Fin 7 → W) : WLoc W :=
  WLoc.bgate (insert d (univ.image T)) (addAt _ d fun σ => maj7 fun i => σ (T i))

/-- **The Hamming decoding of the record `T` added to the bit `d`**: the logical value of the
nearest word of the Hamming code. -/
def decG (d : W) (T : Fin 7 → W) : WLoc W :=
  WLoc.bgate (insert d (univ.image T)) (addAt _ d fun σ => decodeBit fun i => σ (T i))

/-- **The encoder of `|0̄⟩` on the seven qubits `b`** (Gottesman, Section 13.1) from single-qubit
preparations: the preparations of `|0⟩`, the Hadamard gates on the qubits `3, 5, 6` and the
nine `CNOT`s from them along the rows of the parity-check matrix (the gates of
`MemEC.encOp`). -/
def encL (b : Fin 7 → W) : List (WLoc W) :=
  (List.finRange 7).map (fun i => prep0 (b i)) ++
    [WLoc.had (b 3), WLoc.had (b 5), WLoc.had (b 6),
      WLoc.cnot (b 3) (b 0), WLoc.cnot (b 3) (b 1), WLoc.cnot (b 3) (b 2),
      WLoc.cnot (b 5) (b 0), WLoc.cnot (b 5) (b 1), WLoc.cnot (b 5) (b 4),
      WLoc.cnot (b 6) (b 0), WLoc.cnot (b 6) (b 2), WLoc.cnot (b 6) (b 4)]

end Gates

/-! ### The wires of a block -/

/-- The qubit `i` of the first ancilla block. -/
def aW (i : Fin 7) : ECQ2 := Sum.inl (Sum.inl (1, i))

/-- The record bit `(κ, i, j)` of a block: the bit `i` of the private copy `j` of the record
`κ`. -/
def rW (κ : Fin 2) (i j : Fin 7) : ECQ2 := Sum.inl (Sum.inr (κ, i, j))

/-- **The wires of a verified preparation on the data wires**: its kept block is the data
block, its copies and records those of the first verification. -/
def ιP : ECQ → ECQ2
  | Sum.inl q => if q.1 = 0 then Sum.inl (Sum.inl q) else Sum.inr (0, Sum.inl q)
  | Sum.inr q => Sum.inr (0, Sum.inr q)

theorem ιP_injective : Function.Injective ιP := by
  rintro (q | q) (q' | q') h <;> simp only [ιP] at h <;> (try split_ifs at h) <;> simp_all

/-! ### The error-correction gadgets -/

/-- **The locations replacing the location `l` of the verified preparation of `|0̄⟩`**: the
encoder for a preparation, resets and copies for a measurement. -/
noncomputable def vSubE (l : ℕ) : List (WLoc ECQ) :=
  if h : l < 3 then encL fun i => Sum.inl (⟨l, h⟩, i)
  else if 17 ≤ l ∧ l < 31 then measK false (l - 17)
  else [vK l]

/-- **The verified preparation of `|0̄⟩` without measurement, from single-qubit preparations**
(Gottesman, Section 13.1 with Section 15.3.1), on the wires of the Steane EC gadget: the kept
block is the block `0`. -/
noncomputable def vList : List (WLoc ECQ) := (List.range 38).flatMap vSubE

/-- **The locations replacing the location `l` of the Steane EC gadget with verified
ancillas.** -/
noncomputable def kSubE (l : ℕ) : List (WLoc ECQ2) :=
  if h : l < 3 then encL fun i => ιV 0 (Sum.inl (⟨l, h⟩, i))
  else if h : 38 ≤ l ∧ l < 41 then encL fun i => ιV 1 (Sum.inl (⟨l - 38, by omega⟩, i))
  else kSub l

/-- **The EC gadget of a block of a qubit** (Gottesman, Section 15.3.1, Figure 15.5): the
measurement-free Steane EC gadget with verified ancillas, from single-qubit preparations. -/
noncomputable def ecQ : List (WLoc ECQ2) := (List.range 118).flatMap kSubE

/-- **One round of the EC gadget of a block of bits**: every data bit is copied into the seven
private copies of the word, then every data bit is reset and replaced by the majority of its
own copy of the word. -/
def ecB1 : List (WLoc ECQ2) :=
  ((List.finRange 7).flatMap fun j => (List.finRange 7).flatMap fun i =>
      [WLoc.reset (rW 1 i j), xorG (dW i) (rW 1 i j)]) ++
    (List.finRange 7).flatMap fun j => [WLoc.reset (dW j), majG (dW j) fun i => rW 1 i j]

/-- **The EC gadget of a block of bits** (Gottesman, Section 15.3.1): two rounds of majority
voting through private copies. -/
def ecB : List (WLoc ECQ2) := ecB1 ++ ecB1

/-! ### The gadgets of the locations -/

variable {W : Type} [DecidableEq W]

/-- The data wire `i` of the block of every wire. -/
def col (i : Fin 7) : W ↪ W × ECQ2 := ⟨fun w => (w, dW i), fun _ _ h => (Prod.mk.inj h).1⟩

/-- **The gadget of the preparation of the qubit `q` in `|0⟩`**: the verified preparation of
`|0̄⟩` on the data wires of the block of `q`. -/
noncomputable def prepG (q : W) : List (WLoc (W × ECQ2)) :=
  (vList.map (WLoc.map ⟨ιP, ιP_injective⟩)).map (WLoc.map (Function.Embedding.sectR q ECQ2))

/-- **The gadget of the copy of the qubit `q` onto the bit `c`** (Gottesman, Section 15.3.1,
Figure 15.4): the verified preparation of `|0̄⟩` on the first ancilla block of the block of
`q`; the transversal `CNOT` from the data to the ancilla; for every `j`, the resets of the
record `j` in the block of `c` and the copies of the ancilla qubits onto it; for every `j`, the
Hamming decoding of the record `j` added to the data bit `j` of the block of `c`. -/
noncomputable def copyG (q c : W) : List (WLoc (W × ECQ2)) :=
  (vList.map (WLoc.map ⟨ιV 0, ιV_injective 0⟩)).map
      (WLoc.map (Function.Embedding.sectR q ECQ2)) ++
    (List.finRange 7).map (fun i => WLoc.cnot (q, dW i) (q, aW i)) ++
    ((List.finRange 7).flatMap fun j => (List.finRange 7).flatMap fun i =>
      [WLoc.reset (c, rW 0 i j), WLoc.copy (q, aW i) (c, rW 0 i j)]) ++
    (List.finRange 7).map fun j =>
      (decG (dW j) fun i => rW 0 i j).map (Function.Embedding.sectR c ECQ2)

/-- **The locations of the gadget of a location**: the verified preparation for a preparation,
the copy gadget for a copy, and the seven columns of the transversal gadget otherwise. -/
noncomputable def gadL : WLoc W → List (WLoc (W × ECQ2))
  | WLoc.prep S _ => S.toList.flatMap prepG
  | WLoc.copy q c => copyG q c
  | k => (List.finRange 7).map fun i => k.map (col i)

variable (W) in
/-- **The gadgets of one level of the measurement-free tower** (Gottesman, Section 15.3.1,
Figures 15.4, 15.5), for the 7-qubit code and the repetition code of seven bits; shorter
gadgets are padded by idle locations on no wire. -/
noncomputable def mfGad : WGad W ECQ2 where
  N := max ecQ.length ecB.length
  M := vList.length + 112
  xbit := mfBit
  ec b l := (if b then ecB else ecQ).getD l (WLoc.idle ∅)
  gad k l := (gadL k).getD l (WLoc.idle ∅)

/-- **The locations that have a gadget**: the well-typed locations, the preparations being
those of one qubit in `|0⟩`. -/
def mfDom [Fintype W] (bit : W → Bool) : Set (WLoc W) :=
  {k | k.Ok bit ∧ ∀ S ζ, k = WLoc.prep S ζ →
    ∃ q, S = {q} ∧ ∀ s, ζ s = if s.val q = 0 then 1 else 0}

/-! ### The gadgets are well formed -/

variable [Fintype W]

omit [DecidableEq W] [Fintype W] in
-- SKEL unit=g15.mg_wf size=M route=ecB: reset, bgate; ecQ: prep0, encL, forall₂_kSub (Refines)
/-- The locations of the EC gadgets are well typed. -/
theorem mfGad_ec_ok (b : Bool) (l : ℕ) :
    ((mfGad W).ec b l).Ok fun x => b || (mfGad W).xbit x := by
  sorry

-- SKEL unit=g15.mg_wf size=M route=cases on k; ok_map along col, sectR; vList: refines_vK, measK
/-- The locations of the gadgets are well typed. -/
theorem mfGad_gad_ok {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).Ok ((mfGad W).bit1 bit) := by
  sorry

-- SKEL unit=g15.mg_wf size=M route=cases on k; supp_map; the lists act on the blocks of q, c
/-- The gadget of a location acts on the blocks of the wires of the location. -/
theorem mfGad_gad_supp {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).supp ⊆ k.supp ×ˢ univ := by
  sorry

omit [DecidableEq W] [Fintype W] in
-- SKEL unit=g15.mg_wf size=M route=ecB has no copy; ecQ: as exists_wloc_mfGate (measK)
/-- Every copy of an EC gadget writes onto a bit reset earlier in the gadget and not touched
in between. -/
theorem mfGad_ec_fresh (b : Bool) (l : ℕ) (q c : ECQ2)
    (h : (mfGad W).ec b l = WLoc.copy q c) :
    ∃ i < l, (mfGad W).ec b i = WLoc.reset c ∧
      ∀ m, i < m → m < l → c ∉ ((mfGad W).ec b m).supp := by
  sorry

-- SKEL unit=g15.mg_wf size=L route=transversal: eq_copy_of_map_eq_copy; copyG: the reset before
/-- Every copy of a gadget writes onto a bit reset earlier in the gadget and not touched in
between. -/
theorem mfGad_gad_fresh {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ)
    (q c : W × ECQ2) (h : (mfGad W).gad k l = WLoc.copy q c) :
    ∃ i < l, (mfGad W).gad k i = WLoc.reset c ∧
      ∀ m, i < m → m < l → c ∉ ((mfGad W).gad k m).supp := by
  sorry

/-- **The measurement-free gadgets are well formed.** -/
theorem mfGad_wf (bit : W → Bool) : (mfGad W).WF bit (mfDom bit) where
  ec_ok := mfGad_ec_ok
  gad_ok _ hk _ l := mfGad_gad_ok hk l
  gad_supp _ hk l := mfGad_gad_supp hk l
  ec_fresh := mfGad_ec_fresh
  gad_fresh _ hk l q c h := mfGad_gad_fresh hk l q c h

/-! ### The locations of the gadgets have gadgets -/

-- SKEL unit=g15.mg_wf size=M route=mfGad_gad_ok; the preparations are prep0 mapped: labPull
/-- **The locations of the gadget of a location have gadgets.** -/
theorem mfGad_gad_mem_dom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    (mfGad W).gad k l ∈ mfDom ((mfGad W).bit1 bit) := by
  sorry

-- SKEL unit=g15.mg_wf size=M route=mfGad_ec_ok with ok_map along sectR; preparations as above
/-- **The locations of the EC gadget of a wire, placed on its block, have gadgets.** -/
theorem mfGad_ec_mem_dom (bit : W → Bool) (w : W) (l : ℕ) :
    ((mfGad W).ec (bit w) l).map (Function.Embedding.sectR w ECQ2) ∈
      mfDom ((mfGad W).bit1 bit) := by
  sorry

-- SKEL unit=g15.mg_wf size=M route=transversal: supp_map, card_map; lists: at most 15 (corrK)
/-- A location of a gadget acts on at most as many wires as the location, or on at most `15`
wires. -/
theorem card_supp_gad_le {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).supp.card ≤ max k.supp.card 15 := by
  sorry

omit [DecidableEq W] [Fintype W] in
-- SKEL unit=g15.mg_wf size=M route=cases on the lists: corrK and vcorrK act on 15 wires
/-- A location of an EC gadget acts on at most `15` wires. -/
theorem card_supp_ec_le (b : Bool) (l : ℕ) : ((mfGad W).ec b l).supp.card ≤ 15 := by
  sorry

end MFGad

end HilbertMB
