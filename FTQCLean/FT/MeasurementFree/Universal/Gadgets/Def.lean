/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Code
/-!
# The measurement-free gadgets with classical wires (Section 15.3.1, Figures 15.4, 15.5)

Gottesman, Section 15.3.1 (pp. 287–290): the gadgets of a measurement-free protocol, written
as locations of a circuit with classical wires (`WLoc`), for the 7-qubit code on the qubits and
the repetition code of seven bits on the bits (`MFGad.mfCode`).

* **Gates** (`idle`, `cnot`, `had`), **classical gates** (`hold`, `reset`, `bgate`) and **Pauli
  gates controlled by bits** (`cpauli`): transversal, the column `i` acting on the data wires
  `i` of the blocks; the copy `i` of the repetition code controls the qubit `i`.
* **Powers of the phase gate** (`cphase`), controlled by at most one bit: the inverse power on
  every qubit of the block, the copy `i` of the bit controlling the qubit `i` (the transversal
  phase gate of the 7-qubit code is the inverse of the logical one).
* **Error correction of a qubit** (`ecQ`): the measurement-free Steane EC gadget of
  `FTQCLean.FT.MeasurementFree.Universal.Wires.CompiledCircuit` (Figure 15.5), every seven-qubit
  preparation replaced by the encoder of `|0̄⟩` from single-qubit preparations, Hadamard gates and
  `CNOT`s (`encL`).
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

/-- The EC gadget of a block of bits has `224` locations. -/
theorem length_ecB : ecB.length = 224 := by
  simp [ecB, ecB1, List.length_flatMap]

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
the copy gadget for a copy, the seven columns of the inverse power for a power of the phase
gate (the transversal phase gate of the 7-qubit code is the inverse of the logical one), and
the seven columns of the transversal gadget otherwise. -/
noncomputable def gadL : WLoc W → List (WLoc (W × ECQ2))
  | WLoc.prep S _ => S.toList.flatMap prepG
  | WLoc.copy q c => copyG q c
  | WLoc.cphase c q j => (List.finRange 7).map fun i => (WLoc.cphase c q (-j)).map (col i)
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

/-! ### Tables of locations -/

section Tables

variable {X Y : Type}

/-- An entry of a list, with a default value, is a member of the list or the default value. -/
theorem getD_mem_or {α : Type*} (L : List α) (l : ℕ) (d : α) :
    L.getD l d ∈ L ∨ L.getD l d = d := by
  rcases lt_or_ge l L.length with h | h
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

/-- The entry of a list of placed locations, padded by idle locations on no wire, is the
placed entry. -/
theorem getD_map_wlocMap (ι : X ↪ Y) (L : List (WLoc X)) (l : ℕ) :
    (L.map (WLoc.map ι)).getD l (WLoc.idle ∅) = (L.getD l (WLoc.idle ∅)).map ι := by
  have h : (WLoc.idle ∅ : WLoc X).map ι = WLoc.idle ∅ := by simp [WLoc.map]
  have h' := List.getD_map L (WLoc.idle ∅) (n := l) (WLoc.map ι)
  rwa [h] at h'

/-- **Every preparation among the locations is the preparation of one qubit in `|0⟩`.** -/
def IsPrep0 (k : WLoc X) : Prop :=
  ∀ S ζ, k = WLoc.prep S ζ → ∃ q, S = {q} ∧ ∀ s, ζ s = if s.val q = 0 then 1 else 0

/-- The preparation of one qubit in `|0⟩` is a preparation of one qubit in `|0⟩`. -/
theorem isPrep0_prep0 (q : X) : IsPrep0 (prep0 q) := by
  intro S ζ e
  cases e
  exact ⟨q, rfl, fun _ => rfl⟩

/-- A location placed on other wires has, as preparations, only preparations of one qubit in
`|0⟩`, if the location has. -/
theorem IsPrep0.map (ι : X ↪ Y) {k : WLoc X} (h : IsPrep0 k) : IsPrep0 (k.map ι) := by
  intro S ζ e
  cases k with
  | prep S₀ ζ₀ =>
    obtain ⟨q, rfl, hζ⟩ := h S₀ ζ₀ rfl
    cases e
    exact ⟨ι q, Finset.map_singleton ι q, fun s => hζ _⟩
  | _ => cases e

/-- The encoder of `|0̄⟩` has no copy. -/
theorem encL_ne_copy (b : Fin 7 → X) : ∀ k ∈ encL b, ∀ q c, k ≠ WLoc.copy q c := by
  intro k hk q c e
  subst e
  simp [encL, prep0] at hk

variable [DecidableEq X] [DecidableEq Y]

/-- A bit and a record of seven bits are at most `15` bits. -/
theorem card_insert_image_le (d : X) (T : Fin 7 → X) : (insert d (univ.image T)).card ≤ 15 :=
  (Finset.card_insert_le _ _).trans (by
    have := Finset.card_image_le (s := (univ : Finset (Fin 7))) (f := T)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega)

/-- **Every copy of the list writes onto a bit reset earlier in the list and not touched in
between**, the list being padded by idle locations on no wire. -/
def CopyFresh (L : List (WLoc X)) : Prop :=
  ∀ l q c, L.getD l (WLoc.idle ∅) = WLoc.copy q c →
    ∃ i < l, L.getD i (WLoc.idle ∅) = WLoc.reset c ∧
      ∀ m, i < m → m < l → c ∉ (L.getD m (WLoc.idle ∅)).supp

/-- A list without copies has its copies fresh. -/
theorem copyFresh_of_forall {L : List (WLoc X)} (h : ∀ k ∈ L, ∀ q c, k ≠ WLoc.copy q c) :
    CopyFresh L := by
  intro l q c hl
  rcases getD_mem_or L l (WLoc.idle ∅) with hm | he
  · exact absurd hl (h _ hm q c)
  · rw [he] at hl
    cases hl

/-- **The copies of a concatenation are fresh** if those of the two lists are. -/
theorem CopyFresh.append {L₁ L₂ : List (WLoc X)} (h₁ : CopyFresh L₁) (h₂ : CopyFresh L₂) :
    CopyFresh (L₁ ++ L₂) := by
  intro l q c h
  by_cases hl : l < L₁.length
  · rw [List.getD_append _ _ _ _ hl] at h
    obtain ⟨i, hi, hr, hm⟩ := h₁ l q c h
    refine ⟨i, hi, by rwa [List.getD_append _ _ _ _ (hi.trans hl)], fun m h1 h2 => ?_⟩
    rw [List.getD_append _ _ _ _ (h2.trans hl)]
    exact hm m h1 h2
  · rw [not_lt] at hl
    rw [List.getD_append_right _ _ _ _ hl] at h
    obtain ⟨i, hi, hr, hm⟩ := h₂ _ q c h
    refine ⟨L₁.length + i, by omega, ?_, fun m h1 h2 => ?_⟩
    · rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      exact hm _ (by omega) (by omega)

/-- **The copies of a concatenation of lists are fresh** if those of every list are. -/
theorem copyFresh_flatMap {α : Type*} (f : α → List (WLoc X)) (L : List α)
    (h : ∀ a ∈ L, CopyFresh (f a)) : CopyFresh (L.flatMap f) := by
  induction L with
  | nil => exact copyFresh_of_forall (by simp)
  | cons a L ih =>
    rw [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **The copies of a list placed on other wires are fresh** if those of the list are. -/
theorem CopyFresh.map (ι : X ↪ Y) {L : List (WLoc X)} (h : CopyFresh L) :
    CopyFresh (L.map (WLoc.map ι)) := by
  intro l q c hl
  rw [getD_map_wlocMap] at hl
  obtain ⟨q₀, c₀, hk, rfl⟩ := WLoc.eq_copy_of_map_eq_copy ι hl
  obtain ⟨i, hi, hr, hm⟩ := h l q₀ c₀ hk
  refine ⟨i, hi, by rw [getD_map_wlocMap, hr]; rfl, fun m h1 h2 => ?_⟩
  rw [getD_map_wlocMap, WLoc.supp_map, Finset.mem_map' ι]
  exact hm m h1 h2

/-- The reset of a bit followed by a copy onto it. -/
theorem copyFresh_pair (q c : X) : CopyFresh [WLoc.reset c, WLoc.copy q c] := by
  intro l q' c' h
  rcases l with _ | _ | l
  · simp at h
  · simp only [List.getD_cons_succ, List.getD_cons_zero, WLoc.copy.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨0, one_pos, rfl, fun m h1 h2 => by omega⟩
  · simp at h

/-- **The copies of the circuit replacing a measurement are fresh**: each writes onto its copy
of the record, reset earlier and not touched in between. -/
theorem copyFresh_measK (xb : Bool) (t : ℕ) : CopyFresh (MFSteane.measK xb t) := by
  intro j q c h
  by_cases hj : j < (if xb then 1 else 0) + 14
  swap
  · rw [List.getD_eq_default _ _ (by rw [length_measK]; omega)] at h
    cases h
  rcases measK_cases hj (WLoc.idle ∅) with ⟨-, he⟩ | ⟨a, ⟨-, he⟩ | ⟨rfl, he⟩⟩
  · rw [he] at h
    cases h
  · rw [he] at h
    cases h
  rw [he] at h
  simp only [copyK, WLoc.copy.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨(if xb then 1 else 0) + a, by omega, getD_measK_reset xb t a _, fun m h1 h2 => ?_⟩
  rcases measK_cases (xb := xb) (t := t) (by omega : m < _) (WLoc.idle ∅) with
    ⟨hm, -⟩ | ⟨b, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩
  · omega
  · rw [he]
    simp only [resetK, WLoc.supp, Finset.mem_singleton, Sum.inr.injEq]
    intro e
    obtain rfl := regOf_injective t e
    omega
  · rw [he]
    simp only [copyK, WLoc.supp, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, false_or]
    intro e
    obtain rfl := regOf_injective t e
    omega

variable [Fintype X] [Fintype Y]

/-- **A location of a table of gadgets** for the bits `bit`: it is well typed, every
preparation is the preparation of one qubit in `|0⟩`, and it acts on at most `15` wires. -/
def TabLoc (bit : X → Bool) (k : WLoc X) : Prop :=
  k.Ok bit ∧ IsPrep0 k ∧ k.supp.card ≤ 15

/-- **A location of a table placed on other wires** is a location of a table, if the placement
maps qubits to qubits and bits to bits. -/
theorem TabLoc.map (ι : X ↪ Y) {bit : X → Bool} {bit' : Y → Bool}
    (hb : ∀ x, bit' (ι x) = bit x) {k : WLoc X} (h : TabLoc bit k) : TabLoc bit' (k.map ι) :=
  ⟨WLoc.ok_map ι hb h.1, h.2.1.map ι, by rw [WLoc.supp_map, Finset.card_map]; exact h.2.2⟩

/-- The idle location on no wire is a location of a table. -/
theorem tabLoc_idle (bit : X → Bool) : TabLoc bit (WLoc.idle ∅) :=
  ⟨fun _ hw => absurd hw (Finset.notMem_empty _), (fun _ _ e => nomatch e), by simp [WLoc.supp]⟩

/-- The entries of a list of locations of a table, padded by idle locations on no wire, are
locations of the table. -/
theorem tabLoc_getD {bit : X → Bool} {L : List (WLoc X)} (h : ∀ k ∈ L, TabLoc bit k) (l : ℕ) :
    TabLoc bit (L.getD l (WLoc.idle ∅)) := by
  rcases getD_mem_or L l (WLoc.idle ∅) with hm | he
  · exact h _ hm
  · rw [he]
    exact tabLoc_idle bit

/-- The preparation of a qubit in `|0⟩` is a location of a table. -/
theorem tabLoc_prep0 {bit : X → Bool} {q : X} (h : bit q = false) : TabLoc bit (prep0 q) :=
  ⟨⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; exact h, sum_normSq_reset q⟩,
    isPrep0_prep0 q, by simp [prep0, WLoc.supp]⟩

/-- A Hadamard gate on a qubit is a location of a table. -/
theorem tabLoc_had {bit : X → Bool} {a : X} (h : bit a = false) : TabLoc bit (WLoc.had a) :=
  ⟨h, (fun _ _ e => nomatch e), by simp [WLoc.supp]⟩

/-- A `CNOT` between two qubits is a location of a table. -/
theorem tabLoc_cnot {bit : X → Bool} {a b : X} (hab : a ≠ b) (ha : bit a = false)
    (hb : bit b = false) : TabLoc bit (WLoc.cnot a b) :=
  ⟨⟨hab, ha, hb⟩, (fun _ _ e => nomatch e), Finset.card_le_two.trans (by norm_num)⟩

/-- A power of the phase gate, controlled by at most one bit, is a location of a table. -/
theorem tabLoc_cphase {bit : X → Bool} {c : Option X} {q : X} (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) (j' : ZMod 4) : TabLoc bit (WLoc.cphase c q j') :=
  ⟨h, (fun _ _ e => nomatch e), (Finset.card_insert_le _ _).trans (by cases c <;> simp)⟩

/-- A reset of a bit is a location of a table. -/
theorem tabLoc_reset {bit : X → Bool} {c : X} (h : bit c = true) : TabLoc bit (WLoc.reset c) :=
  ⟨h, (fun _ _ e => nomatch e), by simp [WLoc.supp]⟩

/-- A copy of a qubit onto a bit is a location of a table. -/
theorem tabLoc_copy {bit : X → Bool} {q c : X} (hq : bit q = false) (hc : bit c = true) :
    TabLoc bit (WLoc.copy q c) :=
  ⟨⟨hq, hc⟩, (fun _ _ e => nomatch e), Finset.card_le_two.trans (by norm_num)⟩

/-- A reversible gate on at most `15` bits is a location of a table. -/
theorem tabLoc_bgate {bit : X → Bool} {S : Finset X} (g : Equiv.Perm (Lab S))
    (hS : ∀ w ∈ S, bit w = true) (hc : S.card ≤ 15) : TabLoc bit (WLoc.bgate S g) :=
  ⟨hS, (fun _ _ e => nomatch e), hc⟩

/-- A majority vote is a location of a table, for the bits `bit` containing its wires. -/
theorem tabLoc_majG {bit : X → Bool} (d : X) (T : Fin 7 → X) (hd : bit d = true)
    (hT : ∀ i, bit (T i) = true) : TabLoc bit (majG d T) :=
  tabLoc_bgate _ (fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hd
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hT i) (card_insert_image_le d T)

/-- A Hamming decoding is a location of a table, for the bits `bit` containing its wires. -/
theorem tabLoc_decG {bit : X → Bool} (d : X) (T : Fin 7 → X) (hd : bit d = true)
    (hT : ∀ i, bit (T i) = true) : TabLoc bit (decG d T) :=
  tabLoc_bgate _ (fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hd
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hT i) (card_insert_image_le d T)

/-- **The locations of the encoder of `|0̄⟩`** on seven distinct qubits are locations of a
table. -/
theorem tabLoc_of_mem_encL {bit : X → Bool} {b : Fin 7 → X} (hb : Function.Injective b)
    (h0 : ∀ i, bit (b i) = false) {k : WLoc X} (hk : k ∈ encL b) : TabLoc bit k := by
  simp only [encL, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tabLoc_prep0 (h0 i)
  all_goals first
    | exact tabLoc_had (h0 _)
    | exact tabLoc_cnot (hb.ne (by decide)) (h0 _) (h0 _)


end Tables

/-! ### The tables of the EC gadgets -/

/-- The record bits read by a correction are at most `14`. -/
theorem card_ctlSet_le (k : Fin 7) : (ctlSet k).card ≤ 14 := by
  rw [ctlSet, Finset.card_disjSum, Finset.card_empty, zero_add]
  calc _ ≤ ((univ : Finset (Fin 2 × Fin 7)).image fun p => ((p.1, p.2, k) : RIdx)).card :=
        Finset.card_le_card fun q hq => by
          obtain ⟨a, b, c⟩ := q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, by rw [hq]⟩
    _ ≤ (univ : Finset (Fin 2 × Fin 7)).card := Finset.card_image_le
    _ = 14 := by simp

/-- A correction of a data qubit controlled by the record bits is a location of a table. -/
theorem tabLoc_corrK (k : Fin 7) : TabLoc ecBit (corrK k) :=
  ⟨⟨fun _ hw => ecBit_of_mem_ctlSet hw, rfl⟩, (fun _ _ e => nomatch e),
    (Finset.card_insert_le _ _).trans (by have := card_ctlSet_le k; omega)⟩

/-- A correction of a kept qubit of a verification is a location of a table. -/
theorem tabLoc_vcorrK (i : Fin 7) : TabLoc ecBit (vcorrK i) :=
  ⟨⟨fun _ hw => ecBit_of_mem_ctlSet hw, rfl⟩, (fun _ _ e => nomatch e),
    (Finset.card_insert_le _ _).trans (by have := card_ctlSet_le i; omega)⟩

/-- A `CNOT` between two blocks is a location of a table. -/
theorem tabLoc_cxK {c g : Fin 3} (h : c ≠ g) (k : Fin 7) : TabLoc ecBit (cxK c g k) :=
  tabLoc_cnot (fun e => h (congrArg Prod.fst (Sum.inl_injective e))) rfl rfl

/-- A location of the verified preparation that is not a preparation of a block is a
location of a table. -/
theorem tabLoc_vK {l : ℕ} (h3 : ¬l < 3) : TabLoc ecBit (MFSteane.vK l) := by
  unfold MFSteane.vK
  rw [dite_eq_right h3]
  split_ifs
  · exact tabLoc_cxK (by decide) _
  · exact tabLoc_cxK (by decide) _
  · exact tabLoc_idle _
  · exact tabLoc_vcorrK _

/-- A location of the Steane EC gadget that is not a measurement is a location of a table. -/
theorem tabLoc_ecK (l : ℕ) : TabLoc ecBit (MFSteane.ecK l) := by
  unfold MFSteane.ecK
  split_ifs
  · exact tabLoc_cxK (by decide) _
  · exact tabLoc_cxK (by decide) _
  · exact tabLoc_idle _
  · exact tabLoc_corrK _

/-- A location of the Steane EC gadget with verified ancillas that is not a preparation of an
ancilla block is a location of a table. -/
theorem tabLoc_ftK {l : ℕ} (h3 : ¬l < 3) (h38 : ¬(38 ≤ l ∧ l < 41)) :
    TabLoc mfBit (ftK l) := by
  unfold ftK
  split_ifs with h1 h2 h4
  · exact (tabLoc_vK h3).map _ (mfBit_ιV 0)
  · exact (tabLoc_vK (by omega)).map _ (mfBit_ιV 1)
  · exact (tabLoc_had rfl).map _ mfBit_inl
  · exact (tabLoc_ecK _).map _ mfBit_inl

/-- The locations of the circuit replacing a measurement are locations of a table. -/
theorem tabLoc_of_mem_measK {xb : Bool} {t : ℕ} {k : WLoc ECQ} (hk : k ∈ MFSteane.measK xb t) :
    TabLoc ecBit k := by
  simp only [MFSteane.measK, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hk
  rcases hk with (hk | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · cases xb
    · simp at hk
    · rw [List.mem_singleton.1 hk]
      exact tabLoc_had rfl
  · exact tabLoc_reset rfl
  · exact tabLoc_copy rfl rfl

/-- The locations replacing a location of the Steane EC gadget with verified ancillas that is
not a preparation of an ancilla block are locations of a table. -/
theorem tabLoc_of_mem_kSub {l : ℕ} (h3 : ¬l < 3) (h38 : ¬(38 ≤ l ∧ l < 41)) {k : WLoc ECQ2}
    (hk : k ∈ kSub l) : TabLoc mfBit k := by
  unfold kSub at hk
  split_ifs at hk
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact (tabLoc_of_mem_measK hk').map _ (mfBit_ιV 0)
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact (tabLoc_of_mem_measK hk').map _ (mfBit_ιV 1)
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact (tabLoc_of_mem_measK hk').map _ mfBit_inl
  · rw [List.mem_singleton.1 hk]
    exact tabLoc_ftK h3 h38

/-- **The locations of the EC gadget of a block of a qubit are locations of a table.** -/
theorem tabLoc_of_mem_ecQ {k : WLoc ECQ2} (hk : k ∈ ecQ) : TabLoc mfBit k := by
  obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
  unfold kSubE at hk
  split_ifs at hk with h1 h2
  · refine tabLoc_of_mem_encL (fun i j e => ?_) (fun i => (mfBit_ιV 0 _).trans rfl) hk
    simpa using ιV_injective 0 e
  · refine tabLoc_of_mem_encL (fun i j e => ?_) (fun i => (mfBit_ιV 1 _).trans rfl) hk
    simpa using ιV_injective 1 e
  · exact tabLoc_of_mem_kSub h1 h2 hk

/-- **The locations of the verified preparation of `|0̄⟩` from single-qubit preparations are
locations of a table.** -/
theorem tabLoc_of_mem_vList {k : WLoc ECQ} (hk : k ∈ vList) : TabLoc ecBit k := by
  obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
  unfold vSubE at hk
  split_ifs at hk with h1 h2
  · exact tabLoc_of_mem_encL (fun i j e => by simpa using e) (fun _ => rfl) hk
  · exact tabLoc_of_mem_measK hk
  · rw [List.mem_singleton.1 hk]
    exact tabLoc_vK h1

/-- The locations of a round of the EC gadget of a block of bits are locations of a table, all
wires being bits. -/
theorem tabLoc_of_mem_ecB1 {k : WLoc ECQ2} (hk : k ∈ ecB1) : TabLoc (fun _ => true) k := by
  simp only [ecB1, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨j, i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
  · exact tabLoc_reset rfl
  · exact tabLoc_bgate _ (fun _ _ => rfl) (Finset.card_le_two.trans (by norm_num))
  · exact tabLoc_reset rfl
  · exact tabLoc_majG _ _ rfl fun _ => rfl

/-- **The locations of the EC gadget of a block of bits are locations of a table**, all wires
being bits. -/
theorem tabLoc_of_mem_ecB {k : WLoc ECQ2} (hk : k ∈ ecB) : TabLoc (fun _ => true) k := by
  rcases List.mem_append.1 hk with hk | hk <;> exact tabLoc_of_mem_ecB1 hk

/-- A location of the verified preparation that is not a measurement is not a copy. -/
theorem vK_ne_copy (l : ℕ) (q c : ECQ) : MFSteane.vK l ≠ WLoc.copy q c := by
  unfold MFSteane.vK
  split_ifs <;> simp [prepK, cxK, vcorrK]

/-- **The copies of the verified preparation of `|0̄⟩` are fresh.** -/
theorem copyFresh_vList : CopyFresh vList := by
  refine copyFresh_flatMap _ _ fun l _ => ?_
  unfold vSubE
  split_ifs
  · exact copyFresh_of_forall (encL_ne_copy _)
  · exact copyFresh_measK _ _
  · exact copyFresh_of_forall fun k hk q c => by
      rw [List.mem_singleton.1 hk]
      exact vK_ne_copy l q c

/-- The copies of the locations replacing a location of the Steane EC gadget are fresh. -/
theorem copyFresh_kSub (l : ℕ) : CopyFresh (kSub l) := by
  unfold kSub
  split_ifs
  · exact (copyFresh_measK _ _).map _
  · exact (copyFresh_measK _ _).map _
  · exact (copyFresh_measK _ _).map _
  · exact copyFresh_of_forall fun k hk q c => by
      rw [List.mem_singleton.1 hk]
      exact ftK_ne_copy l q c

/-- **The copies of the EC gadget of a block of a qubit are fresh.** -/
theorem copyFresh_ecQ : CopyFresh ecQ := by
  refine copyFresh_flatMap _ _ fun l _ => ?_
  unfold kSubE
  split_ifs
  · exact copyFresh_of_forall (encL_ne_copy _)
  · exact copyFresh_of_forall (encL_ne_copy _)
  · exact copyFresh_kSub l

/-- The EC gadget of a block of bits has no copy. -/
theorem ecB_ne_copy : ∀ k ∈ ecB, ∀ q c, k ≠ WLoc.copy q c := by
  intro k hk q c e
  subst e
  simp [ecB, ecB1, xorG, majG] at hk

/-! ### The gadgets are well formed -/

variable [Fintype W]

/-! ### The tables of the gadgets of the locations -/

/-- The record bits of the verified preparation on the data wires are bits. -/
theorem mfBit_ιP (w : ECQ) : mfBit (ιP w) = ecBit w := by
  rcases w with q | q
  · simp only [ιP]
    split_ifs <;> rfl
  · rfl

omit [Fintype W] in
/-- The supports of the locations of a block placed on the block of a wire of `S`. -/
theorem supp_map_sectR_subset {S : Finset W} {w : W} (hw : w ∈ S) (k : WLoc ECQ2) :
    (k.map (Function.Embedding.sectR w ECQ2)).supp ⊆ S ×ˢ univ := by
  rw [WLoc.supp_map]
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_product.2 ⟨hw, Finset.mem_univ _⟩

omit [DecidableEq W] [Fintype W] in
/-- The bits of the next level on the block of the wire `w`. -/
theorem bit1_apply (bit : W → Bool) (w : W) (x : ECQ2) :
    (mfGad W).bit1 bit (w, x) = (bit w || mfBit x) :=
  rfl

/-- **The locations of the verified preparation on the block of a qubit** are locations of a
table for the bits of the next level. -/
theorem tabLoc_of_mem_prepG {bit : W → Bool} {q : W} (hq : bit q = false)
    {k : WLoc (W × ECQ2)} (hk : k ∈ prepG q) : TabLoc ((mfGad W).bit1 bit) k := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hk
  obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hk₁
  refine ((tabLoc_of_mem_vList hk₀).map _ mfBit_ιP).map _ fun x => ?_
  rw [Function.Embedding.sectR_apply, bit1_apply, hq, Bool.false_or]

/-- **The locations of the copy of a qubit onto a bit** are locations of a table for the bits of
the next level. -/
theorem tabLoc_of_mem_copyG {bit : W → Bool} {q c : W} (hq : bit q = false) (hc : bit c = true)
    {k : WLoc (W × ECQ2)} (hk : k ∈ copyG q c) : TabLoc ((mfGad W).bit1 bit) k := by
  simp only [copyG, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with ((⟨k₁, ⟨k₀, hk₀, rfl⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨j, i, rfl | rfl⟩) | ⟨j, rfl⟩
  · refine ((tabLoc_of_mem_vList hk₀).map _ (mfBit_ιV 0)).map _ fun x => ?_
    rw [Function.Embedding.sectR_apply, bit1_apply, hq, Bool.false_or]
  · exact tabLoc_cnot (by simp [dW, aW]) (by rw [bit1_apply, hq]; rfl)
      (by rw [bit1_apply, hq]; rfl)
  · exact tabLoc_reset (by rw [bit1_apply, hc]; rfl)
  · exact tabLoc_copy (by rw [bit1_apply, hq]; rfl) (by rw [bit1_apply, hc]; rfl)
  · refine (tabLoc_decG (bit := fun _ => true) _ _ rfl fun _ => rfl).map _ fun x => ?_
    rw [Function.Embedding.sectR_apply, bit1_apply, hc]
    rfl

/-- **The locations of the gadget of a location of the domain** are locations of a table for the
bits of the next level, or the location placed on a column of the blocks. -/
theorem tabLoc_or_col_of_mem_gadL {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit)
    {x : WLoc (W × ECQ2)} (hx : x ∈ gadL k) :
    TabLoc ((mfGad W).bit1 bit) x ∨ ∃ i, x = k.map (col i) := by
  cases k with
  | prep S ζ =>
    obtain ⟨q, rfl, -⟩ := hk.2 S ζ rfl
    rw [gadL, Finset.toList_singleton, List.flatMap_singleton] at hx
    exact Or.inl (tabLoc_of_mem_prepG (hk.1.1 q (Finset.mem_singleton_self q)) hx)
  | copy q c => exact Or.inl (tabLoc_of_mem_copyG hk.1.1 hk.1.2 hx)
  | cphase c q j =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ((tabLoc_cphase j hk.1 (-j)).map _ fun w => Bool.or_false (bit w))
  | _ =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Or.inr ⟨i, rfl⟩

/-- **The locations of the gadget of a location of the domain** are locations of a table for the
bits of the next level, or the location placed on a column of the blocks. -/
theorem mfGad_gad_cases {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    TabLoc ((mfGad W).bit1 bit) ((mfGad W).gad k l) ∨
      ∃ i, (mfGad W).gad k l = k.map (col i) := by
  change TabLoc _ ((gadL k).getD l (WLoc.idle ∅)) ∨ ∃ i, (gadL k).getD l (WLoc.idle ∅) = _
  rcases getD_mem_or (gadL k) l (WLoc.idle ∅) with h | h
  · exact tabLoc_or_col_of_mem_gadL hk h
  · rw [h]
    exact Or.inl (tabLoc_idle _)

omit [DecidableEq W] [Fintype W] in
/-- **The locations of the EC gadgets are locations of a table** for the bits of their
blocks. -/
theorem tabLoc_ec (b : Bool) (l : ℕ) :
    TabLoc (fun x => b || (mfGad W).xbit x) ((mfGad W).ec b l) := by
  cases b
  · exact tabLoc_getD (fun _ => tabLoc_of_mem_ecQ) l
  · exact tabLoc_getD (fun _ => tabLoc_of_mem_ecB) l

omit [Fintype W] in
/-- The locations of the gadget of a location act on the blocks of the wires of the
location. -/
theorem supp_subset_of_mem_gadL {k : WLoc W} {x : WLoc (W × ECQ2)} (hx : x ∈ gadL k) :
    x.supp ⊆ k.supp ×ˢ univ := by
  cases k with
  | prep S ζ =>
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k₁, -, rfl⟩ := List.mem_map.1 hx
    exact supp_map_sectR_subset (Finset.mem_toList.1 hq) _
  | copy q c =>
    simp only [gadL, copyG, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((⟨k₁, -, rfl⟩ | ⟨i, rfl⟩) | ⟨j, i, rfl | rfl⟩) | ⟨j, rfl⟩
    · exact supp_map_sectR_subset (Finset.mem_insert_self q {c}) _
    all_goals first
      | exact supp_map_sectR_subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) _
      | simp [WLoc.supp, Finset.insert_subset_iff]
  | _ =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [WLoc.supp_map]
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
    exact Finset.mem_product.2 ⟨hw, Finset.mem_univ _⟩

omit [Fintype W] in
/-- **The copies of the copy of a qubit onto a bit are fresh.** -/
theorem copyFresh_copyG (q c : W) : CopyFresh (copyG q c) :=
  ((((copyFresh_vList.map _).map _).append (copyFresh_of_forall fun x hx q' c' => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact fun e => nomatch e)).append
    (copyFresh_flatMap _ _ fun j _ => copyFresh_flatMap _ _ fun i _ => copyFresh_pair _ _)).append
    (copyFresh_of_forall fun x hx q' c' => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp [decG, WLoc.map])

omit [Fintype W] in
/-- **The copies of the gadget of a location are fresh.** -/
theorem copyFresh_gadL (k : WLoc W) : CopyFresh (gadL k) := by
  cases k with
  | prep S ζ => exact copyFresh_flatMap _ _ fun q _ => (copyFresh_vList.map _).map _
  | copy q c => exact copyFresh_copyG q c
  | _ =>
    exact copyFresh_of_forall fun x hx q c => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp [WLoc.map]

omit [DecidableEq W] [Fintype W] in
/-- The locations of the EC gadgets are well typed. -/
theorem mfGad_ec_ok (b : Bool) (l : ℕ) :
    ((mfGad W).ec b l).Ok fun x => b || (mfGad W).xbit x :=
  (tabLoc_ec b l).1

/-- The locations of the gadgets are well typed. -/
theorem mfGad_gad_ok {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).Ok ((mfGad W).bit1 bit) := by
  rcases mfGad_gad_cases hk l with h | ⟨i, h⟩
  · exact h.1
  · rw [h]
    exact WLoc.ok_map _ (fun w => Bool.or_false (bit w)) hk.1

-- The inclusion holds for every location: membership in the domain is not used.
set_option linter.unusedVariables false in
/-- The gadget of a location acts on the blocks of the wires of the location. -/
theorem mfGad_gad_supp {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).supp ⊆ k.supp ×ˢ univ := by
  change ((gadL k).getD l (WLoc.idle ∅)).supp ⊆ _
  rcases getD_mem_or (gadL k) l (WLoc.idle ∅) with h | h
  · exact supp_subset_of_mem_gadL h
  · rw [h]
    exact Finset.empty_subset _

omit [DecidableEq W] [Fintype W] in
/-- Every copy of an EC gadget writes onto a bit reset earlier in the gadget and not touched
in between. -/
theorem mfGad_ec_fresh (b : Bool) (l : ℕ) (q c : ECQ2)
    (h : (mfGad W).ec b l = WLoc.copy q c) :
    ∃ i < l, (mfGad W).ec b i = WLoc.reset c ∧
      ∀ m, i < m → m < l → c ∉ ((mfGad W).ec b m).supp := by
  cases b
  · exact copyFresh_ecQ l q c h
  · exact copyFresh_of_forall ecB_ne_copy l q c h

-- The copies of the gadget of every location are fresh: membership in the domain is not used.
set_option linter.unusedVariables false in
/-- Every copy of a gadget writes onto a bit reset earlier in the gadget and not touched in
between. -/
theorem mfGad_gad_fresh {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ)
    (q c : W × ECQ2) (h : (mfGad W).gad k l = WLoc.copy q c) :
    ∃ i < l, (mfGad W).gad k i = WLoc.reset c ∧
      ∀ m, i < m → m < l → c ∉ ((mfGad W).gad k m).supp :=
  copyFresh_gadL k l q c h

/-- **The measurement-free gadgets are well formed.** -/
theorem mfGad_wf (bit : W → Bool) : (mfGad W).WF bit (mfDom bit) where
  ec_ok := mfGad_ec_ok
  gad_ok _ hk _ l := mfGad_gad_ok hk l
  gad_supp _ hk l := mfGad_gad_supp hk l
  ec_fresh := mfGad_ec_fresh
  gad_fresh _ hk l q c h := mfGad_gad_fresh hk l q c h

/-! ### The locations of the gadgets have gadgets -/

/-- **The locations of the gadget of a location have gadgets.** -/
theorem mfGad_gad_mem_dom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    (mfGad W).gad k l ∈ mfDom ((mfGad W).bit1 bit) := by
  rcases mfGad_gad_cases hk l with h | ⟨i, h⟩
  · exact ⟨h.1, h.2.1⟩
  · rw [h]
    exact ⟨WLoc.ok_map _ (fun w => Bool.or_false (bit w)) hk.1, IsPrep0.map _ hk.2⟩

/-- **The locations of the EC gadget of a wire, placed on its block, have gadgets.** -/
theorem mfGad_ec_mem_dom (bit : W → Bool) (w : W) (l : ℕ) :
    ((mfGad W).ec (bit w) l).map (Function.Embedding.sectR w ECQ2) ∈
      mfDom ((mfGad W).bit1 bit) := by
  have h := (tabLoc_ec (W := W) (bit w) l).map (Function.Embedding.sectR w ECQ2)
    (bit' := (mfGad W).bit1 bit) fun _ => rfl
  exact ⟨h.1, h.2.1⟩

/-- A location of a gadget acts on at most as many wires as the location, or on at most `15`
wires. -/
theorem card_supp_gad_le {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) (l : ℕ) :
    ((mfGad W).gad k l).supp.card ≤ max k.supp.card 15 := by
  rcases mfGad_gad_cases hk l with h | ⟨i, h⟩
  · exact h.2.2.trans (le_max_right _ _)
  · rw [h, WLoc.supp_map, Finset.card_map]
    exact le_max_left _ _

omit [DecidableEq W] [Fintype W] in
/-- A location of an EC gadget acts on at most `15` wires. -/
theorem card_supp_ec_le (b : Bool) (l : ℕ) : ((mfGad W).ec b l).supp.card ≤ 15 :=
  (tabLoc_ec b l).2.2

end MFGad

end HilbertMB
