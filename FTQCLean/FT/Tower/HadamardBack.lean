/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.HadamardCircuit

/-!
# The gadgets of the Steane simulation in the Heisenberg picture

`FTQCLean.FT.Tower.HadamardCircuit` gives the Born rule of a circuit with Hadamard gates in the
Heisenberg picture: the Fourier transform of the record distribution at a character is the
vacuum expectation of the backward evolution `HTower.hback` of the identity. This file computes
that backward evolution, without faults, through the elementary pieces of the Steane simulation of
`FTQCLean.FT.Tower.Steane`, on blocks of seven qubits: the encoder, the preparation gadgets `P0`
and `P+`, the coupling gadget, and the transversal `CNOT`, measurement, wait and Hadamard. The
words of a block (`HTower.getU`, `HTower.getV`) are those of `FTQCLean.FT.Tower.Steane`.

## Main statements

* `HTower.hback_add`: without faults and without Hadamard gates the backward evolution is additive
  in the operator and in the character.
* `HTower.hback_split`: on programs of preparations and `CNOT`s the `X` and `Z` parts of the
  backward evolution are independent.
* `HTower.hback_blk`: a program moved to a block of a larger register.
* `HTower.hback_encList` (**the encoder**): the backward evolution through the encoder of `|0̄⟩`
  (`pol = false`) keeps an operator exactly when its `X` word is a simplex codeword (a stabilizer of
  `|0̄⟩`) and its `Z` word a Hamming codeword (`Z̄` fixes `|0̄⟩`), and then erases the block; for
  `|+̄⟩` (`pol = true`) the roles are exchanged. It is checked by kernel computation on one block.
* `HTower.hback_pList` (**`P0` and `P+`**): the same for the verified preparation gadget, with
  characters on its comparisons whose words are Hamming codewords.
* `HTower.hback_tcnot`, `HTower.hback_tmeasZ`, `HTower.hback_tmeasX`, `HTower.hback_waits`,
  `HTower.hback_thad`: the
  transversal locations act word by word; the transversal Hadamard exchanges the `X` and `Z`
  words of a block with the sign of their dot product.
* `HTower.hback_hList` (**the coupling gadget**): the logical measurement and the halves of the
  EC gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.1, 12.3 (Steane error correction and measurement), 13.1.2
(Figure 13.3, verification of `|0̄⟩`).
-/

open Finset

namespace HTower

open CSSTower

/-! ### Words of blocks -/

theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

section Words

variable {B : Type} [DecidableEq B]

/-- The `X` word of the block `b` of a signed Pauli operator. -/
def getU (w : HV (B × Fin 7)) (b : B) : W7 := fun i => w.2.1 (b, i)

/-- The `Z` word of the block `b` of a signed Pauli operator. -/
def getV (w : HV (B × Fin 7)) (b : B) : W7 := fun i => w.2.2 (b, i)

omit [DecidableEq B] in
@[simp] theorem getU_mk (s : Bool) (u v : B × Fin 7 → Bool) (b : B) :
    getU (s, u, v) b = fun i => u (b, i) := rfl

omit [DecidableEq B] in
@[simp] theorem getV_mk (s : Bool) (u v : B × Fin 7 → Bool) (b : B) :
    getV (s, u, v) b = fun i => v (b, i) := rfl

/-- A bit vector with the block `b` overwritten by the word `y`. -/
def setW (x : B × Fin 7 → Bool) (b : B) (y : W7) : B × Fin 7 → Bool :=
  fun p => if p.1 = b then y p.2 else x p

@[simp] theorem setW_same (x : B × Fin 7 → Bool) (b : B) (y : W7) (i : Fin 7) :
    setW x b y (b, i) = y i := by simp [setW]

@[simp] theorem setW_other (x : B × Fin 7 → Bool) {b b' : B} (h : b' ≠ b) (y : W7) (i : Fin 7) :
    setW x b y (b', i) = x (b', i) := by simp [setW, h]

theorem setW_self (x : B × Fin 7 → Bool) (b : B) : setW x b (fun i => x (b, i)) = x := by
  funext p
  by_cases h : p.1 = b
  · obtain ⟨p1, p2⟩ := p
    simp only at h
    subst h
    simp [setW]
  · simp [setW, h]

theorem setW_setW (x : B × Fin 7 → Bool) (b : B) (y y' : W7) :
    setW (setW x b y) b y' = setW x b y' := by
  funext p
  by_cases h : p.1 = b <;> simp [setW, h]

theorem setW_update (x : B × Fin 7 → Bool) (b : B) (y : W7) (i : Fin 7) (c : Bool) :
    setW x b (Function.update y i c) = Function.update (setW x b y) (b, i) c := by
  funext p
  obtain ⟨p1, p2⟩ := p
  simp only [setW, Function.update_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end Words

/-! ### The backward evolution without faults -/

section Zero

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem hback_zero_cons (β had a : L → Bool) (x : L × Op Q) (P : List (L × Op Q)) (W : HW Q) :
    hback β had a 0 (x :: P) W =
      (hback β had a 0 P W).bind (hbase (β x.1) (had x.1) (a x.1) x.2) := by
  rw [hback_cons]
  congr 1
  funext w
  rw [Pi.zero_apply, hstep_zero]

theorem hback_sign (β had a : L → Bool) (P : List (L × Op Q)) (s : Bool) (u v : Q → Bool) :
    hback β had a 0 P (some (s, u, v)) = hshift s (hback β had a 0 P (some (false, u, v))) := by
  rw [← hback_shift]
  simp [hshift]

/-! ### Programs of preparations and `CNOT`s -/

/-- The locations whose backward evolution does not mix the `X` and `Z` parts and creates no
sign: preparations and `CNOT`s. -/
def IsPC : Op Q → Prop
  | .prep _ => True
  | .cnot _ _ _ => True
  | _ => False

/-- Two partial operators combined: the `X` part of the first, the `Z` part of the second. -/
def hcomb (s : Bool) : HW Q → HW Q → HW Q
  | some a, some b => some (s, a.2.1, b.2.2)
  | _, _ => none

omit [Fintype Q] in
theorem update_zero_false (q : Q) : Function.update (0 : Q → Bool) q false = 0 := by
  funext p
  by_cases h : p = q
  · subst h; simp; rfl
  · simp [h]

omit [Fintype Q] [DecidableEq Q] in
theorem hcomb_none_right (s : Bool) (X : HW Q) : hcomb s X none = none := by
  cases X <;> rfl

omit [Fintype Q] in
theorem hbase_split (b h c : Bool) {op : Op Q} (hop : IsPC op) (s : Bool) (u v : Q → Bool) :
    hbase b h c op (s, u, v) = hcomb s (hbase b h c op (s, u, 0)) (hbase b h c op (s, 0, v)) ∧
      (∀ w, hbase b h c op (s, u, 0) = some w → w = (s, w.2.1, 0)) ∧
      (∀ w, hbase b h c op (s, 0, v) = some w → w = (s, 0, w.2.2)) := by
  cases op with
  | prep q =>
    cases b
    · cases hu : u q <;>
        simp [hbase, hcomb, hu, update_zero_false]
    · cases hv : v q <;>
        simp [hbase, hcomb, hv, update_zero_false]
  | cnot x y hxy =>
    cases b <;> simp only [hbase, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] <;>
      refine ⟨by simp [hcomb], fun w hw => ?_, fun w hw => ?_⟩ <;> cases hw <;> simp
  | meas q => exact absurd hop id
  | wait q => exact absurd hop id

/-- **On programs of preparations and `CNOT`s the `X` and `Z` parts evolve separately.** -/
theorem hback_split (β had a : L → Bool) (P : List (L × Op Q)) (hP : ∀ x ∈ P, IsPC x.2)
    (s : Bool) (u v : Q → Bool) :
    hback β had a 0 P (some (s, u, v)) =
      hcomb s (hback β had a 0 P (some (s, u, 0))) (hback β had a 0 P (some (s, 0, v))) ∧
    (∀ w, hback β had a 0 P (some (s, u, 0)) = some w → w = (s, w.2.1, 0)) ∧
    (∀ w, hback β had a 0 P (some (s, 0, v)) = some w → w = (s, 0, w.2.2)) := by
  induction P with
  | nil => exact ⟨rfl, fun w hw => by cases hw; rfl, fun w hw => by cases hw; rfl⟩
  | cons x P ih =>
    obtain ⟨e, hA, hB⟩ := ih fun y hy => hP y (List.mem_cons_of_mem _ hy)
    have hx := hP x List.mem_cons_self
    simp only [hback_zero_cons]
    rw [e]
    have shB : ∀ w, (hback β had a 0 P (some (s, 0, v))).bind
        (hbase (β x.1) (had x.1) (a x.1) x.2) = some w → w = (s, 0, w.2.2) := by
      intro w hw
      cases hB' : hback β had a 0 P (some (s, 0, v)) with
      | none => rw [hB'] at hw; cases hw
      | some wB =>
        rw [hB', Option.bind_some, hB wB hB'] at hw
        exact (hbase_split _ _ _ hx s 0 wB.2.2).2.2 w hw
    have shA : ∀ w, (hback β had a 0 P (some (s, u, 0))).bind
        (hbase (β x.1) (had x.1) (a x.1) x.2) = some w → w = (s, w.2.1, 0) := by
      intro w hw
      cases hA' : hback β had a 0 P (some (s, u, 0)) with
      | none => rw [hA'] at hw; cases hw
      | some wA =>
        rw [hA', Option.bind_some, hA wA hA'] at hw
        exact (hbase_split _ _ _ hx s wA.2.1 0).2.1 w hw
    refine ⟨?_, shA, shB⟩
    cases hA' : hback β had a 0 P (some (s, u, 0)) with
    | none => rfl
    | some wA =>
      cases hB' : hback β had a 0 P (some (s, 0, v)) with
      | none =>
        simp only [hcomb, Option.bind_none, Option.bind_some]
        exact (hcomb_none_right _ _).symm
      | some wB =>
        simp only [hcomb, Option.bind_some]
        rw [hA wA hA', hB wB hB']
        exact (hbase_split (β x.1) (had x.1) (a x.1) hx s wA.2.1 wB.2.2).1

end Zero

/-! ### Moving a program to a block -/

section Blk

variable {B L₁ L : Type} [Fintype B] [DecidableEq B] [DecidableEq L]

omit [Fintype B] [DecidableEq L] in
theorem hbase_map (b h c : Bool) (blk : B) (op : Op (Fin 7)) (s : Bool)
    (u v : B × Fin 7 → Bool) :
    hbase b h c (op.map (fun i => (blk, i)) (pair_injective blk)) (s, u, v) =
      (hbase b h c op (s, fun i => u (blk, i), fun i => v (blk, i))).map
        (fun w => (w.1, setW u blk w.2.1, setW v blk w.2.2)) := by
  have su := setW_self u blk
  have sv := setW_self v blk
  cases op with
  | prep q =>
    cases b <;> simp only [hbase, Op.map, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      simp [setW_update, su, sv]
  | cnot x y hxy =>
    cases b <;> simp only [hbase, Op.map, Bool.false_eq_true, ↓reduceIte] <;>
      simp [setW_update, su, sv]
  | meas q =>
    cases b <;> simp only [hbase, Op.map, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      simp [setW_update, su, sv]
  | wait q =>
    cases h <;> simp only [hbase, Op.map, Bool.false_eq_true, ↓reduceIte] <;>
      simp [setW_update, su, sv]

omit [DecidableEq L] in
/-- **A program moved to the block `blk`** (and to new labels): its backward evolution changes
only that block, as the original program on the words of the block. -/
theorem hback_blk (blk : B) (lab : L₁ → L) (P : List (L₁ × Op (Fin 7))) (β had a : L → Bool)
    (s : Bool) (u v : B × Fin 7 → Bool) :
    hback β had a 0 (P.map fun x => (lab x.1, x.2.map (fun i => (blk, i)) (pair_injective blk)))
        (some (s, u, v)) =
      (hback (β ∘ lab) (had ∘ lab) (a ∘ lab) 0 P
        (some (s, fun i => u (blk, i), fun i => v (blk, i)))).map
          (fun w => (w.1, setW u blk w.2.1, setW v blk w.2.2)) := by
  induction P with
  | nil => simp [hback_nil, setW_self]
  | cons x P ih =>
    rw [List.map_cons, hback_zero_cons, hback_zero_cons, ih]
    cases hback (β ∘ lab) (had ∘ lab) (a ∘ lab) 0 P (some (s, fun i => u (blk, i),
      fun i => v (blk, i))) with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.bind_some, Function.comp_apply]
      rw [hbase_map]
      simp only [setW_same, setW_setW, Prod.mk.eta]

end Blk

/-! ### The encoder -/

section Enc

/-- The `X` word of an operator kept by the encoder of polarity `pol`: a simplex codeword for
`|0̄⟩`, a Hamming codeword for `|+̄⟩`. -/
def okX (pol : Bool) (x : W7) : Prop := if pol then syn x = 0 else Exact x 0

/-- The `Z` word of an operator kept by the encoder of polarity `pol`. -/
def okZ (pol : Bool) (z : W7) : Prop := if pol then Exact z 0 else syn z = 0

instance (pol : Bool) (x : W7) : Decidable (okX pol x) := by unfold okX; infer_instance

instance (pol : Bool) (z : W7) : Decidable (okZ pol z) := by unfold okZ; infer_instance

set_option maxRecDepth 20000 in
theorem encX (pol : Bool) : ∀ x : Fin 7 → Bool,
    hback (fun e => pol + encBasis e) (fun _ => false) (fun _ => false) 0 encProgL
      (some (false, x, 0)) = if okX pol x then some (false, 0, 0) else none := by
  cases pol <;> decide +kernel

set_option maxRecDepth 20000 in
theorem encZ (pol : Bool) : ∀ z : Fin 7 → Bool,
    hback (fun e => pol + encBasis e) (fun _ => false) (fun _ => false) 0 encProgL
      (some (false, 0, z)) = if okZ pol z then some (false, 0, 0) else none := by
  cases pol <;> decide +kernel

theorem isPC_encProgL : ∀ x ∈ encProgL, IsPC x.2 := by
  intro x hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  rcases e with i | j <;> trivial

/-- **The encoder in the Heisenberg picture, on its own block.** -/
theorem encBack (pol s : Bool) (x z : Fin 7 → Bool) :
    hback (fun e => pol + encBasis e) (fun _ => false) (fun _ => false) 0 encProgL
      (some (s, x, z)) = if okX pol x ∧ okZ pol z then some (s, 0, 0) else none := by
  rw [hback_sign, (hback_split _ _ _ _ isPC_encProgL false x z).1, encX, encZ]
  by_cases hx : okX pol x <;> by_cases hz : okZ pol z <;> simp [hx, hz, hcomb, hshift]

end Enc

section PCcongr

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem hbase_pc (b h h' c c' : Bool) {op : Op Q} (hop : IsPC op) (w : HV Q) :
    hbase b h c op w = hbase b h' c' op w := by
  cases op with
  | prep q => rfl
  | cnot x y _ => rfl
  | meas q => exact absurd hop id
  | wait q => exact absurd hop id

/-- On programs of preparations and `CNOT`s the flags and the characters do not matter. -/
theorem hback_pc (β had had' a a' : L → Bool) (P : List (L × Op Q)) (hP : ∀ x ∈ P, IsPC x.2)
    (W : HW Q) : hback β had a 0 P W = hback β had' a' 0 P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [hback_zero_cons, hback_zero_cons, ih fun y hy => hP y (List.mem_cons_of_mem _ hy)]
    congr 1
    funext w
    exact hbase_pc _ _ _ _ _ (hP x List.mem_cons_self) w

end PCcongr

section EncBlk

variable {B L : Type} [Fintype B] [DecidableEq B]

/-- **The encoder on the copy `c`**: it keeps an operator exactly when the words of the block
`blk c` pass `okX`, `okZ`, and then erases the block. -/
theorem hback_encList (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (c : Fin 3) (β had a : L → Bool)
    (hβ : ∀ e, β (lab (Sum.inl (c, e))) = pol + encBasis e) (w : HV (B × Fin 7)) :
    hback β had a 0 (encList blk hblk lab c) (some w) =
      if okX pol (getU w (blk c)) ∧ okZ pol (getV w (blk c)) then
        some (w.1, setW w.2.1 (blk c) 0, setW w.2.2 (blk c) 0)
      else none := by
  obtain ⟨s, u, v⟩ := w
  rw [encList_eq, List.map_map]
  have e1 := hback_blk (blk c) (fun e : EncLoc => lab (Sum.inl (c, e))) encProgL β had a s u v
  simp only [Function.comp_def] at e1
  rw [show ((fun x : L × Op (Fin 7) => (x.1, x.2.map (fun i => (blk c, i))
      (pair_injective (blk c)))) ∘ fun x : EncLoc × Op (Fin 7) => (lab (Sum.inl (c, x.1)), x.2)) =
      fun x => (lab (Sum.inl (c, x.1)), x.2.map (fun i => (blk c, i)) (pair_injective (blk c)))
      from rfl, e1]
  have hβ' : (fun e : EncLoc => β (lab (Sum.inl (c, e)))) = fun e => pol + encBasis e :=
    funext hβ
  rw [hβ', hback_pc _ _ (fun _ => false) _ (fun _ => false) _ isPC_encProgL, encBack]
  have e2 : getU (s, u, v) (blk c) = fun i => u (blk c, i) := rfl
  have e3 : getV (s, u, v) (blk c) = fun i => v (blk c, i) := rfl
  rw [e2, e3]
  by_cases h : (okX pol fun i => u (blk c, i)) ∧ okZ pol fun i => v (blk c, i)
  · simp only [h, and_self, ↓reduceIte, Option.map_some]
  · simp only [h, ↓reduceIte, Option.map_none]

end EncBlk

/-! ### Transversal locations -/

section Trans

variable {B L : Type} [Fintype B] [DecidableEq B]

/-- The transversal `CNOT` between the blocks `x` and `y` on the positions `is` (control `x` for
the basis `false`, control `y` for the basis `true`), on bit vectors: the `X` part. -/
def tcU (bb : Bool) (x y : B) (is : List (Fin 7)) (u : B × Fin 7 → Bool) : B × Fin 7 → Bool :=
  fun p => if p.2 ∈ is then
    (if bb then (if p.1 = x then u p + u (y, p.2) else u p)
      else (if p.1 = y then u p + u (x, p.2) else u p))
  else u p

/-- The transversal `CNOT`: the `Z` part (the roles of the blocks exchanged). -/
def tcV (bb : Bool) (x y : B) (is : List (Fin 7)) (v : B × Fin 7 → Bool) : B × Fin 7 → Bool :=
  tcU (!bb) x y is v

theorem hback_tcnot_aux (bb : Bool) (x y : B) (hxy : x ≠ y) (lab : Fin 7 → L)
    (β had χ : L → Bool) (hβ : ∀ i, β (lab i) = bb) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (w : HV (B × Fin 7)),
      hback β had χ 0 (is.map fun i => (lab i, .cnot (x, i) (y, i)
          fun h => hxy (congrArg Prod.fst h))) (some w) =
        some (w.1, tcU bb x y is w.2.1, tcV bb x y is w.2.2)
  | [], _, w => by
    have e : ∀ (b : Bool) (u : B × Fin 7 → Bool), tcU b x y [] u = u :=
      fun b u => funext fun p => by simp [tcU]
    simp [hback_nil, tcV, e]
  | i :: is, hnd, w => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, hback_zero_cons, hback_tcnot_aux bb x y hxy lab β had χ hβ is hnd.2 w,
      Option.bind_some, hβ]
    have hyx : y ≠ x := Ne.symm hxy
    cases bb <;> simp only [hbase, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and] <;> refine ⟨?_, ?_⟩ <;> funext p <;> obtain ⟨p1, p2⟩ := p <;>
      simp only [tcU, tcV, Function.update_apply, Prod.mk.injEq, List.mem_cons, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnd.1] <;>
      by_cases h2 : p2 = i <;> by_cases h1 : p1 = x <;> by_cases h1' : p1 = y <;>
      simp_all

/-- **The transversal `CNOT`** from the block `x` (basis `false`; from `y` with the basis
`true`): the target's `X` word receives the control's, the control's `Z` word the target's. -/
theorem hback_tcnot (bb : Bool) (x y : B) (hxy : x ≠ y) (lab : Fin 7 → L)
    (β had χ : L → Bool) (hβ : ∀ i, β (lab i) = bb) (s : Bool) (u v : B × Fin 7 → Bool) :
    hback β had χ 0 ((List.finRange 7).map fun i => (lab i, .cnot (x, i) (y, i)
        fun h => hxy (congrArg Prod.fst h))) (some (s, u, v)) =
      if bb then some (s, setW u x (fun i => u (x, i) + u (y, i)),
        setW v y (fun i => v (y, i) + v (x, i)))
      else some (s, setW u y (fun i => u (y, i) + u (x, i)),
        setW v x (fun i => v (x, i) + v (y, i))) := by
  rw [hback_tcnot_aux bb x y hxy lab β had χ hβ _ (List.nodup_finRange 7)]
  have hyx : y ≠ x := Ne.symm hxy
  cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
    true_and] <;> refine ⟨?_, ?_⟩ <;> funext p <;> obtain ⟨p1, p2⟩ := p <;>
    simp only [tcV, tcU, setW, List.mem_finRange, ↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.false_eq_true] <;> by_cases h1 : p1 = x <;> by_cases h2 : p1 = y <;> simp_all

/-- The transversal measurement of the block `x` on the positions `is`: the word that receives
the characters. -/
def tmW (x : B) (lab : Fin 7 → L) (χ : L → Bool) (is : List (Fin 7))
    (u : B × Fin 7 → Bool) : B × Fin 7 → Bool :=
  fun p => if decide (p.2 ∈ is) && decide (p.1 = x) then u p + χ (lab p.2) else u p

omit [Fintype B] in
theorem tmW_nil (x : B) (lab : Fin 7 → L) (χ : L → Bool) (u : B × Fin 7 → Bool) :
    tmW x lab χ [] u = u := funext fun p => by simp [tmW]

omit [Fintype B] in
theorem tmW_cons (x : B) (lab : Fin 7 → L) (χ : L → Bool) {i : Fin 7} {is : List (Fin 7)}
    (hi : i ∉ is) (u : B × Fin 7 → Bool) :
    tmW x lab χ (i :: is) u =
      Function.update (tmW x lab χ is u) (x, i) (tmW x lab χ is u (x, i) + χ (lab i)) := by
  funext p
  obtain ⟨p1, p2⟩ := p
  simp only [tmW, Function.update_apply, Prod.mk.injEq, List.mem_cons]
  by_cases h1 : p1 = x <;> by_cases h2 : p2 = i <;> simp_all

/-- **The transversal `Z` measurement** of the block `x` with the characters `χ`: it keeps an
operator exactly when its `X` word on `x` vanishes, and multiplies by `Z^χ`. -/
theorem hback_tmeasZ_aux (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hβ : ∀ i, β (lab i) = false) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (s : Bool) (u v : B × Fin 7 → Bool),
      hback β had χ 0 (is.map fun i => (lab i, .meas (x, i))) (some (s, u, v)) =
        if ∀ i ∈ is, u (x, i) = false then some (s, u, tmW x lab χ is v) else none
  | [], _, s, u, v => by simp [hback_nil, tmW_nil]
  | i :: is, hnd, s, u, v => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, hback_zero_cons, hback_tmeasZ_aux x lab β had χ hβ is hnd.2 s u v, hβ]
    by_cases hall : ∀ j ∈ is, u (x, j) = false
    · rw [ite_of_pos hall, Option.bind_some]
      simp only [hbase, Bool.false_eq_true]
      cases hk : u (x, i)
      · have : ∀ j ∈ i :: is, u (x, j) = false := fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hk
          · exact hall j hj
        rw [ite_of_pos this, tmW_cons x lab χ hnd.1]
        simp
      · have : ¬ ∀ j ∈ i :: is, u (x, j) = false := fun h => by
          simpa [hk] using h i List.mem_cons_self
        rw [ite_of_neg this]
        simp
    · have : ¬ ∀ j ∈ i :: is, u (x, j) = false := fun h =>
        hall fun j hj => h j (List.mem_cons_of_mem _ hj)
      rw [ite_of_neg hall, ite_of_neg this]
      rfl

/-- **The transversal `X` measurement** of the block `x` with the characters `χ`. -/
theorem hback_tmeasX_aux (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hβ : ∀ i, β (lab i) = true) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (s : Bool) (u v : B × Fin 7 → Bool),
      hback β had χ 0 (is.map fun i => (lab i, .meas (x, i))) (some (s, u, v)) =
        if ∀ i ∈ is, v (x, i) = false then some (s, tmW x lab χ is u, v) else none
  | [], _, s, u, v => by simp [hback_nil, tmW_nil]
  | i :: is, hnd, s, u, v => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, hback_zero_cons, hback_tmeasX_aux x lab β had χ hβ is hnd.2 s u v, hβ]
    by_cases hall : ∀ j ∈ is, v (x, j) = false
    · rw [ite_of_pos hall, Option.bind_some]
      simp only [hbase]
      cases hk : v (x, i)
      · have : ∀ j ∈ i :: is, v (x, j) = false := fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hk
          · exact hall j hj
        rw [ite_of_pos this, tmW_cons x lab χ hnd.1]
        simp
      · have : ¬ ∀ j ∈ i :: is, v (x, j) = false := fun h => by
          simpa [hk] using h i List.mem_cons_self
        rw [ite_of_neg this]
        simp
    · have : ¬ ∀ j ∈ i :: is, v (x, j) = false := fun h =>
        hall fun j hj => h j (List.mem_cons_of_mem _ hj)
      rw [ite_of_neg hall, ite_of_neg this]
      rfl

omit [Fintype B] in
theorem tmW_finRange (x : B) (lab : Fin 7 → L) (χ : L → Bool) (u : B × Fin 7 → Bool) :
    tmW x lab χ (List.finRange 7) u = setW u x (fun i => u (x, i) + χ (lab i)) := by
  funext p
  obtain ⟨p1, p2⟩ := p
  by_cases h : p1 = x
  · subst h; simp [tmW, setW]
  · simp [tmW, setW, h]

theorem forall_finRange_iff (f : Fin 7 → Bool) :
    (∀ i ∈ List.finRange 7, f i = false) ↔ f = 0 := by
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; rw [h]; rfl

/-- **The transversal `Z` measurement**, on words. -/
theorem hback_tmeasZ (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hβ : ∀ i, β (lab i) = false) (s : Bool) (u v : B × Fin 7 → Bool) :
    hback β had χ 0 ((List.finRange 7).map fun i => (lab i, .meas (x, i))) (some (s, u, v)) =
      if (fun i => u (x, i)) = 0 then some (s, u, setW v x (fun i => v (x, i) + χ (lab i)))
      else none := by
  rw [hback_tmeasZ_aux x lab β had χ hβ _ (List.nodup_finRange 7), tmW_finRange]
  exact if_congr (forall_finRange_iff _) rfl rfl

/-- **The transversal `X` measurement**, on words. -/
theorem hback_tmeasX (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hβ : ∀ i, β (lab i) = true) (s : Bool) (u v : B × Fin 7 → Bool) :
    hback β had χ 0 ((List.finRange 7).map fun i => (lab i, .meas (x, i))) (some (s, u, v)) =
      if (fun i => v (x, i)) = 0 then some (s, setW u x (fun i => u (x, i) + χ (lab i)), v)
      else none := by
  rw [hback_tmeasX_aux x lab β had χ hβ _ (List.nodup_finRange 7), tmW_finRange]
  exact if_congr (forall_finRange_iff _) rfl rfl

/-- Waits without Hadamard flag do nothing in the Heisenberg picture (without faults). -/
theorem hback_waits {Q : Type} [Fintype Q] [DecidableEq Q] (β had χ : L → Bool)
    (P : List (L × Op Q)) (hP : ∀ x ∈ P, ∃ q, x.2 = .wait q) (hh : ∀ x ∈ P, had x.1 = false)
    (W : HW Q) : hback β had χ 0 P W = W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [hback_zero_cons, ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (fun y hy => hh y (List.mem_cons_of_mem _ hy))]
    obtain ⟨q, hq⟩ := hP x List.mem_cons_self
    rw [hq, hh x List.mem_cons_self]
    cases W <;> rfl

/-- The transversal Hadamard on the positions `is`. -/
def thU (x : B) (is : List (Fin 7)) (u v : B × Fin 7 → Bool) : B × Fin 7 → Bool :=
  fun p => if decide (p.2 ∈ is) && decide (p.1 = x) then v p else u p

theorem hback_thad_aux (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hh : ∀ i, had (lab i) = true) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (s : Bool) (u v : B × Fin 7 → Bool),
      hback β had χ 0 (is.map fun i => (lab i, .wait (x, i))) (some (s, u, v)) =
        some (s + (is.map fun i => u (x, i) * v (x, i)).sum, thU x is u v, thU x is v u)
  | [], _, s, u, v => by
    have e : ∀ u v : B × Fin 7 → Bool, thU x [] u v = u := fun u v => funext fun p => by
      simp [thU]
    simp [hback_nil, e]
  | i :: is, hnd, s, u, v => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, hback_zero_cons, hback_thad_aux x lab β had χ hh is hnd.2 s u v,
      Option.bind_some, hh]
    have hu : thU x is u v (x, i) = u (x, i) := by simp [thU, hnd.1]
    have hv : thU x is v u (x, i) = v (x, i) := by simp [thU, hnd.1]
    simp only [hbase, ↓reduceIte, hu, hv, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, bool_and_eq_mul]
      ring
    · funext p
      obtain ⟨p1, p2⟩ := p
      simp only [thU, Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases h1 : p1 = x <;> by_cases h2 : p2 = i <;> simp_all
    · funext p
      obtain ⟨p1, p2⟩ := p
      simp only [thU, Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases h1 : p1 = x <;> by_cases h2 : p2 = i <;> simp_all

/-- **The transversal Hadamard**: it exchanges the `X` and `Z` words of the block, with the sign
of their dot product. -/
theorem hback_thad (x : B) (lab : Fin 7 → L) (β had χ : L → Bool)
    (hh : ∀ i, had (lab i) = true) (s : Bool) (u v : B × Fin 7 → Bool) :
    hback β had χ 0 ((List.finRange 7).map fun i => (lab i, .wait (x, i))) (some (s, u, v)) =
      some (s + (fun i => u (x, i)) ⬝ᵥ (fun i => v (x, i)),
        setW u x (fun i => v (x, i)), setW v x (fun i => u (x, i))) := by
  rw [hback_thad_aux x lab β had χ hh _ (List.nodup_finRange 7)]
  have e : ∀ u v : B × Fin 7 → Bool, thU x (List.finRange 7) u v =
      setW u x (fun i => v (x, i)) := fun u v => by
    funext p
    obtain ⟨p1, p2⟩ := p
    by_cases h : p1 = x
    · subst h; simp [thU, setW]
    · simp [thU, setW, h]
  rw [e, e, dotProduct, Fin.sum_univ_def]

end Trans

/-! ### The preparation gadgets `P0` and `P+` -/

section P

variable {B L : Type} [Fintype B] [DecidableEq B]

/-- A bit vector with the words `a c` on the three copies `blk c`. -/
def st3 (blk : Fin 3 → B) (u₀ : B × Fin 7 → Bool) (a : Fin 3 → W7) : B × Fin 7 → Bool :=
  fun p => if p.1 = blk 0 then a 0 p.2 else if p.1 = blk 1 then a 1 p.2
    else if p.1 = blk 2 then a 2 p.2 else u₀ p

omit [Fintype B] in
theorem st3_blk {blk : Fin 3 → B} (hblk : Function.Injective blk) (u₀ : B × Fin 7 → Bool)
    (a : Fin 3 → W7) (c : Fin 3) (i : Fin 7) : st3 blk u₀ a (blk c, i) = a c i := by
  have h01 : blk 0 ≠ blk 1 := fun h => by simpa using hblk h
  have h02 : blk 0 ≠ blk 2 := fun h => by simpa using hblk h
  have h12 : blk 1 ≠ blk 2 := fun h => by simpa using hblk h
  fin_cases c <;> simp [st3, h01.symm, h02.symm, h12.symm]

omit [Fintype B] in
theorem setW_st3 {blk : Fin 3 → B} (hblk : Function.Injective blk) (u₀ : B × Fin 7 → Bool)
    (a : Fin 3 → W7) (c : Fin 3) (y : W7) :
    setW (st3 blk u₀ a) (blk c) y = st3 blk u₀ (Function.update a c y) := by
  funext p
  obtain ⟨p1, p2⟩ := p
  by_cases h : ∃ c', p1 = blk c'
  · obtain ⟨c', rfl⟩ := h
    rw [st3_blk hblk]
    by_cases hc : c' = c
    · subst hc; simp
    · simp [setW, (hblk.ne hc), Function.update_of_ne hc, st3_blk hblk]
  · push Not at h
    have hc : p1 ≠ blk c := h c
    simp [setW, hc, st3, h 0, h 1, h 2]

omit [Fintype B] in
theorem st3_eq {blk : Fin 3 → B} (hblk : Function.Injective blk) (u : B × Fin 7 → Bool) :
    st3 blk u (fun c i => u (blk c, i)) = u := by
  funext p
  obtain ⟨p1, p2⟩ := p
  by_cases h : ∃ c', p1 = blk c'
  · obtain ⟨c', rfl⟩ := h
    rw [st3_blk hblk]
  · push Not at h
    simp [st3, h 0, h 1, h 2]

omit [Fintype B] in
theorem st3_words {blk : Fin 3 → B} (hblk : Function.Injective blk) (u₀ : B × Fin 7 → Bool)
    (a : Fin 3 → W7) (c : Fin 3) : (fun i => st3 blk u₀ a (blk c, i)) = a c :=
  funext fun i => st3_blk hblk u₀ a c i

/-- The state of the backward evolution through `P0`: the three copies carry the words `a`
(`X`) and `b` (`Z`). -/
abbrev pst (blk : Fin 3 → B) (s : Bool) (u v : B × Fin 7 → Bool) (a b : Fin 3 → W7) :
    HW (B × Fin 7) :=
  some (s, st3 blk u a, st3 blk v b)

theorem hback_cmpM (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (β had χ : L → Bool) (hβ : ∀ p, β (lab p) = pol + p0Basis p) (j : Fin 2)
    (s : Bool) (u v : B × Fin 7 → Bool) (a b : Fin 3 → W7) :
    hback β had χ 0 (cmpM blk lab j) (pst blk s u v a b) =
      if pol then (if b j.succ = 0 then pst blk s u v
          (Function.update a j.succ (a j.succ + fun i => χ (lab (Sum.inr (j, true, i))))) b
        else none)
      else (if a j.succ = 0 then pst blk s u v a
          (Function.update b j.succ (b j.succ + fun i => χ (lab (Sum.inr (j, true, i)))))
        else none) := by
  cases pol
  · rw [cmpM, hback_tmeasZ (blk j.succ) (fun i => lab (Sum.inr (j, true, i))) β had χ
      (fun i => hβ_cmp hβ j true i)]
    simp only [st3_blk hblk, setW_st3 hblk, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [cmpM, hback_tmeasX (blk j.succ) (fun i => lab (Sum.inr (j, true, i))) β had χ
      (fun i => hβ_cmp hβ j true i)]
    simp only [st3_blk hblk, setW_st3 hblk, ↓reduceIte]
    rfl

theorem hback_cmpC (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (β had χ : L → Bool) (hβ : ∀ p, β (lab p) = pol + p0Basis p) (j : Fin 2)
    (s : Bool) (u v : B × Fin 7 → Bool) (a b : Fin 3 → W7) :
    hback β had χ 0 (cmpC blk hblk lab j) (pst blk s u v a b) =
      if pol then pst blk s u v (Function.update a 0 (a 0 + a j.succ))
        (Function.update b j.succ (b j.succ + b 0))
      else pst blk s u v (Function.update a j.succ (a j.succ + a 0))
        (Function.update b 0 (b 0 + b j.succ)) := by
  have hne : blk 0 ≠ blk j.succ := fun h => Fin.succ_ne_zero j (hblk h).symm
  rw [cmpC, hback_tcnot pol (blk 0) (blk j.succ) hne _ β had χ (fun i => hβ_cmp hβ j false i)]
  cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, st3_blk hblk, setW_st3 hblk] <;> rfl

theorem hback_enc_st (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (β had χ : L → Bool) (hβ : ∀ p, β (lab p) = pol + p0Basis p) (c : Fin 3)
    (s : Bool) (u v : B × Fin 7 → Bool) (a b : Fin 3 → W7) :
    hback β had χ 0 (encList blk hblk lab c) (pst blk s u v a b) =
      if okX pol (a c) ∧ okZ pol (b c) then
        pst blk s u v (Function.update a c 0) (Function.update b c 0)
      else none := by
  rw [pst, hback_encList pol blk hblk lab c β had χ (fun e => hβ _), getU_mk, getV_mk,
    st3_words hblk, st3_words hblk]
  simp only [setW_st3 hblk]

theorem hback_ite {Q : Type} [Fintype Q] [DecidableEq Q] (β had a : L → Bool)
    (P : List (L × Op Q)) (c : Prop) [Decidable c] (X : HW Q) :
    hback β had a 0 P (if c then X else none) = if c then hback β had a 0 P X else none := by
  split_ifs
  · rfl
  · exact hback_none _ _ _ _ _

theorem bool_zero_eq_false : (0 : Bool) = false := rfl

theorem okZ_false_add {z w : W7} (hw : syn w = 0) : okZ false (z + w) ↔ okZ false z := by
  simp only [okZ, Bool.false_eq_true, ↓reduceIte, syn_add, hw, add_zero]

theorem okX_true_add {x w : W7} (hw : syn w = 0) : okX true (x + w) ↔ okX true x := by
  simp only [okX, ↓reduceIte, syn_add, hw, add_zero]

/-- **`P0` (`pol = false`) and `P+` (`pol = true`) in the Heisenberg picture**, with characters on
the comparisons whose words are Hamming codewords: the gadget keeps an operator acting on its
output copy only exactly when its words there pass `okX`, `okZ`, and then erases it. -/
theorem hback_pList (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (β had χ : L → Bool) (hβ : ∀ p, β (lab p) = pol + p0Basis p)
    (hχ : ∀ j : Fin 2, syn (fun i => χ (lab (Sum.inr (j, true, i)))) = 0) (s : Bool)
    (u v : B × Fin 7 → Bool) (a b : Fin 3 → W7) (ha1 : a 1 = 0) (ha2 : a 2 = 0) (hb1 : b 1 = 0)
    (hb2 : b 2 = 0) :
    hback β had χ 0 (pList blk hblk lab) (pst blk s u v a b) =
      if okX pol (a 0) ∧ okZ pol (b 0) then pst blk s u v 0 0 else none := by
  have hw0 : okZ false (fun i => χ (lab (Sum.inr (0, true, i)))) := hχ 0
  have hw1 : okZ false (fun i => χ (lab (Sum.inr (1, true, i)))) := hχ 1
  have hx0 : okX true (fun i => χ (lab (Sum.inr (0, true, i)))) := hχ 0
  have hx1 : okX true (fun i => χ (lab (Sum.inr (1, true, i)))) := hχ 1
  have hzero : ∀ f : Fin 3 → W7, f 0 = 0 → f 1 = 0 → f 2 = 0 → f = 0 := fun f e0 e1 e2 => by
    funext c; fin_cases c <;> assumption
  rw [pList_eq]
  simp only [hback_append]
  cases pol
  · rw [hback_cmpM false blk hblk lab β had χ hβ 1]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.succ_one_eq_two, ha2]
    rw [hback_cmpC false blk hblk lab β had χ hβ 1]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.succ_one_eq_two]
    rw [hback_cmpM false blk hblk lab β had χ hβ 0]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.succ_zero_eq_one, Function.update_apply,
      ha1, Fin.reduceEq, one_ne_zero]
    rw [hback_cmpC false blk hblk lab β had χ hβ 0]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.succ_zero_eq_one]
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte, ha1, ha2, hb1, hb2, zero_add]
    rw [hback_enc_st false blk hblk lab β had χ hβ 2]
    simp only [hback_ite]
    rw [hback_enc_st false blk hblk lab β had χ hβ 1]
    simp only [hback_ite]
    rw [hback_enc_st false blk hblk lab β had χ hβ 0]
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    by_cases hX : okX false (a 0) <;> by_cases hZ : okZ false (b 0) <;>
      simp only [hX, hZ, hw0, hw1, okZ_false_add (hχ 0), okZ_false_add (hχ 1), and_self,
        and_true, and_false, ↓reduceIte]
    congr 3 <;> refine hzero _ ?_ ?_ ?_ <;> simp
  · rw [hback_cmpM true blk hblk lab β had χ hβ 1]
    simp only [↓reduceIte, Fin.succ_one_eq_two, hb2]
    rw [hback_cmpC true blk hblk lab β had χ hβ 1]
    simp only [↓reduceIte, Fin.succ_one_eq_two]
    rw [hback_cmpM true blk hblk lab β had χ hβ 0]
    simp only [↓reduceIte, Fin.succ_zero_eq_one, Function.update_apply,
      hb1, Fin.reduceEq, one_ne_zero]
    rw [hback_cmpC true blk hblk lab β had χ hβ 0]
    simp only [↓reduceIte, Fin.succ_zero_eq_one]
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte, ha1, ha2, hb1, hb2, zero_add]
    rw [hback_enc_st true blk hblk lab β had χ hβ 2]
    simp only [hback_ite]
    rw [hback_enc_st true blk hblk lab β had χ hβ 1]
    simp only [hback_ite]
    rw [hback_enc_st true blk hblk lab β had χ hβ 0]
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    by_cases hX : okX true (a 0) <;> by_cases hZ : okZ true (b 0) <;>
      simp only [hX, hZ, hx0, hx1, okX_true_add (hχ 0), okX_true_add (hχ 1), and_self,
        true_and, false_and, ↓reduceIte]
    congr 3 <;> refine hzero _ ?_ ?_ ?_ <;> simp

omit [Fintype B] in
theorem st3_off {blk : Fin 3 → B} (u₀ : B × Fin 7 → Bool) (a : Fin 3 → W7) {p : B × Fin 7}
    (h : ∀ c, p.1 ≠ blk c) : st3 blk u₀ a p = u₀ p := by
  simp [st3, h 0, h 1, h 2]

omit [Fintype B] [DecidableEq B] in
theorem ext_blk {blk : Fin 3 → B} {f g : B × Fin 7 → Bool}
    (h1 : ∀ c i, f (blk c, i) = g (blk c, i)) (h2 : ∀ p : B × Fin 7, (∀ c, p.1 ≠ blk c) →
      f p = g p) : f = g := by
  funext p
  obtain ⟨p1, p2⟩ := p
  by_cases h : ∃ c, p1 = blk c
  · obtain ⟨c, rfl⟩ := h
    exact h1 c p2
  · push Not at h
    exact h2 _ h

omit [Fintype B] in
theorem st3_zero {blk : Fin 3 → B} (hblk : Function.Injective blk) (u : B × Fin 7 → Bool)
    (hu : ∀ c i, u (blk c, i) = false) : st3 blk u 0 = u :=
  ext_blk (fun c i => by rw [st3_blk hblk, hu]; rfl) fun p hp => st3_off u 0 hp

/-- **The coupling gadget in the Heisenberg picture** (the logical measurement and the halves of
the EC gadget): an ancilla `P0`/`P+` (`pol`) coupled to the data block `d` by a transversal `CNOT`
and measured transversally (basis `b`), with the characters `χ` on its measurements (word `wM`)
and Hamming words on the comparisons of the ancilla. With `b = false` (ancilla receives the data,
`Z` measurement) the data `Z` word receives `wM`, with `b = true` its `X` word. -/
theorem hback_hList (pol b : Bool) (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) (β had χ : L → Bool)
    (hβ : ∀ g, β (lab g) = hBasis pol b g)
    (hχ : ∀ j : Fin 2, syn (fun i => χ (lab (Sum.inl (Sum.inr (j, true, i))))) = 0)
    (s : Bool) (u v : B × Fin 7 → Bool) (hu : ∀ c i, u (blk c, i) = false)
    (hv : ∀ c i, v (blk c, i) = false) :
    hback β had χ 0 (hList d blk hblk hd lab) (some (s, u, v)) =
      if b then
        (if okX pol (fun i => χ (lab (Sum.inr (true, i)))) ∧ okZ pol (fun i => v (d, i)) then
          some (s, setW u d (fun i => u (d, i) + χ (lab (Sum.inr (true, i)))), v) else none)
      else
        (if okX pol (fun i => u (d, i)) ∧ okZ pol (fun i => χ (lab (Sum.inr (true, i)))) then
          some (s, u, setW v d (fun i => v (d, i) + χ (lab (Sum.inr (true, i))))) else none) := by
  have hβP : ∀ p, β ((lab ∘ Sum.inl) p) = pol + p0Basis p := fun p => hβ _
  have hβM : ∀ i, β (lab (Sum.inr (true, i))) = b := fun i => hβ _
  have hβC : ∀ i, β (lab (Sum.inr (false, i))) = b := fun i => hβ _
  have hd0 : d ≠ blk 0 := hd 0
  have hne : ∀ c, blk c ≠ d := fun c h => hd c h.symm
  set wM : W7 := fun i => χ (lab (Sum.inr (true, i))) with hwM
  rw [hList_eq, hback_append, hback_append]
  cases b
  · rw [coupM, hback_tmeasZ (blk 0) (fun i => lab (Sum.inr (true, i))) β had χ hβM]
    have h0 : (fun i => u (blk 0, i)) = 0 := funext fun i => hu 0 i
    rw [ite_of_pos h0, coupC, hback_tcnot false d (blk 0) hd0 _ β had χ hβC]
    simp only [Bool.false_eq_true, ↓reduceIte, setW_same, setW_other _ hd0]
    set v' := setW v d (fun i => v (d, i) + wM i)
    have hv' : ∀ c i, v' (blk c, i) = false := fun c i => by
      simp only [v']; rw [setW_other _ (hne c)]; exact hv c i
    have eU : setW u (blk 0) (fun i => u (blk 0, i) + u (d, i)) =
        st3 blk u (Function.update 0 0 (fun i => u (d, i))) := by
      refine ext_blk (blk := blk) (fun c i => ?_) fun p hp => ?_
      · rw [st3_blk hblk]
        fin_cases c
        · simp [hu 0 i]
        · simp [setW_other _ (hblk.ne (by decide : (1 : Fin 3) ≠ 0)), hu 1 i, bool_zero_eq_false]
        · simp [setW_other _ (hblk.ne (by decide : (2 : Fin 3) ≠ 0)), hu 2 i, bool_zero_eq_false]
      · rw [st3_off _ _ hp]
        simp [setW, hp 0]
    have eV : setW (setW v (blk 0) (fun i => v (blk 0, i) + wM i)) d
        (fun i => v (d, i) + (v (blk 0, i) + wM i)) =
        st3 blk v' (Function.update 0 0 wM) := by
      refine ext_blk (blk := blk) (fun c i => ?_) fun p hp => ?_
      · rw [st3_blk hblk, setW_other _ (hne c)]
        fin_cases c
        · simp [hv 0 i]
        · simp [setW_other _ (hblk.ne (by decide : (1 : Fin 3) ≠ 0)), hv 1 i, bool_zero_eq_false]
        · simp [setW_other _ (hblk.ne (by decide : (2 : Fin 3) ≠ 0)), hv 2 i, bool_zero_eq_false]
      · rw [st3_off _ _ hp]
        obtain ⟨p1, p2⟩ := p
        by_cases h1 : p1 = d
        · subst h1; simp [v', setW, hv 0 p2]
        · simp [v', setW, h1, hp 0]
    rw [eU, eV]
    have := hback_pList pol blk hblk (lab ∘ Sum.inl) β had χ hβP hχ s u v'
      (Function.update 0 0 (fun i => u (d, i))) (Function.update 0 0 wM) (by simp) (by simp)
      (by simp) (by simp)
    rw [pst] at this
    rw [this]
    simp only [Function.update_self]
    rw [pst, st3_zero hblk u hu, st3_zero hblk v' hv']
  · rw [coupM, hback_tmeasX (blk 0) (fun i => lab (Sum.inr (true, i))) β had χ hβM]
    have h0 : (fun i => v (blk 0, i)) = 0 := funext fun i => hv 0 i
    rw [ite_of_pos h0, coupC, hback_tcnot true d (blk 0) hd0 _ β had χ hβC]
    simp only [↓reduceIte, setW_same, setW_other _ hd0]
    set u' := setW u d (fun i => u (d, i) + wM i)
    have hu' : ∀ c i, u' (blk c, i) = false := fun c i => by
      simp only [u']; rw [setW_other _ (hne c)]; exact hu c i
    have eV : setW v (blk 0) (fun i => v (blk 0, i) + v (d, i)) =
        st3 blk v (Function.update 0 0 (fun i => v (d, i))) := by
      refine ext_blk (blk := blk) (fun c i => ?_) fun p hp => ?_
      · rw [st3_blk hblk]
        fin_cases c
        · simp [hv 0 i]
        · simp [setW_other _ (hblk.ne (by decide : (1 : Fin 3) ≠ 0)), hv 1 i, bool_zero_eq_false]
        · simp [setW_other _ (hblk.ne (by decide : (2 : Fin 3) ≠ 0)), hv 2 i, bool_zero_eq_false]
      · rw [st3_off _ _ hp]
        simp [setW, hp 0]
    have eU : setW (setW u (blk 0) (fun i => u (blk 0, i) + wM i)) d
        (fun i => u (d, i) + (u (blk 0, i) + wM i)) =
        st3 blk u' (Function.update 0 0 wM) := by
      refine ext_blk (blk := blk) (fun c i => ?_) fun p hp => ?_
      · rw [st3_blk hblk, setW_other _ (hne c)]
        fin_cases c
        · simp [hu 0 i]
        · simp [setW_other _ (hblk.ne (by decide : (1 : Fin 3) ≠ 0)), hu 1 i, bool_zero_eq_false]
        · simp [setW_other _ (hblk.ne (by decide : (2 : Fin 3) ≠ 0)), hu 2 i, bool_zero_eq_false]
      · rw [st3_off _ _ hp]
        obtain ⟨p1, p2⟩ := p
        by_cases h1 : p1 = d
        · subst h1; simp [u', setW, hu 0 p2]
        · simp [u', setW, h1, hp 0]
    rw [eU, eV]
    have := hback_pList pol blk hblk (lab ∘ Sum.inl) β had χ hβP hχ s u' v
      (Function.update 0 0 wM) (Function.update 0 0 (fun i => v (d, i))) (by simp) (by simp)
      (by simp) (by simp)
    rw [pst] at this
    rw [this]
    simp only [Function.update_self]
    rw [pst, st3_zero hblk u' hu', st3_zero hblk v hv]

end P

section Additive

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The product of two signed Pauli operators, up to the sign of the commutator: the signs and
the words add. -/
def vadd (w w' : HV Q) : HV Q := (w.1 ^^ w'.1, w.2.1 + w'.2.1, w.2.2 + w'.2.2)

omit [Fintype Q] in
theorem update_add (f g : Q → Bool) (q : Q) (b b' : Bool) :
    Function.update f q b + Function.update g q b' = Function.update (f + g) q (b + b') := by
  funext x
  by_cases hx : x = q
  · subst hx; simp
  · simp [Function.update_of_ne hx]

omit [Fintype Q] [DecidableEq Q] in
theorem bool_add_eq (a b : Bool) : a + b = (a ^^ b) := by cases a <;> cases b <;> rfl

omit [Fintype Q] in
/-- **One location without a Hadamard gate is additive**. -/
theorem hbase_add (β c c' : Bool) (op : Op Q) {w w' r r' : HV Q}
    (h : hbase β false c op w = some r) (h' : hbase β false c' op w' = some r') :
    hbase β false (c ^^ c') op (vadd w w') = some (vadd r r') := by
  obtain ⟨s, u, v⟩ := w
  obtain ⟨s', u', v'⟩ := w'
  cases op with
  | prep q =>
    cases β
    · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at h h' ⊢
      split_ifs at h with hu
      split_ifs at h' with hu'
      cases h; cases h'
      simp only [vadd, Pi.add_apply, hu, hu', bool_add_eq, Bool.xor_false, Bool.false_eq_true,
        ↓reduceIte, update_add]
    · simp only [hbase, ↓reduceIte] at h h' ⊢
      split_ifs at h with hu
      split_ifs at h' with hu'
      cases h; cases h'
      simp only [vadd, Pi.add_apply, hu, hu', bool_add_eq, Bool.xor_false, Bool.false_eq_true,
        ↓reduceIte, update_add]
  | cnot a t hat =>
    cases β <;> simp only [hbase, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h' ⊢ <;>
      cases h <;> cases h' <;>
      simp only [vadd, update_add, Pi.add_apply, Prod.mk.injEq, true_and] <;>
      constructor <;> congr 1 <;> abel
  | meas q =>
    cases β
    · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at h h' ⊢
      split_ifs at h with hu
      split_ifs at h' with hu'
      cases h; cases h'
      simp only [vadd, Pi.add_apply, hu, hu', bool_add_eq, Bool.xor_false, Bool.false_eq_true,
        ↓reduceIte, update_add, Option.some.injEq, Prod.mk.injEq, true_and]
      congr 1
      cases v q <;> cases v' q <;> cases c <;> cases c' <;> rfl
    · simp only [hbase, ↓reduceIte] at h h' ⊢
      split_ifs at h with hu
      split_ifs at h' with hu'
      cases h; cases h'
      simp only [vadd, Pi.add_apply, hu, hu', bool_add_eq, Bool.xor_false, Bool.false_eq_true,
        ↓reduceIte, update_add, Option.some.injEq, Prod.mk.injEq, true_and]
      cases u q <;> cases u' q <;> cases c <;> cases c' <;> simp
  | wait q =>
    simp only [hbase, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h' ⊢
    cases h; cases h'; rfl

/-- **The backward evolution without faults and without Hadamard gates is additive** in the
operator and in the character. -/
theorem hback_add (β a a' : L → Bool) (P : List (L × Op Q)) {w w' r r' : HV Q}
    (h : hback β (fun _ => false) a 0 P (some w) = some r)
    (h' : hback β (fun _ => false) a' 0 P (some w') = some r') :
    hback β (fun _ => false) (fun x => a x ^^ a' x) 0 P (some (vadd w w')) = some (vadd r r') := by
  induction P generalizing r r' with
  | nil =>
    cases h; cases h'; rfl
  | cons x P ih =>
    rw [hback_zero_cons] at h h' ⊢
    cases e : hback β (fun _ => false) a 0 P (some w) with
    | none => rw [e] at h; cases h
    | some m =>
      cases e' : hback β (fun _ => false) a' 0 P (some w') with
      | none => rw [e'] at h'; cases h'
      | some m' =>
        rw [e, Option.bind_some] at h
        rw [e', Option.bind_some] at h'
        rw [ih e e', Option.bind_some]
        exact hbase_add _ _ _ _ h h'

end Additive

end HTower
