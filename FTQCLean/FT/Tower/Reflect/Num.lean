/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Propagation

/-!
# Reflection of fragments: instruction lists and their bit-mask simulation

This is the frame part of the reflection layer: the abstract propagation of a fragment
(`Frag.outFrame`, `Frag.flipIn`, over `Symp` and finite types) is mirrored by a computable
simulation on lists and bit masks, and the two are proved equal once, for every fragment written
as an instruction list and every numbering of its qubits. A finite check about a fragment is then
a `decide` on a closed term.

A gadget fragment is written as a list of *raw instructions*: a kind and one or two
qubits, numbered by natural numbers. A numbering `N : Reflect.Num Q` of the qubits `Q` of the
fragment (an injective map `N.ι : Q → ℕ` with a left inverse `N.dq`) turns such a list into a
`Frag` (`Reflect.Num.frag`) whose locations are the positions of the list, in list order.

A symplectic vector on `Q` is stored as two natural numbers, the bit masks of its `X` and `Z`
parts at the positions `N.ι q` (`Reflect.Num.dec`). On bit masks the binary symplectic action of
the operations (Gottesman, Table 6.1) and the flip of a measurement outcome are computed by
`Reflect.natAct` and `Reflect.natBit`; `Reflect.run` simulates a list of instructions with a
list of faults, a fault at a measurement before it and every other fault after its operation,
and returns the final error and the flips of all outcomes. `Reflect.Num.outFrame_frag` and
`Reflect.Num.flipIn_frag` identify these with `Frag.outFrame` and `Frag.flipIn` (through the
location-by-location propagation `Frag.outFrame_eq`, `Frag.flipIn_eq`).

The simulation is written so that the kernel evaluates it quickly: the masks are reduced to
numerals after every step (`Reflect.force`), so no unevaluated term is duplicated.

Source: N. Delfosse and A. Paetznick, *Spacetime codes of Clifford circuits* (`2304.05943v2`),
Proposition 1; Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4
(the binary symplectic representation of Clifford gates).

## Main definitions

* `FTQCLean.Tower.Reflect.RawOp`, `FTQCLean.Tower.Reflect.Num.frag`: fragments from
  instruction lists.
* `FTQCLean.Tower.Reflect.run`: the bit-mask simulation.

## Main statements

* `FTQCLean.Tower.Reflect.Num.outFrame_frag`, `FTQCLean.Tower.Reflect.Num.flipIn_frag`: the
  propagation through a fragment is computed by the bit-mask simulation.
* `FTQCLean.Tower.Reflect.Num.exists_faultMask`: a fault on the qubits of a location is the
  decoding of a mask on the bits of these qubits.
-/

open Finset

namespace FTQCLean.Tower.Reflect

/-! ### Bit masks -/

/-- A bit as an element of `F2`. -/
def b2f (b : Bool) : F2 := if b then 1 else 0

@[simp] theorem b2f_false : b2f false = 0 := rfl

@[simp] theorem b2f_true : b2f true = 1 := rfl

@[simp] theorem b2f_xor (a b : Bool) : b2f (a ^^ b) = b2f a + b2f b := by
  cases a <;> cases b <;> decide

/-- The mask `n` with its bit `i` set to `b`. -/
def setBit (n i : ℕ) (b : Bool) : ℕ := if n.testBit i = b then n else n ^^^ 2 ^ i

theorem testBit_setBit (n i j : ℕ) (b : Bool) :
    (setBit n i b).testBit j = if j = i then b else n.testBit j := by
  unfold setBit
  split_ifs with h1 h2 h2
  · subst h2; exact h1
  · rfl
  · subst h2
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases hb : n.testBit j <;> cases b <;> simp_all
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm h2), Bool.xor_false]

/-- The componentwise exclusive or of two pairs of masks. -/
def xor2 (s t : ℕ × ℕ) : ℕ × ℕ := (s.1 ^^^ t.1, s.2 ^^^ t.2)

/-- Reduce a natural number to a numeral before continuing: `force n k = k n`, but the kernel
evaluates `n` once. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-! ### Raw instructions -/

/-- A raw instruction: a kind and its qubits as natural numbers; the second qubit is used only by
`cnot`, where the first is the control and the second the target. -/
structure RawOp where
  /-- The kind of the instruction. -/
  kind : Kind
  /-- The first qubit (the control of a `cnot`). -/
  q0 : ℕ
  /-- The second qubit (the target of a `cnot`; equal to the first otherwise). -/
  q1 : ℕ

/-- The binary symplectic action of a raw instruction on a pair of masks (Gottesman,
Table 6.1): `H` (and the preparation of `|+⟩`) exchanges the `x` and `z` bits of its qubit, `S`
adds the `x` bit to the `z` bit, the controlled-NOT adds the `x` bit of the control to the target
and the `z` bit of the target to the control, and the other instructions act trivially. -/
def natAct (o : RawOp) (s : ℕ × ℕ) : ℕ × ℕ :=
  match o.kind with
  | .prepPlus | .H => (setBit s.1 o.q0 (s.2.testBit o.q0), setBit s.2 o.q0 (s.1.testBit o.q0))
  | .S => (s.1, setBit s.2 o.q0 (s.2.testBit o.q0 ^^ s.1.testBit o.q0))
  | .cnot => (setBit s.1 o.q1 (s.1.testBit o.q1 ^^ s.1.testBit o.q0),
      setBit s.2 o.q0 (s.2.testBit o.q0 ^^ s.2.testBit o.q1))
  | _ => s

/-- The flip of the outcome of a raw instruction on the error `s` just before it: the `x` bit of
the measured qubit for a measurement of `Z`, its `z` bit for a measurement of `X`. -/
def natBit (o : RawOp) (s : ℕ × ℕ) : Bool :=
  match o.kind with
  | .measZ => s.1.testBit o.q0
  | .measX => s.2.testBit o.q0
  | _ => false

/-- One step of propagation: the instruction acts, then its fault is added. -/
def natStep (p : RawOp × (ℕ × ℕ)) (s : ℕ × ℕ) : ℕ × ℕ := xor2 (natAct p.1 s) p.2

/-- The flip recorded at a step: the bit of the instruction on the error before it plus its
fault. -/
def natBitAt (p : RawOp × (ℕ × ℕ)) (s : ℕ × ℕ) : Bool := natBit p.1 (xor2 s p.2)

/-- The propagation of the error `s` through instructions with faults. -/
def natFold (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : ℕ × ℕ :=
  ps.foldl (fun s p => natStep p s) s

/-- The flips of the outcomes along instructions with faults, from the error `s`. -/
def bitsSpec : List (RawOp × (ℕ × ℕ)) → ℕ × ℕ → List Bool
  | [], _ => []
  | p :: ps, s => natBitAt p s :: bitsSpec ps (natStep p s)

/-- One step of the fast simulation, reducing the masks to numerals. -/
def runStep (acc : (ℕ × ℕ) × List Bool) (p : RawOp × (ℕ × ℕ)) : (ℕ × ℕ) × List Bool :=
  match acc with
  | (s, bs) =>
    force (natStep p s).1 fun x => force (natStep p s).2 fun z => ((x, z), natBitAt p s :: bs)

/-- **The bit-mask simulation**: the final error and the flips of the outcomes, in reverse
order. -/
def run (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : (ℕ × ℕ) × List Bool :=
  ps.foldl runStep (s, [])

theorem foldl_runStep (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) (bs : List Bool) :
    ps.foldl runStep (s, bs) = (natFold ps s, (bitsSpec ps s).reverse ++ bs) := by
  induction ps generalizing s bs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons]
    have : runStep (s, bs) p = (natStep p s, natBitAt p s :: bs) := by
      simp only [runStep, force_eq]
    rw [this, ih]
    simp [natFold, bitsSpec]

theorem run_eq (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) :
    run ps s = (natFold ps s, (bitsSpec ps s).reverse) := by
  rw [run, foldl_runStep, List.append_nil]

theorem length_bitsSpec (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) :
    (bitsSpec ps s).length = ps.length := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp [bitsSpec, ih]

theorem getElem_bitsSpec (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) (m : ℕ)
    (hm : m < ps.length) :
    (bitsSpec ps s)[m]'(by rwa [length_bitsSpec]) = natBitAt ps[m] (natFold (ps.take m) s) := by
  induction ps generalizing s m with
  | nil => simp at hm
  | cons p ps ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [bitsSpec, List.getElem_cons_succ, List.take_succ_cons]
      rw [ih _ _ (by simpa using hm)]
      rfl

theorem getD_reverse_run (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) (m : ℕ)
    (hm : m < ps.length) :
    (run ps s).2.reverse.getD m false = natBitAt ps[m] (natFold (ps.take m) s) := by
  rw [run_eq, List.reverse_reverse, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rwa [length_bitsSpec]), Option.getD_some, getElem_bitsSpec]

/-- The instructions of a list paired with the faults `fn (i + k)` at their positions `i`. -/
def pairsFrom (fn : ℕ → ℕ × ℕ) : List RawOp → ℕ → List (RawOp × (ℕ × ℕ))
  | [], _ => []
  | o :: L, k => (o, fn k) :: pairsFrom fn L (k + 1)

/-- The instructions of a list paired with the faults `fn i` at their positions. -/
def pairs (L : List RawOp) (fn : ℕ → ℕ × ℕ) : List (RawOp × (ℕ × ℕ)) := pairsFrom fn L 0

theorem length_pairsFrom (fn : ℕ → ℕ × ℕ) (L : List RawOp) (k : ℕ) :
    (pairsFrom fn L k).length = L.length := by
  induction L generalizing k with
  | nil => rfl
  | cons o L ih => simp [pairsFrom, ih]

@[simp] theorem length_pairs (L : List RawOp) (fn : ℕ → ℕ × ℕ) :
    (pairs L fn).length = L.length := length_pairsFrom _ _ _

theorem getElem_pairsFrom (fn : ℕ → ℕ × ℕ) (L : List RawOp) (k i : ℕ)
    (hi : i < (pairsFrom fn L k).length) :
    (pairsFrom fn L k)[i] = (L[i]'(by rwa [length_pairsFrom] at hi), fn (i + k)) := by
  induction L generalizing k i with
  | nil => simp [pairsFrom] at hi
  | cons o L ih =>
    cases i with
    | zero => simp [pairsFrom]
    | succ i =>
      simp only [pairsFrom, List.getElem_cons_succ]
      rw [ih]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

theorem getElem_pairs (L : List RawOp) (fn : ℕ → ℕ × ℕ) (i : ℕ) (hi : i < (pairs L fn).length) :
    (pairs L fn)[i] = (L[i]'(by simpa using hi), fn i) := by
  have := getElem_pairsFrom fn L 0 i hi
  simp only [Nat.add_zero] at this
  exact this

/-! ### Numberings of qubits -/

/-- A numbering of the qubits `Q`: an injective map to `ℕ` with a left inverse. -/
structure Num (Q : Type) where
  /-- The number of a qubit. -/
  ι : Q → ℕ
  /-- The qubit of a number. -/
  dq : ℕ → Q
  dq_ι : ∀ q, dq (ι q) = q

namespace Num

variable {Q : Type} (N : Num Q)

theorem ι_injective : Function.Injective N.ι := fun a b h => by
  rw [← N.dq_ι a, h, N.dq_ι]

theorem eq_dq_iff {n : ℕ} (hn : N.ι (N.dq n) = n) (q : Q) : q = N.dq n ↔ N.ι q = n := by
  constructor
  · rintro rfl; exact hn
  · rintro rfl; exact (N.dq_ι q).symm

/-- The symplectic vector of a pair of masks. -/
def dec (s : ℕ × ℕ) : Symp Q F2 :=
  Symp.mk (fun q => b2f (s.1.testBit (N.ι q))) (fun q => b2f (s.2.testBit (N.ι q)))

@[simp] theorem dec_inl (s : ℕ × ℕ) (q : Q) : N.dec s (.inl q) = b2f (s.1.testBit (N.ι q)) := rfl

@[simp] theorem dec_inr (s : ℕ × ℕ) (q : Q) : N.dec s (.inr q) = b2f (s.2.testBit (N.ι q)) := rfl

theorem dec_xor2 (s t : ℕ × ℕ) : N.dec (xor2 s t) = N.dec s + N.dec t := by
  funext i
  rcases i with q | q <;> simp [xor2, Nat.testBit_xor]

@[simp] theorem dec_zero : N.dec (0, 0) = 0 := by
  funext i
  rcases i with q | q <;> simp

/-- A raw instruction is valid for the numbering if its qubits are numbers of qubits, the two
qubits of a `cnot` are distinct, and the second qubit of any other instruction is its first. -/
def Valid (o : RawOp) : Prop :=
  N.ι (N.dq o.q0) = o.q0 ∧ N.ι (N.dq o.q1) = o.q1 ∧ (o.kind = .cnot → o.q0 ≠ o.q1) ∧
    (o.kind ≠ .cnot → o.q1 = o.q0)

instance (o : RawOp) : Decidable (N.Valid o) := by
  unfold Valid; infer_instance

/-- The qubits of a valid raw instruction. -/
def emb (o : RawOp) (h : N.Valid o) : Fin o.kind.arity ↪ Q where
  toFun i := N.dq (if i.val = 0 then o.q0 else o.q1)
  inj' := by
    intro i j hij
    rcases o with ⟨k, q0, q1⟩
    have hi := i.isLt
    have hj := j.isLt
    cases k <;> simp only [Kind.arity] at hi hj <;> try exact Fin.ext (by omega)
    have h0 : N.ι (N.dq q0) = q0 := h.1
    have h1 : N.ι (N.dq q1) = q1 := h.2.1
    have h' : q0 ≠ q1 := h.2.2.1 rfl
    have hne : N.dq q0 ≠ N.dq q1 := fun e => h' (by rw [← h0, ← h1, e])
    apply Fin.ext
    by_cases h0 : i.val = 0 <;> by_cases h1 : j.val = 0 <;> simp only [h0, h1, ↓reduceIte] at hij
    · omega
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · omega

/-- The operation of a valid raw instruction. -/
def toOp (o : RawOp) (h : N.Valid o) : Op Q := ⟨o.kind, N.emb o h⟩

@[simp] theorem emb_apply (o : RawOp) (h : N.Valid o) (i : Fin o.kind.arity) :
    N.emb o h i = N.dq (if i.val = 0 then o.q0 else o.q1) := rfl

theorem bit_dec (o : RawOp) (h : N.Valid o) (s : ℕ × ℕ) :
    (N.toOp o h).bit (N.dec s) = b2f (natBit o s) := by
  rcases o with ⟨k, q0, q1⟩
  have h0 : N.ι (N.dq q0) = q0 := h.1
  cases k <;> simp [toOp, Op.bit, natBit, emb, h0]

variable [DecidableEq Q]

theorem act_dec (o : RawOp) (h : N.Valid o) (s : ℕ × ℕ) :
    (N.toOp o h).act (N.dec s) = N.dec (natAct o s) := by
  rcases o with ⟨k, q0, q1⟩
  have h0 : N.ι (N.dq q0) = q0 := h.1
  have h1 : N.ι (N.dq q1) = q1 := h.2.1
  have e0 := N.eq_dq_iff h0
  have e1 := N.eq_dq_iff h1
  cases k <;> simp only [toOp, Op.act, natAct]
  all_goals
    funext i
    rcases i with q | q <;>
      simp only [hAct, sAct, Symp.cnotAct, Symp.mk_inl, Symp.mk_inr, Symp.x_apply, Symp.z_apply,
        dec_inl, dec_inr, Function.update_apply, testBit_setBit, emb,
        Function.Embedding.coeFn_mk, ↓reduceIte, h0, e0] <;>
      split_ifs <;> simp_all
/-! ### Fragments from instruction lists -/

/-- The fragment of a list of valid raw instructions: its locations are the positions of the list,
in list order. -/
def frag (L : List RawOp) (h : ∀ o ∈ L, N.Valid o) : Frag Q where
  Loc := Fin L.length
  op i := N.toOp L[i] (h _ (List.getElem_mem _))
  order := List.finRange L.length
  nodup := List.nodup_finRange _
  mem_order := List.mem_finRange

variable (L : List RawOp) (h : ∀ o ∈ L, N.Valid o)

omit [DecidableEq Q] in
theorem op_frag (i : Fin L.length) :
    (N.frag L h).op i = N.toOp L[i] (h _ (List.getElem_mem _)) := rfl

variable [Fintype Q]

omit [Fintype Q] in
theorem foldl_take_frag (op : Fin L.length → Op Q)
    (hop : ∀ i, op i = N.toOp L[i] (h _ (List.getElem_mem _))) (fn : ℕ → ℕ × ℕ)
    (F : Fin L.length → Symp Q F2) (hF : ∀ i : Fin L.length, F i = N.dec (fn i)) (s : ℕ × ℕ)
    (k : ℕ) (hk : k ≤ L.length) :
    ((List.finRange L.length).take k).foldl (errStep op F) (N.dec s) =
      N.dec (natFold ((pairs L fn).take k) s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < L.length := by omega
    have e1 : (List.finRange L.length).take (k + 1) =
        (List.finRange L.length).take k ++ [⟨k, hk'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk')]
      simp
    have e2 : (pairs L fn).take (k + 1) = (pairs L fn).take k ++ [(L[k], fn k)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk'), getElem_pairs]
      rfl
    rw [e1, e2, List.foldl_append, ih (by omega)]
    simp only [natFold, List.foldl_append, List.foldl_cons, List.foldl_nil, errStep, natStep,
      dec_xor2, hop, act_dec, hF]
    rfl

/-- **The final error of the fragment is computed by the bit-mask simulation.** -/
theorem outFrame_frag (fn : ℕ → ℕ × ℕ) (F : (N.frag L h).Loc → Symp Q F2)
    (hF : ∀ i : Fin L.length, F i = N.dec (fn i)) (s : ℕ × ℕ) :
    (N.frag L h).outFrame (N.dec s) F = N.dec (run (pairs L fn) s).1 := by
  rw [Frag.outFrame_eq, run_eq]
  have := N.foldl_take_frag L h (N.frag L h).op (fun _ => rfl) fn F hF s L.length le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
  exact this

/-- **The flip of the record of the fragment is computed by the bit-mask simulation.** -/
theorem flipIn_frag (fn : ℕ → ℕ × ℕ) (F : (N.frag L h).Loc → Symp Q F2)
    (hF : ∀ i : Fin L.length, F i = N.dec (fn i)) (s : ℕ × ℕ) (m : (N.frag L h).Loc) :
    (N.frag L h).flipIn (N.dec s) F m =
      b2f ((run (pairs L fn) s).2.reverse.getD (m : Fin L.length).val false) := by
  have hm : (m : Fin L.length).val < (pairs L fn).length := by
    simpa using (m : Fin L.length).isLt
  rw [Frag.flipIn_eq, Frag.errBefore, getD_reverse_run _ _ _ hm]
  change Op.bit ((N.frag L h).op m) _ = _
  obtain ⟨mv, hmv⟩ : ∃ m' : Fin L.length, m' = m := ⟨m, rfl⟩
  have e : List.takeWhile (fun x : Fin L.length => decide (x ≠ mv)) (List.finRange L.length) =
      (List.finRange L.length).take mv.val := by
    rw [List.takeWhile_ne_eq_take_idxOf (List.mem_finRange _), List.idxOf_finRange]
  subst hmv
  rw [show (N.frag L h).order = List.finRange L.length from rfl]
  erw [e]
  erw [N.foldl_take_frag L h (N.frag L h).op (fun _ => rfl) fn F hF s _ (by omega)]
  rw [hF, ← dec_xor2, op_frag, bit_dec, getElem_pairs]
  rfl

/-! ### Faults on the qubits of a location -/

/-- The mask of the fault with `x` bits `a`, `c` and `z` bits `b`, `d` on the two qubits of an
instruction. -/
def faultMask (o : RawOp) (a b c d : Bool) : ℕ × ℕ :=
  (setBit (setBit 0 o.q0 a) o.q1 c, setBit (setBit 0 o.q0 b) o.q1 d)

/-- A fault on the qubits of a valid instruction is the decoding of a mask on their bits; for an
instruction on one qubit the bits of the second qubit repeat those of the first. -/
theorem exists_faultMask (o : RawOp) (ho : N.Valid o) (p : Symp Q F2)
    (hp : Symp.support p ⊆ (N.toOp o ho).support) :
    ∃ a b c d : Bool, (o.kind ≠ .cnot → c = a ∧ d = b) ∧ p = N.dec (faultMask o a b c d) := by
  have hsupp : ∀ q, q ≠ N.dq o.q0 → q ≠ N.dq o.q1 → p (.inl q) = 0 ∧ p (.inr q) = 0 := by
    intro q hq0 hq1
    by_contra hne
    have hq : q ∈ Symp.support p := by
      rw [Symp.mem_support]; tauto
    have := hp hq
    simp only [Op.support, toOp, Finset.mem_map] at this
    obtain ⟨i, -, hi⟩ := this
    change N.dq (if i.val = 0 then o.q0 else o.q1) = q at hi
    split_ifs at hi
    · exact hq0 hi.symm
    · exact hq1 hi.symm
  obtain ⟨h0, h1, -, h3⟩ := ho
  have e0 := N.eq_dq_iff h0
  have e1 := N.eq_dq_iff h1
  have hb : ∀ x : F2, x = b2f (decide (x = 1)) := by decide
  refine ⟨decide (p (.inl (N.dq o.q0)) = 1), decide (p (.inr (N.dq o.q0)) = 1),
    decide (p (.inl (N.dq o.q1)) = 1), decide (p (.inr (N.dq o.q1)) = 1), fun hk => ?_, ?_⟩
  · rw [h3 hk]; exact ⟨rfl, rfl⟩
  · funext i
    rcases i with q | q <;>
      simp only [dec_inl, dec_inr, faultMask, testBit_setBit, Nat.zero_testBit]
    · by_cases hq1 : N.ι q = o.q1
      · rw [ite_eq_left hq1, ← hb, ← (e1 q).2 hq1]
      · by_cases hq0 : N.ι q = o.q0
        · rw [ite_eq_right hq1, ite_eq_left hq0, ← hb, ← (e0 q).2 hq0]
        · rw [ite_eq_right hq1, ite_eq_right hq0, b2f_false]
          exact (hsupp q (fun e => hq0 ((e0 q).1 e)) (fun e => hq1 ((e1 q).1 e))).1
    · by_cases hq1 : N.ι q = o.q1
      · rw [ite_eq_left hq1, ← hb, ← (e1 q).2 hq1]
      · by_cases hq0 : N.ι q = o.q0
        · rw [ite_eq_right hq1, ite_eq_left hq0, ← hb, ← (e0 q).2 hq0]
        · rw [ite_eq_right hq1, ite_eq_right hq0, b2f_false]
          exact (hsupp q (fun e => hq0 ((e0 q).1 e)) (fun e => hq1 ((e1 q).1 e))).2

/-- The single fault at the position `l` with mask `p`. -/
def _root_.FTQCLean.Tower.Reflect.single (l : ℕ) (p : ℕ × ℕ) : ℕ → ℕ × ℕ :=
  fun i => if i = l then p else (0, 0)

/-- The masks of the faults at a location: all Paulis on its qubits. -/
def _root_.FTQCLean.Tower.Reflect.masksAt (o : RawOp) : List (ℕ × ℕ) :=
  if o.kind = .cnot then
    [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
      [false, true].map fun d => faultMask o a b c d
  else [false, true].flatMap fun a => [false, true].map fun b => faultMask o a b a b

/-- A single fault on the qubits of a location of the fragment is given by one of the masks of
the location. -/
theorem exists_single (l : Fin L.length) (p : Symp Q F2)
    (hp : Symp.support p ⊆ ((N.frag L h).op l).support) :
    ∃ m ∈ masksAt L[l], ∀ i : Fin L.length,
      (Pi.single l p : Fin L.length → Symp Q F2) i = N.dec (single l.val m i.val) := by
  obtain ⟨a, b, c, d, hcd, rfl⟩ := N.exists_faultMask _ _ p hp
  refine ⟨faultMask L[l] a b c d, ?_, fun i => ?_⟩
  · unfold masksAt
    split_ifs with hk
    · cases a <;> cases b <;> cases c <;> cases d <;> simp
    · obtain ⟨rfl, rfl⟩ := hcd hk
      cases c <;> cases d <;> simp
  · by_cases hi : i = l
    · subst hi; simp [single]
    · rw [Pi.single_eq_of_ne hi]
      simp [single, Fin.val_ne_of_ne hi]

/-- **A property of the single faults from their masks**: a property of the faults of the
fragment that holds for the single fault of every mask at every location holds for every single
fault on the qubits of a location. The hypothesis is a finite check. -/
theorem forall_single_of_masks {Pr : ((N.frag L h).Loc → Symp Q F2) → Prop}
    (hc : ∀ l : Fin L.length, ∀ m ∈ masksAt L[l],
      Pr fun i : Fin L.length => N.dec (single l.val m i.val))
    (l : (N.frag L h).Loc) (p : Symp Q F2)
    (hp : Symp.support p ⊆ ((N.frag L h).op l).support) : Pr (Pi.single l p) := by
  obtain ⟨m, hm, hF⟩ := N.exists_single L h l p hp
  have e : (Pi.single l p : (N.frag L h).Loc → Symp Q F2) =
      fun i : Fin L.length => N.dec (single l.val m i.val) := funext hF
  rw [e]
  exact hc l m hm

omit [DecidableEq Q] in
/-- **A Pauli error of weight at most one is the decoding of a mask on one bit**: the bits of the
number of its qubit. -/
theorem exists_mask_of_weight_le_one [Nonempty Q] (f : Symp Q F2) (hf : Symp.weight f ≤ 1) :
    ∃ i : Q, ∃ a b : Bool, f = N.dec (setBit 0 (N.ι i) a, setBit 0 (N.ι i) b) := by
  obtain ⟨i, hi⟩ : ∃ i : Q, Symp.support f ⊆ {i} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hf with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hb : ∀ x : F2, x = b2f (decide (x = 1)) := by decide
  refine ⟨i, decide (f (.inl i) = 1), decide (f (.inr i) = 1), ?_⟩
  have hz : ∀ j, j ≠ i → f (.inl j) = 0 ∧ f (.inr j) = 0 := by
    intro j hj
    by_contra hne
    have : j ∈ Symp.support f := by rw [Symp.mem_support]; tauto
    exact hj (Finset.mem_singleton.mp (hi this))
  funext k
  rcases k with j | j <;> simp only [dec_inl, dec_inr, testBit_setBit, Nat.zero_testBit]
  all_goals
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      exact hb _
    · have hj' : ¬ (N.ι j = N.ι i) := fun e => hj (N.ι_injective e)
      rw [ite_eq_right hj', b2f_false]
      first | exact (hz j hj).1 | exact (hz j hj).2

end Num

theorem getD_reverse {α : Type} (l : List α) (m : ℕ) (d : α) (hm : m < l.length) :
    l.reverse.getD m d = l.getD (l.length - 1 - m) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hm]

end FTQCLean.Tower.Reflect
