/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SigCheck
import FTQCLean.FT.Tower.Reflect.Tableau

/-!
# All single-fault signatures of a fragment in one backward sweep

The signature checker (`FTQCLean.FT.Tower.SigCheck`) needs the encoded signature of every single
fault of a fragment. Simulating every fault forward (`Reflect.Num.mem_sigList` with `Reflect.run`)
costs `O(N)` per fault, `O(N²)` for a fragment of `N` locations. This file computes all of them in
one backward pass, `O(N)` in total, and proves the pass correct once, for every numbered fragment.

**Signatures as linear functionals.** A signature is a list of bits, each an `F₂`-linear functional
of the branch: the symplectic pairing of the final error with a Pauli operator `P` (for instance a
row of a parity check, read on the `X` or the `Z` part of the output), plus the parity of the record
flips at a list `R` of positions (a syndrome or a verification outcome). A functional is a pair
`(P, R)` (`Reflect.Fn`); a list of functionals is encoded bit by bit (`Reflect.bitsOf`).

**The backward sweep.** By the symplectic invariance of the Clifford action, the pairing of `P`
with the final error equals the pairing of the back-propagated operator with the error at an earlier
time (Gottesman, Section 6.4; Delfosse and Paetznick, `2304.05943v2`, the back-propagation of
detectors and observables). A measurement whose outcome is read by a functional adds the measured
operator to its back-propagated operator. So one backward pass (`Reflect.sweep`) yields, at every
location, the operators that a fault at that location meets, and the encoded signature of every
single fault there is a combination of four bit fields (`Reflect.colsOf`, `Reflect.maskVal`).

**Soundness.** `Reflect.specVal_sweep`: the functionals of a branch with arbitrary faults are the
functionals of the initial error under the swept operators plus the contributions of the faults,
location by location; for a single fault this is the swept value (`Reflect.specVal_single`).
`Reflect.Num.absEnc_eq_specVal` identifies the functionals with the abstract ones of the fragment
(`Frag.outFrame`, `Frag.flipIn`), and `Reflect.Num.mem_sweepSigs` lists the encoded single-fault
signatures, the analogue of `Reflect.Num.mem_sigList` without a simulation per fault.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4 (the
symplectic representation of Clifford gates) and Definitions 10.16–10.18; Delfosse and
Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`, Proposition 1 and the
back-propagation of detectors; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8–§9 (counting
fault paths by their signatures).

## Main definitions

* `FTQCLean.Tower.Reflect.bitsOf`: a list of bits as a natural number.
* `FTQCLean.Tower.Reflect.sympM`: the symplectic pairing of two pairs of masks.
* `FTQCLean.Tower.Reflect.Fn`, `FTQCLean.Tower.Reflect.specVal`: the functionals of a branch.
* `FTQCLean.Tower.Reflect.sweep`, `FTQCLean.Tower.Reflect.sweepSigs`: the backward sweep and the
  encoded single-fault signatures it lists.

## Main statements

* `FTQCLean.Tower.Reflect.specVal_single`: the signature of a single fault is its swept value.
* `FTQCLean.Tower.Reflect.Num.absEnc_eq_specVal`: the abstract functionals are computed by them.
* `FTQCLean.Tower.Reflect.Num.mem_sweepSigs`: the encoded single-fault signatures lie in the list.
-/

open Finset

namespace FTQCLean.Tower.Reflect

/-! ### Lists of bits as numbers -/

/-- The number with the bits of a list, the head in the lowest bit. -/
def bitsOf : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsOf l

theorem testBit_bitsOf : ∀ (l : List Bool) (i : ℕ), (bitsOf l).testBit i = l.getD i false
  | [], i => by simp [bitsOf]
  | b :: l, 0 => by cases b <;> simp [bitsOf, Nat.testBit_zero, Nat.add_mod]
  | b :: l, i + 1 => by
    rw [List.getD_cons_succ, ← testBit_bitsOf l i, bitsOf, Nat.testBit_succ]
    congr 1
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem bitsOf_lt : ∀ l : List Bool, bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
    have := bitsOf_lt l
    rw [bitsOf, List.length_cons, pow_succ]
    split_ifs <;> omega

@[simp] theorem bitsOf_replicate_false (n : ℕ) : bitsOf (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsOf, ih]

theorem bitsOf_map_false {α : Type*} (l : List α) : bitsOf (l.map fun _ => false) = 0 := by
  rw [List.map_const', bitsOf_replicate_false]

/-- The encoding of the values of `f` on a list. -/
def vals {α : Type*} (G : List α) (f : α → Bool) : ℕ := bitsOf (G.map f)

theorem testBit_vals {α : Type*} (G : List α) (f : α → Bool) (i : ℕ) :
    (vals G f).testBit i = if h : i < G.length then f G[i] else false := by
  rw [vals, testBit_bitsOf]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, show G.length ≤ i by omega]

theorem vals_xor {α : Type*} (G : List α) (f g : α → Bool) :
    vals G (fun a => f a ^^ g a) = vals G f ^^^ vals G g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_vals, testBit_vals, testBit_vals]
  split_ifs <;> rfl

theorem vals_false {α : Type*} (G : List α) : vals G (fun _ => false) = 0 := bitsOf_map_false G

theorem vals_congr {α : Type*} (G : List α) {f g : α → Bool} (h : ∀ a ∈ G, f a = g a) :
    vals G f = vals G g := by
  rw [vals, vals, List.map_congr_left h]

theorem vals_and {α : Type*} (G : List α) (f : α → Bool) (c : Bool) :
    vals G (fun a => f a && c) = if c then vals G f else 0 := by
  cases c
  · simpa using vals_false G
  · simp

theorem vals_lt {α : Type*} (G : List α) (f : α → Bool) : vals G f < 2 ^ G.length := by
  have := bitsOf_lt (G.map f)
  rwa [List.length_map] at this

/-- The encoding of the concatenation of two lists: the first in the low bits. -/
theorem bitsOf_append (l l' : List Bool) :
    bitsOf (l ++ l') = pk l.length (bitsOf l) (bitsOf l') := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_pk _ _ _ _ (bitsOf_lt l), testBit_bitsOf, testBit_bitsOf, testBit_bitsOf]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : l.length ≤ i)]

/-! ### Parities along a list of numbers -/

/-- The exclusive or of the values of `f` along a list. -/
def xorL (pos : List ℕ) (f : ℕ → Bool) : Bool := pos.foldr (fun i acc => f i ^^ acc) false

@[simp] theorem xorL_nil (f : ℕ → Bool) : xorL [] f = false := rfl

@[simp] theorem xorL_cons (i : ℕ) (pos : List ℕ) (f : ℕ → Bool) :
    xorL (i :: pos) f = (f i ^^ xorL pos f) := rfl

theorem xorL_append (pos pos' : List ℕ) (f : ℕ → Bool) :
    xorL (pos ++ pos') f = (xorL pos f ^^ xorL pos' f) := by
  induction pos with
  | nil => simp
  | cons i pos ih => simp [ih]

theorem xorL_xor (pos : List ℕ) (f g : ℕ → Bool) :
    xorL pos (fun i => f i ^^ g i) = (xorL pos f ^^ xorL pos g) := by
  induction pos with
  | nil => rfl
  | cons i pos ih =>
    simp only [xorL_cons, ih]
    cases f i <;> cases g i <;> cases xorL pos f <;> cases xorL pos g <;> rfl

theorem xorL_congr {pos : List ℕ} {f g : ℕ → Bool} (h : ∀ i ∈ pos, f i = g i) :
    xorL pos f = xorL pos g := by
  induction pos with
  | nil => rfl
  | cons i pos ih =>
    simp only [xorL_cons]
    rw [h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem xorL_false (pos : List ℕ) : xorL pos (fun _ => false) = false := by
  induction pos with
  | nil => rfl
  | cons i pos ih => simp [ih]

/-- A function supported on one member of a list without repetition: its parity is its value
there. -/
theorem xorL_single {pos : List ℕ} (hnd : pos.Nodup) {q : ℕ} (hq : q ∈ pos) (b : Bool) :
    xorL pos (fun i => if i = q then b else false) = b := by
  induction pos with
  | nil => simp at hq
  | cons j pos ih =>
    rw [List.nodup_cons] at hnd
    simp only [xorL_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · have : ∀ i ∈ pos, (if i = q then b else false) = false := fun i hi => by
        have : i ≠ q := fun e => hnd.1 (e ▸ hi)
        simp [this]
      rw [xorL_congr this, xorL_false]
      simp
    · have : j ≠ q := fun e => hnd.1 (e ▸ hq)
      rw [ih hnd.2 hq]
      simp [this]

/-- The parity of the bits of `n` along `pos` changes by `f q` when `2 ^ q` is added to `n`. -/
theorem xorL_testBit_xor_two_pow {pos : List ℕ} (hnd : pos.Nodup) {q : ℕ} (hq : q ∈ pos)
    (f : ℕ → Bool) (n : ℕ) :
    xorL pos (fun i => (n ^^^ 2 ^ q).testBit i && f i) =
      (xorL pos (fun i => n.testBit i && f i) ^^ f q) := by
  rw [← xorL_single hnd hq (f q), ← xorL_xor]
  refine xorL_congr fun i _ => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = q
  · subst h; cases f i <;> cases n.testBit i <;> simp
  · have : q ≠ i := Ne.symm h
    simp [h, this]

/-! ### The symplectic pairing of masks -/

/-- The symplectic pairing of the pairs of masks `P` and `s` along the numbers `pos`: the parity
of `P.x ⬝ s.z + P.z ⬝ s.x`. -/
def sympM (pos : List ℕ) (P s : ℕ × ℕ) : Bool := dotM pos P.1 s.2 ^^ dotM pos P.2 s.1

/-- The term of the pairing at one number. -/
def sympT (P s : ℕ × ℕ) (i : ℕ) : Bool :=
  (P.1.testBit i && s.2.testBit i) ^^ (P.2.testBit i && s.1.testBit i)

theorem sympM_eq_xorL (pos : List ℕ) (P s : ℕ × ℕ) : sympM pos P s = xorL pos (sympT P s) := by
  rw [sympM]; unfold sympT; rw [xorL_xor]; rfl

theorem sympM_xor2 (pos : List ℕ) (P s t : ℕ × ℕ) :
    sympM pos P (xor2 s t) = (sympM pos P s ^^ sympM pos P t) := by
  rw [sympM_eq_xorL, sympM_eq_xorL, sympM_eq_xorL, ← xorL_xor]
  refine xorL_congr fun i _ => ?_
  simp only [sympT, xor2, Nat.testBit_xor]
  cases P.1.testBit i <;> cases P.2.testBit i <;> cases s.1.testBit i <;> cases s.2.testBit i <;>
    cases t.1.testBit i <;> cases t.2.testBit i <;> rfl

theorem sympM_zero (pos : List ℕ) (P : ℕ × ℕ) : sympM pos P (0, 0) = false := by
  rw [sympM_eq_xorL, ← xorL_false pos]
  refine xorL_congr fun i _ => ?_
  simp [sympT]

/-- A raw instruction is *proper* along `pos`: its qubits are listed, and the two qubits of a
`cnot` are distinct. -/
def Proper (pos : List ℕ) (o : RawOp) : Prop :=
  o.q0 ∈ pos ∧ o.q1 ∈ pos ∧ (o.kind = .cnot → o.q0 ≠ o.q1)

/-- **The symplectic invariance of the Clifford action** (Gottesman, Section 6.4): the action of an
instruction is its own symplectic adjoint, `⟨o P, s⟩ = ⟨P, o s⟩`. -/
theorem sympM_natAct {pos : List ℕ} (hnd : pos.Nodup) {o : RawOp} (ho : Proper pos o)
    (P s : ℕ × ℕ) : sympM pos (natAct o P) s = sympM pos P (natAct o s) := by
  rw [sympM_eq_xorL, sympM_eq_xorL]
  rcases o with ⟨k, q0, q1⟩
  cases k
  case cnot =>
    have hne : q0 ≠ q1 := ho.2.2 rfl
    have hdiff : ∀ i, sympT (natAct ⟨.cnot, q0, q1⟩ P) s i =
        (sympT P (natAct ⟨.cnot, q0, q1⟩ s) i ^^
          ((if i = q0 then ((P.2.testBit q1 && s.1.testBit q0) ^^
              (P.1.testBit q0 && s.2.testBit q1)) else false) ^^
            (if i = q1 then ((P.2.testBit q1 && s.1.testBit q0) ^^
              (P.1.testBit q0 && s.2.testBit q1)) else false))) := by
      intro i
      simp only [sympT, natAct, testBit_setBit]
      by_cases h0 : i = q0
      · subst h0
        simp only [hne, ↓reduceIte]
        cases P.1.testBit i <;> cases P.2.testBit i <;> cases P.2.testBit q1 <;>
          cases s.1.testBit i <;> cases s.2.testBit i <;> cases s.2.testBit q1 <;> rfl
      · by_cases h1 : i = q1
        · subst h1
          simp only [h0, ↓reduceIte]
          cases P.1.testBit i <;> cases P.2.testBit i <;> cases P.1.testBit q0 <;>
            cases s.1.testBit i <;> cases s.2.testBit i <;> cases s.1.testBit q0 <;> rfl
        · simp only [h0, h1, ↓reduceIte, Bool.xor_false]
    rw [xorL_congr fun i _ => hdiff i, xorL_xor, xorL_xor, xorL_single hnd ho.1,
      xorL_single hnd ho.2.1, Bool.xor_self, Bool.xor_false]
  all_goals
    refine xorL_congr fun i _ => ?_
    simp only [sympT, natAct, testBit_setBit]
    try split_ifs with h
    all_goals first
      | rfl
      | (subst h; cases P.1.testBit i <;> cases P.2.testBit i <;> cases s.1.testBit i <;>
          cases s.2.testBit i <;> rfl)

/-! ### Functionals of a branch -/

/-- A functional of a branch: the pairing of the final error with the Pauli operator `P` (a pair
of masks), plus the parity of the record flips at the positions `R`. -/
abbrev Fn : Type := (ℕ × ℕ) × List ℕ

/-- **The encoded functionals of a branch** with the instructions and faults `ps` from the error
`s`. -/
def specVal (pos : List ℕ) (Fs : List Fn) (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : ℕ :=
  vals Fs fun f => sympM pos f.1 (natFold ps s) ^^ xorL f.2 fun m => (bitsSpec ps s).getD m false

/-- The record mask of a position: the functionals that read its flip, each counted modulo `2`. -/
def recOf (Fs : List Fn) (m : ℕ) : ℕ := vals Fs fun f => decide (f.2.count m % 2 = 1)

/-- The contributions of the record flips `bs` from the position `k` on, through the masks
`rec`. -/
def recVal (rec : ℕ → ℕ) : List Bool → ℕ → ℕ
  | [], _ => 0
  | b :: bs, k => (if b then rec k else 0) ^^^ recVal rec bs (k + 1)

/-- The functionals of a branch, with the record part through the masks of the positions. -/
def specRec (pos : List ℕ) (Ps : List (ℕ × ℕ)) (rec : ℕ → ℕ) (k : ℕ)
    (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : ℕ :=
  vals Ps (fun P => sympM pos P (natFold ps s)) ^^^ recVal rec (bitsSpec ps s) k

/-! ### The backward sweep -/

/-- The operator met by a record read at an instruction: `Z` of the measured qubit for a
measurement of `Z` (whose outcome is the `X` bit of the error), `X` for a measurement of `X`. -/
def flipM (o : RawOp) (P : ℕ × ℕ) : ℕ × ℕ :=
  match o.kind with
  | .measZ => (P.1, P.2 ^^^ 2 ^ o.q0)
  | .measX => (P.1 ^^^ 2 ^ o.q0, P.2)
  | _ => P

/-- Add the measured operator of the instruction `o` to the operators selected by the bits of `r`,
from the index `i` on. -/
def recAdd (o : RawOp) (r : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | i, P :: G => (if r.testBit i then flipM o P else P) :: recAdd o r (i + 1) G

/-- The operators at one location: the operators after it, with the measured operator added at a
measurement read by the record masks. -/
def atLoc (rec : ℕ → ℕ) (o : RawOp) (k : ℕ) (G : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if o.kind = .measZ ∨ o.kind = .measX then recAdd o (rec k) 0 G else G

/-- **The backward sweep** of the instructions `L` from the position `k`, starting from the final
operators `Ps`: the operators at the start, and the operators at every location (met by a fault
there). -/
def sweep (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) : List RawOp → ℕ → List (ℕ × ℕ) × List (List (ℕ × ℕ))
  | [], _ => (Ps, [])
  | o :: L, k =>
    match sweep rec Ps L (k + 1) with
    | (G, Gs) => ((atLoc rec o k G).map (natAct o), atLoc rec o k G :: Gs)

/-- The contributions of the faults `fn` through the operators `Gs` at the locations from `k` on. -/
def faultSum (pos : List ℕ) (fn : ℕ → ℕ × ℕ) : List (List (ℕ × ℕ)) → ℕ → ℕ
  | [], _ => 0
  | G :: Gs, k => vals G (fun P => sympM pos P (fn k)) ^^^ faultSum pos fn Gs (k + 1)

theorem length_recAdd (o : RawOp) (r : ℕ) :
    ∀ (G : List (ℕ × ℕ)) (i : ℕ), (recAdd o r i G).length = G.length
  | [], _ => rfl
  | P :: G, i => by simp [recAdd, length_recAdd o r G (i + 1)]

theorem getElem_recAdd (o : RawOp) (r : ℕ) :
    ∀ (G : List (ℕ × ℕ)) (i j : ℕ) (hj : j < G.length),
      (recAdd o r i G)[j]'(by rwa [length_recAdd]) =
        if r.testBit (i + j) then flipM o G[j] else G[j]
  | [], _, _, hj => by simp at hj
  | P :: G, i, 0, _ => by simp [recAdd]
  | P :: G, i, j + 1, hj => by
    simp only [recAdd, List.getElem_cons_succ]
    rw [getElem_recAdd o r G (i + 1) j (by simpa using hj)]
    simp [Nat.add_assoc, Nat.add_comm 1 j]

theorem dotM_eq_xorL (pos : List ℕ) (a b : ℕ) :
    dotM pos a b = xorL pos fun i => a.testBit i && b.testBit i := rfl

theorem sympM_flipM {pos : List ℕ} (hnd : pos.Nodup) {o : RawOp} (hq : o.q0 ∈ pos)
    (P s : ℕ × ℕ) : sympM pos (flipM o P) s = (sympM pos P s ^^ natBit o s) := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp only [flipM, natBit, Bool.xor_false]
  · rw [sympM, sympM, dotM_eq_xorL, dotM_eq_xorL, dotM_eq_xorL pos P.2,
      xorL_testBit_xor_two_pow hnd hq, Bool.xor_assoc]
  · rw [sympM, sympM, dotM_eq_xorL, dotM_eq_xorL, dotM_eq_xorL pos P.1,
      xorL_testBit_xor_two_pow hnd hq]
    cases xorL pos (fun i => P.1.testBit i && s.2.testBit i) <;>
      cases xorL pos (fun i => P.2.testBit i && s.1.testBit i) <;> cases s.2.testBit q0 <;> rfl

/-- Adding the measured operator to the operators selected by `r` adds the outcome of the
measurement to the selected functionals. -/
theorem vals_recAdd {pos : List ℕ} (hnd : pos.Nodup) {o : RawOp} (hq : o.q0 ∈ pos)
    (G : List (ℕ × ℕ)) {r : ℕ} (hr : r < 2 ^ G.length) (v : ℕ × ℕ) :
    vals (recAdd o r 0 G) (fun P => sympM pos P v) =
      vals G (fun P => sympM pos P v) ^^^ if natBit o v then r else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_vals, testBit_vals]
  have hl := length_recAdd o r G 0
  by_cases h1 : i < G.length
  · rw [dif_pos (by rwa [hl]), dif_pos h1, getElem_recAdd o r G 0 i h1, Nat.zero_add]
    by_cases h3 : r.testBit i <;> by_cases h2 : natBit o v <;> simp [h2, h3, sympM_flipM hnd hq]
  · rw [dif_neg (by rwa [hl]), dif_neg h1]
    have hr' : r.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    by_cases h2 : natBit o v <;> simp [h2, hr']

theorem vals_map {α β : Type*} (G : List α) (g : α → β) (f : β → Bool) :
    vals (G.map g) f = vals G (f ∘ g) := by
  rw [vals, vals, List.map_map]

theorem length_sweep_fst (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) :
    ∀ (L : List RawOp) (k : ℕ), (sweep rec Ps L k).1.length = Ps.length
  | [], _ => rfl
  | o :: L, k => by
    have ih := length_sweep_fst rec Ps L (k + 1)
    simp only [sweep]
    generalize sweep rec Ps L (k + 1) = r at ih
    obtain ⟨G, Gs⟩ := r
    simp only [List.length_map, atLoc]
    split_ifs
    · rw [length_recAdd]; exact ih
    · exact ih

theorem length_sweep_snd (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) :
    ∀ (L : List RawOp) (k : ℕ), (sweep rec Ps L k).2.length = L.length
  | [], _ => rfl
  | o :: L, k => by
    have ih := length_sweep_snd rec Ps L (k + 1)
    simp only [sweep]
    generalize sweep rec Ps L (k + 1) = r at ih
    obtain ⟨G, Gs⟩ := r
    simp [ih]

theorem natBit_xor2 (o : RawOp) (s t : ℕ × ℕ) : natBit o (xor2 s t) = (natBit o s ^^ natBit o t) := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp [natBit, xor2, Nat.testBit_xor]

theorem ite_xor_nat (a b : Bool) (r : ℕ) :
    (if (a ^^ b) = true then r else 0) = (if a = true then r else 0) ^^^ (if b = true then r else 0)
    := by
  cases a <;> cases b <;> simp

theorem natAct_of_meas {o : RawOp} (h : o.kind = .measZ ∨ o.kind = .measX) (s : ℕ × ℕ) :
    natAct o s = s := by
  rcases o with ⟨k, q0, q1⟩
  rcases h with h | h <;> simp only at h <;> subst h <;> rfl

theorem natBit_of_not_meas {o : RawOp} (h : ¬(o.kind = .measZ ∨ o.kind = .measX)) (s : ℕ × ℕ) :
    natBit o s = false := by
  rcases o with ⟨k, q0, q1⟩
  cases k <;> simp_all [natBit]

/-- **One step of the sweep**: the functionals after the instruction `o` with the fault `f`, plus
the record contribution of `o`, are the functionals of the operators before `o` on the error
before it, plus the contribution of the fault. -/
theorem step_sweep {pos : List ℕ} (hnd : pos.Nodup) {o : RawOp} (ho : Proper pos o)
    (rec : ℕ → ℕ) (k : ℕ) (G : List (ℕ × ℕ)) (hr : rec k < 2 ^ G.length) (s f : ℕ × ℕ) :
    vals G (fun P => sympM pos P (xor2 (natAct o s) f)) ^^^
        (if natBit o (xor2 s f) then rec k else 0) =
      vals ((atLoc rec o k G).map (natAct o)) (fun P => sympM pos P s) ^^^
        vals (atLoc rec o k G) (fun P => sympM pos P f) := by
  have hx : ∀ v, vals G (fun P => sympM pos P (xor2 v f)) =
      vals G (fun P => sympM pos P v) ^^^ vals G (fun P => sympM pos P f) := fun v => by
    rw [← vals_xor]; exact vals_congr _ fun P _ => sympM_xor2 pos P v f
  rw [hx, vals_map]
  by_cases hm : o.kind = .measZ ∨ o.kind = .measX
  · have hc : (fun P => sympM pos P s) ∘ natAct o = fun P => sympM pos P s :=
      funext fun P => by simp [natAct_of_meas hm]
    rw [atLoc, ite_cond_eq_true _ _ (eq_true hm), natAct_of_meas hm s, natBit_xor2, ite_xor_nat, hc,
      vals_recAdd hnd ho.1 G hr, vals_recAdd hnd ho.1 G hr]
    ac_rfl
  · rw [atLoc, ite_cond_eq_false _ _ (eq_false hm), natBit_of_not_meas hm, if_neg (by simp), Nat.xor_zero]
    congr 2
    funext P
    exact (sympM_natAct hnd ho P s).symm

/-- **Soundness of the sweep**: the functionals of a branch with arbitrary faults `fn` from the
position `k` on, from the error `s`, are the functionals of `s` under the operators at the start,
plus the contribution of every fault through the operators at its location. -/
theorem specRec_sweep {pos : List ℕ} (hnd : pos.Nodup) (Ps : List (ℕ × ℕ)) (rec : ℕ → ℕ)
    (hrec : ∀ m, rec m < 2 ^ Ps.length) (fn : ℕ → ℕ × ℕ) :
    ∀ (L : List RawOp), (∀ o ∈ L, Proper pos o) → ∀ (k : ℕ) (s : ℕ × ℕ),
      specRec pos Ps rec k (pairsFrom fn L k) s =
        vals (sweep rec Ps L k).1 (fun P => sympM pos P s) ^^^
          faultSum pos fn (sweep rec Ps L k).2 k
  | [], _, k, s => by simp [specRec, sweep, faultSum, pairsFrom, natFold, bitsSpec, recVal]
  | o :: L, hL, k, s => by
    have ih := specRec_sweep hnd Ps rec hrec fn L (fun o' h' => hL o' (List.mem_cons_of_mem _ h'))
      (k + 1) (natStep (o, fn k) s)
    have hlen := length_sweep_fst rec Ps L (k + 1)
    simp only [pairsFrom, sweep]
    generalize sweep rec Ps L (k + 1) = r at ih hlen
    obtain ⟨G, Gs⟩ := r
    simp only at ih hlen ⊢
    have e : specRec pos Ps rec k ((o, fn k) :: pairsFrom fn L (k + 1)) s =
        specRec pos Ps rec (k + 1) (pairsFrom fn L (k + 1)) (natStep (o, fn k) s) ^^^
          (if natBit o (xor2 s (fn k)) then rec k else 0) := by
      simp only [specRec, natFold, List.foldl_cons, bitsSpec, recVal, natBitAt]
      ac_rfl
    rw [e, ih, faultSum, natStep]
    have := step_sweep hnd (hL o List.mem_cons_self) rec k G (hlen ▸ hrec k) s (fn k)
    simp only at this
    rw [← Nat.xor_assoc, ← this]
    ac_rfl

end FTQCLean.Tower.Reflect
