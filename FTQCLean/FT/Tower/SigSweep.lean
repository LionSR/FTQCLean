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

-- `simp` closes some of the goals of the final `all_goals` block before the case split
set_option linter.unusedTactic false in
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

/-- Reduce every number of a list of pairs to a numeral before continuing:
`forceL G k = k G`, but the kernel evaluates the entries once. -/
def forceL {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: G, k => force a fun a => force b fun b => forceL G fun G => k ((a, b) :: G)

theorem forceL_eq {α : Type} : ∀ (G : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α), forceL G k = k G
  | [], _ => rfl
  | (a, b) :: G, k => by simp only [forceL, force_eq, forceL_eq G]

/-- **The backward sweep** of the instructions `L` from the position `k`, starting from the final
operators `Ps`: the operators at the start, and the operators at every location (met by a fault
there). -/
def sweep (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) : List RawOp → ℕ → List (ℕ × ℕ) × List (List (ℕ × ℕ))
  | [], _ => (Ps, [])
  | o :: L, k =>
    match sweep rec Ps L (k + 1) with
    | (G, Gs) => forceL (atLoc rec o k G) fun G' => forceL (G'.map (natAct o)) fun G0 =>
        (G0, G' :: Gs)

theorem sweep_cons (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) (o : RawOp) (L : List RawOp) (k : ℕ) :
    sweep rec Ps (o :: L) k =
      ((atLoc rec o k (sweep rec Ps L (k + 1)).1).map (natAct o),
        atLoc rec o k (sweep rec Ps L (k + 1)).1 :: (sweep rec Ps L (k + 1)).2) := by
  simp only [sweep]
  generalize sweep rec Ps L (k + 1) = r
  obtain ⟨G, Gs⟩ := r
  simp only [forceL_eq]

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
  · rw [dite_eq_left (by rwa [hl]), dite_eq_left h1, getElem_recAdd o r G 0 i h1, Nat.zero_add]
    by_cases h3 : r.testBit i <;> by_cases h2 : natBit o v <;> simp [h2, h3, sympM_flipM hnd hq]
  · rw [dite_eq_right (by rwa [hl]), dite_eq_right h1]
    have hr' : r.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hr
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl
    by_cases h2 : natBit o v <;> simp [h2, hr']

theorem vals_map {α β : Type*} (G : List α) (g : α → β) (f : β → Bool) :
    vals (G.map g) f = vals G (f ∘ g) := by
  rw [vals, vals, List.map_map]

theorem length_sweep_fst (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) :
    ∀ (L : List RawOp) (k : ℕ), (sweep rec Ps L k).1.length = Ps.length
  | [], _ => rfl
  | o :: L, k => by
    have ih := length_sweep_fst rec Ps L (k + 1)
    rw [sweep_cons]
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
    rw [sweep_cons]
    generalize sweep rec Ps L (k + 1) = r at ih
    obtain ⟨G, Gs⟩ := r
    simp [ih]

theorem natBit_xor2 (o : RawOp) (s t : ℕ × ℕ) :
    natBit o (xor2 s t) = (natBit o s ^^ natBit o t) := by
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
    rw [atLoc, ite_eq_left hm, natAct_of_meas hm s, natBit_xor2, ite_xor_nat, hc,
      vals_recAdd hnd ho.1 G hr, vals_recAdd hnd ho.1 G hr]
    ac_rfl
  · rw [atLoc, ite_eq_right hm, natBit_of_not_meas hm, ite_eq_right (by simp), Nat.xor_zero]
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
    simp only [pairsFrom, sweep_cons]
    generalize sweep rec Ps L (k + 1) = r at ih hlen
    obtain ⟨G, Gs⟩ := r
    have e : specRec pos Ps rec k ((o, fn k) :: pairsFrom fn L (k + 1)) s =
        specRec pos Ps rec (k + 1) (pairsFrom fn L (k + 1)) (natStep (o, fn k) s) ^^^
          (if natBit o (xor2 s (fn k)) then rec k else 0) := by
      simp only [specRec, natFold, List.foldl_cons, bitsSpec, recVal, natBitAt]
      ac_rfl
    rw [e, ih, faultSum, natStep]
    have := step_sweep hnd (hL o List.mem_cons_self) rec k G (hlen ▸ hrec k) s (fn k)
    rw [← Nat.xor_assoc, ← this]
    ac_rfl

/-! ### The record part through the masks of the positions -/

theorem xorL_map (l : List ℕ) (g : ℕ → ℕ) (f : ℕ → Bool) :
    xorL (l.map g) f = xorL l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem testBit_recVal (rec : ℕ → ℕ) (j : ℕ) :
    ∀ (bs : List Bool) (k : ℕ), (recVal rec bs k).testBit j =
      xorL (List.range bs.length) fun i => bs.getD i false && (rec (k + i)).testBit j
  | [], k => by simp [recVal]
  | b :: bs, k => by
    rw [recVal, Nat.testBit_xor, testBit_recVal rec j bs (k + 1), List.length_cons,
      List.range_succ_eq_map, xorL_cons, xorL_map]
    congr 1
    · cases b <;> simp
    · refine xorL_congr fun i _ => ?_
      simp [Nat.add_assoc, Nat.add_comm 1 i]

/-- The parity of the flips at the positions of a list, counted with multiplicity. -/
theorem xorL_getD_eq (bs : List Bool) :
    ∀ R : List ℕ, xorL R (fun m => bs.getD m false) =
      xorL (List.range bs.length) fun i => bs.getD i false && decide (R.count i % 2 = 1)
  | [] => by rw [xorL_nil, xorL_congr (g := fun _ => false) (fun i _ => by simp), xorL_false]
  | a :: R => by
    rw [xorL_cons, xorL_getD_eq bs R]
    by_cases ha : a < bs.length
    · rw [← xorL_single List.nodup_range (List.mem_range.2 ha) (bs.getD a false), ← xorL_xor]
      refine xorL_congr fun i _ => ?_
      rw [List.count_cons]
      by_cases h : i = a
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (R.count i) with h | h <;>
          cases bs.getD i false <;> simp [Nat.add_mod, h]
      · simp [h, show (a == i) = false from beq_eq_false_iff_ne.2 (Ne.symm h)]
    · rw [show bs.getD a false = false by
        simp [List.getD_eq_getElem?_getD, show bs.length ≤ a by omega], Bool.false_xor]
      refine xorL_congr fun i hi => ?_
      have : i ≠ a := fun e => ha (e ▸ List.mem_range.1 hi)
      rw [List.count_cons]
      simp [show (a == i) = false from beq_eq_false_iff_ne.2 (Ne.symm this)]

theorem recOf_lt (Fs : List Fn) (m : ℕ) : recOf Fs m < 2 ^ Fs.length := vals_lt _ _

theorem vals_recOf_eq (Fs : List Fn) (bs : List Bool) :
    recVal (recOf Fs) bs 0 = vals Fs fun f => xorL f.2 fun m => bs.getD m false := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_recVal, testBit_vals]
  split_ifs with hj
  · rw [xorL_getD_eq]
    refine xorL_congr fun i _ => ?_
    rw [Nat.zero_add, recOf, testBit_vals, dite_eq_left hj]
  · rw [← xorL_false (List.range bs.length)]
    refine xorL_congr fun i _ => ?_
    rw [recOf, testBit_vals, dite_eq_right hj, Bool.and_false]

/-- **The functionals of a branch through the record masks.** -/
theorem specVal_eq_specRec (pos : List ℕ) (Fs : List Fn) (ps : List (RawOp × (ℕ × ℕ)))
    (s : ℕ × ℕ) : specVal pos Fs ps s = specRec pos (Fs.map Prod.fst) (recOf Fs) 0 ps s := by
  rw [specVal, specRec, vals_xor, vals_recOf_eq, vals_map]
  rfl

/-! ### Single faults -/

theorem faultSum_single (pos : List ℕ) (l : ℕ) (m : ℕ × ℕ) :
    ∀ (Gs : List (List (ℕ × ℕ))) (k : ℕ),
      faultSum pos (single l m) Gs k =
        if h : k ≤ l ∧ l - k < Gs.length then vals Gs[l - k] (fun P => sympM pos P m) else 0
  | [], k => by simp [faultSum]
  | G :: Gs, k => by
    rw [faultSum, faultSum_single pos l m Gs (k + 1)]
    by_cases hk : k = l
    · subst hk
      have h0 : vals G (fun P => sympM pos P (single k m k)) = vals G fun P => sympM pos P m := by
        simp [single]
      rw [h0, dite_eq_right (by omega), dite_eq_left (by simp), Nat.xor_zero]
      simp
    · have h0 : vals G (fun P => sympM pos P (single l m k)) = 0 := by
        rw [vals_congr (g := fun _ => false) G fun P _ => by simp [single, hk, sympM_zero],
          vals_false]
      rw [h0, Nat.zero_xor]
      by_cases h : k + 1 ≤ l ∧ l - (k + 1) < Gs.length
      · rw [dite_eq_left h, dite_eq_left (by simp; omega)]
        have : l - k = (l - (k + 1)) + 1 := by omega
        simp only [this, List.getElem_cons_succ]
      · rw [dite_eq_right h, dite_eq_right]
        intro h'
        apply h
        refine ⟨by omega, ?_⟩
        simp only [List.length_cons] at h'
        omega

theorem vals_sympM_zero (pos : List ℕ) (G : List (ℕ × ℕ)) :
    vals G (fun P => sympM pos P (0, 0)) = 0 := by
  rw [vals_congr (g := fun _ => false) G fun P _ => sympM_zero pos P, vals_false]

/-- The swept operators at every location. -/
def sweepAt (Fs : List Fn) (L : List RawOp) : List (List (ℕ × ℕ)) :=
  (sweep (recOf Fs) (Fs.map Prod.fst) L 0).2

theorem length_sweepAt (Fs : List Fn) (L : List RawOp) : (sweepAt Fs L).length = L.length :=
  length_sweep_snd _ _ _ _

/-- **The functionals of a single fault are its swept value**: the encoded functionals `Fs` of the
branch of the instructions `L` with the single fault `m` at the position `l` are the pairings of
`m` with the operators swept back to `l`. -/
theorem specVal_single {pos : List ℕ} (hnd : pos.Nodup) (Fs : List Fn) (L : List RawOp)
    (hL : ∀ o ∈ L, Proper pos o) (l : ℕ) (hl : l < L.length) (m : ℕ × ℕ) :
    specVal pos Fs (pairs L (single l m)) (0, 0) =
      vals ((sweepAt Fs L)[l]'(by rw [length_sweepAt]; exact hl)) fun P => sympM pos P m := by
  rw [specVal_eq_specRec, pairs,
    specRec_sweep hnd _ _ (fun m => by rw [List.length_map]; exact recOf_lt Fs m) _ L hL 0,
    vals_sympM_zero, Nat.zero_xor, faultSum_single,
    dite_eq_left ⟨Nat.zero_le _, by rw [length_sweep_snd]; simpa using hl⟩]
  rfl

/-! ### The value of a fault from four bit fields -/

/-- The four bit fields of the operators `G` at the qubits of an instruction: their `X` and `Z`
bits at the first qubit, then at the second. -/
def colsOf (o : RawOp) (G : List (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  (vals G (·.1.testBit o.q0), vals G (·.2.testBit o.q0), vals G (·.1.testBit o.q1),
    vals G (·.2.testBit o.q1))

/-- The encoded value of the fault mask `m` at the instruction `o` from the bit fields `c`. -/
def maskVal (o : RawOp) (c : ℕ × ℕ × ℕ × ℕ) (m : ℕ × ℕ) : ℕ :=
  (if m.2.testBit o.q0 then c.1 else 0) ^^^ (if m.1.testBit o.q0 then c.2.1 else 0) ^^^
    if o.kind = .cnot then
      (if m.2.testBit o.q1 then c.2.2.1 else 0) ^^^ (if m.1.testBit o.q1 then c.2.2.2 else 0)
    else 0

/-- A pair of masks supported on the qubits of an instruction. -/
def SuppAt (o : RawOp) (m : ℕ × ℕ) : Prop :=
  ∀ i, i ≠ o.q0 → i ≠ o.q1 → m.1.testBit i = false ∧ m.2.testBit i = false

/-- A function supported on two distinct members of a list without repetition. -/
theorem xorL_pair {pos : List ℕ} (hnd : pos.Nodup) {a b : ℕ} (ha : a ∈ pos) (hb : b ∈ pos)
    (hab : a ≠ b) (f : ℕ → Bool) (hf : ∀ i, i ≠ a → i ≠ b → f i = false) :
    xorL pos f = (f a ^^ f b) := by
  rw [← xorL_single hnd ha (f a), ← xorL_single hnd hb (f b), ← xorL_xor]
  refine xorL_congr fun i _ => ?_
  by_cases h1 : i = a
  · subst h1; simp [hab]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2, hf i h1 h2]

theorem xorL_one {pos : List ℕ} (hnd : pos.Nodup) {a : ℕ} (ha : a ∈ pos) (f : ℕ → Bool)
    (hf : ∀ i, i ≠ a → f i = false) : xorL pos f = f a := by
  rw [← xorL_single hnd ha (f a)]
  refine xorL_congr fun i _ => ?_
  by_cases h1 : i = a
  · subst h1; simp
  · simp [h1, hf i h1]

theorem ite_xor_vals {α : Type*} (G : List α) (f : α → Bool) (c : Bool) :
    (if c = true then vals G f else 0) = vals G fun a => f a && c := by
  rw [vals_and]

/-- **The value of a fault from the bit fields** of the swept operators at its location. -/
theorem vals_eq_maskVal {pos : List ℕ} (hnd : pos.Nodup) {o : RawOp} (ho : Proper pos o)
    (h1 : o.kind ≠ .cnot → o.q1 = o.q0) (G : List (ℕ × ℕ)) (m : ℕ × ℕ) (hm : SuppAt o m) :
    vals G (fun P => sympM pos P m) = maskVal o (colsOf o G) m := by
  by_cases hc : o.kind = .cnot
  · simp only [maskVal, colsOf, hc, ↓reduceIte, ite_xor_vals, ← vals_xor]
    refine vals_congr _ fun P _ => ?_
    rw [sympM_eq_xorL, xorL_pair hnd ho.1 ho.2.1 (ho.2.2 hc) _ fun i h0 h1 => by
      simp [sympT, (hm i h0 h1).1, (hm i h0 h1).2]]
    rfl
  · simp only [maskVal, colsOf, hc, ↓reduceIte, ite_xor_vals, Nat.xor_zero, ← vals_xor]
    refine vals_congr _ fun P _ => ?_
    rw [sympM_eq_xorL, xorL_one hnd ho.1 _ fun i h0 => by
      have := hm i h0 (by rw [h1 hc]; exact h0)
      simp [sympT, this.1, this.2]]
    rfl

theorem suppAt_faultMask (o : RawOp) (a b c d : Bool) : SuppAt o (Num.faultMask o a b c d) := by
  intro i h0 h1
  simp [Num.faultMask, testBit_setBit, h0, h1]

theorem suppAt_of_mem_masksAt (o : RawOp) (m : ℕ × ℕ) (hm : m ∈ masksAt o) : SuppAt o m := by
  unfold masksAt at hm
  split_ifs at hm
  · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      exact h ▸ suppAt_faultMask _ _ _ _ _
  · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> exact h ▸ suppAt_faultMask _ _ _ _ _

/-! ### The list of the encoded single-fault signatures -/

/-- Reduce four numbers to numerals before continuing. -/
def forceC {α : Type} (c : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ × ℕ → α) : α :=
  force c.1 fun a => force c.2.1 fun b => force c.2.2.1 fun d => force c.2.2.2 fun e =>
    k (a, b, d, e)

theorem forceC_eq {α : Type} (c : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ × ℕ → α) : forceC c k = k c := by
  simp only [forceC, force_eq]

/-- The encoded signatures of the faults at one location with the swept operators `G`. -/
def locSigs (o : RawOp) (G : List (ℕ × ℕ)) : List ℕ :=
  forceC (colsOf o G) fun c => (masksAt o).map (maskVal o c)

/-- **The encoded signatures of all single faults** of the instructions `L`, for the functionals
`Fs`, from one backward sweep. -/
def sweepSigs (Fs : List Fn) (L : List RawOp) : List ℕ :=
  (L.zip (sweepAt Fs L)).flatMap fun p => locSigs p.1 p.2

/-! ### The abstract functionals of a numbered fragment -/

/-- The entry of a record at a position (`0` past the end). -/
def readF {n : ℕ} (t : Fin n → F2) (m : ℕ) : F2 := if h : m < n then t ⟨m, h⟩ else 0

theorem sum_map_b2f (R : List ℕ) (g : ℕ → Bool) :
    (R.map fun m => F2.ofBool (g m)).sum = F2.ofBool (xorL R g) := by
  induction R with
  | nil => rfl
  | cons i R ih => simp [ih]

theorem decide_b2f_eq_one (b : Bool) : decide (F2.ofBool b = 1) = b := by cases b <;> decide

namespace Num

variable {Q : Type} [Fintype Q] [DecidableEq Q] (N : Num Q)

/-- The symplectic pairing of the operator with masks `P` with a frame. -/
def pairA (P : ℕ × ℕ) (v : Symp Q F2) : F2 :=
  (fun q => F2.ofBool (P.1.testBit (N.ι q))) ⬝ᵥ Symp.z v +
    (fun q => F2.ofBool (P.2.testBit (N.ι q))) ⬝ᵥ Symp.x v

omit [DecidableEq Q] in
theorem pairA_dec {pos : List ℕ} (hpos : Enum N pos) (P s : ℕ × ℕ) :
    N.pairA P (N.dec s) = F2.ofBool (sympM pos P s) := by
  classical
  rw [sympM, b2f_xor, dotM_eq N hpos, dotM_eq N hpos]
  rfl

variable (L : List RawOp) (h : ∀ o ∈ L, N.Valid o)

/-- **The value of a functional on a branch** of a numbered fragment with faults `F` and no input
error: the pairing of `P` with the final frame plus the flips of the record at the positions `R`. -/
def absVal (f : Fn) (F : (N.frag L h).Loc → Symp Q F2) : F2 :=
  N.pairA f.1 ((N.frag L h).outFrame 0 F) +
    (f.2.map (readF (n := L.length) ((N.frag L h).flipIn 0 F))).sum

/-- **The encoded functionals of a branch** of a numbered fragment. -/
def absEnc (Fs : List Fn) (F : (N.frag L h).Loc → Symp Q F2) : ℕ :=
  bitsOf (Fs.map fun f => decide (N.absVal L h f F = 1))

/-- **The abstract functionals are computed by the bit-mask simulation.** -/
theorem absEnc_eq_specVal {pos : List ℕ} (hpos : Enum N pos) (Fs : List Fn) (fn : ℕ → ℕ × ℕ)
    (F : (N.frag L h).Loc → Symp Q F2) (hF : ∀ i : Fin L.length, F i = N.dec (fn i)) :
    N.absEnc L h Fs F = specVal pos Fs (pairs L fn) (0, 0) := by
  rw [absEnc, specVal, vals]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  have hout : (N.frag L h).outFrame 0 F = N.dec (natFold (pairs L fn) (0, 0)) := by
    rw [← N.dec_zero, N.outFrame_frag L h fn F hF, run_eq]
  have hrd : ∀ m, readF (n := L.length) ((N.frag L h).flipIn 0 F) m =
      F2.ofBool ((bitsSpec (pairs L fn) (0, 0)).getD m false) := by
    intro m
    unfold readF
    split_ifs with hm
    · rw [← N.dec_zero, N.flipIn_frag L h fn F hF (0, 0) ⟨m, hm⟩, run_eq, List.reverse_reverse]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [length_bitsSpec, length_pairs]; omega)]
      rfl
  rw [absVal, hout, N.pairA_dec hpos, List.map_congr_left fun m _ => hrd m, sum_map_b2f,
    ← b2f_xor, decide_b2f_eq_one]

omit [Fintype Q] [DecidableEq Q] in
theorem proper_of_valid {pos : List ℕ} (hpos : Enum N pos) (o : RawOp) (ho : N.Valid o) :
    Proper pos o :=
  ⟨ho.1 ▸ hpos.mem _, ho.2.1 ▸ hpos.mem _, ho.2.2.1⟩

/-- **The encoded signatures of the single faults lie in the list of the sweep**: if the encoding
of the value of an additive function `D` of the faults is the encoding of the functionals `Fs`,
then the encoding of every value of `D` on a single fault lies in `sweepSigs Fs L`. This is
`Reflect.Num.mem_sigList` with one backward sweep in place of one simulation per fault. -/
theorem mem_sweepSigs {pos : List ℕ} (hpos : Enum N pos) {M : Type*} [AddCommMonoid M]
    (D : ((N.frag L h).Loc → Symp Q F2) →+ M) (c : M → ℕ) (Fs : List Fn)
    (hc : ∀ F, c (D F) = N.absEnc L h Fs F) :
    ∀ x ∈ (N.frag L h).singleSigs D, c x ∈ sweepSigs Fs L := by
  rintro x ⟨l, p, -, hp, rfl⟩
  refine N.forall_single_of_masks L h (Pr := fun F => c (D F) ∈ sweepSigs Fs L)
    (fun l m hm => ?_) l p hp
  have hL : ∀ o ∈ L, Proper pos o := fun o ho => N.proper_of_valid hpos o (h o ho)
  have hl : l.val < (sweepAt Fs L).length := by rw [length_sweepAt]; exact l.isLt
  change c (D fun i : (N.frag L h).Loc => N.dec (single l.val m i.val)) ∈ _
  rw [hc]
  refine (congrArg (· ∈ sweepSigs Fs L)
    (N.absEnc_eq_specVal L h hpos Fs (single l.val m) _ fun _ => rfl)).mpr ?_
  rw [specVal_single hpos.nodup Fs L hL l.val l.isLt m,
    vals_eq_maskVal hpos.nodup (hL _ (List.getElem_mem _)) (h _ (List.getElem_mem _)).2.2.2 _ m
      (suppAt_of_mem_masksAt _ m hm)]
  rw [sweepSigs, List.mem_flatMap]
  refine ⟨(L[l], (sweepAt Fs L)[l.val]), ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    refine ⟨l.val, by simp [length_sweepAt], ?_⟩
    rw [List.getElem_zip]
    rfl
  · rw [locSigs, forceC_eq]
    exact List.mem_map.2 ⟨m, hm, rfl⟩

end Num

end FTQCLean.Tower.Reflect
