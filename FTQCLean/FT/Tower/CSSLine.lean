/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LineBitTower
import FTQCLean.FT.Tower.PauliCircuit

/-!
# CSS circuits on a single line: the plain SWAP conversion as a spread refinement

Gottesman (Section 15.2.2, p. 284) puts a fault-tolerant quantum computer on a single line of
qubits with nearest-neighbour gates. Plain SWAP gates move the qubits, and a single faulty SWAP may
damage two qubits of a block, so a distance-5 code is used. This file gives the model-independent
half of that construction for the CSS circuit model of `FTQCLean.FT.Tower.PauliCircuit`. Bit flips
are propagated in the X picture and phase flips in the Z picture.

## Main results

* `conv D path`: the conversion of a CSS circuit `D`. A `CNOT` from `a` to `b` becomes a *routed
  block*: the content of `b` is moved along the walk `path a b` by SWAP gates (three `CNOT`s each,
  `swapOps`), the `CNOT` acts, and the SWAPs are undone. The other locations are kept. Every SWAP
  location records the qubit it moves out of the way, its *occupant*.
* `exists_pic`, `exists_outcome`: in both pictures, the faults of the converted circuit on a set
  `Φ` act on the readout as faults of `D` on the parents of `Φ`.
* `refinement`: the conversion is a `LineBitTower.SpreadRefinement` (Section 16.3). The parents of
  a location are the location of `D` whose block it belongs to and, for a SWAP location, one more
  location (`att`). That location is chosen next to the error on the occupant (the next or the
  previous location of `D` acting on it), subject to a relation `ok`. The hypothesis `AttOK` says
  such a location exists, or else the error is *erased* because the occupant is next prepared.
* `card_parents_le`: every location has at most two parents.
* `noisy_conv_ideal`: the conversion keeps the ideal outcome distribution.
* `lineConv`, `isNN_lineConv`: with the walks `LineBitTower.linePath e` of a line `e : Q ≃ Fin M`,
  every `CNOT` of the converted circuit acts on neighbours of the line.
* `refineW`, `enumerator_refineW_le`: compose a spread refinement with the level reduction of an
  exRec wiring when the parents of every location lie in the same exRecs, for example in one cell
  (`SameCell`, `inExRec_of_sameCell`). The parents may lie in an EC gadget shared by two exRecs;
  Procedure 14.1's witnesses in the truncated exRecs stay disjoint. The malignant sets are the
  lifts of the `t + 1` element subsets of an exRec, and the enumerator is at most
  `C(#exRec, t + 1) B^(t + 1) q^⌈(t + 1) / 2⌉`. Here `B` bounds the number of locations sharing a
  parent.

## Model and restrictions

The model is CSS circuits whose locations prepare, apply `CNOT`, measure or wait, under Pauli
faults (the model of `CSSTower`). SWAP gates are not primitive: each is three `CNOT` locations,
and each of them can fail. The walks only need to avoid their control (`PathOK`). The
single-line placement and the attribution condition are proved for the `[[25, 1, 5]]` tower in
`FTQCLean.FT.Tower.BaconShor5Line`.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.1 (SWAP gates in
  a fault-tolerant circuit), Section 15.2.2 (p. 284: a single line with a distance-5 code) and
  Section 16.3 (gadgets with a spread).
* The bit analogue is `FTQCLean.FT.Tower.LineBitTower`; the two-line quantum analogue is
  `FTQCLean.FT.Tower.QuantumLocal`.
-/

open Finset CSSTower

namespace CSSLine

/-! ### Facts on one location -/

section StepFacts

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

@[simp]
theorem bool_zero : (0 : Bool) = false := rfl

@[simp]
theorem bool_add_false (x : Bool) : x + false = x := by cases x <;> rfl

@[simp]
theorem bool_false_add (x : Bool) : false + x = x := by cases x <;> rfl

@[simp]
theorem bool_add_self (x : Bool) : x + x = false := by cases x <;> rfl

theorem step_v_of_notMem (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L)
    {z : Q} (hz : z ∉ op.supp) : (step b l op f w s).v z = s.v z := by
  cases op <;> cases b <;>
    simp_all [step, Op.supp]

theorem step_r_of_ne (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L) {l' : L}
    (h : l' ≠ l) : (step b l op f w s).r l' = s.r l' := by
  cases op <;> cases b <;> simp_all [step]

/-- A location other than a measurement does not touch the record. -/
def NoMeas : Op Q → Prop
  | .meas _ => False
  | _ => True

theorem step_r_of_noMeas (b : Bool) (l : L) {op : Op Q} (h : NoMeas op) (f : PF) (w : Bool)
    (s : PSt Q L) : (step b l op f w s).r = s.r := by
  cases op <;> cases b <;> simp_all [step, NoMeas]

/-- The simp set unfolding one location. -/
macro "step_simp" : tactic =>
  `(tactic| (simp only [step, PSt.zero_v, PSt.zero_r, Pi.zero_apply, Function.update_apply,
    Pi.single_apply, Bool.false_eq_true, ↓reduceIte] <;> (try split_ifs) <;> simp_all))

/-- An error on a qubit untouched by a location stays as it is. -/
theorem step_single_of_notMem (b : Bool) (l : L) (op : Op Q) {w : Q} (c : Bool)
    (hw : w ∉ op.supp) :
    step b l op 0 false (⟨Pi.single w c, 0⟩ : PSt Q L) = ⟨Pi.single w c, 0⟩ := by
  cases op <;> cases b <;> simp only [Op.supp, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hw <;> ext z <;> step_simp

/-- A preparation erases an error on its qubit. -/
theorem step_prep_single (b : Bool) (l : L) (w : Q) (c : Bool) :
    step b l (.prep w) 0 false (⟨Pi.single w c, 0⟩ : PSt Q L) = 0 := by
  cases b <;> ext z <;> step_simp

/-- **An error on a qubit of a location, just before it, is a fault of the location.** -/
theorem exists_absorb (b : Bool) (l : L) (op : Op Q) {w : Q} (c : Bool) (hw : w ∈ op.supp) :
    ∃ h : PF, step b l op 0 false (⟨Pi.single w c, 0⟩ : PSt Q L) = step b l op h false 0 := by
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    exact ⟨0, by cases b <;> ext z <;> step_simp⟩
  | cnot a d h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases b
      · exact ⟨((c, c), false), by ext z <;> step_simp⟩
      · exact ⟨((c, false), false), by ext z <;> step_simp⟩
    · cases b
      · exact ⟨((false, c), false), by ext z <;> step_simp⟩
      · exact ⟨((c, c), false), by ext z <;> step_simp⟩
  | meas q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    cases b
    · exact ⟨((c, false), c), by ext z <;> step_simp⟩
    · exact ⟨((c, false), false), by ext z <;> step_simp⟩
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    exact ⟨((c, false), false), by ext z <;> step_simp⟩

/-- **A fault of a location can put an error on any of its qubits.** -/
theorem exists_inject (b : Bool) (l : L) (op : Op Q) {w : Q} (c : Bool) (hw : w ∈ op.supp) :
    ∃ h : PF, step b l op h false (0 : PSt Q L) = ⟨Pi.single w c, 0⟩ := by
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    exact ⟨((c, false), false), by cases b <;> ext z <;> step_simp⟩
  | cnot a d h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨((c, false), false), by cases b <;> ext z <;> step_simp⟩
    · exact ⟨((false, c), false), by cases b <;> ext z <;> step_simp⟩
  | meas q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    exact ⟨((c, false), false), by cases b <;> ext z <;> step_simp⟩
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hw
    subst hw
    exact ⟨((c, false), false), by ext z <;> step_simp⟩

end StepFacts

/-! ### Runs of lists of locations -/

section Runs

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem run_v_of_notMem (β : L → Bool) {P : List (L × Op Q)} (F : L → PF) (ω : L → Bool)
    (s : PSt Q L) {z : Q} (hz : ∀ x ∈ P, z ∉ x.2.supp) : (run β P F ω s).v z = s.v z := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih _ (fun y hy => hz y (List.mem_cons_of_mem _ hy)),
      step_v_of_notMem _ _ _ _ _ _ (hz x List.mem_cons_self)]

theorem run_r_of_noMeas (β : L → Bool) {P : List (L × Op Q)} (F : L → PF) (ω : L → Bool)
    (s : PSt Q L) (hP : ∀ x ∈ P, NoMeas x.2) : (run β P F ω s).r = s.r := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih _ (fun y hy => hP y (List.mem_cons_of_mem _ hy)),
      step_r_of_noMeas _ _ (hP x List.mem_cons_self)]

/-- An error on a qubit untouched by a program stays as it is. -/
theorem run_single_of_notMem (β : L → Bool) {P : List (L × Op Q)} {w : Q} (c : Bool)
    (hw : ∀ x ∈ P, w ∉ x.2.supp) :
    run β P 0 0 (⟨Pi.single w c, 0⟩ : PSt Q L) = ⟨Pi.single w c, 0⟩ := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons]
    have h := step_single_of_notMem (L := L) (β x.1) x.1 x.2 c (hw x List.mem_cons_self)
    simp only [Pi.zero_apply] at h ⊢
    rw [show (0 : Bool) = false from rfl, h]
    exact ih fun y hy => hw y (List.mem_cons_of_mem _ hy)

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_zero_add (s : PSt Q L) : 0 + s = s := by
  ext <;> simp

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_add_zero (s : PSt Q L) : s + 0 = s := by
  ext <;> simp

/-- The run without faults and tape is additive in the initial state. -/
theorem run_add_state (β : L → Bool) (P : List (L × Op Q)) (s s' : PSt Q L) :
    run β P 0 0 (s + s') = run β P 0 0 s + run β P 0 0 s' := by
  have h := run_add β P 0 0 0 0 s s'
  rw [add_zero, add_zero] at h
  exact h

theorem run_zero' (β : L → Bool) (P : List (L × Op Q)) {F : L → PF}
    (hF : ∀ x ∈ P, F x.1 = 0) : run β P F 0 0 = 0 := by
  rw [run_congr (F' := 0) (ω' := 0) (fun x hx => ⟨rfl, hF x hx, rfl⟩), run_zero]

/-- **The record of a run without tape is additive in the faults.** -/
theorem run_r_sum {ι : Type} (β : L → Bool) (P : List (L × Op Q)) (S : Finset ι)
    (f : ι → L → PF) : (run β P (∑ i ∈ S, f i) 0 0).r = ∑ i ∈ S, (run β P (f i) 0 0).r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [run_zero]; rfl
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    have h := run_add β P (f i) (∑ i ∈ S, f i) 0 0 0 0
    rw [add_zero, pst_zero_add] at h
    rw [h]
    rfl

end Runs

/-! ### SWAP gates and routed `CNOT`s -/

section Routed

variable {Q : Type} [DecidableEq Q]

/-- **A SWAP gate as three `CNOT`s** of one basis (in either basis the product is the SWAP). -/
def swapOps (p q : Q) : List (Op Q) :=
  if h : p = q then [] else [.cnot p q h, .cnot q p (Ne.symm h), .cnot p q h]

/-- The `CNOT` of a routed gate, from `a` to the end `p` of the walk. -/
def mainOp (a p : Q) : Op Q :=
  if h : a = p then .wait a else .cnot a p h

theorem mainOp_of_ne {a p : Q} (h : a ≠ p) : mainOp a p = .cnot a p h := by
  simp [mainOp, h]

/-- **The routed block of a `CNOT`** from `a` to the qubit on `p`: the content of `p` is moved
along the walk `qs` by SWAP gates, the `CNOT` acts on `a` and the end of the walk, and the SWAP
gates are undone. Every location of a SWAP gate records the qubit it moves out of the way (its
*occupant*); the `CNOT` has none. -/
def routed (a : Q) : Q → List Q → List (Op Q × Option Q)
  | p, [] => [(mainOp a p, none)]
  | p, q :: qs => (swapOps p q).map (fun o => (o, some q)) ++ routed a q qs ++
      (swapOps p q).map (fun o => (o, some q))

/-- **The block of a location**: a `CNOT` is routed along `path a b`, the other locations are
kept. -/
def blockOf (path : Q → Q → List Q) : Op Q → List (Op Q × Option Q)
  | .prep q => [(.prep q, none)]
  | .cnot a b _ => routed a b (path a b)
  | .meas q => [(.meas q, none)]
  | .wait q => [(.wait q, none)]

/-- The bits of `p` and `q` exchanged. -/
def swapV (p q : Q) (v : Q → Bool) : Q → Bool :=
  fun z => v (Equiv.swap p q z)

/-- The X picture of a `CNOT` of basis `b` from `a` to `p`, without fault. -/
def cnotV (b : Bool) (a p : Q) (v : Q → Bool) : Q → Bool :=
  if b then Function.update v a (v a + v p) else Function.update v p (v p + v a)

theorem step_cnot_zero {L : Type} [DecidableEq L] (b : Bool) (l : L) {a p : Q} (h : a ≠ p)
    (w : Bool) (s : PSt Q L) : step b l (.cnot a p h) 0 w s = ⟨cnotV b a p s.v, s.r⟩ := by
  cases b <;> ext z <;> simp only [step, cnotV, Prod.fst_zero, Prod.snd_zero,
    Function.update_apply, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all

/-- **Three `CNOT`s of one basis make a SWAP.** -/
theorem swap3 (c : Bool) {p q : Q} (h : p ≠ q) (v : Q → Bool) :
    cnotV c p q (cnotV c q p (cnotV c p q v)) = swapV p q v := by
  funext z
  cases c <;> simp only [cnotV, swapV, Function.update_apply, Equiv.swap_apply_def,
    Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> grind

/-- **Conjugating a `CNOT` by a SWAP moves its target.** -/
theorem swapV_cnotV_swapV (b : Bool) {a p q : Q} (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    (v : Q → Bool) : swapV p q (cnotV b a q (swapV p q v)) = cnotV b a p v := by
  funext z
  cases b <;> simp only [cnotV, swapV, Function.update_apply, Equiv.swap_apply_def,
    Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all

theorem swapV_apply_of_ne {p q z : Q} (hp : z ≠ p) (hq : z ≠ q) (v : Q → Bool) :
    swapV p q v z = v z := by
  simp [swapV, Equiv.swap_apply_of_ne_of_ne hp hq]

theorem cnotV_apply_of_ne (b : Bool) {a p z : Q} (ha : z ≠ a) (hp : z ≠ p) (v : Q → Bool) :
    cnotV b a p v z = v z := by
  cases b <;> simp [cnotV, ha, hp]

theorem occ_mem_routed {a : Q} : ∀ {qs : List Q} {p : Q} {o : Op Q} {w : Q},
    (o, some w) ∈ routed a p qs → w ∈ qs
  | [], p, o, w, h => by simp [routed] at h
  | q :: qs, p, o, w, h => by
    simp only [routed, List.mem_append, List.mem_map] at h
    rcases h with (⟨_, -, he⟩ | h) | ⟨_, -, he⟩
    · cases he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (occ_mem_routed h)
    · cases he; exact List.mem_cons_self

theorem noMeas_of_mem_swapOps {p q : Q} {o : Op Q} (h : o ∈ swapOps p q) : NoMeas o := by
  unfold swapOps at h
  split_ifs at h
  · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial

theorem noMeas_routed {a : Q} : ∀ {qs : List Q} {p : Q} {y : Op Q × Option Q},
    y ∈ routed a p qs → NoMeas y.1
  | [], p, y, h => by
    simp only [routed, List.mem_singleton] at h
    subst h
    unfold mainOp
    split_ifs <;> trivial
  | q :: qs, p, y, h => by
    simp only [routed, List.mem_append, List.mem_map] at h
    rcases h with (⟨o, ho, rfl⟩ | h) | ⟨o, ho, rfl⟩
    · exact noMeas_of_mem_swapOps ho
    · exact noMeas_routed h
    · exact noMeas_of_mem_swapOps ho

/-- **The `CNOT`s of a routed block act on consecutive points of the walk, or on `a` and the end of
the walk.** -/
theorem cnot_mem_routed {a : Q} : ∀ {qs : List Q} {p : Q} {u v : Q} {h : u ≠ v} {o : Option Q},
    (.cnot u v h, o) ∈ routed a p qs → (u, v) ∈ LocalFrame.walkSwaps p qs ∨
      (v, u) ∈ LocalFrame.walkSwaps p qs ∨ (u = a ∧ v = LocalFrame.walkEnd p qs)
  | [], p, u, v, h, o, hm => by
    simp only [routed, List.mem_singleton, Prod.mk.injEq, mainOp] at hm
    split_ifs at hm with hap
    · exact absurd hm.1 (by simp)
    · obtain ⟨he, -⟩ := hm
      cases he
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | q :: qs, p, u, v, h, o, hm => by
    simp only [routed, List.mem_append, List.mem_map, Prod.mk.injEq] at hm
    have hsw : ∀ x ∈ swapOps p q, x = .cnot u v h → (u, v) ∈ LocalFrame.walkSwaps p (q :: qs) ∨
        (v, u) ∈ LocalFrame.walkSwaps p (q :: qs) := by
      intro x hx hxe
      unfold swapOps at hx
      split_ifs at hx with hpq
      · simp at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> cases hxe <;> simp [LocalFrame.walkSwaps]
    rcases hm with (⟨x, hx, hxe, -⟩ | hm) | ⟨x, hx, hxe, -⟩
    · exact (hsw x hx hxe).elim Or.inl (fun h => Or.inr (Or.inl h))
    · rcases cnot_mem_routed hm with h1 | h1 | h1
      · exact Or.inl (by simp [LocalFrame.walkSwaps, h1])
      · exact Or.inr (Or.inl (by simp [LocalFrame.walkSwaps, h1]))
      · exact Or.inr (Or.inr (by simpa [LocalFrame.walkEnd] using h1))
    · exact (hsw x hx hxe).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- A routed block has exactly one location without occupant, its `CNOT`. -/
theorem countP_routed (a : Q) :
    ∀ (qs : List Q) (p : Q), (routed a p qs).countP (fun y => y.2.isNone) = 1
  | [], p => by simp [routed]
  | q :: qs, p => by
    simp [routed, List.countP_append, countP_routed a qs q, List.countP_map, Function.comp_def]

end Routed

/-! ### Labelled blocks and their runs -/

section Labels

variable {Q L : Type}

/-- **The raw labels of a converted circuit**: a location `l` of `D` and, for a location of a SWAP
gate of the block of `l`, its position in the block and its occupant. -/
abbrev RL (L Q : Type) : Type := L × Option (ℕ × Q)

/-- The locations of the block of `l`, labelled from the position `n`. -/
def labB (l : L) : List (Op Q × Option Q) → ℕ → List (RL L Q × Op Q)
  | [], _ => []
  | y :: B, n => ((l, y.2.map fun w => (n, w)), y.1) :: labB l B (n + 1)

@[simp]
theorem labB_nil (l : L) (n : ℕ) : labB l ([] : List (Op Q × Option Q)) n = [] := rfl

@[simp]
theorem labB_cons (l : L) (y : Op Q × Option Q) (B : List (Op Q × Option Q)) (n : ℕ) :
    labB l (y :: B) n = ((l, y.2.map fun w => (n, w)), y.1) :: labB l B (n + 1) := rfl

theorem labB_append (l : L) (B B' : List (Op Q × Option Q)) (n : ℕ) :
    labB l (B ++ B') n = labB l B n ++ labB l B' (n + B.length) := by
  induction B generalizing n with
  | nil => simp
  | cons y B ih =>
    rw [List.cons_append, labB_cons, labB_cons, ih, List.length_cons, List.cons_append]
    congr 3
    omega

theorem mem_labB {l : L} {B : List (Op Q × Option Q)} {n : ℕ} {x : RL L Q × Op Q}
    (h : x ∈ labB l B n) :
    x.1.1 = l ∧ (x.2, x.1.2.map Prod.snd) ∈ B ∧
      ∀ i w, x.1.2 = some (i, w) → n ≤ i ∧ i < n + B.length := by
  induction B generalizing n with
  | nil => simp at h
  | cons y B ih =>
    rw [labB_cons, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨rfl, ?_, fun i w hw => ?_⟩
      · simp only [Option.map_map]
        convert List.mem_cons_self (a := y) (l := B)
        cases y.2 <;> rfl
      · obtain ⟨w', hw', he⟩ := Option.map_eq_some_iff.mp hw
        cases he
        simp
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨h1, List.mem_cons_of_mem _ h2, fun i w hw => by
        have := h3 i w hw
        simp only [List.length_cons]
        omega⟩

theorem nodup_labB (l : L) (B : List (Op Q × Option Q)) (n : ℕ)
    (hB : B.countP (fun y => y.2.isNone) ≤ 1) : ((labB l B n).map Prod.fst).Nodup := by
  induction B generalizing n with
  | nil => simp
  | cons y B ih =>
    rw [labB_cons, List.map_cons, List.nodup_cons]
    have hB' : B.countP (fun y => y.2.isNone) ≤ 1 := by
      rw [List.countP_cons] at hB
      omega
    refine ⟨fun h => ?_, ih (n + 1) hB'⟩
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
    obtain ⟨-, h2, h3⟩ := mem_labB hx
    rcases hy : y.2 with _ | w
    · rw [hy] at hxe
      have hx2 : x.1.2 = none := by rw [hxe]; rfl
      rw [hx2] at h2
      have hpos : 0 < B.countP (fun y => y.2.isNone) :=
        List.countP_pos_iff.mpr ⟨_, h2, rfl⟩
      have hn : (y.2.isNone) = true := by rw [hy]; rfl
      rw [List.countP_cons, ite_eq_left_iff.mpr (fun h => absurd hn h)] at hB
      omega
    · rw [hy] at hxe
      have hx2 : x.1.2 = some (n, w) := by rw [hxe]; rfl
      have := (h3 n w hx2).1
      omega

/-- The bases of the converted circuit: the basis of the location of `D` for its `CNOT` and its
other locations, the fixed basis `c` for the `CNOT`s of the SWAP gates. -/
def bas (β : L → Bool) (c : Bool) (y : RL L Q) : Bool :=
  if y.2.isSome then c else β y.1

@[simp]
theorem bas_none (β : L → Bool) (c : Bool) (l : L) : bas β c ((l, none) : RL L Q) = β l := rfl

@[simp]
theorem bas_some (β : L → Bool) (c : Bool) (l : L) (x : ℕ × Q) :
    bas β c ((l, some x) : RL L Q) = c := rfl

/-- The Z picture of the converted circuit is its X picture for the opposite bases. -/
theorem not_bas (β : L → Bool) (c : Bool) (y : RL L Q) :
    (!bas β c y) = bas (fun l => !β l) (!c) y := by
  unfold bas
  split_ifs <;> rfl

variable [DecidableEq Q]

theorem labB_swap (l : L) {p q : Q} (h : p ≠ q) (n : ℕ) :
    labB l ((swapOps p q).map fun o => (o, some q)) n =
      [((l, some (n, q)), .cnot p q h), ((l, some (n + 1, q)), .cnot q p (Ne.symm h)),
        ((l, some (n + 2, q)), .cnot p q h)] := by
  simp [swapOps, h]

theorem length_swapOps {p q : Q} (h : p ≠ q) : (swapOps p q).length = 3 := by
  simp [swapOps, h]

theorem noMeas_of_mem_labB_routed {l : L} {a p : Q} {qs : List Q} {n : ℕ} {x : RL L Q × Op Q}
    (hx : x ∈ labB l (routed a p qs) n) : NoMeas x.2 :=
  noMeas_routed (mem_labB hx).2.1

variable [DecidableEq L]

/-- **A SWAP gate without fault exchanges the two bits.** -/
theorem run_swap (β : L → Bool) (c : Bool) (l : L) {p q : Q} (h : p ≠ q) (n : ℕ)
    {F : RL L Q → PF} (ω : RL L Q → Bool) (s : PSt Q (RL L Q))
    (hF : ∀ y ∈ labB l ((swapOps p q).map fun o => (o, some q)) n, F y.1 = 0) :
    run (bas β c) (labB l ((swapOps p q).map fun o => (o, some q)) n) F ω s =
      ⟨swapV p q s.v, s.r⟩ := by
  rw [labB_swap l h n] at hF ⊢
  have h1 := hF _ List.mem_cons_self
  have h2 := hF _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := hF _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only at h1 h2 h3
  simp only [run_cons, run_nil, bas_some, h1, h2, h3, step_cnot_zero]
  rw [swap3 c h]

/-- A SWAP gate, faulty or not, touches only its two qubits and no record. -/
theorem run_swap_v (β : L → Bool) (c : Bool) (l : L) {p q : Q} (n : ℕ) (F : RL L Q → PF)
    (ω : RL L Q → Bool) (s : PSt Q (RL L Q)) {z : Q} (hzp : z ≠ p) (hzq : z ≠ q) :
    (run (bas β c) (labB l ((swapOps p q).map fun o => (o, some q)) n) F ω s).v z = s.v z := by
  refine run_v_of_notMem _ _ _ _ fun x hx => ?_
  obtain ⟨-, h2, -⟩ := mem_labB hx
  obtain ⟨o, ho, he⟩ := List.mem_map.mp h2
  have : o = x.2 := congrArg Prod.fst he
  subst this
  unfold swapOps at ho
  split_ifs at ho
  · simp at ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h | h | h <;> rw [h] <;> simp [Op.supp, hzp, hzq]

/-- **A routed `CNOT` without fault acts as the `CNOT`.** -/
theorem run_routed_ideal (β : L → Bool) (c : Bool) (l : L) {a : Q} :
    ∀ (qs : List Q) (p : Q) (n : ℕ), (a :: p :: qs).Nodup → ∀ (F : RL L Q → PF)
      (ω : RL L Q → Bool) (s : PSt Q (RL L Q)), (∀ y ∈ labB l (routed a p qs) n, F y.1 = 0) →
      run (bas β c) (labB l (routed a p qs) n) F ω s = ⟨cnotV (β l) a p s.v, s.r⟩
  | [], p, n, hnd, F, ω, s, hF => by
    have hap : a ≠ p := fun h => by simp [h] at hnd
    have hF' := hF ((l, none), mainOp a p) (by simp [routed])
    simp only [routed, mainOp_of_ne hap, labB_cons, labB_nil, Option.map_none] at hF' ⊢
    simp only [run_cons, run_nil, bas_none, hF', step_cnot_zero]
  | q :: qs, p, n, hnd, F, ω, s, hF => by
    have hpq : p ≠ q := by simp at hnd; tauto
    have hap : a ≠ p := by simp at hnd; tauto
    have haq : a ≠ q := by simp at hnd; tauto
    have hnd' : (a :: q :: qs).Nodup := by simp at hnd ⊢; tauto
    rw [routed, labB_append, labB_append] at hF ⊢
    rw [run_append, run_append, run_swap β c l hpq n ω s
      (fun y hy => hF y (List.mem_append_left _ (List.mem_append_left _ hy))),
      run_routed_ideal β c l qs q _ hnd' F ω _
      (fun y hy => hF y (List.mem_append_left _ (List.mem_append_right _ hy))),
      run_swap β c l hpq _ ω _ (fun y hy => hF y (List.mem_append_right _ hy))]
    simp only
    rw [swapV_cnotV_swapV _ hap haq hpq]

/-- **A routed `CNOT`, faulty or not, keeps the bits of the qubits other than its two qubits and
the occupants of its faulty SWAP locations.** -/
theorem run_routed_v (β : L → Bool) (c : Bool) (l : L) {a : Q} :
    ∀ (qs : List Q) (p : Q) (n : ℕ), (a :: p :: qs).Nodup → ∀ (F : RL L Q → PF)
      (ω : RL L Q → Bool) (s : PSt Q (RL L Q)) (z : Q), z ≠ a → z ≠ p →
      (∀ y ∈ labB l (routed a p qs) n, y.1.2.map Prod.snd = some z → F y.1 = 0) →
      (run (bas β c) (labB l (routed a p qs) n) F ω s).v z = s.v z
  | [], p, n, hnd, F, ω, s, z, hza, hzp, _ => by
    simp only [routed, labB_cons, labB_nil, run_cons, run_nil]
    refine step_v_of_notMem _ _ _ _ _ _ ?_
    unfold mainOp
    split_ifs <;> simp [Op.supp, hza, hzp]
  | q :: qs, p, n, hnd, F, ω, s, z, hza, hzp, hF => by
    have hpq : p ≠ q := by simp at hnd; tauto
    have hnd' : (a :: q :: qs).Nodup := by simp at hnd ⊢; tauto
    have hpqs : p ∉ qs := by simp at hnd; tauto
    rw [routed, labB_append, labB_append] at hF ⊢
    rw [run_append, run_append]
    by_cases hzq : z = q
    · subst hzq
      have hocc : ∀ m, ∀ y ∈ labB l ((swapOps p z).map fun o => (o, some z)) m,
          y.1.2.map Prod.snd = some z := by
        intro m y hy
        obtain ⟨-, h2, -⟩ := mem_labB hy
        obtain ⟨o, -, he⟩ := List.mem_map.mp h2
        exact (congrArg Prod.snd he).symm
      have hap : a ≠ p := by simp at hnd; tauto
      rw [run_swap β c l hpq _ ω _ (fun y hy => hF y (List.mem_append_right _ hy) (hocc _ y hy))]
      simp only [swapV, Equiv.swap_apply_right]
      rw [run_routed_v β c l qs z _ hnd' F ω _ p (Ne.symm hap) hpq (fun y hy hyp => absurd ?_ hpqs),
        run_swap β c l hpq n ω s (fun y hy => hF y (List.mem_append_left _
          (List.mem_append_left _ hy)) (hocc _ y hy))]
      · simp [swapV]
      · obtain ⟨-, h2, -⟩ := mem_labB hy
        rw [hyp] at h2
        exact occ_mem_routed h2
    · rw [run_swap_v β c l _ F ω _ hzp hzq, run_routed_v β c l qs q _ hnd' F ω _ z hza hzq
        (fun y hy hyz => hF y (List.mem_append_left _ (List.mem_append_right _ hy)) hyz),
        run_swap_v β c l _ F ω _ hzp hzq]

end Labels

/-! ### The converted program, without faults -/

section Prog

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The converted program**: every location replaced by its labelled block. -/
def rawProg (path : Q → Q → List Q) (P : List (L × Op Q)) : List (RL L Q × Op Q) :=
  P.flatMap fun x => labB x.1 (blockOf path x.2) 0

omit [DecidableEq L] in
theorem rawProg_cons (path : Q → Q → List Q) (x : L × Op Q) (P : List (L × Op Q)) :
    rawProg path (x :: P) = labB x.1 (blockOf path x.2) 0 ++ rawProg path P :=
  List.flatMap_cons

omit [DecidableEq L] in
theorem rawProg_append (path : Q → Q → List Q) (P P' : List (L × Op Q)) :
    rawProg path (P ++ P') = rawProg path P ++ rawProg path P' :=
  List.flatMap_append

omit [DecidableEq L] in
theorem mem_rawProg {path : Q → Q → List Q} {P : List (L × Op Q)} {y : RL L Q × Op Q}
    (h : y ∈ rawProg path P) : ∃ x ∈ P, y ∈ labB x.1 (blockOf path x.2) 0 :=
  List.mem_flatMap.mp h

omit [DecidableEq L] in
theorem fst_mem_of_mem_rawProg {path : Q → Q → List Q} {P : List (L × Op Q)}
    {y : RL L Q × Op Q} (h : y ∈ rawProg path P) : y.1.1 ∈ P.map Prod.fst := by
  obtain ⟨x, hx, hy⟩ := mem_rawProg h
  rw [(mem_labB hy).1]
  exact List.mem_map_of_mem hx

/-- **Safe walks**: the walk of every `CNOT` repeats no qubit and avoids the two qubits of the
gate. -/
def PathOK (path : Q → Q → List Q) (P : List (L × Op Q)) : Prop :=
  ∀ x ∈ P, ∀ a b h, x.2 = .cnot a b h → (a :: b :: path a b).Nodup

/-- **A state of the converted circuit read as a state of `D`**: the same bits, and the record of
a location of `D` at its main location (the location without occupant of its block). -/
def Rel (s' : PSt Q (RL L Q)) (s : PSt Q L) : Prop :=
  s'.v = s.v ∧ ∀ l, s'.r (l, none) = s.r l

omit [DecidableEq Q] [DecidableEq L] in
theorem rel_zero : Rel (0 : PSt Q (RL L Q)) (0 : PSt Q L) :=
  ⟨rfl, fun _ => rfl⟩

theorem rel_step (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) {s' : PSt Q (RL L Q)}
    {s : PSt Q L} (h : Rel s' s) : Rel (step b (l, none) op f w s') (step b l op f w s) := by
  obtain ⟨hv, hr⟩ := h
  cases op <;> cases b <;> refine ⟨?_, fun l' => ?_⟩ <;>
    simp [step, hv, hr, Function.update_apply]

/-- **A block without fault acts as its location.** -/
theorem run_block_ideal (β : L → Bool) (c : Bool) (path : Q → Q → List Q) {x : L × Op Q}
    (hx : ∀ a b h, x.2 = .cnot a b h → (a :: b :: path a b).Nodup) (ω : RL L Q → Bool)
    {s' : PSt Q (RL L Q)} {s : PSt Q L} (h : Rel s' s) :
    Rel (run (bas β c) (labB x.1 (blockOf path x.2) 0) 0 ω s')
      (step (β x.1) x.1 x.2 0 (ω (x.1, none)) s) := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    simp only [blockOf, labB_cons, labB_nil, Option.map_none, run_cons, run_nil, bas_none,
      Pi.zero_apply]
    exact rel_step _ _ _ _ _ h
  | meas q =>
    simp only [blockOf, labB_cons, labB_nil, Option.map_none, run_cons, run_nil, bas_none,
      Pi.zero_apply]
    exact rel_step _ _ _ _ _ h
  | wait q =>
    simp only [blockOf, labB_cons, labB_nil, Option.map_none, run_cons, run_nil, bas_none,
      Pi.zero_apply]
    exact rel_step _ _ _ _ _ h
  | cnot a b hab =>
    have hnd := hx a b hab rfl
    simp only [blockOf]
    rw [run_routed_ideal β c l _ b 0 hnd 0 ω s' (fun _ _ => rfl), step_cnot_zero]
    exact ⟨by rw [h.1], h.2⟩

/-- **The converted program without faults acts as `D`.** -/
theorem run_rawProg_ideal (β : L → Bool) (c : Bool) (path : Q → Q → List Q)
    (ω : RL L Q → Bool) : ∀ (P : List (L × Op Q)), PathOK path P →
      ∀ {s' : PSt Q (RL L Q)} {s : PSt Q L}, Rel s' s →
        Rel (run (bas β c) (rawProg path P) 0 ω s') (run β P 0 (fun l => ω (l, none)) s)
  | [], _, _, _, h => h
  | x :: P, hP, s', s, h => by
    rw [rawProg_cons, run_append, run_cons]
    exact run_rawProg_ideal β c path ω P (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (run_block_ideal β c path (hP x List.mem_cons_self) ω h)

end Prog

/-! ### Attributing the faults of SWAP gates -/

section Attr

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- `y` is the **next location** after the location `l` acting on `w`. -/
def AdjA (P : List (L × Op Q)) (l : L) (y : L × Op Q) (w : Q) : Prop :=
  ∃ pre x mid post, x.1 = l ∧ P = pre ++ x :: (mid ++ y :: post) ∧ w ∈ y.2.supp ∧
    ∀ z ∈ mid, w ∉ z.2.supp

/-- `y` is the **previous location** before the location `l` acting on `w`. -/
def AdjB (P : List (L × Op Q)) (l : L) (y : L × Op Q) (w : Q) : Prop :=
  ∃ pre x mid post, x.1 = l ∧ P = pre ++ y :: (mid ++ x :: post) ∧ w ∈ y.2.supp ∧
    ∀ z ∈ mid, w ∉ z.2.supp

/-- **The qubit `w` is next prepared, or never used again**: the first location of the program
acting on `w`, if any, is a preparation of `w`. -/
def Kills (w : Q) : List (L × Op Q) → Prop
  | [] => True
  | y :: P => if w ∈ y.2.supp then y.2 = .prep w else Kills w P

/-- An error on `w` just after the location `l` is **erased**: after `l` the qubit `w` is next
prepared, or never used. -/
def Erased (P : List (L × Op Q)) (l : L) (w : Q) : Prop :=
  ∃ pre x post, x.1 = l ∧ P = pre ++ x :: post ∧ Kills w post

open Classical in
/-- **The location charged with a fault of a SWAP gate of the block of `l` moving `w`**: a
location adjacent to `l` on `w` (the next or the previous one acting on `w`) related to `l` by
`ok`, if there is one. -/
noncomputable def att (P : List (L × Op Q)) (ok : L → L → Prop) (l : L) (w : Q) : Finset L :=
  if h : ∃ y ∈ P, ok l y.1 ∧ (AdjA P l y w ∨ AdjB P l y w) then {(Classical.choose h).1}
  else ∅

/-- **The parents of a location of the converted circuit**: the location of `D` whose block it
belongs to and, for a location of a SWAP gate moving the occupant `w`, the location charged with
the error on `w`. -/
noncomputable def parents (P : List (L × Op Q)) (ok : L → L → Prop) (y : RL L Q) : Finset L :=
  match y.2 with
  | none => {y.1}
  | some (_, w) => insert y.1 (att P ok y.1 w)

/-- **The attribution condition**: for every occupant `w` of the walk of a `CNOT` at `l`, either
there is an adjacent location on `w` related to `l` by `ok`, or an error on `w` after `l` is
erased. -/
def AttOK (path : Q → Q → List Q) (P : List (L × Op Q)) (ok : L → L → Prop) : Prop :=
  ∀ x ∈ P, ∀ a b h, x.2 = .cnot a b h → ∀ w ∈ path a b,
    (∃ y ∈ P, ok x.1 y.1 ∧ (AdjA P x.1 y w ∨ AdjB P x.1 y w)) ∨ Erased P x.1 w

omit [DecidableEq Q] in
theorem self_mem_parents (P : List (L × Op Q)) (ok : L → L → Prop) (y : RL L Q) :
    y.1 ∈ parents P ok y := by
  unfold parents
  split <;> simp

omit [DecidableEq Q] in
theorem mem_parents {P : List (L × Op Q)} {ok : L → L → Prop} {y : RL L Q} {l : L}
    (h : l ∈ parents P ok y) : l = y.1 ∨ (ok y.1 l ∧ ∃ op, (l, op) ∈ P) := by
  unfold parents at h
  split at h
  · exact Or.inl (mem_singleton.mp h)
  · rcases mem_insert.mp h with h | h
    · exact Or.inl h
    · right
      unfold att at h
      split_ifs at h with hex
      · rw [mem_singleton] at h
        subst h
        exact ⟨(Classical.choose_spec hex).2.1, _, (Classical.choose_spec hex).1⟩
      · simp at h

omit [DecidableEq Q] in
theorem card_parents_le (P : List (L × Op Q)) (ok : L → L → Prop) (y : RL L Q) :
    #(parents P ok y) ≤ 2 := by
  unfold parents
  split
  · simp
  · refine (card_insert_le _ _).trans ?_
    unfold att
    split_ifs <;> simp

theorem run_kills (β : L → Bool) {w : Q} (c : Bool) :
    ∀ P : List (L × Op Q), Kills w P → (run β P 0 0 (⟨Pi.single w c, 0⟩ : PSt Q L)).r = 0
  | [], _ => rfl
  | y :: P, h => by
    rw [run_cons]
    unfold Kills at h
    split_ifs at h with hw
    · obtain ⟨l, op⟩ := y
      simp only at h
      subst h
      simp only [Pi.zero_apply, bool_zero]
      rw [step_prep_single, run_zero]
      rfl
    · simp only [Pi.zero_apply, bool_zero]
      rw [step_single_of_notMem _ _ _ _ hw]
      exact run_kills β c P h

omit [DecidableEq L] in
theorem kills_append {w : Q} : ∀ {A B : List (L × Op Q)}, Kills w A → Kills w B →
    Kills w (A ++ B)
  | [], _, _, hB => hB
  | y :: A, B, hA, hB => by
    rw [List.cons_append]
    unfold Kills at hA ⊢
    split_ifs at hA ⊢ with hw
    · exact hA
    · exact kills_append hA hB

omit [DecidableEq L] in
theorem kills_of_notMem {w : Q} : ∀ {A : List (L × Op Q)}, (∀ x ∈ A, w ∉ x.2.supp) → Kills w A
  | [], _ => trivial
  | y :: A, h => by
    unfold Kills
    simp only [h y List.mem_cons_self, ↓reduceIte]
    exact kills_of_notMem fun x hx => h x (List.mem_cons_of_mem _ hx)

omit [DecidableEq L] in
theorem kills_flatMap {α : Type} {w : Q} (f : α → List (L × Op Q)) :
    ∀ {A : List α}, (∀ a ∈ A, Kills w (f a)) → Kills w (A.flatMap f)
  | [], _ => trivial
  | a :: A, h => by
    rw [List.flatMap_cons]
    exact kills_append (h a List.mem_cons_self)
      (kills_flatMap f fun b hb => h b (List.mem_cons_of_mem _ hb))

omit [DecidableEq L] in
/-- **The next location acting on a qubit**, if any. -/
theorem kills_or_next (w : Q) : ∀ post : List (L × Op Q), Kills w post ∨
    ∃ mid y post', post = mid ++ y :: post' ∧ w ∈ y.2.supp ∧ ∀ z ∈ mid, w ∉ z.2.supp
  | [] => Or.inl trivial
  | z :: post => by
    by_cases hz : w ∈ z.2.supp
    · exact Or.inr ⟨[], z, post, rfl, hz, by simp⟩
    · rcases kills_or_next w post with h | ⟨mid, y, post', h1, h2, h3⟩
      · left
        unfold Kills
        simp only [hz, ↓reduceIte]
        exact h
      · right
        refine ⟨z :: mid, y, post', by rw [h1]; rfl, h2, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact h3 x hx

omit [DecidableEq L] in
/-- **Every walk can be attributed**, with no condition on the attributed location: the next
location acting on the occupant, or none. -/
theorem attOK_true (path : Q → Q → List Q) (P : List (L × Op Q)) :
    AttOK path P (fun _ _ => True) := by
  unfold AttOK
  intro x hx a b h _ w _
  obtain ⟨pre, post, hdec⟩ := List.append_of_mem hx
  rcases kills_or_next w post with hk | ⟨mid, y, post', rfl, hw, hmid⟩
  · exact Or.inr ⟨pre, x, post, rfl, hdec, hk⟩
  · exact Or.inl ⟨y, by rw [hdec]; simp, trivial, Or.inl ⟨pre, x, mid, post', rfl, hdec, hw,
      hmid⟩⟩

omit [DecidableEq Q] [DecidableEq L] in
/-- The decomposition of a program at a location is unique. -/
theorem eq_of_decomp {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) :
    ∀ {pre pre' post post' : List (L × Op Q)} {x x' : L × Op Q}, x.1 = x'.1 →
      P = pre ++ x :: post → P = pre' ++ x' :: post' → pre = pre' ∧ x = x' ∧ post = post'
  | [], [], post, post', x, x', _, h, h' => by
    rw [h] at h'
    simp only [List.nil_append, List.cons.injEq] at h'
    exact ⟨rfl, h'.1, h'.2⟩
  | [], z :: pre', post, post', x, x', hx, h, h' => by
    exfalso
    rw [h] at h' hP
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rw [List.nil_append, List.map_cons, List.nodup_cons] at hP
    exact hP.1 (List.mem_map.mpr ⟨x', by simp, hx.symm⟩)
  | z :: pre, [], post, post', x, x', hx, h, h' => by
    exfalso
    rw [h'] at h hP
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.nil_append, List.map_cons, List.nodup_cons] at hP
    exact hP.1 (List.mem_map.mpr ⟨x, by simp, hx⟩)
  | z :: pre, z' :: pre', post, post', x, x', hx, h, h' => by
    rw [h] at h'
    simp only [List.cons_append, List.cons.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    rw [h, List.cons_append, List.map_cons, List.nodup_cons] at hP
    obtain ⟨e1, e2, e3⟩ := eq_of_decomp hP.2 hx rfl h'
    exact ⟨by rw [e1], e2, e3⟩

/-- **A single fault in a program**: the run with a fault at the location `x` only is the run of
the rest of the program from the fault. -/
theorem run_single_at (β : L → Bool) {P pre post : List (L × Op Q)} {x : L × Op Q}
    (hP : (P.map Prod.fst).Nodup) (h : P = pre ++ x :: post) (g : PF) :
    run β P (Pi.single x.1 g) 0 0 = run β post 0 0 (step (β x.1) x.1 x.2 g false 0) := by
  have hnd := hP
  rw [h, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hpre : x.1 ∉ pre.map Prod.fst := fun hm => hnd.2.2 _ hm _ List.mem_cons_self rfl
  have hpost : x.1 ∉ post.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
  rw [h, run_append, run_cons, run_zero' β pre (fun z hz => Pi.single_eq_of_ne
    (fun (he : z.1 = x.1) => hpre (he ▸ List.mem_map_of_mem (f := Prod.fst) hz)) _),
    Pi.single_eq_same]
  refine run_congr (fun z hz => ⟨rfl, Pi.single_eq_of_ne
    (fun (he : z.1 = x.1) => hpost (he ▸ List.mem_map_of_mem (f := Prod.fst) hz)) _, rfl⟩) _

theorem run_add_faults (β : L → Bool) (P : List (L × Op Q)) (F F' : L → PF) :
    run β P (F + F') 0 0 = run β P F 0 0 + run β P F' 0 0 := by
  have h := run_add β P F F' 0 0 0 0
  rw [add_zero, pst_zero_add] at h
  exact h

omit [DecidableEq Q] [DecidableEq L] in
/-- **The first location acting on a qubit** in a list where some location acts on it. -/
theorem exists_first_touch {w : Q} : ∀ {A : List (L × Op Q)}, (∃ y ∈ A, w ∈ y.2.supp) →
    ∃ mid y post, A = mid ++ y :: post ∧ w ∈ y.2.supp ∧ ∀ z ∈ mid, w ∉ z.2.supp
  | [], ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | z :: A, h => by
    by_cases hz : w ∈ z.2.supp
    · exact ⟨[], z, A, rfl, hz, by simp⟩
    · obtain ⟨y, hy, hw⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hw hz
      · obtain ⟨mid, y', post, h1, h2, h3⟩ := exists_first_touch ⟨y, hy, hw⟩
        refine ⟨z :: mid, y', post, by rw [h1]; rfl, h2, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact h3 x hx

omit [DecidableEq Q] [DecidableEq L] in
/-- **The last location acting on a qubit** in a list where some location acts on it. -/
theorem exists_last_touch {w : Q} {A : List (L × Op Q)} (h : ∃ y ∈ A, w ∈ y.2.supp) :
    ∃ pre y mid, A = pre ++ y :: mid ∧ w ∈ y.2.supp ∧ ∀ z ∈ mid, w ∉ z.2.supp := by
  obtain ⟨y, hy, hw⟩ := h
  obtain ⟨mid, y', post, h1, h2, h3⟩ :=
    exists_first_touch (A := A.reverse) ⟨y, List.mem_reverse.mpr hy, hw⟩
  refine ⟨post.reverse, y', mid.reverse, ?_, h2, fun z hz => h3 z (List.mem_reverse.mp hz)⟩
  rw [← List.reverse_reverse A, h1]
  simp

omit [DecidableEq Q] [DecidableEq L] in
/-- **Adjacent locations inside a segment.** If a segment `S` of the program contains the
location `x` and another location acting on `w`, then a location of `S` is the next or the
previous location acting on `w` around `x`. -/
theorem exists_adj_of_seg {P A S B : List (L × Op Q)} (hP : P = A ++ S ++ B) {x y : L × Op Q}
    (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x) {w : Q} (hw : w ∈ y.2.supp) :
    ∃ y' ∈ S, AdjA P x.1 y' w ∨ AdjB P x.1 y' w := by
  obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨pre, y', mid, h1, h2, h3⟩ := exists_last_touch ⟨y, hy, hw⟩
    refine ⟨y', by rw [h1]; simp, Or.inr ⟨A ++ pre, x, mid, S₂ ++ B, rfl, ?_, h2, h3⟩⟩
    rw [hP, h1]
    simp
  · rcases List.mem_cons.mp hy with h | hy
    · exact absurd h hne
    · obtain ⟨mid, y', post, h1, h2, h3⟩ := exists_first_touch ⟨y, hy, hw⟩
      refine ⟨y', by rw [h1]; simp, Or.inl ⟨A ++ S₁, x, mid, post ++ B, rfl, ?_, h2, h3⟩⟩
      rw [hP, h1]
      simp

end Attr

/-! ### One fault of the converted circuit -/

section Single

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {path : Q → Q → List Q}
  {P : List (L × Op Q)} {ok : L → L → Prop}

/-- The run of the converted program with one fault in the block of `x`: the rest of the program
from the state left by the block. -/
theorem run_rawProg_single (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (c : Bool)
    {pre post : List (L × Op Q)} {x : L × Op Q} (hdec : P = pre ++ x :: post) {y : RL L Q}
    (hyl : y.1 = x.1) (f : PF) :
    run (bas β c) (rawProg path P) (Pi.single y f) 0 0 =
      run (bas β c) (rawProg path post) 0 0
        (run (bas β c) (labB x.1 (blockOf path x.2) 0) (Pi.single y f) 0 0) := by
  have hnd := hP
  rw [hdec, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hpre : x.1 ∉ pre.map Prod.fst := fun hm => hnd.2.2 _ hm _ List.mem_cons_self rfl
  have hpost : x.1 ∉ post.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
  rw [hdec, rawProg_append, rawProg_cons, run_append, run_append, run_zero' _ (rawProg path pre)
    (fun z hz => Pi.single_eq_of_ne (fun (he : z.1 = y) => hpre (by
      rw [← hyl, ← he]; exact fst_mem_of_mem_rawProg hz)) _)]
  refine run_congr (fun z hz => ⟨rfl, Pi.single_eq_of_ne (fun (he : z.1 = y) => hpost (by
    rw [← hyl, ← he]; exact fst_mem_of_mem_rawProg hz)) _, rfl⟩) _

/-- The record of the converted program after a state `E` related to a state of `D`. -/
theorem rec_rawProg (hpath : PathOK path P) (β : L → Bool) (c : Bool)
    {post : List (L × Op Q)} (hpost : ∀ z ∈ post, z ∈ P) {E : PSt Q (RL L Q)} {sD : PSt Q L}
    (h : Rel E sD) (l : L) :
    (run (bas β c) (rawProg path post) 0 0 E).r (l, none) = (run β post 0 0 sD).r l :=
  (run_rawProg_ideal β c path 0 post (fun z hz => hpath z (hpost z hz)) h).2 l

theorem exists_single_noncnot (hP : (P.map Prod.fst).Nodup) (hpath : PathOK path P)
    (β : L → Bool) (c : Bool) {y : RL L Q} (f : PF) {l₀ : L} {op : Op Q}
    (hx : (l₀, op) ∈ P) (hb : blockOf path op = [(op, none)])
    (hy : y ∈ (labB l₀ (blockOf path op) 0).map Prod.fst) :
    ∃ G : L → PF, (∀ l, G l ≠ 0 → l ∈ parents P ok y) ∧
      ∀ l, (run (bas β c) (rawProg path P) (Pi.single y f) 0 0).r (l, none) =
        (run β P G 0 0).r l := by
  rw [hb] at hy
  simp only [labB_cons, labB_nil, Option.map_none, List.map_cons, List.map_nil,
    List.mem_singleton] at hy
  subst hy
  obtain ⟨pre, post, hdec⟩ := List.append_of_mem hx
  refine ⟨Pi.single l₀ f, fun l hl => ?_, fun l => ?_⟩
  · by_cases h : l = l₀
    · subst h; exact self_mem_parents P ok _
    · exact (hl (by simp [h])).elim
  · rw [run_rawProg_single hP β c hdec rfl f, run_single_at β hP hdec f]
    refine rec_rawProg hpath β c (fun z hz => by rw [hdec]; simp [hz]) ?_ l
    simp only [hb, labB_cons, labB_nil, Option.map_none, run_cons, run_nil, bas_none,
      Pi.single_eq_same, Pi.zero_apply, bool_zero]
    exact rel_step _ _ _ _ _ rel_zero

theorem exists_single_cnot (hP : (P.map Prod.fst).Nodup) (hpath : PathOK path P)
    (hatt : AttOK path P ok) (β : L → Bool) (c : Bool) {y : RL L Q} (f : PF) {l₀ : L}
    {a b : Q} {hab : a ≠ b} (hx : (l₀, .cnot a b hab) ∈ P)
    (hy : y ∈ (labB l₀ (routed a b (path a b)) 0).map Prod.fst) :
    ∃ G : L → PF, (∀ l, G l ≠ 0 → l ∈ parents P ok y) ∧
      ∀ l, (run (bas β c) (rawProg path P) (Pi.single y f) 0 0).r (l, none) =
        (run β P G 0 0).r l := by
  classical
  obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
  have hyl : y₀.1.1 = l₀ := (mem_labB hy₀).1
  obtain ⟨pre, post, hdec⟩ := List.append_of_mem hx
  have hnd := hpath _ hx a b hab rfl
  set E := run (bas β c) (labB l₀ (routed a b (path a b)) 0) (Pi.single y₀.1 f) 0 0 with hE
  have hEr : E.r = 0 := run_r_of_noMeas _ _ _ _ fun z hz => noMeas_of_mem_labB_routed hz
  have hEv : ∀ z, z ≠ a → z ≠ b → y₀.1.2.map Prod.snd ≠ some z → E.v z = false := by
    intro z hza hzb hz
    refine run_routed_v β c l₀ (path a b) b 0 hnd _ 0 0 z hza hzb fun y' _ hy'z =>
      Pi.single_eq_of_ne (fun (he : y'.1 = y₀.1) => hz (he ▸ hy'z)) _
  let g : PF := ((E.v a, E.v b), false)
  let e : Q → Bool := fun z => if z = a ∨ z = b then false else E.v z
  have hsplit : (⟨E.v, 0⟩ : PSt Q L) = step (β l₀) l₀ (.cnot a b hab) g false 0 + ⟨e, 0⟩ := by
    ext z
    · cases β l₀ <;> simp only [step, g, e, PSt.add_v, Pi.add_apply, PSt.zero_v,
        Pi.zero_apply, Function.update_apply, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp_all
    · simp only [PSt.add_r, Pi.add_apply]
      cases β l₀ <;> simp [step]
  have hL : ∀ l, (run (bas β c) (rawProg path P) (Pi.single y₀.1 f) 0 0).r (l, none) =
      (run β post 0 0 (step (β l₀) l₀ (.cnot a b hab) g false 0)).r l +
        (run β post 0 0 (⟨e, 0⟩ : PSt Q L)).r l := by
    intro l
    have hEeq : run (bas β c) (labB (l₀, Op.cnot a b hab).1
        (blockOf path (l₀, Op.cnot a b hab).2) 0) (Pi.single y₀.1 f) 0 0 = E := rfl
    rw [run_rawProg_single hP β c hdec hyl f, hEeq,
      rec_rawProg hpath β c (post := post) (fun z hz => by rw [hdec]; simp [hz])
      (sD := ⟨E.v, 0⟩) ⟨rfl, fun l => by rw [hEr]; rfl⟩ l, hsplit, run_add_state]
    rfl
  have hD0 : run β P (Pi.single l₀ g) 0 0 = run β post 0 0
      (step (β l₀) l₀ (.cnot a b hab) g false 0) := run_single_at β hP hdec g
  have hpar0 : l₀ ∈ parents P ok y₀.1 := hyl ▸ self_mem_parents P ok y₀.1
  by_cases he0 : ∀ z, e z = false
  · refine ⟨Pi.single l₀ g, fun l hl => ?_, fun l => ?_⟩
    · by_cases h : l = l₀
      · exact h ▸ hpar0
      · exact (hl (by simp [h])).elim
    · rw [hL, hD0, show (⟨e, 0⟩ : PSt Q L) = 0 from PSt.ext (funext he0) rfl, run_zero]
      simp
  obtain ⟨z, hz⟩ := not_forall.mp he0
  have hza : z ≠ a := fun h => hz (by simp [e, h])
  have hzb : z ≠ b := fun h => hz (by simp [e, h])
  have hocc : y₀.1.2.map Prod.snd = some z := by
    by_contra h
    exact hz (by simp only [e, hza, hzb, or_self, ↓reduceIte]; exact hEv z hza hzb h)
  have hesingle : e = Pi.single z (E.v z) := by
    funext z'
    by_cases h : z' = z
    · subst h; simp [e, hza, hzb]
    · rw [Pi.single_eq_of_ne h]
      simp only [e]
      split_ifs
      · rfl
      · exact hEv z' (by tauto) (by tauto) (by rw [hocc]; simpa using Ne.symm h)
  have hzpath : z ∈ path a b := by
    have h2 := (mem_labB hy₀).2.1
    rw [hocc] at h2
    exact occ_mem_routed h2
  obtain ⟨i, hi⟩ : ∃ i, y₀.1.2 = some (i, z) := by
    obtain ⟨⟨i, w⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hocc
    cases h2
    exact ⟨i, h1⟩
  have hpar : parents P ok y₀.1 = insert l₀ (att P ok l₀ z) := by
    unfold parents
    rw [hi, hyl]
  have hzx : z ∉ (Op.cnot a b hab).supp := by simp [Op.supp, hza, hzb]
  have hmem : ∀ {l l' : L} {h h' : PF}, (Pi.single l₀ h + Pi.single l' h' : L → PF) l ≠ 0 →
      l ∈ insert l₀ ({l'} : Finset L) := by
    intro l l' h h' hl
    by_cases h1 : l = l₀
    · simp [h1]
    · by_cases h2 : l = l'
      · simp [h2]
      · exact (hl (by simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2])).elim
  rcases hatt _ hx a b hab rfl z hzpath with hex | herase
  · obtain ⟨-, -, hadj⟩ := Classical.choose_spec hex
    set y' := Classical.choose hex with hy'
    have hatt' : att P ok l₀ z = {y'.1} := by
      unfold att
      simp only [hex, ↓reduceDIte]
      rfl
    rcases hadj with ⟨pre₁, x₁, mid, post₁, hx₁, hdec₁, hzy', hmid⟩ |
      ⟨pre₁, x₁, mid, post₁, hx₁, hdec₁, hzy', hmid⟩
    · obtain ⟨-, h1, hpost⟩ := eq_of_decomp hP hx₁ hdec₁ hdec
      obtain ⟨hh, hhh⟩ := exists_absorb (β y'.1) y'.1 y'.2 (E.v z) hzy'
      refine ⟨Pi.single l₀ g + Pi.single y'.1 hh, fun l hl => ?_, fun l => ?_⟩
      · rw [hpar, hatt']
        exact hmem hl
      · have hdec₂ : P = (pre₁ ++ x₁ :: mid) ++ y' :: post₁ := by
          rw [hdec₁]; simp
        rw [hL, run_add_faults, PSt.add_r, Pi.add_apply, hD0, hesingle,
          run_single_at β hP hdec₂ hh]
        congr 2
        rw [← hpost, run_append, run_single_of_notMem _ _ hmid, run_cons]
        simp only [Pi.zero_apply, bool_zero]
        rw [hhh]
    · have hdec₂ : P = (pre₁ ++ y' :: mid) ++ x₁ :: post₁ := by
        rw [hdec₁]; simp
      obtain ⟨-, h1, hpost⟩ := eq_of_decomp hP hx₁ hdec₂ hdec
      obtain ⟨hh, hhh⟩ := exists_inject (β y'.1) y'.1 y'.2 (E.v z) hzy'
      refine ⟨Pi.single l₀ g + Pi.single y'.1 hh, fun l hl => ?_, fun l => ?_⟩
      · rw [hpar, hatt']
        exact hmem hl
      · rw [hL, run_add_faults, PSt.add_r, Pi.add_apply, hD0, hesingle,
          run_single_at β hP hdec₁ hh]
        congr 2
        rw [run_append, hhh, run_single_of_notMem _ _ hmid, run_cons, h1, hpost]
        simp only [Pi.zero_apply, bool_zero]
        rw [step_single_of_notMem _ _ _ _ hzx]
  · obtain ⟨pre₁, x₁, post₁, hx₁, hdec₁, hk⟩ := herase
    obtain ⟨-, -, hpost⟩ := eq_of_decomp hP hx₁ hdec₁ hdec
    refine ⟨Pi.single l₀ g, fun l hl => ?_, fun l => ?_⟩
    · by_cases h : l = l₀
      · exact h ▸ hpar0
      · exact (hl (by simp [h])).elim
    · rw [hL, hD0, hesingle, ← hpost, run_kills β _ _ hk]
      simp

/-- **One fault of the converted circuit is a fault of its parents** (in one picture). -/
theorem exists_single (hP : (P.map Prod.fst).Nodup) (hpath : PathOK path P)
    (hatt : AttOK path P ok) (β : L → Bool) (c : Bool) (y : RL L Q) (f : PF) :
    ∃ G : L → PF, (∀ l, G l ≠ 0 → l ∈ parents P ok y) ∧
      ∀ l, (run (bas β c) (rawProg path P) (Pi.single y f) 0 0).r (l, none) =
        (run β P G 0 0).r l := by
  by_cases hy : ∃ x ∈ P, y ∈ (labB x.1 (blockOf path x.2) 0).map Prod.fst
  · obtain ⟨⟨l₀, op⟩, hx, hy⟩ := hy
    cases op with
    | prep q => exact exists_single_noncnot hP hpath β c f hx rfl hy
    | meas q => exact exists_single_noncnot hP hpath β c f hx rfl hy
    | wait q => exact exists_single_noncnot hP hpath β c f hx rfl hy
    | cnot a b hab => exact exists_single_cnot hP hpath hatt β c f hx hy
  · refine ⟨0, fun l h => absurd rfl h, fun l => ?_⟩
    rw [run_zero' _ _ (fun z hz => ?_), run_zero]
    · rfl
    · obtain ⟨x, hx, hz'⟩ := mem_rawProg hz
      exact Pi.single_eq_of_ne (fun (he : z.1 = y) => hy ⟨x, hx, by
        rw [← he]; exact List.mem_map_of_mem hz'⟩) _

end Single

/-! ### Every fault path, in one picture -/

section Pic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {path : Q → Q → List Q}
  {P : List (L × Op Q)} {ok : L → L → Prop}

/-- **The faults of the converted program are faults of their parents** (one picture): for faults
`F` confined to `S` there are faults `G` of `D` confined to the parents of `S` such that for every
tape the record of every location of `D` (read at its main location) is that of `D` with the
faults `G` and the tape of the main locations. -/
theorem exists_pic (hP : (P.map Prod.fst).Nodup) (hpath : PathOK path P)
    (hatt : AttOK path P ok) (β : L → Bool) (c : Bool) (S : Finset (RL L Q)) :
    ∀ F : RL L Q → PF, (∀ y, y ∉ S → F y = 0) →
      ∃ G : L → PF, (∀ l, G l ≠ 0 → l ∈ S.biUnion (parents P ok)) ∧
        ∀ (ω : RL L Q → Bool) (l : L), (run (bas β c) (rawProg path P) F ω 0).r (l, none) =
          (run β P G (fun l => ω (l, none)) 0).r l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hF
    have hF0 : F = 0 := funext fun y => hF y (notMem_empty y)
    subst hF0
    exact ⟨0, fun l h => absurd rfl h, fun ω l =>
      (run_rawProg_ideal β c path ω P hpath rel_zero).2 l⟩
  | insert y S hy ih =>
    intro F hF
    obtain ⟨G', hG', e'⟩ := ih (Function.update F y 0) fun z hz => by
      by_cases h : z = y
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hF z (by simp [h, hz])
    obtain ⟨G₁, hG₁, e₁⟩ := exists_single (ok := ok) hP hpath hatt β c y (F y)
    have hsplit : F = Function.update F y 0 + Pi.single y (F y) := by
      funext z
      by_cases h : z = y
      · subst h; simp
      · simp [h]
    refine ⟨G' + G₁, fun l hl => ?_, fun ω l => ?_⟩
    · by_cases h1 : G' l = 0
      · have h2 : G₁ l ≠ 0 := by simpa [h1] using hl
        exact mem_biUnion.mpr ⟨y, mem_insert_self _ _, hG₁ l h2⟩
      · exact biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _) (hG' l h1)
    · have hx := run_add (bas β c) (rawProg path P) (Function.update F y 0) (Pi.single y (F y))
        ω 0 0 0
      have hd := run_add β P G' G₁ (fun l => ω (l, none)) 0 0 0
      rw [add_zero, pst_zero_add, ← hsplit] at hx
      rw [add_zero, pst_zero_add] at hd
      rw [hx, hd, PSt.add_r, PSt.add_r, Pi.add_apply, Pi.add_apply, e' ω l, e₁ l]

end Pic

/-! ### The converted circuit -/

section Conv

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
theorem countP_blockOf (path : Q → Q → List Q) (op : Op Q) :
    (blockOf path op).countP (fun y => y.2.isNone) = 1 := by
  cases op with
  | cnot a b h => exact countP_routed a _ _
  | _ => rfl

omit [DecidableEq L] in
theorem nodup_rawProg (path : Q → Q → List Q) :
    ∀ {P : List (L × Op Q)}, (P.map Prod.fst).Nodup → ((rawProg path P).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | x :: P, hP => by
    rw [List.map_cons, List.nodup_cons] at hP
    rw [rawProg_cons, List.map_append, List.nodup_append]
    refine ⟨nodup_labB _ _ _ (countP_blockOf path x.2).le, nodup_rawProg path hP.2,
      fun u hu v hv he => hP.1 ?_⟩
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    rw [← (mem_labB hu').1, he]
    exact fst_mem_of_mem_rawProg hv'

omit [DecidableEq Q] [DecidableEq L] in
theorem mem_labB_of_none {l : L} {o : Op Q} :
    ∀ {B : List (Op Q × Option Q)} {n : ℕ}, (o, none) ∈ B → ((l, none), o) ∈ labB l B n
  | [], _, h => by simp at h
  | y :: B, n, h => by
    rw [labB_cons, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_labB_of_none h)

omit [DecidableEq L] in
theorem main_mem_rawProg (path : Q → Q → List Q) {P : List (L × Op Q)} {l : L}
    (hl : l ∈ P.map Prod.fst) : ((l, none) : RL L Q) ∈ (rawProg path P).map Prod.fst := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  obtain ⟨y, hy, hy2⟩ := List.countP_pos_iff.mp
    (show 0 < (blockOf path x.2).countP (fun y => y.2.isNone) by rw [countP_blockOf]; omega)
  have hy' : y = (y.1, none) := Prod.ext rfl (Option.isNone_iff_eq_none.mp hy2)
  rw [hy'] at hy
  exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨x, hx, mem_labB_of_none hy⟩, rfl⟩

/-- Extension of a function on a finite set of labels by `0`. -/
def ext {α X : Type} [DecidableEq α] [Zero X] {S : Finset α} (f : S → X) (y : α) : X :=
  if h : y ∈ S then f ⟨y, h⟩ else 0

/-- A state of a subtype-labelled program read as a state of the raw program. -/
def RelS {α : Type} {S : Finset α} (s : PSt Q S) (s₀ : PSt Q α) : Prop :=
  s.v = s₀.v ∧ ∀ z, s.r z = s₀.r z.val

omit [DecidableEq L] in
theorem relS_step {α : Type} [DecidableEq α] {S : Finset α} (b : Bool) {y : α} (h : y ∈ S)
    (op : Op Q) (f : PF) (w : Bool) {s : PSt Q S} {s₀ : PSt Q α} (hs : RelS s s₀) :
    RelS (step b ⟨y, h⟩ op f w s) (step b y op f w s₀) := by
  obtain ⟨hv, hr⟩ := hs
  cases op <;> cases b <;> refine ⟨?_, fun z => ?_⟩ <;>
    simp [step, hv, hr, Function.update_apply, Subtype.ext_iff]

omit [DecidableEq L] in
theorem relS_run_pmap {α : Type} [DecidableEq α] {S : Finset α} (β : S → Bool) (F : S → PF)
    (ω : S → Bool) : ∀ (l : List (α × Op Q)) (H : ∀ y ∈ l, y.1 ∈ S) {s : PSt Q S}
      {s₀ : PSt Q α}, RelS s s₀ →
      RelS (run β (l.pmap (fun y (h : y.1 ∈ S) => ((⟨y.1, h⟩ : S), y.2)) H) F ω s)
        (run (ext β) l (ext F) (ext ω) s₀)
  | [], _, _, _, h => h
  | y :: l, H, s, s₀, h => by
    rw [List.pmap_cons, run_cons, run_cons]
    have hy := H y List.mem_cons_self
    refine relS_run_pmap β F ω l _ ?_
    simp only [ext, hy, ↓reduceDIte]
    exact relS_step _ hy _ _ _ h

variable {Out : Type}

/-- The labels of the converted circuit. -/
abbrev Lab (D : Circuit Out) (path : D.Q → D.Q → List D.Q) : Finset (RL D.L D.Q) :=
  ((rawProg path D.prog).map Prod.fst).toFinset

/-- The main location of the block of `l`: the location of `D` itself. -/
def main (D : Circuit Out) (path : D.Q → D.Q → List D.Q) (l : D.L) : Lab D path :=
  ⟨(l, none), List.mem_toFinset.mpr (main_mem_rawProg path (D.complete l))⟩

theorem main_injective (D : Circuit Out) (path : D.Q → D.Q → List D.Q) :
    Function.Injective (main D path) := fun l l' h => by
  have := congrArg (fun y : Lab D path => y.val.1) h
  exact this

/-- **The conversion of a CSS circuit** `D` along the walks `path` (Gottesman, Section 15.2): every
`CNOT` from `a` to `b` moves the content of `b` along `path a b` by SWAP gates (three `CNOT`s of
basis `0`), acts, and moves it back; the other locations are kept. The readout reads the main
locations. -/
def conv (D : Circuit Out) (path : D.Q → D.Q → List D.Q) : Circuit Out where
  Q := D.Q
  L := Lab D path
  prog := (rawProg path D.prog).pmap (fun y h => ((⟨y.1, h⟩ : Lab D path), y.2))
    fun _ hy => List.mem_toFinset.mpr (List.mem_map_of_mem hy)
  nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    convert nodup_rawProg path D.nodup using 1
    simp [List.map_pmap]
  complete l := by
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp (List.mem_toFinset.mp l.property)
    refine List.mem_map.mpr ⟨(l, y.2), List.mem_pmap.mpr ⟨y, hy, ?_⟩, rfl⟩
    congr 1
    exact Subtype.ext hyl
  basis y := bas D.basis false y.val
  readout r := D.readout fun l => r (main D path l)

/-- The tape map of the conversion: the tape of the main locations. -/
def tapeHom (D : Circuit Out) (path : D.Q → D.Q → List D.Q) :
    ((conv D path).L → Bool) →+ (D.L → Bool) where
  toFun ω l := ω (main D path l)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tapeHom_surjective (D : Circuit Out) (path : D.Q → D.Q → List D.Q) :
    Function.Surjective (tapeHom D path) :=
  (main_injective D path).surjective_comp_right

theorem run_conv (D : Circuit Out) (path : D.Q → D.Q → List D.Q) (β : (conv D path).L → Bool)
    (F : (conv D path).L → PF) (ω : (conv D path).L → Bool) (z : (conv D path).L) :
    (run β (conv D path).prog F ω 0).r z =
      (run (ext β) (rawProg path D.prog) (ext F) (ext ω) 0).r z.val :=
  (relS_run_pmap β F ω _ _ (s₀ := 0) ⟨rfl, fun _ => rfl⟩).2 z

/-- **The outcome of the converted circuit is an outcome of `D`** with faults on the parents. -/
theorem exists_outcome (D : Circuit Out) {path : D.Q → D.Q → List D.Q} {ok : D.L → D.L → Prop}
    (hpath : PathOK path D.prog) (hatt : AttOK path D.prog ok) {Φ : Finset (conv D path).L}
    {F : (conv D path).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : D.L → Fault, (∀ l, l ∉ Φ.biUnion (fun y => parents D.prog ok y.val) → G l = 0) ∧
      ∀ ω, (conv D path).outcome F ω = D.outcome G (tapeHom D path ω) := by
  classical
  have hsupp : ∀ (i : Fault → PF), i 0 = 0 → ∀ y, y ∉ Φ.map (Function.Embedding.subtype _) →
      ext (fun y => i (F y)) y = (0 : PF) := by
    intro i hi y hy
    unfold ext
    split_ifs with h
    · have hy' : (⟨y, h⟩ : (conv D path).L) ∉ Φ := fun h' => hy (mem_map.mpr ⟨_, h', rfl⟩)
      change i (F ⟨y, h⟩) = 0
      rw [hF _ hy', hi]
    · rfl
  obtain ⟨Gx, hGx, ex⟩ := exists_pic D.nodup hpath hatt D.basis false _ _
    (hsupp Prod.fst rfl)
  obtain ⟨Gz, hGz, ez⟩ := exists_pic D.nodup hpath hatt (fun l => !D.basis l) true _ _
    (hsupp Prod.snd rfl)
  have hpar : ∀ l, l ∈ (Φ.map (Function.Embedding.subtype _)).biUnion (parents D.prog ok) →
      l ∈ Φ.biUnion fun y => parents D.prog ok y.val := by
    intro l hl
    obtain ⟨y, hy, hl⟩ := mem_biUnion.mp hl
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact mem_biUnion.mpr ⟨y', hy', hl⟩
  refine ⟨fun l => (Gx l, Gz l), fun l hl => ?_, fun ω => ?_⟩
  · have h1 : Gx l = 0 := by
      by_contra h; exact hl (hpar l (hGx l h))
    have h2 : Gz l = 0 := by
      by_contra h; exact hl (hpar l (hGz l h))
    change (Gx l, Gz l) = 0
    rw [h1, h2]; rfl
  · have hω : ∀ l, ext ω ((l, none) : RL D.L D.Q) = tapeHom D path ω l := by
      intro l
      unfold ext
      split_ifs with h
      · rfl
      · exact absurd (main D path l).property h
    unfold Circuit.outcome Circuit.record Circuit.xRun Circuit.zRun
    change D.readout _ = D.readout _
    congr 1
    funext l
    have hb : (conv D path).basis (main D path l) = D.basis l := rfl
    dsimp only
    rw [hb]
    split_ifs with hbl
    · refine (run_conv D path _ _ _ (main D path l)).trans ?_
      have hβ : ∀ x ∈ rawProg path D.prog, ext (fun y => !(conv D path).basis y) x.1 =
          bas (fun l => !D.basis l) true x.1 ∧ ext (fun y => (F y).2) x.1 =
          ext (fun y => (F y).2) x.1 ∧ ext ω x.1 = ext ω x.1 := by
        intro x hx
        have hm : x.1 ∈ Lab D path := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
        refine ⟨?_, rfl, rfl⟩
        simp only [ext, hm, ↓reduceDIte]
        exact not_bas _ _ _
      refine (congrArg (fun s => PSt.r s (l, none)) (run_congr hβ 0)).trans ((ez _ l).trans ?_)
      exact congrArg (fun ω' => (run _ D.prog _ ω' 0).r l) (funext hω)
    · refine (run_conv D path _ _ _ (main D path l)).trans ?_
      have hβ : ∀ x ∈ rawProg path D.prog, ext (conv D path).basis x.1 =
          bas D.basis false x.1 ∧ ext (fun y => (F y).1) x.1 =
          ext (fun y => (F y).1) x.1 ∧ ext ω x.1 = ext ω x.1 := by
        intro x hx
        have hm : x.1 ∈ Lab D path := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
        refine ⟨?_, rfl, rfl⟩
        simp only [ext, hm, ↓reduceDIte]
        rfl
      refine (congrArg (fun s => PSt.r s (l, none)) (run_congr hβ 0)).trans ((ex _ l).trans ?_)
      exact congrArg (fun ω' => (run _ D.prog _ ω' 0).r l) (funext hω)

omit [DecidableEq Q] [DecidableEq L] in
theorem length_labB (l : L) : ∀ (B : List (Op Q × Option Q)) (n : ℕ), (labB l B n).length = B.length
  | [], _ => rfl
  | _ :: B, n => by rw [labB_cons, List.length_cons, List.length_cons, length_labB l B]

omit [DecidableEq L] in
theorem length_swapOps_le (p q : Q) : (swapOps p q).length ≤ 3 := by
  unfold swapOps
  split_ifs <;> simp

omit [DecidableEq L] in
theorem length_routed_le (a : Q) : ∀ (qs : List Q) (p : Q),
    (routed a p qs).length ≤ 6 * qs.length + 1
  | [], p => by simp [routed]
  | q :: qs, p => by
    have h1 := length_routed_le a qs q
    have h2 := length_swapOps_le p q
    simp only [routed, List.length_append, List.length_map, List.length_cons]
    omega

omit [DecidableEq Q] in
/-- **The locations of the converted circuit in the block of a location** `s`: at most the length
of the longest block. -/
theorem card_filter_lab_le (D : Circuit Out) (path : D.Q → D.Q → List D.Q) {M : ℕ}
    (hM : ∀ x ∈ D.prog, (blockOf path x.2).length ≤ M) (s : D.L) :
    #(univ.filter fun y : (conv D path).L => y.val.1 = s) ≤ M := by
  classical
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete s)
  have hsub : (univ.filter fun y : (conv D path).L => y.val.1 = x.1).map
      (Function.Embedding.subtype _) ⊆ ((labB x.1 (blockOf path x.2) 0).map Prod.fst).toFinset := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hu
    have hy1 := (mem_filter.mp hy).2
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp (List.mem_toFinset.mp y.property)
    obtain ⟨x', hx', hz'⟩ := mem_rawProg hz
    have hl : x'.1 = x.1 := by rw [← (mem_labB hz').1, hzy]; exact hy1
    have := List.inj_on_of_nodup_map D.nodup hx' hx hl
    subst this
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz', hzy⟩)
  calc #(univ.filter fun y : (conv D path).L => y.val.1 = x.1)
      = #((univ.filter fun y : (conv D path).L => y.val.1 = x.1).map
          (Function.Embedding.subtype _)) := (card_map _).symm
    _ ≤ #(((labB x.1 (blockOf path x.2) 0).map Prod.fst).toFinset) := card_le_card hsub
    _ ≤ ((labB x.1 (blockOf path x.2) 0).map Prod.fst).length := List.toFinset_card_le _
    _ ≤ M := by rw [List.length_map, length_labB]; exact hM x hx

variable [Fintype Out] [DecidableEq Out]

/-- **The conversion is a spread refinement** (both pictures): a location of the converted
circuit is attributed to the location of `D` of its block and, for a location of a SWAP gate, to
the location charged with the error on its occupant (`parents`). -/
noncomputable def refinement (D : Circuit Out) {path : D.Q → D.Q → List D.Q}
    (ok : D.L → D.L → Prop) (hpath : PathOK path D.prog) (hatt : AttOK path D.prog ok) :
    LineBitTower.SpreadRefinement (noisy (conv D path)) (noisy D) where
  parents y := parents D.prog ok y.val
  sim {Φ} F := by
    obtain ⟨G, hG, hout⟩ := exists_outcome D hpath hatt F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (D.outcome G) = lawOf ((conv D path).outcome F.val)
    have e : (conv D path).outcome F.val = fun ω => D.outcome G (tapeHom D path ω + 0) := by
      funext ω; rw [hout, add_zero]
    rw [e]
    exact (lawOf_comp_add (tapeHom D path) (tapeHom_surjective D path) 0 (D.outcome G)).symm

/-- **The conversion keeps the ideal outcome distribution.** -/
theorem noisy_conv_ideal (D : Circuit Out) {path : D.Q → D.Q → List D.Q}
    (hpath : PathOK path D.prog) : (noisy (conv D path)).ideal = (noisy D).ideal := by
  obtain ⟨G, hG, hout⟩ := exists_outcome D hpath (attOK_true path D.prog) (Φ := ∅) (F := 0)
    fun _ _ => rfl
  have hG0 : G = 0 := funext fun l => hG l (by simp)
  change lawOf ((conv D path).outcome 0) = lawOf (D.outcome 0)
  have e : (conv D path).outcome 0 = fun ω => D.outcome G (tapeHom D path ω + 0) := by
    funext ω; rw [hout, add_zero]
  rw [e, ← hG0]
  exact lawOf_comp_add (tapeHom D path) (tapeHom_surjective D path) 0 (D.outcome G)

end Conv

/-! ### The conversion to a single line -/

section Line

variable {Q L : Type} {M : ℕ}

/-- The `CNOT`s of a program act on neighbours of the line. -/
def LineNN (e : Q ≃ Fin M) (prog : List (L × Op Q)) : Prop :=
  ∀ x ∈ prog, ∀ a b h, x.2 = .cnot a b h → Geometry.LineAdj (e a : ℕ) (e b)

/-- The walks of a single line are safe. -/
theorem pathOK_linePath (e : Q ≃ Fin M) (P : List (L × Op Q)) :
    PathOK (LineBitTower.linePath e) P :=
  fun _ _ _ _ h _ => LineBitTower.nodup_linePath e h

variable {Out : Type}

/-- **The conversion of a CSS circuit to a single line** (Gottesman, Section 15.2.2): the qubits
are the sites of the line, and a `CNOT` moves the content of its target to the neighbour of its
control by SWAP gates (three `CNOT`s each), acts, and moves it back. -/
def lineConv (D : Circuit Out) (e : D.Q ≃ Fin M) : Circuit Out :=
  conv D (LineBitTower.linePath e)

theorem mem_conv_prog {D : Circuit Out} {path : D.Q → D.Q → List D.Q}
    {x : (conv D path).L × Op D.Q} (hx : x ∈ (conv D path).prog) :
    ∃ x₀ ∈ D.prog, (x.2, x.1.val.2.map Prod.snd) ∈ blockOf path x₀.2 ∧ x.1.val.1 = x₀.1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hx
  obtain ⟨x₀, hx₀, hy₀⟩ := mem_rawProg hy
  exact ⟨x₀, hx₀, (mem_labB hy₀).2.1, (mem_labB hy₀).1⟩

/-- **Every `CNOT` of a circuit converted to the line acts on neighbours of the line.** -/
theorem isNN_lineConv (D : Circuit Out) (e : D.Q ≃ Fin M) :
    LineNN e (lineConv D e).prog := by
  intro x hx u v h hxc
  obtain ⟨x₀, -, hm, -⟩ := mem_conv_prog hx
  rw [hxc] at hm
  revert hm
  cases x₀.2 with
  | prep q => intro hm; simp [blockOf] at hm
  | meas q => intro hm; simp [blockOf] at hm
  | wait q => intro hm; simp [blockOf] at hm
  | cnot a b hab =>
    intro hm
    rcases cnot_mem_routed hm with h1 | h1 | ⟨rfl, rfl⟩
    · exact LocalFrame.Walk.rel_of_mem (LineBitTower.walk_linePath e a b) h1
    · have := LocalFrame.Walk.rel_of_mem (LineBitTower.walk_linePath e a b) h1
      simp only at this
      unfold Geometry.LineAdj at this ⊢
      omega
    · rw [LineBitTower.walkEnd_linePath]
      have hne : (e u : ℕ) ≠ e b := fun h' => hab (e.injective (Fin.ext h'))
      unfold Geometry.LineAdj LineSpread.tgt
      split_ifs <;> omega

end Line

/-! ### Composition with a level reduction of exRecs -/

section RefineW

open DagExRec

variable {Loc Lk Le LocM Out : Type} {Lg : Loc → Type}

/-- Two locations of `FT(C)` lie **in the same cell**: both in the EC gadget of one link, or both
in the gadget of one location. Locations of one cell lie in the same exRecs. -/
def SameCell : Site Lk Le Lg → Site Lk Le Lg → Prop
  | Sum.inl (k, _), Sum.inl (k', _) => k = k'
  | Sum.inr ⟨j, _⟩, Sum.inr ⟨j', _⟩ => j = j'
  | _, _ => False

theorem SameCell.symm {l l' : Site Lk Le Lg} (h : SameCell l l') : SameCell l' l := by
  rcases l with ⟨k, a⟩ | ⟨i, a⟩ <;> rcases l' with ⟨k', a'⟩ | ⟨i', a'⟩ <;>
    simp only [SameCell] at h ⊢ <;> exact h.symm

theorem SameCell.trans {l l' l'' : Site Lk Le Lg} (h : SameCell l l') (h' : SameCell l' l'') :
    SameCell l l'' := by
  rcases l with ⟨k, a⟩ | ⟨i, a⟩ <;> rcases l' with ⟨k', a'⟩ | ⟨i', a'⟩ <;>
    rcases l'' with ⟨k'', a''⟩ | ⟨i'', a''⟩ <;> simp only [SameCell] at h h' ⊢ <;>
    exact h.trans h'

theorem inExRec_of_sameCell [DecidableEq Loc] (W : Wiring Loc Lk) {l l' : Site Lk Le Lg}
    (h : SameCell l l') (j : Loc) (cut : Lk → Bool) :
    W.inExRec j cut l = W.inExRec j cut l' := by
  rcases l with ⟨k, a⟩ | ⟨i, a⟩ <;> rcases l' with ⟨k', a'⟩ | ⟨i', a'⟩ <;>
    simp only [SameCell] at h
  · subst h; rfl
  · subst h; rfl

variable [Fintype Out] [Fintype Loc] [DecidableEq Loc] [Fintype Lk] [Fintype Le]
  [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
  [Fintype LocM] [DecidableEq LocM] {M : NoisyCircuit LocM Out}
  {N : NoisyCircuit (Site Lk Le Lg) Out} {N₀ : NoisyCircuit Loc Out}

/-- **The composition of a spread refinement with the level reduction of a wiring** (gadgets with
a spread inside one cell). Let `R` reduce `N` (the sites of a wiring `W`) to `N₀` with the bad
locations of Procedure 14.1 (criterion: `t + 1` faults). If the parents of every location of `M`
lie in the same exRecs (`hcell`; e.g. in one cell), then `M` reduces to `N₀`: a location is bad
when it is bad for the parents of the faults, and its malignant sets are the lifts of the sets of
`t + 1` locations of its exRec. Unlike `LineBitTower.SpreadRefinement.refine`, the parents may
lie in an EC gadget shared by two exRecs: the witnesses of Procedure 14.1 lie in the truncated
exRecs, which are disjoint. -/
def refineW (F : LineBitTower.SpreadRefinement M N) (R : LevelReduction N N₀)
    (W : Wiring Loc Lk) (t : ℕ) (hbad : ∀ Φ, R.bad Φ = W.bad t Φ)
    (hcell : ∀ x, ∀ l ∈ F.parents x, ∀ l' ∈ F.parents x, ∀ j cut,
      W.inExRec j cut l = W.inExRec j cut l') : LevelReduction M N₀ where
  bad Φ := R.bad (Φ.biUnion F.parents)
  malignant j := ((W.exRec j fun _ => false).powersetCard (t + 1)).biUnion F.lifts
  sim r := by
    obtain ⟨r₁, h₁⟩ := F.sim r
    obtain ⟨r₀, h₀⟩ := R.sim r₁
    exact ⟨r₀, h₀.trans h₁⟩
  exists_disjoint_witness Φ := by
    classical
    obtain ⟨g, hg, -⟩ := W.exists_disjoint_witness (t := t) (Φ.biUnion F.parents)
      (T := W.bad t (Φ.biUnion F.parents)) subset_rfl
    have hex : ∀ j ∈ W.bad t (Φ.biUnion F.parents), ∀ l ∈ g j, ∃ x ∈ Φ, l ∈ F.parents x :=
      fun j hj l hl => mem_biUnion.mp ((hg j hj).2 hl)
    let pick : ∀ j ∈ W.bad t (Φ.biUnion F.parents), ∀ l ∈ g j, LocM := fun j hj l hl =>
      Classical.choose (hex j hj l hl)
    have hpick : ∀ j hj l hl, pick j hj l hl ∈ Φ ∧ l ∈ F.parents (pick j hj l hl) :=
      fun j hj l hl => Classical.choose_spec (hex j hj l hl)
    have htr : ∀ j ∈ W.bad t (Φ.biUnion F.parents), ∀ l ∈ g j,
        W.inExRec j (W.cutOf t (Φ.biUnion F.parents) j) l = true := by
      intro j hj l hl
      have h1 := (mem_powersetCard.mp (hg j hj).1).1 hl
      rw [W.mem_exRec] at h1
      refine W.inExRec_anti (fun k hk => ?_) h1
      obtain ⟨hp, hkT⟩ := W.cutBy_eq_true_iff.mp hk
      exact decide_eq_true ⟨hp, hkT⟩
    refine ⟨fun j => if hj : j ∈ W.bad t (Φ.biUnion F.parents) then
      (g j).attach.image fun l => pick j hj l.val l.property else ∅, fun j hj => ?_,
      fun j hj j' hj' hne => ?_⟩
    · rw [hbad] at hj
      simp only [hj, ↓reduceDIte]
      refine ⟨mem_biUnion.mpr ⟨g j, ?_, mem_image.mpr ⟨fun l hl => pick j hj l hl,
        mem_pi.mpr fun l hl => F.mem_fiber.mpr (hpick j hj l hl).2, rfl⟩⟩, fun x hx => ?_⟩
      · have h := mem_powersetCard.mp (hg j hj).1
        exact mem_powersetCard.mpr ⟨h.1.trans (W.exRec_anti fun _ h => absurd h (by simp)), h.2⟩
      · obtain ⟨l, -, rfl⟩ := mem_image.mp hx
        exact (hpick j hj l.val l.property).1
    · rw [hbad] at hj hj'
      simp only [hj, hj', ↓reduceDIte]
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨l, -, rfl⟩ := mem_image.mp hx
      obtain ⟨l', -, hl'⟩ := mem_image.mp hx'
      have h1 := (hpick j hj l.val l.property).2
      have h2 := (hpick j' hj' l'.val l'.property).2
      rw [hl'] at h2
      have hlΨ : l'.val ∈ Φ.biUnion F.parents := (hg j' hj').2 l'.property
      have hin : W.inExRec j (W.cutOf t (Φ.biUnion F.parents) j) l'.val = true := by
        rw [← hcell _ _ h1 _ h2]
        exact htr j hj l.val l.property
      exact disjoint_left.mp (W.disjoint_faultsIn_of_mem_badBy hj hj' hne)
        (mem_filter.mpr ⟨hlΨ, hin⟩) (mem_filter.mpr ⟨hlΨ, htr j' hj' l'.val l'.property⟩)

/-- **The enumerator of the composed reduction**: if every location has at most two parents and
every location of `N` is a parent of at most `B` locations of `M`, a malignant set has at least
`⌈(t + 1) / 2⌉` elements and, for `0 ≤ q ≤ 1`, the enumerator is at most
`C(#exRec, t + 1) B^(t + 1) q^⌈(t + 1) / 2⌉`. -/
theorem enumerator_refineW_le (F : LineBitTower.SpreadRefinement M N) (R : LevelReduction N N₀)
    (W : Wiring Loc Lk) (t : ℕ) (hbad : ∀ Φ, R.bad Φ = W.bad t Φ)
    (hcell : ∀ x, ∀ l ∈ F.parents x, ∀ l' ∈ F.parents x, ∀ j cut,
      W.inExRec j cut l = W.inExRec j cut l')
    {B : ℕ} (hB : ∀ l, #(F.fiber l) ≤ B) (hσ : ∀ x, #(F.parents x) ≤ 2) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (j : Loc) :
    (refineW F R W t hbad hcell).enumerator j q ≤
      (#(W.exRec (Le := Le) (Lg := Lg) j fun _ => false)).choose (t + 1) * (B : ℝ) ^ (t + 1) *
        q ^ ((t + 2) / 2) := by
  unfold LevelReduction.enumerator
  change ∑ T ∈ ((W.exRec j fun _ => false).powersetCard (t + 1)).biUnion F.lifts, q ^ #T ≤ _
  have hT : ∀ T ∈ ((W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powersetCard
      (t + 1)).biUnion F.lifts, q ^ #T ≤ q ^ ((t + 2) / 2) := by
    intro T hT
    obtain ⟨S, hS, hTS⟩ := mem_biUnion.mp hT
    have := F.card_le_two_mul_of_mem_lifts hσ hTS
    rw [(mem_powersetCard.mp hS).2] at this
    exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  refine (sum_le_sum hT).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hq : 0 ≤ q ^ ((t + 2) / 2) := pow_nonneg hq0 _
  have hcard : (#(((W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powersetCard
      (t + 1)).biUnion F.lifts) : ℝ) ≤
      (#(W.exRec (Le := Le) (Lg := Lg) j fun _ => false)).choose (t + 1) * (B : ℝ) ^ (t + 1) := by
    have h1 : #(((W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powersetCard
        (t + 1)).biUnion F.lifts) ≤
        (#(W.exRec (Le := Le) (Lg := Lg) j fun _ => false)).choose (t + 1) * B ^ (t + 1) :=
      calc _ ≤ ∑ S ∈ (W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powersetCard (t + 1),
            #(F.lifts S) := card_biUnion_le
        _ ≤ ∑ S ∈ (W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powersetCard (t + 1),
            B ^ (t + 1) := sum_le_sum fun S hS => by
            rw [← (mem_powersetCard.mp hS).2]; exact F.card_lifts_le hB S
        _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]
    exact_mod_cast h1
  nlinarith

end RefineW

end CSSLine
