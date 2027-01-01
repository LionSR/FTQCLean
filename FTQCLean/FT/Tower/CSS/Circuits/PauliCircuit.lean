/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitCircuit.Threshold
import Mathlib.Algebra.Ring.BooleanRing

/-!
# CSS circuits in the Pauli-frame (phase-space) model

The concatenated threshold theorem of `FTQCLean.FT.Tower.BitCircuit.Threshold` is for bit circuits
protected by the repetition code. This file sets up a class of genuinely quantum circuits, closed
under the fault-tolerant simulation by the 7-qubit Steane code
(`FTQCLean.FT.Tower.CSS.Circuits.Steane`), for which the tower theorem is proved in
`FTQCLean.FT.Tower.CSS.Circuits.QuantumThreshold`.

## The circuit class

A circuit (`CSSTower.Circuit`) acts on qubits `Q`. Its locations, with pairwise distinct labels of
a finite type `L`, all occurring, are of four shapes (`CSSTower.Op`) with a *basis* bit per
location (`Circuit.basis`):

| shape | basis `false` | basis `true` |
|---|---|---|
| `prep q` | preparation of `|0⟩` | preparation of `|+⟩` |
| `cnot a b` | `CNOT` with control `a`, target `b` | `CNOT` with control `b`, target `a` |
| `meas q` | non-destructive `Z` measurement | non-destructive `X` measurement |
| `wait q` | wait (identity) | wait (identity) |

The outcome of the measurement at the location `l` is recorded in the cell `l` of the classical
record `L → Bool`, and a noiseless classical readout `(L → Bool) → Out` computes the outcome of
the circuit. All qubits start in `|0⟩`. Exchanging the bases of all locations (`Circuit.dual`)
is conjugation by the transversal Hadamard.

## The semantics (the CSS phase-space model)

Circuits of this class are CSS (stabilizer) circuits without Hadamard: they map `X`-type Paulis
to `X`-type Paulis and `Z`-type to `Z`-type, so the `X` and `Z` frames decouple. The state of a
qubit is described by two bits: its `X` bit `x` (the value seen by a `Z` measurement) and its `Z`
bit `z` (the value seen by an `X` measurement). The **X picture** (`CSSTower.step`, with the basis
`β`) of a location is

* `prep q`: `x q := 0` (`|0⟩`) or `x q := w` (`|+⟩`), `w` a fresh uniform bit;
* `cnot a b`: `x b := x b + x a` (basis `false`) or `x a := x a + x b` (basis `true`);
* `meas q`: record `x q` (`Z` measurement) or `x q := x q + w` (`X` measurement, which
  randomizes the conjugate bit);
* `wait q`: nothing (in both bases);

and the **Z picture** of a location is the X picture of the location with the opposite basis
(`|0⟩` randomizes `z`, a `CNOT` copies `z` from target to control, a `Z` measurement randomizes `z`
and an `X` measurement records it). Each location uses one fresh uniform bit `ω l` of a random
tape `ω : L → Bool`. The record of the circuit (`CSSTower.Circuit.record`) collects the `Z`
measurements from the X picture and the `X` measurements from the Z picture. The outcome
distribution is the law of the readout of the record under the uniform tape
(`CSSTower.lawOf`). For instance `|+⟩` followed by a `Z` measurement gives a uniform bit, and `|+⟩
|0⟩`, a `CNOT` and two `Z` measurements give two equal uniform bits (`CSSTower.bell`). This
two-bit sampling model of CSS circuits reproduces their quantum outcome statistics (the CSS
fragment has a non-negative phase-space representation); this file takes it as the definition
of the semantics and does not derive it from the Hilbert-space model.

The model is restricted to CSS circuits because it is wrong once a Hadamard is added. On two
qubits in `|00⟩`, let ancillas measure `X ⊗ X`, `Z ⊗ Z`, `X ⊗ Z` and `Z ⊗ X` in turn; this uses
only `CNOT`, `H` and `Z` measurements. Since `(X ⊗ Z)(Z ⊗ X) = Y ⊗ Y = -(X ⊗ X)(Z ⊗ Z)`, the
exclusive or of the four outcomes is always `1`. In the two-bit model the outcomes are
`z₁ + z₂`, `x₁ + x₂`, `z₁ + x₂` and `x₁ + z₂`, whose exclusive or is always `0` (the Mermin
square). The Clifford circuits are treated with the Born rule instead
(`FTQCLean.FT.Tower.Clifford.PhaseCircuit`).

## Faults (the Pauli-frame model)

A faulty location applies, after its ideal action, an arbitrary Pauli operator on its (one or two)
qubits and flips its recorded bit arbitrarily (`CSSTower.Fault`: the `X` flips and the `Z`
measurement flip for the X picture, the `Z` flips and the `X` measurement flip for the Z
picture). Pauli faults suffice by Gottesman's Theorem 10.1 (`FTQCLean.FT.Gadget.Hilbert.Lift`). A
realization of the noisy circuit confined to a fault path `Φ` is a fixed fault at every location
of `Φ` (`CSSTower.noisy`); its outcome distribution is the law of the readout over the uniform
tape. The faults are chosen by the adversarial local stochastic noise `AdvNoise` (correlated
arbitrarily through its hidden variable), but not as functions of the random tape.

## Main statements

* `CSSTower.run_add`: **the frame lemma** — the run is additive in the faults, the tape and the
  initial state, so that a Pauli fault shifts the outcomes by a deterministic frame.
* `CSSTower.lawOf_comp_add`: the uniform distribution is preserved by a surjective additive map
  of tapes followed by a translation.
* `CSSTower.Circuit.dual`, `CSSTower.Circuit.zRun_eq`: the Z picture is the X picture of the dual
  circuit.
* `CSSTower.bell_ideal`: a circuit whose ideal outcome distribution is not deterministic.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1 (the model of locations), Theorem 10.1 (Pauli faults suffice),
Section 12.3 (CSS circuits), Definition 14.1.
-/

open Finset

namespace CSSTower

/-! ### Bits as the field with two elements -/

/-- The natural numbers in `Bool` (the Boolean ring, addition being `xor`): the parity. -/
theorem natCast_bool (n : ℕ) : (n : Bool) = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [h, Nat.succ_mod_two_eq_one_iff] <;> rfl

/-- `Bool`, with `xor` as addition, has characteristic two (so that `grind` decides identities of
sums of bits). -/
instance charP_bool : CharP Bool 2 := ⟨fun n => by
  rw [natCast_bool, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp only [h, zero_ne_one, decide_false]
    exact iff_of_true rfl trivial
  · simp [h]⟩

/-- A vector of Booleans added to itself is zero. -/
theorem _root_.Bool.pi_add_self {ι : Type*} (x : ι → Bool) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

/-- Adding `false` to a bit, with `xor` as addition, does nothing. -/
@[simp]
theorem _root_.Bool.add_false (b : Bool) : b + false = b := add_zero b

/-- `false` is the zero of the Boolean ring `Bool`. -/
@[simp] theorem bool_false_add (b : Bool) : false + b = b := by
  cases b <;> rfl

/-! ### Locations -/

/-- **The shape of a location**: a preparation, a `CNOT` on two distinct qubits, a measurement,
or a wait. With the basis bit of the location: `|0⟩`/`|+⟩`, the direction of the `CNOT`, and
`Z`/`X` measurement. -/
inductive Op (Q : Type) where
  /-- Preparation of `q`. -/
  | prep (q : Q)
  /-- A `CNOT` between the distinct qubits `a` and `b`. -/
  | cnot (a b : Q) (h : a ≠ b)
  /-- Measurement of `q`. -/
  | meas (q : Q)
  /-- The wait location on `q` (the identity, which may be faulty). -/
  | wait (q : Q)

namespace Op

variable {Q : Type}

/-- The qubits of a location. -/
def supp : Op Q → List Q
  | prep q => [q]
  | cnot a b _ => [a, b]
  | meas q => [q]
  | wait q => [q]

theorem supp_nodup (op : Op Q) : op.supp.Nodup := by
  cases op with
  | cnot a b h => simp [supp, h]
  | _ => simp [supp]

/-- The bit-circuit skeleton of a location (`FTQCLean.FT.Tower.BitCircuit.Circuit`), which carries
its support and hence the wiring. -/
def toBit : Op Q → BitTower.Instr Q Unit
  | prep q => .gate q fun _ b => b
  | cnot a b h => .gate2 a b h fun x y => (x, y)
  | meas q => .meas q ()
  | wait q => .gate q fun _ b => b

@[simp]
theorem supp_toBit (op : Op Q) : BitTower.HasSupp.supp op.toBit = op.supp := by
  cases op <;> rfl

/-- `supp_toBit` for the support of a bit instruction. -/
theorem toBit_supp (op : Op Q) : op.toBit.supp = op.supp :=
  op.supp_toBit

end Op

/-- **A SWAP gate as three `CNOT`s** of one basis (nothing if the two qubits agree); in either
basis the product is the SWAP. -/
def swapOps {Q : Type} [DecidableEq Q] (p q : Q) : List (Op Q) :=
  if h : p = q then [] else [.cnot p q h, .cnot q p (Ne.symm h), .cnot p q h]

theorem length_swapOps_le {Q : Type} [DecidableEq Q] (p q : Q) : (swapOps p q).length ≤ 3 := by
  unfold swapOps; split_ifs <;> simp

/-- A `CNOT` from `a` to `p` (a wait if they agree). -/
def cnotTo {Q : Type} [DecidableEq Q] (a p : Q) : Op Q :=
  if h : a = p then .wait a else .cnot a p h

theorem cnotTo_of_ne {Q : Type} [DecidableEq Q] {a p : Q} (h : a ≠ p) :
    cnotTo a p = .cnot a p h := by
  simp [cnotTo, h]

/-- The skeleton of a program: its locations as bit-circuit locations, for the wiring. -/
def skel {Q L : Type} (P : List (L × Op Q)) : List (L × BitTower.Instr Q Unit) :=
  P.map fun x => (x.1, x.2.toBit)

@[simp]
theorem skel_nil {Q L : Type} : skel ([] : List (L × Op Q)) = [] := rfl

@[simp]
theorem skel_cons {Q L : Type} (x : L × Op Q) (P : List (L × Op Q)) :
    skel (x :: P) = (x.1, x.2.toBit) :: skel P := rfl

@[simp]
theorem skel_append {Q L : Type} (P P' : List (L × Op Q)) : skel (P ++ P') = skel P ++ skel P' :=
  List.map_append ..

@[simp]
theorem map_fst_skel {Q L : Type} (P : List (L × Op Q)) : (skel P).map Prod.fst = P.map Prod.fst :=
  by simp [skel, Function.comp_def]

/-- The skeleton of a program with distinct labels has distinct labels. -/
theorem nodup_skel_fst {Q L : Type} {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) :
    ((skel P).map Prod.fst).Nodup := by
  rwa [map_fst_skel]

/-- A link of the skeleton leaves a location of the program acting on its qubit. -/
theorem exists_mem_of_isLink {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    {p : L × Q} (h : BitTower.IsLink (skel P) p) : ∃ x ∈ P, x.1 = p.1 ∧ p.2 ∈ x.2.supp := by
  obtain ⟨y, hy, h1, h2⟩ := h.exists_mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact ⟨x, hx, h1, by rw [← Op.supp_toBit]; exact h2⟩

section Split

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

omit [DecidableEq Q] in
theorem outs_append_of_notMem {K : Type} {pre R : List (L × BitTower.Instr Q K)} {l : L}
    (hl : l ∉ pre.map Prod.fst) : BitTower.outs (pre ++ R) l = BitTower.outs R l := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, BitTower.outs, Ne.symm hl.1, ↓reduceIte]
    exact ih hl.2

theorem nextUse_append_of_notMem {K : Type} {pre R : List (L × BitTower.Instr Q K)} {l : L}
    (hl : l ∉ pre.map Prod.fst) (q : Q) :
    BitTower.nextUse (pre ++ R) l q = BitTower.nextUse R l q := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, BitTower.nextUse, Ne.symm hl.1, ↓reduceIte]
    exact ih hl.2

/-- **The producer of the link entering the first use of a qubit in `rest` is before `rest`.** -/
theorem prod_mem_pre_of (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)}
    (hpre : pre ++ rest = P) {l : L} {q : Q} {j : L}
    (hn : BitTower.nextUse (skel P) l q = some j) (ho : q ∈ BitTower.outs (skel P) l)
    (hj : BitTower.firstUse (skel rest) q = some j) : l ∈ pre.map Prod.fst := by
  by_contra hl
  have hl' : l ∉ (skel pre).map Prod.fst := by rwa [map_fst_skel]
  rw [← hpre, skel_append] at hn ho
  rw [nextUse_append_of_notMem hl'] at hn
  rw [outs_append_of_notMem hl'] at ho
  have hnd : ((skel rest).map Prod.fst).Nodup := by
    rw [map_fst_skel]
    have h := hpre ▸ hP
    rw [List.map_append] at h
    exact (List.nodup_append.mp h).2.1
  have h1 := BitTower.lpos_lt_of_nextUse hnd hn
  have h2 := BitTower.lpos_firstUse_le hnd hj ho
  omega

end Split

/-! ### The picture semantics -/

/-- The fault of a location in one picture: the flips of the bits of its first and second qubit,
and the flip of its record. -/
abbrev PF : Type := (Bool × Bool) × Bool

/-- **The fault of a location**: its X-picture part (`X` flips and the flip of a `Z` measurement)
and its Z-picture part (`Z` flips and the flip of an `X` measurement): an arbitrary Pauli
operator on its qubits after the ideal action, and an arbitrary flip of its recorded bit. -/
abbrev Fault : Type := PF × PF

/-- The state of one picture: the bits of the qubits and the record. -/
@[ext]
structure PSt (Q L : Type) where
  /-- The bits of the qubits. -/
  v : Q → Bool
  /-- The record. -/
  r : L → Bool

namespace PSt

variable {Q L : Type}

instance : Add (PSt Q L) :=
  ⟨fun s t => ⟨s.v + t.v, s.r + t.r⟩⟩

instance : Zero (PSt Q L) :=
  ⟨⟨0, 0⟩⟩

@[simp]
theorem add_v (s t : PSt Q L) : (s + t).v = s.v + t.v := rfl

@[simp]
theorem add_r (s t : PSt Q L) : (s + t).r = s.r + t.r := rfl

@[simp]
theorem zero_v : (0 : PSt Q L).v = 0 := rfl

@[simp]
theorem zero_r : (0 : PSt Q L).r = 0 := rfl

end PSt

/-- Adding the zero state changes nothing. -/
theorem pst_add_zero {Q L : Type} (s : PSt Q L) : s + 0 = s :=
  PSt.ext (add_zero s.v) (add_zero s.r)

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **One location in the X picture**, with basis `b`, label `l`, fault `f` and fresh bit `w`
(see the module docstring). The Z picture of a location is its X picture with the opposite
basis. -/
def step (b : Bool) (l : L) : Op Q → PF → Bool → PSt Q L → PSt Q L
  | .prep q, f, w, s => ⟨Function.update s.v q ((if b then w else 0) + f.1.1), s.r⟩
  | .cnot a c _, f, _, s =>
    if b then
      ⟨Function.update (Function.update s.v a (s.v a + s.v c + f.1.1)) c (s.v c + f.1.2), s.r⟩
    else
      ⟨Function.update (Function.update s.v a (s.v a + f.1.1)) c (s.v c + s.v a + f.1.2), s.r⟩
  | .meas q, f, w, s =>
    if b then ⟨Function.update s.v q (s.v q + w + f.1.1), s.r⟩
    else ⟨Function.update s.v q (s.v q + f.1.1), Function.update s.r l (s.v q + f.2)⟩
  | .wait q, f, _, s => ⟨Function.update s.v q (s.v q + f.1.1), s.r⟩

/-- **A location is additive** in its fault, its fresh bit and its input. -/
theorem step_add (b : Bool) (l : L) (op : Op Q) (f f' : PF) (w w' : Bool) (s s' : PSt Q L) :
    step b l op (f + f') (w + w') (s + s') = step b l op f w s + step b l op f' w' s' := by
  cases op <;> cases b <;> ext x <;>
    simp only [step, Bool.false_eq_true, ↓reduceIte, PSt.add_v, PSt.add_r, Pi.add_apply,
      Prod.fst_add, Prod.snd_add, Function.update_apply] <;> split_ifs <;> grind

/-- A location without fault and fresh bit maps the zero state to the zero state. -/
theorem step_zero (b : Bool) (l : L) (op : Op Q) : step b l op 0 0 (0 : PSt Q L) = 0 := by
  cases op <;> cases b <;> ext x <;>
    simp only [step, Bool.false_eq_true, ↓reduceIte, PSt.zero_v, PSt.zero_r, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero, Function.update_apply] <;> split_ifs <;> grind

end Step

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The run of a program in one picture**, with the bases `β`, the faults `F` and the tape
`ω`: the locations act in order. -/
def run (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool) (s : PSt Q L) :
    PSt Q L :=
  P.foldl (fun s x => step (β x.1) x.1 x.2 (F x.1) (ω x.1) s) s

@[simp]
theorem run_nil (β : L → Bool) (F : L → PF) (ω : L → Bool) (s : PSt Q L) : run β [] F ω s = s :=
  rfl

@[simp]
theorem run_cons (β : L → Bool) (x : L × Op Q) (P : List (L × Op Q)) (F : L → PF)
    (ω : L → Bool) (s : PSt Q L) :
    run β (x :: P) F ω s = run β P F ω (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s) := rfl

theorem run_append (β : L → Bool) (P P' : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    (s : PSt Q L) : run β (P ++ P') F ω s = run β P' F ω (run β P F ω s) := by
  simp [run, List.foldl_append]

/-- **The frame lemma**: the run is additive in the faults, the tape and the initial state. In
particular the run with faults is the ideal run plus the run of the faults alone (the Pauli
frame). -/
theorem run_add (β : L → Bool) (P : List (L × Op Q)) (F F' : L → PF) (ω ω' : L → Bool)
    (s s' : PSt Q L) :
    run β P (F + F') (ω + ω') (s + s') = run β P F ω s + run β P F' ω' s' := by
  induction P generalizing s s' with
  | nil => rfl
  | cons x P ih =>
    simp only [run_cons, Pi.add_apply, step_add, ih]

theorem run_zero (β : L → Bool) (P : List (L × Op Q)) : run β P 0 0 (0 : PSt Q L) = 0 := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [run_cons, Pi.zero_apply]
    rw [step_zero, ih]

/-- The run depends only on the bases, faults and tape of the labels of the program. -/
theorem run_congr {β β' : L → Bool} {P : List (L × Op Q)} {F F' : L → PF} {ω ω' : L → Bool}
    (h : ∀ x ∈ P, β x.1 = β' x.1 ∧ F x.1 = F' x.1 ∧ ω x.1 = ω' x.1) (s : PSt Q L) :
    run β P F ω s = run β' P F' ω' s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    rw [run_cons, run_cons, h1, h2, h3]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- The fault part of a run without faults on the labels of the program vanishes. -/
theorem run_faults_zero (β : L → Bool) {P : List (L × Op Q)} {F : L → PF}
    (hF : ∀ x ∈ P, F x.1 = 0) : run β P F 0 0 = 0 := by
  rw [run_congr (F' := 0) (ω' := 0) (fun x hx => ⟨rfl, hF x hx, rfl⟩), run_zero]

/-- **Gadgets on distinct blocks, one after the other.** For every `q` in `qs` with `lk q`, the
gadget `ec q` acts on the block of `q` and writes the records `es q` only, and the decoder step
`tec q` moves the estimate of `q` only (it reads the final records `r'`, at the labels in `M`).
Then each gadget satisfies its specification `Post` from the input of the whole program to its
output, and nothing else changes. -/
theorem run_gadgets {Q B S E T V W R : Type} [DecidableEq B] [DecidableEq S] {β : S → Bool}
    {F : S → PF} {ω : S → Bool} {lk : Q → Prop} [DecidablePred lk]
    (ec : ∀ q, lk q → List (S × Op B)) (es : ∀ q, lk q → E → S)
    (hes : ∀ q q' (h : lk q) (h' : lk q'), q ≠ q' → ∀ e e', es q h e ≠ es q' h' e')
    (bw : PSt B S → Q → V) (est : T → Q → W) (reg : T → R) (tec : ∀ q, lk q → T → T)
    (r' : S → Bool) (M : E → Prop) (Post : ∀ q, lk q → V → W → V → W → Prop)
    (hstep : ∀ q (h : lk q) s tr,
      (∀ e, M e → r' (es q h e) = (run β (ec q h) F ω s).r (es q h e)) →
      (∀ q', q' ≠ q → bw (run β (ec q h) F ω s) q' = bw s q' ∧
        est (tec q h tr) q' = est tr q') ∧
      reg (tec q h tr) = reg tr ∧
      (∀ l', (∀ e, l' ≠ es q h e) → (run β (ec q h) F ω s).r l' = s.r l') ∧
      Post q h (bw s q) (est tr q) (bw (run β (ec q h) F ω s) q) (est (tec q h tr) q))
    (qs : List Q) (hnd : qs.Nodup) (s : PSt B S) (tr : T)
    (hr : ∀ q ∈ qs, ∀ (h : lk q) e, M e → r' (es q h e) =
      (run β (qs.flatMap fun q => if h : lk q then ec q h else []) F ω s).r (es q h e)) :
    let s' := run β (qs.flatMap fun q => if h : lk q then ec q h else []) F ω s
    let tr' := qs.foldl (fun tr q => if h : lk q then tec q h tr else tr) tr
    (∀ q, (q ∉ qs ∨ ¬lk q) → bw s' q = bw s q ∧ est tr' q = est tr q) ∧
    reg tr' = reg tr ∧
    (∀ l', (∀ q ∈ qs, ∀ (h : lk q) e, l' ≠ es q h e) → s'.r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ h : lk q, Post q h (bw s q) (est tr q) (bw s' q) (est tr' q) := by
  induction qs generalizing s tr with
  | nil => exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons q₀ qs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, run_append, List.foldl_cons] at hr ⊢
    by_cases hl : lk q₀
    · simp only [dite_eq_left hl] at hr ⊢
      obtain ⟨i1, i2, i3, i4⟩ := ih hnd.2 (run β (ec q₀ hl) F ω s) (tec q₀ hl tr)
        fun q hq => hr q (List.mem_cons_of_mem _ hq)
      have hne : ∀ q ∈ qs, q₀ ≠ q := fun q hq he => hnd.1 (he ▸ hq)
      obtain ⟨c1, c2, c3, c4⟩ := hstep q₀ hl s tr fun e he =>
        (hr q₀ List.mem_cons_self hl e he).trans
          (i3 _ fun q hq h e' => hes q₀ q hl h (hne q hq) e e')
      refine ⟨fun q hq => ?_, i2.trans c2, fun l' hl' => ?_, fun q hq h => ?_⟩
      · obtain ⟨j1, j2⟩ := i1 q (hq.imp_left fun hq h => hq (List.mem_cons_of_mem _ h))
        obtain ⟨k1, k2⟩ := c1 q (by rintro rfl; simp [hl] at hq)
        exact ⟨j1.trans k1, j2.trans k2⟩
      · exact (i3 l' fun q hq => hl' q (List.mem_cons_of_mem _ hq)).trans
          (c3 l' (hl' q₀ List.mem_cons_self hl))
      · rcases List.mem_cons.mp hq with rfl | hq
        · obtain ⟨j1, j2⟩ := i1 q (Or.inl hnd.1)
          rw [j1, j2]
          exact c4
        · obtain ⟨k1, k2⟩ := c1 q (hne q hq).symm
          have := i4 q hq h
          rwa [k1, k2] at this
    · simp only [dite_eq_right hl, run_nil] at hr ⊢
      obtain ⟨i1, i2, i3, i4⟩ := ih hnd.2 s tr fun q hq => hr q (List.mem_cons_of_mem _ hq)
      refine ⟨fun q hq => i1 q (hq.imp_left fun hq h => hq (List.mem_cons_of_mem _ h)), i2,
        fun l' hl' => i3 l' fun q hq => hl' q (List.mem_cons_of_mem _ hq), fun q hq h => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd h hl
      · exact i4 q hq h

end Run

/-! ### The circuit class -/

/-- **A CSS circuit** with outcomes in `Out`: qubits `Q`, a program of locations with pairwise
distinct labels of the finite type `L`, every label occurring, the basis bit of every location,
and a noiseless classical readout of the outcome from the record (one cell per location). -/
structure Circuit (Out : Type) where
  /-- The qubits. -/
  Q : Type
  /-- The labels of the locations (and the cells of the record). -/
  L : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The locations, in the order in which they act. -/
  prog : List (L × Op Q)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : L, l ∈ prog.map Prod.fst
  /-- The basis bit of every location. -/
  basis : L → Bool
  /-- The classical readout of the outcome. -/
  readout : (L → Bool) → Out

attribute [instance] Circuit.fintypeQ Circuit.decEqQ Circuit.fintypeL Circuit.decEqL

namespace Circuit

variable {Out : Type}

theorem exists_mem_prog (C : Circuit Out) (l : C.L) : ∃ x ∈ C.prog, x.1 = l :=
  List.mem_map.mp (C.complete l)

theorem nodup_skel (C : Circuit Out) : ((skel C.prog).map Prod.fst).Nodup := by
  rw [map_fst_skel]
  exact C.nodup

/-- The wiring of a circuit: that of its skeleton (`BitTower.wiring`). -/
abbrev wiring (C : Circuit Out) : DagExRec.Wiring C.L (BitTower.Link (skel C.prog)) :=
  BitTower.wiring (skel C.prog) C.nodup_skel

/-- The X picture of a run with the faults `F` and the tape `ω`. -/
def xRun (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) : PSt C.Q C.L :=
  run C.basis C.prog (fun l => (F l).1) ω 0

/-- The Z picture of a run with the faults `F` and the tape `ω`. -/
def zRun (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) : PSt C.Q C.L :=
  run (fun l => !C.basis l) C.prog (fun l => (F l).2) ω 0

/-- **The record** of a run: the `Z` measurements from the X picture, the `X` measurements from
the Z picture. -/
def record (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) (l : C.L) : Bool :=
  if C.basis l then (C.zRun F ω).r l else (C.xRun F ω).r l

/-- The outcome of a run with the faults `F` and the tape `ω`. -/
def outcome (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) : Out :=
  C.readout (C.record F ω)

/-- **The dual circuit**: all bases exchanged (conjugation by the transversal Hadamard). -/
def dual (C : Circuit Out) : Circuit Out where
  Q := C.Q
  L := C.L
  prog := C.prog
  nodup := C.nodup
  complete := C.complete
  basis l := !C.basis l
  readout := C.readout

/-- The Z picture of a circuit is the X picture of its dual (with the Z parts of the faults). -/
theorem zRun_eq (C : Circuit Out) (F : C.L → Fault) (ω : C.L → Bool) :
    C.zRun F ω = C.dual.xRun (fun l => ((F l).2, (F l).1)) ω := rfl

end Circuit

/-! ### Outcome distributions -/

section Law

variable {α Out : Type} [Fintype α] [DecidableEq α] [Fintype Out] [DecidableEq Out]

/-- **The law of a function of a uniform tape** `ω : α → Bool`. -/
noncomputable def lawOf (g : (α → Bool) → Out) (x : Out) : ℝ :=
  (#{ω | g ω = x} : ℝ) / 2 ^ Fintype.card α

theorem card_tape : Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
  simp

theorem isProbDist_lawOf (g : (α → Bool) → Out) : IsProbDist (lawOf g) where
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  sum_eq_one := by
    unfold lawOf
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _),
      card_univ, card_tape, Nat.cast_pow, Nat.cast_two, div_self (pow_ne_zero _ two_ne_zero)]

variable {β : Type} [Fintype β] [DecidableEq β]

omit [Fintype Out] in
/-- **A surjective additive map of uniform tapes, followed by a translation, has a uniform
image**: the law of `g (π ω' + h)` under the uniform `ω'` is the law of `g` under the uniform
tape. -/
theorem lawOf_comp_add (π : (β → Bool) →+ (α → Bool)) (hπ : Function.Surjective π)
    (h : α → Bool) (g : (α → Bool) → Out) : lawOf (fun ω' => g (π ω' + h)) = lawOf g := by
  funext x
  set K : ℕ := #{ω' : β → Bool | π ω' = 0} with hK
  have hfib : ∀ ω : α → Bool, #{ω' : β → Bool | π ω' + h = ω} = K := by
    intro ω
    rw [hK, ← AddMonoidHom.card_fiber_eq_of_mem_range π (hπ (ω + h)) (hπ 0)]
    congr 1
    ext ω'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro he
      rw [← he]
      funext a
      simp only [Pi.add_apply]
      grind
    · intro he
      rw [he]
      funext a
      simp only [Pi.add_apply]
      grind
  have hsplit : ∀ S : Finset (α → Bool), #{ω' : β → Bool | π ω' + h ∈ S} = #S * K := by
    intro S
    rw [card_eq_sum_card_fiberwise (s := {ω' : β → Bool | π ω' + h ∈ S}) (t := S)
      (f := fun ω' => π ω' + h) (fun ω' hω' => by simpa using hω')]
    rw [sum_congr rfl fun ω hω => ?_, sum_const, smul_eq_mul]
    rw [filter_filter, ← hfib ω]
    congr 1
    ext ω'
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro he
    rwa [he]
  have hall := hsplit univ
  simp only [mem_univ, filter_true_of_mem fun _ _ => trivial, card_univ, card_tape] at hall
  have hK0 : (K : ℝ) ≠ 0 := by
    have h0 : (0 : β → Bool) ∈ ({ω' : β → Bool | π ω' = 0} : Finset _) := by simp
    exact Nat.cast_ne_zero.mpr (card_ne_zero_of_mem h0)
  unfold lawOf
  have hS := hsplit ({ω | g ω = x} : Finset (α → Bool))
  simp only [mem_filter, mem_univ, true_and] at hS
  have hall' : (2 : ℝ) ^ Fintype.card β = 2 ^ Fintype.card α * K := by exact_mod_cast hall
  rw [hS, hall', Nat.cast_mul]
  field_simp

end Law

section Noisy

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit**: a realization confined to the fault path `Φ` is a fixed fault at every
location of `Φ`, the other locations being ideal; its outcome distribution is the law of the
outcome under the uniform tape. The ideal outcome distribution is the one without faults. -/
noncomputable def noisy (C : Circuit Out) : NoisyCircuit C.L Out :=
  .ofFaults (fun F => lawOf (C.outcome F)) fun _ => isProbDist_lawOf _

theorem noisy_out (C : Circuit Out) {Φ : Finset C.L} (F : (noisy C).Real Φ) :
    (noisy C).out F = lawOf (C.outcome F.val) := rfl

theorem noisy_ideal (C : Circuit Out) : (noisy C).ideal = lawOf (C.outcome 0) := rfl

end Noisy

/-! ### A circuit with random outcomes -/

section Example

/-- The Bell-pair circuit: prepare `|+⟩` on qubit `0` and `|0⟩` on qubit `1`, apply a `CNOT`
from `0` to `1`, and measure both qubits in the `Z` basis; the readout is the pair of outcomes. -/
abbrev bell : Circuit (Bool × Bool) where
  Q := Fin 2
  L := Fin 5
  prog := [(0, .prep 0), (1, .prep 1), (2, .cnot 0 1 (by decide)), (3, .meas 0), (4, .meas 1)]
  nodup := by decide
  complete := by decide
  basis l := l == 0
  readout r := (r 3, r 4)

/-- The outcome of the Bell circuit is the pair `(w, w)` of the fresh bit `w` of the `|+⟩`
preparation, whatever the other bits of the tape. -/
theorem bell_outcome (ω : Fin 5 → Bool) : bell.outcome 0 ω = (ω 0, ω 0) := by
  have h : ω = ![ω 0, ω 1, ω 2, ω 3, ω 4] := by
    funext i; fin_cases i <;> rfl
  rw [h]
  generalize ω 0 = a, ω 1 = b, ω 2 = c, ω 3 = d, ω 4 = e
  revert a b c d e
  decide

/-- **The ideal outcome of the Bell circuit is random**: `(0, 0)` and `(1, 1)` each with
probability `1 / 2`. -/
theorem bell_ideal : (noisy bell).ideal = fun x => if x.1 = x.2 then 1 / 2 else 0 := by
  rw [noisy_ideal]
  funext x
  unfold lawOf
  simp only [bell_outcome]
  have hc : Fintype.card bell.L = 5 := rfl
  rw [hc]
  obtain ⟨a, b⟩ := x
  have key : ∀ a b : Bool, #{ω : Fin 5 → Bool | (ω 0, ω 0) = (a, b)} =
      if a = b then 16 else 0 := by decide
  rw [key a b]
  split_ifs <;> norm_num

end Example

end CSSTower
