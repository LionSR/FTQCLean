/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShorThreshold

/-!
# CSS circuits with dephased classical gates: a model for measurement-free fault tolerance

Gottesman's Section 15.3.1 replaces the measurements and the classical processing of
fault-tolerant gadgets by quantum circuits acting on the measured qubits as classical bits: "we
don't care about phase errors on the classical data, so it's enough to use a classical
error-correcting code and fault-tolerant protocol for this part of the circuit". This file sets up
a circuit class in which such gadgets live (`FTQCLean.FT.MeasurementFree.QuantumECGadget`) and
which contains the gadgets it needs to simulate itself: the CSS circuits of
`FTQCLean.FT.Tower.PauliCircuit` together with **dephased classical gates**.

## The circuit class

A location (`MFQ.MOp`) is either a CSS location (`|0⟩`/`|+⟩` preparation, `CNOT`, `Z`/`X`
measurement, wait, with the basis bit of `CSSTower.Op`) or a **classical gate** `cg a c g` on two
distinct qubits, with an arbitrary map `g : Bool → Bool → Bool × Bool` of their values. With basis
`false` it is a classical gate in the computational basis: the two qubits are dephased (an
independent uniformly random `Z` on each) and then `g` is applied to their computational-basis
values (a classical channel; a `Toffoli`, a majority or an `OR` written into one of the inputs
are examples). With basis `true` it is the same gate conjugated by Hadamards (dephasing by random
`X`, then `g` on the `X`-basis values).

## The semantics (the two-bit model of `CSSTower`, extended)

The state of a qubit is described by its `X` bit and its `Z` bit (`CSSTower.PSt`); each location
uses two fresh uniform bits of a tape `ω : L × Bool → Bool`. The **X picture** of a location with
basis `b` (`MFQ.step`) is that of `CSSTower.step` for a CSS location, and for a classical gate:

* basis `false`: `(x a, x c) := g (x a) (x c)`; the inputs are written in the log `c l`;
* basis `true`: `x a += ω (l, false)`, `x c += ω (l, true)` (the dephasing).

The **Z picture** is the X picture with all bases exchanged (`MFQ.Circuit.zRun`), so that the
`Z` bits of the qubits of a computational-basis classical gate are randomized, which is the
dephasing. A dephased qubit is a classical mixture of basis states, and on it any map of basis
states is realized; this is why this extension of the (non-negative) CSS phase-space model
describes these gates. As in `FTQCLean.FT.Tower.PauliCircuit` the model is the definition of
the semantics; it is not derived from the Hilbert-space model here.

Faults are those of `CSSTower`: after its ideal action a faulty location flips arbitrarily the
bits of its qubits and its recorded bit, in both pictures (for a classical gate, an arbitrary
output). A realization fixes the faults (they are not functions of the tape).

## Deterministic classical inputs

The run is no longer additive (the classical gates are nonlinear). It is additive in the
following sense (`MFQ.run_four`, `MFQ.Circuit.record_shift`): if the inputs of the classical
gates in the ideal run do not depend on the tape (`MFQ.Circuit.DetIn`), the record with faults
`G` and tape `a + b` is the record with faults `G` and tape `b`, plus the ideal records with the
tapes `a` and `0`. This is the frame decomposition a level reduction needs: every CSS circuit
satisfies `DetIn` (`MFQ.Circuit.detIn_ofCSS`); the classical gates of the measurement-free error
correction act on syndromes, which are deterministic in the ideal run.

## Main definitions

* `MFQ.MOp`, `MFQ.step`, `MFQ.run`: locations and their X picture.
* `MFQ.Circuit`, `MFQ.Circuit.record`, `MFQ.Circuit.outcome`, `MFQ.Circuit.dual`, `MFQ.noisy`.
* `MFQ.Circuit.DetIn`: the inputs of the classical gates of the ideal run are deterministic.
* `MFQ.Circuit.ofCSS`: a CSS circuit of `FTQCLean.FT.Tower.PauliCircuit` in this class.

## Main statements

* `MFQ.run_four`: the four-run frame lemma.
* `MFQ.run_loc`: placement of a local program by injective maps of qubits and labels.
* `MFQ.Circuit.record_shift`: the frame decomposition of the record under `DetIn`.
* `MFQ.Circuit.detIn_ofCSS`, `MFQ.Circuit.lawOf_outcome_ofCSS`: CSS circuits, with the same
  outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1 (pp. 286–289), Section 10.1 (the model of locations), Definition 14.1.
-/

open Finset

namespace MFQ

open CSSTower

/-! ### Locations -/

/-- **A location of the class**: a CSS location, or a classical gate `g` on two distinct qubits
(with basis `false` on their computational-basis values after dephasing, with basis `true` on
their `X`-basis values). -/
inductive MOp (Q : Type) where
  /-- A CSS location. -/
  | css (op : Op Q)
  /-- The classical gate `g` on the distinct qubits `a`, `c`. -/
  | cg (a c : Q) (h : a ≠ c) (g : Bool → Bool → Bool × Bool)

namespace MOp

variable {Q : Type}

/-- The qubits of a location. -/
def supp : MOp Q → List Q
  | css op => op.supp
  | cg a c _ _ => [a, c]

theorem supp_nodup (op : MOp Q) : op.supp.Nodup := by
  cases op with
  | css op => exact op.supp_nodup
  | cg a c h _ => simp [supp, h]

/-- The CSS location with the same qubits (for the wiring). -/
def skelOp : MOp Q → Op Q
  | css op => op
  | cg a c h _ => .cnot a c h

@[simp]
theorem supp_skelOp (op : MOp Q) : op.skelOp.supp = op.supp := by
  cases op <;> rfl

/-- A location moved along an injective map of qubits. -/
def map {Q₂ : Type} (ι : Q → Q₂) (hι : Function.Injective ι) : MOp Q → MOp Q₂
  | css op => css (op.map ι hι)
  | cg a c h g => cg (ι a) (ι c) (fun he => h (hι he)) g

theorem supp_map {Q₂ : Type} (ι : Q → Q₂) (hι : Function.Injective ι) (op : MOp Q) :
    (op.map ι hι).supp = op.supp.map ι := by
  cases op with
  | css op => exact PhaseTower.supp_map ι hι op
  | cg => rfl

end MOp

/-- The skeleton of a program, for the wiring (`BitTower.Link`). -/
def mskel {Q L : Type} (P : List (L × MOp Q)) : List (L × BitTower.Instr Q Unit) :=
  skel (P.map fun x => (x.1, x.2.skelOp))

theorem map_fst_mskel {Q L : Type} (P : List (L × MOp Q)) :
    (mskel P).map Prod.fst = P.map Prod.fst := by
  simp [mskel, Function.comp_def]

/-! ### States and the X picture -/

/-- **The state of one picture**: the bits of the qubits, the record, and the log of the inputs
of the classical gates. -/
@[ext]
structure St (Q L : Type) where
  /-- The bits of the qubits. -/
  v : Q → Bool
  /-- The record. -/
  r : L → Bool
  /-- The log of the inputs of the classical gates (in this picture). -/
  c : L → Bool × Bool

namespace St

variable {Q L : Type}

instance : Add (St Q L) := ⟨fun s t => ⟨s.v + t.v, s.r + t.r, s.c + t.c⟩⟩

instance : Zero (St Q L) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem add_v (s t : St Q L) : (s + t).v = s.v + t.v := rfl

@[simp] theorem add_r (s t : St Q L) : (s + t).r = s.r + t.r := rfl

@[simp] theorem add_c (s t : St Q L) : (s + t).c = s.c + t.c := rfl

@[simp] theorem zero_v : (0 : St Q L).v = 0 := rfl

@[simp] theorem zero_r : (0 : St Q L).r = 0 := rfl

@[simp] theorem zero_c : (0 : St Q L).c = 0 := rfl

/-- The CSS part of a state. -/
def toP (s : St Q L) : PSt Q L := ⟨s.v, s.r⟩

end St

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **One location in the X picture**, with basis `b`, label `l`, fault `f` and fresh bits
`w`, `w'`: a CSS location acts as in `CSSTower.step`; a classical gate applies `g` (basis
`false`, logging its inputs) or randomizes its two bits (basis `true`). -/
def step (b : Bool) (l : L) : MOp Q → PF → Bool → Bool → St Q L → St Q L
  | .css op, f, w, _, s => ⟨(CSSTower.step b l op f w s.toP).v, (CSSTower.step b l op f w s.toP).r,
      s.c⟩
  | .cg a c _ g, f, w, w', s =>
    if b then
      ⟨Function.update (Function.update s.v a (s.v a + w + f.1.1)) c (s.v c + w' + f.1.2), s.r,
        s.c⟩
    else
      ⟨Function.update (Function.update s.v a ((g (s.v a) (s.v c)).1 + f.1.1)) c
        ((g (s.v a) (s.v c)).2 + f.1.2), s.r, Function.update s.c l (s.v a, s.v c)⟩

/-- **The run of a program in the X picture**, with the bases `β`, the faults `F` and the tape
`ω`. -/
def run (β : L → Bool) (P : List (L × MOp Q)) (F : L → PF) (ω : L × Bool → Bool) (s : St Q L) :
    St Q L :=
  P.foldl (fun s x => step (β x.1) x.1 x.2 (F x.1) (ω (x.1, false)) (ω (x.1, true)) s) s

@[simp]
theorem run_nil (β : L → Bool) (F : L → PF) (ω : L × Bool → Bool) (s : St Q L) :
    run β [] F ω s = s := rfl

@[simp]
theorem run_cons (β : L → Bool) (x : L × MOp Q) (P : List (L × MOp Q)) (F : L → PF)
    (ω : L × Bool → Bool) (s : St Q L) :
    run β (x :: P) F ω s =
      run β P F ω (step (β x.1) x.1 x.2 (F x.1) (ω (x.1, false)) (ω (x.1, true)) s) := rfl

theorem run_append (β : L → Bool) (P P' : List (L × MOp Q)) (F : L → PF) (ω : L × Bool → Bool)
    (s : St Q L) : run β (P ++ P') F ω s = run β P' F ω (run β P F ω s) := by
  simp [run, List.foldl_append]

/-- The run depends only on the bases, faults and tape of the labels of the program. -/
theorem run_congr {β β' : L → Bool} {P : List (L × MOp Q)} {F F' : L → PF}
    {ω ω' : L × Bool → Bool}
    (h : ∀ x ∈ P, β x.1 = β' x.1 ∧ F x.1 = F' x.1 ∧ ω (x.1, false) = ω' (x.1, false) ∧
      ω (x.1, true) = ω' (x.1, true)) (s : St Q L) :
    run β P F ω s = run β' P F' ω' s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h x List.mem_cons_self
    rw [run_cons, run_cons, h1, h2, h3, h4]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem step_c_of_ne (b : Bool) {l l' : L} (h : l' ≠ l) (op : MOp Q) (f : PF) (w w' : Bool)
    (s : St Q L) : (step b l op f w w' s).c l' = s.c l' := by
  cases op with
  | css => rfl
  | cg a c _ g => cases b <;> simp [step, Function.update_of_ne h]

/-- A run does not change the log outside its labels. -/
theorem run_c_of_notMem {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF}
    {ω : L × Bool → Bool} {l : L} (h : l ∉ P.map Prod.fst) (s : St Q L) :
    (run β P F ω s).c l = s.c l := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih h.2, step_c_of_ne _ h.1]

theorem step_r_of_ne (b : Bool) {l l' : L} (h : l' ≠ l) (op : MOp Q) (f : PF) (w w' : Bool)
    (s : St Q L) : (step b l op f w w' s).r l' = s.r l' := by
  cases op with
  | css op => cases op <;> cases b <;> simp [step, CSSTower.step, St.toP, Function.update_of_ne h]
  | cg a c _ g => cases b <;> simp [step]

/-- A run does not change the record outside its labels. -/
theorem run_r_of_notMem {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF}
    {ω : L × Bool → Bool} {l : L} (h : l ∉ P.map Prod.fst) (s : St Q L) :
    (run β P F ω s).r l = s.r l := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih h.2, step_r_of_ne _ h.1]

theorem step_v_of_notMem (b : Bool) (l : L) {op : MOp Q} {u : Q} (h : u ∉ op.supp) (f : PF)
    (w w' : Bool) (s : St Q L) : (step b l op f w w' s).v u = s.v u := by
  cases op with
  | css op =>
    cases op <;> cases b <;> simp_all [step, CSSTower.step, St.toP, MOp.supp, Op.supp]
  | cg a c _ g =>
    simp only [MOp.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    cases b <;> simp [step, Function.update_of_ne h.1, Function.update_of_ne h.2]

/-- A run does not change the qubits outside the supports of its locations. -/
theorem run_v_of_notMem {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF}
    {ω : L × Bool → Bool} {u : Q} (h : ∀ x ∈ P, u ∉ x.2.supp) (s : St Q L) :
    (run β P F ω s).v u = s.v u := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      step_v_of_notMem _ _ (h x List.mem_cons_self)]

end Step

/-! ### CSS programs -/

section CSS

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A CSS program as a program of the class. -/
def ofCSS (P : List (L × Op Q)) : List (L × MOp Q) :=
  P.map fun x => (x.1, .css x.2)

/-- **A CSS program runs as in `CSSTower`** (with the first fresh bit of every label), and does
not touch the log. -/
theorem run_ofCSS (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L × Bool → Bool)
    (s : St Q L) :
    run β (ofCSS P) F ω s = ⟨(CSSTower.run β P F (fun l => ω (l, false)) s.toP).v,
      (CSSTower.run β P F (fun l => ω (l, false)) s.toP).r, s.c⟩ := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih => rw [ofCSS, List.map_cons, run_cons, ← ofCSS, ih]; rfl

theorem run_ofCSS_c (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L × Bool → Bool)
    (s : St Q L) : (run β (ofCSS P) F ω s).c = s.c := by
  rw [run_ofCSS]

end CSS

/-! ### The four-run frame lemma -/

section Frame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem bool_four (x y : Bool) : x + y + x + y = false := by
  cases x <;> cases y <;> rfl

theorem pf_add_zero_add_add_zero (f : PF) : f + 0 + f + 0 = 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := f
  cases a <;> cases b <;> cases c <;> rfl

theorem lin4 (x₁ x₂ x₃ x₄ w₁ w₂ w₃ w₄ e : Bool) (hx : x₁ + x₂ + x₃ + x₄ = false)
    (hw : w₁ + w₂ + w₃ + w₄ = false) :
    x₁ + w₁ + e + (x₂ + w₂ + false) + (x₃ + w₃ + e) + (x₄ + w₄ + false) = false := by
  revert x₁ x₂ x₃ x₄ w₁ w₂ w₃ w₄ e
  decide

theorem lin2 (y z e : Bool) : y + e + (z + false) + (y + e) + (z + false) = false := by
  revert y z e
  decide

theorem eq13 {x₁ x₂ x₃ x₄ : Bool} (h : x₁ + x₂ + x₃ + x₄ = false) (h' : x₂ = x₄) : x₁ = x₃ := by
  subst h'
  revert x₁ x₂ x₃
  decide

/-- **One step of the four-run lemma.** -/
theorem step_four (b : Bool) (l : L) (op : MOp Q) (f : PF) (w₁ w₂ w₃ w₄ w₁' w₂' w₃' w₄' : Bool)
    (hw : w₁ + w₂ + w₃ + w₄ = false) (hw' : w₁' + w₂' + w₃' + w₄' = false)
    (s₁ s₂ s₃ s₄ : St Q L) (hv : s₁.v + s₂.v + s₃.v + s₄.v = 0)
    (hr : s₁.r + s₂.r + s₃.r + s₄.r = 0)
    (hc : ∀ a c h g, op = .cg a c h g → b = false → s₂.v a = s₄.v a ∧ s₂.v c = s₄.v c) :
    (step b l op f w₁ w₁' s₁).v + (step b l op 0 w₂ w₂' s₂).v + (step b l op f w₃ w₃' s₃).v +
        (step b l op 0 w₄ w₄' s₄).v = 0 ∧
      (step b l op f w₁ w₁' s₁).r + (step b l op 0 w₂ w₂' s₂).r + (step b l op f w₃ w₃' s₃).r +
        (step b l op 0 w₄ w₄' s₄).r = 0 := by
  cases op with
  | css op =>
    have hs : s₁.toP + s₂.toP + s₃.toP + s₄.toP = 0 := by
      ext x
      · exact congrFun hv x
      · exact congrFun hr x
    have e : CSSTower.step b l op f w₁ s₁.toP + CSSTower.step b l op 0 w₂ s₂.toP +
        CSSTower.step b l op f w₃ s₃.toP + CSSTower.step b l op 0 w₄ s₄.toP = 0 := by
      rw [← CSSTower.step_add, ← CSSTower.step_add, ← CSSTower.step_add,
        pf_add_zero_add_add_zero, hw, hs]
      exact CSSTower.step_zero b l op
    exact ⟨congrArg PSt.v e, congrArg PSt.r e⟩
  | cg a c hac g =>
    cases b with
    | true =>
      refine ⟨funext fun u => ?_, by simpa [step] using hr⟩
      have hu := congrFun hv u
      simp only [Pi.add_apply, Pi.zero_apply] at hu
      simp only [step, ↓reduceIte, Pi.add_apply, Pi.zero_apply, Function.update_apply,
        Prod.fst_zero, Prod.snd_zero]
      split_ifs with h1 h2
      · subst h1
        exact lin4 _ _ _ _ _ _ _ _ _ hu hw'
      · subst h2
        exact lin4 _ _ _ _ _ _ _ _ _ hu hw
      · exact hu
    | false =>
      obtain ⟨ha, hc'⟩ := hc a c hac g rfl rfl
      have hva := congrFun hv a
      have hvc := congrFun hv c
      simp only [Pi.add_apply, Pi.zero_apply] at hva hvc
      have e1 : s₁.v a = s₃.v a := eq13 hva ha
      have e3 : s₁.v c = s₃.v c := eq13 hvc hc'
      refine ⟨funext fun u => ?_, by simpa [step] using hr⟩
      have hu := congrFun hv u
      simp only [Pi.add_apply, Pi.zero_apply] at hu
      simp only [step, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.zero_apply,
        Function.update_apply, Prod.fst_zero, Prod.snd_zero]
      split_ifs
      · rw [e1, e3, ha, hc']
        exact lin2 _ _ _
      · rw [e1, e3, ha, hc']
        exact lin2 _ _ _
      · exact hu

/-- **The four-run frame lemma**: two runs with the faults `F` and two fault-free runs, with
tapes and initial states summing to zero; if the two fault-free runs give the same inputs to the
classical gates (their logs agree on the labels of the program), the final states sum to zero. -/
theorem run_four (β : L → Bool) {P : List (L × MOp Q)} (hP : (P.map Prod.fst).Nodup)
    (F : L → PF) {ω₁ ω₂ ω₃ ω₄ : L × Bool → Bool} (hω : ω₁ + ω₂ + ω₃ + ω₄ = 0)
    {s₁ s₂ s₃ s₄ : St Q L} (hv : s₁.v + s₂.v + s₃.v + s₄.v = 0)
    (hr : s₁.r + s₂.r + s₃.r + s₄.r = 0)
    (hc : ∀ l ∈ P.map Prod.fst, (run β P 0 ω₂ s₂).c l = (run β P 0 ω₄ s₄).c l) :
    (run β P F ω₁ s₁).v + (run β P 0 ω₂ s₂).v + (run β P F ω₃ s₃).v + (run β P 0 ω₄ s₄).v = 0 ∧
    (run β P F ω₁ s₁).r + (run β P 0 ω₂ s₂).r + (run β P F ω₃ s₃).r + (run β P 0 ω₄ s₄).r = 0 :=
  by
  induction P generalizing s₁ s₂ s₃ s₄ with
  | nil => exact ⟨hv, hr⟩
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    rw [List.map_cons, List.nodup_cons] at hP
    simp only [run_cons, Pi.zero_apply]
    have hw : ∀ i, ω₁ (l, i) + ω₂ (l, i) + ω₃ (l, i) + ω₄ (l, i) = false := fun i =>
      congrFun hω (l, i)
    have hst := step_four (β l) l op (F l) _ _ _ _ _ _ _ _ (hw false) (hw true) s₁ s₂ s₃ s₄ hv hr
      (fun a c h g hop hb => by
        have h1 := hc l List.mem_cons_self
        simp only [run_cons, Pi.zero_apply] at h1
        rw [run_c_of_notMem hP.1, run_c_of_notMem hP.1, hop, hb] at h1
        simpa only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self,
          Prod.mk.injEq] using h1)
    refine ih hP.2 hst.1 hst.2 fun l' hl' => ?_
    have := hc l' (List.mem_cons_of_mem _ hl')
    simpa only [run_cons, Pi.zero_apply] using this

end Frame

/-! ### Circuits of the class -/

/-- **A circuit of the class** with outcomes in `Out`: as `CSSTower.Circuit`, with locations
`MOp`. -/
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
  prog : List (L × MOp Q)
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

/-- The X picture of a run with the faults `F` and the tape `ω`. -/
def xRun (C : Circuit Out) (F : C.L → Fault) (ω : C.L × Bool → Bool) : St C.Q C.L :=
  run C.basis C.prog (fun l => (F l).1) ω 0

/-- The Z picture of a run: the X picture with all bases exchanged. -/
def zRun (C : Circuit Out) (F : C.L → Fault) (ω : C.L × Bool → Bool) : St C.Q C.L :=
  run (fun l => !C.basis l) C.prog (fun l => (F l).2) ω 0

/-- **The record** of a run: the `Z` measurements from the X picture, the `X` measurements from
the Z picture. -/
def record (C : Circuit Out) (F : C.L → Fault) (ω : C.L × Bool → Bool) (l : C.L) : Bool :=
  if C.basis l then (C.zRun F ω).r l else (C.xRun F ω).r l

/-- The outcome of a run with the faults `F` and the tape `ω`. -/
def outcome (C : Circuit Out) (F : C.L → Fault) (ω : C.L × Bool → Bool) : Out :=
  C.readout (C.record F ω)

/-- **The classical gates have deterministic inputs** in the ideal run, in both pictures. -/
def DetIn (C : Circuit Out) : Prop :=
  ∀ ω : C.L × Bool → Bool,
    (run C.basis C.prog 0 ω 0).c = (run C.basis C.prog 0 0 0).c ∧
    (run (fun l => !C.basis l) C.prog 0 ω 0).c = (run (fun l => !C.basis l) C.prog 0 0 0).c

theorem run_r_shift (C : Circuit Out) (β : C.L → Bool)
    (hD : ∀ ω : C.L × Bool → Bool, (run β C.prog 0 ω 0).c = (run β C.prog 0 0 0).c)
    (G : C.L → PF) (a b : C.L × Bool → Bool) :
    (run β C.prog G (a + b) 0).r =
      (run β C.prog G b 0).r + (run β C.prog 0 a 0).r + (run β C.prog 0 0 0).r := by
  have h := (run_four β C.nodup G (ω₁ := a + b) (ω₂ := a) (ω₃ := b) (ω₄ := 0)
    (by funext x; simp only [Pi.add_apply, Pi.zero_apply]; cases a x <;> cases b x <;> rfl)
    (s₁ := 0) (s₂ := 0) (s₃ := 0) (s₄ := 0) (by simp) (by simp)
    fun l _ => by rw [hD a]).2
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.zero_apply] at hl ⊢
  grind

/-- **The frame decomposition of the record**: if the classical gates have deterministic
inputs, the record with faults `G` and tape `a + b` is the record with tape `b`, plus the ideal
records with the tapes `a` and `0`. -/
theorem record_shift (C : Circuit Out) (hD : C.DetIn) (G : C.L → Fault)
    (a b : C.L × Bool → Bool) :
    C.record G (a + b) = C.record G b + C.record 0 a + C.record 0 0 := by
  funext l
  have hx := congrFun (C.run_r_shift C.basis (fun ω => (hD ω).1) (fun l => (G l).1) a b) l
  have hz := congrFun (C.run_r_shift (fun l => !C.basis l) (fun ω => (hD ω).2)
    (fun l => (G l).2) a b) l
  simp only [record, xRun, zRun, Pi.add_apply] at hx hz ⊢
  split_ifs
  · exact hz
  · exact hx

end Circuit

section Noisy

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit**: a realization confined to `Φ` is a fixed fault at every location of
`Φ`; its outcome distribution is the law of the outcome under the uniform tape. -/
noncomputable def noisy (C : Circuit Out) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := lawOf (C.outcome F.val)
  ideal := lawOf (C.outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (notMem_empty l)
    change lawOf (C.outcome F.val) = _
    rw [this]

theorem noisy_ideal (C : Circuit Out) : (noisy C).ideal = lawOf (C.outcome 0) := rfl

end Noisy

/-! ### CSS circuits in the class -/

namespace Circuit

variable {Out : Type}

/-- **A CSS circuit as a circuit of the class.** -/
def ofCSS (C : CSSTower.Circuit Out) : Circuit Out where
  Q := C.Q
  L := C.L
  prog := MFQ.ofCSS C.prog
  nodup := by simpa [MFQ.ofCSS, Function.comp_def] using C.nodup
  complete l := by simpa [MFQ.ofCSS, Function.comp_def] using C.complete l
  basis := C.basis
  readout := C.readout

/-- The first fresh bit of every label. -/
def tape0 {L : Type} : (L × Bool → Bool) →+ (L → Bool) where
  toFun ω l := ω (l, false)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tape0_surjective {L : Type} : Function.Surjective (tape0 (L := L)) :=
  fun τ => ⟨fun x => τ x.1, rfl⟩

theorem outcome_ofCSS (C : CSSTower.Circuit Out) (F : C.L → Fault) (ω : C.L × Bool → Bool) :
    (ofCSS C).outcome F ω = C.outcome F (tape0 ω) := by
  change C.readout ((ofCSS C).record F ω) = C.readout (C.record F (tape0 ω))
  congr 1
  funext l
  change (if C.basis l then (run (fun l => !C.basis l) (MFQ.ofCSS C.prog) (fun l => (F l).2) ω
    0).r l else (run C.basis (MFQ.ofCSS C.prog) (fun l => (F l).1) ω 0).r l) = _
  rw [run_ofCSS, run_ofCSS]
  rfl

/-- **Every CSS circuit has deterministic classical inputs** (it has no classical gate). -/
theorem detIn_ofCSS (C : CSSTower.Circuit Out) : (ofCSS C).DetIn := fun ω => by
  change (run C.basis (MFQ.ofCSS C.prog) 0 ω 0).c = (run C.basis (MFQ.ofCSS C.prog) 0 0 0).c ∧
    (run (fun l => !C.basis l) (MFQ.ofCSS C.prog) 0 ω 0).c =
      (run (fun l => !C.basis l) (MFQ.ofCSS C.prog) 0 0 0).c
  exact ⟨(run_ofCSS_c _ _ _ _ _).trans (run_ofCSS_c _ _ _ _ _).symm,
    (run_ofCSS_c _ _ _ _ _).trans (run_ofCSS_c _ _ _ _ _).symm⟩

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **A CSS circuit has the same outcome distributions in the class**, ideal and noisy. -/
theorem lawOf_outcome_ofCSS (C : CSSTower.Circuit Out) (F : C.L → Fault) :
    lawOf ((ofCSS C).outcome F) = lawOf (C.outcome F) := by
  have e : (ofCSS C).outcome F = fun ω => C.outcome F (tape0 ω + 0) := by
    funext ω
    exact (outcome_ofCSS C F ω).trans (congrArg (C.outcome F) (add_zero _).symm)
  rw [e]
  exact lawOf_comp_add tape0 tape0_surjective 0 (C.outcome F)

theorem noisy_ofCSS_ideal (C : CSSTower.Circuit Out) :
    (noisy (ofCSS C)).ideal = (CSSTower.noisy C).ideal :=
  lawOf_outcome_ofCSS C 0

end Circuit

/-! ### Placement of programs -/

section Loc

variable {Q₁ Q₂ L₁ L₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- The state seen through an injective map of qubits and an injective map of labels. -/
def St.loc (ι : Q₁ → Q₂) (lab : L₁ → L₂) (s : St Q₂ L₂) : St Q₁ L₁ :=
  ⟨s.v ∘ ι, s.r ∘ lab, s.c ∘ lab⟩

theorem step_loc (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (hlab : Function.Injective lab) (b : Bool) (l : L₁) (op : MOp Q₁) (f : PF) (w w' : Bool)
    (s : St Q₂ L₂) :
    (step b (lab l) (op.map ι hι) f w w' s).loc ι lab = step b l op f w w' (s.loc ι lab) := by
  cases op with
  | css op =>
    have h := congrArg (PSt.relab lab) (step_map ι hι b (lab l) op f w s.toP)
    rw [step_relab lab hlab] at h
    exact St.ext (congrArg PSt.v h) (congrArg PSt.r h) rfl
  | cg a c h g =>
    cases b <;>
      simp [St.loc, step, MOp.map, Function.update_comp_eq_of_injective _ hι,
        Function.update_comp_eq_of_injective _ hlab]

/-- **Localization**: a program placed by injective maps of qubits and labels, seen through
them, runs as the local program. -/
theorem run_loc (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (hlab : Function.Injective lab) (β : L₂ → Bool) (P : List (L₁ × MOp Q₁)) (F : L₂ → PF)
    (ω : L₂ × Bool → Bool) (s : St Q₂ L₂) :
    (run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).loc ι lab =
      run (β ∘ lab) P (F ∘ lab) (fun x => ω (lab x.1, x.2)) (s.loc ι lab) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih => simp only [List.map_cons, run_cons, ih, step_loc ι hι lab hlab,
      Function.comp_apply]

end Loc

end MFQ
