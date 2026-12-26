/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Adaptive

/-!
# The gadgets of Aliferis, Gottesman and Preskill for the Steane code

This file defines the simulation `AGP.ft` of a circuit with classical control by the `[[7, 1, 3]]`
code with the gadgets of arXiv:quant-ph/0504218, Section 8, and computes what each of them does
to the blocks.

* **The encoder** (`AGP.encL`, 18 locations): `|0̄⟩` from three `|+⟩`, four `|0⟩`, nine `CNOT`s in
  three time steps and two rests. With all bases exchanged it is the encoder of `|+̄⟩`.
* **An attempt** (`AGP.attL`, 57 locations): two encoded blocks, the ancilla `A` and the verifier
  `V`, a transversal `CNOT` from `A` to `V`, the measurement of `V`, during which `A` rests. The
  attempt is accepted if the outcome is a codeword of logical value `0`.
* **Error correction** (`AGP.ecP`): a verified `|0̄⟩`, a transversal `CNOT` into the data and the
  `X` measurement of the ancilla, which gives the syndrome of the `Z` errors; then a verified `|+̄⟩`
  and the same with the bases exchanged. The corrections are updates of the Pauli frame.

In the paper an ancilla which fails the verification is discarded and another one is used. Here
every ancilla is prepared three times and the first accepted attempt is used, the third one if
none is accepted (`AGP.pick`); three rejections are three faults. The circuit has a fixed set of
locations, and the locations an extended rectangle consists of depend on the measurement outcomes.

The order of the two halves of the error correction is the one of the paper for the control
block of its extended rectangle (Figure 13), on every block.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.1
(Figures 11 to 13).
-/

open Finset

namespace AGP

open CSSTower

/-! ### Labels -/

/-- The locations of an encoder: preparations, `CNOT`s and rests. -/
abbrev EncL : Type := Fin 7 ⊕ Fin 9 ⊕ Fin 2

/-- The locations of an attempt: the encoders of `A` (`false`) and `V` (`true`), then for every
position the `CNOT`, the measurement of `V` and the rest of `A`. -/
abbrev AL : Type := (Bool × EncL) ⊕ (Fin 3 × Fin 7)

/-- The ancillas of the simulation: the one of a preparation, and the two of the error
correction `e` (`false` for `|0̄⟩`). -/
abbrev Slot (L : Type) : Type := L ⊕ (L × Bool) × Bool

/-- **The locations of the simulation**: those of the attempts, those of the transversal gates,
and for every half of an error correction the coupling (`false`) and the measurement (`true`). -/
abbrev FL (L : Type) : Type :=
  (Slot L × Fin 3 × AL) ⊕ (L × Fin 7) ⊕ ((L × Bool) × Bool × Bool × Fin 7)

/-- The blocks of the simulation: the data blocks and the two blocks of every attempt. -/
abbrev FB (Q L : Type) : Type := Q ⊕ Slot L × Fin 3 × Bool

/-- The qubits of the simulation. -/
abbrev FQ (Q L : Type) : Type := FB Q L × Fin 7

section Instances

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

instance : DecidableEq AL := inferInstanceAs (DecidableEq ((Bool × EncL) ⊕ (Fin 3 × Fin 7)))

instance : DecidableEq (Slot L) := inferInstanceAs (DecidableEq (L ⊕ (L × Bool) × Bool))

set_option synthInstance.maxSize 1000 in
instance : DecidableEq (FL L) := inferInstanceAs (DecidableEq
  ((Slot L × Fin 3 × AL) ⊕ (L × Fin 7) ⊕ ((L × Bool) × Bool × Bool × Fin 7)))

set_option synthInstance.maxSize 1000 in
instance : DecidableEq (FB Q L) := inferInstanceAs (DecidableEq (Q ⊕ Slot L × Fin 3 × Bool))

set_option synthInstance.maxSize 1000 in
instance : DecidableEq (FQ Q L) := inferInstanceAs (DecidableEq (FB Q L × Fin 7))

end Instances

/-- A location of an attempt. -/
abbrev att {L : Type} (σ : Slot L) (t : Fin 3) (x : AL) : FL L := .inl (σ, t, x)

/-- A location of a transversal gate. -/
abbrev gad {L : Type} (l : L) (i : Fin 7) : FL L := .inr (.inl (l, i))

/-- A location of an error correction outside the attempts. -/
abbrev ecl {L : Type} (e : L × Bool) (h m : Bool) (i : Fin 7) : FL L := .inr (.inr (e, h, m, i))

/-! ### An attempt -/

/-- The control and target of the `CNOT`s of the encoder. -/
def encC : Fin 9 → Fin 7 × Fin 7 :=
  ![(0, 2), (3, 5), (1, 6), (0, 4), (3, 6), (1, 5), (1, 2), (3, 4), (0, 6)]

theorem encC_ne (k : Fin 9) : (encC k).1 ≠ (encC k).2 := by
  revert k
  decide

/-- The operation of a location of an attempt. -/
def attOp : AL → Op (Bool × Fin 7)
  | .inl (b, .inl i) => .prep (b, i)
  | .inl (b, .inr (.inl k)) => .cnot (b, (encC k).1) (b, (encC k).2)
      fun h => encC_ne k (Prod.ext_iff.mp h).2
  | .inl (b, .inr (.inr k)) => .wait (b, ![2, 5] k)
  | .inr (0, i) => .cnot (false, i) (true, i) (by simp)
  | .inr (1, i) => .meas (true, i)
  | .inr (2, i) => .wait (false, i)

/-- The bases of an attempt to prepare `|0̄⟩`: the qubits `0`, `1`, `3` are prepared in `|+⟩`. -/
def attB : AL → Bool
  | .inl (_, .inl i) => i == 0 || i == 1 || i == 3
  | _ => false

/-- The locations of an encoder, in order. -/
def encL : List EncL :=
  (List.finRange 7).map .inl ++
    [.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5),
      .inr (.inr 0), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr 1)]

/-- The locations of an attempt, in order. -/
def attL : List AL :=
  encL.map (fun x => .inl (false, x)) ++ encL.map (fun x => .inl (true, x)) ++
    (List.finRange 7).map (fun i => .inr (0, i)) ++ (List.finRange 7).map (fun i => .inr (1, i)) ++
    (List.finRange 7).map fun i => .inr (2, i)

theorem nodup_attL : attL.Nodup := by decide +kernel

theorem mem_attL (x : AL) : x ∈ attL := by
  have h : ∀ x : AL, (attL.any fun y => decide (y = x)) = true := by decide +kernel
  obtain ⟨y, hy, he⟩ := List.any_eq_true.mp (h x)
  exact of_decide_eq_true he ▸ hy

/-- The program of an attempt. -/
def attP : List (AL × Op (Bool × Fin 7)) :=
  attL.map fun x => (x, attOp x)

section Small

variable {K : Type} (mk : AL → Bool → K)

/-- **The run of an attempt** to prepare `|0̄⟩` (`pol = false`) or `|+̄⟩` (`pol = true`). -/
def attRun (pol : Bool) (F : AL → Fault) (ω : AL → Bool) : St (Bool × Fin 7) AL K :=
  arun mk (fun x => pol ^^ attB x) F ω (locs attP) St.init

end Small

/-- The bits of a state in one picture: `false` for the `X` bits, `true` for the `Z` bits. -/
def St.pic {Q L K : Type} (s : St Q L K) (p : Bool) : Q → Bool :=
  if p then s.z else s.x

/-- The part of a fault in one picture. -/
def fpic (p : Bool) (f : Fault) : PF :=
  if p then f.2 else f.1

/-- The error of the ancilla of an attempt in the picture `p`. -/
def aw (pol p : Bool) (F : AL → Fault) (ω : AL → Bool) : W7 :=
  fun i => (attRun (fun _ _ => ()) pol F ω).pic p (false, i)

/-- The outcome of the verification of an attempt. -/
def vw (pol : Bool) (F : AL → Fault) (ω : AL → Bool) : W7 :=
  fun i => (attRun (fun _ _ => ()) pol F ω).r (.inr (1, i))

/-! ### The simulation -/

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The qubits of an attempt. -/
def attι (σ : Slot L) (t : Fin 3) (u : Bool × Fin 7) : FQ Q L :=
  (.inr (σ, t, u.1), u.2)

omit [DecidableEq Q] [DecidableEq L] in
theorem attι_injective (σ : Slot L) (t : Fin 3) :
    Function.Injective (attι σ t : _ → FQ Q L) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  simpa [attι] using h

omit [DecidableEq L] in
theorem att_injective (σ : Slot L) (t : Fin 3) : Function.Injective (att σ t) := by
  intro x y h
  simpa using h

/-- The program of the attempt `t` for the ancilla `σ`. -/
def attS (Q : Type) (σ : Slot L) (t : Fin 3) : List (AStep (FQ Q L) (FL L)) :=
  attP.map fun x => .loc (att σ t x.1) (x.2.map (attι σ t) (attι_injective σ t))

/-- The outcome of the verification of the attempt `t` for the ancilla `σ`. -/
def vrec (r : FL L → Bool) (σ : Slot L) (t : Fin 3) : W7 :=
  fun i => r (att σ t (.inr (1, i)))

/-- **The attempt which is used**: the first accepted one, the last one if none is accepted. -/
def pick (r : FL L → Bool) (σ : Slot L) : Fin 3 :=
  if Exact (vrec r σ 0) 0 then 0 else if Exact (vrec r σ 1) 0 then 1 else 2

/-- The three attempts for the ancilla `σ`. -/
def ancS (Q : Type) (σ : Slot L) : List (AStep (FQ Q L) (FL L)) :=
  attS Q σ 0 ++ attS Q σ 1 ++ attS Q σ 2

/-- The outcome of the measurement in the half `h` of the error correction `e`. -/
def mrec (r : FL L → Bool) (e : L × Bool) (h : Bool) : W7 :=
  fun i => r (ecl e h true i)

/-- **One half of the error correction** `e` on the block `q`: the ancilla, the coupling, the
measurement and the correction. -/
def halfS (e : L × Bool) (q : Q) (h : Bool) : List (AStep (FQ Q L) (FL L)) :=
  ancS Q (.inr (e, h)) ++
    ((List.finRange 7).map fun i => .sel (.inr (.inr (e, h), 0, false), i)
      fun r => (.inr (.inr (e, h), pick r (.inr (e, h)), false), i)) ++
    tloc (ecl e h false) (fun i =>
      .cnot (.inl q, i) (.inr (.inr (e, h), 0, false), i) (by simp)) ++
    tloc (ecl e h true) (fun i => .meas (.inr (.inr (e, h), 0, false), i)) ++
    (List.finRange 7).map fun i => .fix (.inl q, i)
      (fun r => (if h then corr (syn (mrec r e h)) else 0) i)
      fun r => (if h then 0 else corr (syn (mrec r e h))) i

/-- **The error correction** `e` on the block `q`. -/
def ecStep (e : L × Bool) (q : Q) : List (AStep (FQ Q L) (FL L)) :=
  halfS e q false ++ halfS e q true

/-- The decoded record. -/
def drec (r : FL L → Bool) (l : L) : Bool :=
  dec fun i => r (gad l i)

/-- **The simulation of a step.** A preparation is an ancilla which rests once; the other
locations are transversal; every output passes an error correction. The classical control reads
the decoded record. -/
def ftStep : AStep Q L → List (AStep (FQ Q L) (FL L))
  | .loc l (.prep q) =>
    ancS Q (.inl l) ++ ((List.finRange 7).map fun i => .sel (.inl q, i)
      fun r => (.inr (.inl l, pick r (.inl l), false), i)) ++
      tloc (gad l) (fun i => .wait (.inl q, i)) ++ ecStep (l, false) q
  | .loc l (.cnot a c h) =>
    tloc (gad l) (fun i => .cnot (.inl a, i) (.inl c, i) (by simpa using h)) ++
      ecStep (l, false) a ++ ecStep (l, true) c
  | .loc l (.meas q) => tloc (gad l) fun i => .meas (.inl q, i)
  | .loc l (.wait q) => tloc (gad l) (fun i => .wait (.inl q, i)) ++ ecStep (l, false) q
  | .sel q c => (List.finRange 7).map fun i => .sel (.inl q, i) fun r => (.inl (c (drec r)), i)
  | .fix q f g => (List.finRange 7).map fun i =>
      .fix (.inl q, i) (fun r => f (drec r)) fun r => g (drec r)

/-- **The simulation of a program.** -/
def ft (P : List (AStep Q L)) : List (AStep (FQ Q L) (FL L)) :=
  P.flatMap ftStep

/-- The polarity of an ancilla: `|0̄⟩` for `false`, `|+̄⟩` for `true`. -/
def pol (β : L → Bool) : Slot L → Bool
  | .inl l => β l
  | .inr (_, h) => h

/-- The bases of the simulation. -/
def ftB (β : L → Bool) : FL L → Bool
  | .inl (σ, _, x) => pol β σ ^^ attB x
  | .inr (.inl (l, _)) => β l
  | .inr (.inr (_, h, _, _)) => !h

end FT

end AGP
