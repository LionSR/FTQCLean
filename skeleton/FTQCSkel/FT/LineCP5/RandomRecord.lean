/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.Threshold
import FTQCLean.FT.Tower.CoherentCliffordGramRecord

/-!
# The record decoder of the `[[25, 1, 5]]` tower on a single line

Gottesman, Section 15.2.2 (p. 284) with Lemma 14.5 and Theorem 14.6. The statistical distance
of Theorem 15.5 for circuits with random outcomes needs the simulation at the level of the
*records* of the logical circuit, not only of its outcomes. This file defines the decoder of
the records of every level of the line tower (`BS5Line.decLine`), through which the readout
factors, proves its equivariance under the record flips of bare logical operators, and states
Lemma 14.5 on the decoded records.

## Main definitions

* `BS5Line.recC`: a CSS circuit with its record as outcome.
* `BS5Line.decFT`: the decoder of the records of the compact `FT(C)` (both pictures of
  `BS5Tower.track`); `BS5Line.decStep`: the decoder of one level of the line tower;
  `BS5Line.decLine`: the decoder of the level `m`.
* `BS5Line.BareFlip`: a record flip of `FT(C)` of the shape left by bare logical operators: no
  flip in the EC gadgets, and in the transversal measurement of `l` a flip of every line parity
  by the logical flip `τ l`.

## Main statements

* `BS5Line.readout_lineTower`: the readout of the level `m` is the readout of the logical
  circuit after the decoder.
* `BS5Line.decFT_add`: the decoder of `FT(C)` is equivariant under bare flips.
* `BS5Line.push_recDist_step`, `BS5Line.push_recDist_line` (**Lemma 14.5 and Theorem 14.6 on
  the records of the line tower**): Pauli faults confined to a fault path whose level-`0`
  fault path is empty give, after the decoder, the ideal record distribution of the logical
  circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Lemma 14.5, Theorem 14.6, Section 15.8.3 (Lemma 15.7).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

namespace BS5Line

section Decoder

variable {Out : Type}

/-- **A CSS circuit with its record as outcome**: the same locations, the identity readout. -/
def recC (C : Circuit Out) : Circuit (C.L → Bool) :=
  { C with readout := id }

/-- **The decoder of the records of `FT(C)`** (orientation `false`): the decoded record of a
`Z` measurement from the X picture, of an `X` measurement from the Z picture. -/
def decFT (C : Circuit Out) (r : Site C.prog → Bool) : C.L → Bool := fun l =>
  if C.basis l then (track C.prog (fun l => !C.basis l) true r).reg l
  else (track C.prog C.basis false r).reg l

theorem readout_ftC (C : Circuit Out) (r : Site C.prog → Bool) :
    (ftC false C).readout r = C.readout (decFT C r) := rfl

variable {N : ℕ}

/-- **The decoder of one level of the line tower**: the decoder of `FT(C)` on the records of
the main locations of the line conversion. -/
noncomputable def decStep (C : Circuit Out) (e : C.Q ≃ Fin N)
    (r : (lineConv (ftC false C) (e26 e)).L → Bool) : C.L → Bool :=
  decFT C fun s => r (main (ftC false C) (LineBitTower.linePath (e26 e)) s)

theorem readout_step (C : Circuit Out) (e : C.Q ≃ Fin N)
    (r : (lineConv (ftC false C) (e26 e)).L → Bool) :
    (lineConv (ftC false C) (e26 e)).readout r = C.readout (decStep C e r) := rfl

/-- **The decoder of the records of the level `m`** of the line tower to records of the
logical circuit: the composite of the decoders of the levels. -/
noncomputable def decLine (X : LinePlaced Out) :
    (m : ℕ) → ((lineTower X m).C.L → Bool) → X.C.L → Bool
  | 0 => fun r => r
  | m + 1 => fun r => decLine X m (decStep (lineTower X m).C (lineTower X m).e r)

/-- The readout of the level `m` is the readout of the logical circuit after the decoder. -/
theorem readout_lineTower (X : LinePlaced Out) :
    ∀ (m : ℕ) (r : (lineTower X m).C.L → Bool),
      (lineTower X m).C.readout r = X.C.readout (decLine X m r)
  | 0, _ => rfl
  | m + 1, _ => readout_lineTower X m _

end Decoder

/-! ### Bare flips -/

section Bare

variable {Out : Type}

/-- **A record flip of `FT(C)` of bare shape over the flip `τ` of the records of `C`**: no
record of an EC gadget is flipped, and in the gadget of a location `l` the flip moves every
line parity of the direction of the basis of `l` by `τ l` (for a `Z` measurement the flips of a
column, for an `X` measurement those of a row, if `τ l` holds). These are the record flips of
the bare logical operators of the Bacon–Shor code, which commute with every gauge check. -/
def BareFlip (C : Circuit Out) (δ : Site C.prog → Bool) (τ : C.L → Bool) : Prop :=
  (∀ k e, δ (es C.prog k e) = false) ∧
    ∀ l, lp (C.basis l) (fun p => δ (gs C.prog l p)) = fun _ => τ l

-- SKEL unit=g15.lr_record size=M route=fold over C.prog: est unchanged, reg by maj5 of w + 1
/-- **The decoder of `FT(C)` is equivariant under bare flips**: a record flip of bare shape
over `τ`, with `τ` supported on the measurements of `C`, shifts the decoded record by `τ`. -/
theorem decFT_add (C : Circuit Out) {δ : Site C.prog → Bool} {τ : C.L → Bool}
    (h : BareFlip C δ τ) (hτ : ∀ x ∈ C.prog, (∀ q, x.2 ≠ .meas q) → τ x.1 = false)
    (r : Site C.prog → Bool) : decFT C (r + δ) = decFT C r + τ := by
  sorry

end Bare

/-! ### Lemma 14.5 on the decoded records -/

section Push

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}

set_option maxRecDepth 4000 in -- the parents of the refinement unfold through `refineW`
/-- The bad locations of one level of the line tower do not depend on the readout. -/
theorem bad_recC (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (Φ : Finset (lineConv (ftC false C) (e26 e)).L) :
    (lineLevelReduction (recC C) e hNN).bad Φ = (lineLevelReduction C e hNN).bad Φ := rfl

omit [Fintype Out] [DecidableEq Out] in
/-- The outcome of the line circuit of `FT` of the circuit with its record as outcome is the
decoded record. -/
theorem outcome_recC (C : Circuit Out) (e : C.Q ≃ Fin N)
    (F : (lineConv (ftC false C) (e26 e)).L → Fault)
    (ω : (lineConv (ftC false C) (e26 e)).L → Bool) :
    (lineConv (ftC false (recC C)) (e26 e)).outcome F ω =
      decStep C e ((lineConv (ftC false C) (e26 e)).record F ω) := rfl

-- SKEL unit=g15.lr_record size=M route=lineLevelReduction of recC C; bornLaw_eq_lawOf, bornLaw_toS
/-- **Lemma 14.5 on the records, one level of the line tower.** For a circuit `C` whose qubits
are prepared first and whose `CNOT`s act on neighbours of the line, Pauli faults of the line
circuit of `FT(C)` confined to `Φ` give, after the decoder, the record distribution of `C`
under Pauli faults confined to the bad locations of `Φ`. -/
theorem push_recDist_step (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (Φ : Finset (lineConv (ftC false C) (e26 e)).L)
    (F : (lineConv (ftC false C) (e26 e)).L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ (lineLevelReduction C e hNN).bad Φ → G l = 0) ∧
      ∀ x : C.L → Bool, ∑ ρ, (if decStep C e ρ = x then
        (toS (lineConv (ftC false C) (e26 e))).recDist F ρ else 0) = (toS C).recDist G x := by
  sorry

-- SKEL unit=g15.lr_record size=S route=induction on m as QCoh.push_recDist_of_cbadS_eq_empty
/-- **Lemma 14.5 and Theorem 14.6 on the records of the line tower.** For a logical circuit
whose qubits are prepared first, Pauli faults of the level `m` confined to a fault path whose
level-`0` fault path is empty give, after the decoder, the ideal record distribution of the
logical circuit. -/
theorem push_recDist_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (Φ : Finset (lineTower X m).C.L) (F : (lineTower X m).C.L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadLine X h0 m Φ = ∅ → ∀ r : X.C.L → Bool,
        ∑ ρ, (if decLine X m ρ = r then (toS (lineTower X m).C).recDist F ρ else 0) =
          (toS X.C).recDist 0 r := by
  sorry

end Push

end BS5Line
