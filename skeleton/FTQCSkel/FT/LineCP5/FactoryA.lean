/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryY
/-!
# One round of distillation of `|A⟩` as a CSS circuit with feed-forward

Gottesman, Section 13.4. The round of `|A⟩ = T|+⟩`, fifteen to one, in the universal class of
the `[[25, 1, 5]]` line tower (`BS5Tower.UCirc`): an output qubit in `|+⟩` and fifteen code
qubits are prepared in `∑_b |b⟩ |b 1 + v⟩`, `v` in the `[15, 4, 8]` simplex code; every code
qubit receives `T†` from one input `|A⟩` (injection) and one input `|Y⟩`, whose measurement is
in the `Z` basis (the correction `S`, since `S T = Z T†`) when the injection applied `T` and in
the `X` basis (no correction) when it applied `T†`: **the feed-forward** (`aBas`); the code
qubits are measured in the `X` basis. The output is `Z^f |A⟩`, the frame bit `f` a function of
the record and of the frame bits of the inputs (`aFrame`).

## Main statements

* `ablock_spec` (**one round, every branch**): every branch leaves a product state; if the
  inputs of all code qubits but one are the magic states with the frame bits told, the output
  is a multiple of `Z^f |A⟩`.
* `card_gen_coset_a`: the weights of the simplex code and of its coset by the all-ones word,
  modulo `8`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (the 15-qubit code for `|A⟩`), Section 13.2 (injection and its correction).
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec bf sg)
open BS5Compile (magY pmY dlt)
open MagicRealize (magA)

namespace BS5Fac

-- SKEL unit=g15.lf_ablock size=S route=decide over the 32 pairs (b, t)
/-- The words of the `[15, 4, 8]` simplex code have weight `0` modulo `8`, those of its coset by
the all-ones word weight `7` modulo `8`: the transversal `T†` acts on the code as `T`. -/
theorem card_gen_coset_a (b : Bool) (t : Fin 4 → Bool) :
    #{i : Fin 15 | cw b t i = true} % 8 = if b then 7 else 0 := by
  sorry

/-! ### Fifteen to one, `|A⟩` -/

/-- The qubits of an `|A⟩` round: the output (`none`), fifteen code qubits, fifteen inputs
`|A⟩`, fifteen inputs `|Y⟩`. -/
abbrev AQ : Type := Option (Fin 15 ⊕ Fin 15 ⊕ Fin 15)

/-- The code qubit `i`. -/
abbrev AQ.c (i : Fin 15) : AQ := some (.inl i)

/-- The input `|A⟩` of the code qubit `i`. -/
abbrev AQ.a (i : Fin 15) : AQ := some (.inr (.inl i))

/-- The input `|Y⟩` of the code qubit `i`. -/
abbrev AQ.y (i : Fin 15) : AQ := some (.inr (.inr i))

/-- **The locations of an `|A⟩` round.** -/
inductive ALoc where
  /-- The preparation of the output in `|+⟩`. -/
  | pO
  /-- The preparation of the code qubit `i` (`|+⟩` on the pivots). -/
  | pC (i : Fin 15)
  /-- The encoder: the generator `j` at the code qubit `i`. -/
  | en (j : Fin 4) (i : Fin 15)
  /-- The `CNOT` from the output to the code qubit `i`. -/
  | eO (i : Fin 15)
  /-- The `CNOT` from the code qubit `i` to its input `|A⟩`. -/
  | gA (i : Fin 15)
  /-- The `CNOT` from the code qubit `i` to its input `|Y⟩`. -/
  | gY (i : Fin 15)
  /-- The `Z` measurement of the input `|A⟩` of `i`. -/
  | mA (i : Fin 15)
  /-- The measurement of the input `|Y⟩` of `i`, in the basis chosen on `mA i`. -/
  | mY (i : Fin 15)
  /-- The `X` measurement of the code qubit `i`. -/
  | mC (i : Fin 15)
  deriving DecidableEq, Fintype

theorem AQ.c_injective : Function.Injective AQ.c := fun _ _ h =>
  Sum.inl_injective (Option.some_injective _ h)

/-- **The program of an `|A⟩` round.** -/
def aProg : List (ALoc × Op AQ) :=
  [(.pO, .prep none)] ++
  (List.finRange 15).map (fun i => (ALoc.pC i, Op.prep (AQ.c i))) ++
  (List.finRange 4 ×ˢ List.finRange 15).map
    (fun p => (ALoc.en p.1 p.2, encOp AQ.c AQ.c_injective pvA p.1 p.2)) ++
  (List.finRange 15).map (fun i => (ALoc.eO i, Op.cnot none (AQ.c i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.gA i, Op.cnot (AQ.c i) (AQ.a i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.gY i, Op.cnot (AQ.c i) (AQ.y i) (by simp))) ++
  (List.finRange 15).map (fun i => (ALoc.mA i, Op.meas (AQ.a i))) ++
  (List.finRange 15).map (fun i => (ALoc.mY i, Op.meas (AQ.y i))) ++
  (List.finRange 15).map (fun i => (ALoc.mC i, Op.meas (AQ.c i)))

/-- **The bases of an `|A⟩` round on the record `r`**: the input `|Y⟩` of `i` is measured in
the `X` basis (no correction) exactly when the injection of `i` gave the outcome `1` (it
applied `T†`), in the `Z` basis (the correction `S`, since `S T = Z T†`) otherwise. -/
def aBas (r : ALoc → Bool) : ALoc → Bool
  | .pO => true
  | .pC i => decide (∃ j, pvA j = i)
  | .mY i => r (.mA i)
  | .mC _ => true
  | _ => false

/-- The stage of a location of an `|A⟩` round: the measurements of the inputs `|Y⟩` and of the
code qubits come after the injections. -/
def aStage : ALoc → ℕ
  | .mY _ => 1
  | .mC _ => 1
  | _ => 0

/-- **The frame bit of the output of an `|A⟩` round**, from the frame bits `fa`, `fy` of its
inputs and its record `r`: the parity of the corrected `X` outcomes, flipped when their
syndrome is not zero. The `X` outcome of `i` is corrected by the outcome of its input `|Y⟩`,
by the frame bit of its input `|A⟩` and, when the correction `S` was applied, by one plus the
frame bit of its input `|Y⟩`. -/
def aFrame (fa fy : Fin 15 → Bool) (r : ALoc → Bool) : Bool :=
  let μ : Fin 15 → Bool := fun i =>
    xor (xor (xor (r (.mC i)) (r (.mY i))) (fa i)) (!r (.mA i) && !fy i)
  xor (par μ) (syn 4 μ)

/-- The input of an `|A⟩` round: the vectors `wa`, `wy` on the inputs, `|0⟩` elsewhere. -/
noncomputable def aIn (wa wy : Fin 15 → F2 → ℂ) (σ : AQ → F2) : ℂ :=
  (∏ i, wa i (σ (AQ.a i))) * (∏ i, wy i (σ (AQ.y i))) *
    if σ none = 0 ∧ ∀ i, σ (AQ.c i) = 0 then 1 else 0

/-- The state after an `|A⟩` round with the record `r`: `ν` on the output, `|±⟩` on the code
qubits, `|0/1⟩` on the inputs `|A⟩`, and `|0/1⟩` or `|±⟩` on the inputs `|Y⟩`. -/
noncomputable def aOut (ν : F2 → ℂ) (r : ALoc → Bool) (σ : AQ → F2) : ℂ :=
  ν (σ none) * (∏ i, pmY (bf (r (.mC i))) (σ (AQ.c i))) *
    (∏ i, dlt (bf (r (.mA i))) (σ (AQ.a i))) *
    ∏ i, (if r (.mA i) then pmY (bf (r (.mY i))) (σ (AQ.y i))
      else dlt (bf (r (.mY i))) (σ (AQ.y i)))

-- SKEL unit=g15.lf_ablock size=L route=as yblock_spec; the gadgets of i are diagonal on c i
/-- **One round of `|A⟩` distillation, every branch** (Gottesman, Section 13.4). On the inputs
`wa`, `wy`, with the bases chosen on the record, every branch `m` leaves the product of a
vector `ν` on the output with the states of the measured qubits. If the inputs of all code
qubits but one are `Z^{fa i} |A⟩` and `Z^{fy i} |Y⟩`, then `ν` is a multiple of `Z^f |A⟩`, `f`
the frame bit of the record. -/
theorem ablock_spec (wa wy : Fin 15 → F2 → ℂ) (fa fy : Fin 15 → Bool) (m : ALoc → Bool) :
    ∃ ν : F2 → ℂ,
      kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ aIn wa wy =
        aOut ν (qrec (fun _ => false) 0 aProg m) ∧
      ((∃ i₀, ∀ i, i ≠ i₀ → wa i = magZ true (fa i) ∧ wy i = magZ false (fy i)) →
        ∃ c : ℂ, ν = c • magZ true (aFrame fa fy (qrec (fun _ => false) 0 aProg m))) := by
  sorry

end BS5Fac
