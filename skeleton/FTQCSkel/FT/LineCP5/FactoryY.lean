/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Compile
import FTQCLean.FT.Tower.SteaneGadgets
/-!
# One round of distillation of `|Y⟩` as a CSS circuit

Gottesman, Section 13.4. The universal class of the `[[25, 1, 5]]` line tower
(`BS5Tower.UCirc`) has preparations of `|0⟩` and `|+⟩`, `CNOT`s, `Z` and `X` measurements with
bases chosen by classical feed-forward, and no other gate: the phase gate itself consumes a
state `|Y⟩ = S|+⟩`. This file writes one round of distillation in this class, for the two
states it needs:

* **`|Y⟩`, seven to one** (`yProg`): an output qubit `o` in `|+⟩` and seven code qubits are
  prepared in `∑_b |b⟩ |b 1 + v⟩`, `v` in the `[7, 3, 4]` simplex code; every code qubit
  receives the phase gate from one input `|Y⟩` (a `CNOT` into the input and its `Z`
  measurement, exact up to a `Z`); the code qubits are measured in the `X` basis.
* **`|A⟩ = T|+⟩`, fifteen to one** (`BS5Fac.aProg`, in `FactoryA`): the same with the
  `[15, 4, 8]` simplex code and `T†` on every code qubit.

No Pauli correction is applied: the output is `Z^f |Y⟩`, `Z^f |A⟩`, the frame bit `f` a
function of the record of the round and of the frame bits of its inputs (`yFrame`): the
parity of the corrected `X` outcomes, flipped when their syndrome is not zero. This file holds
the definitions common to the two rounds and the round of `|Y⟩`.

## Main statements

* `yblock_spec` (**one round, every branch**): on inputs `w` and `|0⟩`
  elsewhere, every branch leaves a product state: a vector `ν` on the output, `|±⟩` and `|0/1⟩`
  on the measured qubits. If all inputs but those of one code qubit are the magic states with
  the frame bits `f`, then `ν` is a multiple of the magic state with the frame bit of the
  record: one arbitrary input is corrected.
* `card_gen_coset_y`: the weights of the simplex code and of its coset by the all-ones word,
  modulo `4`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (magic state distillation; the 7-qubit code for `|Y⟩`, the 15-qubit code for
`|A⟩`), Section 13.2 (injection and its correction).
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec bf sg)
open BS5Compile (magY pmY dlt)
open MagicRealize (magA)

namespace BS5Fac

/-! ### The codes -/

/-- **The generators of the simplex code** of length `n`: the row `j` at the position `i` is
the binary digit `j` of `i + 1`. -/
def gen {k n : ℕ} (j : Fin k) (i : Fin n) : Bool := (i.val + 1).testBit j.val

/-- The pivots of the simplex code of length `7`: the positions `0, 1, 3`. -/
def pvY : Fin 3 → Fin 7 := ![0, 1, 3]

/-- The pivots of the simplex code of length `15`: the positions `0, 1, 3, 7`. -/
def pvA : Fin 4 → Fin 15 := ![0, 1, 3, 7]

/-- The word `b 1 + ∑_j t_j gen_j` of the coset `b` of the simplex code. -/
def cw {k n : ℕ} (b : Bool) (t : Fin k → Bool) (i : Fin n) : Bool :=
  xor b (decide (Odd #{j : Fin k | t j = true ∧ gen j i = true}))

-- SKEL unit=g15.lf_yblock size=S route=decide over the 16 pairs (b, t)
/-- The words of the `[7, 3, 4]` simplex code have weight `0` modulo `4`, those of its coset by
the all-ones word weight `3` modulo `4`: the transversal phase gate acts on the code as `S†`. -/
theorem card_gen_coset_y (b : Bool) (t : Fin 3 → Bool) :
    #{i : Fin 7 | cw b t i = true} % 4 = if b then 3 else 0 := by
  sorry

/-- **The magic state with a frame bit**: `Z^f |Y⟩` (`kind = false`) or `Z^f |A⟩`
(`kind = true`). -/
noncomputable def magZ (kind f : Bool) (a : F2) : ℂ :=
  sg (bf f * a) * if kind then magA a else magY a

/-- The parity of a word of bits. -/
def par {n : ℕ} (μ : Fin n → Bool) : Bool := decide (Odd #{i | μ i = true})

/-- The syndrome of a word of `X` outcomes is not zero: it is not orthogonal to some generator
of the simplex code. -/
def syn (k : ℕ) {n : ℕ} (μ : Fin n → Bool) : Bool :=
  decide (∃ j : Fin k, par (fun i => gen j i && μ i) = true)

/-- The encoder location of the generator `j` at the code qubit `i`: a `CNOT` from the pivot
of `j`, or a wait. -/
def encOp {Q : Type} {k n : ℕ} (c : Fin n → Q) (hc : Function.Injective c) (pv : Fin k → Fin n)
    (j : Fin k) (i : Fin n) : Op Q :=
  if h : gen j i = true ∧ i ≠ pv j then .cnot (c (pv j)) (c i) fun e => h.2 (hc e).symm
  else .wait (c i)

/-! ### Seven to one, `|Y⟩` -/

/-- The qubits of a `|Y⟩` round: the output (`none`), seven code qubits, seven inputs. -/
abbrev YQ : Type := Option (Fin 7 ⊕ Fin 7)

/-- The code qubit `i`. -/
abbrev YQ.c (i : Fin 7) : YQ := some (.inl i)

/-- The input `i`. -/
abbrev YQ.y (i : Fin 7) : YQ := some (.inr i)

/-- **The locations of a `|Y⟩` round.** -/
inductive YLoc where
  /-- The preparation of the output in `|+⟩`. -/
  | pO
  /-- The preparation of the code qubit `i` (`|+⟩` on the pivots). -/
  | pC (i : Fin 7)
  /-- The encoder: the generator `j` at the code qubit `i`. -/
  | en (j : Fin 3) (i : Fin 7)
  /-- The `CNOT` from the output to the code qubit `i`. -/
  | eO (i : Fin 7)
  /-- The `CNOT` from the code qubit `i` to its input. -/
  | gY (i : Fin 7)
  /-- The `Z` measurement of the input `i`. -/
  | mY (i : Fin 7)
  /-- The `X` measurement of the code qubit `i`. -/
  | mC (i : Fin 7)
  deriving DecidableEq, Fintype

theorem YQ.c_injective : Function.Injective YQ.c := fun _ _ h =>
  Sum.inl_injective (Option.some_injective _ h)

/-- **The program of a `|Y⟩` round.** -/
def yProg : List (YLoc × Op YQ) :=
  [(.pO, .prep none)] ++
  (List.finRange 7).map (fun i => (YLoc.pC i, Op.prep (YQ.c i))) ++
  (List.finRange 3 ×ˢ List.finRange 7).map
    (fun p => (YLoc.en p.1 p.2, encOp YQ.c YQ.c_injective pvY p.1 p.2)) ++
  (List.finRange 7).map (fun i => (YLoc.eO i, Op.cnot none (YQ.c i) (by simp))) ++
  (List.finRange 7).map (fun i => (YLoc.gY i, Op.cnot (YQ.c i) (YQ.y i) (by simp))) ++
  (List.finRange 7).map (fun i => (YLoc.mY i, Op.meas (YQ.y i))) ++
  (List.finRange 7).map (fun i => (YLoc.mC i, Op.meas (YQ.c i)))

/-- **The bases of a `|Y⟩` round**: `|+⟩` on the output and the pivots, `X` measurements of the
code qubits, every `CNOT` from its first qubit. -/
def yBas : YLoc → Bool
  | .pO => true
  | .pC i => decide (∃ j, pvY j = i)
  | .mC _ => true
  | _ => false

/-- **The frame bit of the output of a `|Y⟩` round**, from the frame bits `f` of its inputs and
its record `r`: one plus the parity of the corrected `X` outcomes, flipped when their syndrome
is not zero. -/
def yFrame (f : Fin 7 → Bool) (r : YLoc → Bool) : Bool :=
  let μ : Fin 7 → Bool := fun i => xor (xor (r (.mC i)) (r (.mY i))) (f i)
  !(xor (par μ) (syn 3 μ))

/-- The input of a `|Y⟩` round: the vectors `w` on the inputs, `|0⟩` elsewhere. -/
noncomputable def yIn (w : Fin 7 → F2 → ℂ) (σ : YQ → F2) : ℂ :=
  (∏ i, w i (σ (YQ.y i))) * if σ none = 0 ∧ ∀ i, σ (YQ.c i) = 0 then 1 else 0

/-- The state after a `|Y⟩` round with the record `r`: `ν` on the output, `|±⟩` on the code
qubits and `|0/1⟩` on the inputs. -/
noncomputable def yOut (ν : F2 → ℂ) (r : YLoc → Bool) (σ : YQ → F2) : ℂ :=
  ν (σ none) * (∏ i, pmY (bf (r (.mC i))) (σ (YQ.c i))) * ∏ i, dlt (bf (r (.mY i))) (σ (YQ.y i))

-- SKEL unit=g15.lf_yblock size=L route=layers: prep, CNOT shift, dgZ_pst, X meas; sum on the code
/-- **One round of `|Y⟩` distillation, every branch** (Gottesman, Section 13.4). On the inputs
`w`, every branch `m` leaves the product of a vector `ν` on the output with `|±⟩` on the code
qubits and `|0/1⟩` on the inputs. If all inputs but one are `Z^{f i} |Y⟩`, then `ν` is a
multiple of `Z^f |Y⟩`, `f` the frame bit of the record. -/
theorem yblock_spec (w : Fin 7 → F2 → ℂ) (f : Fin 7 → Bool) (m : YLoc → Bool) :
    ∃ ν : F2 → ℂ, kprod yBas 0 yProg m *ᵥ yIn w = yOut ν (qrec yBas 0 yProg m) ∧
      ((∃ i₀, ∀ i, i ≠ i₀ → w i = magZ false (f i)) →
        ∃ c : ℂ, ν = c • magZ false (yFrame f (qrec yBas 0 yProg m))) := by
  sorry

end BS5Fac
