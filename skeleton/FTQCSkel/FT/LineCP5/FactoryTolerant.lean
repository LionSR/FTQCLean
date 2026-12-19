/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryWord
import FTQCSkel.FT.LineCP5.FactoryRate
import FTQCSkel.FT.LineCP5.FactoryInput
import FTQCSkel.FT.LineCP5.MagicAmplitude
/-!
# The distillation factories on the line tolerate the faults of the raw states

Gottesman, Section 13.4 with Section 15.2.2 (the paragraph on magic states on the line). The
circuit of a Clifford and `T` word with `r` rounds of distillation in front of every magic
slot is laid out on a line and every qubit first waits; the raw magic states are the qubits of
the outermost rounds, which the line tower encodes with unprotected encoders. A fault of an
encoder is a Pauli operator on the first wait of the qubit. This file shows that the circuit
tolerates these faults: the fault paths that touch no other location and leave at most one bad
input in every round give only outcomes of the ideal word, and the other paths have a small
amplitude.

## Main definitions

* `BS5Fac.facF`, `BS5Fac.facU`: the word with `r` rounds of distillation, as a circuit with
  slots and as a universal circuit.
* `BS5Fac.lineU`: the same on a line, every qubit first waiting.
* `BS5Fac.hitS`: the raw inputs whose first wait is on a fault path.

## Main statements

* `BS5Fac.bornLaw_lineU`: the ideal outcome distribution is that of the word.
* `BS5Fac.faultLaw_lineU`: Pauli faults on the first waits that leave no bad slot of the
  consumer do not change the outcome distribution.
* `BS5Fac.isTolerant_lineU`: the circuit is tolerant, with the amplitude
  `(1 + facRate r ω) ^ #slots * (1 + c) ^ #locations - 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2.
-/

open Finset Matrix
open CSSTower (Op Fault pmat sg toF bf)
open CSSInput (recDistI rebase)
open BS5Compile (CTGate word)
open BS5Tower (UCirc)
open BS5Inj (MagicU regRate)

set_option synthInstance.maxSize 1024

universe u

namespace BS5Fac

/-! ### Circuits with slots on arbitrary slot vectors -/

namespace FCirc

variable {Out : Type}

/-- **The law of the universal circuit of a circuit with slots on any slot vectors**: on the
pure input with the slot vectors `w`, the outcome distribution of `F.toU hF` is `F.lawOn` with
the frame bits `false`. -/
theorem sum_recDistI_toU [DecidableEq Out] (F : FCirc Out) (hF : F.WF) (w : F.S → F2 → ℂ)
    (x : Out) :
    ∑ κ, (if (F.toU hF).C.readout κ = x then
      recDistI (rebase (F.toU hF).C ((F.toU hF).bas κ))
        (vecMulVec (F.inVec w) (star (F.inVec w))) 0 κ else 0) =
      F.lawOn (fun _ => false) w x := by
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  exact BS5Compile.recDistI_pure (rebase (F.toU hF).C ((F.toU hF).bas κ)) (F.inVec w) κ

/-- **The ideal law of the universal circuit of a circuit with slots** is `lawOn` on the exact
magic states with the frame bits `false`. -/
theorem bornLaw_toU [DecidableEq Out] (F : FCirc Out) (hF : F.WF) (x : Out) :
    (F.toU hF).bornLaw x = F.lawOn (fun _ => false) F.w0 x :=
  F.sum_recDistI_toU hF F.w0 x

/-- Without bad raw inputs there is no bad slot of the consumer. -/
theorem badR_empty : ∀ (r : ℕ) (F : FCirc Out), badR r F ∅ = ∅
  | 0, _ => rfl
  | r + 1, F => by
    change BS5Tower.cellBad F.cells (fun _ => 1)
      (badR r F.distill (∅ : Finset (rounds r F.distill).S)) = ∅
    rw [badR_empty r F.distill]
    ext s
    simp [BS5Tower.cellBad]

/-- The input with exact magic states has norm one. -/
theorem sum_norm_inVec_w0_sq (F : FCirc Out) : ∑ σ, ‖F.inVec F.w0 σ‖ ^ 2 = 1 := by
  rw [sum_norm_inVec_sq]
  refine prod_eq_one fun s _ => ?_
  simp only [w0, magZ, bf, Bool.false_eq_true, ↓reduceIte, zero_mul, CSSTower.sg_zero, one_mul]
  split_ifs
  · exact MagicRealize.sum_norm_magA_sq
  · exact BS5Compile.sum_norm_magY_sq

end FCirc

/-- **The layout on the line keeps the law of the records on every input**: the outcome
distribution of `A.loc e` on the input `ρ` is that of `A` on `ρ`. -/
theorem sum_recDistI_loc {Out : Type} [DecidableEq Out] (A : UCirc Out) {N : ℕ}
    (e : A.C.Q ≃ Fin N) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (x : Out) :
    ∑ r', (if (A.loc e).C.readout r' = x then
      recDistI (rebase (A.loc e).C ((A.loc e).bas r')) ρ 0 r' else 0) =
    ∑ κ, if A.C.readout κ = x then recDistI (rebase A.C (A.bas κ)) ρ 0 κ else 0 := by
  set path := LineBitTower.linePath e
  have hpath : CSSLine.PathOK path A.C.prog := CSSLine.pathOK_linePath e _
  have e1 : ∀ r' : (A.loc e).C.L → Bool,
      (if (A.loc e).C.readout r' = x then
        recDistI (rebase (A.loc e).C ((A.loc e).bas r')) ρ 0 r' else 0) =
      ∑ κ : A.C.L → Bool, if (fun l => r' (CSSLine.main A.C path l)) = κ then
        (if A.C.readout κ = x then
          recDistI (BS5Tower.convR (rebase A.C (A.bas κ)) path) ρ 0 r' else 0) else 0 := by
    intro r'
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with hx
  · rw [← BS5Tower.convR_record_law (rebase A.C (A.bas κ)) hpath ρ κ]
    exact Finset.sum_congr rfl fun r' _ => rfl
  · simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **The word with `r` rounds of distillation in front of every magic slot.** -/
noncomputable def facF (g : Fin k → CTGate ι) (r : ℕ) : FCirc (ι → F2) :=
  FCirc.rounds r (wordF g)

/-- The same as a universal circuit, on exact raw magic states. -/
noncomputable def facU (g : Fin k → CTGate ι) (r : ℕ) : UCirc (ι → F2) :=
  (facF g r).toU (FCirc.WF.rounds r (wf_wordF g))

/-- **The word with its factories on a line**, every qubit first waiting: the circuit whose
`[[25, 1, 5]]` line tower prepares the raw magic states on the line. -/
noncomputable def lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    UCirc (ι → F2) :=
  ((facU g r).loc e).withWaits

/-- The input of the circuit: exact raw magic states and `|0⟩` elsewhere. -/
noncomputable def linePsi (g : Fin k → CTGate ι) (r : ℕ) : ((facF g r).Q → F2) → ℂ :=
  (facF g r).inVec (facF g r).w0

/-- The input of the circuit on the line is pure. -/
theorem lineU_rho (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    (lineU g r e).ρ = vecMulVec (linePsi g r) (star (linePsi g r)) :=
  rfl

/-- The circuit on the line acts on neighbours of the line. -/
theorem lineNN_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N) :
    CSSLine.LineNN e (lineU g r e).C.prog :=
  lineNN_withWaits ((facU g r).loc e) e (CSSLine.isNN_lineConv (facU g r).C e)

open Classical in
/-- **The raw inputs hit by a fault path**: the slots of the outermost rounds whose first wait
is on the path. -/
noncomputable def hitS (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) : Finset (facF g r).S :=
  univ.filter fun s => (Sum.inr ((facF g r).sq s) : (lineU g r e).C.L) ∈ Ω

/-- **The ideal circuit computes the word**: the outcome `y` has the probability
`|⟨y| g_k ⋯ g_1 |0…0⟩|²`. -/
theorem bornLaw_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (y : ι → F2) : (lineU g r e).bornLaw y = ‖word g ket0 y‖ ^ 2 := by
  have hT : (facF g r).lawOn (fun _ => false) (facF g r).w0 y =
      ‖word g ket0 y‖ ^ 2 * ∑ σ, ‖(facF g r).inVec (facF g r).w0 σ‖ ^ 2 :=
    FCirc.Tol.rounds r (tol_wordF g) ∅ (FCirc.badR_empty r _) (fun _ => false) _
      (fun _ _ => rfl) y
  calc (lineU g r e).bornLaw y = ((facU g r).loc e).bornLaw y :=
        congrFun (BS5Inj.bornLaw_withWaits _) y
    _ = (facU g r).bornLaw y := congrFun (UCirc.loc_bornLaw (facU g r) e) y
    _ = (facF g r).lawOn (fun _ => false) (facF g r).w0 y := FCirc.bornLaw_toU _ _ y
    _ = _ := by rw [hT, FCirc.sum_norm_inVec_w0_sq, mul_one]

-- SKEL unit=g15.lf_tol size=L route=faultLaw_withWaits; Pauli on slots into w, others harmless
/-- **Faults of the encoders that the factories correct** (Gottesman, Section 13.4): Pauli
faults confined to a path of first waits that leaves no bad slot of the consumer, every round
having at most one bad input, do not change the outcome distribution. -/
theorem faultLaw_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    (Ω : Finset (lineU g r e).C.L) (h1 : ∀ l, (Sum.inl l : (lineU g r e).C.L) ∉ Ω)
    (h2 : FCirc.badR r (wordF g) (hitS g r e Ω) = ∅) (G : (lineU g r e).C.L → Fault)
    (hG : ∀ l, l ∉ Ω → G l = 0) : (lineU g r e).faultLaw G = (lineU g r e).bornLaw := by
  sorry

-- SKEL unit=g15.lf_tol size=L route=isTolerant_of_bad on slots ⊕ locations; isLocallyBounded_sumBad
/-- **The factories on the line are tolerant** (Gottesman, Section 13.4 with eq. (15.67)): for
the amplitude `ω` on the first waits and `c` on the other locations, the fault paths that the
`r` rounds of distillation do not correct have total amplitude at most
`(1 + facRate r ω) ^ s * (1 + c) ^ n - 1`, where `s` is the number of magic slots of the word
and `n` the number of other locations. -/
theorem isTolerant_lineU (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ} (e : (facF g r).Q ≃ Fin N)
    {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    (lineU g r e).IsTolerant.{u}
      (regRate ((MagicU.waits ((facU g r).loc e)).R.image (MagicU.waits ((facU g r).loc e)).wl)
        c ω)
      ((1 + facRate r ω) ^ Fintype.card (wordF g).S *
        (1 + c) ^ Fintype.card ((facU g r).loc e).C.L - 1) := by
  sorry

end BS5Fac
