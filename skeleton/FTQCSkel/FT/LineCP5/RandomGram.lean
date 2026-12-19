/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftStep

/-!
# Lemma 15.7 in Gram form for a general simulation with a record decoder

`FTQCLean.FT.Tower.CoherentCliffordFrames`, `CoherentCliffordGramRecord` and
`CoherentCliffordPush` prove, for the concatenated Steane tower, that the Gram form of two good
fault runs is proportional to the ideal outcome distribution once spacetime stabilizers avoiding
the two fault paths shift the decoded records by the periods of the ideal record distribution.
Nothing in that argument uses the Steane code. This file states it for an arbitrary Clifford
circuit `D` simulating a Clifford circuit `C` through a decoder `dec` of its records and a
family `G` of good fault paths, so that it applies to the `[[25, 1, 5]]` tower on a single line
(Gottesman, Section 15.2.2).

## Main statements

* `QCoh.SimData`: the hypotheses on `(C, D, dec, G)`: the readout of `D` factors through `dec`,
  Pauli faults on a good fault path give the ideal decoded record distribution (Lemma 14.5 on
  the records), and every period of the ideal record distribution is the decoded record shift
  of a spacetime stabilizer of `D` avoiding any two good fault paths.
* `QCoh.SimData.recDist_pos`: the support form on the decoded records.
* `QCoh.SimData.gramQ_dec_eq`: the Gram form on the decoded records (Lemma 15.7 in Gram form).
* `QCoh.SimData.gramQ_readQ_eq`: the Gram form on the outcomes.
* `QCoh.SimData.decodesIdeal`: the operator form `QCoh.DecodesIdeal` of the good part of the
  fault-path expansion, for every bath.
* `QCoh.SimData.statDist_le`: Theorem 15.5 as a statistical distance, from a bound on the bad
  part.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemmas 15.6, 15.7, eq. (15.67)), Lemma 14.5.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

section Sim

variable {Out : Type}

/-- **A simulation with a record decoder and its good fault paths**: `D` simulates `C`, the
records of `D` are decoded by `dec`, and `G` is a family of fault paths of `D` such that

* the readout of `D` is the readout of `C` after the decoder;
* Pauli faults confined to a fault path of `G` give, after the decoder, the ideal record
  distribution of `C` (Lemma 14.5 and Theorem 14.6 on the records);
* for any two fault paths of `G` and every period `t` of the ideal record distribution of `C`,
  a spacetime stabilizer of `D` avoiding both paths shifts the decoded record by `t`
  (Lemma 15.7, the symmetry). -/
structure SimData (C D : STower.Circuit Out) (dec : (D.L → Bool) → C.L → Bool)
    (G : Finset D.L → Prop) : Prop where
  /-- The readout of `D` factors through the decoder. -/
  readout_eq : ∀ r, D.readout r = C.readout (dec r)
  /-- Pauli faults on a good fault path give the ideal decoded record distribution. -/
  push : ∀ Φ, G Φ → ∀ F : D.L → Fault, (∀ l, l ∉ Φ → F l = 0) → ∀ r : C.L → Bool,
    ∑ ρ, (if dec ρ = r then D.recDist F ρ else 0) = C.recDist 0 r
  /-- A spacetime stabilizer avoiding two good fault paths shifts the decoded record by any
  period of the ideal record distribution. -/
  stab : ∀ Φ, G Φ → ∀ Φ', G Φ' → ∀ t, IsPeriod (C.recDist 0) t →
    ∃ V, Stab D (Φ ∪ Φ') V ∧ ∀ r, dec (r + regRec D.prog V.flip) = dec r + t

variable {C D : STower.Circuit Out} {dec : (D.L → Bool) → C.L → Bool} {G : Finset D.L → Prop}

-- SKEL unit=g15.lr_gram size=S route=as QCoh.recDist_pos_of_goodRun, with S.push
/-- **Lemma 14.5 for fault runs, on the decoded records**: a fault run on a good fault path has
no amplitude on the registers whose decoded record has probability zero in the ideal circuit. -/
theorem SimData.recDist_pos (S : SimData C D dec G) {Φ : Finset D.L} (hΦ : G Φ)
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) (p : Cfg D.L D.Q)
    (hp : runC D.prog M p ≠ 0) : 0 < C.recDist 0 (dec (regRec D.prog p.1)) := by
  sorry

-- SKEL unit=g15.lr_gram size=M route=as QCoh.gramPeriodic_of_stab with Stab.act_runC, gramQ_symm
/-- **Lemma 15.7 in translation form**: the Gram form of two fault runs on good fault paths, on
the decoded records, is invariant under the periods of the ideal record distribution. -/
theorem SimData.gramQ_dec_add (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') {t : C.L → Bool} (ht : IsPeriod (C.recDist 0) t) (r : C.L → Bool) :
    gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M) (runC D.prog M')
        (r + t) =
      gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M) (runC D.prog M')
        r := by
  sorry

-- SKEL unit=g15.lr_gram size=M route=as QCoh.recGram_of_periodic: support form, period_of_pos
/-- **Lemma 15.7 in Gram form, on the decoded records**: the Gram form of two fault runs on good
fault paths is proportional to the ideal record distribution of `C`. -/
theorem SimData.gramQ_dec_eq (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ r, gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M)
      (runC D.prog M') r = c * C.recDist 0 r := by
  sorry

variable [DecidableEq Out]

-- SKEL unit=g15.lr_gram size=S route=as QCoh.gramDecodes_of_recGram: gramQ_comp, readout_eq
/-- **Lemma 15.7 in Gram form, on the outcomes**: the Gram form of two fault runs on good fault
paths is proportional to the ideal outcome distribution of `C`. -/
theorem SimData.gramQ_readQ_eq (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ D) (runC D.prog M) (runC D.prog M') o = c * C.bornLaw 0 o := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidablePred G]

-- SKEL unit=g15.lr_gram size=S route=factor_of_gram, pathOp_mem_span_runC, as goodOp_mem_span
/-- **Lemma 15.7 in operator form**: for coherent noise whose ideal parts act on the bath
independently of the outcome, the good part of the fault-path expansion, applied to the initial
state, has an outcome distribution proportional to the ideal one. -/
theorem SimData.decodesIdeal (S : SimData C D dec G) {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (h₀ : H) :
    DecodesIdeal C D ((∑ Φ with G Φ, N.pathOp Φ) (initVec D.L D.Q h₀)) := by
  sorry

-- SKEL unit=g15.lr_gram size=S route=as statDist_tower_le_of_decodesIdeal, with hbad
/-- **Theorem 15.5 as a statistical distance, from a bound on the bad part**: if the fault
paths outside `G` contribute at most `ε` in norm, the outcome distribution of `D` under
isometric coherent noise with outcome-independent ideal bath dynamics, from
`|0⟩ ⊗ |0…0⟩ ⊗ h₀` with `‖h₀‖ = 1`, is within `ε (2 + 3 ε)` of the ideal outcome distribution
of `C`. -/
theorem SimData.statDist_le [Fintype Out] [Nontrivial H] (S : SimData C D dec G) {q : ℝ}
    (N : QNoise D H q) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {ε : ℝ} (hbad : ‖∑ Φ with ¬ G Φ, N.pathOp Φ‖ ≤ ε) :
    statDist (outDistQ (readQ D) (N.evolution (initVec D.L D.Q h₀))) (C.bornLaw 0) ≤
      ε * (2 + 3 * ε) := by
  sorry

end Sim

end QCoh
