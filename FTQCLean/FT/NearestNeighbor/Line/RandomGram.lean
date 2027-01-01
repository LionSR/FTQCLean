/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.LiftStep

/-!
# Lemma 15.7 in Gram form for a general simulation with a record decoder

`FTQCLean.FT.Tower.Coherent.Clifford.Frames`, `CoherentCliffordGramRecord` and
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

/-- **Lemma 14.5 for fault runs, on the decoded records**: a fault run on a good fault path has
no amplitude on the registers whose decoded record has probability zero in the ideal circuit. -/
theorem SimData.recDist_pos (S : SimData C D dec G) {Φ : Finset D.L} (hΦ : G Φ)
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) (p : Cfg D.L D.Q)
    (hp : runC D.prog M p ≠ 0) : 0 < C.recDist 0 (dec (regRec D.prog p.1)) := by
  obtain ⟨F, hF, h⟩ := exists_recDist_pos_of_runC_ne_zero D hM hp
  rw [← S.push Φ hΦ F hF]
  refine lt_of_lt_of_le h (le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun ρ =>
    if dec ρ = dec (regRec D.prog p.1) then D.recDist F ρ else 0) (fun ρ _ => ?_)
    (mem_univ _)))
  split_ifs
  · exact D.recDist_nonneg F ρ
  · exact le_rfl

/-- **Lemma 15.7 in translation form**: the Gram form of two fault runs on good fault paths, on
the decoded records, is invariant under the periods of the ideal record distribution. -/
theorem SimData.gramQ_dec_add (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') {t : C.L → Bool} (ht : IsPeriod (C.recDist 0) t) (r : C.L → Bool) :
    gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M) (runC D.prog M')
        (r + t) =
      gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M) (runC D.prog M')
        r := by
  obtain ⟨V, hV, hdec⟩ := S.stab Φ hΦ Φ' hΦ' t ht
  have e1 := hV.act_runC subset_union_left hM
  have e2 := hV.act_runC subset_union_right hM'
  rw [PFrame.act_eq_mono] at e1 e2
  have hσ : ∀ p : Cfg D.L D.Q,
      dec (regRec D.prog (V.shiftE p).1) = dec (regRec D.prog p.1) + t := by
    rintro ⟨s, x⟩
    change dec (regRec D.prog (s + V.flip)) = _
    rw [regRec_add, hdec]
  have h := gramQ_symm (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) V.shiftE V.mono
    (PFrame.star_mul_self_mono hV.cph_unit) t hσ (runC D.prog M) (runC D.prog M') r
  rw [e1, e2] at h
  exact h.symm

/-- **Lemma 15.7 in Gram form, on the decoded records**: the Gram form of two fault runs on good
fault paths is proportional to the ideal record distribution of `C`. -/
theorem SimData.gramQ_dec_eq (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ r, gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M)
      (runC D.prog M') r = c * C.recDist 0 r := by
  refine exists_eq_mul_of_period (C.recDist_nonneg 0) (C.sum_recDist 0) (fhatSign_recDist C 0)
    _ (fun r hr => sum_eq_zero fun p hp => ?_) fun t ht r => S.gramQ_dec_add hΦ hΦ' hM hM' ht r
  by_cases h0 : runC D.prog M p = 0
  · rw [h0, star_zero, zero_mul]
  · have h := S.recDist_pos hΦ hM p h0
    have hpr : dec (regRec D.prog p.1) = r := (mem_filter.mp hp).2
    rw [hpr, hr] at h
    exact absurd h (lt_irrefl _)

variable [DecidableEq Out]

/-- **Lemma 15.7 in Gram form, on the outcomes**: the Gram form of two fault runs on good fault
paths is proportional to the ideal outcome distribution of `C`. -/
theorem SimData.gramQ_readQ_eq (S : SimData C D dec G) {Φ Φ' : Finset D.L} (hΦ : G Φ)
    (hΦ' : G Φ') {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ D) (runC D.prog M) (runC D.prog M') o = c * C.bornLaw 0 o := by
  obtain ⟨c, hc⟩ := S.gramQ_dec_eq hΦ hΦ' hM hM'
  refine ⟨c, fun o => ?_⟩
  have e : readQ D = C.readout ∘ fun p : Cfg D.L D.Q => dec (regRec D.prog p.1) :=
    funext fun p => S.readout_eq _
  rw [e, gramQ_comp, STower.Circuit.bornLaw, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [hc]
  · simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidablePred G]

/-- **Lemma 15.7 in operator form**: for coherent noise whose ideal parts act on the bath
independently of the outcome, the good part of the fault-path expansion, applied to the initial
state, has an outcome distribution proportional to the ideal one. -/
theorem SimData.decodesIdeal (S : SimData C D dec G) {q : ℝ} (N : QNoise D H q)
    (hB : N.BathIndep) (h₀ : H) :
    DecodesIdeal C D ((∑ Φ with G Φ, N.pathOp Φ) (initVec D.L D.Q h₀)) := by
  refine factor_of_gram (S := {ξ | ∃ Φ, G Φ ∧ ∃ M ∈ Frames D Φ, ξ = runC D.prog M}) _ ?_ ?_
  · rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩
    exact S.gramQ_readQ_eq hΦ hΦ' hM hM'
  · rw [FunLike.coe_sum, Finset.sum_apply, initVec_eq_tensV]
    refine Submodule.sum_mem _ fun Φ hΦ =>
      Submodule.span_mono ?_ (pathOp_mem_runSpan N hB Φ cfg0 h₀)
    rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩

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
  obtain ⟨κ, hκ⟩ := S.decodesIdeal N hB h₀
  have hev : N.evolution (initVec D.L D.Q h₀) =
      (∑ Φ with G Φ, N.pathOp Φ) (initVec D.L D.Q h₀) +
        (∑ Φ with ¬ G Φ, N.pathOp Φ) (initVec D.L D.Q h₀) := by
    rw [← _root_.add_apply, sum_filter_add_sum_filter_not,
      N.sum_pathOp_and_isLocallyBounded.1]
  have hn : ‖N.evolution (initVec D.L D.Q h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [hev] at hn ⊢
  have hb : ‖(∑ Φ with ¬ G Φ, N.pathOp Φ) (initVec D.L D.Q h₀)‖ ≤ ε := by
    refine ((∑ Φ with ¬ G Φ, N.pathOp Φ).le_opNorm _).trans ?_
    rw [norm_initVec, hn₀, mul_one]
    exact hbad
  exact statDist_outDistQ_le_of_factor _ hn hb (C.isProbDist_bornLaw 0) hκ

end Sim

end QCoh
