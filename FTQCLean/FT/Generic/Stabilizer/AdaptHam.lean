/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptStep
import FTQCLean.FT.Generic.Scheduling.RelistSched

/-!
# One step of an adaptive word under Hamiltonian noise

Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Section 15.8.3. The program of an
adaptive word with its intermediate measurements and classical feed-forward is simulated by `L + 1`
levels of a stabilizer code, with a wait location on every idle register. At the step `i` of the
consumer, the law of the measurement outcomes up to the step `i + 1`, decoded from the records of
the simulation, is close to the law of the outcomes before `i` times the Born weight of the step:
`StabKit.sum_abs_step_adapt`. The bound `8 e + 3 e ^ 2` has `e` the total amplitude of the bad
fault paths at the rates of the simulation (`StabKit.ampLE_adaptGood`).

## Main definitions

* `StabKit.adaptErr`: the amplitude of the bad fault paths at given rates.

## Main statements

* `StabKit.sum_abs_step_adapt`: **one step of an adaptive word under Hamiltonian noise.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 15.2, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw QCoh CoherentTower HamNoise

namespace StabKit

open SteaneKit

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

variable (g σ) in
/-- **The amplitude of the bad fault paths** of the program of an adaptive word on registers, at
the rate `q` of the ordinary locations and `ω` of the preparations of the magic state:
`(1 + q) ^ N (1 + malCost r ω) ^ K - 1`, with `N` locations and `K` injections. -/
noncomputable def adaptErr {N : ℕ} (r L : ℕ) (j₀ : Lam N L) (q ω : ℝ) : ℝ :=
  (1 + q) ^ ((adaptStretch g rd σ r L j₀).n + 2) *
    (1 + QHam.malCost r ω) ^ Fintype.card (CDist.TIdx (sh g)) - 1

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **One step of an adaptive word under Hamiltonian noise** (Gottesman, Theorem 15.5 with
Definitions 10.1 and 15.2 and Section 15.8.3). Let the program of an adaptive word, with its
intermediate measurements and classical feed-forward, run on registers of the level `L + 1` of a
stabilizer code with a wait location on every idle register, and let it be simulated by `L + 1`
levels in the time steps `τ₀`, the time `c` separating the simulation of the program before the step
`i` of the consumer from the rest. Let the fault-path operators of the simulation with coupling
terms of norm at most `η` and at most `m` of them at each location have the rate `q` at the
ordinary locations of the program and `ω` at the preparations of the magic state (Lemma 15.7). For
every Hamiltonian model of the simulation in these time steps with such coupling terms, the law of
the outcomes of the consumer up to `i + 1`, decoded from the records of the simulation, is within
`8 e + 3 e ^ 2` of the law of the outcomes before `i` times the Born weight `adaptW` of the step,
from every initial state of the physical systems and the bath, `e = StabKit.adaptErr`.

The hypotheses on the circuit of the word are those of `StabKit.pure_adaptStretch` and
`StabKit.eq_zero_of_mem_cutSpan_adaptE`. -/
theorem sum_abs_step_adapt (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam S.numLogical L) (i : ℕ)
    (hP : Plain (awCirc g rd r))
    (hfin : ∀ r', (amag g rd).ι r' ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r)
      (awLabTime g rd σ r) i → ∀ l, awLabTime g rd σ r (.inl (r', l)) < i)
    (hfresh : (accirc g rd).C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .prep q → ∀ r', (amag g rd).ι r' ≠ q)
    (hused : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .meas q →
      q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r)
        (awLabTime g rd σ r (.inr x.1)))
    {η : ℝ} {m : ℕ} {q ω : ℝ} (hq0 : 0 ≤ q) (hω0 : 0 ≤ ω)
    (hρ : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2)) →
        E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF (towK hk t True) (towInj S.numLogical True) t
          (L + 1) (adaptStretch g rd σ r L j₀) Φ = Ω, Wt Φ) fun j =>
            if towInj S.numLogical True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
            then ω else q)
    {τ₀ : Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2) → ℕ}
    (hτ₀ : (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsSched id τ₀)
    {c : ℕ} (hc1 : 1 ≤ c)
    (hcut : ∀ x, x.val < cutSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
      (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) ↔ τ₀ x < c)
    {π : Equiv.Perm (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2))}
    (hπ : Monotone (τ₀ ∘ π))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {nH : ℕ}
    {b : ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relist π).Rec}
    {M : HamModel (kitData ((levSeq (towK hk t True) (L + 1)
      (adaptStretch g rd σ r L j₀)).circ.relist π) b) H nH}
    (hM : M.IsStepwise) (htime : ∀ j, M.time j = τ₀ (π j))
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ j, NonMarkovianModel.locCount M.cloc M.steps (some j) ≤ m)
    {h₀ : StateSp ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).B →
      TowLb S.numLogical 0) H}
    (h1 : ‖h₀‖ = 1) :
    ∑ r', |outDistQ (fun p => adaptCls g rd σ r L j₀ (i + 1)
          (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
            ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π
              p.1)))
          (M.evolution (blankI b H h₀)) r' -
        adaptW g rd σ r i (adaptTr g rd σ r i r') r' *
          outDistQ (fun p => adaptCls g rd σ r L j₀ i
            (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
              ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π
                p.1)))
            (M.evolution (blankI b H h₀)) (adaptTr g rd σ r i r')| ≤
      8 * adaptErr g rd σ r L j₀ q ω + 3 * adaptErr g rd σ r L j₀ q ω ^ 2 :=
  sum_abs_step_levSeq_sched (towK_isFTF hk hd True)
    (fun m σ _ => succ_le_ng_towK hk t True m σ)
    (towK_idle hk t True) (adaptCut_le rd r L j₀ _) (firstIn_adaptStretch_zero rd r L j₀)
    (firstIn_adaptStretch rd r L j₀ (2 * i + 2))
    hρ (ampLE_adaptGood.{w} rd r L j₀ hq0 hω0)
    (cls := adaptCls g rd σ r L j₀ i) (cls' := adaptCls g rd σ r L j₀ (i + 1))
    (tr := adaptTr g rd σ r i) (adaptCls_eq_adaptTr rd r L j₀ i)
    (fun _ _ h => adaptCls_congr rd r L j₀ i h)
    (E := adaptE g rd σ r L j₀ i) (sum_adaptE rd r L j₀ i) (adaptE_conjTranspose_mul rd r L j₀ i)
    (κ := adaptW g rd σ r i) (adaptW_nonneg rd r i) (sum_adaptW_le rd r i)
    (fun _ hΩ v r' _ hξ y hv hr' =>
      eq_zero_of_mem_cutSpan_adaptE rd hσ r L j₀ i hused hΩ v r' hξ y hv hr')
    (pure_adaptStretch rd hσ r L j₀ i hP hfin hfresh hprep) hτ₀ hc1 hcut hπ hM htime hη hm h1

end Programs

end StabKit

end HilbertMB
