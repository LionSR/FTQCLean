/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Universal.Family

/-!
# The fault-path operators of a coherent noise with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering), with Lemma 15.7 (p. 312). A coherent noise with
feed-forward (`QFF.FFNoise`) gives a locally bounded family of fault-path operators
(`QHam.IsFFFaultFamily`) on the initial states of the bath, like the Hamiltonian models of
Definition 15.2. So the theorems for these families apply to it.

## Main definitions

* `QFF.FFNoise.withCtrl`: the noise whose controller reads the logical record through a causal
  map.
* `QFF.FFNoise.fam`: the fault-path operators of the noise, one family for every record.

## Main statements

* `QFF.FFNoise.sum_ffFam_fam`: the total operator of the family is the evolution.
* `QFF.FFNoise.isFFFaultFamily_fam`: the family is locally bounded with the amplitude of the noise
  (eqs. (15.34)-(15.38)).
-/

open Matrix Finset

namespace QFF

open QCoh CSSTower HTower STower CoherentTower MTower QHam

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℝ}

/-- **The coherent noise whose controller reads the logical record through a causal map `g`**:
the noise of the record `κ` is that of `g κ`, on the level `lv.withCtrl g`. -/
def FFNoise.withCtrl (N : FFNoise lv H q) (g : (A.C.L → Bool) → A.C.L → Bool)
    (hc : IsCausalMap A g) : FFNoise (lv.withCtrl g) H q where
  N κ := N.N (g κ)
  causal κ κ' l h := N.causal (g κ) (g κ') l (hc _ κ κ' h)

/-- The slices of the noise read through `g` are the slices of the noise at `g κ`. -/
theorem FFNoise.withCtrl_N (N : FFNoise lv H q) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) (κ : A.C.L → Bool) : (N.withCtrl g hc).N κ = N.N (g κ) := rfl

/-- **The fault-path operators of a coherent noise with feed-forward** (eq. (15.34)), one family for
every record, on the initial states of the bath and with the register `φ`. -/
noncomputable def FFNoise.fam (N : FFNoise lv H q) (φ : (lv.B.Q → F2) → ℂ) (κ : A.C.L → Bool)
    (Φ : Finset lv.B.L) : H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  (N.N κ).pathOp Φ ∘L regI lv.B.L φ

variable [Nontrivial H]

/-- The total operator with feed-forward of the family of a coherent noise is its evolution. -/
theorem FFNoise.sum_ffFam_fam (hg : IGood A lv) (N : FFNoise lv H q) (φ : (lv.B.Q → F2) → ℂ)
    {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g) (h₀ : H) :
    (∑ Φ, ffFam lv g (N.fam φ) Φ) h₀ = (N.withCtrl g hc).evolution (vec 0 φ h₀) := by
  rw [← ((N.withCtrl g hc).sum_pathOp_and_isLocallyBounded (igood_withCtrl hg hc)).1]
  exact sum_ffFam_comp_regI ((N.withCtrl g hc).pathOp_apply (igood_withCtrl hg hc)) φ h₀

/-- **A coherent noise with feed-forward gives a locally bounded family** (eqs. (15.34)-(15.38)): if
its ideal parts act on the bath independently of the outcome, then from a normalized register `φ`
the rate is the amplitude `q` of the noise. -/
theorem FFNoise.isFFFaultFamily_fam (hg : IGood A lv) (N : FFNoise lv H q)
    (hB : ∀ κ, (N.N κ).BathIndep) {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    IsFFFaultFamily lv φ (N.fam φ) fun _ => q :=
  ⟨fun κ Φ h₀ => by
    rw [FFNoise.fam, ContinuousLinearMap.comp_apply, regI_apply, QCoh.vec_eq_tensV]
    exact QRead.pathOp_mem_runSpanF (N.N κ) (hB κ) Φ (QCoh.cfgOf φ) h₀,
  fun g hc => isLocallyBounded_ffFam_comp_regI
    ((N.withCtrl g hc).pathOp_apply (igood_withCtrl hg hc)) hφ
    ((N.withCtrl g hc).sum_pathOp_and_isLocallyBounded (igood_withCtrl hg hc)).2⟩

end QFF

