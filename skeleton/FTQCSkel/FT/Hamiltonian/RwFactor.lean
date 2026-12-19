/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RwCoarse
import FTQCSkel.FT.Hamiltonian.RwFactory
import FTQCSkel.FT.Hamiltonian.DistFactor

/-!
# The good slices factor through the consumer's law, without a common decoder

This file proves the factorization of the good part of every slice of the Hamiltonian model
(`QHam.exists_qlaw_factor`) from the Gram form with operators on the *union* of the bad leaves
of two fault paths (`QHam.gram_coarse_rw`). The union of the bad leaves of two good paths may
contain a malignant set of a factory, so the factories need not output `|T⟩` on every branch.
Two facts replace this.

* A fault run vanishes at the logical records whose factory part the bad leaves of its own
  path cannot produce (`QHam.reach_of_runW_ne_zero`, from the support of the run).
* On the branches whose record the bad leaves of the first path can produce, the factories
  output `|T⟩` from inputs that are `|T⟩` off the union (`QDistill.facT_facState_of_reach`).

So for two good paths, either the Gram form vanishes on the records with the factory part of
the slice, or every term of the Gram form is the consumer's law times a constant.

## Main statements

* `QHam.reach_of_runW_ne_zero`: the factory records in the support of a run.
* `QHam.leaf_factor_pair`: leaf faults on the union do not change the consumer's law on the
  records that the first set can produce.
* `QHam.exists_qlaw_factor_rw`: the factorization of the slices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower GateTeleportation

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

-- SKEL unit=g15.rw_factor size=M route=exists_leaf_of_runW_ne_zero, lv0Kraus_elim_mulVec,
-- comp_branch_slice, then a slice of the state before the factory r
/-- **The factory records in the support of a leaf-faulty run**: if the fault run from perfect
raw magic states is nonzero at a configuration whose logical record has the factory part of
the slice `κ'`, then in every factory the bad leaves of the path can produce the record of
`κ'`. -/
theorem reach_of_runW_ne_zero (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (p : Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q)
    (hp : runW A M F n N tT p ≠ 0)
    (hκ : fac A M F (readQ ((lvn A M F n).slice κ') p) = fac A M F κ') (r : Rm) :
    F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Φ)
      fun l => fac A M F κ' (.inr (r, l)) := by
  sorry

-- SKEL unit=g15.rw_factor size=M route=the proof of leaf_factor, with facT_facState_of_reach
-- on the branches mf with fac κ' = facRec F mf in place of goodIn_isoM_tT
/-- **Leaf faults on the union of two sets do not change the consumer's law in a slice**, on
the records that the first set can produce. Let `S₁` and `S₂` be sets of raw magic qubits
without malignant set, `X` and `Y` operators on `S₁ ∪ S₂`, and suppose that in every factory
the leaves of `S₁` can produce the record of `κ'`. On the logical records with the factory part
of `κ'`, the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is
the consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor_pair (hF : F.OutputPair) (κ' : (compW A M F).C.L → Bool)
    {S₁ S₂ : Finset (Rm × F.Lv)} (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂)
    {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat (S₁ ∪ S₂) X) (hY : IsLocalMat (S₁ ∪ S₂) Y)
    (hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ S₁) fun l => fac A M F κ' (.inr (r, l))) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ tT)) =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7 for the factories: the good slices factor through the consumer's law.** Let
the factories be record-conditionally correct. For a Hamiltonian model with feed-forward of the
level `n` and a bath state `h₀`, consider the good part of every slice `κ'`, started from
perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its decoded law is
the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor_rw (hF : F.OutputPair) (n : ℕ) {k : ℕ}
    (Mh : FFHamModel (lvn A M F n) H k) (h₀ : H) (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvn A M F n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F n Ω, (Mh.slice κ').W Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (HamModel.W_mem_runSpanF (Mh.slice κ') Ω φ h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Ω)
        fun l => fac A M F κ' (.inr (r, l))
    · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F κ' n
        (jbadToW_subset_leafW A M F hΩ) (jbadToW_subset_leafW A M F hΩ') hN hN'
      choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad A M F hΩ)
        (noMal_leafBad A M F hΩ') (hX i) (hY i) hR
      refine ⟨∑ i, c i, fun κ hκ => ?_⟩
      rw [sum_mul]
      exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
    · refine ⟨0, fun κ hκ => ?_⟩
      rw [zero_mul]
      unfold gramQ
      refine sum_eq_zero fun p hp => ?_
      have h0 : QRead.runF (QRead.cfgOf φ) D.prog N p = 0 := by
        by_contra hne
        exact hR fun r => reach_of_runW_ne_zero A M F κ' n (jbadToW_subset_leafW A M F hΩ) hN
          p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
      rw [h0, star_zero, zero_mul]
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end QHam
