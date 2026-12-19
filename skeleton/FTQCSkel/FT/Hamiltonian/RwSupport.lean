/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistTwist

/-!
# Support of a leaf-faulty run: the level-`0` branches of a leaf Pauli

Lemma 14.5, read at the level of amplitudes for one run. Let a fault path of the scheduled
tower with injection have a level-`0` bad set made of leaves. If its fault run from a raw state
`v` has a nonzero amplitude at a configuration decoding to the logical record `κ`, then some
Pauli operator `P` on the bad leaves and some branch of the ideal level-`0` circuit with record
`κ` have a nonzero amplitude on `P v`. The Pauli operator depends on `v` and on the
configuration; no single operator serves all inputs, and none is needed.

Two consequences are stated. A live record character whose raw Heisenberg operator commutes
with the Pauli operators on the bad leaves of the first (second) run multiplies the Gram matrix
of two runs on the left (right) by its value.

## Main statements

* `QHam.exists_leaf_of_runW_ne_zero`: the support of a leaf-faulty run.
* `QHam.heisR_mul_gBW_of_commute`, `QHam.gBW_mul_heisR_of_commute`: the action of the live
  characters off the bad leaves on the Gram matrices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.3, Lemma 14.5; Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

-- SKEL unit=g15.rw_support size=L route=Pauli-instrument expansion, a Pauli fault run, then
-- exists_bornLawI_jbadToW at the pure state of v and the level-0 run with leaf faults
/-- **Support of a leaf-faulty run** (Lemma 14.5 for one run): if the fault run from the raw
state `v` is nonzero at the configuration `p`, then for some Pauli operator `X^{P.1} Z^{P.2}`
on the bad leaves, some branch of the ideal slice `κ'` of the level `0` with the logical record
of `p` is nonzero on `X^{P.1} Z^{P.2} v`. -/
theorem exists_leaf_of_runW_ne_zero (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) (v : (Rm × F.Lv → F2) → ℂ)
    (p : Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q)
    (hp : runW A M F n N v p ≠ 0) :
    ∃ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ → P.1 r = 0 ∧ P.2 r = 0) ∧
      ∃ m, ((lv0 A M F).slice κ').qrecord 0 m = readQ ((lvn A M F n).slice κ') p ∧
        ((lv0 A M F).slice κ').krausOf 0 m *ᵥ
          (isoM (jlevel (compMagic A M F) 0).ι *ᵥ (pmat P.1 P.2 *ᵥ v)) ≠ 0 := by
  sorry

/-- **Live characters off the bad leaves, left**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the first run multiplies the
Gram matrix of the two runs by its value. -/
theorem heisR_mul_gBW_of_commute (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ → P.1 r = 0 ∧ P.2 r = 0) →
      heisR A M F κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR A M F κ' a)
    (κ : (compW A M F).C.L → Bool) :
    heisR A M F κ' a * gBW A M F κ' n N N' κ = (chiR a κ : ℂ) • gBW A M F κ' n N N' κ := by
  obtain ⟨hWi, hWh, hWW⟩ := heisR_live A M F κ' a ha
  refine mul_eq_smul_of_hproj hWW (chiR_pm a κ) fun μ hμ hr => ?_
  ext y y'
  rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv
    (hproj (heisR A M F κ' a) μ * gBW A M F κ' n N N' κ) y y', ← mulVec_mulVec]
  conv_lhs => rw [← hproj_herm hWh μ]
  rw [← star_mulVec_dot]
  set x := hproj (heisR A M F κ' a) μ *ᵥ bv y with hx
  have hv : heisR A M F κ' a *ᵥ x = (μ : ℂ) • x := by
    rw [hx, mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num),
      smul_mulVec]
  have hk : ∀ p, readQ ((lvn A M F n).slice κ') p = κ → runW A M F n N x p = 0 := by
    intro p hpκ
    by_contra hp
    obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero A M F κ' n hΦ hN x p hp
    exact hne (kraus_eq_zero_of_eigen ((lv0 A M F).slice κ') a hμ
      (mulVec_eigen_of_intertwine hWi (mulVec_eigen_of_intertwine (hc P hP) hv)) hr m
      (hm.trans hpκ))
  rw [← gram_eq_gBW]
  unfold gramQ
  exact sum_eq_zero fun p hp => by rw [hk p (mem_filter.mp hp).2, star_zero, zero_mul]

/-- **Live characters off the bad leaves, right**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the second run multiplies the
Gram matrix of the two runs on the right by its value. -/
theorem gBW_mul_heisR_of_commute (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ' → P.1 r = 0 ∧ P.2 r = 0) →
      heisR A M F κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR A M F κ' a)
    (κ : (compW A M F).C.L → Bool) :
    gBW A M F κ' n N N' κ * heisR A M F κ' a = (chiR a κ : ℂ) • gBW A M F κ' n N N' κ := by
  obtain ⟨-, hWh, -⟩ := heisR_live A M F κ' a ha
  have h := congrArg conjTranspose
    (heisR_mul_gBW_of_commute A M F κ' n hΦ' (N' := N) hN' a ha hc κ)
  rw [conjTranspose_mul, gBW_conjTranspose, hWh, conjTranspose_smul, gBW_conjTranspose] at h
  rw [h, Complex.star_def, Complex.conj_ofReal]

end QHam
