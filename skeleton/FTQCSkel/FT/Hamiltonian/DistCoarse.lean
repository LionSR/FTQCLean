/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistLift

/-!
# The decoded Gram form of leaf-faulty runs: local on the union of the bad leaves

This file proves Lemma 15.7 (p. 312) in Gram form for two fault paths of the scheduled tower with
injection whose level-`0` bad sets consist of leaves (input waits of raw magic states).

The decoded Gram form of their fault runs at the logical record `κ` is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. Here `gR κ' κ` is the ideal level-`0` effect of `κ` on the raw
register. The operators `X_i` and `Y_i` act on the raw qubits of the union of the two bad leaf
sets and do not depend on `κ`, `ψ` or `φ`.

The argument is the Fourier argument of `QIn.gram_runsI`, with three changes:
* the total Gram matrix over the records is local on the bad leaves instead of scalar;
* the dead characters vanish by a path from the trivial frame, which avoids the leaves;
* the live characters are compared with the ideal level-`0` Heisenberg operators through frames
  trivial on the bad leaves (`QHam.gramW_pmat`).

## Main definitions

* `QHam.gBW`: the matrix of the decoded Gram form in the basis of the raw register.

## Main statements

* `QHam.gram_coarse_jlevelW`: the Gram form with operators local on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The matrix of the decoded Gram form** of two fault runs of the slice `κ'` of the level `n`
at the logical record `κ`, in the basis of the raw register. -/
noncomputable def gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (κ : (compW A M F).C.L → Bool) : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  fun y y' => gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (bv y))
    (runW A M F n N' (bv y')) κ

-- SKEL unit=g15.dist_coarse size=S route=as QIn.gram_eq_gB: runF linear in the input
/-- **The decoded Gram form is sesquilinear in the raw inputs**, with the matrix `gBW`. -/
theorem gram_eq_gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
      star ψ ⬝ᵥ (gBW A M F κ' n N N' κ *ᵥ φ) := by
  sorry

-- SKEL unit=g15.dist_coarse size=M route=as QIn.gT_eq: gramW_pmat for X, Z off S; commuting off S
/-- **The total Gram matrix is local on the bad leaves**: summed over the logical records, the
Gram matrix of two leaf-faulty runs acts only on the raw qubits of the union of their bad
leaves. -/
theorem isLocalMat_sum_gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (∑ κ, gBW A M F κ' n N N' κ) := by
  sorry

-- SKEL unit=g15.dist_coarse size=M route=as QIn.sum_chiR_gB_dead: exists_spath_flip, gramW_pmat
/-- **Dead characters vanish**: if the Heisenberg image of the character `a` of the records of
the slice `κ'` of the level `0` is not a Pauli operator, the `a`-th Fourier coefficient of the
Gram matrices of two leaf-faulty runs vanishes. -/
theorem sum_chiR_gBW_dead (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (hW : ((lv0 A M F).slice κ').heis 0 a = none) :
    ∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ = 0 := by
  sorry

-- SKEL unit=g15.dist_coarse size=L route=eq_of_chiR_smul; dead terms vanish; live = Λ_S of ideal
/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad leaves).
For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are operators
`X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw inputs and
logical records, the decoded Gram form of the runs is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) := by
  sorry

end QHam
