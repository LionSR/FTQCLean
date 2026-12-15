/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistLeafTwist

/-!
# Lemma 15.7 in Gram form for leaf-faulty runs

For two fault paths of the scheduled tower with injection whose level-`0` bad sets consist of
leaves (input waits of raw magic states), the decoded Gram form of their fault runs at the
logical record `κ` is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. Here `gR κ' κ` is the ideal level-`0`
effect of `κ` on the raw register, `X_i` acts on the bad leaves of the first path and `Y_i` on
those of the second; neither depends on `κ`, `ψ` or `φ`.

The proof assembles three steps.
* For Pauli instruments on both paths, the leaf Paulis `P` and `P'` have twisted support and
  twisted covariance (`QHam.exists_twist_pinst`), which give the form with one term `X = P`
  (`QHam.gram_eq_of_twist`).
* Every fault run is a combination of Pauli-instrument runs, and the form passes to
  combinations (`QHam.isLeafGram_of_pinst`).
* The form with operators on the union of the bad leaves is a corollary.

## Main statements

* `QHam.gram_pinst_jlevelW`: the form for Pauli-instrument runs.
* `QHam.gram_leaf_jlevelW`: the form with one bad leaf set per side.
* `QHam.gram_coarse_jlevelW`: the form with operators on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Section 13.4 (malignant sets of a distillation round).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **Lemma 15.7 in Gram form for Pauli-instrument runs**: for Pauli instruments on two fault
paths whose level-`0` bad sets are leaves, the decoded Gram form of the runs is
`⟨P ψ, gR κ' κ (Y φ)⟩`, with `P` on the bad leaves of the first path and `Y` on those of the
second. -/
theorem gram_pinst_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    IsLeafGram A M F κ' (leafBad A M F n Φ) (leafBad A M F n Φ') fun ψ φ κ =>
      gramQ (readQ ((lvn A M F n).slice κ'))
        (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
        (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ := by
  obtain ⟨P, P', hP, hP', hS, hS', hC⟩ := exists_twist_pinst κ' n hΦ hΦ' g g'
  obtain ⟨Y, hY, h⟩ := gram_eq_of_twist κ' n hΦ hΦ'
    (pinstM_mem_frames ((lvn A M F n).slice κ') Φ g)
    (pinstM_mem_frames ((lvn A M F n).slice κ') Φ' g') hP' hS hS' hC
  exact ⟨1, fun _ => pmat P.1 P.2, fun _ => Y, fun _ => hP, fun _ => hY,
    fun ψ φ κ => by rw [Fin.sum_univ_one]; exact h ψ φ κ⟩

/-- **Lemma 15.7 in Gram form for leaf-faulty runs, one bad leaf set per side.** For two fault
paths of the level `n` whose level-`0` bad sets are leaves, there are operators `X_i` on the raw
qubits of the bad leaves of the first and `Y_i` on those of the second such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_leaf_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ) (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) :=
  isLeafGram_of_pinst κ' n hN hN' fun g g' => gram_pinst_jlevelW A M F κ' n hΦ hΦ' g g'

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
  obtain ⟨m, X, Y, hX, hY, h⟩ := gram_leaf_jlevelW A M F κ' n hΦ hΦ' hN hN'
  exact ⟨m, X, Y, fun i => (hX i).mono subset_union_left,
    fun i => (hY i).mono subset_union_right, h⟩

end QHam
