/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistGramRed

/-!
# The leaf Pauli of a pair of Pauli-instrument runs

Iterating the coherent level reduction (`QHam.exists_gram_redW`) down to the level `0`, where
the reduced faults sit on the input waits of the raw magic states and the waits attributed to
them, gives Lemma 15.7 in operator form for Pauli-instrument runs with leaf bad sets: the
decoded Gram form of the two runs is one constant times the ideal level-`0` effect `gR`
between `P ψ` and `P' φ`, where `P` and `P'` are the explicit leaf Paulis of the two runs
(`QHam.leafP`). The twisted support and the twisted covariance of `QHam.gram_eq_of_twist`
follow with these leaf Paulis, the covariance for every raw frame (not only off the common bad
leaves).

## Main statements

* `QHam.exists_gram_leaf`: the Gram form of a pair of leaf-faulty Pauli-instrument runs is a
  constant times `⟨P ψ, gR_κ P' φ⟩`.
* `QHam.exists_twistSupp_pinst`: a leaf Pauli with twisted support.
* `QHam.exists_twist_pinst`: leaf Paulis of a pair of runs with twisted support and twisted
  covariance off the common bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5 and Theorem 14.6 (level reduction), Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm}
  {F : Fac}

-- SKEL unit=g15.dtw_leaf size=M route=redFill on the leaf waits: input Paulis (FirstOn), cells
/-- **The level `0`**: Pauli instruments on fault paths of the level `0` with its waits, all
attributed to input waits of raw magic states, act as the leaf Paulis on the raw input. The
decoded Gram form of the two runs is one constant times `⟨P ψ, gR_κ P' φ⟩`. -/
theorem exists_gram_zero (κ' : (compW A M F).C.L → Bool)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) 0).B.L}
    (hΦ : jbadToW (compMagic A M F) 0 Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) 0 Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool) :
    ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F 0).slice κ'))
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ g) ψ)
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ' g') φ) κ =
        c * (star (pmat (leafP A M F κ' 0 Φ g).1 (leafP A M F κ' 0 Φ g).2 *ᵥ ψ) ⬝ᵥ
          (gR A M F κ' κ *ᵥ
            (pmat (leafP A M F κ' 0 Φ' g').1 (leafP A M F κ' 0 Φ' g').2 *ᵥ φ))) := by
  sorry

/-- **Lemma 15.7 in operator form for leaf-faulty Pauli-instrument runs.** For Pauli
instruments `g` on `Φ` and `g'` on `Φ'` at the level `n`, whose level-`0` bad sets lie in the
input waits of the raw magic states, the decoded Gram form of their runs is one constant times
`⟨P ψ, gR_κ P' φ⟩`, with the leaf Paulis `P`, `P'` of the two runs. -/
theorem exists_gram_leaf (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L},
      jbadToW (compMagic A M F) n Φ ⊆ leafW A M F →
      jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F →
      ∀ g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool,
      ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ'))
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ =
          c * (star (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ ψ) ⬝ᵥ
            (gR A M F κ' κ *ᵥ
              (pmat (leafP A M F κ' n Φ' g').1 (leafP A M F κ' n Φ' g').2 *ᵥ φ)))
  | 0, _, _, hΦ, hΦ', g, g' => exists_gram_zero κ' hΦ hΦ' g g'
  | n + 1, Φ, Φ', hΦ, hΦ', g, g' => by
    obtain ⟨j, hj⟩ := exists_gram_redW κ' n hΦ hΦ' g g'
    obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' (redP A M F κ' n Φ g) (redP A M F κ' n Φ' g')
    exact ⟨j * c, fun ψ φ κ =>
      (hj ψ φ κ).trans ((congrArg (j * ·) (hc ψ φ κ)).trans (mul_assoc j c _).symm)⟩

/-- **The reduction to the level `0` keeps the bad set in the circuit**: the level-`0` bad set
of the reduced fault path is the bad set of the fault path of the level `n`. -/
theorem jbadToW_redPTo (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
      (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool),
      jbadToW (compMagic A M F) 0 (redPTo A M F κ' n Φ g).1 = jbadToW (compMagic A M F) n Φ
  | 0, _, _ => rfl
  | n + 1, _, _ => jbadToW_redPTo κ' n _ _

/-- The leaf Pauli of a fault path lives on its bad leaves. -/
theorem isLocalMat_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    IsLocalMat (leafBad A M F n Φ) (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2) := by
  have h0 : ∀ r ∉ leafBad A M F n Φ, redFill (jlevel0 (compMagic A M F)).B
      (seqTime (jlevel0 (compMagic A M F)).B)
      (pinstF (redPTo A M F κ' n Φ g).1 (redPTo A M F κ' n Φ g).2) (Sum.inl r) = 0 := by
    intro r hr
    refine redFill_eq_zero _ _ _ fun x hx => pinstF_of_notMem _ fun hxΦ => hr ?_
    simp only [leafBad, mem_filter, mem_univ, true_and, ← jbadToW_redPTo κ' n Φ g]
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  refine isLocalMat_pmat (mem_supF.mpr fun r hr => ?_) (mem_supF.mpr fun r hr => ?_)
  · simp only [leafP, leafP0, h0 r hr, faultX_zero]
    rfl
  · simp only [leafP, leafP0, h0 r hr, faultZ_zero]
    rfl

/-- **A vanishing Gram norm kills the vector**: if `∑_{p ↦ o} |ξ_p|² = 0`, then `ξ` vanishes on
every configuration with the outcome `o`. -/
theorem eq_zero_of_gramQ_self {X R : Type} [Fintype X] [DecidableEq R] {f : X → R}
    {ξ : X → ℂ} {o : R} (h : gramQ f ξ ξ o = 0) {p : X} (hp : f p = o) : ξ p = 0 := by
  unfold gramQ at h
  exact star_mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun p _ =>
    star_mul_self_nonneg (ξ p)).mp h p (mem_filter.mpr ⟨mem_univ _, hp⟩))

/-- The ideal effect of a record annihilates a vector killed by every ideal Kraus operator of
that record. -/
theorem gE_mulVec_eq_zero (C : STower.Circuit Out) {r : C.L → Bool} {y : (C.Q → F2) → ℂ}
    (h : ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ y = 0) : gE C r *ᵥ y = 0 := by
  unfold gE
  rw [Matrix.sum_mulVec]
  refine sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · rw [← mulVec_mulVec, h m hm, mulVec_zero]
  · exact zero_mulVec _

-- SKEL unit=g15.dtw_leaf size=S route=gramW_pmat at n = 0 with Φ = Φ' = ∅, exists_gram_zero
/-- **Covariance of the ideal level-`0` effect**: for a path of the slice `κ'` of the level `0`
from the raw frame `u`, with record flip `t`, conjugating `gR_κ` by `X^{u.1} Z^{u.2}` gives
`gR_{κ + t}`. -/
theorem gR_pmat (κ' : (compW A M F).C.L → Bool) {u : Fr (Rm × F.Lv)}
    {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph ∅ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (a b : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    star (pmat u.1 u.2 *ᵥ a) ⬝ᵥ (gR A M F κ' κ *ᵥ (pmat u.1 u.2 *ᵥ b)) =
      star a ⬝ᵥ
        (gR A M F κ' (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) *ᵥ b) := by
  sorry

/-- **The leaf Pauli has twisted support**: the run with the Pauli instruments `g` on `Φ`
vanishes on the logical records that the ideal level-`0` circuit cannot produce from
`P ψ`, `P` the leaf Pauli. -/
theorem twistSupp_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) (leafP A M F κ' n Φ g) := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ g g
  intro v κ hk p hp
  have hg : gR A M F κ' κ *ᵥ (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ v) =
      0 := by
    unfold gR
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (congrArg _ (gE_mulVec_eq_zero _ hk)).trans (mulVec_zero _)
  have h0 := hc v v κ
  rw [hg, dotProduct_zero, mul_zero] at h0
  exact eq_zero_of_gramQ_self h0 hp

/-- **The leaf Paulis have twisted covariance**, off any set of raw qubits: the Gram form of
the runs from `X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` at `κ` is the Gram form at `κ + t`
times the commutation signs of `u` with the two leaf Paulis. -/
theorem twistCov_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool)
    (T : Finset (Rm × F.Lv)) :
    TwistCov A M F κ' n T (pinstM ((lvn A M F n).slice κ') Φ g)
      (pinstM ((lvn A M F n).slice κ') Φ' g') (leafP A M F κ' n Φ g)
      (leafP A M F κ' n Φ' g') := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' g g'
  intro u _ wf Fl hs ψ φ κ
  have hm : ∀ (v : Fr (Rm × F.Lv)) (x : (Rm × F.Lv → F2) → ℂ), pmat v.1 v.2 *ᵥ
      (pmat u.1 u.2 *ᵥ x) = sgnFr u v • (pmat u.1 u.2 *ᵥ (pmat v.1 v.2 *ᵥ x)) := fun v x => by
    rw [mulVec_mulVec, pmat_mul_pmat_comm, smul_mulVec, mulVec_mulVec]
  rw [hc, hc, hm, hm, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, gR_pmat κ' hs,
    sgnFr, star_sg, smul_eq_mul, smul_eq_mul]
  ring

/-- **A leaf Pauli with twisted support.** A Pauli-instrument run on a fault path whose
level-`0` bad set consists of leaves has twisted support with a Pauli frame on its bad leaves:
its decoded records from `ψ` are records of the ideal level-`0` circuit from `P ψ`. -/
theorem exists_twistSupp_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P :=
  ⟨leafP A M F κ' n Φ g, isLocalMat_leafP κ' n Φ g, twistSupp_leafP κ' n hΦ g⟩

/-- **Leaf Paulis of a pair of Pauli-instrument runs.** For Pauli instruments on two fault paths
whose level-`0` bad sets consist of leaves, there are Pauli frames `P` on the bad leaves of the
first and `P'` on those of the second such that both runs have twisted support with their
frame, and the pair has twisted covariance off the common bad leaves with these frames. -/
theorem exists_twist_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P P' : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ' g') P' ∧
      TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ')
        (pinstM ((lvn A M F n).slice κ') Φ g) (pinstM ((lvn A M F n).slice κ') Φ' g') P P' :=
  ⟨leafP A M F κ' n Φ g, leafP A M F κ' n Φ' g', isLocalMat_leafP κ' n Φ g,
    isLocalMat_leafP κ' n Φ' g', twistSupp_leafP κ' n hΦ g, twistSupp_leafP κ' n hΦ' g',
    twistCov_leafP κ' n hΦ hΦ' g g' _⟩

end QHam
