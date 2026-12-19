/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwCoarse
import FTQCSkel.FT.LateMagic.Level0

/-!
# The coarse Gram form on the reachable leaves, along a schedule

The Heisenberg-picture form of the coarse-grained Gram form of the level `n` (Gottesman,
Lemma 15.7, Section 15.4) for the composite listed along a schedule: the statements of
`QHam.conj_gBW`, `QHam.isLocalMat_sum_chiR_gBW_mul_heisR` and `QHam.gram_coarse_rw`.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower
open QHam MInj


section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The level-`0` bad set of the empty fault path of the level `0` is empty. -/
theorem jbadToW_zero_empty : jbadToW (compMagic A M F Ts) 0 ∅ = ∅ :=
  image_empty _

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The empty fault path of the level `0` has no bad leaves. -/
theorem leafBad_zero_empty : leafBad A M F Ts 0 ∅ = ∅ := by
  ext r
  simp only [leafBad, mem_filter, mem_univ, true_and, jbadToW_zero_empty]
  exact iff_of_false (notMem_empty _) (notMem_empty _)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The ideal effects are the Gram matrices of the ideal runs of the level `0`.** -/
theorem gR_eq_gBW_idealM (κ' κ : (compW A M F Ts).C.L → Bool) :
    gR A M F Ts κ' κ = gBW A M F Ts κ' 0 (idealM ((lvn A M F Ts 0).slice κ'))
      (idealM ((lvn A M F Ts 0).slice κ')) κ := by
  ext y y'
  exact (star_bv_dot_mulVec_bv _ y y').symm.trans (gram_ideal_zero κ' κ (bv y) (bv y')).symm

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A live raw Heisenberg operator multiplies each ideal effect by its character.** -/
theorem heisR_mul_gR (κ' a : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none) (κ : (compW A M F Ts).C.L → Bool) :
    heisR A M F Ts κ' a * gR A M F Ts κ' κ = (chiR a κ : ℂ) • gR A M F Ts κ' κ := by
  rw [gR_eq_gBW_idealM]
  refine heisR_mul_gBW_of_commute A M F Ts κ' 0 (Φ := ∅)
    (by rw [jbadToW_zero_empty]; exact empty_subset _) (idealM_mem_frames _ _) a ha
    (fun P hP => ?_) κ
  have h1 : P.1 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).1
  have h2 : P.2 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).2
  rw [h1, h2, pmat_zero_zero, Matrix.mul_one, Matrix.one_mul]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The raw Heisenberg operator of a dead character vanishes.** -/
theorem heisR_eq_zero (κ' a : (compW A M F Ts).C.L → Bool)
    (hW : ((lv0 A M F Ts).slice κ').heis 0 a = none) : heisR A M F Ts κ' a = 0 := by
  unfold heisR
  rw [hW]
  simp [pmatO]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The raw Heisenberg operator of a live character does not vanish.** -/
theorem heisR_ne_zero (κ' a : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none) : heisR A M F Ts κ' a ≠ 0 := by
  intro h
  have h1 := (heisR_live A M F Ts κ' a ha).2.2
  rw [h, Matrix.zero_mul] at h1
  exact zero_ne_one h1

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The raw Heisenberg operators are multiplicative on the live characters.** -/
theorem heisR_add (κ' a b : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none) :
    heisR A M F Ts κ' (a + b) = heisR A M F Ts κ' a * heisR A M F Ts κ' b := by
  rw [← sum_chiR_gR A M F Ts κ' (a + b), ← sum_chiR_gR A M F Ts κ' b, Matrix.mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [Matrix.mul_smul, heisR_mul_gR A M F Ts κ' a ha κ, smul_smul, chiR_comm (a + b), chiR_add,
    chiR_comm κ a, chiR_comm κ b, Complex.ofReal_mul, mul_comm]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Covariance of the Gram matrices**: for a path of the level `0` from the raw frame `u`
avoiding the level-`0` bad sets of both runs, with record flip `t`, conjugating the Gram
matrix at `κ` by `X^{u.1} Z^{u.2}` gives the Gram matrix at `κ + t`. -/
theorem conj_gBW (κ' : (compW A M F Ts).C.L → Bool) {Ψ₀ : Finset (compW A M F Ts).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F Ts).C.Q} {Fl : (compW A M F Ts).C.L → Bool}
    (hpath : SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
      ((lv0 A M F Ts).slice κ').ph Ψ₀ (lv0 A M F Ts).B.prog
      (ext (jlevel0 (compMagic A M F Ts)).ι u.1, ext (jlevel0 (compMagic A M F Ts)).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ∪ jbadToW (compMagic A M F Ts) n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F Ts n).slice κ') Φ') (κ : (compW A M F Ts).C.L → Bool) :
    (pmat u.1 u.2)ᴴ * gBW A M F Ts κ' n N N' κ * pmat u.1 u.2 =
      gBW A M F Ts κ' n N N' (κ + (regRec (lv0 A M F Ts).B.prog Fl : (compW A M F Ts).C.L → Bool)) := by
  ext y y'
  rw [conj_apply_bv, ← gram_eq_gBW, gramW_pmat A M F Ts κ' hpath n hΦ hN hN']
  rfl

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Covariance of the raw Heisenberg operators**: for a path of the level `0` from the raw
frame `u` with record flip `t`, conjugating `W_a` by `X^{u.1} Z^{u.2}` multiplies it by
`χ_a(t)`. -/
theorem conj_heisR (κ' : (compW A M F Ts).C.L → Bool) {Ψ₀ : Finset (compW A M F Ts).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F Ts).C.Q} {Fl : (compW A M F Ts).C.L → Bool}
    (hpath : SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
      ((lv0 A M F Ts).slice κ').ph Ψ₀ (lv0 A M F Ts).B.prog
      (ext (jlevel0 (compMagic A M F Ts)).ι u.1, ext (jlevel0 (compMagic A M F Ts)).ι u.2) wf Fl)
    (a : (compW A M F Ts).C.L → Bool) :
    (pmat u.1 u.2)ᴴ * heisR A M F Ts κ' a * pmat u.1 u.2 =
      (chiR a (regRec (lv0 A M F Ts).B.prog Fl) : ℂ) • heisR A M F Ts κ' a := by
  rw [← sum_chiR_gR A M F Ts κ' a]
  refine conj_sum_chiR _ (fun κ => ?_) a
  rw [gR_eq_gBW_idealM, gR_eq_gBW_idealM]
  exact conj_gBW A M F Ts κ' hpath 0 (Φ := ∅) (Φ' := ∅)
    (by rw [jbadToW_zero_empty, union_self]; exact empty_subset _) (idealM_mem_frames _ _)
    (idealM_mem_frames _ _) κ

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

set_option linter.unusedVariables false in
/-- **The Fourier coefficient of a live character, times its Heisenberg operator, acts on the
union of the bad leaves.** -/
theorem isLocalMat_sum_chiR_gBW_mul_heisR (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F Ts) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F Ts n).slice κ') Φ') (a : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none) :
    IsLocalMat (leafBad A M F Ts n Φ ∪ leafBad A M F Ts n Φ')
      ((∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ) * heisR A M F Ts κ' a) := by
  refine isLocalMat_of_conj fun u hu => ?_
  obtain ⟨wf, Fl, hp⟩ := exists_spath_off A M F Ts κ' (union_subset hΦ hΦ') u fun r hr =>
    hu r (mem_leafBad_union A M F Ts hr)
  have hB := conj_sum_chiR (pmat u.1 u.2) (fun κ => conj_gBW A M F Ts κ' hp n subset_rfl hN hN' κ) a
  have hW := conj_heisR A M F Ts κ' hp a
  calc (pmat u.1 u.2)ᴴ * ((∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ) * heisR A M F Ts κ' a) *
        pmat u.1 u.2 = ((pmat u.1 u.2)ᴴ * (∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ) *
          pmat u.1 u.2) * ((pmat u.1 u.2)ᴴ * heisR A M F Ts κ' a * pmat u.1 u.2) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (pmat u.1 u.2) (pmat u.1 u.2)ᴴ, pmat_mul_conjTranspose_self,
          Matrix.one_mul]
    _ = _ := by
        rw [hB, hW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          chiR_mul_self, Complex.ofReal_one, one_smul]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad
leaves). For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are
operators `X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_rw (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F Ts) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F Ts n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F Ts n Φ ∪ leafBad A M F Ts n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F Ts n Φ ∪ leafBad A M F Ts n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F Ts).C.L → Bool),
        gramQ (readQ ((lvn A M F Ts n).slice κ')) (runW A M F Ts n N ψ) (runW A M F Ts n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F Ts κ' κ *ᵥ (Y i *ᵥ φ)) := by
  obtain ⟨m, X, Y, hX, hY, hXY⟩ := exists_sum_conj_eq (W := heisR A M F Ts κ')
    (Bh := fun a => ∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ)
    (fun a b ha => heisR_add A M F Ts κ' a b fun h => ha (heisR_eq_zero A M F Ts κ' a h))
    (fun a ha => (heisR_live A M F Ts κ' a fun h => ha (heisR_eq_zero A M F Ts κ' a h)).2.2)
    (fun a ha => sum_chiR_gBW_dead A M F Ts κ' n hΦ hΦ' hN hN' a
      (by_contra fun h => heisR_ne_zero A M F Ts κ' a h ha))
    (fun a ha => isLocalMat_sum_chiR_gBW_mul_heisR A M F Ts κ' n hΦ hΦ' hN hN' a
      fun h => ha (heisR_eq_zero A M F Ts κ' a h))
    (fun u => by
      obtain ⟨wf, Fl, hs⟩ := exists_spath ((lv0 A M F Ts).slice κ')
        (ext (jlevel0 (compMagic A M F Ts)).ι u.1, ext (jlevel0 (compMagic A M F Ts)).ι u.2)
      exact ⟨_, conj_heisR A M F Ts κ' hs⟩)
    (fun a c hc hcomm => by
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun κ _ => ?_
      rw [Matrix.mul_smul, heisR_mul_gBW_of_commute A M F Ts κ' n hΦ hN c
        (fun h => hc (heisR_eq_zero A M F Ts κ' c h))
        (fun P hP => hcomm P fun r hr => hP r fun h => hr (mem_union_left _ h)) κ, smul_smul,
        chiR_comm (a + c), chiR_add, chiR_comm κ a, chiR_comm κ c, Complex.ofReal_mul])
  have hG : ∀ κ, gBW A M F Ts κ' n N N' κ = ∑ i, (X i)ᴴ * gR A M F Ts κ' κ * Y i := by
    refine congrFun (eq_of_chiR_smul fun a => ?_)
    rw [← hXY a, ← sum_chiR_gR A M F Ts κ' a]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum]
    exact sum_comm
  refine ⟨m, X, Y, hX, hY, fun ψ φ κ => ?_⟩
  rw [gram_eq_gBW, hG κ, Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec_dot]

end

end LateMagic
