/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RwSupport
import FTQCSkel.FT.Hamiltonian.DistGramLeaf

/-!
# Lemma 15.7 in Gram form with operators on the union of the bad leaves

For two fault paths of the scheduled tower with injection whose level-`0` bad sets are leaves,
the decoded Gram form of their fault runs at the logical record `κ` is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, with `X_i` and `Y_i` on the union `S` of the bad leaves of the
two paths. The form with `X_i` on the bad leaves of the first path and `Y_i` on those of the
second is not claimed: it does not follow from support and covariance.

Let `B κ` be the Gram matrix of the runs (`QHam.gBW`) and `B̂ a = ∑_κ χ_a(κ) B κ`.
* `B̂ a = 0` for a dead character (`QHam.sum_chiR_gBW_dead`).
* For a live `a` with Heisenberg operator `W_a`, the product `Z_a = B̂ a W_a` acts on `S`: the
  frames off `S` multiply `B̂ a` and `W_a` by the same sign.
* The live characters form a group on which `a ↦ W_a` is multiplicative. If `W_c` commutes
  with the Pauli operators on `S`, then `W_c B κ = χ_c(κ) B κ` (support), so `Z_{a + c} = Z_a`.
* Averaging over the Pauli operators `Q` on `S` kills the Pauli operators that are not trivial
  on `S`. Hence the map `E ↦ ∑_{a live} ∑_Q Z_a (W_a Q W_a) E Qᴴ`, suitably normalized, sends
  `W_b` to `Z_b W_b = B̂ b` for every live `b`, and by Fourier inversion `gR κ' κ` to `B κ`.

## Main statements

* `QHam.heisR_add`: the raw Heisenberg operators are multiplicative on the live characters.
* `QHam.isLocalMat_sum_chiR_gBW_mul_heisR`: `B̂ a W_a` acts on the union of the bad leaves.
* `QHam.gram_coarse_rw`: the Gram form with operators on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Pauli averages -/

section Average

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A matrix invariant under the Pauli frames trivial on `S` acts only on `S`.** -/
theorem isLocalMat_of_conj {S : Finset Q} {T : Matrix (Q → F2) (Q → F2) ℂ}
    (h : ∀ u : Fr Q, (∀ r ∈ S, u.1 r = 0 ∧ u.2 r = 0) →
      (pmat u.1 u.2)ᴴ * T * pmat u.1 u.2 = T) : IsLocalMat S T := by
  refine isLocalMat_of_pauli _ (fun q hq y y' => ?_) (fun q hq y y' => ?_)
  · have h := congrFun (congrFun (h (Pi.single q 1, 0) fun r hr =>
      ⟨Pi.single_eq_of_ne (by rintro rfl; exact hq hr) _, rfl⟩) y) y'
    rw [conj_apply_bv] at h
    simp only [pmat_x_bv, star_bv_dot_mulVec_bv] at h
    exact h
  · have h := congrFun (congrFun (h (0, Pi.single q 1) fun r hr =>
      ⟨rfl, Pi.single_eq_of_ne (by rintro rfl; exact hq hr) _⟩) y) y'
    rw [conj_apply_bv] at h
    simp only [pmat_z_bv, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      star_bv_dot_mulVec_bv, star_sg, single_dotProduct, one_mul, smul_eq_mul] at h
    linear_combination h

/-- **Covariance of the Fourier coefficients**: if conjugation by `U` shifts a family of
matrices indexed by the records by `t`, it multiplies each Fourier coefficient
`∑_κ χ_a(κ) G_κ` by `χ_a(t)`. -/
theorem conj_sum_chiR {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] (U : Matrix X X ℂ)
    {G : (L → Bool) → Matrix X X ℂ} {t : L → Bool} (h : ∀ κ, Uᴴ * G κ * U = G (κ + t))
    (a : L → Bool) :
    Uᴴ * (∑ κ, (chiR a κ : ℂ) • G κ) * U = (chiR a t : ℂ) • ∑ κ, (chiR a κ : ℂ) • G κ := by
  rw [← sum_smul_conj]
  simp only [h]
  exact sum_chiR_shift G a t

/-- **Conjugating by a product of Pauli frames** is conjugating by each in turn:
`X^{a + a'} Z^{b + b'}` is `X^a Z^b X^{a'} Z^{b'}` up to a sign. -/
theorem pmat_add_conj (a b a' b' : Q → F2) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat (a + a') (b + b') * M * (pmat (a + a') (b + b'))ᴴ =
      pmat a b * (pmat a' b' * M * (pmat a' b')ᴴ) * (pmat a b)ᴴ := by
  have h : pmat (a + a') (b + b') = sg (b ⬝ᵥ a') • (pmat a b * pmat a' b') := by
    rw [pmat_mul_pmat, smul_smul, sg_mul_self, one_smul]
  rw [h, conjTranspose_smul, conjTranspose_mul, star_sg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sg_mul_self, one_smul,
    Matrix.mul_assoc]

/-- **The Pauli average on `S` of an operator that a frame on `S` negates vanishes.** -/
theorem sum_pmat_conj_eq_zero {S : Finset Q} {u₀ : Fr Q}
    (hu₀ : ∀ r ∉ S, u₀.1 r = 0 ∧ u₀.2 r = 0) {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : pmat u₀.1 u₀.2 * M * (pmat u₀.1 u₀.2)ᴴ = -M) :
    ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) = 0 := by
  set s := ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
    pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0)
  have hiff : ∀ u : Fr Q, (∀ r ∉ S, (u + u₀).1 r = 0 ∧ (u + u₀).2 r = 0) ↔
      ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 := fun u =>
    forall_congr' fun r => imp_congr_right fun hr => by
      rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, (hu₀ r hr).1, (hu₀ r hr).2,
        add_zero, add_zero]
  have e : s = -s := by
    calc s = ∑ u : Fr Q, (if ∀ r ∉ S, (u + u₀).1 r = 0 ∧ (u + u₀).2 r = 0 then
          pmat (u + u₀).1 (u + u₀).2 * M * (pmat (u + u₀).1 (u + u₀).2)ᴴ else 0) :=
          (Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun _ => rfl).symm
      _ = ∑ u : Fr Q, -(if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
          pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) := by
          refine sum_congr rfl fun u _ => ?_
          by_cases hu : ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0
          · rw [ite_eq_left ((hiff u).mpr hu), ite_eq_left hu, Prod.fst_add, Prod.snd_add,
              pmat_add_conj, hM, Matrix.mul_neg, Matrix.neg_mul]
          · rw [ite_eq_right (fun h => hu ((hiff u).mp h)), ite_eq_right hu, neg_zero]
      _ = -s := by rw [sum_neg_distrib]
  have h2 : (2 : ℂ) • s = 0 := by
    rw [two_smul]
    nth_rewrite 1 [e]
    exact neg_add_cancel s
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The Pauli average on `S` of an operator commuting with the frames on `S`** is the
operator times the number of these frames. -/
theorem sum_pmat_conj_of_commute {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : ∀ u : Fr Q, (∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0) →
      M * pmat u.1 u.2 = pmat u.1 u.2 * M) :
    ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) =
      ((univ.filter fun u : Fr Q => ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0).card : ℂ) • M := by
  rw [← sum_filter, Nat.cast_smul_eq_nsmul ℂ, ← sum_const]
  refine sum_congr rfl fun u hu => ?_
  rw [← hM u (mem_filter.mp hu).2, Matrix.mul_assoc, pmat_mul_conjTranspose_self,
    Matrix.mul_one]

/-- **A unitary conjugating `M` to `±M` without commuting with it conjugates it to `-M`.** -/
theorem conj_eq_neg_of_ne {X : Type} [Fintype X] [DecidableEq X] {U M : Matrix X X ℂ}
    (hU : U * Uᴴ = 1) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1) (h : Uᴴ * M * U = (χ : ℂ) • M)
    (hne : M * U ≠ U * M) : U * M * Uᴴ = -M := by
  have e : U * (Uᴴ * M * U) * Uᴴ = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  rcases hχ with rfl | rfl
  · refine absurd ?_ hne
    rw [Complex.ofReal_one, one_smul] at h
    calc M * U = U * (Uᴴ * M * U) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = U * M := by rw [h]
  · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.mul_neg,
      Matrix.neg_mul] at e
    exact neg_eq_iff_eq_neg.mp e

end Average

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-! ### The ideal effects and the raw Heisenberg operators -/

/-- The level-`0` bad set of the empty fault path of the level `0` is empty. -/
theorem jbadToW_zero_empty : jbadToW (compMagic A M F) 0 ∅ = ∅ :=
  image_empty _

/-- The empty fault path of the level `0` has no bad leaves. -/
theorem leafBad_zero_empty : leafBad A M F 0 ∅ = ∅ := by
  ext r
  simp only [leafBad, mem_filter, mem_univ, true_and, jbadToW_zero_empty]
  exact iff_of_false (notMem_empty _) (notMem_empty _)

/-- **The ideal effects are the Gram matrices of the ideal runs of the level `0`.** -/
theorem gR_eq_gBW_idealM (κ' κ : (compW A M F).C.L → Bool) :
    gR A M F κ' κ = gBW A M F κ' 0 (idealM ((lvn A M F 0).slice κ'))
      (idealM ((lvn A M F 0).slice κ')) κ := by
  ext y y'
  exact (star_bv_dot_mulVec_bv _ y y').symm.trans (gram_ideal_zero κ' κ (bv y) (bv y')).symm

/-- **A live raw Heisenberg operator multiplies each ideal effect by its character.** -/
theorem heisR_mul_gR (κ' a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) (κ : (compW A M F).C.L → Bool) :
    heisR A M F κ' a * gR A M F κ' κ = (chiR a κ : ℂ) • gR A M F κ' κ := by
  rw [gR_eq_gBW_idealM]
  refine heisR_mul_gBW_of_commute A M F κ' 0 (Φ := ∅)
    (by rw [jbadToW_zero_empty]; exact empty_subset _) (idealM_mem_frames _ _) a ha
    (fun P hP => ?_) κ
  have h1 : P.1 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).1
  have h2 : P.2 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).2
  rw [h1, h2, pmat_zero_zero, Matrix.mul_one, Matrix.one_mul]

/-- **The raw Heisenberg operator of a dead character vanishes.** -/
theorem heisR_eq_zero (κ' a : (compW A M F).C.L → Bool)
    (hW : ((lv0 A M F).slice κ').heis 0 a = none) : heisR A M F κ' a = 0 := by
  unfold heisR
  rw [hW]
  simp [pmatO]

/-- **The raw Heisenberg operator of a live character does not vanish.** -/
theorem heisR_ne_zero (κ' a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) : heisR A M F κ' a ≠ 0 := by
  intro h
  have h1 := (heisR_live A M F κ' a ha).2.2
  rw [h, Matrix.zero_mul] at h1
  exact zero_ne_one h1

/-- **The raw Heisenberg operators are multiplicative on the live characters.** -/
theorem heisR_add (κ' a b : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) :
    heisR A M F κ' (a + b) = heisR A M F κ' a * heisR A M F κ' b := by
  rw [← sum_chiR_gR A M F κ' (a + b), ← sum_chiR_gR A M F κ' b, Matrix.mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [Matrix.mul_smul, heisR_mul_gR A M F κ' a ha κ, smul_smul, chiR_comm (a + b), chiR_add,
    chiR_comm κ a, chiR_comm κ b, Complex.ofReal_mul, mul_comm]

/-! ### Covariance off the bad leaves -/

/-- **Covariance of the Gram matrices**: for a path of the level `0` from the raw frame `u`
avoiding the level-`0` bad sets of both runs, with record flip `t`, conjugating the Gram
matrix at `κ` by `X^{u.1} Z^{u.2}` gives the Gram matrix at `κ + t`. -/
theorem conj_gBW (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (κ : (compW A M F).C.L → Bool) :
    (pmat u.1 u.2)ᴴ * gBW A M F κ' n N N' κ * pmat u.1 u.2 =
      gBW A M F κ' n N N' (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  ext y y'
  rw [conj_apply_bv, ← gram_eq_gBW, gramW_pmat A M F κ' hpath n hΦ hN hN']
  rfl

/-- **Covariance of the raw Heisenberg operators**: for a path of the level `0` from the raw
frame `u` with record flip `t`, conjugating `W_a` by `X^{u.1} Z^{u.2}` multiplies it by
`χ_a(t)`. -/
theorem conj_heisR (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (a : (compW A M F).C.L → Bool) :
    (pmat u.1 u.2)ᴴ * heisR A M F κ' a * pmat u.1 u.2 =
      (chiR a (regRec (lv0 A M F).B.prog Fl) : ℂ) • heisR A M F κ' a := by
  rw [← sum_chiR_gR A M F κ' a]
  refine conj_sum_chiR _ (fun κ => ?_) a
  rw [gR_eq_gBW_idealM, gR_eq_gBW_idealM]
  exact conj_gBW A M F κ' hpath 0 (Φ := ∅) (Φ' := ∅)
    (by rw [jbadToW_zero_empty, union_self]; exact empty_subset _) (idealM_mem_frames _ _)
    (idealM_mem_frames _ _) κ

-- The conjugation signs of `B̂ a` and `W_a` agree for every character; liveness is not needed.
set_option linter.unusedVariables false in
/-- **The Fourier coefficient of a live character, times its Heisenberg operator, acts on the
union of the bad leaves.** -/
theorem isLocalMat_sum_chiR_gBW_mul_heisR (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) :
    IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ')
      ((∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ) * heisR A M F κ' a) := by
  refine isLocalMat_of_conj fun u hu => ?_
  obtain ⟨wf, Fl, hp⟩ := exists_spath_off A M F κ' (union_subset hΦ hΦ') u fun r hr =>
    hu r (mem_leafBad_union A M F hr)
  have hB := conj_sum_chiR (pmat u.1 u.2) (fun κ => conj_gBW A M F κ' hp n subset_rfl hN hN' κ) a
  have hW := conj_heisR A M F κ' hp a
  calc (pmat u.1 u.2)ᴴ * ((∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ) * heisR A M F κ' a) *
        pmat u.1 u.2 = ((pmat u.1 u.2)ᴴ * (∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ) *
          pmat u.1 u.2) * ((pmat u.1 u.2)ᴴ * heisR A M F κ' a * pmat u.1 u.2) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (pmat u.1 u.2) (pmat u.1 u.2)ᴴ, pmat_mul_conjTranspose_self,
          Matrix.one_mul]
    _ = _ := by
        rw [hB, hW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          chiR_mul_self, Complex.ofReal_one, one_smul]

-- SKEL unit=g15.rw_coarse size=L route=Z_a constant on the classes of the characters off S
-- (heisR_mul_gBW_of_commute), the Pauli average on S, Fourier inversion eq_of_chiR_smul
/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad
leaves). For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are
operators `X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_rw (κ' : (compW A M F).C.L → Bool) (n : ℕ)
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
