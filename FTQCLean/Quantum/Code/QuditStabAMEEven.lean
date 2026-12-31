/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditStabAME
import FTQCLean.Stabilizer.EvenField

/-!
# Even-Characteristic Self-Dual Stabilizer AME States: `AME(10, 4)`, `AME(9, 4)`, `AME(10, 8)`

We extend the self-dual Hermitian-unitary MDS stabilizer construction from odd prime dimensions
(`FTQCLean/Quantum/Code/QuditStabAME.lean`) to finite fields of characteristic `2` (`GF(2^m)`),
via `EvenFieldStabCode.ofIsotropicF` and Artin–Schreier quadratic extensions
`K[t]/(t² + t + c) ≅ 𝔽_{q²}` (`q = 2^m`).

## Main results

* `EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF`: every `|ι|`-dimensional `F`-isotropic
  subspace `W ≤ Symp ι F` (`F` a finite field of characteristic `2`) of minimum symplectic weight
  at least `d'` yields a pure `((|ι|, 1, d'))_{|F|}` quantum state (`QCode.IsQuditPure d'`).
* `EvenFieldStabCode.exists_selfDualSympF_pred`: stabilizer puncturing reduces a self-dual
  `F`-isotropic `[[n + 1, 0, d' + 1]]_{|F|}` subspace (`d' ≥ 1`) to `[[n, 0, d']]_{|F|}`.
* `QuditStabAME.exists_selfDualSympF_of_artinSchreierMDS`: any `k × k` Hermitian-unitary MDS
  matrix `M` over `ArtinSchreier K c ≅ 𝔽_{q²}` (`M M† = I_k`, all nonempty square submatrices
  invertible) yields a self-dual `K`-isotropic `[[2k, 0, k + 1]]_{|K|}` subspace.
* `QCode.exists_ame_ten_ququart`: **`AME(10, 4)`** (`((10, 1, 6))_4`) via the symmetric circulant
  Hermitian self-dual `[10, 5, 6]_{16}` MDS code `(1, t, ωt, ωt, t)` over `𝔽₄[t]/(t² + t + ω)`.
* `QCode.exists_ame_nine_ququart`: **`AME(9, 4)`** (`((9, 1, 5))_4`) by puncturing `AME(10, 4)`.
* `QCode.exists_ame_ten_quooct`: **`AME(10, 8)`** (`((10, 1, 6))_8`) via the symmetric circulant
  Hermitian self-dual `[10, 5, 6]_{64}` MDS code over `𝔽₈[t]/(t² + t + 1)`.
* `QCode.exists_ame_nine_of_mod_four_ne_two` and `QCode.exists_ame_ten_of_mod_four_ne_two`:
  **existence of `AME(9, d)` and `AME(10, d)` for every `d ≥ 3` with `d % 4 ≠ 2`** (all odd
  `d ≥ 3` and all multiples of `4`), combining the `d = 4, 8` and odd-`d` constructions with
  tensor-product closure `QCode.exists_isQuditPure_mul`.

## References

* M. Grassl and M. Rötteler, *Quantum MDS codes over small fields*, ISIT 2015, 1104–1108.
* F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733, Table 1 & §III.
-/

open scoped BigOperators Matrix
open Finset Module

namespace EvenFieldStabCode

/-! ### Self-dual `GF(2^m)` stabilizer purity bridge and puncturing -/

private theorem projMatrix_span_singleton_gen {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : α → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (Submodule.span ℂ {ψ} : QCode α).projMatrix = Matrix.vecMulVec ψ (star ψ) := by
  let Q : QCode α := Submodule.span ℂ {ψ}
  apply Matrix.ext_of_mulVec_single
  intro s
  have hmem : ∀ w : α → ℂ, Q.projMatrix *ᵥ w = (star ψ ⬝ᵥ w) • ψ := fun w => by
    have hdecomp : w = (star ψ ⬝ᵥ w) • ψ + (w - (star ψ ⬝ᵥ w) • ψ) := by abel
    have h1 : Q.projMatrix *ᵥ ((star ψ ⬝ᵥ w) • ψ) = (star ψ ⬝ᵥ w) • ψ :=
      Q.projMatrix_mulVec_of_mem (Submodule.smul_mem Q _ (Submodule.subset_span rfl))
    have h2 : Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ) = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (Q.projMatrix_mulVec_mem (w - (star ψ ⬝ᵥ w) • ψ))
      have hdot0 : star ψ ⬝ᵥ (Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ)) = 0 := by
        rw [Q.star_dotProduct_projMatrix_mulVec (Submodule.subset_span rfl),
          dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one, sub_self]
      rw [← hc, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot0
      rw [← hc, hdot0, zero_smul]
    conv_lhs => rw [hdecomp]
    rw [Matrix.mulVec_add, h1, h2, add_zero]
  rw [hmem]
  funext t
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

private theorem exists_unit_span_eq {α : Type*} [Fintype α]
    {Q : QCode α} (h1 : finrank ℂ Q = 1) :
    ∃ ψ : α → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ Submodule.span ℂ {ψ} = Q := by
  obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.1 h1
  have hv_sum : star v.val ⬝ᵥ v.val = ((∑ i : α, ‖v.val i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Pi.star_apply, Complex.conj_mul', ← Complex.ofReal_pow]
  have hv_pos : 0 < (star v.val ⬝ᵥ v.val).re := by
    rw [hv_sum, Complex.ofReal_re]
    have hne : ∃ i : α, v.val i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (Subtype.ext (funext h))
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi₀) 2⟩
  have hv_real : star v.val ⬝ᵥ v.val = ((star v.val ⬝ᵥ v.val).re : ℂ) := by
    rw [hv_sum, Complex.ofReal_re]
  set r : ℝ := Real.sqrt (star v.val ⬝ᵥ v.val).re
  have hr_pos : 0 < r := Real.sqrt_pos.2 hv_pos
  let ψ : α → ℂ := ((r : ℂ)⁻¹) • v.val
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    dsimp only [ψ]
    rw [Pi.star_def, show (fun i => star (((r : ℂ)⁻¹ • v.val) i)) =
        star ((r : ℂ)⁻¹) • star v.val by funext i; simp [star_mul']]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hv_real]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hv_pos.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hv_pos.ne')
  refine ⟨ψ, hnorm, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Q.smul_mem _ v.property
  · intro w hw
    obtain ⟨c, hc⟩ := hvspan ⟨w, hw⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c * (r : ℂ), ?_⟩
    have hcw : c • v.val = w := congrArg Subtype.val hc
    rw [← hcw]
    dsimp only [ψ]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr_pos.ne'), mul_one]

/-- Every self-dual `F`-isotropic subspace `W ≤ Symp ι F` (`F` a finite field of characteristic
`2`) of minimum symplectic weight at least `d'` produces a pure `((|ι|, 1, d'))_{|F|}` quantum
code (`QCode.IsQuditPure d'`). -/
theorem exists_isQuditPure_of_selfDualSympF
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule F (Symp ι F))
    (hiso : Symp.IsIsotropic W)
    (hdim : finrank F W = Fintype.card ι)
    {d' : ℕ} (hwt : ∀ v ∈ W, v ≠ 0 → d' ≤ Symp.weight v) :
    ∃ Q : QCode (ι → ZMod (Fintype.card F)), finrank ℂ Q = 1 ∧ Q.IsQuditPure d' := by
  classical
  have : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
  let S : EvenFieldStabCode F ι := ofIsotropicF W hiso
  have hrank : S.rank = finrank (ZMod 2) F * Fintype.card ι := by
    rw [EvenFieldStabCode.rank, hat_ofIsotropicF]
    have hmul := Module.finrank_mul_finrank (ZMod 2) F W
    rw [hdim] at hmul
    exact hmul.symm
  have hfin1 : finrank ℂ S.codeSpace = 1 := by
    have h := S.finrank_codeSpace.2
    rw [hrank, Nat.sub_self, pow_zero] at h
    exact h
  have hcardS : Nat.card S = Fintype.card F ^ Fintype.card ι := by
    have h := S.finrank_codeSpace_mul_card
    rw [hfin1, one_mul] at h
    exact h
  obtain ⟨ψ₀, hnorm₀, hspan₀⟩ := exists_unit_span_eq hfin1
  have hproj : S.projector = Matrix.vecMulVec ψ₀ (star ψ₀) := by
    rw [S.projector_eq_projMatrix, ← hspan₀, projMatrix_span_singleton_gen hnorm₀]
  let e : ZMod (Fintype.card F) ≃ F := Fintype.equivOfCardEq (ZMod.card _)
  let ψ : (ι → ZMod (Fintype.card F)) → ℂ := fun x => ψ₀ (fun i => e (x i))
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    let eAll : (ι → ZMod (Fintype.card F)) ≃ (ι → F) := Equiv.arrowCongr (Equiv.refl ι) e
    have heq : star ψ ⬝ᵥ ψ = star ψ₀ ⬝ᵥ ψ₀ := by
      simp only [dotProduct, Pi.star_apply, ψ]
      exact Fintype.sum_equiv eAll _ _ fun _ => rfl
    rw [heq, hnorm₀]
  refine ⟨Submodule.span ℂ {ψ}, finrank_span_singleton fun h0 => by simp [h0] at hnorm, ?_⟩
  rw [QCode.isQuditPure_span_singleton_iff_isUniformMarginal hnorm]
  intro T hT r r'
  let mergeF : ({i // i ∈ T} → F) → ({i // i ∉ T} → F) → (ι → F) :=
    fun a b i => if h : i ∈ T then a ⟨i, h⟩ else b ⟨i, h⟩
  let rF : {i // i ∈ T} → F := fun i => e (r i)
  let rF' : {i // i ∈ T} → F := fun i => e (r' i)
  let eExt : ({i // i ∉ T} → ZMod (Fintype.card F)) ≃ ({i // i ∉ T} → F) :=
    Equiv.arrowCongr (Equiv.refl _) e
  have hmerge : ∀ (x : {i // i ∈ T} → ZMod (Fintype.card F))
      (c : {i // i ∉ T} → ZMod (Fintype.card F)),
      (fun i => e (QCode.mergeCfg T x c i)) = mergeF (fun i => e (x i)) (eExt c) := by
    intro x c; funext i; by_cases hi : i ∈ T <;> simp [QCode.mergeCfg, mergeF, hi, eExt]
  have hstep1 :
      (∑ c : {i // i ∉ T} → ZMod (Fintype.card F),
        ψ (QCode.mergeCfg T r c) * star (ψ (QCode.mergeCfg T r' c))) =
      ∑ cF : {i // i ∉ T} → F, S.projector (mergeF rF cF) (mergeF rF' cF) := by
    rw [Fintype.sum_equiv eExt _ (fun cF => S.projector (mergeF rF cF) (mergeF rF' cF)) fun c => ?_]
    dsimp only [ψ]
    rw [hmerge r c, hmerge r' c, hproj, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hstep1]
  simp only [EvenFieldStabCode.projector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.mul_sum, hcardS]
  rw [Finset.sum_comm]
  -- Every non-identity stabilizer element `P ∈ S` has partial trace `0` over `Tᶜ`.
  have hP_zero : ∀ P : EvenFieldPauli F ι, P ∈ S → P ≠ 1 →
      ∑ cF : {i // i ∉ T} → F, EvenFieldPauli.toMatrix P (mergeF rF cF) (mergeF rF' cF) = 0 := by
    intro P hPS hP1
    have hvW : P.toSymp ∈ W := by
      have : P.toSymp ∈ S.hat := EvenFieldStabCode.toSymp_mem_hat hPS
      rwa [hat_ofIsotropicF, Submodule.restrictScalars_mem] at this
    have hv0 : P.toSymp ≠ 0 := fun h0 => hP1 (S.eq_one_of_toSymp_eq_zero hPS h0)
    have hge : d' ≤ Symp.weight P.toSymp := hwt P.toSymp hvW hv0
    have hnot_sub : ¬ Symp.support P.toSymp ⊆ T := fun hsub => by
      have := Finset.card_le_card hsub
      exact absurd (hge.trans this) (not_le.2 hT)
    obtain ⟨i₀, hi₀_supp, hi₀_notT⟩ := Finset.not_subset.1 hnot_sub
    rw [Symp.mem_support] at hi₀_supp
    by_cases hx0 : P.x i₀ ≠ 0
    · refine Finset.sum_eq_zero fun cF _ => ?_
      rw [GenPauli.toMatrix_apply]
      split_ifs with heq
      · exfalso
        have h := congrFun heq i₀
        simp only [mergeF, hi₀_notT, ↓reduceDIte, Pi.add_apply] at h
        exact hx0
          (by simpa using (add_left_cancel (a := cF ⟨i₀, hi₀_notT⟩) (by simpa using h)).symm)
      · rfl
    · push Not at hx0
      have hz0 : P.z i₀ ≠ 0 := hi₀_supp.resolve_left (by change ¬ P.x i₀ ≠ 0; exact not_not.2 hx0)
      let eSplit : ({i // i ∉ T} → F) ≃ F × ({j : {i // i ∉ T} // j.val ≠ i₀} → F) :=
        { toFun := fun c => (c ⟨i₀, hi₀_notT⟩, fun j => c j.val)
          invFun := fun p j => if h : j.val = i₀ then p.1 else p.2 ⟨j, h⟩
          left_inv := fun c => by
            funext j
            by_cases h : j.val = i₀
            · dsimp only
              rw [dite_eq_left h]
              congr 1
              exact Subtype.ext h.symm
            · simp [h]
          right_inv := fun p => by
            ext
            · simp
            · rename_i j; simp [j.property] }
      rw [Fintype.sum_equiv eSplit _ (fun p =>
        EvenFieldPauli.toMatrix P (mergeF rF (eSplit.symm p)) (mergeF rF' (eSplit.symm p)))
        (fun c => by rw [eSplit.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun cRest _ => ?_
      let ψTr : AddChar F ℂ := Pauli.phaseChar.compAddMonoidHom
        (F2.toPhase.comp (Algebra.trace (ZMod 2) F).toAddMonoidHom)
      have hprim : ψTr.IsPrimitive := EvenFieldPauli.isPrimitive_phaseChar_trace F
      have hcond_indep : ∀ y : F,
          (mergeF rF (eSplit.symm (y, cRest)) = mergeF rF' (eSplit.symm (y, cRest)) + P.x) ↔
          (mergeF rF (eSplit.symm (0, cRest)) = mergeF rF' (eSplit.symm (0, cRest)) + P.x) := by
        intro y
        constructor <;> intro h <;> funext j <;> by_cases hjT : j ∈ T
        · have := congrFun h j; simpa [mergeF, hjT] using this
        · by_cases hji : j = i₀
          · subst hji; simp [mergeF, hi₀_notT, eSplit, hx0]
          · have := congrFun h j; simpa [mergeF, hjT, eSplit, hji] using this
        · have := congrFun h j; simpa [mergeF, hjT] using this
        · by_cases hji : j = i₀
          · subst hji; simp [mergeF, hi₀_notT, eSplit, hx0]
          · have := congrFun h j; simpa [mergeF, hjT, eSplit, hji] using this
      by_cases hcond :
          mergeF rF (eSplit.symm (0, cRest)) = mergeF rF' (eSplit.symm (0, cRest)) + P.x
      · have hfactor : ∀ y : F,
            EvenFieldPauli.toMatrix P (mergeF rF (eSplit.symm (y, cRest)))
              (mergeF rF' (eSplit.symm (y, cRest))) =
            (Pauli.phaseChar P.phase *
              ψTr (P.z ⬝ᵥ mergeF rF' (eSplit.symm (0, cRest)))) * ψTr (P.z i₀ * y) := by
          intro y
          rw [GenPauli.toMatrix_apply, ite_eq_left ((hcond_indep y).2 hcond)]
          change Pauli.phaseChar P.phase * ψTr (P.z ⬝ᵥ mergeF rF' (eSplit.symm (y, cRest))) = _
          rw [mul_assoc, ← AddChar.map_add_eq_mul]
          congr 2
          simp only [dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h0 : mergeF rF' (eSplit.symm (0, cRest)) i₀ = 0 := by
            simp [mergeF, hi₀_notT, eSplit]
          have hy : mergeF rF' (eSplit.symm (y, cRest)) i₀ = y := by
            simp [mergeF, hi₀_notT, eSplit]
          have hrest : ∑ j ∈ Finset.univ.erase i₀,
              P.z j * mergeF rF' (eSplit.symm (y, cRest)) j =
              ∑ j ∈ Finset.univ.erase i₀,
              P.z j * mergeF rF' (eSplit.symm (0, cRest)) j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i₀ := (Finset.mem_erase.1 hj).1
            by_cases hjT : j ∈ T <;> simp [mergeF, hjT, eSplit, hji]
          rw [h0, hy, hrest, mul_zero, zero_add, add_comm]
        simp_rw [hfactor, ← Finset.mul_sum]
        have hsum0 : ∑ y : F, ψTr (P.z i₀ * y) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (hprim hz0)
        rw [hsum0, mul_zero]
      · refine Finset.sum_eq_zero fun y _ => ?_
        rw [GenPauli.toMatrix_apply, ite_eq_right (mt (hcond_indep y).1 hcond)]
  rw [Finset.sum_eq_single (1 : EvenFieldPauli F ι)]
  · simp only [map_one, Matrix.one_apply]
    have hiff_eq : ∀ cF : {i // i ∉ T} → F, mergeF rF cF = mergeF rF' cF ↔ r = r' := by
      intro cF
      constructor
      · intro h
        funext i
        apply e.injective
        have := congrFun h i.val
        simpa [mergeF, i.property, rF, rF'] using this
      · intro h
        subst h
        rfl
    simp_rw [hiff_eq]
    by_cases hrr : r = r'
    · simp only [hrr, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_coe, nsmul_eq_mul, mul_one]
      have hd0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
      have hsub : Fintype.card ι - T.card + T.card = Fintype.card ι := Nat.sub_add_cancel hle
      push_cast
      calc ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
            (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card)
          = ((Fintype.card F : ℂ) ^ (Fintype.card ι - T.card + T.card))⁻¹ *
            (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card) := by rw [hsub]
        _ = ((Fintype.card F : ℂ) ^ T.card)⁻¹ *
            (((Fintype.card F : ℂ) ^ (Fintype.card ι - T.card))⁻¹ *
              (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card)) := by
            rw [pow_add, mul_inv, mul_comm (((Fintype.card F : ℂ) ^ _)⁻¹), mul_assoc]
        _ = ((Fintype.card F : ℂ) ^ T.card)⁻¹ := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ hd0), mul_one]
    · simp [hrr]
  · intro P hPS hP1
    exact hP_zero P (Finset.mem_filter.1 hPS).2 hP1
  · intro h1
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, S.toSubgroup.one_mem⟩) h1

/-- Reindexing sites along `e : ι ≃ κ` preserves self-dual `F`-isotropic subspaces and their
minimum symplectic weight. -/
theorem exists_selfDualSympF_equiv {F : Type*} [Field F] [DecidableEq F]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (W : Submodule F (Symp ι F))
    (hiso : Symp.IsIsotropic W) (hdim : finrank F W = Fintype.card ι)
    {d' : ℕ} (hwt : ∀ v ∈ W, v ≠ 0 → d' ≤ Symp.weight v) :
    ∃ W' : Submodule F (Symp κ F),
      Symp.IsIsotropic W' ∧ finrank F W' = Fintype.card κ ∧
      ∀ v ∈ W', v ≠ 0 → d' ≤ Symp.weight v := by
  classical
  let φ : Symp ι F ≃ₗ[F] Symp κ F :=
    LinearEquiv.funCongrLeft F F (Equiv.sumCongr e.symm e.symm)
  have hφ_inl : ∀ (v : Symp ι F) (k : κ), φ v (Sum.inl k) = v (Sum.inl (e.symm k)) :=
    fun _ _ => rfl
  have hφ_inr : ∀ (v : Symp ι F) (k : κ), φ v (Sum.inr k) = v (Sum.inr (e.symm k)) :=
    fun _ _ => rfl
  have hform : ∀ u v : Symp ι F, Symp.form (φ u) (φ v) = Symp.form u v := by
    intro u v
    simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, hφ_inl, hφ_inr]
    rw [e.symm.sum_comp (fun i => u (Sum.inr i) * v (Sum.inl i)),
      e.symm.sum_comp (fun i => u (Sum.inl i) * v (Sum.inr i))]
  have hweight : ∀ v : Symp ι F, Symp.weight (φ v) = Symp.weight v := by
    intro v
    simp only [Symp.weight, Symp.support]
    refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_inl, hφ_inr] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h; exact e.symm.injective h
    · intro i hi
      refine ⟨e i, ?_, e.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ_inl, hφ_inr,
        e.symm_apply_apply] at hi ⊢
      exact hi
  refine ⟨W.map φ.toLinearMap, ?_, ?_, ?_⟩
  · rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, hform]
    exact Symp.isIsotropic_iff.1 hiso u hu v hv
  · rw [LinearEquiv.finrank_map_eq, hdim, Fintype.card_congr e]
  · rintro _ ⟨u, hu, rfl⟩ hne
    rw [LinearEquiv.coe_toLinearMap, hweight]
    exact hwt u hu (fun h0 => hne (by simp [h0]))

/-- **Stabilizer puncturing over any finite field `F`**: measuring the last qudit in the
computational basis turns a self-dual `F`-isotropic `[[n + 1, 0, d' + 1]]` subspace (`d' ≥ 1`)
into a self-dual `F`-isotropic `[[n, 0, d']]` subspace on `Fin n`. -/
theorem exists_selfDualSympF_pred {F : Type*} [Field F] [DecidableEq F]
    {n d' : ℕ} (hd : 1 ≤ d')
    (W : Submodule F (Symp (Fin (n + 1)) F))
    (hiso : Symp.IsIsotropic W)
    (hdim : finrank F W = n + 1)
    (hwt : ∀ v ∈ W, v ≠ 0 → d' + 1 ≤ Symp.weight v) :
    ∃ W' : Submodule F (Symp (Fin n) F),
      Symp.IsIsotropic W' ∧ finrank F W' = n ∧
      ∀ v ∈ W', v ≠ 0 → d' ≤ Symp.weight v := by
  classical
  have hdual_eq : Symp.dual W = W := by
    have hsum := Symp.finrank_add_finrank_dual W
    rw [Fintype.card_fin] at hsum
    have hdual_dim : finrank F W = finrank F (Symp.dual W) := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hiso hdual_dim).symm
  let ev : W →ₗ[F] F := (LinearMap.proj (Fin.last n)).comp (Symp.x.comp W.subtype)
  let W₀ : Submodule F W := LinearMap.ker ev
  have hev_ne : ∃ w : W, ev w ≠ 0 := by
    by_contra h
    push Not at h
    let e : Symp (Fin (n + 1)) F := Symp.mk 0 (Pi.single (Fin.last n) 1)
    have he_dual : e ∈ Symp.dual W := by
      rw [Symp.mem_dual']
      intro v hv
      have hvx : v (Sum.inl (Fin.last n)) = 0 := h ⟨v, hv⟩
      rw [Symp.form_apply]
      simp only [e, Symp.z_mk, dotProduct, Symp.x_apply]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [hvx]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have heW : e ∈ W := hdual_eq ▸ he_dual
    have he0 : e ≠ 0 := fun h0 => by
      have := congrArg (fun v => Symp.z v (Fin.last n)) h0
      simp [e] at this
    have hsupp : Symp.support e ⊆ {Fin.last n} := by
      intro i hi
      rw [Finset.mem_singleton]
      rw [Symp.mem_support] at hi
      by_contra hne
      simp [e, Pi.single_eq_of_ne hne] at hi
    have hle1 : Symp.weight e ≤ 1 := (Finset.card_le_card hsupp).trans (by simp)
    have hge := hwt e heW he0
    omega
  have hrange_top : LinearMap.range ev = ⊤ := by
    obtain ⟨w, hw⟩ := hev_ne
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨(c * (ev w)⁻¹) • w, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw]⟩
  have hdimW₀ : finrank F W₀ = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hrange_top, finrank_top, Module.finrank_self, hdim] at hrn
    change finrank F (LinearMap.ker ev) = n
    omega
  let proj : Symp (Fin (n + 1)) F →ₗ[F] Symp (Fin n) F :=
    LinearMap.funLeft F F (Sum.map Fin.castSucc Fin.castSucc)
  let f : W₀ →ₗ[F] Symp (Fin n) F := proj.comp (W.subtype.comp W₀.subtype)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have huW0 : u.val.val ≠ 0 := fun h0 => hu0 (Subtype.ext (Subtype.ext h0))
    have hsupp : Symp.support u.val.val ⊆ {Fin.last n} := by
      intro j hj
      rw [Finset.mem_singleton]
      revert hj
      refine Fin.lastCases (fun _ => rfl) (fun i hj => ?_) j
      exfalso
      have hx0 : u.val.val (Sum.inl i.castSucc) = 0 := congrFun hu (Sum.inl i)
      have hz0 : u.val.val (Sum.inr i.castSucc) = 0 := congrFun hu (Sum.inr i)
      rw [Symp.mem_support] at hj
      exact hj.elim (fun h => h hx0) (fun h => h hz0)
    have hle1 : Symp.weight u.val.val ≤ 1 := (Finset.card_le_card hsupp).trans (by simp)
    have hge := hwt u.val.val u.val.property huW0
    omega
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hux : Symp.x u.val.val (Fin.last n) = 0 := u.property
    have hvx : Symp.x v.val.val (Fin.last n) = 0 := v.property
    have hform0 : Symp.form u.val.val v.val.val = 0 :=
      Symp.isIsotropic_iff.1 hiso u.val.val u.val.property v.val.val v.val.property
    rw [← hform0]
    simp only [Symp.form_apply, dotProduct, Fin.sum_univ_castSucc, f, proj,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.funLeft_apply,
      Symp.x_apply, Symp.z_apply, Sum.map_inl, Sum.map_inr]
    rw [Symp.x_apply] at hux hvx
    rw [hux, hvx]
    ring
  · rw [LinearMap.finrank_range_of_inj hfinj, hdimW₀]
  · rintro _ ⟨u, rfl⟩ hne
    have hu0 : u.val.val ≠ 0 := fun h0 =>
      hne (by rw [show u = 0 from Subtype.ext (Subtype.ext h0), map_zero])
    have hge := hwt u.val.val u.val.property hu0
    have hsupp : Symp.support u.val.val ⊆
        (Symp.support (f u)).image Fin.castSucc ∪ {Fin.last n} := by
      intro j hj
      revert hj
      refine Fin.lastCases (fun _ => by simp) (fun i hj => ?_) j
      rw [Finset.mem_union]
      left
      refine Finset.mem_image.2 ⟨i, ?_, rfl⟩
      rw [Symp.mem_support] at hj ⊢
      exact hj
    have hcard : Symp.weight u.val.val ≤ Symp.weight (f u) + 1 := by
      calc Symp.weight u.val.val
          ≤ ((Symp.support (f u)).image Fin.castSucc ∪ {Fin.last n}).card :=
            Finset.card_le_card hsupp
        _ ≤ ((Symp.support (f u)).image Fin.castSucc).card + ({Fin.last n} : Finset _).card :=
            Finset.card_union_le _ _
        _ ≤ Symp.weight (f u) + 1 := by
            rw [Finset.card_singleton]; gcongr; exact Finset.card_image_le
    omega

end EvenFieldStabCode

namespace QuditStabAME

/-! ### Artin–Schreier quadratic extension `K[t]/(t² + t + c)` in characteristic `2` -/

/-- Elements of the Artin–Schreier extension `K[t]/(t² + t + c)`, stored as `re + im · t`. -/
@[ext]
structure ArtinSchreier (K : Type*) (c : K) where
  re : K
  im : K
deriving DecidableEq

namespace ArtinSchreier

variable {K : Type*} {c : K}

section Ring

variable [CommRing K]

instance : Zero (ArtinSchreier K c) := ⟨⟨0, 0⟩⟩
instance : One (ArtinSchreier K c) := ⟨⟨1, 0⟩⟩
instance : Add (ArtinSchreier K c) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (ArtinSchreier K c) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (ArtinSchreier K c) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (ArtinSchreier K c) :=
  ⟨fun x y => ⟨x.re * y.re + c * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
instance : SMul K (ArtinSchreier K c) := ⟨fun a x => ⟨a * x.re, a * x.im⟩⟩

/-- Frobenius conjugation `a + b t ↦ (a + b) + b t` (`t ↦ t + 1`). -/
def conj (x : ArtinSchreier K c) : ArtinSchreier K c := ⟨x.re + x.im, x.im⟩

/-- Field norm `N(a + b t) = a² + a b + c b² ∈ K`. -/
def norm (x : ArtinSchreier K c) : K := x.re * x.re + x.re * x.im + c * x.im * x.im

@[simp] theorem zero_re : (0 : ArtinSchreier K c).re = 0 := rfl
@[simp] theorem zero_im : (0 : ArtinSchreier K c).im = 0 := rfl
@[simp] theorem one_re : (1 : ArtinSchreier K c).re = 1 := rfl
@[simp] theorem one_im : (1 : ArtinSchreier K c).im = 0 := rfl
@[simp] theorem add_re (x y : ArtinSchreier K c) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ArtinSchreier K c) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : ArtinSchreier K c) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : ArtinSchreier K c) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : ArtinSchreier K c) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ArtinSchreier K c) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : ArtinSchreier K c) :
    (x * y).re = x.re * y.re + c * x.im * y.im := rfl
@[simp] theorem mul_im (x y : ArtinSchreier K c) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
@[simp] theorem smul_re (a : K) (x : ArtinSchreier K c) : (a • x).re = a * x.re := rfl
@[simp] theorem smul_im (a : K) (x : ArtinSchreier K c) : (a • x).im = a * x.im := rfl
@[simp] theorem conj_re (x : ArtinSchreier K c) : x.conj.re = x.re + x.im := rfl
@[simp] theorem conj_im (x : ArtinSchreier K c) : x.conj.im = x.im := rfl

instance : CommRing (ArtinSchreier K c) where
  add_assoc a b d := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  mul_assoc a b d := by ext <;> (simp; ring)
  left_distrib a b d := by ext <;> (simp; ring)
  right_distrib a b d := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module K (ArtinSchreier K c) where
  one_smul x := by ext <;> simp
  mul_smul a₁ a₂ x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a₁ a₂ x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

def linearEquivProd : ArtinSchreier K c ≃ₗ[K] K × K where
  toFun x := (x.re, x.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ne_zero_iff (x : ArtinSchreier K c) : x ≠ 0 ↔ x.re ≠ 0 ∨ x.im ≠ 0 := by
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx (ArtinSchreier.ext h.1 h.2)
  · rintro (hr | hi) h
    · exact hr (by rw [h]; rfl)
    · exact hi (by rw [h]; rfl)

theorem sum_im {ι : Type*} (s : Finset ι) (f : ι → ArtinSchreier K c) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem conj_zero : conj (0 : ArtinSchreier K c) = 0 := by ext <;> simp

theorem conj_add (x y : ArtinSchreier K c) : conj (x + y) = conj x + conj y := by
  ext
  · simp; ring
  · simp

theorem conj_sum {ι : Type*} (s : Finset ι) (f : ι → ArtinSchreier K c) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conj_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conj_add, ih]

end Ring

section CharTwoField

variable [Field K] [CharP K 2]

theorem conj_mul (x y : ArtinSchreier K c) : conj (x * y) = conj x * conj y := by
  ext
  · simp only [conj_re, conj_im, mul_re, mul_im]
    ring
  · simp only [conj_im, conj_re, mul_im]
    have h1 : x.im * y.im + x.im * y.im = 0 := CharTwo.add_self_eq_zero _
    linear_combination -h1

theorem mul_conj_im (x y : ArtinSchreier K c) :
    (x * y.conj).im = x.im * y.re - x.re * y.im := by
  simp only [mul_im, conj_re, conj_im, CharTwo.sub_eq_add]
  have h2 : x.im * y.im + x.im * y.im = 0 := CharTwo.add_self_eq_zero _
  linear_combination h2

theorem norm_ne_zero (hc : ∀ a : K, a * a + a ≠ c) {x : ArtinSchreier K c} (hx : x ≠ 0) :
    norm x ≠ 0 := by
  intro hn
  by_cases hi : x.im = 0
  · have hre : x.re * x.re = 0 := by simpa [norm, hi] using hn
    exact hx (ArtinSchreier.ext (mul_self_eq_zero.1 hre) hi)
  · apply hc (x.re * x.im⁻¹)
    have h0 : (x.re * x.im⁻¹) * (x.re * x.im⁻¹) + x.re * x.im⁻¹ + c = 0 := by
      have hfac : (x.re * x.im⁻¹) * (x.re * x.im⁻¹) + x.re * x.im⁻¹ + c =
          norm x * (x.im⁻¹ * x.im⁻¹) := by
        dsimp only [norm]
        field_simp [hi]
      rw [hfac, hn, zero_mul]
    exact CharTwo.add_eq_zero.1 h0

@[instance_reducible]
def fieldOfIrred (hc : ∀ a : K, a * a + a ≠ c) : Field (ArtinSchreier K c) where
  __ := (inferInstance : CommRing (ArtinSchreier K c))
  inv := fun x => ⟨(x.re + x.im) * (norm x)⁻¹, x.im * (norm x)⁻¹⟩
  inv_zero := by
    change (⟨((0 : K) + 0) * (norm (0 : ArtinSchreier K c))⁻¹,
      0 * (norm (0 : ArtinSchreier K c))⁻¹⟩ : ArtinSchreier K c) = 0
    ext <;> simp
  mul_inv_cancel x hx := by
    have hn : norm x ≠ 0 := norm_ne_zero hc hx
    ext
    · change x.re * ((x.re + x.im) * (norm x)⁻¹) + c * x.im * (x.im * (norm x)⁻¹) = 1
      have hfac : x.re * ((x.re + x.im) * (norm x)⁻¹) + c * x.im * (x.im * (norm x)⁻¹) =
          norm x * (norm x)⁻¹ := by
        simp only [norm]; ring
      rw [hfac, mul_inv_cancel₀ hn]
    · change x.re * (x.im * (norm x)⁻¹) + x.im * ((x.re + x.im) * (norm x)⁻¹) +
          x.im * (x.im * (norm x)⁻¹) = 0
      have h1 : x.re * (x.im * (norm x)⁻¹) + x.re * (x.im * (norm x)⁻¹) = 0 :=
        CharTwo.add_self_eq_zero _
      have h2 : x.im * (x.im * (norm x)⁻¹) + x.im * (x.im * (norm x)⁻¹) = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination h1 + h2
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg ArtinSchreier.re h)⟩
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

end CharTwoField

end ArtinSchreier

/-! ### Hermitian-unitary MDS codes over `ArtinSchreier K c` → self-dual `K`-isotropic subspaces -/

/-- A `k × k` Hermitian-unitary MDS matrix `M` over `ArtinSchreier K c ≅ 𝔽_{q²}` (`M M† = I_k`,
all nonempty square submatrices invertible) yields a `2k`-dimensional self-dual `K`-isotropic
subspace of `Symp (Fin (2 * k)) K` with minimum symplectic weight at least `k + 1`. -/
theorem exists_selfDualSympF_of_artinSchreierMDS
    {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {c : K}
    (hc : ∀ a : K, a * a + a ≠ c) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (ArtinSchreier K c))
    (hunit : ∀ i j : Fin k, ∑ l : Fin k, M i l * (M j l).conj = if i = j then 1 else 0)
    (hmds : allSubmatrixDetNeZero M = true) :
    ∃ W : Submodule K (Symp (Fin (2 * k)) K),
      Symp.IsIsotropic W ∧ finrank K W = 2 * k ∧
      ∀ v ∈ W, v ≠ 0 → k + 1 ≤ Symp.weight v := by
  let encode : (Fin k → ArtinSchreier K c) → (Fin k ⊕ Fin k → ArtinSchreier K c) :=
    fun u => Sum.elim u (Mᵀ.mulVec u)
  let toSymp : (Fin k → ArtinSchreier K c) →ₗ[K] Symp (Fin k ⊕ Fin k) K :=
    { toFun := fun u => Symp.mk (fun t => (encode u t).re) (fun t => (encode u t).im)
      map_add' := fun u v => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j => simp [encode, Matrix.mulVec_add]
      map_smul' := fun a u => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j =>
          have hmul : ∀ i : Fin k, M i j * (a • u i) = a • (M i j * u i) := fun i => by
            ext <;> (simp; ring)
          have hsum : (Mᵀ.mulVec (a • u)) j = a • (Mᵀ.mulVec u) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, hmul]
            rw [Finset.smul_sum]
          simp [encode, hsum] }
  have hinj : Function.Injective toSymp := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have hre : (u i).re = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inl (Sum.inl i))
    have him : (u i).im = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inr (Sum.inl i))
    exact ArtinSchreier.ext hre him
  have hdim_dom : finrank K (Fin k → ArtinSchreier K c) = 2 * k := by
    have : Module.Finite K (ArtinSchreier K c) :=
      Module.Finite.equiv (ArtinSchreier.linearEquivProd (K := K) (c := c)).symm
    have h2 : finrank K (ArtinSchreier K c) = 2 := by
      rw [(ArtinSchreier.linearEquivProd (K := K) (c := c)).finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, h2, mul_comm]
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hherm : ∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, ArtinSchreier.conj_sum, ArtinSchreier.conj_mul]
      have hrhs : ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
            ∑ l : Fin k, (M l j).conj * (v l).conj =
          ∑ i : Fin k, u i * (v i).conj := by
        calc ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
                ∑ l : Fin k, (M l j).conj * (v l).conj
            = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k,
                u i * (v l).conj * (M i j * (M l j).conj) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj *
                ∑ j : Fin k, M i j * (M l j).conj := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj * (if i = l then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hunit i l]
          _ = ∑ i : Fin k, u i * (v i).conj := by
              refine Finset.sum_congr rfl fun i _ => by simp
      rw [hrhs]
      ext <;> simp [CharTwo.add_self_eq_zero]
    have him0 : (∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj).im = 0 := by
      rw [hherm, ArtinSchreier.zero_im]
    rw [ArtinSchreier.sum_im] at him0
    simp_rw [ArtinSchreier.mul_conj_im] at him0
    rw [Symp.form_apply]
    simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
      ← Finset.sum_sub_distrib]
    exact him0
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → k + 1 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    let S : Finset (Fin k) := Finset.univ.filter fun i => u i ≠ 0
    let T : Finset (Fin k) := Finset.univ.filter fun j => (Mᵀ.mulVec u) j ≠ 0
    have hwt_eq : Symp.weight (toSymp u) = S.card + T.card := by
      rw [Symp.weight, Symp.support]
      have hcard : (Finset.univ.filter fun t : Fin k ⊕ Fin k =>
          (toSymp u) (Sum.inl t) ≠ 0 ∨ (toSymp u) (Sum.inr t) ≠ 0).card =
          (Finset.univ.filter fun t : Fin k ⊕ Fin k => encode u t ≠ 0).card := by
        congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter]
        simp [toSymp, ArtinSchreier.ne_zero_iff]
      rw [hcard, Finset.card_filter, Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, S, T, Finset.card_filter]
      rfl
    rw [hwt_eq]
    by_contra hlt
    have hSpos : 1 ≤ S.card := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hTc_card : S.card ≤ Tᶜ.card := by
      have hsum : T.card + Tᶜ.card = k := by simp
      omega
    obtain ⟨R, hRTc, hRcard⟩ := Finset.exists_subset_card_eq hTc_card
    let cEmb : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let rEmb : Fin S.card ↪o Fin k := R.orderEmbOfFin hRcard
    have hsub_zero : (M.submatrix cEmb rEmb)ᵀ.mulVec (u ∘ cEmb) = 0 := by
      funext a
      have haR : rEmb a ∈ R := Finset.orderEmbOfFin_mem R hRcard a
      have haT : rEmb a ∉ T := Finset.mem_compl.1 (hRTc haR)
      have hv0 : (Mᵀ.mulVec u) (rEmb a) = 0 := by
        by_contra hne0
        exact haT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
      simp only [Pi.zero_apply]
      rw [← hv0]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_]
      · exact (Finset.sum_bij (fun (b : Fin S.card) _ => cEmb b)
          (fun b _ => Finset.orderEmbOfFin_mem S rfl b)
          (fun b₁ _ b₂ _ h => cEmb.injective h)
          (fun i hiS => by
            let eS := S.orderIsoOfFin rfl
            obtain ⟨b, hb⟩ := eS.surjective ⟨i, hiS⟩
            exact ⟨b, Finset.mem_univ _, congrArg Subtype.val hb⟩)
          fun _ _ => rfl)
      · have hui : u i = 0 := by
          by_contra hne0
          exact hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
        rw [hui, mul_zero]
    have hdet_ne : (M.submatrix cEmb rEmb)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact det_submatrix_ne_zero_of_allSubmatrixDetNeZero M hmds hSpos cEmb rEmb
        cEmb.strictMono rEmb.strictMono
    have hu_sub0 : u ∘ cEmb = 0 := by
      let _ : Field (ArtinSchreier K c) := ArtinSchreier.fieldOfIrred hc
      have hunitM : IsUnit (M.submatrix cEmb rEmb)ᵀ :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet_ne)
      obtain ⟨B, hB⟩ := hunitM
      rw [← hB] at hsub_zero
      have hmul := congrArg B.inv.mulVec hsub_zero
      rw [Matrix.mulVec_mulVec, B.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have h0mem : cEmb ⟨0, hSpos⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hSpos⟩
    have hne0 : u (cEmb ⟨0, hSpos⟩) ≠ 0 := (Finset.mem_filter.1 h0mem).2
    exact hne0 (congrFun hu_sub0 ⟨0, hSpos⟩)
  let eIdx : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    Fintype.equivOfCardEq (by simp [two_mul])
  obtain ⟨W', hiso', hdim', hwt'⟩ := EvenFieldStabCode.exists_selfDualSympF_equiv eIdx
    (LinearMap.range toSymp) hiso
    (by rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin,
      two_mul]) hwt
  exact ⟨W', hiso', by simpa using hdim', hwt'⟩

/-! ### Explicit finite fields `GF(4)` and `GF(8)` with `Field` and `Algebra (ZMod 2)` -/

/-- Explicit finite field `GF(4) = 𝔽₂[ω]/(ω² + ω + 1)` on `Fin 4`. -/
private structure EvenGF4 where
  val : Fin 4
  deriving DecidableEq

private instance : Fintype EvenGF4 :=
  Fintype.ofEquiv (Fin 4) ⟨EvenGF4.mk, EvenGF4.val, fun _ => rfl, fun _ => rfl⟩

private def egf4Add (a b : EvenGF4) : EvenGF4 :=
  ⟨⟨a.val.val ^^^ b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private def egf4MulVal : Fin 4 → Fin 4 → Fin 4
  | 0, _ => 0 | _, 0 => 0 | 1, b => b | a, 1 => a
  | 2, 2 => 3 | 2, 3 => 1 | 3, 2 => 1 | 3, 3 => 2 | _, _ => 0

private def egf4InvVal : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

private instance : Zero EvenGF4 := ⟨⟨0⟩⟩
private instance : One EvenGF4 := ⟨⟨1⟩⟩
private instance : Add EvenGF4 := ⟨egf4Add⟩
private instance : Neg EvenGF4 := ⟨id⟩
private instance : Sub EvenGF4 := ⟨egf4Add⟩
private instance : Mul EvenGF4 := ⟨fun a b => ⟨egf4MulVal a.val b.val⟩⟩
private instance : Inv EvenGF4 := ⟨fun a => ⟨egf4InvVal a.val⟩⟩

private instance : Field EvenGF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide
  sub_eq_add_neg _ _ := rfl
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  inv_zero := rfl
  mul_inv_cancel := by decide
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

private instance : CharP EvenGF4 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by decide)

private instance : Algebra (ZMod 2) EvenGF4 :=
  ZMod.algebra EvenGF4 2

/-- Explicit finite field `GF(8) = 𝔽₂[x]/(x³ + x + 1)` on `Fin 8`. -/
private structure EvenGF8 where
  val : Fin 8
  deriving DecidableEq

private instance : Fintype EvenGF8 :=
  Fintype.ofEquiv (Fin 8) ⟨EvenGF8.mk, EvenGF8.val, fun _ => rfl, fun _ => rfl⟩

private def egf8Add (a b : EvenGF8) : EvenGF8 :=
  ⟨⟨a.val.val ^^^ b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private def egf8Step (x : ℕ) : ℕ :=
  let y := x <<< 1
  if y >= 8 then y ^^^ 11 else y

private def egf8MulNat (a b : ℕ) : ℕ :=
  let r0 := if b &&& 1 == 1 then a else 0
  let a1 := egf8Step a
  let r1 := if b &&& 2 == 2 then r0 ^^^ a1 else r0
  let a2 := egf8Step a1
  if b &&& 4 == 4 then r1 ^^^ a2 else r1

private def egf8Mul (a b : EvenGF8) : EvenGF8 :=
  ⟨⟨egf8MulNat a.val.val b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private def egf8InvVal : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 4

private instance : Zero EvenGF8 := ⟨⟨0⟩⟩
private instance : One EvenGF8 := ⟨⟨1⟩⟩
private instance : Add EvenGF8 := ⟨egf8Add⟩
private instance : Neg EvenGF8 := ⟨id⟩
private instance : Sub EvenGF8 := ⟨egf8Add⟩
private instance : Mul EvenGF8 := ⟨egf8Mul⟩
private instance : Inv EvenGF8 := ⟨fun a => ⟨egf8InvVal a.val⟩⟩

private instance : Field EvenGF8 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide
  sub_eq_add_neg _ _ := rfl
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  inv_zero := rfl
  mul_inv_cancel := by decide
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

private instance : CharP EvenGF8 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by decide)

private instance : Algebra (ZMod 2) EvenGF8 :=
  ZMod.algebra EvenGF8 2

/-! ### Explicit `AME(10, 4)`, `AME(9, 4)`, and `AME(10, 8)` -/

private abbrev GF16AS := ArtinSchreier EvenGF4 ⟨2⟩

private def gf16Row5 : Fin 5 → GF16AS
  | 0 => ⟨⟨1⟩, ⟨0⟩⟩
  | 1 => ⟨⟨0⟩, ⟨1⟩⟩
  | 2 => ⟨⟨0⟩, ⟨2⟩⟩
  | 3 => ⟨⟨0⟩, ⟨2⟩⟩
  | 4 => ⟨⟨0⟩, ⟨1⟩⟩

private def gf16Mat5 : Matrix (Fin 5) (Fin 5) GF16AS :=
  fun i j => gf16Row5 ⟨(j.val + 5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem gf16_irred : ∀ a : EvenGF4, a * a + a ≠ ⟨2⟩ := by decide

private theorem gf16Mat5_unitary :
    ∀ i j : Fin 5, ∑ l : Fin 5, gf16Mat5 i l * (gf16Mat5 j l).conj = if i = j then 1 else 0 := by
  decide

private theorem gf16Mat5_mds : allSubmatrixDetNeZero gf16Mat5 = true := by
  decide +kernel

private theorem exists_selfDualSympF_ten_ququart :
    ∃ W : Submodule EvenGF4 (Symp (Fin 10) EvenGF4),
      Symp.IsIsotropic W ∧ finrank EvenGF4 W = 10 ∧
      ∀ v ∈ W, v ≠ 0 → 6 ≤ Symp.weight v :=
  exists_selfDualSympF_of_artinSchreierMDS gf16_irred gf16Mat5 gf16Mat5_unitary gf16Mat5_mds

private abbrev GF64AS := ArtinSchreier EvenGF8 ⟨1⟩

private def gf64Row5 : Fin 5 → GF64AS
  | 0 => ⟨⟨1⟩, ⟨0⟩⟩
  | 1 => ⟨⟨1⟩, ⟨2⟩⟩
  | 2 => ⟨⟨6⟩, ⟨3⟩⟩
  | 3 => ⟨⟨6⟩, ⟨3⟩⟩
  | 4 => ⟨⟨1⟩, ⟨2⟩⟩

private def gf64Mat5 : Matrix (Fin 5) (Fin 5) GF64AS :=
  fun i j => gf64Row5 ⟨(j.val + 5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem gf64_irred : ∀ a : EvenGF8, a * a + a ≠ ⟨1⟩ := by decide

private theorem gf64Mat5_unitary :
    ∀ i j : Fin 5, ∑ l : Fin 5, gf64Mat5 i l * (gf64Mat5 j l).conj = if i = j then 1 else 0 := by
  decide

private theorem gf64Mat5_mds : allSubmatrixDetNeZero gf64Mat5 = true := by
  decide +kernel

end QuditStabAME

namespace QCode

private theorem exists_ame_n_cast' {n d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  subst h; exact hQ

/-- **Existence of `AME(10, 4)` (`((10, 1, 6))_4`)** via the symmetric circulant Hermitian
self-dual `[10, 5, 6]_{16}` MDS code `(1, t, ωt, ωt, t)` over `𝔽₄[t]/(t² + t + ω)`. -/
theorem exists_ame_ten_ququart :
    ∃ Q : QCode (Fin 10 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_ten_ququart
  have hcard : Fintype.card QuditStabAME.EvenGF4 = 4 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF4.val, QuditStabAME.EvenGF4.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 4)
  exact exists_ame_n_cast' (n := 10) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W hiso (by simpa using hdim) hwt)

/-- **Existence of `AME(9, 4)` (`((9, 1, 5))_4`)** by stabilizer puncturing of `AME(10, 4)`. -/
theorem exists_ame_nine_ququart :
    ∃ Q : QCode (Fin 9 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_ten_ququart
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    EvenFieldStabCode.exists_selfDualSympF_pred (n := 9) (d' := 5) (by omega) W hiso hdim hwt
  have hcard : Fintype.card QuditStabAME.EvenGF4 = 4 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF4.val, QuditStabAME.EvenGF4.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 4)
  exact exists_ame_n_cast' (n := 9) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W' hiso' (by simpa using hdim') hwt')

/-- **Existence of `AME(10, 8)` (`((10, 1, 6))_8`)** via the symmetric circulant Hermitian
self-dual `[10, 5, 6]_{64}` MDS code over `𝔽₈[t]/(t² + t + 1)`. -/
theorem exists_ame_ten_quooct :
    ∃ Q : QCode (Fin 10 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_artinSchreierMDS
    QuditStabAME.gf64_irred QuditStabAME.gf64Mat5
    QuditStabAME.gf64Mat5_unitary QuditStabAME.gf64Mat5_mds
  have hcard : Fintype.card QuditStabAME.EvenGF8 = 8 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF8.val, QuditStabAME.EvenGF8.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
  exact exists_ame_n_cast' (n := 10) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W hiso (by simpa using hdim) hwt)

private theorem exists_ame_two_pow_of_four_eight {n : ℕ}
    (h4 : ∃ Q : QCode (Fin n → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1))
    (h8 : ∃ Q : QCode (Fin n → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∀ k : ℕ, 2 ≤ k →
      ∃ Q : QCode (Fin n → ZMod (2 ^ k)), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h2 : k = 2
    · subst h2; exact h4
    · by_cases h3 : k = 3
      · subst h3; exact h8
      · have hmul := exists_isQuditPure_mul h4 (ih (k - 2) (by omega) (by omega))
        have heq : 4 * 2 ^ (k - 2) = 2 ^ k := by
          have : 4 = 2 ^ 2 := rfl
          rw [this, ← pow_add, show 2 + (k - 2) = k by omega]
        exact exists_ame_n_cast' heq hmul

private theorem exists_ame_of_mod_four_ne_two_aux {n : ℕ}
    (hodd_all : ∀ {m : ℕ} [NeZero m], Odd m →
      ∃ Q : QCode (Fin n → ZMod m), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1))
    (h4 : ∃ Q : QCode (Fin n → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1))
    (h8 : ∃ Q : QCode (Fin n → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1))
    {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  by_cases hodd : Odd d
  · exact hodd_all hodd
  · set k := d.factorization 2
    set m := d / 2 ^ k
    have hd_pos : 0 < d := by omega
    have hdvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
    have hm_eq : 2 ^ k * m = d := Nat.mul_div_cancel' hdvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) (by positivity)
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h2m
      have h2dvd : 2 ∣ m := by omega
      have hpow_dvd : 2 ^ (k + 1) ∣ d := by
        rcases h2dvd with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [← hm_eq, hr, pow_succ]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne').1 hpow_dvd
      omega
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · have hdm : m = d := by simpa [hk0] using hm_eq
        exact hodd (hdm ▸ hm_odd)
      · have hdm : 2 * m = d := by simpa [hk1] using hm_eq
        rcases hm_odd with ⟨r, hr⟩
        exact hmod (by omega)
    exact exists_ame_n_cast' hm_eq
      (exists_isQuditPure_mul (exists_ame_two_pow_of_four_eight h4 h8 k hk2) (hodd_all hm_odd))

/-- **Existence of `AME(9, d)` for every `d ≥ 3` with `d % 4 ≠ 2`** (all odd `d ≥ 3` and all
multiples of `4`), combining `exists_ame_nine_of_odd`, `exists_ame_nine_ququart`,
`exists_ame_nine_of_odd_or_dvd_eight` at `d = 8`, and tensor-product closure. -/
theorem exists_ame_nine_of_mod_four_ne_two {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin 9 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  exists_ame_of_mod_four_ne_two_aux (n := 9) (fun hm => exists_ame_nine_of_odd hm)
    exists_ame_nine_ququart (exists_ame_nine_of_odd_or_dvd_eight (Or.inr dvd_rfl)) h3 hmod

/-- **Existence of `AME(10, d)` for every `d ≥ 3` with `d % 4 ≠ 2`** (all odd `d ≥ 3` and all
multiples of `4`), combining `exists_ame_ten_of_odd`, `exists_ame_ten_ququart`,
`exists_ame_ten_quooct`, and tensor-product closure. -/
theorem exists_ame_ten_of_mod_four_ne_two {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin 10 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  exists_ame_of_mod_four_ne_two_aux (n := 10) (fun hm => exists_ame_ten_of_odd hm)
    exists_ame_ten_ququart exists_ame_ten_quooct h3 hmod

end QCode
