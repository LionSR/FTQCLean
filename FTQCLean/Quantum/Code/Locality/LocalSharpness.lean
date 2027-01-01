/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.MatchingCode
import FTQCLean.Quantum.Code.Concatenation
import FTQCLean.Quantum.Code.Locality.CommutingChecks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sharp dependence on the conflict neighborhood

Independent copies of a code multiply its dimension and its acceptance
probability on a product input. They require only one projector per
block, with check degree one. Applying this to the matching codes shows
that a bound `K P^a ≤ 1` applying to all commuting-projector codes of
check weight `w` and degree one must have `2a ≥ (w−2) log w` for every
even `w ≥ 4`, even for the identity preparation and arbitrarily many
blocks. This matches the order of the exponent in
`QCode.CheckedBy.finrank_mul_prepared_dataOp_pow_le` when the forward
and backward spread and the degree are one.
-/

open Matrix Finset Module

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  (β : Type*) [Fintype β] [DecidableEq β] (Q : QCode (ι → X))

/-- Test the code projector independently on the selected copies. -/
noncomputable def copyTests : JointTests β (β × ι → X) where
  joint S :=
    let e := Register.blocks (fun _ : β × ι => X)
    (piKron fun i => if i ∈ S then Q.projMatrix else 1).submatrix e e
  empty := by simp only [notMem_empty, ↓reduceIte, piKron_one, submatrix_one_equiv]
  union S T := by
    rw [submatrix_mul_equiv, piKron_mul]
    congr 2
    funext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [hs, ht, Q.projMatrix_mul_self]
  hermitian S := by
    rw [IsHermitian, conjTranspose_submatrix, piKron_conjTranspose]
    congr 2
    funext i
    split <;> simp

/-- Regrouping a test on one block as an operator on the individual
sites preserves its support in that block. -/
theorem copyTests_support (i : β) :
    ((copyTests β Q).joint {i}).IsSupportedOn ({i} ×ˢ (univ : Finset ι)) := by
  let e := Register.blocks (fun _ : β × ι => X)
  have h := isSupportedOn_piKron_ite {i} (fun _ => Q.projMatrix)
  constructor
  · rintro y z ⟨⟨j,t⟩, hj, hyz⟩
    exact h.apply_eq_zero (show j ∉ ({i} : Finset β) from
      fun hji => hj (mem_product.mpr ⟨hji, mem_univ t⟩))
      (show e y j ≠ e z j from fun he => hyz (congrFun he t))
  · intro y z y' z' hy hz h₁ h₂
    exact h.2 (e y) (e z) (e y') (e z')
      (fun j hj => funext fun t => hy (j,t) (mem_product.mpr ⟨hj, mem_univ _⟩))
      (fun j hj => funext fun t => hz (j,t) (mem_product.mpr ⟨hj, mem_univ _⟩))
      (fun j hj => funext fun t => h₁ (j,t) (fun hh => hj (mem_product.mp hh).1))
      (fun j hj => funext fun t => h₂ (j,t) (fun hh => hj (mem_product.mp hh).1))

/-- Taking independent copies of a code on disjoint blocks. The result
uses the existing tensor-power encoder and the distance theorem for
concatenation with a full outer space. -/
theorem exists_copies {d : ℕ} (hd : Q.DistGE d) :
    ∃ R : QCode (β × ι → X), R.DistGE d ∧ finrank ℂ R = finrank ℂ Q ^ Fintype.card β ∧
      R.CheckedBy (fun i => (copyTests β Q).joint {i}) ∧
      ∀ x : ι → X, R.basisOverlap (fun p => x p.2) = Q.basisOverlap x ^ Fintype.card β := by
  obtain ⟨V, hv, hq⟩ := Q.exists_isometry_range_eq
  let W := blockPower (ι₁ := β) V
  let R := LinearMap.range W.mulVecLin
  have hw : Wᴴ * W = 1 := blockPower_isometry hv
  have he : (copyTests β Q).joint univ = R.projMatrix := by
    rw [Submodule.projMatrix_eq_mul_conjTranspose hw (show LinearMap.range W.mulVecLin = R
      from rfl)]
    simp only [copyTests, mem_univ, ↓reduceIte, Submodule.projMatrix_eq_mul_conjTranspose hv hq,
      W, blockPower, conjTranspose_submatrix, piKron_conjTranspose]
    rw [← piKron_mul]
    exact (submatrix_mul_equiv _ _ _ (Equiv.refl _) _).symm
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · have h := (distGE_one (⊤ : QCode (β → Fin (finrank ℂ Q)))).concat hv (hq.symm ▸ hd)
    simpa only [one_mul, concat, Submodule.map_top] using h
  · rw [Matrix.finrank_range_mulVecLin_of_isometry hw, Fintype.card_fun, Fintype.card_fin]
  · have h := (copyTests β Q).checkedBy
    rw [he, R.range_projMatrix] at h
    exact h
  · intro x
    rw [basisOverlap, ← he]
    simp only [copyTests, submatrix_apply, piKron_apply, mem_univ, ↓reduceIte]
    change (∏ _ : β, Q.projMatrix x x).re = _
    rw [prod_const, card_univ, Q.projMatrix_apply_self, ← Complex.ofReal_pow,
      Complex.ofReal_re]

private theorem necessary_power {w : ℝ} (hw : 4 ≤ w) {a m : ℕ} (hm : 0 < m)
    (h : w ^ m * ((1 - 2 / w) ^ m) ^ a ≤ 1) :
    (w - 2) * Real.log w ≤ 2 * a := by
  have hw' : 0 < w := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < 1 - 2 / w := sub_pos.mpr ((div_lt_iff₀ hw').2 (by linarith))
  have hh := Real.log_nonpos (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hh
  have he : Real.log w ≤ (a : ℝ) * -Real.log (1 - 2 / w) := by
    apply (mul_le_mul_iff_right₀ hm').1
    linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hs : (w - 2) * ((1 - 2 / w)⁻¹ - 1) = 2 := by
    have hw₂ : 0 < w - 2 := by linarith
    field_simp
    ring
  have hle := mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))) (show 0 ≤ w - 2 by linarith)
  linarith [congrArg (· * (a : ℝ)) hs]

/-- **Tight order of the preparation exponent, even at check degree one.**
For any positive number of copies and any even check weight `w ≥ 4`,
there are `m` commuting disjoint checks on `mw` qubits with a code of
dimension `w^m` accepting the zero input with probability `(1−2/w)^m`.
No bound of the form `K P^a ≤ 1` on this family can have exponent
`a < (w−2) log(w)/2`. -/
theorem exists_degree_one_sharp [Nonempty β] (hn : 4 ≤ Fintype.card ι)
    (he : Even (Fintype.card ι)) :
    ∃ (R : QCode (β × ι → F2))
      (C : β → Matrix (β × ι → F2) (β × ι → F2) ℂ) (A : β → Finset (β × ι)),
      R.CheckedBy C ∧ (∀ i, (C i).IsSupportedOn (A i)) ∧
      (∀ i, (A i).card = Fintype.card ι) ∧ (∀ j, #{i | j ∈ A i} = 1) ∧
      R.DistGE 2 ∧ finrank ℂ R = Fintype.card ι ^ Fintype.card β ∧
      R.basisOverlap 0 = (1 - 2 / Fintype.card ι) ^ Fintype.card β ∧
      ∀ a : ℕ, (finrank ℂ R : ℝ) * R.basisOverlap 0 ^ a ≤ 1 →
        (Fintype.card ι - 2 : ℝ) * Real.log (Fintype.card ι) ≤ 2 * a := by
  obtain ⟨B, hd, hk, hp⟩ := exists_matchingCode hn he
  obtain ⟨R, hr, hd', hc, hb⟩ := exists_copies β B hd
  rw [hk] at hd'
  have hv : R.basisOverlap 0 = (1 - 2 / Fintype.card ι) ^ Fintype.card β := by
    rw [← hp]
    exact hb 0
  refine ⟨R, _, (fun i => {i} ×ˢ univ), hc, copyTests_support β B, fun i => ?_,
    ?_, hr, hd', hv, ?_⟩
  · simp
  · rintro ⟨i,t⟩
    have hh : (univ.filter fun j : β => (i,t) ∈ ({j} ×ˢ (univ : Finset ι))) = {i} := by
      ext j
      simp
    rw [hh, card_singleton]
  · intro a h
    rw [hd', hv, Nat.cast_pow] at h
    exact necessary_power (by exact_mod_cast hn) Fintype.card_pos h

end QCode
