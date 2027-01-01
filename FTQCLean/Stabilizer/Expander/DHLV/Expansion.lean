/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.DHLV.Systolic

/-!
# Small-set boundary expansion from small-set co-boundary expansion of the dual complex

The second statement of Theorem `thm:co-expansion-implies-expansion` of Dinur, Hsieh, Lin and
Vidick (arXiv:2206.07750): if `X(C_A^⊥, C_B^⊥)` is a small-set co-boundary expander, then
`X(C_A, C_B)` is a small-set boundary expander (`DHLV.smallSetBoundary_of_dual`). The constant
`β'` is the source's; the small-set bound and `γ'` are weaker, for the reason in
`docs/paper-gaps/dhlv_systolic_step1.tex`.

The proof follows the source, with the notation of `FTQCLean.Stabilizer.Expander.DHLV.Systolic`. Let
`x` be a chain of `X(C_A, C_B)`.

1. At each vertex `v` choose a horizontal view `σH v` and a vertical view `σV v`: arrays of faces
   whose boundaries are `x` on the horizontal and on the vertical edges at `v`. They vanish where
   `x` vanishes near `v`, and they agree where `∂₁ x` vanishes at `v` (`DHLV.exists_local_pair`).
2. The differences of the views along the edges give a cochain `c¹` of `X(C_A^⊥, C_B^⊥)` near
   `x` (`DHLV.isNear_dualCochain`). Its coboundary is nonzero only at faces with a corner where
   the views differ (`DHLV.hammingNorm_faceMat_dualCochain_le`).
3. The hypothesis gives `c⁰` with `c¹ + δ⁰ c⁰` small. The tensor codewords of `c⁰` correct the
   views (`DHLV.corr`), and `c₂` is read from the corrected horizontal views at the vertices
   `(0, 0, g)` (`DHLV.faceArr`).
4. The residual `x + ∂₂ c₂` is nonzero only near vertices where the views differ and near edges
   where `c¹ + δ⁰ c⁰` does not vanish (`DHLV.card_edgeSupp_residual_le`), and `c₂` is nonzero
   only at faces with a corner `(0, 0, g)` near `x` or in the support of `c⁰`
   (`DHLV.hammingNorm_faceArr_le`).
-/

open Finset Matrix

namespace DHLV

variable {G : Type*} [Group G] [DecidableEq G] {A B : GenFamily G} {ma mb : ℕ} [Fintype G]

/-! ### Local preimages at a vertex -/

/-- The vertices where a cochain of vertex checks does not vanish. -/
def vSupp {k l : ℕ} (z : VCheck G k l → F2) : Finset (Vx G) :=
  univ.filter fun v => ∃ i j, z (v, i, j) ≠ 0

/-- **Local preimages at a vertex.** At each vertex there are arrays of faces `sH` and `sV` whose
boundaries are `x` on the horizontal and on the vertical edges at the vertex. Both vanish where
`x` vanishes near the vertex, and they agree where `∂₁ x` vanishes at the vertex. -/
theorem exists_local_pair {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    (hA : Function.Surjective HA.mulVecLin) (hB : Function.Surjective HB.mulVecLin)
    (x : Qubit G A B ma mb → F2) (v : Vx G) :
    ∃ sH sV : A × B → F2, TensorComplex.left HA.mulVecLin sH = horiz x v ∧
      TensorComplex.right HB.mulVecLin sV = vert x v ∧
        (vert x v = 0 → horiz x v = 0 → sH = 0 ∧ sV = 0) ∧
          ((∀ i j, (vertMat HA HB *ᵥ x) (v, i, j) = 0) → sH = sV) := by
  by_cases h0 : vert x v = 0 ∧ horiz x v = 0
  · exact ⟨0, 0, by rw [map_zero, h0.2], by rw [map_zero, h0.1], fun _ _ => ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  by_cases hc : ∀ i j, (vertMat HA HB *ᵥ x) (v, i, j) = 0
  · have h : TensorComplex.left HA.mulVecLin (vert x v) =
        TensorComplex.right HB.mulVecLin (horiz x v) := by
      funext ⟨i, j⟩
      have := hc i j
      rw [vertMat_mulVec_apply, add_comm, f2_add_eq_zero_iff] at this
      exact this
    obtain ⟨c, hc1, hc2⟩ := TensorComplex.exists_preimage hA hB h
    exact ⟨c, c, hc2, hc1, fun h1 h2 => absurd ⟨h1, h2⟩ h0, fun _ => rfl⟩
  obtain ⟨sH, hsH⟩ := TensorComplex.left_surjective (B := B) hA (horiz x v)
  obtain ⟨sV, hsV⟩ := TensorComplex.right_surjective (A := A) hB (vert x v)
  exact ⟨sH, sV, hsH, hsV, fun h1 h2 => absurd ⟨h1, h2⟩ h0, fun h => absurd h hc⟩

/-! ### The cochain of the dual complex -/

/-- The face checks of the dual complex sum the two views at the four corners of the face. -/
theorem faceMat_mulVec_dualCochain' {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) (σH σV : Vx G → A × B → F2) {yH : Bool × G × B → Fin ka → F2}
    {yV : Bool × G × A → Fin kb → F2} (hyH : ∀ e, yH e ᵥ* KA = tH σH e)
    (hyV : ∀ e, yV e ᵥ* KB = tV σV e) (g : G) (a : A) (b : B) :
    (faceMat KA KB *ᵥ dualCochain yH yV) (g, a, b) =
      (σH (false, false, g) (a, b) + σV (false, false, g) (a, b)) +
      (σH (false, true, g * b) (a, b) + σV (false, true, g * b) (a, b)) +
      (σH (true, false, a * g) (a, b) + σV (true, false, a * g) (a, b)) +
      (σH (true, true, a * (g * b)) (a, b) + σV (true, true, a * (g * b)) (a, b)) := by
  simp only [mulVec_apply', Fintype.sum_sum_type, Fintype.sum_prod_type, faceMat_inl,
    faceMat_inr, dualCochain, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mem_univ, ite_true, sum_mul_eq_vecMul, hyH, hyV, Fintype.sum_bool]
  simp only [tH, tV, vEnd, hEnd, Bool.cond_true, Bool.cond_false, mul_assoc]
  ring

theorem vecMul_faceMat_inl (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (c : Face G A B → F2) (s : Bool) (h : G) (b : B) (i : Fin ma) :
    (c ᵥ* faceMat HA HB) (Sum.inl (s, h, b, i)) = ∑ a, HA i a * c (vInv s h a, a, b) := by
  rw [vecMul_apply']
  simp only [Fintype.sum_prod_type, faceMat_inl, mul_ite, mul_zero, ite_and, vEnd_eq_iff]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mem_univ, ite_true, mul_comm (c _)]

theorem vecMul_faceMat_inr (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (c : Face G A B → F2) (s : Bool) (h : G) (a : A) (j : Fin mb) :
    (c ᵥ* faceMat HA HB) (Sum.inr (s, h, a, j)) = ∑ b, HB j b * c (hInv s h b, a, b) := by
  rw [vecMul_apply']
  simp only [Fintype.sum_prod_type, faceMat_inr, mul_ite, mul_zero, ite_and, hEnd_eq_iff]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mem_univ, ite_true, mul_comm (c _)]

/-! ### The corrected local arrays -/

/-- A local array plus the tensor codeword given by `c⁰` at the vertex. -/
def corr {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (σ : Vx G → A × B → F2) (c0 : VCheck G ka kb → F2) (v : Vx G) : A × B → F2 :=
  fun p => σ v p + wLoc KA KB c0 v p

theorem corr_inl {ka kb : ℕ} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    {σ : Vx G → A × B → F2} {yH : Bool × G × B → Fin ka → F2}
    (yV : Bool × G × A → Fin kb → F2) (hyH : ∀ e, yH e ᵥ* KA = tH σ e)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (b : B) (a : A) :
    corr KA KB σ c0 (s, false, h) (a, b) + corr KA KB σ c0 (s, true, h * b) (a, b) =
      ((fun i => (dualCochain yH yV + c0 ᵥ* vertMat KA KB) (Sum.inl (s, h, b, i))) ᵥ* KA) a := by
  have e : (fun i => (dualCochain yH yV + c0 ᵥ* vertMat KA KB) (Sum.inl (s, h, b, i))) =
      yH (s, h, b) + fun i => (c0 ᵥ* vertMat KA KB) (Sum.inl (s, h, b, i)) := rfl
  rw [e, add_vecMul, Pi.add_apply, hyH, vecMul_coboundary_inl]
  simp only [corr, tH]
  ring

theorem corr_inr {ka kb : ℕ} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    {σ : Vx G → A × B → F2} (yH : Bool × G × B → Fin ka → F2)
    {yV : Bool × G × A → Fin kb → F2} (hyV : ∀ e, yV e ᵥ* KB = tV σ e)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (a : A) (b : B) :
    corr KA KB σ c0 (false, s, h) (a, b) + corr KA KB σ c0 (true, s, a * h) (a, b) =
      ((fun j => (dualCochain yH yV + c0 ᵥ* vertMat KA KB) (Sum.inr (s, h, a, j))) ᵥ* KB) b := by
  have e : (fun j => (dualCochain yH yV + c0 ᵥ* vertMat KA KB) (Sum.inr (s, h, a, j))) =
      yV (s, h, a) + fun j => (c0 ᵥ* vertMat KA KB) (Sum.inr (s, h, a, j)) := rfl
  rw [e, add_vecMul, Pi.add_apply, hyV, vecMul_coboundary_inr]
  simp only [corr, tV]
  ring

omit [Group G] [DecidableEq G] [Fintype G] in
theorem sum_HA_corr {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} {KA : Matrix (Fin ka) A F2}
    (KB : Matrix (Fin kb) B F2) (hKA : HA * KAᵀ = 0) (σ : Vx G → A × B → F2)
    (c0 : VCheck G ka kb → F2) (v : Vx G) (i : Fin ma) (b : B) :
    ∑ a, HA i a * corr KA KB σ c0 v (a, b) = TensorComplex.left HA.mulVecLin (σ v) (i, b) := by
  simp only [corr, TensorComplex.left_apply, Matrix.mulVecLin_apply, mulVec_apply',
    mul_comm (HA i _), add_mul, Finset.sum_add_distrib, sum_HA_wLoc KB hKA c0 v i b, add_zero]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem sum_HB_corr {ka kb : ℕ} {HB : Matrix (Fin mb) B F2} (KA : Matrix (Fin ka) A F2)
    {KB : Matrix (Fin kb) B F2} (hKB : HB * KBᵀ = 0) (σ : Vx G → A × B → F2)
    (c0 : VCheck G ka kb → F2) (v : Vx G) (a : A) (j : Fin mb) :
    ∑ b, HB j b * corr KA KB σ c0 v (a, b) = TensorComplex.right HB.mulVecLin (σ v) (a, j) := by
  simp only [corr, TensorComplex.right_apply, Matrix.mulVecLin_apply, mulVec_apply',
    mul_comm (HB j _), add_mul, Finset.sum_add_distrib, sum_HB_wLoc KA hKB c0 v a j, add_zero]

/-- The array of faces read from the corrected horizontal views at the vertices `(0, 0, g)`. -/
def faceArr {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (σH : Vx G → A × B → F2) (c0 : VCheck G ka kb → F2) : Face G A B → F2 :=
  fun f => corr KA KB σH c0 (false, false, f.1) (f.2.1, f.2.2)

theorem residual_inl {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} (HB : Matrix (Fin mb) B F2)
    {KA : Matrix (Fin ka) A F2} (KB : Matrix (Fin kb) B F2) (hKA : HA * KAᵀ = 0)
    {x : Qubit G A B ma mb → F2} {σH : Vx G → A × B → F2}
    (hσH : ∀ v, TensorComplex.left HA.mulVecLin (σH v) = horiz x v)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (b : B) (i : Fin ma) :
    (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB) (Sum.inl (s, h, b, i)) =
      ∑ a, HA i a * (corr KA KB σH c0 (false, false, vInv s h a) (a, b) +
        corr KA KB σH c0 (s, false, h) (a, b)) := by
  have hx : x (Sum.inl (s, h, b, i)) = horiz x (s, false, h) (i, b) := rfl
  rw [Pi.add_apply, vecMul_faceMat_inl, hx, ← hσH, ← sum_HA_corr KB hKA σH c0, add_comm]
  simp only [faceArr, mul_add, Finset.sum_add_distrib]

theorem residual_inr {ka kb : ℕ} (HA : Matrix (Fin ma) A F2) {HB : Matrix (Fin mb) B F2}
    (KA : Matrix (Fin ka) A F2) {KB : Matrix (Fin kb) B F2} (hKB : HB * KBᵀ = 0)
    {x : Qubit G A B ma mb → F2} (σH : Vx G → A × B → F2) {σV : Vx G → A × B → F2}
    (hσV : ∀ v, TensorComplex.right HB.mulVecLin (σV v) = vert x v)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (a : A) (j : Fin mb) :
    (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB) (Sum.inr (s, h, a, j)) =
      ∑ b, HB j b * (corr KA KB σH c0 (false, false, hInv s h b) (a, b) +
        corr KA KB σV c0 (false, s, h) (a, b)) := by
  have hx : x (Sum.inr (s, h, a, j)) = vert x (false, s, h) (a, j) := rfl
  rw [Pi.add_apply, vecMul_faceMat_inr, hx, ← hσV, ← sum_HB_corr KA hKB σV c0, add_comm]
  simp only [faceArr, mul_add, Finset.sum_add_distrib]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem corr_add_corr {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (σH σV : Vx G → A × B → F2) (c0 : VCheck G ka kb → F2) (v : Vx G) (p : A × B) :
    corr KA KB σH c0 v p = (σH v p + σV v p) + corr KA KB σV c0 v p := by
  simp only [corr]
  rw [add_assoc, ← add_assoc (σV v p), CharTwo.add_self_eq_zero, zero_add]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem ne_zero_of_vecMul_ne_zero {ι κ : Type*} [Fintype ι] {K : Matrix ι κ F2} {y : ι → F2}
    {k : κ} (h : (y ᵥ* K) k ≠ 0) : y ≠ 0 := by
  rintro rfl
  simp at h

/-- Where the residual `x + ∂₂ c₂` does not vanish on a horizontal edge. -/
theorem residual_inl_ne {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} (HB : Matrix (Fin mb) B F2)
    {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2} (hKA : HA * KAᵀ = 0)
    {x : Qubit G A B ma mb → F2} {σH σV : Vx G → A × B → F2}
    (hσH : ∀ v, TensorComplex.left HA.mulVecLin (σH v) = horiz x v)
    (yH : Bool × G × B → Fin ka → F2) {yV : Bool × G × A → Fin kb → F2}
    (hyV : ∀ e, yV e ᵥ* KB = tV σV e) (c0 : VCheck G ka kb → F2) {s : Bool} {h : G} {b : B}
    {i : Fin ma} (hne : (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB) (Sum.inl (s, h, b, i)) ≠ 0) :
    s = true ∧ ∃ a : A,
      σH (false, false, (a : G)⁻¹ * h) (a, b) + σV (false, false, (a : G)⁻¹ * h) (a, b) ≠ 0 ∨
      (fun j => (dualCochain yH yV + c0 ᵥ* vertMat KA KB)
        (Sum.inr (false, (a : G)⁻¹ * h, a, j))) ≠ 0 ∨
      σH (true, false, h) (a, b) + σV (true, false, h) (a, b) ≠ 0 := by
  rw [residual_inl HB KB hKA hσH] at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ha := right_ne_zero_of_mul ha
  cases s
  · exact absurd (CharTwo.add_self_eq_zero _) ha
  refine ⟨rfl, a, ?_⟩
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  apply ha
  have e := corr_inr (KA := KA) yH hyV c0 false ((a : G)⁻¹ * h) a b
  rw [h2, zero_vecMul, Pi.zero_apply, mul_inv_cancel_left] at e
  simp only [vInv, Bool.cond_true]
  rw [corr_add_corr KA KB σH σV, corr_add_corr KA KB σH σV c0 (true, false, h), h1, h3,
    zero_add, zero_add, e]

/-- Where the residual `x + ∂₂ c₂` does not vanish on a vertical edge. -/
theorem residual_inr_ne {ka kb : ℕ} (HA : Matrix (Fin ma) A F2) {HB : Matrix (Fin mb) B F2}
    {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2} (hKB : HB * KBᵀ = 0)
    {x : Qubit G A B ma mb → F2} {σH σV : Vx G → A × B → F2}
    (hσV : ∀ v, TensorComplex.right HB.mulVecLin (σV v) = vert x v)
    {yH : Bool × G × B → Fin ka → F2} (yV : Bool × G × A → Fin kb → F2)
    (hyH : ∀ e, yH e ᵥ* KA = tH σH e) (c0 : VCheck G ka kb → F2) {s : Bool} {h : G} {a : A}
    {j : Fin mb} (hne : (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB) (Sum.inr (s, h, a, j)) ≠ 0) :
    ∃ b : B, (s = false ∧ σH (false, false, h) (a, b) + σV (false, false, h) (a, b) ≠ 0) ∨
      (s = true ∧ ((fun i => (dualCochain yH yV + c0 ᵥ* vertMat KA KB)
        (Sum.inl (false, h * (b : G)⁻¹, b, i))) ≠ 0 ∨
      σH (false, true, h) (a, b) + σV (false, true, h) (a, b) ≠ 0)) := by
  rw [residual_inr HA KA hKB σH hσV] at hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hb := right_ne_zero_of_mul hb
  refine ⟨b, ?_⟩
  cases s
  · left
    refine ⟨rfl, fun h0 => hb ?_⟩
    simp only [hInv, Bool.cond_false]
    rw [corr_add_corr KA KB σH σV, h0, zero_add, CharTwo.add_self_eq_zero]
  right
  refine ⟨rfl, ?_⟩
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  apply hb
  have e := corr_inl (KB := KB) yV hyH c0 false (h * (b : G)⁻¹) b a
  rw [h1, zero_vecMul, Pi.zero_apply, inv_mul_cancel_right] at e
  simp only [hInv, Bool.cond_true]
  rw [corr_add_corr KA KB σV σH c0 (false, true, h), add_comm (σV (false, true, h) (a, b)), h2,
    zero_add, e]

/-! ### Counting the residual -/

/-- The edges where a nonzero difference of the two views at `v` can make the residual
nonzero. -/
def infl : Vx G → Finset (Edge G A B)
  | (false, false, g) => (univ : Finset A).image (fun a : A => Sum.inr (false, g, a)) ∪
      (univ : Finset (A × B)).image (fun p : A × B => Sum.inl (true, (p.1 : G) * g, p.2))
  | (true, false, h) => (univ : Finset B).image (fun b : B => Sum.inl (true, h, b))
  | (false, true, h) => (univ : Finset A).image (fun a : A => Sum.inr (true, h, a))
  | (true, true, _) => ∅

/-- The edges where a nonzero value of the corrected dual cochain on an edge can make the
residual nonzero. -/
def inflE : Edge G A B → Finset (Edge G A B)
  | Sum.inr (false, g, a) => (univ : Finset B).image (fun b : B => Sum.inl (true, (a : G) * g, b))
  | Sum.inl (false, g, b) => (univ : Finset A).image (fun a : A => Sum.inr (true, g * b, a))
  | _ => ∅

omit [Group G] [DecidableEq G] [Fintype G] in
theorem card_univ_A : (univ : Finset A).card = A.card := by simp [GenFamily.card]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem card_univ_B : (univ : Finset B).card = B.card := by simp [GenFamily.card]

omit [Fintype G] in
theorem card_infl_le (v : Vx G) :
    (infl (A := A) (B := B) v).card ≤ A.card * B.card + max A.card B.card := by
  obtain ⟨r, c, h⟩ := v
  cases r <;> cases c <;> simp only [infl]
  · refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add card_image_le card_image_le).trans ?_
    rw [card_univ_A, Finset.card_univ, Fintype.card_prod]
    simp only [GenFamily.card] at *
    omega
  · exact card_image_le.trans (by rw [card_univ_A]; omega)
  · exact card_image_le.trans (by rw [card_univ_B]; omega)
  · simp

omit [Fintype G] in
theorem card_inflE_le (E : Edge G A B) : (inflE E).card ≤ max A.card B.card := by
  rcases E with ⟨s, g, b⟩ | ⟨s, g, a⟩ <;> cases s <;> simp only [inflE]
  · exact card_image_le.trans (by rw [card_univ_A]; omega)
  · simp
  · exact card_image_le.trans (by rw [card_univ_B]; omega)
  · simp

/-- The vertices where the two local views differ. -/
def diffSupp (σH σV : Vx G → A × B → F2) : Finset (Vx G) :=
  univ.filter fun v => (fun p => σH v p + σV v p) ≠ 0

omit [Group G] [DecidableEq G] in
theorem mem_diffSupp {σH σV : Vx G → A × B → F2} {v : Vx G} {p : A × B}
    (h : σH v p + σV v p ≠ 0) : v ∈ diffSupp σH σV :=
  mem_filter.2 ⟨mem_univ _, fun h0 => h (congrFun h0 p)⟩

omit [Group G] in
theorem mem_edgeSupp {k l : ℕ} {z : Qubit G A B k l → F2} {p : Qubit G A B k l}
    (h : z p ≠ 0) : edgeOf p ∈ edgeSupp z :=
  mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

/-- **The residual is small**: it is nonzero only near vertices where the two views differ and
near edges where the corrected dual cochain does not vanish. -/
theorem card_edgeSupp_residual_le {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0) {x : Qubit G A B ma mb → F2}
    {σH σV : Vx G → A × B → F2}
    (hσH : ∀ v, TensorComplex.left HA.mulVecLin (σH v) = horiz x v)
    (hσV : ∀ v, TensorComplex.right HB.mulVecLin (σV v) = vert x v)
    {yH : Bool × G × B → Fin ka → F2} {yV : Bool × G × A → Fin kb → F2}
    (hyH : ∀ e, yH e ᵥ* KA = tH σH e) (hyV : ∀ e, yV e ᵥ* KB = tV σV e)
    (c0 : VCheck G ka kb → F2) :
    (edgeSupp (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB)).card ≤
      (A.card * B.card + max A.card B.card) * (diffSupp σH σV).card +
        max A.card B.card * (edgeSupp (dualCochain yH yV + c0 ᵥ* vertMat KA KB)).card := by
  set cp := dualCochain yH yV + c0 ᵥ* vertMat KA KB
  have hsub : edgeSupp (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB) ⊆
      (diffSupp σH σV).biUnion infl ∪ (edgeSupp cp).biUnion inflE := by
    intro E hE
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hE
    have hp := (mem_filter.1 hp).2
    rcases p with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩
    · obtain ⟨rfl, a, h1 | h2 | h3⟩ := residual_inl_ne HB hKA hσH yH hyV c0 hp
      · refine mem_union_left _ (mem_biUnion.2 ⟨_, mem_diffSupp h1, ?_⟩)
        exact mem_union_right _ (mem_image.2 ⟨(a, b), mem_univ _, by simp [edgeOf]⟩)
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
        refine mem_union_right _ (mem_biUnion.2 ⟨_, mem_edgeSupp hj, ?_⟩)
        exact mem_image.2 ⟨b, mem_univ _, by simp [edgeOf]⟩
      · refine mem_union_left _ (mem_biUnion.2 ⟨_, mem_diffSupp h3, ?_⟩)
        exact mem_image.2 ⟨b, mem_univ _, rfl⟩
    · obtain ⟨b, ⟨rfl, h1⟩ | ⟨rfl, h2 | h3⟩⟩ := residual_inr_ne HA hKB hσV yV hyH c0 hp
      · refine mem_union_left _ (mem_biUnion.2 ⟨_, mem_diffSupp h1, ?_⟩)
        exact mem_union_left _ (mem_image.2 ⟨a, mem_univ _, rfl⟩)
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
        refine mem_union_right _ (mem_biUnion.2 ⟨_, mem_edgeSupp hi, ?_⟩)
        exact mem_image.2 ⟨a, mem_univ _, by simp [edgeOf]⟩
      · refine mem_union_left _ (mem_biUnion.2 ⟨_, mem_diffSupp h3, ?_⟩)
        exact mem_image.2 ⟨a, mem_univ _, rfl⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ => card_infl_le v
  · refine card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun E _ => card_inflE_le E

/-! ### Counting faces -/

/-- The faces at a vertex. -/
def facesAt (v : Vx G) : Finset (Face G A B) :=
  (univ : Finset (A × B)).image fun p => (vInv v.1 (hInv v.2.1 v.2.2 p.2) p.1, p.1, p.2)

omit [Fintype G] in
theorem card_facesAt_le (v : Vx G) : (facesAt (A := A) (B := B) v).card ≤ A.card * B.card := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod]

/-- **The coboundary of the dual cochain is small**: it is nonzero only at faces with a corner
where the two views differ. -/
theorem hammingNorm_faceMat_dualCochain_le {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) {σH σV : Vx G → A × B → F2}
    {yH : Bool × G × B → Fin ka → F2} {yV : Bool × G × A → Fin kb → F2}
    (hyH : ∀ e, yH e ᵥ* KA = tH σH e) (hyV : ∀ e, yV e ᵥ* KB = tV σV e) :
    hammingNorm (faceMat KA KB *ᵥ dualCochain yH yV) ≤
      A.card * B.card * (diffSupp σH σV).card := by
  have hsub : (univ.filter fun f => (faceMat KA KB *ᵥ dualCochain yH yV) f ≠ 0) ⊆
      (diffSupp σH σV).biUnion facesAt := by
    rintro ⟨g, a, b⟩ hf
    have hf := (mem_filter.1 hf).2
    rw [faceMat_mulVec_dualCochain' KA KB σH σV hyH hyV] at hf
    have key : ∀ v : Vx G, σH v (a, b) + σV v (a, b) ≠ 0 → (g, a, b) ∈ facesAt v →
        (g, a, b) ∈ (diffSupp σH σV).biUnion facesAt := fun v hv hm =>
      mem_biUnion.2 ⟨v, mem_diffSupp hv, hm⟩
    by_cases h1 : σH (false, false, g) (a, b) + σV (false, false, g) (a, b) = 0
    · by_cases h2 : σH (false, true, g * b) (a, b) + σV (false, true, g * b) (a, b) = 0
      · by_cases h3 : σH (true, false, a * g) (a, b) + σV (true, false, a * g) (a, b) = 0
        · rw [h1, h2, h3, zero_add, zero_add, zero_add] at hf
          exact key _ hf (mem_image.2 ⟨(a, b), mem_univ _, by simp [vInv, hInv, mul_assoc]⟩)
        · exact key _ h3 (mem_image.2 ⟨(a, b), mem_univ _, by simp [vInv, hInv]⟩)
      · exact key _ h2 (mem_image.2 ⟨(a, b), mem_univ _, by simp [vInv, hInv]⟩)
    · exact key _ h1 (mem_image.2 ⟨(a, b), mem_univ _, by simp [vInv, hInv]⟩)
  calc hammingNorm (faceMat KA KB *ᵥ dualCochain yH yV)
      = (univ.filter fun f => (faceMat KA KB *ᵥ dualCochain yH yV) f ≠ 0).card := rfl
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ A.card * B.card * (diffSupp σH σV).card := by
        rw [mul_comm, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun v _ => card_facesAt_le v

/-- The group element of an edge, which is the vertex `(0, 0, g)` it may end at. -/
def edgeG : Edge G A B → G
  | Sum.inl (_, h, _) => h
  | Sum.inr (_, h, _) => h

omit [Fintype G] in
theorem edgeG_edgeOf {k l : ℕ} {q : Qubit G A B k l} {g : G}
    (hv : ((false, false, g) : Vx G) ∈ ends q) : edgeG (edgeOf q) = g := by
  rcases q with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩ <;>
    simp only [ends, mem_insert, mem_singleton, Prod.mk.injEq] at hv <;>
    simp only [edgeOf, edgeG] <;> aesop

/-- **The array of faces is small.** -/
theorem hammingNorm_faceArr_le {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) {x : Qubit G A B ma mb → F2} {σH : Vx G → A × B → F2}
    (hσH0 : ∀ v, vert x v = 0 → horiz x v = 0 → σH v = 0) (c0 : VCheck G ka kb → F2) :
    hammingNorm (faceArr KA KB σH c0) ≤
      A.card * B.card * ((edgeSupp x).card + (vSupp c0).card) := by
  have hsub : (univ.filter fun f => faceArr KA KB σH c0 f ≠ 0) ⊆
      ((edgeSupp x).image edgeG ∪ (vSupp c0).image fun v => v.2.2).biUnion
        fun g => (univ : Finset (A × B)).image fun p => (g, p.1, p.2) := by
    rintro ⟨g, a, b⟩ hf
    have hf := (mem_filter.1 hf).2
    refine mem_biUnion.2 ⟨g, ?_, mem_image.2 ⟨(a, b), mem_univ _, rfl⟩⟩
    simp only [faceArr, corr] at hf
    by_cases h1 : σH (false, false, g) = 0
    · rw [h1, Pi.zero_apply, zero_add] at hf
      refine mem_union_right _ (mem_image.2 ⟨(false, false, g), ?_, rfl⟩)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hf (by simp [wLoc, hc])
    · obtain ⟨q, hq, hv⟩ := exists_bit_of_ne hσH0 h1
      exact mem_union_left _ (mem_image.2 ⟨edgeOf q, mem_edgeSupp hq, edgeG_edgeOf hv⟩)
  calc hammingNorm (faceArr KA KB σH c0)
      = (univ.filter fun f => faceArr KA KB σH c0 f ≠ 0).card := rfl
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ((edgeSupp x).image edgeG ∪ (vSupp c0).image fun v => v.2.2).card *
          (A.card * B.card) := by
        rw [← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun g _ => card_image_le.trans (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_prod]
    _ ≤ ((edgeSupp x).card + (vSupp c0).card) * (A.card * B.card) := by
        refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
        exact Nat.add_le_add card_image_le card_image_le
    _ = _ := mul_comm _ _

theorem card_diffSupp_le {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    {x : Qubit G A B ma mb → F2} {σH σV : Vx G → A × B → F2}
    (hσd : ∀ v, (∀ i j, (vertMat HA HB *ᵥ x) (v, i, j) = 0) → σH v = σV v) :
    (diffSupp σH σV).card ≤ (vSupp (vertMat HA HB *ᵥ x)).card := by
  refine card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hc
  simp only [not_exists, not_not] at hc
  refine (mem_filter.1 hv).2 (funext fun p => ?_)
  rw [hσd v hc, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-! ### Small-set boundary expansion -/

/-- **Small-set boundary expansion from small-set co-boundary expansion of the dual complex**,
with other constants than the second statement of Theorem `thm:co-expansion-implies-expansion` of
Dinur, Hsieh, Lin and Vidick (arXiv:2206.07750).

Let `H_A`, `H_B` have independent rows, and let the rows of `K_A`, `K_B` span `C_A = ker H_A`,
`C_B = ker H_B`. Suppose the complex `X(C_A^⊥, C_B^⊥)` of `K_A`, `K_B` is a small-set
co-boundary expander with parameters `β` and `γ` on cochains with fewer than `D` nonzero edges:
every such `c¹` has `c⁰` with `β ‖c¹ + δ⁰ c⁰‖_E ≤ ‖δ¹ c¹‖_F` and `‖c⁰‖_V ≤ γ ‖c¹‖_E`. Then every
chain `x` of `X(C_A, C_B)` with `2 (|A| + |B|) ‖x‖_E < D` has `c₂` with
`‖x + ∂₂ c₂‖_E ≤ (|A| |B| + M + M |A| |B| / β) ‖∂₁ x‖_V` and
`‖c₂‖_F ≤ |A| |B| (1 + 2 (|A| + |B|) γ₊) ‖x‖_E`, where `M = max |A| |B|` and `γ₊ = max γ 0`.
Norms count nonzero edges, vertices and faces.

For `|A| = |B| = Δ` the first constant is `Δ² + Δ + Δ³ / β`, as in the source. The source has
`Δ + Δ² γ` for the second, and counted in edges its proof keeps the small-set bound, where here
it is divided by `4Δ`. Its proof uses `‖s₂(V₀₀, E_{*0})‖_F ≤ Δ ‖c₁‖_E` and `‖c¹‖_E ≤ ‖c₁‖_E`,
which are not justified (`docs/paper-gaps/dhlv_systolic_step1.tex`). The source divides by `β`,
so `0 < β` here. -/
theorem smallSetBoundary_of_dual {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y) {D β γ : ℝ} (hβ : 0 < β)
    (hd : ∀ c : Qubit G A B ka kb → F2, ((edgeSupp c).card : ℝ) < D →
      ∃ c0 : VCheck G ka kb → F2,
        β * (edgeSupp (c + c0 ᵥ* vertMat KA KB)).card ≤ hammingNorm (faceMat KA KB *ᵥ c) ∧
          ((vSupp c0).card : ℝ) ≤ γ * (edgeSupp c).card)
    {x : Qubit G A B ma mb → F2}
    (hx : ((2 * (B.card + A.card) * (edgeSupp x).card : ℕ) : ℝ) < D) :
    ∃ c2 : Face G A B → F2,
      ((edgeSupp (x + c2 ᵥ* faceMat HA HB)).card : ℝ) ≤
          (A.card * B.card + max A.card B.card + max A.card B.card * (A.card * B.card) / β) *
            (vSupp (vertMat HA HB *ᵥ x)).card ∧
        (hammingNorm c2 : ℝ) ≤
          A.card * B.card * (1 + 2 * (B.card + A.card) * max γ 0) * (edgeSupp x).card := by
  have sA : Function.Surjective HA.mulVecLin := fun y => by
    simpa using hA.mulVec_surjective y
  have sB : Function.Surjective HB.mulVecLin := fun y => by
    simpa using hB.mulVec_surjective y
  choose σH σV hσH hσV hσ0 hσd using exists_local_pair sA sB x
  have exA : ∀ e', ∃ z, z ᵥ* KA = tH σH e' ∧ (tH σH e' = 0 → z = 0) := fun e' => by
    by_cases h0 : tH σH e' = 0
    · exact ⟨0, by rw [zero_vecMul, h0], fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := hkerA _ (mulVec_tH hσH e')
      exact ⟨z, hz, fun h => absurd h h0⟩
  have exB : ∀ e', ∃ z, z ᵥ* KB = tV σV e' ∧ (tV σV e' = 0 → z = 0) := fun e' => by
    by_cases h0 : tV σV e' = 0
    · exact ⟨0, by rw [zero_vecMul, h0], fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := hkerB _ (mulVec_tV hσV e')
      exact ⟨z, hz, fun h => absurd h h0⟩
  choose yH hyH hyH0 using exA
  choose yV hyV hyV0 using exB
  have hnear := isNear_dualCochain (fun v h1 h2 => (hσ0 v h1 h2).1)
    (fun v h1 h2 => (hσ0 v h1 h2).2) hyH0 hyV0
  have hc1 := card_edgeSupp_le_of_isNear hnear
  have hc1R : ((edgeSupp (dualCochain yH yV)).card : ℝ) ≤
      ((2 * (B.card + A.card) * (edgeSupp x).card : ℕ) : ℝ) := by exact_mod_cast hc1
  obtain ⟨c0, hβc, hγc⟩ := hd _ (hc1R.trans_lt hx)
  refine ⟨faceArr KA KB σH c0, ?_, ?_⟩
  · have hR := card_edgeSupp_residual_le hKA hKB hσH hσV hyH hyV c0
    have hF := hammingNorm_faceMat_dualCochain_le KA KB hyH hyV
    have hN := card_diffSupp_le hσd
    set N := (diffSupp σH σV).card
    set V := (vSupp (vertMat HA HB *ᵥ x)).card
    set E' := (edgeSupp (dualCochain yH yV + c0 ᵥ* vertMat KA KB)).card
    set M := max A.card B.card
    have hRR : ((edgeSupp (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB)).card : ℝ) ≤
        (A.card * B.card + M) * N + M * E' := by exact_mod_cast hR
    have hFR : β * E' ≤ A.card * B.card * N :=
      hβc.trans (by exact_mod_cast hF)
    have hE' : (E' : ℝ) ≤ A.card * B.card * N / β := by
      rw [le_div_iff₀ hβ]; linarith
    have hNV : (N : ℝ) ≤ V := by exact_mod_cast hN
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hab : (0 : ℝ) ≤ A.card * B.card := by positivity
    calc ((edgeSupp (x + faceArr KA KB σH c0 ᵥ* faceMat HA HB)).card : ℝ)
        ≤ (A.card * B.card + M) * N + M * (A.card * B.card * N / β) := by
          have := mul_le_mul_of_nonneg_left hE' hM
          linarith
      _ = (A.card * B.card + M + M * (A.card * B.card) / β) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNV (by positivity)
  · have hC := hammingNorm_faceArr_le KA KB (fun v h1 h2 => (hσ0 v h1 h2).1) c0
    have hCR : (hammingNorm (faceArr KA KB σH c0) : ℝ) ≤
        A.card * B.card * ((edgeSupp x).card + (vSupp c0).card) := by exact_mod_cast hC
    have hγ' : ((vSupp c0).card : ℝ) ≤ max γ 0 * (2 * (B.card + A.card) * (edgeSupp x).card) := by
      refine hγc.trans ((mul_le_mul_of_nonneg_right (le_max_left γ 0) (Nat.cast_nonneg _)).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right γ 0)
      exact_mod_cast hc1
    have hab : (0 : ℝ) ≤ A.card * B.card := by positivity
    calc (hammingNorm (faceArr KA KB σH c0) : ℝ)
        ≤ A.card * B.card * ((edgeSupp x).card +
            max γ 0 * (2 * (B.card + A.card) * (edgeSupp x).card)) :=
          hCR.trans (mul_le_mul_of_nonneg_left (by linarith) hab)
      _ = _ := by ring

end DHLV
