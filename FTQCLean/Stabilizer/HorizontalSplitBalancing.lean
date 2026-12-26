/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DistanceBalancing
import FTQCLean.Stabilizer.HorizontalSplit

/-!
# Distance balancing respects the horizontal split

Breuckmann–Eberhardt (arXiv:2012.09271v3, `sec_explicit.tex`, line 6) apply the distance
balancing of Evra–Kaufman–Zémor (arXiv:2004.07935) to the horizontal subsystem code of
§`sec:subsystemofourthing` and state without proof that "the distance balancing … respects the
splitting into horizontal and vertical (co)homology classes". This file proves the statement in
the following form.

Let `C` be a based complex whose code at degree `1` carries a horizontal split
(`CSSCode.IsHorizontalSplit`) with vertical classes `V_X`, `V_Z` and horizontal qubits `P`, and let
`H` be a classical check matrix of full row rank. On the qubits `(C₁ × [m]) ⊕ (C₀ × [r])` of the
balanced code (`DistanceBalancing.code`) put

* `V_Z' = {x : x = 0 on C₀ × [r], every column x(·, a) in V_Z}`,
* `V_X' = {x : x = 0 on C₀ × [r], every column in V_X, every row x(c, ·) in ker H}`,
* `P' (c, a) = P c` and `P'` true on `C₀ × [r]`.

`balancedSplit` shows this is a horizontal split of the balanced code. The key identity is
`add_sum_tensorVec_mem_C_Z`: for a basis `g` of `ker H` with a dual family `e`, every cycle `x`
satisfies `x + Σᵢ κᵢ(x) ⊗ eᵢ ∈ C_Z'`, `κᵢ(x) = Σₐ gᵢ(a) x(·, a)`. The dressed `Z`-distance
transfers (`dressedZ_balancedSplit`), the number of logical qubits is at least `K l`
(`numLogical_mul_finrank_le_balanced`), and the dressed `X`-distance follows from the `X`-distance
of the balanced code.
-/

open Finset Matrix Module

namespace CSSCode.IsHorizontalSplit

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C : CSSCode ι} {VX VZ : LinearCode F2 ι}
  {P : ι → Prop} (S : C.IsHorizontalSplit VX VZ P)

omit [Fintype ι] [Fintype κ] in
theorem finrank_comap_equiv (e : ι ≃ κ) (D : LinearCode F2 ι) :
    finrank F2 (D.comap (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap) = finrank F2 D := by
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- Relabelling the qubits does not change the number of logical qubits of the horizontal
subsystem code. -/
theorem numLogical_reindex (e : ι ≃ κ) :
    (S.reindex e).subsystem.numLogical = S.subsystem.numLogical := by
  have h1 := (S.reindex e).numLogical_add
  have h2 := S.numLogical_add
  have h3 : Fintype.card κ = Fintype.card ι := (Fintype.card_congr e).symm
  have h4 : finrank F2 (C.reindex e).C_X = finrank F2 C.C_X := finrank_comap_equiv e C.C_X
  have h5 : finrank F2 ((C.reindex e).C_Z ⊔
      VZ.comap (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap : LinearCode F2 κ) =
      finrank F2 (C.C_Z ⊔ VZ : LinearCode F2 ι) := by
    change finrank F2 (C.C_Z.comap (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap ⊔
      VZ.comap (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap : LinearCode F2 κ) = _
    rw [Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm, ← Submodule.map_sup,
      LinearEquiv.finrank_map_eq]
  omega

/-- A complement of `C_Z + V_Z` in `C_X^⊥`: a space of `K` independent `Z`-logical
representatives. -/
theorem exists_logical_complement :
    ∃ L : LinearCode F2 ι, L ≤ C.C_X.dual ∧ L ⊓ (C.C_Z ⊔ VZ) = ⊥ ∧
      finrank F2 L = S.subsystem.numLogical := by
  set p := (C.C_Z ⊔ VZ).comap C.C_X.dual.subtype
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  refine ⟨q.map C.C_X.dual.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.property
  · refine eq_bot_iff.2 fun t ht => ?_
    obtain ⟨⟨z, hz, rfl⟩, h2⟩ := ht
    have h3 : z ∈ p := h2
    rw [Submodule.disjoint_def.1 hq.disjoint z h3 hz]
    exact Submodule.zero_mem _
  · have h1 := Submodule.finrank_add_eq_of_isCompl hq
    have h2 : finrank F2 p = finrank F2 (C.C_Z ⊔ VZ : LinearCode F2 ι) :=
      (Submodule.comapSubtypeEquivOfLe S.gaugeZ_le).finrank_eq
    have h3 := S.numLogical_add_finrank
    rw [Submodule.finrank_map_subtype_eq]
    omega

end CSSCode.IsHorizontalSplit

namespace DistanceBalancing

variable {C : BasedComplex} {R M : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M]
  {H : Matrix R M F2}

/-! ### Slices and tensors -/

variable (C R) in
/-- The tensor `κ ⊗ f` on `C₁ × [m]`, extended by zero on `C₀ × [r]`. -/
def tensorVec (f : M → F2) : (C.Cell 1 → F2) →ₗ[F2] (Qubit C R M → F2) where
  toFun κ := Sum.elim (fun p => κ p.1 * f p.2) 0
  map_add' κ κ' := funext fun q => by cases q <;> simp [add_mul]
  map_smul' c κ := funext fun q => by cases q <;> simp [mul_assoc]

variable (C R) in
/-- The slice `κ_g(x) = Σₐ g(a) x(·, a)` of a vector on the qubits along `g : [m] → 𝔽₂`. -/
def slice (g : M → F2) : (Qubit C R M → F2) →ₗ[F2] (C.Cell 1 → F2) where
  toFun x c1 := ∑ a, g a * x (Sum.inl (c1, a))
  map_add' x y := funext fun c1 => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := funext fun c1 => by simp [Finset.mul_sum, mul_left_comm]

omit [Fintype R] [DecidableEq R] [DecidableEq M] in
theorem slice_apply (g : M → F2) (x : Qubit C R M → F2) (c1 : C.Cell 1) :
    slice C R g x c1 = ∑ a, g a * colX x a c1 :=
  rfl

omit [Fintype R] [DecidableEq R] [DecidableEq M] in
theorem slice_eq_sum (g : M → F2) (x : Qubit C R M → F2) :
    slice C R g x = ∑ a, g a • colX x a := by
  funext c1
  simp [slice_apply, Finset.sum_apply]

omit [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M] in
theorem colX_tensorVec (f : M → F2) (κ : C.Cell 1 → F2) (a : M) :
    colX (tensorVec C R f κ) a = f a • κ :=
  funext fun c1 => by simp [colX, tensorVec, mul_comm]

omit [Fintype R] [DecidableEq R] [DecidableEq M] in
theorem slice_tensorVec (g f : M → F2) (κ : C.Cell 1 → F2) :
    slice C R g (tensorVec C R f κ) = (g ⬝ᵥ f) • κ := by
  funext c1
  simp only [slice_apply, colX_tensorVec, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq R] in
/-- `κ ⊗ f` is a cycle of the balanced code whenever `κ` is a cycle of `C`. -/
theorem checkX_mulVec_tensorVec (f : M → F2) {κ : C.Cell 1 → F2} (hκ : C.d 0 *ᵥ κ = 0) :
    checkX C H *ᵥ tensorVec C R f κ = 0 := by
  funext ⟨c0, a⟩
  have h2 : (fun b => colY (tensorVec C R f κ) b c0) = 0 := funext fun _ => rfl
  rw [checkX_mulVec_apply, colX_tensorVec, h2, Matrix.mulVec_smul, hκ, smul_zero,
    Matrix.zero_vecMul]
  simp

omit [DecidableEq R] in
/-- The slice of a cycle along a classical codeword is a cycle of `C` (EKZ, arXiv:2004.07935,
Theorem `thm:product`, first step; `zDistGE_code`). -/
theorem d_zero_mulVec_slice {g : M → F2} (hg : H *ᵥ g = 0) {x : Qubit C R M → F2}
    (hx : checkX C H *ᵥ x = 0) : C.d 0 *ᵥ slice C R g x = 0 := by
  funext c0
  have hcyc : ∀ a, (C.d 0 *ᵥ colX x a) c0 = ((fun b => colY x b c0) ᵥ* H) a := fun a =>
    (CharTwo.add_eq_zero (R := F2)).1 (by rw [← checkX_mulVec_apply, hx, Pi.zero_apply])
  have h1 : (C.d 0 *ᵥ slice C R g x) c0 = ∑ a, g a * (C.d 0 *ᵥ colX x a) c0 := by
    simp only [slice_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, Pi.zero_apply]
  simp only [hcyc]
  rw [show ∑ a, g a * ((fun b => colY x b c0) ᵥ* H) a =
      (fun b => colY x b c0) ⬝ᵥ (H *ᵥ g) by
    rw [dotProduct_mulVec, dotProduct_comm]; rfl, hg, dotProduct_zero]

/-- The slice of a `Z`-stabilizer along a classical codeword is a `Z`-stabilizer of `C`. -/
theorem slice_vecMul_checkZ {g : M → F2} (hg : H *ᵥ g = 0)
    (w : (C.Cell 2 × M) ⊕ (C.Cell 1 × R) → F2) :
    slice C R g (w ᵥ* checkZ C H) =
      (fun c2 => ∑ a, g a * w (Sum.inl (c2, a))) ᵥ* (C.d 1)ᵀ := by
  funext c1
  rw [Matrix.vecMul_transpose, slice_apply]
  have h1 : ∀ a, colX (w ᵥ* checkZ C H) a c1 =
      (C.d 1 *ᵥ fun c2 => w (Sum.inl (c2, a))) c1 +
        ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a := fun a => vecMul_checkZ_inl w c1 a
  simp only [h1, mul_add, Finset.sum_add_distrib]
  have h2 : ∑ a, g a * ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a = 0 := by
    rw [show ∑ a, g a * ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a =
        (fun b => w (Sum.inr (c1, b))) ⬝ᵥ (H *ᵥ g) by
      rw [dotProduct_mulVec, dotProduct_comm]; rfl, hg, dotProduct_zero]
  rw [h2, add_zero]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `b ⊗ f` is a `Z`-stabilizer of the balanced code whenever `b` is one of `C`. -/
theorem tensorVec_mem_ofGenerator (f : M → F2) {b : C.Cell 1 → F2}
    (hb : b ∈ LinearCode.ofGenerator (C.d 1)ᵀ) :
    tensorVec C R f b ∈ (code C H).C_Z := by
  obtain ⟨u, rfl⟩ := LinearCode.mem_ofGenerator.1 hb
  refine LinearCode.mem_ofGenerator.2
    ⟨Sum.elim (fun p => u p.1 * f p.2) 0, funext fun q => ?_⟩
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [vecMul_checkZ_inl]
    have h0 : (fun b => (Sum.elim (fun p : C.Cell 2 × M => u p.1 * f p.2)
        (0 : C.Cell 1 × R → F2)) (Sum.inr (c1, b))) = 0 := funext fun _ => rfl
    rw [h0, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    simp only [Sum.elim_inl, tensorVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul_transpose,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [vecMul_checkZ_inr]
    have h0 : (fun c1 => (Sum.elim (fun p : C.Cell 2 × M => u p.1 * f p.2)
        (0 : C.Cell 1 × R → F2)) (Sum.inr (c1, b))) = 0 := funext fun _ => rfl
    rw [h0, Matrix.mulVec_zero]
    rfl

/-! ### Biorthogonal kernel bases -/

omit [DecidableEq R] [DecidableEq M] in
variable (H) in
/-- A basis `g` of `ker H` with a biorthogonal family `e` (`g j ⬝ e i = δᵢⱼ`), and the
decomposition `v = Σᵢ (v ⬝ gᵢ) eᵢ + W H` (`exists_dualBasis_kernel`, with biorthogonality and the
dimension recorded). -/
theorem exists_biorthogonal_kernel :
    ∃ (g e : Fin (finrank F2 (LinearCode.ofCheck H)) → M → F2), (∀ i, H *ᵥ g i = 0) ∧
      (∀ i j, g j ⬝ᵥ e i = if i = j then 1 else 0) ∧
      ∀ v : M → F2, ∃ W : R → F2, v = (∑ i, (v ⬝ᵥ g i) • e i) + W ᵥ* H := by
  classical
  set K := LinearCode.ofCheck H
  let b := Module.finBasis F2 K
  set l := Module.finrank F2 K
  let g : Fin l → M → F2 := fun i => (b i : M → F2)
  let G : Matrix (Fin l) M F2 := Matrix.of g
  have hG : G.rank = l := by
    have hli : LinearIndependent F2 G.row :=
      (b.linearIndependent.map' K.subtype K.ker_subtype)
    simpa using hli.rank_matrix
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.2 (hG.trans (Fintype.card_fin l).symm)
  choose e he using fun i : Fin l => hsurj (Pi.single i 1)
  have hej : ∀ i j, g j ⬝ᵥ e i = if i = j then 1 else 0 := fun i j => by
    have := congrFun (he i) j
    simp only [G, Matrix.mulVec, Matrix.of_apply] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  refine ⟨g, e, fun i => LinearCode.mem_ofCheck.1 (b i).property, hej, fun v => ?_⟩
  set u := v - ∑ i, (v ⬝ᵥ g i) • e i
  have hu : u ∈ LinearCode.ofGenerator H := by
    rw [← LinearCode.dual_ofCheck, LinearCode.mem_dual]
    intro f hf
    have hrep := b.sum_repr ⟨f, hf⟩
    have hf' : f = ∑ j, b.repr ⟨f, hf⟩ j • g j := by
      have := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hf', sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct]
    have hj : g j ⬝ᵥ u = 0 := by
      simp only [u, dotProduct_sub, dotProduct_sum, dotProduct_smul, hej, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        dotProduct_comm v, sub_self]
    rw [hj, smul_zero]
  obtain ⟨W, hW⟩ := LinearCode.mem_ofGenerator.1 hu
  exact ⟨W, by rw [hW, add_sub_cancel]⟩

/-! ### The decomposition of a cycle -/

/-- **A cycle all of whose slices along `ker H` are boundaries is a boundary** (EKZ,
arXiv:2004.07935, Theorem `thm:product`, second step; the second half of `zDistGE_code`). -/
theorem mem_ofGenerator_checkZ_of_slice (hH : H.rank = Fintype.card R) {l : ℕ}
    {g e : Fin l → M → F2} (hdec : ∀ v : M → F2, ∃ W : R → F2,
      v = (∑ i, (v ⬝ᵥ g i) • e i) + W ᵥ* H)
    {x : Qubit C R M → F2} (hx : checkX C H *ᵥ x = 0)
    (hb : ∀ i, slice C R (g i) x ∈ LinearCode.ofGenerator (C.d 1)ᵀ) :
    x ∈ LinearCode.ofGenerator (checkZ C H) := by
  classical
  choose z hz using fun i => LinearCode.mem_ofGenerator.1 (hb i)
  choose W hW using fun c1 => hdec fun a => colX x a c1
  let w : (C.Cell 2 × M) ⊕ (C.Cell 1 × R) → F2 :=
    Sum.elim (fun p => ∑ i, z i p.1 * e i p.2) (fun p => W p.1 p.2)
  have hinl : ∀ c1 a, (w ᵥ* checkZ C H) (Sum.inl (c1, a)) = x (Sum.inl (c1, a)) := by
    intro c1 a
    rw [vecMul_checkZ_inl]
    have hz' : ∀ i, (fun c1 => ∑ a, g i a * colX x a c1) = C.d 1 *ᵥ z i := fun i => by
      rw [← Matrix.vecMul_transpose, hz]
      rfl
    have h1 : (C.d 1 *ᵥ fun c2 => w (Sum.inl (c2, a))) c1 =
        ∑ i, (C.d 1 *ᵥ z i) c1 * e i a := by
      simp only [w, Sum.elim_inl, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 := congrFun (hW c1) a
    rw [h1]
    simp only [w, Sum.elim_inr]
    rw [show x (Sum.inl (c1, a)) = colX x a c1 from rfl, h2, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hz' i]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  set y := x + w ᵥ* checkZ C H
  have hy : checkX C H *ᵥ y = 0 := by
    rw [Matrix.mulVec_add, hx, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      checkX_mul_checkZ_transpose, Matrix.zero_mulVec, add_zero]
  have hyl : ∀ a, colX y a = 0 := fun a => funext fun c1 => by
    simp only [colX, y, Pi.add_apply, hinl, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hyr : ∀ c0 b, colY y b c0 = 0 := by
    intro c0
    have : (fun b => colY y b c0) ᵥ* H = 0 ᵥ* H := funext fun a => by
      have := checkX_mulVec_apply (H := H) y c0 a
      rw [hy, hyl, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply, zero_add] at this
      rw [Matrix.zero_vecMul]
      exact this.symm
    exact fun b => congrFun (vecMul_injective_of_rank hH this) b
  have hy0 : y = 0 := funext fun q => by
    rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
    · exact congrFun (hyl a) c1
    · exact hyr c0 b
  have : x = w ᵥ* checkZ C H := by
    have := congrArg (· + w ᵥ* checkZ C H) hy0
    simp only [y, add_assoc, zero_add] at this
    rwa [ZModModule.add_self, add_zero] at this
  rw [this]
  exact LinearCode.vecMul_mem_ofGenerator _ _

/-- **Decomposition of a cycle of the balanced code**: for a basis `g` of `ker H` with a
biorthogonal family `e`, `x + Σᵢ κ_{gᵢ}(x) ⊗ eᵢ` is a `Z`-stabilizer for every cycle `x`. This is
the content of "distance balancing respects the splitting" (arXiv:2012.09271v3, `sec_explicit.tex`,
line 6): modulo stabilizers a cycle is determined by its slices, which are cycles of `C`. -/
theorem add_sum_tensorVec_mem (hH : H.rank = Fintype.card R) {l : ℕ}
    {g e : Fin l → M → F2} (hg : ∀ i, H *ᵥ g i = 0)
    (hge : ∀ i j, g j ⬝ᵥ e i = if i = j then 1 else 0)
    (hdec : ∀ v : M → F2, ∃ W : R → F2, v = (∑ i, (v ⬝ᵥ g i) • e i) + W ᵥ* H)
    {x : Qubit C R M → F2} (hx : checkX C H *ᵥ x = 0) :
    x + ∑ i, tensorVec C R (e i) (slice C R (g i) x) ∈ LinearCode.ofGenerator (checkZ C H) := by
  refine mem_ofGenerator_checkZ_of_slice hH hdec ?_ fun j => ?_
  · rw [Matrix.mulVec_add, hx, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => checkX_mulVec_tensorVec _ (d_zero_mulVec_slice (hg i) hx)
  · rw [map_add, map_sum]
    simp only [slice_tensorVec, hge, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [ZModModule.add_self]
    exact Submodule.zero_mem _

/-! ### The balanced vertical classes -/

variable (C R M) in
/-- The vectors vanishing on `C₀ × [r]` all of whose columns lie in `V`: `V ⊗ 𝔽₂^m`. -/
def vertTensor (V : LinearCode F2 (C.Cell 1)) : LinearCode F2 (Qubit C R M) where
  carrier := {x | (∀ q, x (Sum.inr q) = 0) ∧ ∀ a, colX x a ∈ V}
  add_mem' hx hy := ⟨fun q => by simp [hx.1 q, hy.1 q], fun a => V.add_mem (hx.2 a) (hy.2 a)⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => V.zero_mem⟩
  smul_mem' c x hx := ⟨fun q => by simp [hx.1 q], fun a => V.smul_mem c (hx.2 a)⟩

variable (C) in
/-- The vectors vanishing on `C₀ × [r]` all of whose rows `x(c, ·)` lie in `ker H`. -/
def rowKernel (H : Matrix R M F2) : LinearCode F2 (Qubit C R M) where
  carrier := {x | (∀ q, x (Sum.inr q) = 0) ∧ ∀ c1, H *ᵥ (fun a => x (Sum.inl (c1, a))) = 0}
  add_mem' {x y} hx hy := ⟨fun q => by simp [hx.1 q, hy.1 q], fun c1 => by
    rw [show (fun a => (x + y) (Sum.inl (c1, a))) =
      ((fun a => x (Sum.inl (c1, a))) + (fun a => y (Sum.inl (c1, a)))) from rfl,
      Matrix.mulVec_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => Matrix.mulVec_zero _⟩
  smul_mem' c x hx := ⟨fun q => by simp [hx.1 q], fun c1 => by
    rw [show (fun a => (c • x) (Sum.inl (c1, a))) = c • (fun a => x (Sum.inl (c1, a))) from rfl,
      Matrix.mulVec_smul, hx.2, smul_zero]⟩

omit [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M] in
theorem tensorVec_mem_vertTensor (f : M → F2) {V : LinearCode F2 (C.Cell 1)}
    {v : C.Cell 1 → F2} (hv : v ∈ V) : tensorVec C R f v ∈ vertTensor C R M V :=
  ⟨fun _ => rfl, fun a => by rw [colX_tensorVec]; exact V.smul_mem _ hv⟩

omit [Fintype R] [DecidableEq R] [DecidableEq M] in
theorem slice_mem_of_mem_vertTensor (g : M → F2) {V : LinearCode F2 (C.Cell 1)}
    {x : Qubit C R M → F2} (hx : x ∈ vertTensor C R M V) : slice C R g x ∈ V := by
  rw [slice_eq_sum]
  exact V.sum_mem fun a _ => V.smul_mem _ (hx.2 a)

/-- A slice along `ker H` takes `C_Z' + (V ⊗ 𝔽₂^m)` into `C_Z + V`. -/
theorem slice_mem_sup {g : M → F2} (hg : H *ᵥ g = 0) {V : LinearCode F2 (C.Cell 1)}
    {x : Qubit C R M → F2}
    (hx : x ∈ (code C H).C_Z ⊔ vertTensor C R M V) :
    slice C R g x ∈ LinearCode.ofGenerator (C.d 1)ᵀ ⊔ V := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (slice_mem_of_mem_vertTensor g hb)
  obtain ⟨w, rfl⟩ := LinearCode.mem_ofGenerator.1 ha
  rw [slice_vecMul_checkZ hg]
  exact LinearCode.vecMul_mem_ofGenerator _ _

/-- **Core of the balanced split**: if every slice `κ_{gᵢ}(x)` of a cycle `x`, corrected by
`yᵢ`, lies in `C_Z + V`, then `x + Σᵢ yᵢ ⊗ eᵢ` lies in `C_Z' + V ⊗ 𝔽₂^m`. -/
theorem add_sum_tensorVec_mem_sup (hH : H.rank = Fintype.card R) {l : ℕ}
    {g e : Fin l → M → F2} (hg : ∀ i, H *ᵥ g i = 0)
    (hge : ∀ i j, g j ⬝ᵥ e i = if i = j then 1 else 0)
    (hdec : ∀ v : M → F2, ∃ W : R → F2, v = (∑ i, (v ⬝ᵥ g i) • e i) + W ᵥ* H)
    {V : LinearCode F2 (C.Cell 1)} {x : Qubit C R M → F2} (hx : checkX C H *ᵥ x = 0)
    {y : Fin l → C.Cell 1 → F2}
    (hy : ∀ i, slice C R (g i) x + y i ∈ LinearCode.ofGenerator (C.d 1)ᵀ ⊔ V) :
    x + ∑ i, tensorVec C R (e i) (y i) ∈
      LinearCode.ofGenerator (checkZ C H) ⊔ vertTensor C R M V := by
  set A := ∑ i, tensorVec C R (e i) (slice C R (g i) x)
  have h1 := add_sum_tensorVec_mem hH hg hge hdec hx
  have h2 : ∑ i, tensorVec C R (e i) (slice C R (g i) x + y i) ∈
      LinearCode.ofGenerator (checkZ C H) ⊔ vertTensor C R M V := by
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨b, hb, v, hv, hbv⟩ := Submodule.mem_sup.1 (hy i)
    rw [← hbv, map_add]
    exact Submodule.add_mem_sup (tensorVec_mem_ofGenerator _ hb) (tensorVec_mem_vertTensor _ hv)
  have h3 : x + ∑ i, tensorVec C R (e i) (y i) =
      (x + A) + ∑ i, tensorVec C R (e i) (slice C R (g i) x + y i) := by
    simp only [map_add, Finset.sum_add_distrib, A]
    rw [add_assoc, ← add_assoc A A, ZModModule.add_self, zero_add]
  rw [h3]
  exact Submodule.add_mem _ (Submodule.mem_sup_left h1) h2

/-! ### The balanced horizontal split -/

variable {VX VZ : LinearCode F2 (C.Cell 1)} {P : C.Cell 1 → Prop}

theorem mem_C_X_dual_code {x : Qubit C R M → F2} :
    x ∈ (code C H).C_X.dual ↔ checkX C H *ᵥ x = 0 := by
  change x ∈ (LinearCode.ofGenerator (checkX C H)).dual ↔ _
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

omit [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M] in
theorem mem_C_X_dual_css {κ : C.Cell 1 → F2} : κ ∈ (C.css 0).C_X.dual ↔ C.d 0 *ᵥ κ = 0 := by
  change κ ∈ (LinearCode.ofGenerator (C.d 0)).dual ↔ _
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

variable (H) in
/-- **Distance balancing respects the horizontal split** (arXiv:2012.09271v3, `sec_explicit.tex`,
line 6, stated there without proof). Given a horizontal split `S` of the code `D = C.css 0` at
degree `1` and classical checks `H` of full row rank, the balanced code
`DistanceBalancing.code C H` has the horizontal split with `V_Z' = V_Z ⊗ 𝔽₂^m`,
`V_X' = (V_X ⊗ 𝔽₂^m) ∩ (C₁ ⊗ ker H)` (both zero on `C₀ × [r]`) and horizontal qubits
`P' (c, a) = P c`, all of `C₀ × [r]`. The splitting vector of a cycle `x` is
`Σᵢ yᵢ ⊗ eᵢ`, `yᵢ` the splitting vector of the slice `κ_{gᵢ}(x)` (`add_sum_tensorVec_mem_sup`). -/
theorem balancedSplit (hH : H.rank = Fintype.card R) {D : CSSCode (C.Cell 1)} (hD : C.css 0 = D)
    (S : D.IsHorizontalSplit VX VZ P) :
    (code C H).IsHorizontalSplit (vertTensor C R M VX ⊓ rowKernel C H) (vertTensor C R M VZ)
      (Sum.elim (fun p => P p.1) fun _ => True) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun w hw q hq => ?_, fun z hz => ?_⟩
  · subst hD
    change x ∈ (LinearCode.ofGenerator (checkZ C H)).dual
    rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext q
    rcases q with ⟨c2, a⟩ | ⟨c1, b⟩
    · rw [checkZ_mulVec_inl]
      have h := S.VX_le (hx.1.2 a)
      change colX x a ∈ (LinearCode.ofGenerator (C.d 1)ᵀ).dual at h
      rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at h
      rw [h]
      rfl
    · rw [checkZ_mulVec_inr]
      have h0 : colY x b = 0 := funext fun c0 => hx.1.1 (c0, b)
      have h1 : (fun a => colX x a c1) = fun a => x (Sum.inl (c1, a)) := rfl
      rw [h0, Matrix.mulVec_zero, h1, hx.2.2 c1]
      simp
  · subst hD
    rw [mem_C_X_dual_code]
    funext ⟨c0, a⟩
    rw [checkX_mulVec_apply]
    have h := mem_C_X_dual_css.1 (S.VZ_le (hx.2 a))
    have h0 : (fun b => colY x b c0) = 0 := funext fun b => hx.1 (c0, b)
    rw [h, h0, Matrix.zero_vecMul]
    simp
  · rcases q with ⟨c1, a⟩ | q
    · exact S.VX_vanish _ (hw.1.2 a) c1 hq
    · exact hw.1.1 q
  · have hx := mem_C_X_dual_code.1 hz
    obtain ⟨g, e, hg, hge, hdec⟩ := exists_biorthogonal_kernel H
    subst hD
    have hκ : ∀ i, slice C R (g i) z ∈ (C.css 0).C_X.dual := fun i =>
      mem_C_X_dual_css.2 (d_zero_mulVec_slice (hg i) hx)
    choose y hyP hy using fun i => S.split _ (hκ i)
    refine ⟨∑ i, tensorVec C R (e i) (y i), fun q hq => ?_,
      add_sum_tensorVec_mem_sup hH hg hge hdec hx hy⟩
    rcases q with ⟨c1, a⟩ | q
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [tensorVec, hyP i c1 hq]
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => rfl

/-- **Dressed `Z`-distance of the balanced subsystem code**: if every `Z`-logical candidate of
`D` of weight below `d` lies in `C_Z + V_Z`, the same holds for the balanced code and its split.
The slices of `x` have weight at most `|x|` (`hammingNorm_sum_mul_le`). -/
theorem dressedZ_balancedSplit (hH : H.rank = Fintype.card R) {D : CSSCode (C.Cell 1)}
    (hD : C.css 0 = D) (S : D.IsHorizontalSplit VX VZ P) {d : ℕ}
    (h : ∀ z ∈ D.C_X.dual, hammingNorm z < d → z ∈ D.C_Z ⊔ VZ) :
    ∀ x ∈ (code C H).C_X.dual, hammingNorm x < d →
      x ∈ (code C H).C_Z ⊔ vertTensor C R M VZ := by
  intro x hx hw
  have hx' := mem_C_X_dual_code.1 hx
  obtain ⟨g, e, hg, hge, hdec⟩ := exists_biorthogonal_kernel H
  subst hD
  have hy : ∀ i, slice C R (g i) x + (0 : C.Cell 1 → F2) ∈
      LinearCode.ofGenerator (C.d 1)ᵀ ⊔ VZ := fun i => by
    rw [add_zero]
    refine h _ (mem_C_X_dual_css.2 (d_zero_mulVec_slice (hg i) hx')) ?_
    change hammingNorm (fun c1 => ∑ a, g i a * colX x a c1) < d
    exact ((hammingNorm_sum_mul_le (g i) fun a => colX x a).trans
      (sum_hammingNorm_colX_le x)).trans_lt hw
  have := add_sum_tensorVec_mem_sup hH hg hge hdec hx' hy
  simp only [map_zero, Finset.sum_const_zero, add_zero] at this
  exact this

/-- **Logical qubits of the balanced subsystem code**: at least `K l`, `K` the number of logical
qubits of the subsystem code of `S` and `l = dim ker H`. The space `{Σᵢ κᵢ ⊗ eᵢ : κᵢ ∈ L}`, `L` a
complement of `C_Z + V_Z` in `C_X^⊥`, meets `C_Z' + V_Z'` only in `0`, since the slice along `gⱼ`
recovers `κⱼ` (`slice_mem_sup`). -/
theorem numLogical_mul_finrank_le_balanced (hH : H.rank = Fintype.card R)
    {D : CSSCode (C.Cell 1)} (hD : C.css 0 = D) (S : D.IsHorizontalSplit VX VZ P) :
    S.subsystem.numLogical * finrank F2 (LinearCode.ofCheck H) ≤
      (balancedSplit H hH hD S).subsystem.numLogical := by
  obtain ⟨g, e, hg, hge, hdec⟩ := exists_biorthogonal_kernel H
  subst hD
  obtain ⟨L, hL, hLd, hLr⟩ := S.exists_logical_complement
  let Φ : (Fin (finrank F2 (LinearCode.ofCheck H)) → L) →ₗ[F2] (Qubit C R M → F2) :=
    ∑ i, (tensorVec C R (e i)).comp (L.subtype.comp (LinearMap.proj i))
  have hΦ : ∀ κs, Φ κs = ∑ i, tensorVec C R (e i) (κs i) := fun κs => by
    simp [Φ]
  have hslice : ∀ κs j, slice C R (g j) (Φ κs) = κs j := fun κs j => by
    rw [hΦ, map_sum]
    simp only [slice_tensorVec, hge, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hkey : ∀ κs, Φ κs ∈ LinearCode.ofGenerator (checkZ C H) ⊔ vertTensor C R M VZ →
      κs = 0 := fun κs hκ => by
    funext j
    have h1 := slice_mem_sup (hg j) hκ
    rw [hslice] at h1
    have h2 : ((κs j : L) : C.Cell 1 → F2) ∈ L ⊓ ((C.css 0).C_Z ⊔ VZ) := ⟨(κs j).property, h1⟩
    rw [hLd, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro κs hκ
    exact hkey κs (by rw [LinearMap.mem_ker.1 hκ]; exact Submodule.zero_mem _)
  have hdim : finrank F2 (LinearMap.range Φ) =
      S.subsystem.numLogical * finrank F2 (LinearCode.ofCheck H) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp [hLr, mul_comm]
  rw [← hdim]
  refine CSSCode.IsHorizontalSplit.finrank_le_numLogical _ ?_ ?_
  · rintro _ ⟨κs, rfl⟩
    rw [hΦ]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact mem_C_X_dual_code.2 (checkX_mulVec_tensorVec _ (mem_C_X_dual_css.1 (hL (κs i).property)))
  · refine eq_bot_iff.2 fun t ht => ?_
    obtain ⟨⟨κs, rfl⟩, h2⟩ := ht
    rw [hkey κs h2, map_zero]
    exact Submodule.zero_mem _

/-- **Dressed distance of the balanced subsystem code**: with `X`-distance at least `d_X` of
`C.css 0`, classical distance at least `d_c` and the dressed `Z`-condition below `d_Z` for `S`,
the balanced subsystem code has dressed distance at least `min(d_X d_c, d_Z)` (EKZ,
arXiv:2004.07935, Theorem `thm:product`; `xDistGE_code`, `dressedZ_balancedSplit`). -/
theorem dressedDistGE_balancedSplit (hH : H.rank = Fintype.card R) {D : CSSCode (C.Cell 1)}
    (hD : C.css 0 = D) (S : D.IsHorizontalSplit VX VZ P) {dX dc dZ : ℕ} (hX : (C.css 0).XDistGE dX)
    (hdc : ∀ v, H *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v)
    (hZ : ∀ z ∈ D.C_X.dual, hammingNorm z < dZ → z ∈ D.C_Z ⊔ VZ) :
    (balancedSplit H hH hD S).subsystem.DressedDistGE (min (dX * dc) dZ) :=
  (balancedSplit H hH hD S).dressedDistGE
    (fun x hx hw => Submodule.mem_sup_left (xDistGE_code hH hX hdc x hx hw))
    (dressedZ_balancedSplit hH hD S hZ)

end DistanceBalancing
