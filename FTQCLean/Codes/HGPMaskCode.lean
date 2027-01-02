/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GridPPMReadout
import FTQCLean.Codes.HGPGridPPMFaultDistanceBounds

/-!
# Mask-code realization of Step 4 of HGP grid Pauli product measurements

Xu et al., arXiv:2407.18490, §IV.A (Def. `def:GPPMs`, Alg. `alg:HGP_grid_PPMs`, Steps 1–5);
fault distance via arXiv:2610.10731, SI, Prop. `prop:fd` (`HomMeasFault`).

Previously (`FTQCLean/Stabilizer/ProductCodes/HGP/GridPPMReadout.lean`, recorded as a scope
restriction in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex` §7), Step 4 of Alg.
`alg:HGP_grid_PPMs` was modelled as the direct measurement of the logical `X` operators
`HorizontalHyperedges.IsMaskX` on the horizontal ancilla `Q_A = hgp A' B`. This module replaces that
abstract step with the physical **mask code** `Q_M = hgp A' B_M`, vertical homomorphic CNOT, and
transversal single-qubit `X` measurement:

1. **Classical mask code** (`HGPMask.maskCheck`): augment `B` by one parity check `∑_{b ∈ F s} e_b`
   per row hyperedge `F s ⊆ IB` (`B_M = Matrix.fromRows B (maskAugCheck F)`).
   * Expurgation preserves distance: `d(ker B) ≤ d(ker B_M)` (`minDist_le_minDist_maskCheck`).
   * For pairwise disjoint nonempty `F s ⊆ IB`, `ker B_Mᵀ` has no new dependencies:
     `d(ker Bᵀ) ≤ d(ker B_Mᵀ)` (`minDist_transpose_le_maskCheck`) and
     `finrank (ker B_Mᵀ) = finrank (ker Bᵀ)` (`finrank_ofCheck_maskCheck_transpose_eq`).
   * Deleting one root `rootF s ∈ F s` per row hyperedge from `IB` gives an exact information set
     `maskInfoSet IB rootF` of `ker B_M` (`isInfoSet_maskCheck`), of size `|IB| - |σ|`
     (`card_maskInfoSet_add`, `finrank_ofCheck_maskCheck_add`), whose canonical basis vectors are
     precisely `b^B_b + b^B_{rootF s}` for `b ∈ F s \ {rootF s}` and `b^B_b` for `b ∉ ⋃_s F s`
     (`infoVec_maskCheck_of_mem`, `infoVec_maskCheck_of_notMem`).

2. **Quantum mask code and vertical homomorphic CNOT** (`HGPMask.maskMap`):
   `Q_M = CSSCode.hgp (𝓔.ancillaCheck A) (maskCheck B F)` satisfies the Tillich–Zémor distance
   bound of the data code (`min_minDist_le_distance_maskCode`) and logical count
   `k(Q_M) + |τ| |σ| = |τ| |IB|` when `ker Bᵀ = 0` (`numLogical_maskCode`). The vertical
   homomorphic CNOT `maskMap = hgpQubitMap 1 1 (punctureProj rB σ)ᵀ 1` from `Q_M` to `Q_A`
   preserves the joint stabilizer (`mapAut_homCNOT_maskMap`), maps every mask `X`-logical via
   `maskMapᵀ` onto the exact `IsMaskX` generators of `Q_A`
   (`maskMap_transpose_mulVec_maskLogicalX_of_mem`,
   `maskMap_transpose_mulVec_maskLogicalX_of_notMem`), sends every grid ancilla `Z`-operator
   `gridAncillaZ(t, s)` into a `Z`-stabilizer of `Q_M` (`maskMap_mulVec_gridAncillaZ_mem_C_Z`),
   and does not increase Hamming weight in either direction (`hammingNorm_maskMap_mulVec_le`,
   `hammingNorm_maskMap_transpose_mulVec_le`).

3. **Physical Step 4 and full 3-block GPPM protocol**:
   * Generic dual readout (`StabCode.mem_foldl_measureHat_sourceX`,
     `StabCode.mem_foldl_measureHat_sourceX_targetZ_cancel`): through `homCNOT γ` and transversal
     `X` measurement of the control block, every control `X^x` produces target `X^{γᵀ x}`, and
     every target `Z^z` whose control image `Z^{γ z}` also stabilizes the control block cancels
     on the control block and survives intact on the target block.
   * `HGPMask.maskStep_realizes_step4`: on `Q_M ⊕ Q_A`, `homCNOT maskMap` followed by transversal
     `X` measurement of `Q_M` places every `IsMaskX` operator and every `gridAncillaZ(t, s)` into
     the post-measurement stabilizer classes on `Q_A`.
   * `HGPMask.gppm_threeBlock_readout`: on `(Q_D ⊕ Q_M) ⊕ Q_A`, running physical Step 4
     (`CNOT_{Q_M → Q_A}` + transversal `X` measurement of `Q_M`) followed by physical Step 5
     (`CNOT_{Q_D → Q_A}` + transversal `Z` measurement of `Q_A`) places every grid product
     `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` into the final stabilizer classes on `Q_D`, jointly for all
     `(t, s)`. Both three-block CNOT layers preserve the joint stabilizer
     (`mapAut_homCNOT_step4`, `mapAut_homCNOT_step5`).

4. **Fault distance of Step 4** (`HGPMask.zFaultDist_maskStep_eq_min`, `le_zFaultDist_maskStep`,
   `le_xFaultDist_maskStep`, `le_faultDist_maskStep`): in the single-round fault model of
   `HomMeasFault` (arXiv:2610.10731, Prop. `prop:fd`, with `X` and `Z` roles exchanged for
   `X`-readout), reading out any mask `X`-logical `x' ∈ Q_M.C_Z.dual` has combined fault distance
   at least `min(d(ker A), d(ker B), d(ker Aᵀ), d(ker Bᵀ))`, which is `d = min(d_A, d_B)` for
   full-rank `A, B`.

**Remaining scope restrictions:** the model of the readout is at the level of stabilizer classes
(outcomes and Pauli frames are not tracked), and the fault distance is the single-round model of
Prop. `prop:fd` for one read-out logical (multi-round ancilla preparation is not modelled).
-/

open Matrix Pauli Finset
open scoped Kronecker

/-! ### Generic transversal `X` readout on the control block of a homomorphic CNOT -/

namespace StabCode

section SourceX

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Two `X`-type classes are orthogonal. -/
theorem form_mk_zero_right (a b : ι → F2) : Symp.form (Symp.mk a 0) (Symp.mk b 0) = 0 := by
  simp [Symp.form_mk]

/-- The class of `X^x` on the control block `ι` of `ι ⊕ ι'`, as a linear map. -/
def xSource : (ι → F2) →ₗ[F2] Symp (ι ⊕ ι') F2 where
  toFun x := Symp.mk (Sum.elim x 0) 0
  map_add' a b := by funext p; rcases p with (_ | _) | (_ | _) <;> simp
  map_smul' c a := by funext p; rcases p with (_ | _) | (_ | _) <;> simp

omit [Fintype ι] [Fintype ι'] in
theorem xSource_eq (x : ι → F2) :
    (xSource x : Symp (ι ⊕ ι') F2) = (ofX (Sum.elim x 0) : Pauli (ι ⊕ ι')).toSymp := rfl

variable [DecidableEq ι]

/-- The classes of the single-qubit `X` operators on the control block `ι`, measured
transversally in the dual Steane readout. -/
noncomputable def sourceXList (ι : Type*) (ι' : Type*) [Fintype ι] [DecidableEq ι] :
    List (Symp (ι ⊕ ι') F2) :=
  (Finset.univ : Finset ι).toList.map fun j => xSource (Pi.single j 1)

theorem sourceXList_isotropic :
    ∀ p ∈ sourceXList ι ι', ∀ q ∈ sourceXList ι ι', Symp.form p q = 0 := by
  intro p hp q hq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hq
  exact form_mk_zero_right _ _

omit [Fintype ι'] in
/-- Every `X^x` on the control block lies in the span of the single-qubit `X`'s. -/
theorem xSource_mem_span_sourceXList (x : ι → F2) :
    xSource x ∈ Submodule.span F2 {p | p ∈ sourceXList ι ι'} := by
  have hx : x = ∑ j, x j • Pi.single j (1 : F2) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))

variable [DecidableEq ι']

/-- **Joint dual Steane `X`-readout through a homomorphic CNOT**: if `X^x ⊗ 1 ∈ V` before
`homCNOT γ`, then after `homCNOT γ` and transversal `X` measurement of the control block `ι`,
`1 ⊗ X^{γᵀ x}` is a class of the state. -/
theorem mem_foldl_measureHat_sourceX (γ : Matrix ι ι' F2) (V : Submodule F2 (Symp (ι ⊕ ι') F2))
    {x : ι → F2} (hx : (ofX (Sum.elim x 0) : Pauli (ι ⊕ ι')).toSymp ∈ V) :
    (ofX (Sum.elim 0 (γᵀ *ᵥ x)) : Pauli (ι ⊕ ι')).toSymp ∈
      (sourceXList ι ι').foldl measureHat
        (V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix)) := by
  have hcnot : (ofX (Sum.elim x (γᵀ *ᵥ x)) : Pauli (ι ⊕ ι')).toSymp ∈
      V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix) := by
    refine ⟨_, hx, ?_⟩
    rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofX_inl,
      Matrix.mulVec_transpose]
  have h1 := mem_foldl_measureHat_of_mem _ (sourceXList ι ι') sourceXList_isotropic hcnot
    fun p hp => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact form_mk_zero_right _ _
  have h2 := span_le_foldl_measureHat
    (V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix)) _ sourceXList_isotropic
    (xSource_mem_span_sourceXList (ι' := ι') x)
  have heq : (ofX (Sum.elim 0 (γᵀ *ᵥ x)) : Pauli (ι ⊕ ι')).toSymp =
      (ofX (Sum.elim x (γᵀ *ᵥ x)) : Pauli (ι ⊕ ι')).toSymp + xSource x := by
    rw [xSource_eq, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, Symp.mk_add,
      add_zero]
    congr 1
    funext p
    rcases p with _ | _ <;> simp [CharTwo.add_self_eq_zero]
  rw [heq]
  exact add_mem h1 h2

/-- **Target `Z`-operator cancellation under `homCNOT γ` and control `X`-measurement**: if
`Z^{γ z} ⊗ 1 ∈ V` and `1 ⊗ Z^z ∈ V` before `homCNOT γ`, then `1 ⊗ Z^z` is unchanged after
`homCNOT γ` (the control back-copy `Z^{γ z}` cancels identically) and survives transversal `X`
measurement of the control block `ι`. -/
theorem mem_foldl_measureHat_sourceX_targetZ_cancel (γ : Matrix ι ι' F2)
    (V : Submodule F2 (Symp (ι ⊕ ι') F2)) {z : ι' → F2}
    (hctrl : (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp ∈ V)
    (htgt : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp ∈ V) :
    (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp ∈
      (sourceXList ι ι').foldl measureHat
        (V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix)) := by
  have h1 : (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp ∈
      V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix) :=
    ⟨_, hctrl, by rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofZ_inl]⟩
  have h2 : (ofZ (Sum.elim (γ *ᵥ z) z) : Pauli (ι ⊕ ι')).toSymp ∈
      V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix) :=
    ⟨_, htgt, by rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofZ_inr]⟩
  have hcnot : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp ∈
      V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix) := by
    have heq : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp =
        (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp +
          (ofZ (Sum.elim (γ *ᵥ z) z) : Pauli (ι ⊕ ι')).toSymp := by
      rw [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.mk_add, add_zero]
      congr 1; funext p; rcases p with _ | _ <;> simp [CharTwo.add_self_eq_zero]
    rw [heq]
    exact add_mem h1 h2
  refine mem_foldl_measureHat_of_mem _ (sourceXList ι ι') sourceXList_isotropic hcnot
    fun p hp => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  rw [xSource_eq, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk]
  simp [dotProduct, Fintype.sum_sum_type]

end SourceX

end StabCode

/-! ### Classical mask code -/

namespace HGPMask

section ClassicalMask

variable {rB nB σ : Type*} [Fintype rB] [Fintype nB] [Fintype σ]
  [DecidableEq rB] [DecidableEq nB] [DecidableEq σ]

/-- The augmentation parity-check matrix for row hyperedges `F : σ → Finset nB`: row `s` is the
indicator `∑_{b ∈ F s} e_b` (arXiv:2407.18490, §IV.A, Alg. `alg:HGP_grid_PPMs`). -/
def maskAugCheck (F : σ → Finset nB) : Matrix σ nB F2 :=
  fun s j => if j ∈ F s then 1 else 0

/-- The classical parity-check matrix `B_M = fromRows B (maskAugCheck F)` of the mask code. -/
def maskCheck (B : Matrix rB nB F2) (F : σ → Finset nB) : Matrix (rB ⊕ σ) nB F2 :=
  Matrix.fromRows B (maskAugCheck F)

omit [Fintype nB] [DecidableEq σ] in
/-- Projecting off the added mask checks recovers `B`. -/
theorem punctureProj_mul_maskCheck (B : Matrix rB nB F2) (F : σ → Finset nB) :
    punctureProj rB σ * maskCheck B F = B := by
  rw [punctureProj, maskCheck, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
    add_zero]

omit [Fintype nB] [DecidableEq σ] in
/-- Chain-map equation `(maskCheck B F)ᵀ * (punctureProj rB σ)ᵀ = Bᵀ` for the vertical factor of
the mask-code homomorphic CNOT. -/
theorem maskCheck_transpose_mul_punctureProj_transpose (B : Matrix rB nB F2) (F : σ → Finset nB) :
    (maskCheck B F)ᵀ * (punctureProj rB σ)ᵀ = Bᵀ := by
  rw [← Matrix.transpose_mul, punctureProj_mul_maskCheck]

omit [Fintype rB] [Fintype σ] [DecidableEq rB] [DecidableEq σ] in
/-- Membership in `ker (maskCheck B F)`: a codeword of `ker B` with even parity on every row
hyperedge `F s`. -/
theorem mem_ofCheck_maskCheck_iff (B : Matrix rB nB F2) (F : σ → Finset nB) {v : nB → F2} :
    v ∈ LinearCode.ofCheck (maskCheck B F) ↔
      v ∈ LinearCode.ofCheck B ∧ ∀ s, ∑ b, (if b ∈ F s then v b else 0) = 0 := by
  rw [LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]
  constructor
  · intro h
    refine ⟨funext fun i => ?_, fun s => ?_⟩
    · have hi := congrFun h (Sum.inl i)
      simpa [maskCheck, Matrix.mulVec, Matrix.fromRows_apply_inl] using hi
    · have hs := congrFun h (Sum.inr s)
      simpa [maskCheck, maskAugCheck, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
        ite_mul, one_mul, zero_mul] using hs
  · rintro ⟨hB, hF⟩
    funext p
    rcases p with i | s
    · simpa [maskCheck, Matrix.mulVec, Matrix.fromRows_apply_inl] using congrFun hB i
    · simpa [maskCheck, maskAugCheck, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
        ite_mul, one_mul, zero_mul] using hF s

omit [Fintype rB] [Fintype σ] [DecidableEq rB] [DecidableEq σ] in
/-- Expurgating `B` by `maskAugCheck F` does not decrease its minimum distance. -/
theorem minDist_le_minDist_maskCheck (B : Matrix rB nB F2) (F : σ → Finset nB) :
    ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2)) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (maskCheck B F) : Set (nB → F2)) := by
  refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
  rw [LinearCode.natCast_le_minDist_iff] at hd ⊢
  intro v hv hv0
  exact hd v ((mem_ofCheck_maskCheck_iff B F).1 hv).1 hv0

omit [Fintype nB] [Fintype σ] [DecidableEq nB] [DecidableEq σ] in
/-- Disjoint hyperedges with chosen roots have an injective root map. -/
theorem rootF_injective {F : σ → Finset nB}
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) : Function.Injective rootF := by
  intro s s' heq
  by_contra hne
  exact Finset.disjoint_left.1 (hF_disj s s' hne) (hroot s) (heq ▸ hroot s')

variable {B : Matrix rB nB F2} {IB : Finset nB} (hB : (LinearCode.ofCheck B).IsInfoSet IB)
  {F : σ → Finset nB}

include hB in
omit [DecidableEq rB] [DecidableEq σ] in
/-- **No new transpose-kernel dependencies in `maskCheck B F`**: when the row hyperedges `F s`
are nonempty, pairwise disjoint, and contained in the information set `IB`, every vector of
`ker (maskCheck B F)ᵀ` vanishes on the added `σ` checks and restricts to a vector of `ker Bᵀ`. -/
theorem ker_maskCheck_transpose (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty)
    {v : rB ⊕ σ → F2} (hv : (maskCheck B F)ᵀ *ᵥ v = 0) :
    (∀ s, v (.inr s) = 0) ∧ Bᵀ *ᵥ (fun i => v (.inl i)) = 0 := by
  classical
  have hsum : ∀ j, (Bᵀ *ᵥ fun i => v (.inl i)) j +
      ∑ s, (if j ∈ F s then v (.inr s) else 0) = 0 := by
    intro j
    have hj := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      maskCheck, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, maskAugCheck,
      ite_mul, one_mul, zero_mul, Pi.zero_apply] at hj
    exact hj
  have hσ : ∀ s, v (.inr s) = 0 := by
    intro s
    obtain ⟨b, hb⟩ := hF_ne s
    let c : nB → F2 := LinearCode.infoVec hB ⟨b, hF_sub s hb⟩
    have hc_ker : B *ᵥ c = 0 := LinearCode.mem_ofCheck.1 (LinearCode.infoVec_mem hB _)
    have hdot : ((maskCheck B F)ᵀ *ᵥ v) ⬝ᵥ c = 0 := by rw [hv, zero_dotProduct]
    have hdot1 : (Bᵀ *ᵥ fun i => v (.inl i)) ⬝ᵥ c = 0 := by
      calc (Bᵀ *ᵥ fun i => v (.inl i)) ⬝ᵥ c
          = ∑ j, (∑ i, B i j * v (.inl i)) * c j := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        _ = ∑ i, v (.inl i) * (∑ j, B i j * c j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, v (.inl i) * (B *ᵥ c) i := rfl
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hc_ker]; simp
    have hdot2 : ∑ j, (∑ s', if j ∈ F s' then v (.inr s') else 0) * c j = v (.inr s) := by
      have hswap : ∑ j, (∑ s', if j ∈ F s' then v (.inr s') else 0) * c j =
          ∑ s', v (.inr s') * ∑ j, (if j ∈ F s' then c j else 0) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [hswap]
      have hinner : ∀ s', ∑ j, (if j ∈ F s' then c j else 0) = if s' = s then 1 else 0 := by
        intro s'
        have hsub : ∀ j, (if j ∈ F s' then c j else 0) =
            if j = b ∧ j ∈ F s' then 1 else 0 := by
          intro j
          by_cases hj : j ∈ F s'
          · have hcj := LinearCode.infoVec_apply hB ⟨b, hF_sub s hb⟩ ⟨j, hF_sub s' hj⟩
            simp only [hj, and_true, ↓reduceIte, c]
            rw [hcj]
            by_cases hjb : j = b
            · subst hjb; simp
            · have hne : (⟨j, hF_sub s' hj⟩ : IB) ≠ ⟨b, hF_sub s hb⟩ := fun h =>
                hjb (congrArg Subtype.val h)
              simp [hjb, hne]
          · simp [hj]
        simp_rw [hsub]
        by_cases hss : s' = s
        · subst hss
          rw [Finset.sum_eq_single b]
          · simp [hb]
          · intro j _ hjb; simp [hjb]
          · simp
        · simp only [hss, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hjb : j = b
          · subst hjb
            have hnb : j ∉ F s' := Finset.disjoint_left.1 (hF_disj s s' (Ne.symm hss)) hb
            simp [hnb]
          · simp [hjb]
      simp_rw [hinner]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [hs']
      · simp
    have hsplit : ((maskCheck B F)ᵀ *ᵥ v) ⬝ᵥ c =
        (Bᵀ *ᵥ fun i => v (.inl i)) ⬝ᵥ c +
          ∑ j, (∑ s', if j ∈ F s' then v (.inr s') else 0) * c j := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        maskCheck, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, maskAugCheck,
        ite_mul, one_mul, zero_mul]
    rw [hsplit, hdot1, zero_add, hdot2] at hdot
    exact hdot
  refine ⟨hσ, funext fun j => ?_⟩
  have hj := hsum j
  have hz : ∑ s, (if j ∈ F s then v (.inr s) else 0) = 0 :=
    Finset.sum_eq_zero fun s _ => by simp [hσ s]
  rw [hz, add_zero] at hj
  exact hj

include hB in
omit [DecidableEq rB] [DecidableEq σ] in
/-- **`ker (maskCheck B F)ᵀ` has distance at least `d(ker Bᵀ)`**: augmenting `B` by disjoint
nonempty hyperedge checks inside `IB` introduces no low-weight row dependencies. -/
theorem minDist_transpose_le_maskCheck (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty) :
    ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2)) ≤
      ClassicalCode.minDist (LinearCode.ofCheck (maskCheck B F)ᵀ : Set (rB ⊕ σ → F2)) := by
  classical
  refine ENat.forall_natCast_le_iff_le.1 fun d hd => ?_
  rw [LinearCode.natCast_le_minDist_iff] at hd ⊢
  intro v hv hv0
  obtain ⟨hσ, hBt⟩ := ker_maskCheck_transpose hB hF_sub hF_disj hF_ne (LinearCode.mem_ofCheck.1 hv)
  have hu_ne : (fun i => v (.inl i)) ≠ 0 := by
    intro h0; apply hv0; funext p
    rcases p with i | s
    · exact congrFun h0 i
    · exact hσ s
  refine (hd _ (LinearCode.mem_ofCheck.2 hBt) hu_ne).trans ?_
  rw [hammingNorm, hammingNorm, ← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩]
  refine Finset.card_le_card fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hq
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩

include hB in
omit [DecidableEq rB] [DecidableEq σ] in
/-- **Exact transpose-kernel dimension preservation**: `dim ker (maskCheck B F)ᵀ = dim ker Bᵀ`.
In particular, if `B` has full row rank (`ker Bᵀ = 0`), so does `maskCheck B F`. -/
theorem finrank_ofCheck_maskCheck_transpose_eq (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty) :
    Module.finrank F2 (LinearCode.ofCheck (maskCheck B F)ᵀ) =
      Module.finrank F2 (LinearCode.ofCheck Bᵀ) := by
  let e : LinearCode.ofCheck (maskCheck B F)ᵀ ≃ₗ[F2] LinearCode.ofCheck Bᵀ :=
    { toFun := fun v => ⟨fun i => v.val (.inl i), LinearCode.mem_ofCheck.2
        (ker_maskCheck_transpose hB hF_sub hF_disj hF_ne (LinearCode.mem_ofCheck.1 v.property)).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨Sum.elim u.val 0, LinearCode.mem_ofCheck.2 (funext fun j => by
        have hj := congrFun (LinearCode.mem_ofCheck.1 u.property) j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          maskCheck] using hj)⟩
      left_inv := fun v => Subtype.ext (funext fun p => by
        rcases p with i | s
        · rfl
        · exact (ker_maskCheck_transpose hB hF_sub hF_disj hF_ne
            (LinearCode.mem_ofCheck.1 v.property)).1 s |>.symm)
      right_inv := fun _ => Subtype.ext rfl }
  exact e.finrank_eq

/-- Information set of the classical mask code: `IB` with one chosen root `rootF s ∈ F s`
removed from each row hyperedge `F s`. -/
def maskInfoSet (IB : Finset nB) (rootF : σ → nB) : Finset nB :=
  IB.filter fun b => ∀ s, b ≠ rootF s

omit [Fintype nB] [DecidableEq σ] in
theorem mem_maskInfoSet {rootF : σ → nB} {b : nB} :
    b ∈ maskInfoSet IB rootF ↔ b ∈ IB ∧ ∀ s, b ≠ rootF s := by
  simp [maskInfoSet]

omit [Fintype nB] [DecidableEq σ] in
theorem maskInfoSet_subset (rootF : σ → nB) : maskInfoSet IB rootF ⊆ IB :=
  Finset.filter_subset _ _

omit [Fintype nB] [DecidableEq σ] in
/-- Size of `maskInfoSet`: deleting one root per row hyperedge removes `|σ|` bits from `IB`. -/
theorem card_maskInfoSet_add (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) :
    (maskInfoSet IB rootF).card + Fintype.card σ = IB.card := by
  classical
  let R : Finset nB := Finset.univ.image rootF
  have hRsub : R ⊆ IB := by
    intro b hb
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb
    exact hF_sub s (hroot s)
  have hM : maskInfoSet IB rootF = IB \ R := by
    ext b; simp [maskInfoSet, R, eq_comm]
  have hRcard : R.card = Fintype.card σ := by
    rw [Finset.card_image_of_injective _ (rootF_injective hF_disj hroot), Finset.card_univ]
  have hle : R.card ≤ IB.card := Finset.card_le_card hRsub
  have hsdiff : (IB \ R).card = IB.card - R.card := Finset.card_sdiff_of_subset hRsub
  rw [hM, hsdiff, hRcard]
  omega

include hB in
omit [Fintype rB] [DecidableEq rB] [DecidableEq σ] in
/-- **`maskInfoSet IB rootF` is an exact information set of `ker (maskCheck B F)`**: a codeword
of `ker (maskCheck B F)` is uniquely determined by its entries outside `{rootF s : s ∈ σ}`, and
every assignment on `maskInfoSet IB rootF` extends uniquely by setting `v (rootF s)` to the parity
of `v` on `F s \ {rootF s}`. -/
theorem isInfoSet_maskCheck (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) :
    (LinearCode.ofCheck (maskCheck B F)).IsInfoSet (maskInfoSet IB rootF) := by
  classical
  have hmem_of_ne : ∀ {s : σ} {j : nB}, j ∈ F s → j ≠ rootF s → j ∈ maskInfoSet IB rootF := by
    intro s j hjF hjne
    refine mem_maskInfoSet.2 ⟨hF_sub s hjF, fun s' heq => ?_⟩
    by_cases hss : s' = s
    · exact hjne (heq.trans (congrArg rootF hss))
    · exact Finset.disjoint_left.1 (hF_disj s s' (Ne.symm hss)) hjF (heq ▸ hroot s')
  constructor
  · intro c hc hzero
    obtain ⟨hcB, hcF⟩ := (mem_ofCheck_maskCheck_iff B F).1 hc
    refine hB.1 c hcB fun b hb => ?_
    by_cases hrt : ∀ s, b ≠ rootF s
    · exact hzero b (mem_maskInfoSet.2 ⟨hb, hrt⟩)
    · obtain ⟨s, hs⟩ := not_forall.1 hrt
      have hbeq : b = rootF s := not_ne_iff.1 hs
      subst hbeq
      have hcs := hcF s
      rw [Finset.sum_eq_single (rootF s)] at hcs
      · simpa [hroot s] using hcs
      · intro j _ hjne
        split_ifs with hjF
        · exact hzero j (hmem_of_ne hjF hjne)
        · rfl
      · simp
  · intro u
    let u' : IB → F2 := fun b =>
      if h : ∀ s, b.val ≠ rootF s then u ⟨b.val, mem_maskInfoSet.2 ⟨b.property, h⟩⟩
      else
        let s := Classical.choose (not_forall.1 h)
        ∑ j : maskInfoSet IB rootF, if j.val ∈ F s then u j else 0
    let c : nB → F2 := ∑ b : IB, u' b • LinearCode.infoVec hB b
    have hcB : c ∈ LinearCode.ofCheck B :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (LinearCode.infoVec_mem hB b)
    have hc_apply : ∀ b : IB, c b.val = u' b := fun b => by
      simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [LinearCode.infoVec_apply hB b b]; simp
      · intro b' _ hb'
        rw [LinearCode.infoVec_apply hB b' b]; simp [Ne.symm hb']
      · simp
    have hc_root : ∀ s, c (rootF s) =
        ∑ j : maskInfoSet IB rootF, if j.val ∈ F s then u j else 0 := fun s => by
      rw [hc_apply ⟨rootF s, hF_sub s (hroot s)⟩]
      have hnot : ¬ ∀ s', rootF s ≠ rootF s' := fun h => h s rfl
      simp only [u', hnot, ↓reduceDIte]
      have hch : Classical.choose (not_forall.1 hnot) = s := by
        have hspec := not_ne_iff.1 (Classical.choose_spec (not_forall.1 hnot))
        exact (rootF_injective hF_disj hroot hspec).symm
      rw [hch]
    have hc_mask : c ∈ LinearCode.ofCheck (maskCheck B F) := by
      refine (mem_ofCheck_maskCheck_iff B F).2 ⟨hcB, fun s => ?_⟩
      have hsplit : ∑ j : nB, (if j ∈ F s then c j else 0) =
          c (rootF s) + ∑ j : nB, (if j ∈ F s ∧ j ≠ rootF s then c j else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (rootF s))]
        simp only [hroot s, ↓reduceIte]
        congr 1
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ => rfl
      rw [hsplit, hc_root s]
      have htail : ∑ j : nB, (if j ∈ F s ∧ j ≠ rootF s then c j else 0) =
          ∑ j : maskInfoSet IB rootF, if j.val ∈ F s then u j else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj => ⟨j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hmem_of_ne hj.1 hj.2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.1
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro ⟨j, hjM⟩ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j, by simp [hj, (mem_maskInfoSet.1 hjM).2 s], rfl⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjM := hmem_of_ne hj.1 hj.2
          have hcond : ∀ s', j ≠ rootF s' := (mem_maskInfoSet.1 hjM).2
          rw [hc_apply ⟨j, hF_sub s hj.1⟩]
          simp [u', hcond]
      rw [htail]
      exact CharTwo.add_self_eq_zero _
    refine ⟨c, hc_mask, fun b => ?_⟩
    have hcond : ∀ s', b.val ≠ rootF s' := (mem_maskInfoSet.1 b.property).2
    rw [hc_apply ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩]
    simp [u', hcond]

include hB in
omit [Fintype rB] [DecidableEq rB] [DecidableEq σ] in
/-- Exact dimension of the classical mask code: `dim ker B_M + |σ| = dim ker B`. -/
theorem finrank_ofCheck_maskCheck_add (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) :
    Module.finrank F2 (LinearCode.ofCheck (maskCheck B F)) + Fintype.card σ =
      Module.finrank F2 (LinearCode.ofCheck B) := by
  rw [← (isInfoSet_maskCheck hB hF_sub hF_disj hroot).card_eq_finrank, ← hB.card_eq_finrank,
    card_maskInfoSet_add hF_sub hF_disj hroot]

include hB in
omit [Fintype rB] [DecidableEq rB] [DecidableEq σ] in
/-- **Canonical mask basis vector inside a row hyperedge `F s`**: for `b ∈ maskInfoSet IB rootF`
with `b ∈ F s`, the canonical codeword of `maskCheck B F` is `b^B_b + b^B_{rootF s}` — matching
the pairwise mask `X`-operators `X̄'_{t,b} X̄'_{t,rootF s}` of Alg. `alg:HGP_grid_PPMs`. -/
theorem infoVec_maskCheck_of_mem (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) (b : maskInfoSet IB rootF) {s : σ} (hbs : b.val ∈ F s) :
    LinearCode.infoVec (isInfoSet_maskCheck hB hF_sub hF_disj hroot) b =
      LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ +
        LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩ := by
  classical
  have hM := isInfoSet_maskCheck hB hF_sub hF_disj hroot
  have hsum_mem : LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ +
      LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩ ∈
        LinearCode.ofCheck (maskCheck B F) := by
    refine (mem_ofCheck_maskCheck_iff B F).2
      ⟨add_mem (LinearCode.infoVec_mem hB _) (LinearCode.infoVec_mem hB _), fun s' => ?_⟩
    have heval : ∀ j ∈ F s', (LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ +
        LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩) j =
        (if j = b.val then 1 else 0) + (if j = rootF s then 1 else 0) := fun j hj => by
      rw [Pi.add_apply, LinearCode.infoVec_apply hB _ ⟨j, hF_sub s' hj⟩,
        LinearCode.infoVec_apply hB _ ⟨j, hF_sub s' hj⟩]
      simp [Subtype.ext_iff]
    have hsplit : ∑ j : nB, (if j ∈ F s' then
        (LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ +
          LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩) j else 0) =
        (∑ j : nB, if j ∈ F s' ∧ j = b.val then (1 : F2) else 0) +
          ∑ j : nB, if j ∈ F s' ∧ j = rootF s then (1 : F2) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ F s'
      · simp [hj, heval j hj]
      · simp [hj]
    rw [hsplit]
    have h1 : ∑ j : nB, (if j ∈ F s' ∧ j = b.val then (1 : F2) else 0) =
        if b.val ∈ F s' then 1 else 0 := by
      rw [Finset.sum_eq_single b.val]
      · simp
      · intro j _ hjb; simp [hjb]
      · simp
    have h2 : ∑ j : nB, (if j ∈ F s' ∧ j = rootF s then (1 : F2) else 0) =
        if rootF s ∈ F s' then 1 else 0 := by
      rw [Finset.sum_eq_single (rootF s)]
      · simp
      · intro j _ hjr; simp [hjr]
      · simp
    rw [h1, h2]
    by_cases hss : s' = s
    · subst hss; simp [hbs, hroot s', CharTwo.add_self_eq_zero]
    · have hb' : b.val ∉ F s' := Finset.disjoint_left.1 (hF_disj s s' (Ne.symm hss)) hbs
      have hr' : rootF s ∉ F s' := Finset.disjoint_left.1 (hF_disj s s' (Ne.symm hss)) (hroot s)
      simp [hb', hr']
  refine sub_eq_zero.1 (hM.1 _ (sub_mem (LinearCode.infoVec_mem hM b) hsum_mem) fun j hj => ?_)
  have hjI : j ∈ IB := (mem_maskInfoSet.1 hj).1
  have hjne : j ≠ rootF s := (mem_maskInfoSet.1 hj).2 s
  rw [Pi.sub_apply, Pi.add_apply, LinearCode.infoVec_apply hM b ⟨j, hj⟩,
    LinearCode.infoVec_apply hB _ ⟨j, hjI⟩, LinearCode.infoVec_apply hB _ ⟨j, hjI⟩]
  simp [Subtype.ext_iff, hjne]

include hB in
omit [Fintype rB] [DecidableEq rB] [DecidableEq σ] in
/-- **Canonical mask basis vector outside all row hyperedges**: for `b ∈ maskInfoSet IB rootF`
with `∀ s, b ∉ F s`, the canonical codeword of `maskCheck B F` is simply `b^B_b` — matching the
single logical `X̄'_{t,b}` of Alg. `alg:HGP_grid_PPMs`. -/
theorem infoVec_maskCheck_of_notMem (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) (b : maskInfoSet IB rootF) (hbnot : ∀ s, b.val ∉ F s) :
    LinearCode.infoVec (isInfoSet_maskCheck hB hF_sub hF_disj hroot) b =
      LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ := by
  have hM := isInfoSet_maskCheck hB hF_sub hF_disj hroot
  have hmem : LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ ∈
      LinearCode.ofCheck (maskCheck B F) := by
    refine (mem_ofCheck_maskCheck_iff B F).2 ⟨LinearCode.infoVec_mem hB _, fun s => ?_⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [LinearCode.infoVec_apply hB _ ⟨j, hF_sub s hj⟩]
      have hne : j ≠ b.val := fun h => hbnot s (h ▸ hj)
      simp [Subtype.ext_iff, hne]
    · rfl
  refine sub_eq_zero.1 (hM.1 _ (sub_mem (LinearCode.infoVec_mem hM b) hmem) fun j hj => ?_)
  rw [Pi.sub_apply, LinearCode.infoVec_apply hM b ⟨j, hj⟩,
    LinearCode.infoVec_apply hB _ ⟨j, (mem_maskInfoSet.1 hj).1⟩]
  simp [Subtype.ext_iff]

end ClassicalMask

/-! ### Quantum mask code and vertical homomorphic CNOT -/

section QuantumMask

variable {rA nA rB nB τ σ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB]
  [Fintype τ] [Fintype σ] [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB]
  [DecidableEq τ] [DecidableEq σ]

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ) {A : Matrix rA nA F2}
  (hA : (LinearCode.ofCheck A).IsInfoSet IA) (B : Matrix rB nB F2) {IB : Finset nB}
  (hB : (LinearCode.ofCheck B).IsInfoSet IB) (F : σ → Finset nB)

/-- Qubits of the data block `hgp A B`. -/
abbrev DataQubit (rA nA rB nB : Type*) : Type _ := (nA × nB) ⊕ (rA × rB)

/-- Qubits of the horizontal ancilla block `hgp A' B`. -/
abbrev AncQubit (rA rB nB : Type*) : Type _ :=
  ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB)

/-- Qubits of the mask block `hgp A' B_M`. -/
abbrev MaskQubit (rA rB nB σ : Type*) : Type _ :=
  ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × (rB ⊕ σ))

/-- The three-block qubit register `(Q_D ⊕ Q_M) ⊕ Q_A` for the full physical GPPM protocol. -/
abbrev ThreeBlockQubit (rA rB nB σ : Type*) : Type _ :=
  (DataQubit rA nA rB nB ⊕ MaskQubit 𝓔 rA rB nB σ) ⊕ AncQubit 𝓔 rA rB nB

instance ancQubitFintype : Fintype (AncQubit 𝓔 rA rB nB) :=
  @instFintypeSum _ _ inferInstance inferInstance

instance ancQubitDecidableEq : DecidableEq (AncQubit 𝓔 rA rB nB) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance maskQubitFintype : Fintype (MaskQubit 𝓔 rA rB nB σ) :=
  @instFintypeSum _ _ inferInstance inferInstance

instance maskQubitDecidableEq : DecidableEq (MaskQubit 𝓔 rA rB nB σ) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance dataMaskDecidableEq :
    DecidableEq (DataQubit rA nA rB nB ⊕ MaskQubit 𝓔 rA rB nB σ) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance maskAncDecidableEq :
    DecidableEq (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance threeBlockDecidableEq : DecidableEq (ThreeBlockQubit 𝓔 rA rB nB σ) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The quantum mask code `Q_M = CSSCode.hgp (𝓔.ancillaCheck A) (maskCheck B F)`
(arXiv:2407.18490, §IV.A, Alg. `alg:HGP_grid_PPMs`, Steps 2–4). -/
noncomputable def maskCode (A : Matrix rA nA F2) (B : Matrix rB nB F2) (F : σ → Finset nB) :
    CSSCode (MaskQubit 𝓔 rA rB nB σ) :=
  CSSCode.hgp (𝓔.ancillaCheck A) (maskCheck B F)

/-- The qubit map of the vertical homomorphic CNOT from the mask code `Q_M = hgp A' B_M`
(control) to the horizontal ancilla code `Q_A = hgp A' B` (target). -/
def maskMap (rA rB nB σ : Type*) [DecidableEq rA] [DecidableEq rB] [DecidableEq nB]
    [DecidableEq σ] :
    Matrix (MaskQubit 𝓔 rA rB nB σ) (AncQubit 𝓔 rA rB nB) F2 :=
  hgpQubitMap 1 1 (punctureProj rB σ)ᵀ 1

/-- **The vertical mask-code homomorphic CNOT preserves the joint stabilizer of `Q_M ⊕ Q_A`**
(arXiv:2407.18490, §IV.A, Alg. `alg:HGP_grid_PPMs`, Step 4). -/
theorem mapAut_homCNOT_maskMap (A : Matrix rA nA F2) (B : Matrix rB nB F2) (F : σ → Finset nB) :
    ((maskCode 𝓔 A B F).directSum (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode.mapAut
        (PauliAut.homCNOT (maskMap 𝓔 rA rB nB σ)) =
      ((maskCode 𝓔 A B F).directSum (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode := by
  refine mapAut_homCNOT_hgp (𝓔.ancillaCheck A) (maskCheck B F) (𝓔.ancillaCheck A) B
    1 1 (punctureProj rB σ)ᵀ 1 (by simp) ?_
  rw [maskCheck_transpose_mul_punctureProj_transpose, Matrix.one_mul]

include hA hB in
/-- **Logical qubit count of the mask code**: when `ker Bᵀ = 0`,
`k(Q_M) + |τ| |σ| = |τ| |IB|`. -/
theorem numLogical_maskCode (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) {rootF : σ → nB}
    (hroot : ∀ s, rootF s ∈ F s) (hBfull : Module.finrank F2 (LinearCode.ofCheck Bᵀ) = 0) :
    (maskCode 𝓔 A B F).toStabCode.numLogical + Fintype.card τ * Fintype.card σ =
      Fintype.card τ * IB.card := by
  have hFne : ∀ s, (F s).Nonempty := fun s => ⟨rootF s, hroot s⟩
  have hBMfull : Module.finrank F2 (LinearCode.ofCheck (maskCheck B F)ᵀ) = 0 := by
    rw [finrank_ofCheck_maskCheck_transpose_eq hB hF_sub hF_disj hFne, hBfull]
  rw [maskCode, CSSCode.numLogical_hgp, hBMfull, mul_zero, add_zero,
    𝓔.finrank_ofCheck_ancillaCheck hA,
    ← (isInfoSet_maskCheck hB hF_sub hF_disj hroot).card_eq_finrank, ← Nat.mul_add,
    card_maskInfoSet_add hF_sub hF_disj hroot]

include hA hB in
/-- **Distance preservation of the mask code**: `Q_M = hgp A' B_M` has stabilizer distance at
least the full Tillich–Zémor distance bound `min(d(ker A), d(ker B), d(ker Aᵀ), d(ker Bᵀ))` of
the data code `hgp A B` (`= min(d_A, d_B)` for full-rank `A, B`). -/
theorem min_minDist_le_distance_maskCode (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty) :
    min (min (ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2))))
      (min (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2)))) ≤
      (maskCode 𝓔 A B F).toStabCode.distance := by
  refine le_trans ?_ (CSSCode.min_minDist_le_distance_hgp (𝓔.ancillaCheck A) (maskCheck B F))
  exact min_le_min
    (min_le_min (𝓔.minDist_le_minDist_ancillaCheck A) (minDist_le_minDist_maskCheck B F))
    (min_le_min (𝓔.minDist_transpose_le_ancillaCheck hA)
      (minDist_transpose_le_maskCheck hB hF_sub hF_disj hF_ne))

/-- Action of `maskMapᵀ` on `.inl` vectors (identity on the `nA' × nB` sector). -/
theorem maskMap_transpose_mulVec_inl (v : {j // j ∉ 𝓔.punct} × nB → F2) :
    (maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ Sum.elim v 0 = Sum.elim v 0 := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨r, c⟩
  · simp [maskMap, hgpQubitMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [maskMap, hgpQubitMap, Matrix.mulVec, dotProduct]

omit [Fintype σ] in
/-- Action of `maskMap` on `.inl` vectors (identity on the `nA' × nB` sector). -/
theorem maskMap_mulVec_inl (v : {j // j ∉ 𝓔.punct} × nB → F2) :
    maskMap 𝓔 rA rB nB σ *ᵥ Sum.elim v 0 = Sum.elim v 0 := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨r, c⟩
  · simp [maskMap, hgpQubitMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [maskMap, hgpQubitMap, Matrix.mulVec, dotProduct]

/-- Canonical `X`-logical of the mask code `Q_M` indexed by `(t, b) ∈ τ × maskInfoSet IB rootF`. -/
noncomputable def maskLogicalX {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (t : τ) (b : maskInfoSet IB rootF) : MaskQubit 𝓔 rA rB nB σ → F2 :=
  hgpLogicalX (rA ⊕ 𝓔.RepIndex) (rB ⊕ σ) (𝓔.rootBit t)
    (LinearCode.infoVec (isInfoSet_maskCheck hB hF_sub hF_disj hroot) b)

/-- Every canonical mask `X`-logical lies in the dual of the mask `Z`-stabilizers. -/
theorem maskLogicalX_mem_dual_C_Z {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (t : τ) (b : maskInfoSet IB rootF) :
    maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b ∈ (maskCode 𝓔 A B F).C_Z.dual :=
  hgpLogicalX_mem_dual_C_Z (𝓔.ancillaCheck A) (maskCheck B F) (𝓔.rootBit t)
    (LinearCode.mem_ofCheck.1 (LinearCode.infoVec_mem _ b))

/-- **`maskMapᵀ` carries a mask `X`-logical inside `F s` to `X̄'_{t,b} + X̄'_{t,rootF s}`**
on the horizontal ancilla `Q_A`. -/
theorem maskMap_transpose_mulVec_maskLogicalX_of_mem {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (t : τ) (b : maskInfoSet IB rootF) {s : σ} (hbs : b.val ∈ F s) :
    (maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b =
      𝓔.ancillaX B hB t ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ +
        𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ := by
  rw [maskLogicalX, infoVec_maskCheck_of_mem hB hF_sub hF_disj hroot b hbs,
    hgpLogicalX, maskMap_transpose_mulVec_inl]
  funext q
  rcases q with ⟨a, j⟩ | ⟨r, c⟩
  · change (if a = 𝓔.rootBit t then
        LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ j +
          LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩ j else 0) =
      (if a = 𝓔.rootBit t then
        LinearCode.infoVec hB ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ j else 0) +
      (if a = 𝓔.rootBit t then
        LinearCode.infoVec hB ⟨rootF s, hF_sub s (hroot s)⟩ j else 0)
    split_ifs <;> simp
  · simp [HorizontalHyperedges.ancillaX, hgpLogicalX]

/-- **`maskMapᵀ` carries a mask `X`-logical outside all `F s` to `X̄'_{t,b}`** on `Q_A`. -/
theorem maskMap_transpose_mulVec_maskLogicalX_of_notMem {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (t : τ) (b : maskInfoSet IB rootF) (hbnot : ∀ s, b.val ∉ F s) :
    (maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b =
      𝓔.ancillaX B hB t ⟨b.val, (mem_maskInfoSet.1 b.property).1⟩ := by
  rw [maskLogicalX, infoVec_maskCheck_of_notMem hB hF_sub hF_disj hroot b hbnot,
    hgpLogicalX, maskMap_transpose_mulVec_inl]
  rfl

include hA in
/-- **Key cancellation lemma**: the vertical homomorphic CNOT maps every grid ancilla `Z`-operator
`gridAncillaZ(t, s)` into a **`Z`-stabilizer** of the mask code `Q_M`. Consequently, preparing
`Q_M` in `|+̄⟩` (which is stabilized by all of `Q_M.C_Z`) cancels the back-copied `Z` operator on
`Q_M` identically and leaves `gridAncillaZ(t, s)` untouched on `Q_A`. -/
theorem maskMap_mulVec_gridAncillaZ_mem_C_Z (hF_sub : ∀ s, F s ⊆ IB) (t : τ) (s : σ) :
    maskMap 𝓔 rA rB nB σ *ᵥ (𝓔.gridAncillaZ hA F IB t s : AncQubit 𝓔 rA rB nB → F2) ∈
      (maskCode 𝓔 A B F).C_Z := by
  let u : {j // j ∉ 𝓔.punct} → F2 := fun j => 𝓔.merged hA t j.val
  have hu : 𝓔.ancillaCheck A *ᵥ u = 0 :=
    LinearCode.mem_ofCheck.1 (𝓔.restrictedMerged_mem hA t)
  have hgrid_eq : (𝓔.gridAncillaZ hA F IB t s : AncQubit 𝓔 rA rB nB → F2) =
      Sum.elim (fun p : {j // j ∉ 𝓔.punct} × nB => u p.1 * if p.2 ∈ F s then 1 else 0) 0 := by
    funext q
    rcases q with ⟨a, j⟩ | ⟨r, c⟩
    · simp only [HorizontalHyperedges.gridAncillaZ, Finset.sum_apply, Sum.elim_inl]
      by_cases hj : j ∈ F s
      · have hjI : j ∈ IB := hF_sub s hj
        rw [Finset.sum_eq_single ⟨j, hjI⟩]
        · simp [hj, HorizontalHyperedges.ancillaZ, hgpLogicalZ, u]
        · intro b _ hbj
          split_ifs
          · have hne : b.val ≠ j := fun h => hbj (Subtype.ext h)
            simp [HorizontalHyperedges.ancillaZ, hgpLogicalZ, Ne.symm hne]
          · rfl
        · simp
      · refine (Finset.sum_eq_zero fun b _ => ?_).trans (by simp [hj])
        split_ifs with hb
        · have hne : j ≠ b.val := fun h => hj (h ▸ hb)
          simp [HorizontalHyperedges.ancillaZ, hgpLogicalZ, hne]
        · rfl
    · simp only [HorizontalHyperedges.gridAncillaZ, Finset.sum_apply, Sum.elim_inr]
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs <;> simp [HorizontalHyperedges.ancillaZ, hgpLogicalZ]
  rw [hgrid_eq, maskMap_mulVec_inl, maskCode, CSSCode.hgp, CSSCode.ofCheck_C_Z,
    LinearCode.mem_ofGenerator]
  refine ⟨fun p : {j // j ∉ 𝓔.punct} × (rB ⊕ σ) => if p.2 = .inr s then u p.1 else 0, ?_⟩
  funext q
  rcases q with ⟨a, j⟩ | ⟨r, c⟩
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inl, Sum.elim_inl]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (Sum.inr s)]
      · simp [maskCheck, maskAugCheck]
      · intro k _ hk; simp [hk]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun k _ => by simp [ha']
    · simp
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inr, Sum.elim_inr]
    by_cases hc : c = Sum.inr s
    · subst hc
      have hr := congrFun hu r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      calc
        ∑ a, ∑ k, (if k = Sum.inr s then u a else 0) *
            (if k = Sum.inr s then 𝓔.ancillaCheck A r a else 0)
            = ∑ a, 𝓔.ancillaCheck A r a * u a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single (Sum.inr s)]
              · simp [mul_comm]
              · intro k _ hk; simp [hk]
              · simp
        _ = 0 := hr
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = Sum.inr s
      · subst hk; simp [Ne.symm hc]
      · simp [hk]

/-! ### Weight non-increase of `maskMap` -/

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype σ] in
theorem maskMap_row_unique (q : MaskQubit 𝓔 rA rB nB σ) (a a' : AncQubit 𝓔 rA rB nB)
    (ha : maskMap 𝓔 rA rB nB σ q a ≠ 0) (ha' : maskMap 𝓔 rA rB nB σ q a' ≠ 0) : a = a' := by
  rcases q with ⟨j, b⟩ | ⟨r, c⟩ <;> rcases a with ⟨j₁, b₁⟩ | ⟨r₁, c₁⟩ <;>
    rcases a' with ⟨j₂, b₂⟩ | ⟨r₂, c₂⟩
  · simp only [maskMap, hgpQubitMap, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      not_not] at ha ha'
    rcases ha with ⟨rfl, rfl⟩; rcases ha' with ⟨rfl, rfl⟩; rfl
  · simp [maskMap, hgpQubitMap] at ha'
  · simp [maskMap, hgpQubitMap] at ha
  · simp [maskMap, hgpQubitMap] at ha
  · simp [maskMap, hgpQubitMap] at ha
  · simp [maskMap, hgpQubitMap] at ha
  · simp [maskMap, hgpQubitMap] at ha'
  · rcases c with c | s
    · simp only [maskMap, hgpQubitMap, Matrix.fromBlocks_apply₂₂, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.transpose_apply, punctureProj, Matrix.fromCols_apply_inl, ne_eq,
        mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at ha ha'
      rcases ha with ⟨rfl, rfl⟩; rcases ha' with ⟨rfl, rfl⟩; rfl
    · simp [maskMap, hgpQubitMap, punctureProj] at ha

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype σ] in
theorem maskMap_col_unique (a : AncQubit 𝓔 rA rB nB) (q q' : MaskQubit 𝓔 rA rB nB σ)
    (hq : maskMap 𝓔 rA rB nB σ q a ≠ 0) (hq' : maskMap 𝓔 rA rB nB σ q' a ≠ 0) : q = q' := by
  rcases a with ⟨j, b⟩ | ⟨r, c⟩ <;> rcases q with ⟨j₁, b₁⟩ | ⟨r₁, c₁⟩ <;>
    rcases q' with ⟨j₂, b₂⟩ | ⟨r₂, c₂⟩
  · simp only [maskMap, hgpQubitMap, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or,
      not_not] at hq hq'
    rcases hq with ⟨rfl, rfl⟩; rcases hq' with ⟨rfl, rfl⟩; rfl
  · simp [maskMap, hgpQubitMap] at hq'
  · simp [maskMap, hgpQubitMap] at hq
  · simp [maskMap, hgpQubitMap] at hq
  · simp [maskMap, hgpQubitMap] at hq
  · simp [maskMap, hgpQubitMap] at hq
  · simp [maskMap, hgpQubitMap] at hq'
  · rcases c₁ with c₁ | s₁ <;> rcases c₂ with c₂ | s₂
    · simp only [maskMap, hgpQubitMap, Matrix.fromBlocks_apply₂₂, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.transpose_apply, punctureProj, Matrix.fromCols_apply_inl, ne_eq,
        mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at hq hq'
      rcases hq with ⟨rfl, rfl⟩; rcases hq' with ⟨rfl, rfl⟩; rfl
    · simp [maskMap, hgpQubitMap, punctureProj] at hq'
    · simp [maskMap, hgpQubitMap, punctureProj] at hq
    · simp [maskMap, hgpQubitMap, punctureProj] at hq

/-- `maskMapᵀ` does not increase Hamming weight: `|maskMapᵀ *ᵥ e| ≤ |e|`. -/
theorem hammingNorm_maskMap_transpose_mulVec_le (e : MaskQubit 𝓔 rA rB nB σ → F2) :
    hammingNorm ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ e) ≤ hammingNorm e := by
  have := SmallSetFlip.hammingNorm_mulVec_le (Δ := 1) (maskMap 𝓔 rA rB nB σ)ᵀ
    (fun q => HorizontalHyperedges.hammingNorm_le_one_of_unique _
      fun a a' ha ha' => maskMap_row_unique 𝓔 q a a' ha ha') e
  omega

/-- `maskMap` does not increase Hamming weight: `|maskMap *ᵥ δ| ≤ |δ|`. -/
theorem hammingNorm_maskMap_mulVec_le (δ : AncQubit 𝓔 rA rB nB → F2) :
    hammingNorm (maskMap 𝓔 rA rB nB σ *ᵥ δ) ≤ hammingNorm δ := by
  have := SmallSetFlip.hammingNorm_mulVec_le (Δ := 1) (maskMap 𝓔 rA rB nB σ)
    (fun a => HorizontalHyperedges.hammingNorm_le_one_of_unique _
      fun q q' hq hq' => maskMap_col_unique 𝓔 a q q' hq hq') δ
  omega

/-! ### Physical Step 4 and full 3-block GPPM protocol -/

/-- **Physical mask-code realization of Step 4** (arXiv:2407.18490, §IV.A, Alg.
`alg:HGP_grid_PPMs`, Steps 1–4): on `Q_M ⊕ Q_A`, let `V` contain the `Z`-stabilizers and canonical
`X`-logicals of `Q_M` (`|+̄⟩` on the mask block) and the `Z`-logicals `Z̄'_{t,b}` of `Q_A` (`|0̄⟩`
on the ancilla block). After applying the vertical homomorphic CNOT `maskMap` and measuring every
qubit of `Q_M` transversally in the `X` basis, the post-measurement classes `V₄` on `Q_M ⊕ Q_A`
contain:
1. every mask-step logical `X` operator `X̄'_{t,b} X̄'_{t,b'}` (`b, b' ∈ F s`) and `X̄'_{t,b}`
   (`b ∉ ⋃_s F s`) on `Q_A`;
2. every grid ancilla `Z`-operator `∑_{b ∈ F s} Z̄'_{t,b}` on `Q_A`. -/
theorem maskStep_realizes_step4 {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (V : Submodule F2 (Symp (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB) F2))
    (hMZ : ∀ z ∈ (maskCode 𝓔 A B F).C_Z,
      (ofZ (Sum.elim z 0) : Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V)
    (hMX : ∀ t (b : maskInfoSet IB rootF),
      (ofX (Sum.elim (maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b) 0) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V)
    (hAZ : ∀ t (b : IB),
      (ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V) :
    let V₄ := (StabCode.sourceXList (MaskQubit 𝓔 rA rB nB σ) (AncQubit 𝓔 rA rB nB)).foldl
      StabCode.measureHat
      (V.map (Matrix.mulVecLin (PauliAut.homCNOT (maskMap 𝓔 rA rB nB σ)).symplecticMatrix))
    (∀ t (b b' : IB) s, b.val ∈ F s → b'.val ∈ F s →
      (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b + 𝓔.ancillaX B hB t b')) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V₄) ∧
    (∀ t (b : IB), (∀ s, b.val ∉ F s) →
      (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b)) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V₄) ∧
    (∀ t s,
      (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V₄) := by
  intro V₄
  have hpairRoot : ∀ t (b : IB) s, b.val ∈ F s →
      (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b +
        𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩)) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V₄ := by
    intro t b s hbs
    by_cases hbr : b.val = rootF s
    · have hsub : b = ⟨rootF s, hF_sub s (hroot s)⟩ := Subtype.ext hbr
      rw [hsub]
      have h0 : (𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ : AncQubit 𝓔 rA rB nB → F2) +
          𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ = 0 := by
        funext q; exact CharTwo.add_self_eq_zero _
      rw [h0]
      have hzero : (ofX (Sum.elim 0 (0 : AncQubit 𝓔 rA rB nB → F2)) :
          Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp = 0 := by
        rw [GenPauli.toSymp_ofX]; funext p; rcases p with (_ | _) | (_ | _) <;> rfl
      rw [hzero]; exact zero_mem _
    · have hbM : b.val ∈ maskInfoSet IB rootF := by
        refine mem_maskInfoSet.2 ⟨b.property, fun s' heq => ?_⟩
        by_cases hss : s' = s
        · exact hbr (heq.trans (congrArg rootF hss))
        · exact Finset.disjoint_left.1 (hF_disj s s' (Ne.symm hss)) hbs (heq ▸ hroot s')
      have h := StabCode.mem_foldl_measureHat_sourceX (maskMap 𝓔 rA rB nB σ) V
        (hMX t ⟨b.val, hbM⟩)
      have heq := maskMap_transpose_mulVec_maskLogicalX_of_mem (rA := rA) 𝓔 B hB F hF_sub hF_disj
        hroot t ⟨b.val, hbM⟩ hbs
      have hsub : (⟨b.val, (mem_maskInfoSet.1 hbM).1⟩ : IB) = b := Subtype.ext rfl
      rw [hsub] at heq
      rwa [heq] at h
  refine ⟨fun t b b' s hb hb' => ?_, fun t b hbnot => ?_, fun t s => ?_⟩
  · have h1 := hpairRoot t b s hb
    have h2 := hpairRoot t b' s hb'
    have heq : (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b + 𝓔.ancillaX B hB t b')) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp =
        (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b +
          𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩)) :
          Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp +
        (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b' +
          𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩)) :
          Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp := by
      rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, Symp.mk_add, add_zero]
      congr 1; funext p
      rcases p with _ | q
      · simp
      · simp only [Sum.elim_inr, Pi.add_apply]
        have hc : 𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q +
            𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q = 0 := CharTwo.add_self_eq_zero _
        calc 𝓔.ancillaX B hB t b q + 𝓔.ancillaX B hB t b' q
            = 𝓔.ancillaX B hB t b q + 𝓔.ancillaX B hB t b' q +
                (𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q +
                  𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q) := by rw [hc, add_zero]
          _ = (𝓔.ancillaX B hB t b q + 𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q) +
                (𝓔.ancillaX B hB t b' q +
                  𝓔.ancillaX B hB t ⟨rootF s, hF_sub s (hroot s)⟩ q) := by abel
    rw [heq]; exact add_mem h1 h2
  · have hbM : b.val ∈ maskInfoSet IB rootF :=
      mem_maskInfoSet.2 ⟨b.property, fun s heq => hbnot s (heq ▸ hroot s)⟩
    have h := StabCode.mem_foldl_measureHat_sourceX (maskMap 𝓔 rA rB nB σ) V
      (hMX t ⟨b.val, hbM⟩)
    have heq := maskMap_transpose_mulVec_maskLogicalX_of_notMem (rA := rA) 𝓔 B hB F hF_sub
      hF_disj hroot t ⟨b.val, hbM⟩ hbnot
    have hsub : (⟨b.val, (mem_maskInfoSet.1 hbM).1⟩ : IB) = b := Subtype.ext rfl
    rw [hsub] at heq
    rwa [heq] at h
  · have hgrid : (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) :
        Pauli (MaskQubit 𝓔 rA rB nB σ ⊕ AncQubit 𝓔 rA rB nB)).toSymp ∈ V := by
      rw [← StabCode.zTarget_eq, HorizontalHyperedges.gridAncillaZ, map_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      split_ifs
      · exact hAZ t b
      · rw [map_zero]; exact zero_mem _
    exact StabCode.mem_foldl_measureHat_sourceX_targetZ_cancel (maskMap 𝓔 rA rB nB σ) V
      (hMZ _ (maskMap_mulVec_gridAncillaZ_mem_C_Z 𝓔 hA B F hF_sub t s)) hgrid

/-- Three-block CNOT pattern for Step 4 (`Q_M → Q_A`, identity on `Q_D`). -/
def step4Map (rA rB nB σ : Type*) [DecidableEq rA] [DecidableEq rB] [DecidableEq nB]
    [DecidableEq σ] :
    Matrix (DataQubit rA nA rB nB ⊕ MaskQubit 𝓔 rA rB nB σ) (AncQubit 𝓔 rA rB nB) F2 :=
  Matrix.fromRows 0 (maskMap 𝓔 rA rB nB σ)

/-- Three-block CNOT pattern for Step 5 (`Q_D → Q_A`, identity on `Q_M`). -/
def step5Map (rA rB nB σ : Type*) [DecidableEq rA] [DecidableEq rB] [DecidableEq nB]
    [DecidableEq σ] :
    Matrix (DataQubit rA nA rB nB ⊕ MaskQubit 𝓔 rA rB nB σ) (AncQubit 𝓔 rA rB nB) F2 :=
  Matrix.fromRows 𝓔.ppmMap 0

/-- Single-qubit `X` measurements on the mask block `Q_M` inside `(Q_D ⊕ Q_M) ⊕ Q_A`. -/
noncomputable def threeBlockMaskXList :
    List (Symp (ThreeBlockQubit 𝓔 rA rB nB σ) F2) :=
  (Finset.univ : Finset (MaskQubit 𝓔 rA rB nB σ)).toList.map fun j =>
    StabCode.xSource (Sum.elim (0 : DataQubit rA nA rB nB → F2) (Pi.single j 1))

theorem threeBlockMaskXList_isotropic :
    ∀ p ∈ (threeBlockMaskXList 𝓔 : List (Symp (ThreeBlockQubit 𝓔 rA rB nB σ) F2)),
      ∀ q ∈ (threeBlockMaskXList 𝓔 : List (Symp (ThreeBlockQubit 𝓔 rA rB nB σ) F2)),
      Symp.form p q = 0 := by
  intro p hp q hq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hq
  exact StabCode.form_mk_zero_right _ _

/-- **Step 4 three-block homomorphic CNOT preserves the joint stabilizer of `(Q_D ⊕ Q_M) ⊕ Q_A`**.
-/
theorem mapAut_homCNOT_step4 (A : Matrix rA nA F2) (B : Matrix rB nB F2) (F : σ → Finset nB) :
    (((CSSCode.hgp A B).directSum (maskCode 𝓔 A B F)).directSum
        (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode.mapAut
        (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)) =
      (((CSSCode.hgp A B).directSum (maskCode 𝓔 A B F)).directSum
        (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode := by
  have hm := (CSSCode.mapAut_homCNOT_iff _ _ _).1 (mapAut_homCNOT_maskMap 𝓔 A B F)
  refine (CSSCode.mapAut_homCNOT_iff _ _ _).2 ⟨fun x hx => ?_, fun z hz => ?_⟩
  · have hmul : x ᵥ* step4Map 𝓔 rA rB nB σ = (x ∘ Sum.inr) ᵥ* maskMap 𝓔 rA rB nB σ := by
      funext a; simp [step4Map, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    rw [hmul]
    exact hm.1 (x ∘ Sum.inr) hx.2
  · have hzM := hm.2 z hz
    have hmul : step4Map 𝓔 rA rB nB σ *ᵥ z =
        Sum.elim (0 : DataQubit rA nA rB nB → F2) (maskMap 𝓔 rA rB nB σ *ᵥ z) := by
      funext p; rcases p with d | m <;> simp [step4Map, Matrix.mulVec, dotProduct]
    rw [hmul]
    exact ⟨zero_mem (CSSCode.hgp A B).C_Z, hzM⟩

/-- **Step 5 three-block homomorphic CNOT preserves the joint stabilizer of `(Q_D ⊕ Q_M) ⊕ Q_A`**.
-/
theorem mapAut_homCNOT_step5 (A : Matrix rA nA F2) (B : Matrix rB nB F2) (F : σ → Finset nB) :
    (((CSSCode.hgp A B).directSum (maskCode 𝓔 A B F)).directSum
        (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode.mapAut
        (PauliAut.homCNOT (step5Map 𝓔 rA rB nB σ)) =
      (((CSSCode.hgp A B).directSum (maskCode 𝓔 A B F)).directSum
        (CSSCode.hgp (𝓔.ancillaCheck A) B)).toStabCode := by
  have hp := (CSSCode.mapAut_homCNOT_iff _ _ _).1 (𝓔.mapAut_homCNOT_ppmMap A B)
  refine (CSSCode.mapAut_homCNOT_iff _ _ _).2 ⟨fun x hx => ?_, fun z hz => ?_⟩
  · have hmul : x ᵥ* step5Map 𝓔 rA rB nB σ = (x ∘ Sum.inl) ᵥ* 𝓔.ppmMap := by
      funext a; simp [step5Map, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    rw [hmul]
    exact hp.1 (x ∘ Sum.inl) hx.1
  · have hzD := hp.2 z hz
    have hmul : step5Map 𝓔 rA rB nB σ *ᵥ z =
        Sum.elim (𝓔.ppmMap *ᵥ z) (0 : MaskQubit 𝓔 rA rB nB σ → F2) := by
      funext p; rcases p with d | m <;> simp [step5Map, Matrix.mulVec, dotProduct]
    rw [hmul]
    exact ⟨hzD, zero_mem (maskCode 𝓔 A B F).C_Z⟩

/-- **Full end-to-end physical 3-block GPPM protocol** (arXiv:2407.18490, §IV.A, Def. `def:GPPMs`,
Alg. `alg:HGP_grid_PPMs`, Steps 1–5 without abstract direct logical measurements):
on `(Q_D ⊕ Q_M) ⊕ Q_A`, start from any state whose ancilla `Q_A` is in `|0̄⟩` (stabilized by every
`Z̄'_{t,b}`) and whose mask block `Q_M` is in `|+̄⟩` (stabilized by `Q_M.C_Z` and every canonical
mask `X`-logical `maskLogicalX t b`).
1. **Step 4**: apply the vertical homomorphic CNOT `Q_M → Q_A` (`step4Map`) and measure every
   qubit of `Q_M` transversally in the `X` basis (`threeBlockMaskXList`).
2. **Step 5**: apply the horizontal homomorphic CNOT `Q_D → Q_A` (`step5Map`) and measure every
   qubit of `Q_A` transversally in the `Z` basis (`StabCode.targetZList`).

Then:
* after Step 4, every `IsMaskX` generator and every `gridAncillaZ(t, s)` is a stabilizer class on
  `Q_A`;
* after Step 5, every grid product `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` is a stabilizer class on `Q_D`,
  for all `(t, s) ∈ τ × σ` jointly. -/
theorem gppm_threeBlock_readout {rootF : σ → nB} (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hroot : ∀ s, rootF s ∈ F s)
    (V : Submodule F2 (Symp (ThreeBlockQubit 𝓔 rA rB nB σ) F2))
    (hMZ : ∀ z ∈ (maskCode 𝓔 A B F).C_Z,
      (ofZ (Sum.elim (Sum.elim 0 z) 0) : Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V)
    (hMX : ∀ t (b : maskInfoSet IB rootF),
      (ofX (Sum.elim (Sum.elim 0 (maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b)) 0) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V)
    (hAZ : ∀ t (b : IB),
      (ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)) : Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V) :
    let V₄ := (threeBlockMaskXList (rA := rA) (rB := rB) (nB := nB) (σ := σ) 𝓔).foldl
      StabCode.measureHat
      (V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix))
    let V₅ := (StabCode.targetZList (DataQubit rA nA rB nB ⊕ MaskQubit 𝓔 rA rB nB σ)
        (AncQubit 𝓔 rA rB nB)).foldl StabCode.measureHat
      (V₄.map (Matrix.mulVecLin (PauliAut.homCNOT (step5Map 𝓔 rA rB nB σ)).symplecticMatrix))
    (∀ t (b : maskInfoSet IB rootF),
      (ofX (Sum.elim 0 ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ
          maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V₄) ∧
    (∀ t s,
      (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V₄) ∧
    (∀ t s,
      (ofZ (Sum.elim (Sum.elim (𝓔.gridZ hA B hB F t s) 0) 0) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V₅) := by
  intro V₄ V₅
  have hxSpan : ∀ x : MaskQubit 𝓔 rA rB nB σ → F2,
      StabCode.xSource (ι' := AncQubit 𝓔 rA rB nB)
          (Sum.elim (0 : DataQubit rA nA rB nB → F2) x) ∈
        Submodule.span F2
          {p | p ∈ threeBlockMaskXList (rA := rA) (rB := rB) (nB := nB) (σ := σ) 𝓔} := by
    intro x
    have hx : Sum.elim (0 : DataQubit rA nA rB nB → F2) x =
        ∑ j : MaskQubit 𝓔 rA rB nB σ,
          x j • Sum.elim (0 : DataQubit rA nA rB nB → F2) (Pi.single j (1 : F2)) := by
      funext p; rcases p with d | m
      · simp [Finset.sum_apply]
      · simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))
  have hstep4X : ∀ t (b : maskInfoSet IB rootF),
      (ofX (Sum.elim 0 ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ
          maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V₄ := by
    intro t b
    let x : MaskQubit 𝓔 rA rB nB σ → F2 :=
      maskLogicalX 𝓔 B hB F hF_sub hF_disj hroot t b
    have hmul : (step4Map 𝓔 rA rB nB σ)ᵀ *ᵥ Sum.elim (0 : DataQubit rA nA rB nB → F2) x =
        (maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ x := by
      funext a; simp [step4Map, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hcnot : (ofX (Sum.elim (Sum.elim 0 x) ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ x)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈
        V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix) := by
      refine ⟨_, hMX t b, ?_⟩
      rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofX_inl,
        ← Matrix.mulVec_transpose, hmul]
    have h1 := StabCode.mem_foldl_measureHat_of_mem _
      (threeBlockMaskXList (rA := rA) (rB := rB) (nB := nB) (σ := σ) 𝓔)
      (threeBlockMaskXList_isotropic 𝓔) hcnot fun p hp => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
        exact StabCode.form_mk_zero_right _ _
    have h2 := StabCode.span_le_foldl_measureHat
      (V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix))
      (threeBlockMaskXList (rA := rA) (rB := rB) (nB := nB) (σ := σ) 𝓔)
      (threeBlockMaskXList_isotropic 𝓔) (hxSpan x)
    have heq : (ofX (Sum.elim 0 ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ x)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp =
        (ofX (Sum.elim (Sum.elim 0 x) ((maskMap 𝓔 rA rB nB σ)ᵀ *ᵥ x)) :
          Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp +
        StabCode.xSource (Sum.elim 0 x) := by
      rw [StabCode.xSource_eq, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX,
        Symp.mk_add, add_zero]
      congr 1; funext p; rcases p with (d | m) | a <;> simp [CharTwo.add_self_eq_zero]
    rw [heq]; exact add_mem h1 h2
  have hstep4Z : ∀ t s,
      (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V₄ := by
    intro t s
    let z : AncQubit 𝓔 rA rB nB → F2 := 𝓔.gridAncillaZ hA F IB t s
    have hmul : step4Map 𝓔 rA rB nB σ *ᵥ z =
        Sum.elim (0 : DataQubit rA nA rB nB → F2) (maskMap 𝓔 rA rB nB σ *ᵥ z) := by
      funext p; rcases p with d | m <;> simp [step4Map, Matrix.mulVec, dotProduct]
    have hgrid : (ofZ (Sum.elim 0 z) : Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈ V := by
      rw [← StabCode.zTarget_eq]
      dsimp only [z]
      rw [HorizontalHyperedges.gridAncillaZ, map_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      split_ifs
      · exact hAZ t b
      · rw [map_zero]; exact zero_mem _
    have h1 : (ofZ (Sum.elim (Sum.elim 0 (maskMap 𝓔 rA rB nB σ *ᵥ z)) 0) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈
        V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix) :=
      ⟨_, hMZ _ (maskMap_mulVec_gridAncillaZ_mem_C_Z 𝓔 hA B F hF_sub t s),
        by rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofZ_inl]⟩
    have h2 : (ofZ (Sum.elim (Sum.elim 0 (maskMap 𝓔 rA rB nB σ *ᵥ z)) z) :
        Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈
        V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix) :=
      ⟨_, hgrid, by
        rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofZ_inr, hmul]⟩
    have hcnot : (ofZ (Sum.elim 0 z) : Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp ∈
        V.map (Matrix.mulVecLin (PauliAut.homCNOT (step4Map 𝓔 rA rB nB σ)).symplecticMatrix) := by
      have heq : (ofZ (Sum.elim 0 z) : Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp =
          (ofZ (Sum.elim (Sum.elim 0 (maskMap 𝓔 rA rB nB σ *ᵥ z)) 0) :
            Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp +
          (ofZ (Sum.elim (Sum.elim 0 (maskMap 𝓔 rA rB nB σ *ᵥ z)) z) :
            Pauli (ThreeBlockQubit 𝓔 rA rB nB σ)).toSymp := by
        rw [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.mk_add, add_zero]
        congr 1; funext p; rcases p with (d | m) | a <;> simp [CharTwo.add_self_eq_zero]
      rw [heq]; exact add_mem h1 h2
    refine StabCode.mem_foldl_measureHat_of_mem _
      (threeBlockMaskXList (rA := rA) (rB := rB) (nB := nB) (σ := σ) 𝓔)
      (threeBlockMaskXList_isotropic 𝓔) hcnot fun p hp => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    rw [StabCode.xSource_eq, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp [dotProduct, Fintype.sum_sum_type]
  refine ⟨hstep4X, hstep4Z, fun t s => ?_⟩
  have h5mul : step5Map 𝓔 rA rB nB σ *ᵥ 𝓔.gridAncillaZ hA F IB t s =
      Sum.elim (𝓔.gridZ hA B hB F t s) (0 : MaskQubit 𝓔 rA rB nB σ → F2) := by
    funext p
    rcases p with d | m
    · rw [← 𝓔.ppmMap_mulVec_gridAncillaZ hA B hB F t s]
      simp [step5Map, Matrix.mulVec, dotProduct]
    · simp [step5Map, Matrix.mulVec, dotProduct]
  rw [← h5mul]
  exact StabCode.mem_foldl_measureHat_targetZ (step5Map 𝓔 rA rB nB σ) V₄ (hstep4Z t s)

/-! ### Single-round fault distance of Step 4 (mask-code vertical `X`-readout) -/

/-- **Chain-map condition (`Prop. chain`) for the mask step**: `maskMap` carries `Z`-stabilizers
of `Q_A = hgp A' B` into `Z`-stabilizers of `Q_M = hgp A' B_M`, which pass the `X`-checks of
`Q_M` and commute with every read-out mask `X`-logical `x' ∈ Q_M.C_Z.dual`. -/
theorem maskMap_mulVec_mem_C_Z {s : AncQubit 𝓔 rA rB nB → F2}
    (hs : s ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z)
    {x' : MaskQubit 𝓔 rA rB nB σ → F2} (hx' : x' ∈ (maskCode 𝓔 A B F).C_Z.dual) :
    hgpHX (𝓔.ancillaCheck A) (maskCheck B F) *ᵥ (maskMap 𝓔 rA rB nB σ *ᵥ s) = 0 ∧
      x' ⬝ᵥ (maskMap 𝓔 rA rB nB σ *ᵥ s) = 0 := by
  have hmem : maskMap 𝓔 rA rB nB σ *ᵥ s ∈ (maskCode 𝓔 A B F).C_Z :=
    ((CSSCode.mapAut_homCNOT_iff _ _ _).1 (mapAut_homCNOT_maskMap 𝓔 A B F)).2 s hs
  refine ⟨?_, ?_⟩
  · have hd : maskMap 𝓔 rA rB nB σ *ᵥ s ∈ (maskCode 𝓔 A B F).C_X.dual :=
      LinearCode.mem_dual.2 fun x hx => by
        rw [dotProduct_comm]
        exact LinearCode.mem_dual.1 ((maskCode 𝓔 A B F).orth hx) _ hmem
    rw [maskCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] at hd
    exact hd
  · rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx' _ hmem

/-- **Exact `Z`-type fault distance of Step 4 (`X`-readout through the mask code)**
(arXiv:2407.18490, §IV.A; arXiv:2610.10731, Prop. `prop:fd`, with `X`/`Z` roles swapped): for any
read-out mask `X`-logical `x' ∈ Q_M.C_Z.dual`, the least weight of an undetected harmful set of
`Z` faults is `min(d_Z(Q_A), d_Z_readout)`. -/
theorem zFaultDist_maskStep_eq_min {x' : MaskQubit 𝓔 rA rB nB σ → F2}
    (hx' : x' ∈ (maskCode 𝓔 A B F).C_Z.dual) :
    HomMeasFault.xFaultDist (hgpHX (𝓔.ancillaCheck A) B) (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z
        (hgpHX (𝓔.ancillaCheck A) (maskCheck B F)) (maskMap 𝓔 rA rB nB σ) x' =
      min (HomMeasFault.dataDist (hgpHX (𝓔.ancillaCheck A) B)
            (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z)
        (HomMeasFault.dX (hgpHX (𝓔.ancillaCheck A) (maskCheck B F))
          (maskMap 𝓔 rA rB nB σ) x') := by
  classical
  exact HomMeasFault.xFaultDist_eq_min _ _ _ _ _ fun _ hs =>
    maskMap_mulVec_mem_C_Z 𝓔 B F hs hx'

include hB in
/-- **`Z`-type fault distance lower bound for Step 4**: at least `min(d(ker A), d(ker Bᵀ))`. -/
theorem le_zFaultDist_maskStep (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty)
    {x' : MaskQubit 𝓔 rA rB nB σ → F2} (hx' : x' ∈ (maskCode 𝓔 A B F).C_Z.dual) :
    min (ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2))) ≤
      HomMeasFault.xFaultDist (hgpHX (𝓔.ancillaCheck A) B)
        (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z
        (hgpHX (𝓔.ancillaCheck A) (maskCheck B F)) (maskMap 𝓔 rA rB nB σ) x' := by
  classical
  rw [zFaultDist_maskStep_eq_min 𝓔 B F hx']
  refine le_min ?_ ?_
  · refine le_trans (min_le_min (𝓔.minDist_le_minDist_ancillaCheck A) le_rfl)
      ((CSSCode.min_minDist_le_zDistance_hgp (𝓔.ancillaCheck A) B).trans
        (HomMeasFault.le_dataDist _ _ fun z hz hzS => ?_))
    refine iInf_le (fun x : {x // x ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual ∧
        x ∉ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z} => (hammingNorm x.val : ℕ∞)) ⟨z, ?_, hzS⟩
    rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hz
  · refine le_trans (min_le_min (𝓔.minDist_le_minDist_ancillaCheck A)
        (minDist_transpose_le_maskCheck hB hF_sub hF_disj hF_ne))
      ((CSSCode.min_minDist_le_zDistance_hgp (𝓔.ancillaCheck A) (maskCheck B F)).trans
        (HomMeasFault.le_dX _ _ _ (hammingNorm_maskMap_mulVec_le 𝓔) fun v hv hxv => ?_))
    refine iInf_le (fun x : {x // x ∈ (maskCode 𝓔 A B F).C_X.dual ∧
        x ∉ (maskCode 𝓔 A B F).C_Z} => (hammingNorm x.val : ℕ∞)) ⟨v, ?_, ?_⟩
    · rw [maskCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact hv
    · intro hvZ
      have := LinearCode.mem_dual.1 hx' v hvZ
      rw [dotProduct_comm] at this
      rw [this] at hxv
      exact zero_ne_one hxv

include hA in
/-- **`X`-type fault distance lower bound for Step 4**: at least `min(d(ker B), d(ker Aᵀ))` for
every space `T` containing the `X`-stabilizers of `Q_A`. -/
theorem le_xFaultDist_maskStep (T : Submodule F2 (AncQubit 𝓔 rA rB nB → F2))
    (hT : (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X ≤ T) :
    min (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2))) ≤
      HomMeasFault.zFaultDist (hgpHZ (𝓔.ancillaCheck A) B)
        (hgpHZ (𝓔.ancillaCheck A) (maskCheck B F)) (maskMap 𝓔 rA rB nB σ) T := by
  classical
  refine le_trans (min_le_min le_rfl (𝓔.minDist_transpose_le_ancillaCheck hA))
    ((CSSCode.min_minDist_le_xDistance_hgp (𝓔.ancillaCheck A) B).trans
      (HomMeasFault.le_zFaultDist _ _ _ _ (hammingNorm_maskMap_transpose_mulVec_le 𝓔)
        fun v hv hvT => ?_))
  refine iInf_le (fun x : {x // x ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z.dual ∧
      x ∉ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X} => (hammingNorm x.val : ℕ∞))
    ⟨v, ?_, fun h => hvT (hT h)⟩
  rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hv

include hA hB in
/-- **Combined single-round fault distance of Step 4 is at least `d`**: for any read-out mask
`X`-logical `x' ∈ Q_M.C_Z.dual` and any `T ≥ Q_A.C_X`, the combined fault distance of the
mask-code measurement is at least `min(d(ker A), d(ker B), d(ker Aᵀ), d(ker Bᵀ))` (`= min(d_A, d_B)`
for full-rank `A, B`). -/
theorem le_faultDist_maskStep (hF_sub : ∀ s, F s ⊆ IB)
    (hF_disj : ∀ s s', s ≠ s' → Disjoint (F s) (F s')) (hF_ne : ∀ s, (F s).Nonempty)
    {x' : MaskQubit 𝓔 rA rB nB σ → F2} (hx' : x' ∈ (maskCode 𝓔 A B F).C_Z.dual)
    (T : Submodule F2 (AncQubit 𝓔 rA rB nB → F2))
    (hT : (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X ≤ T) :
    min (min (ClassicalCode.minDist (LinearCode.ofCheck A : Set (nA → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck B : Set (nB → F2))))
      (min (ClassicalCode.minDist (LinearCode.ofCheck Aᵀ : Set (rA → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck Bᵀ : Set (rB → F2)))) ≤
      ⨅ (p : ((AncQubit 𝓔 rA rB nB → F2) × (AncQubit 𝓔 rA rB nB → F2) ×
            (MaskQubit 𝓔 rA rB nB σ → F2)) ×
          ((MaskQubit 𝓔 rA rB nB σ → F2) × (MaskQubit 𝓔 rA rB nB σ → F2) ×
            (AncQubit 𝓔 rA rB nB → F2)))
        (_ : (HomMeasFault.XUndetected (hgpHX (𝓔.ancillaCheck A) B)
              (hgpHX (𝓔.ancillaCheck A) (maskCheck B F)) (maskMap 𝓔 rA rB nB σ) p.1 ∧
            HomMeasFault.ZUndetected (hgpHZ (𝓔.ancillaCheck A) B)
              (hgpHZ (𝓔.ancillaCheck A) (maskCheck B F)) (maskMap 𝓔 rA rB nB σ) p.2) ∧
          (HomMeasFault.XHarmful (CSSCode.hgp (𝓔.ancillaCheck A) B).C_Z
              (maskMap 𝓔 rA rB nB σ) x' p.1 ∨
            HomMeasFault.ZHarmful (maskMap 𝓔 rA rB nB σ) T p.2)),
        ((HomMeasFault.xWeight p.1 +
          (hammingNorm p.2.1 + hammingNorm p.2.2.1 + hammingNorm p.2.2.2) : ℕ) : ℕ∞) := by
  classical
  rw [HomMeasFault.faultDist_eq_min_of_split _ _ _ _ HomMeasFault.xWeight
    (fun c => hammingNorm c.1 + hammingNorm c.2.1 + hammingNorm c.2.2)]
  · refine le_min ?_ ?_
    · exact le_trans (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
          (le_trans (min_le_right _ _) (min_le_right _ _)))
        (le_zFaultDist_maskStep 𝓔 B hB F hF_sub hF_disj hF_ne hx')
    · exact le_trans (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
          (le_trans (min_le_right _ _) (min_le_left _ _)))
        (le_xFaultDist_maskStep 𝓔 hA B F T hT)
  · simp [HomMeasFault.XUndetected]
  · simp [HomMeasFault.ZUndetected]
  · intro p; omega
  · intro p; omega
  · intro a; simp
  · intro b; simp [HomMeasFault.xWeight]

end QuantumMask

end HGPMask
