/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPHorizontalPPM
import FTQCLean.Stabilizer.GraphMeasurement

/-!
# Steane readout and grid Pauli product measurements for hypergraph products

Xu et al., arXiv:2407.18490, §III.D.2 (Alg. *Horizontal PPMs for HGP code*, Theorem
`theorem:horizontal_PPMs_FT`) and §IV.A (Def. `def:GPPMs`, Alg. `alg:HGP_grid_PPMs`).

**Measurement through a homomorphic CNOT.** Let `S` be a stabilizer on two blocks `ι ⊕ ι'` and
`γ : Matrix ι ι' F2` a CNOT pattern from the first block to the second. If the second block is
initialised so that `Z^z` stabilizes it (`Z^z ⊗ 1 ∈ S` on the target block), then measuring
`Z^z` on the target block after the homomorphic CNOT has the same post-measurement classes as
measuring `Z^{γ z}` on the control block before it and then applying the CNOT
(`StabCode.hat_measure_mapAut_homCNOT_ofZ_inr`). This is the Steane-type readout of Fig.
`fig:homomorphic_measurement`(c) of the source, stated for one measured ancilla parity: the
outcome of `Z^z`, the parity of the transversal `Z` outcomes on the support of `z`, is the
outcome of the data operator `Z^{γ z}`.

**The ancilla code of the horizontal gadget.** For hyperedges `E t` inside an information set
`IA` of `ker A`, the roots `root t` form an information set of the kernel of the ancilla check
matrix `A' = A^{S,+H_rep}` (`HorizontalHyperedges.isInfoSet_rootSet`). Hence
`dim ker A' = |τ|` (`finrank_ofCheck_ancillaCheck`), the ancilla logicals `X̄'_{t,b}`, `Z̄'_{t,b}`
are the canonical logical basis of `hgp A' B` for this information set (`ancillaX_eq_canonical`,
`ancillaZ_eq_canonical`), and when `ker Bᵀ = 0` there are exactly `numLogical` of them
(`card_ancillaLogical_eq_numLogical`): the ancilla logical basis is complete.

**Readout of the horizontal gadget** (`HorizontalHyperedges.hat_measure_ancillaZ`): with the
ancilla in a state stabilized by `Z̄'_{t,b}`, measuring `Z̄'_{t,b}` after the homomorphic CNOT is
measuring `∏_{a ∈ E t} Z̄_{a,b}` on the data before it. The data `Z̄_{a,b}` are unchanged by the
CNOT (`homCNOT_canonicalZ`), as are the `X̄_{a,b}` with `a` outside the hyperedges
(`HorizontalHyperedges.homCNOT_canonicalX_of_mem_punct`).

**Grid Pauli product measurements** (Def. `def:GPPMs`). For column hyperedges `E t ⊆ IA` and row
sets `F s` of `nB`, the grid product `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` (`gridZ`) is the image under
`γ` of the ancilla operator `∑_{b ∈ F s} Z̄'_{t,b}` (`ppmMap_mulVec_gridAncillaZ`), and pairs with
the canonical `X̄_{a,b}` by the indicator of `E t × F s` (`canonicalX_dotProduct_gridZ`). Its
measurement is the last step of Alg. `alg:HGP_grid_PPMs` (`hat_measure_gridAncillaZ`).

**Scope restriction (mask step):** the GPPM readout takes as a hypothesis that the ancilla state
is stabilized by `∑_{b ∈ F s} Z̄'_{t,b}`, which is what step 4 of Alg. `alg:HGP_grid_PPMs` (the
vertical `X`-PPMs with the mask code) prepares. The hypothesis is discharged at the level of
stabilizer classes, together with the joint transversal readout, in
`FTQCLean/Stabilizer/HGPGridPPMReadout.lean`; the mask code with its vertical gadgets and the
fault tolerance of the gadget are not formalized; see
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Matrix Pauli

/-! ### Measurement through a homomorphic CNOT -/

namespace StabCode

section Generic

variable {ι : Type*} [Fintype ι]

/-- Adding to the measured class a class `q` of the stabilizer orthogonal to it does not change
the classes after the measurement. -/
theorem measureHat_add_of_mem {V : Submodule F2 (Symp ι F2)} (hV : V ≤ Symp.dual V)
    {p q : Symp ι F2} (hq : q ∈ V) (hpq : Symp.form q p = 0) :
    measureHat V (p + q) = measureHat V p := by
  have key : ∀ v ∈ V, Symp.form v (p + q) = Symp.form v p := fun v hv => by
    rw [map_add, Symp.mem_dual.1 (hV hq) v hv, add_zero]
  have hq' : q ∈ {v | v ∈ V ∧ Symp.form v p = 0} := ⟨hq, hpq⟩
  apply le_antisymm
  · rw [measureHat, Submodule.span_le]
    rintro w (hw | ⟨hwV, hw⟩)
    · rw [hw]
      exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ hq'))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨hwV, by rwa [key w hwV] at hw⟩)
  · rw [measureHat, Submodule.span_le]
    rintro w (hw | ⟨hwV, hw⟩)
    · rw [hw]
      have h1 : p + q ∈ measureHat V (p + q) := Submodule.subset_span (Set.mem_insert _ _)
      have h2 : q ∈ measureHat V (p + q) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ ⟨hq, by rw [key q hq]; exact hpq⟩)
      simpa using sub_mem h1 h2
    · exact Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨hwV, by rw [key w hwV]; exact hw⟩)

end Generic

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

private theorem symp_add_self {κ : Type*} (v : Symp κ F2) : v + v = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (v i)

/-- A `Z`-type Pauli operator is Hermitian. -/
theorem isHermitian_ofZ {κ : Type*} [Fintype κ] (z : κ → F2) : (ofZ z : Pauli κ).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofZ_add]
  have : z + z = 0 := by funext i; exact CharTwo.add_self_eq_zero (z i)
  rw [this, GenPauli.ofZ_zero]

/-- The `Z`-type class `Z^{u} ⊗ 1` on the control block is the sum of the class of the target
operator `1 ⊗ Z^z` and of its image `Z^{γ z} ⊗ Z^z` under the homomorphic CNOT. -/
private theorem toSymp_ofZ_inr_eq (γ : Matrix ι ι' F2) (z : ι' → F2) :
    (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp =
      (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp +
        (PauliAut.homCNOT γ (ofZ (Sum.elim 0 z))).toSymp := by
  rw [CSSCode.homCNOT_ofZ_inr, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ,
    Symp.mk_add, add_zero]
  congr 1
  funext p
  cases p <;> simp [CharTwo.add_self_eq_zero]

/-- If `1 ⊗ Z^z ∈ S` and some element of `S` does not commute with `Z^{u} ⊗ 1`, `u = γ z`, then
after the homomorphic CNOT some element of the stabilizer does not commute with `1 ⊗ Z^z`. -/
theorem exists_not_commute_homCNOT_ofZ_inr (S : StabCode (ι ⊕ ι')) (γ : Matrix ι ι' F2)
    {z : ι' → F2} {u : ι → F2} (hu : γ *ᵥ z = u) (hz : ofZ (Sum.elim 0 z) ∈ S)
    (h : ∃ M ∈ S, ¬ Commute M (ofZ (Sum.elim u 0))) :
    ∃ M ∈ S.mapAut (PauliAut.homCNOT γ), ¬ Commute M (ofZ (Sum.elim 0 z)) := by
  obtain ⟨M, hM, hMc⟩ := h
  refine ⟨PauliAut.homCNOT γ M, mem_mapAut.2 (by rwa [PauliAut.inv_apply_apply]), fun hc => ?_⟩
  apply hMc
  have h1 : Commute (PauliAut.homCNOT γ M) (PauliAut.homCNOT γ (ofZ (Sum.elim 0 z))) :=
    (PauliAut.commute_apply _).2 (S.commute hM hz)
  have heq : (ofZ (Sum.elim u 0) : Pauli (ι ⊕ ι')).toSymp =
      (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp +
        (PauliAut.homCNOT γ (ofZ (Sum.elim 0 z))).toSymp := by
    rw [toSymp_ofZ_inr_eq γ z, hu, add_assoc, symp_add_self, add_zero]
  rw [Pauli.commute_iff, ← PauliAut.form_toSymp_apply (PauliAut.homCNOT γ) M,
    CSSCode.homCNOT_ofZ_inl, heq, map_add, Pauli.commute_iff.1 hc, Pauli.commute_iff.1 h1,
    add_zero]

/-- **Measurement through a homomorphic CNOT** (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c), the Steane-type measurement with a homomorphic CNOT). Let the
target block be stabilized by `1 ⊗ Z^z`. Measuring `1 ⊗ Z^z` after the CNOT pattern of `γ` gives
the classes obtained by measuring `Z^{γ z} ⊗ 1` before the CNOT and then applying it, for any
outcomes. -/
theorem hat_measure_mapAut_homCNOT_ofZ_inr (S : StabCode (ι ⊕ ι')) (γ : Matrix ι ι' F2)
    {z : ι' → F2} {u : ι → F2} (hu : γ *ᵥ z = u) (hz : ofZ (Sum.elim 0 z) ∈ S)
    (h : ∃ M ∈ S, ¬ Commute M (ofZ (Sum.elim u 0))) (b b' : F2) :
    ((S.mapAut (PauliAut.homCNOT γ)).measure (ofZ (Sum.elim 0 z)) (isHermitian_ofZ _)
        (exists_not_commute_homCNOT_ofZ_inr S γ hu hz h) b).hat =
      ((S.measure (ofZ (Sum.elim u 0)) (isHermitian_ofZ _) h b').mapAut
        (PauliAut.homCNOT γ)).hat := by
  rw [hat_mapAut_measure, hat_measure, CSSCode.homCNOT_ofZ_inl, toSymp_ofZ_inr_eq γ z, hu]
  refine measureHat_add_of_mem (S.mapAut _).hat_le_dual
    (toSymp_mem_hat (mem_mapAut.2 (by rwa [PauliAut.inv_apply_apply]))) ?_
  rw [CSSCode.homCNOT_ofZ_inr, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.form_mk]
  simp

end StabCode

/-! ### The ancilla code of the horizontal gadget: a complete logical basis -/

variable {rA nA rB nB τ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype τ]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq τ]

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ)

/-- The root of a hyperedge, as a remaining bit of the ancilla's classical code. -/
def rootBit (t : τ) : {j // j ∉ 𝓔.punct} :=
  ⟨𝓔.root t, 𝓔.notMem_punct_of_mem (𝓔.root_mem t)⟩

omit [Fintype nA] [DecidableEq τ] in
@[simp] theorem rootBit_val (t : τ) : (𝓔.rootBit t).val = 𝓔.root t := rfl

omit [Fintype nA] [DecidableEq τ] in
theorem rootBit_injective : Function.Injective 𝓔.rootBit := by
  intro t t' h
  by_contra hne
  refine Finset.disjoint_left.1 (𝓔.disjoint t t' hne) (𝓔.root_mem t) ?_
  have h' : 𝓔.root t = 𝓔.root t' := congrArg Subtype.val h
  rw [h']
  exact 𝓔.root_mem t'

/-- The roots of the hyperedges, an information set of the ancilla's classical code
(`isInfoSet_rootSet`). -/
def rootSet : Finset {j // j ∉ 𝓔.punct} :=
  Finset.univ.image 𝓔.rootBit

omit [Fintype nA] [DecidableEq τ] in
theorem card_rootSet : 𝓔.rootSet.card = Fintype.card τ := by
  rw [rootSet, Finset.card_image_of_injective _ 𝓔.rootBit_injective, Finset.card_univ]

omit [Fintype nA] [DecidableEq τ] in
theorem rootBit_mem_rootSet (t : τ) : 𝓔.rootBit t ∈ 𝓔.rootSet :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- The root of `E t` as an element of the information set `rootSet`. -/
def rootIdx (t : τ) : 𝓔.rootSet :=
  ⟨𝓔.rootBit t, 𝓔.rootBit_mem_rootSet t⟩

omit [Fintype nA] [DecidableEq τ] in
theorem rootIdx_bijective : Function.Bijective 𝓔.rootIdx := by
  refine ⟨fun t t' h => 𝓔.rootBit_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hj
  exact ⟨t, rfl⟩

variable {A : Matrix rA nA F2}

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- A codeword of the ancilla's classical code is constant on each hyperedge (the repetition
checks `e_a + e_{root t}`). -/
theorem apply_eq_rootBit {c : {j // j ∉ 𝓔.punct} → F2}
    (hc : c ∈ LinearCode.ofCheck (𝓔.ancillaCheck A)) {t : τ} {a : nA} (ha : a ∈ 𝓔.E t) :
    c ⟨a, 𝓔.notMem_punct_of_mem ha⟩ = c (𝓔.rootBit t) := by
  by_cases hr : a = 𝓔.root t
  · exact congrArg c (Subtype.ext hr)
  · have h := congrFun (LinearCode.mem_ofCheck.1 hc) (Sum.inr ⟨(t, a), ha, hr⟩)
    simp only [ancillaCheck, punctureAugment, Matrix.mulVec, Matrix.fromRows_apply_inr,
      Pi.zero_apply, repCheck, dotProduct, ite_mul, one_mul, zero_mul] at h
    rw [← Finset.sum_filter] at h
    have hfilt : (Finset.univ.filter fun j : {j // j ∉ 𝓔.punct} => j.val = a ∨ j.val = 𝓔.root t) =
        {⟨a, 𝓔.notMem_punct_of_mem ha⟩, 𝓔.rootBit t} := by
      ext j; simp [Subtype.ext_iff, rootBit]
    rw [hfilt, Finset.sum_pair (fun h => hr (congrArg Subtype.val h))] at h
    simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h

variable (hA : (LinearCode.ofCheck A).IsInfoSet IA)
include hA

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- **The roots form an information set of the ancilla's classical code** (arXiv:2407.18490,
proof of Theorem `horizontal_PPMs_FT`: `ker H₂' = span {(∑_{j ∈ e_i} b_j)|_{[n₂] ∖ S}}`). A
codeword is constant on each hyperedge and, extended by zero on the punctured bits, is a codeword
of `ker A`; so it is determined by its values at the roots, and every pattern of root values is
attained by a combination of the restricted merged codewords. -/
theorem isInfoSet_rootSet : (LinearCode.ofCheck (𝓔.ancillaCheck A)).IsInfoSet 𝓔.rootSet := by
  constructor
  · intro c hc hroot
    have hext : A *ᵥ (punctureIncl 𝓔.punct *ᵥ c) = 0 := by
      funext i
      have h := congrFun (LinearCode.mem_ofCheck.1 hc) (Sum.inl i)
      rw [Matrix.mulVec_mulVec, mul_punctureIncl]
      simpa [ancillaCheck, punctureAugment, Matrix.mulVec, Matrix.fromRows_apply_inl] using h
    have h0 := hA.1 _ (LinearCode.mem_ofCheck.2 hext) fun i hi => by
      rw [punctureIncl_mulVec]
      split_ifs with hS
      · rfl
      · obtain ⟨t, ht⟩ : ∃ t, i ∈ 𝓔.E t := by
          by_contra hne
          exact hS (𝓔.mem_punct.2 ⟨hi, fun t ht => hne ⟨t, ht⟩⟩)
        rw [𝓔.apply_eq_rootBit hc ht]
        exact hroot _ (𝓔.rootBit_mem_rootSet t)
    funext j
    have := congrFun h0 j.val
    rw [punctureIncl_mulVec] at this
    simpa [j.property] using this
  · intro v
    refine ⟨∑ t, v (𝓔.rootIdx t) • (fun j : {j // j ∉ 𝓔.punct} => 𝓔.merged hA t j.val),
      Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (𝓔.restrictedMerged_mem hA t), ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t']
    · rw [rootBit_val, 𝓔.merged_apply_of_mem hA t' (𝓔.subset t' (𝓔.root_mem t'))]
      simp [𝓔.root_mem t', rootIdx]
    · intro t _ htt
      have hne : 𝓔.root t' ∉ 𝓔.E t :=
        Finset.disjoint_left.1 (𝓔.disjoint t' t (Ne.symm htt)) (𝓔.root_mem t')
      rw [rootBit_val, 𝓔.merged_apply_of_mem hA t (𝓔.subset t' (𝓔.root_mem t'))]
      simp [hne]
    · simp

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- **Dimension of the ancilla's classical code**: `dim ker A' = |τ|`, one logical bit per
hyperedge. -/
theorem finrank_ofCheck_ancillaCheck :
    Module.finrank F2 (LinearCode.ofCheck (𝓔.ancillaCheck A)) = Fintype.card τ := by
  rw [← (𝓔.isInfoSet_rootSet hA).card_eq_finrank, 𝓔.card_rootSet]

omit [Fintype rA] [DecidableEq rA] [DecidableEq τ] in
/-- The canonical codeword of the root information set at `root t` is the restricted merged
codeword `(∑_{a ∈ E t} b^A_a)|_{nA ∖ S}`. -/
theorem infoVec_rootIdx (t : τ) :
    LinearCode.infoVec (𝓔.isInfoSet_rootSet hA) (𝓔.rootIdx t) =
      fun j : {j // j ∉ 𝓔.punct} => 𝓔.merged hA t j.val := by
  have hI := 𝓔.isInfoSet_rootSet hA
  refine sub_eq_zero.1 (hI.1 _ (Submodule.sub_mem _ (LinearCode.infoVec_mem hI _)
    (𝓔.restrictedMerged_mem hA t)) fun j hj => ?_)
  obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hj
  have h1 : LinearCode.infoVec hI (𝓔.rootIdx t) (𝓔.rootBit t') =
      if 𝓔.rootIdx t' = 𝓔.rootIdx t then 1 else 0 :=
    LinearCode.infoVec_apply hI (𝓔.rootIdx t) (𝓔.rootIdx t')
  rw [Pi.sub_apply, h1, rootBit_val,
    𝓔.merged_apply_of_mem hA t (𝓔.subset t' (𝓔.root_mem t'))]
  by_cases htt : t' = t
  · subst htt; simp [𝓔.root_mem t']
  · have hne : 𝓔.root t' ∉ 𝓔.E t :=
      Finset.disjoint_left.1 (𝓔.disjoint t' t htt) (𝓔.root_mem t')
    have hne' : 𝓔.rootIdx t' ≠ 𝓔.rootIdx t := fun h => htt (𝓔.rootIdx_bijective.1 h)
    simp [hne, hne']

variable (B : Matrix rB nB F2) {IB : Finset nB} (hB : (LinearCode.ofCheck B).IsInfoSet IB)

omit [Fintype rA] [Fintype rB] [DecidableEq rA] [DecidableEq rB] [DecidableEq τ] in
/-- The ancilla `X`-logical `X̄'_{t,b}` is the canonical `X`-logical of `hgp A' B` for the root
information set. -/
theorem ancillaX_eq_canonical (t : τ) (b : IB) :
    𝓔.ancillaX B hB t b = hgpCanonicalX (𝓔.isInfoSet_rootSet hA) hB (𝓔.rootIdx t, b) :=
  rfl

omit [Fintype rA] [Fintype rB] [DecidableEq rA] [DecidableEq rB] [DecidableEq τ] in
/-- The ancilla `Z`-logical `Z̄'_{t,b}` is the canonical `Z`-logical of `hgp A' B` for the root
information set. -/
theorem ancillaZ_eq_canonical (t : τ) (b : IB) :
    𝓔.ancillaZ hA t b = hgpCanonicalZ (𝓔.isInfoSet_rootSet hA) hB (𝓔.rootIdx t, b) := by
  rw [ancillaZ, hgpCanonicalZ, 𝓔.infoVec_rootIdx hA t]

include hB in
/-- **Completeness of the ancilla logical basis** (arXiv:2407.18490, proof of Theorem
`horizontal_PPMs_FT`, with the full-rank hypothesis of §III.D.1 on the source's vertical code,
here `B`): when `ker Bᵀ = 0` the `|τ| · |IB|` pairs `X̄'_{t,b}`, `Z̄'_{t,b}` are as many as the
logical qubits of the ancilla `hgp A' B`. They are independent and canonically paired
(`hgp_canonical_X_independent`, `ancillaX_dotProduct_ancillaZ`), so they are a full logical
basis. -/
theorem card_ancillaLogical_eq_numLogical
    (hBfull : Module.finrank F2 (LinearCode.ofCheck Bᵀ) = 0) :
    Fintype.card (τ × IB) = (CSSCode.hgp (𝓔.ancillaCheck A) B).toStabCode.numLogical := by
  rw [← card_canonical_eq_numLogical_hgp (𝓔.isInfoSet_rootSet hA) hB (Or.inr hBfull),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, 𝓔.card_rootSet]

/-- The logical count of the ancilla code with no rank hypothesis:
`k(hgp A' B) = |τ| · dim ker B + dim ker A'ᵀ · dim ker Bᵀ`. -/
theorem numLogical_ancilla :
    (CSSCode.hgp (𝓔.ancillaCheck A) B).toStabCode.numLogical =
      Fintype.card τ * Module.finrank F2 (LinearCode.ofCheck B) +
        Module.finrank F2 (LinearCode.ofCheck (𝓔.ancillaCheck A)ᵀ) *
          Module.finrank F2 (LinearCode.ofCheck Bᵀ) := by
  rw [CSSCode.numLogical_hgp, 𝓔.finrank_ofCheck_ancillaCheck hA]

end HorizontalHyperedges

/-! ### Readout of the horizontal gadget and grid Pauli product measurements -/

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ) {A : Matrix rA nA F2}
  (hA : (LinearCode.ofCheck A).IsInfoSet IA) (B : Matrix rB nB F2) {IB : Finset nB}
  (hB : (LinearCode.ofCheck B).IsInfoSet IB)

omit [DecidableEq τ] in
/-- The data `Z̄_{a,b}` are unchanged by the homomorphic CNOT (arXiv:2407.18490, proof of Theorem
`horizontal_PPMs_FT`). -/
theorem homCNOT_canonicalZ (q : IA × IB) :
    PauliAut.homCNOT 𝓔.ppmMap (ofZ (Sum.elim (hgpCanonicalZ hA hB q) 0)) =
      ofZ (Sum.elim (hgpCanonicalZ hA hB q) 0) :=
  CSSCode.homCNOT_ofZ_inl _ _

/-- The row product `∏_{a ∈ E t} Z̄_{a,b}` measured by the horizontal gadget. -/
noncomputable def rowProductZ (t : τ) (b : IB) : (nA × nB) ⊕ (rA × rB) → F2 :=
  ∑ a : IA, if a.val ∈ 𝓔.E t then hgpCanonicalZ hA hB (a, b) else 0

omit [DecidableEq τ] in
theorem ppmMap_mulVec_ancillaZ_eq (t : τ) (b : IB) :
    𝓔.ppmMap *ᵥ 𝓔.ancillaZ hA t b = 𝓔.rowProductZ hA B hB t b :=
  (𝓔.ppmMap_mulVec_ancillaZ hA t b).trans (𝓔.sum_canonicalZ hA B hB t b).symm

omit [DecidableEq τ] in
/-- **Steane readout of the horizontal gadget** (arXiv:2407.18490, Alg. *Horizontal PPMs*, step
4, and eq. (logical_action_Z)): if the ancilla state is stabilized by `Z̄'_{t,b}` (it is prepared
in `|0̄⟩`), measuring `Z̄'_{t,b}` on the ancilla after the homomorphic CNOT gives the classes of
measuring `∏_{a ∈ E t} Z̄_{a,b}` on the data before it, followed by the CNOT. -/
theorem hat_measure_ancillaZ
    (S : StabCode (((nA × nB) ⊕ (rA × rB)) ⊕
      (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))))
    (t : τ) (b : IB) (hz : ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)) ∈ S)
    (h : ∃ M ∈ S, ¬ Commute M (ofZ (Sum.elim (𝓔.rowProductZ hA B hB t b) 0))) (o o' : F2) :
    ((S.mapAut (PauliAut.homCNOT 𝓔.ppmMap)).measure (ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)))
        (StabCode.isHermitian_ofZ _)
        (StabCode.exists_not_commute_homCNOT_ofZ_inr S _
          (𝓔.ppmMap_mulVec_ancillaZ_eq hA B hB t b) hz h) o).hat =
      ((S.measure (ofZ (Sum.elim (𝓔.rowProductZ hA B hB t b) 0)) (StabCode.isHermitian_ofZ _)
        h o').mapAut (PauliAut.homCNOT 𝓔.ppmMap)).hat :=
  StabCode.hat_measure_mapAut_homCNOT_ofZ_inr S _ (𝓔.ppmMap_mulVec_ancillaZ_eq hA B hB t b) hz h
    o o'

variable {σ : Type*} (F : σ → Finset nB)

/-- **Grid product** `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` (arXiv:2407.18490, Def. `def:GPPMs`, with
the column hyperedges `E t` and the row hyperedges `F s`, intersected with the information set
`IB`). -/
noncomputable def gridZ (t : τ) (s : σ) : (nA × nB) ⊕ (rA × rB) → F2 :=
  ∑ b : IB, if b.val ∈ F s then 𝓔.rowProductZ hA B hB t b else 0

/-- The ancilla operator `∑_{b ∈ F s} Z̄'_{t,b}`, measured in the last step of Alg.
`alg:HGP_grid_PPMs`. -/
noncomputable def gridAncillaZ (IB : Finset nB) (t : τ) (s : σ) :
    ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2 :=
  ∑ b : IB, if b.val ∈ F s then 𝓔.ancillaZ hA t b else 0

omit [DecidableEq τ] in
/-- The homomorphic CNOT carries the ancilla operator `∑_{b ∈ F s} Z̄'_{t,b}` to the grid
product. -/
theorem ppmMap_mulVec_gridAncillaZ (t : τ) (s : σ) :
    𝓔.ppmMap *ᵥ 𝓔.gridAncillaZ hA F IB t s = 𝓔.gridZ hA B hB F t s := by
  rw [gridAncillaZ, gridZ, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact 𝓔.ppmMap_mulVec_ancillaZ_eq hA B hB t b
  · exact Matrix.mulVec_zero _

omit [DecidableEq rA] [DecidableEq rB] [Fintype τ] [DecidableEq τ] in
/-- **The grid product is the logical product over the grid** `E t × F s`: it pairs with the
canonical `X̄_{a,b}` by the indicator of the grid. -/
theorem canonicalX_dotProduct_gridZ (t : τ) (s : σ) (q : IA × IB) :
    hgpCanonicalX hA hB q ⬝ᵥ 𝓔.gridZ hA B hB F t s =
      if q.1.val ∈ 𝓔.E t ∧ q.2.val ∈ F s then 1 else 0 := by
  simp only [gridZ, rowProductZ, dotProduct_sum, apply_ite (dotProduct _), dotProduct_zero,
    hgp_canonical_dotProduct]
  obtain ⟨a, b⟩ := q
  rw [Fintype.sum_eq_single b fun b' hb' => ?_, Fintype.sum_eq_single a fun a' ha' => ?_]
  · by_cases ha : a.val ∈ 𝓔.E t <;> by_cases hb : b.val ∈ F s <;> simp [ha, hb]
  · simp [Prod.ext_iff, Ne.symm ha']
  · split_ifs
    · exact Finset.sum_eq_zero fun a' _ => by simp [Prod.ext_iff, Ne.symm hb']
    · rfl

omit [DecidableEq τ] in
/-- **Logical action of a grid Pauli product measurement** (arXiv:2407.18490, Def. `def:GPPMs`
and Alg. `alg:HGP_grid_PPMs`, step 5): if the ancilla state is stabilized by
`∑_{b ∈ F s} Z̄'_{t,b}`, measuring this operator on the ancilla after the homomorphic CNOT gives
the classes of measuring the grid product `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` on the data before it,
followed by the CNOT.

**Scope restriction (mask step):** that the ancilla state is stabilized by
`∑_{b ∈ F s} Z̄'_{t,b}` is a hypothesis; in the source it is prepared by step 4 (the mask code
and the vertical `X`-PPMs), which is not formalized. See
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem hat_measure_gridAncillaZ
    (S : StabCode (((nA × nB) ⊕ (rA × rB)) ⊕
      (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))))
    (t : τ) (s : σ) (hz : ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) ∈ S)
    (h : ∃ M ∈ S, ¬ Commute M (ofZ (Sum.elim (𝓔.gridZ hA B hB F t s) 0))) (o o' : F2) :
    ((S.mapAut (PauliAut.homCNOT 𝓔.ppmMap)).measure
        (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s))) (StabCode.isHermitian_ofZ _)
        (StabCode.exists_not_commute_homCNOT_ofZ_inr S _
          (𝓔.ppmMap_mulVec_gridAncillaZ hA B hB F t s) hz h) o).hat =
      ((S.measure (ofZ (Sum.elim (𝓔.gridZ hA B hB F t s) 0)) (StabCode.isHermitian_ofZ _)
        h o').mapAut (PauliAut.homCNOT 𝓔.ppmMap)).hat :=
  StabCode.hat_measure_mapAut_homCNOT_ofZ_inr S _ (𝓔.ppmMap_mulVec_gridAncillaZ hA B hB F t s)
    hz h o o'

end HorizontalHyperedges
