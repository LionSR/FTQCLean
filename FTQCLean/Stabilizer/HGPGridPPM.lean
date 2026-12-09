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
the canonical `X̄_{a,b}` by the indicator of `E t × F s` (`gridZ_dotProduct_canonicalX`). Its
measurement is the last step of Alg. `alg:HGP_grid_PPMs` (`hat_measure_gridAncillaZ`).

**Scope restriction (mask step):** the GPPM readout takes as a hypothesis that the ancilla state
is stabilized by `∑_{b ∈ F s} Z̄'_{t,b}`, which is what step 4 of Alg. `alg:HGP_grid_PPMs` (the
vertical `X`-PPMs with the mask code) prepares. That preparation, the fault tolerance of the
gadget and the individual transversal measurement of every ancilla qubit are not formalized; see
`docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex`.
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
