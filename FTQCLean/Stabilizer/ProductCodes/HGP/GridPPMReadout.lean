/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GridPPM

/-!
# Joint transversal readout and the mask step of grid Pauli product measurements

Xu et al., arXiv:2407.18490, §IV.A (Def. `def:GPPMs`, Alg. `alg:HGP_grid_PPMs`, steps 1, 4 and 5)
and Fig. `fig:homomorphic_measurement`(c).

**Commuting measurements depend only on their span.** At the level of classes, measuring an
operator of class `p` on a stabilizer with classes `V` gives `StabCode.measureHat V p`. For a
list of pairwise orthogonal classes the successive measurements give
`W ⊔ (V ∩ W^⊥)`, `W` the span of the list (`StabCode.foldl_measureHat_eq`). In particular the
classes after measuring every ancilla qubit in the `Z` basis are the classes after measuring
every parity of the ancilla `Z` outcomes (`StabCode.foldl_measureHat_eq_of_span_eq`): transversal
single-qubit `Z` measurements are measurements of all the parities they determine, jointly.

**Joint Steane readout** (`StabCode.mem_foldl_measureHat_targetZ`). If `Z^z` on the target block
is a class of the state before a homomorphic CNOT of pattern `γ`, then after the CNOT and the
transversal `Z` measurement of the target block, `Z^{γ z}` on the control block is a class of the
state, for every such `z` at once.

**Mask step** (`HorizontalHyperedges.gridAncillaZ_mem_foldl_mask`). Step 4 of Alg.
`alg:HGP_grid_PPMs` measures, on the ancilla prepared in `|0̄⟩`, the products
`X̄'_{t,b} X̄'_{t,b'}` with `b, b'` in a common row hyperedge `F s`, and the single `X̄'_{t,b}`
with `b` in no row hyperedge. For pairwise disjoint row hyperedges these classes are orthogonal to
every `∑_{b ∈ F s} Z̄'_{t,b}`, so this operator stays a class of the ancilla state. This
discharges, at the level of classes, the hypothesis of `hat_measure_gridAncillaZ` that the
ancilla is stabilized by it. Combining with the joint readout, after steps 1, 4 and 5 every grid
product `∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` is a class of the final state
(`HorizontalHyperedges.gridZ_mem_readout`).

**Scope restriction (mask-code realization):** step 4 is modelled as the direct measurement of
the listed logical `X` classes of the ancilla. In the source these are measured with the mask
code and vertical homomorphic gadgets; that realization, its fault tolerance and the outcome
bookkeeping are not formalized. See `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Matrix Pauli

set_option linter.unusedSectionVars false

namespace StabCode

section Generic

variable {ι : Type*} [Fintype ι]

/-- The classes after measuring all operators of a commuting family with classes spanning `W`,
on a stabilizer with classes `V`: `W ⊔ (V ⊓ W^⊥)` (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c), the transversal readout). -/
def measureHatSub (V W : Submodule F2 (Symp ι F2)) : Submodule F2 (Symp ι F2) :=
  W ⊔ (V ⊓ Symp.dual W)

/-- The dual of a sum of subspaces is the intersection of the duals. -/
theorem dual_sup_eq (W W' : Submodule F2 (Symp ι F2)) :
    Symp.dual (W ⊔ W') = Symp.dual W ⊓ Symp.dual W' := by
  ext v
  simp only [Submodule.mem_inf, Symp.mem_dual]
  constructor
  · intro h
    exact ⟨fun w hw => h w (Submodule.mem_sup_left hw),
      fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, LinearMap.add_apply, h1 a ha, h2 b hb, add_zero]

/-- Everything is orthogonal to the zero subspace. -/
theorem dual_bot_eq : Symp.dual (⊥ : Submodule F2 (Symp ι F2)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Symp.mem_dual.2 fun w hw => by
    rw [(Submodule.mem_bot _).1 hw, map_zero, LinearMap.zero_apply]

/-- A vector is orthogonal to the span of a set iff it is orthogonal to each element. -/
theorem mem_dual_span {s : Set (Symp ι F2)} {u : Symp ι F2} :
    u ∈ Symp.dual (Submodule.span F2 s) ↔ ∀ x ∈ s, Symp.form x u = 0 := by
  refine ⟨fun h x hx => Symp.mem_dual.1 h x (Submodule.subset_span hx), fun h => ?_⟩
  have hle : Submodule.span F2 s ≤ LinearMap.ker (Symp.form.flip u) :=
    Submodule.span_le.2 fun x hx => LinearMap.mem_ker.2 (h x hx)
  exact Symp.mem_dual.2 fun w hw => LinearMap.mem_ker.1 (hle hw)

/-- Measuring nothing does not change the classes. -/
@[simp] theorem measureHatSub_bot (V : Submodule F2 (Symp ι F2)) : measureHatSub V ⊥ = V := by
  simp [measureHatSub, dual_bot_eq]

/-- One measurement is the case of a line (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c)). -/
theorem measureHat_eq_measureHatSub (V : Submodule F2 (Symp ι F2)) (p : Symp ι F2) :
    measureHat V p = measureHatSub V (Submodule.span F2 {p}) := by
  rw [measureHat, measureHatSub, Set.insert_eq, Submodule.span_union]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨hv, hvp⟩
    refine ⟨hv, Symp.mem_dual.2 fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, LinearMap.smul_apply, Symp.form_comm, hvp, smul_zero]
  · rintro v ⟨hv, hvd⟩
    exact Submodule.subset_span ⟨hv, by
      rw [Symp.form_comm]; exact Symp.mem_dual.1 hvd p (Submodule.mem_span_singleton_self p)⟩

/-- Two successive families of commuting measurements, orthogonal to each other, are one
family (arXiv:2407.18490, Fig. `fig:homomorphic_measurement`(c)). -/
theorem measureHatSub_measureHatSub (V : Submodule F2 (Symp ι F2))
    {W W' : Submodule F2 (Symp ι F2)} (hW' : W' ≤ Symp.dual W) :
    measureHatSub (measureHatSub V W) W' = measureHatSub V (W ⊔ W') := by
  have hW : W ≤ Symp.dual W' := fun w hw => Symp.mem_dual.2 fun w' hw' => by
    rw [Symp.form_comm]; exact Symp.mem_dual.1 (hW' hw') w hw
  rw [measureHatSub, measureHatSub, measureHatSub, sup_inf_assoc_of_le _ hW, dual_sup_eq,
    ← inf_assoc, ← sup_assoc, sup_comm W' W]

/-- Successive measurements of a commuting list, after a commuting family spanning `W`. -/
theorem foldl_measureHat_measureHatSub (V : Submodule F2 (Symp ι F2)) (ps : List (Symp ι F2))
    (hps : ∀ p ∈ ps, ∀ q ∈ ps, Symp.form p q = 0) (W : Submodule F2 (Symp ι F2))
    (hW : ∀ p ∈ ps, p ∈ Symp.dual W) :
    ps.foldl measureHat (measureHatSub V W) =
      measureHatSub V (W ⊔ Submodule.span F2 {p | p ∈ ps}) := by
  induction ps generalizing W with
  | nil => simp
  | cons p ps ih =>
    have hp : Submodule.span F2 {p} ≤ Symp.dual W :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (hW p List.mem_cons_self)
    rw [List.foldl_cons, measureHat_eq_measureHatSub, measureHatSub_measureHatSub V hp,
      ih (fun a ha b hb => hps a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    · have hs : {q | q ∈ p :: ps} = insert p {q | q ∈ ps} := by ext; simp
      rw [hs, Submodule.span_insert, sup_assoc]
    · intro q hq
      rw [dual_sup_eq]
      refine ⟨hW q (List.mem_cons_of_mem _ hq), Symp.mem_dual.2 fun w hw => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, LinearMap.smul_apply,
        hps p List.mem_cons_self q (List.mem_cons_of_mem _ hq), smul_zero]

/-- **Commuting measurements depend only on their span** (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c)): for a list of pairwise orthogonal classes, the classes after
measuring them one after the other are `W ⊔ (V ⊓ W^⊥)`, `W` their span. -/
theorem foldl_measureHat_eq (V : Submodule F2 (Symp ι F2)) (ps : List (Symp ι F2))
    (hps : ∀ p ∈ ps, ∀ q ∈ ps, Symp.form p q = 0) :
    ps.foldl measureHat V = measureHatSub V (Submodule.span F2 {p | p ∈ ps}) := by
  have h := foldl_measureHat_measureHatSub V ps hps ⊥ fun p _ => by
    rw [dual_bot_eq]; exact Submodule.mem_top
  rwa [measureHatSub_bot, bot_sup_eq] at h

/-- **Single-qubit measurements versus parity measurements** (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c)): two commuting lists of measured classes with the same span
give the same classes, for any outcomes. Measuring every ancilla qubit in the `Z` basis is
measuring all the parities of the outcomes, jointly. -/
theorem foldl_measureHat_eq_of_span_eq (V : Submodule F2 (Symp ι F2)) {ps qs : List (Symp ι F2)}
    (hps : ∀ p ∈ ps, ∀ q ∈ ps, Symp.form p q = 0) (hqs : ∀ p ∈ qs, ∀ q ∈ qs, Symp.form p q = 0)
    (h : Submodule.span F2 {p | p ∈ ps} = Submodule.span F2 {p | p ∈ qs}) :
    ps.foldl measureHat V = qs.foldl measureHat V := by
  rw [foldl_measureHat_eq V ps hps, foldl_measureHat_eq V qs hqs, h]

/-- The measured classes are classes after the measurements. -/
theorem span_le_foldl_measureHat (V : Submodule F2 (Symp ι F2)) (ps : List (Symp ι F2))
    (hps : ∀ p ∈ ps, ∀ q ∈ ps, Symp.form p q = 0) :
    Submodule.span F2 {p | p ∈ ps} ≤ ps.foldl measureHat V := by
  rw [foldl_measureHat_eq V ps hps]; exact le_sup_left

/-- A class orthogonal to all measured classes survives the measurements. -/
theorem mem_foldl_measureHat_of_mem (V : Submodule F2 (Symp ι F2)) (ps : List (Symp ι F2))
    (hps : ∀ p ∈ ps, ∀ q ∈ ps, Symp.form p q = 0) {u : Symp ι F2} (hu : u ∈ V)
    (hpu : ∀ p ∈ ps, Symp.form p u = 0) : u ∈ ps.foldl measureHat V := by
  rw [foldl_measureHat_eq V ps hps]
  exact Submodule.mem_sup_right ⟨hu, mem_dual_span.2 hpu⟩

/-- Two `Z`-type classes are orthogonal. -/
theorem form_mk_zero_mk_zero (a b : ι → F2) : Symp.form (Symp.mk 0 a) (Symp.mk 0 b) = 0 := by
  simp [Symp.form_mk]

end Generic

section TwoBlocks

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The class of `Z^z` on the target block `ι'` of `ι ⊕ ι'`, as a linear map. -/
def zTarget : (ι' → F2) →ₗ[F2] Symp (ι ⊕ ι') F2 where
  toFun z := Symp.mk 0 (Sum.elim 0 z)
  map_add' a b := by funext p; rcases p with _ | _ | _ <;> simp
  map_smul' c a := by funext p; rcases p with _ | _ | _ <;> simp

omit [Fintype ι] [Fintype ι'] in
theorem zTarget_eq (z : ι' → F2) :
    (zTarget z : Symp (ι ⊕ ι') F2) = (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp := rfl

variable [DecidableEq ι']

/-- The classes of the single-qubit `Z` operators on the target block, measured transversally
in the Steane readout (arXiv:2407.18490, Fig. `fig:homomorphic_measurement`(c)). -/
noncomputable def targetZList (ι : Type*) (ι' : Type*) [Fintype ι'] [DecidableEq ι'] :
    List (Symp (ι ⊕ ι') F2) :=
  (Finset.univ : Finset ι').toList.map fun j => zTarget (Pi.single j 1)

theorem targetZList_isotropic :
    ∀ p ∈ targetZList ι ι', ∀ q ∈ targetZList ι ι', Symp.form p q = 0 := by
  intro p hp q hq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hq
  exact form_mk_zero_mk_zero _ _

omit [Fintype ι] in
/-- Every `Z^z` on the target block lies in the span of the single-qubit `Z`'s. -/
theorem zTarget_mem_span_targetZList (z : ι' → F2) :
    zTarget z ∈ Submodule.span F2 {p | p ∈ targetZList ι ι'} := by
  have hz : z = ∑ j, z j • Pi.single j (1 : F2) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hz, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))

variable [DecidableEq ι]

/-- **Joint Steane readout through a homomorphic CNOT** (arXiv:2407.18490, Fig.
`fig:homomorphic_measurement`(c)). If `Z^z` on the target block is a class of the state, then
after the homomorphic CNOT of pattern `γ` and the transversal `Z` measurement of every target
qubit, `Z^{γ z}` on the control block is a class of the state. This holds for all such `z` at
once, since the final classes do not depend on `z`. -/
theorem mem_foldl_measureHat_targetZ (γ : Matrix ι ι' F2) (V : Submodule F2 (Symp (ι ⊕ ι') F2))
    {z : ι' → F2} (hz : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')).toSymp ∈ V) :
    (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp ∈
      (targetZList ι ι').foldl measureHat
        (V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix)) := by
  have hcnot : (ofZ (Sum.elim (γ *ᵥ z) z) : Pauli (ι ⊕ ι')).toSymp ∈
      V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix) := by
    refine ⟨_, hz, ?_⟩
    rw [Matrix.mulVecLin_apply, ← PauliAut.toSymp_apply, CSSCode.homCNOT_ofZ_inr]
  have h1 := mem_foldl_measureHat_of_mem _ (targetZList ι ι') targetZList_isotropic hcnot
    fun p hp => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact form_mk_zero_mk_zero _ _
  have h2 := span_le_foldl_measureHat
    (V.map (Matrix.mulVecLin (PauliAut.homCNOT γ).symplecticMatrix)) _ targetZList_isotropic
    (zTarget_mem_span_targetZList (ι := ι) z)
  have heq : (ofZ (Sum.elim (γ *ᵥ z) 0) : Pauli (ι ⊕ ι')).toSymp =
      (ofZ (Sum.elim (γ *ᵥ z) z) : Pauli (ι ⊕ ι')).toSymp + zTarget z := by
    rw [zTarget_eq, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.mk_add,
      add_zero]
    congr 1
    funext p
    rcases p with _ | _ <;> simp [CharTwo.add_self_eq_zero]
  rw [heq]
  exact add_mem h1 h2

end TwoBlocks

end StabCode

/-! ### The mask step and the readout of grid Pauli product measurements -/

variable {rA nA rB nB τ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype τ]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq τ]

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ) {A : Matrix rA nA F2}
  (hA : (LinearCode.ofCheck A).IsInfoSet IA) (B : Matrix rB nB F2) {IB : Finset nB}
  (hB : (LinearCode.ofCheck B).IsInfoSet IB) {σ : Type*} (F : σ → Finset nB)

/-- The qubits of the data block `hgp A B` and of the ancilla block `hgp A' B`. -/
abbrev GridQubit (rA rB nB : Type*) : Type _ :=
  ((nA × nB) ⊕ (rA × rB)) ⊕ (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))

/-- Decidable equality on the qubits of the two blocks (instance search does not find it within
the default depth). -/
instance gridQubitDecidableEq : DecidableEq (𝓔.GridQubit rA rB nB) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The logical `X` classes of the ancilla measured in the mask step (arXiv:2407.18490, Alg.
`alg:HGP_grid_PPMs`, step 4): `X̄'_{t,b} X̄'_{t,b'}` for `b, b'` in a common row hyperedge, and
`X̄'_{t,b}` for `b` in no row hyperedge. -/
def IsMaskX (x : Symp (𝓔.GridQubit rA rB nB) F2) : Prop :=
  (∃ (t : τ) (b b' : IB) (s : σ), b.val ∈ F s ∧ b'.val ∈ F s ∧
      x = (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b + 𝓔.ancillaX B hB t b')) :
        Pauli (𝓔.GridQubit rA rB nB)).toSymp) ∨
    ∃ (t : τ) (b : IB), (∀ s, b.val ∉ F s) ∧
      x = (ofX (Sum.elim 0 (𝓔.ancillaX B hB t b)) : Pauli (𝓔.GridQubit rA rB nB)).toSymp

omit [DecidableEq rA] [DecidableEq rB] in
/-- `X̄'_{t,b}` pairs with `∑_{b'' ∈ F s} Z̄'_{t',b''}` by `[t = t'] [b ∈ F s]`. -/
theorem ancillaX_dotProduct_gridAncillaZ (t t' : τ) (b : IB) (s : σ) :
    𝓔.ancillaX B hB t b ⬝ᵥ 𝓔.gridAncillaZ hA F IB t' s =
      if t = t' ∧ b.val ∈ F s then 1 else 0 := by
  simp only [gridAncillaZ, dotProduct_sum, apply_ite (dotProduct _), dotProduct_zero,
    ancillaX_dotProduct_ancillaZ]
  rw [Fintype.sum_eq_single b fun b' hb' => by simp [Prod.ext_iff, Ne.symm hb']]
  by_cases h : t = t' <;> by_cases hb : b.val ∈ F s <;> simp [h, hb]

omit [DecidableEq rA] [DecidableEq rB] [DecidableEq τ] in
/-- The mask-step classes are orthogonal to every `∑_{b ∈ F s} Z̄'_{t,b}`, for pairwise disjoint
row hyperedges (arXiv:2407.18490, Alg. `alg:HGP_grid_PPMs`, step 4). -/
theorem form_isMaskX_gridAncillaZ (hF : ∀ s s', s ≠ s' → Disjoint (F s) (F s'))
    {x : Symp (𝓔.GridQubit rA rB nB) F2} (hx : 𝓔.IsMaskX B hB F x) (t' : τ) (s' : σ) :
    Symp.form x
      (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t' s')) : Pauli (𝓔.GridQubit rA rB nB)).toSymp =
        0 := by
  classical
  have key : ∀ a, Symp.form (ofX (Sum.elim 0 a) : Pauli (𝓔.GridQubit rA rB nB)).toSymp
      (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t' s')) : Pauli (𝓔.GridQubit rA rB nB)).toSymp =
      -(a ⬝ᵥ 𝓔.gridAncillaZ hA F IB t' s') := by
    intro a
    rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp [dotProduct, Fintype.sum_sum_type]
  rcases hx with ⟨t, b, b', s, hb, hb', rfl⟩ | ⟨t, b, hb, rfl⟩
  · rw [key, add_dotProduct, ancillaX_dotProduct_gridAncillaZ,
      ancillaX_dotProduct_gridAncillaZ]
    by_cases hs : s = s'
    · subst hs
      by_cases ht : t = t'
      · simp only [ht, hb, hb', and_self, ite_true, neg_eq_zero]
        exact CharTwo.add_self_eq_zero 1
      · simp [ht]
    · have h1 : b.val ∉ F s' := Finset.disjoint_left.1 (hF s s' hs) hb
      have h2 : b'.val ∉ F s' := Finset.disjoint_left.1 (hF s s' hs) hb'
      simp [h1, h2]
  · rw [key, ancillaX_dotProduct_gridAncillaZ]
    simp [hb s']

omit [DecidableEq rA] [DecidableEq rB] [DecidableEq τ] in
/-- **The mask step preserves the grid ancilla operator** (arXiv:2407.18490, Alg.
`alg:HGP_grid_PPMs`, steps 1 and 4). If every ancilla logical `Z̄'_{t,b}` is a class of the
state (the ancilla is prepared in `|0̄⟩`), then after measuring any list of mask-step classes,
`∑_{b ∈ F s} Z̄'_{t,b}` is a class of the state, for all `t` and `s`.

**Scope restriction (mask-code realization):** the mask step is modelled as the direct
measurement of the listed logical `X` classes; their realization with the mask code and vertical
homomorphic gadgets is not formalized. See `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem gridAncillaZ_mem_foldl_mask (hF : ∀ s s', s ≠ s' → Disjoint (F s) (F s'))
    (V : Submodule F2 (Symp (𝓔.GridQubit rA rB nB) F2))
    (h0 : ∀ t (b : IB),
      (ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)) : Pauli (𝓔.GridQubit rA rB nB)).toSymp ∈ V)
    (xs : List (Symp (𝓔.GridQubit rA rB nB) F2)) (hxs : ∀ x ∈ xs, 𝓔.IsMaskX B hB F x)
    (t : τ) (s : σ) :
    (ofZ (Sum.elim 0 (𝓔.gridAncillaZ hA F IB t s)) : Pauli (𝓔.GridQubit rA rB nB)).toSymp ∈
      xs.foldl StabCode.measureHat V := by
  classical
  have hX : ∀ x : Symp (𝓔.GridQubit rA rB nB) F2, 𝓔.IsMaskX B hB F x →
      ∃ a, x = Symp.mk a 0 := by
    rintro x (⟨t, b, b', s, -, -, rfl⟩ | ⟨t, b, -, rfl⟩) <;> exact ⟨_, rfl⟩
  refine StabCode.mem_foldl_measureHat_of_mem V xs (fun p hp q hq => ?_) ?_
    (fun p hp => 𝓔.form_isMaskX_gridAncillaZ hA B hB F hF (hxs p hp) t s)
  · obtain ⟨a, rfl⟩ := hX p (hxs p hp)
    obtain ⟨a', rfl⟩ := hX q (hxs q hq)
    simp [Symp.form_mk]
  · rw [← StabCode.zTarget_eq, gridAncillaZ, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    split_ifs
    · exact h0 t b
    · rw [map_zero]; exact zero_mem _

/-- **Readout of all grid Pauli product measurements** (arXiv:2407.18490, Def. `def:GPPMs` and
Alg. `alg:HGP_grid_PPMs`, steps 1, 4 and 5). Start from classes `V` containing every ancilla
logical `Z̄'_{t,b}`, measure a list of mask-step classes, apply the homomorphic CNOT `ppmMap` and
measure every ancilla qubit in the `Z` basis. Then every grid product
`∏_{(a,b) ∈ E t × F s} Z̄_{a,b}` is a class of the final state, for all `t` and `s` jointly.

**Scope restriction (mask-code realization):** as in `gridAncillaZ_mem_foldl_mask`; see
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem gridZ_mem_readout (hF : ∀ s s', s ≠ s' → Disjoint (F s) (F s'))
    (V : Submodule F2 (Symp (𝓔.GridQubit rA rB nB) F2))
    (h0 : ∀ t (b : IB),
      (ofZ (Sum.elim 0 (𝓔.ancillaZ hA t b)) : Pauli (𝓔.GridQubit rA rB nB)).toSymp ∈ V)
    (xs : List (Symp (𝓔.GridQubit rA rB nB) F2)) (hxs : ∀ x ∈ xs, 𝓔.IsMaskX B hB F x)
    (t : τ) (s : σ) :
    (ofZ (Sum.elim (𝓔.gridZ hA B hB F t s) 0) : Pauli (𝓔.GridQubit rA rB nB)).toSymp ∈
      (StabCode.targetZList ((nA × nB) ⊕ (rA × rB))
        (({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB))).foldl StabCode.measureHat
        ((xs.foldl StabCode.measureHat V).map
          (Matrix.mulVecLin (PauliAut.homCNOT 𝓔.ppmMap).symplecticMatrix)) := by
  rw [← 𝓔.ppmMap_mulVec_gridAncillaZ hA B hB F t s]
  exact StabCode.mem_foldl_measureHat_targetZ _ _
    (𝓔.gridAncillaZ_mem_foldl_mask hA B hB F hF V h0 xs hxs t s)

end HorizontalHyperedges
