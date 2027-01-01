/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Run
import FTQCLean.FT.Hamiltonian.Coherent.General157Family

/-!
# Decoders that rename and split the registers

Gottesman, Section 15.8.3, Lemma 15.7, asks for one decoder that maps the fault runs of a
simulation to fault runs of the simulated circuit, with the rest of the simulation as junk. This
file gives the decoders of the simulations in which every location of a circuit becomes a block of
locations on the same systems, perhaps with further ancillas: wait locations, the routing of a
`CNOT` through a path of ancillas, another order of the locations. Such a decoder copies the
decoded record, and splits the register into the systems of the circuit and the ancillas.

An operator `N` on `X × Z` has the blocks `N_{z z'}` on `X`. The operators all of whose blocks lie
in a space `S` of operators on `X` form the space `slicesM E S`; it is multiplicative in `S`, and
an operator in it maps a product vector to a vector whose slices are images under `S`.

## Main definitions

* `QHam.embDec`: the isometry of an injective map of basis states.
* `Kit.splitEmb`: the register split along an embedding.
* `Kit.slicesM`: the operators on `X × Z` with all blocks in a given space.

## Main statements

* `QHam.isSpanDecoder_embDec`: the isometry of an injective map is a decoder.
* `Kit.LocData.ops_flatMap_le`: the runs through a list of blocks, block by block.
* `Kit.ACircuit.exists_isSpanDecoder_of_slice`, `Kit.ACircuit.exists_isSpanDecoder_of_ops_le`:
  decoders from a comparison of the slices of the states, and from a comparison of the runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63).
-/

open Finset Matrix

namespace QHam

section Embedding

variable {X Y J Rc L L₁ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J]

/-- **The isometry of an injective map of basis states.** -/
noncomputable def embDec (φ : X ↪ Y × J) : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ φ

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J] in
theorem embDec_apply (φ : X ↪ Y × J) (ξ : X → ℂ) (x : X) : embDec φ ξ (φ x) = ξ x :=
  φ.injective.extend_apply ξ 0 x

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J] in
theorem embDec_apply_of_ne (φ : X ↪ Y × J) (ξ : X → ℂ) {q : Y × J} (h : ∀ x, φ x ≠ q) :
    embDec φ ξ q = 0 :=
  Function.extend_apply' ξ (0 : Y × J → ℂ) q fun ⟨x, hx⟩ => h x hx

omit [DecidableEq Y] [DecidableEq J] in
/-- **The isometry of an injective map of basis states is a decoder** (Lemma 15.7, eqs. (15.62),
(15.63)) if it respects the readouts and the slices of the images of the fault runs on `Φ` are
fault runs on `bad Φ`. -/
theorem isSpanDecoder_embDec {S : Finset L → Submodule ℂ (X → ℂ)}
    {S₁ : Finset L₁ → Submodule ℂ (Y → ℂ)} {bad : Finset L → Finset L₁} {f : X → Rc} {g : Y → Rc}
    (φ : X ↪ Y × J) (hr : ∀ x, g (φ x).1 = f x)
    (hm : ∀ Φ, ∀ ξ ∈ S Φ, ∀ j, (fun y => embDec φ ξ (y, j)) ∈ S₁ (bad Φ)) :
    IsSpanDecoder S S₁ bad f g J (embDec φ) where
  isRec := by
    classical
    refine ⟨fun ξ ξ' => (Fintype.sum_of_injective φ φ.injective _ _ (fun q hq => ?_)
      fun x => ?_).symm, fun p q h => ?_⟩
    · rw [embDec_apply_of_ne φ ξ' fun x hx => hq ⟨x, hx⟩, mul_zero]
    · rw [embDec_apply, embDec_apply]
    · by_cases hq : ∃ x, φ x = q
      · obtain ⟨x, rfl⟩ := hq
        rw [embDec_apply, Pi.single_apply] at h
        have hx : x = p := by_contra fun hx => h (ite_eq_right hx)
        rw [hr, hx]
      · exact absurd (embDec_apply_of_ne φ _ fun x hx => hq ⟨x, hx⟩) h
  mem Φ ξ hξ j := hm Φ ξ hξ j

end Embedding

end QHam

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

/-! ### The register split along an embedding -/

section Split

variable {V V' X : Type} [Fintype V] [DecidableEq V']

/-- **The register `V'` split along an embedding `ι : V → V'`**: a configuration of `V'` is one of
`V`, read along `ι`, and one of the systems outside the image. -/
noncomputable def splitEmb (ι : V ↪ V') :
    (V' → X) ≃ (V → X) × ({b // b ∉ univ.map ι} → X) :=
  Equiv.ofBijective (fun σ => (σ ∘ ι, fun b => σ b.val)) <| by
    refine ⟨fun σ τ h => funext fun b => ?_, fun p => ?_⟩
    · by_cases hb : b ∈ univ.map ι
      · obtain ⟨v, -, rfl⟩ := mem_map.1 hb
        exact congrFun (congrArg Prod.fst h) v
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
    · classical
      refine ⟨fun b => if hb : b ∈ univ.map ι then p.1 (mem_map.1 hb).choose else p.2 ⟨b, hb⟩,
        Prod.ext (funext fun v => ?_) (funext fun b => dite_eq_right b.property)⟩
      have hv : ι v ∈ univ.map ι := mem_map_of_mem ι (mem_univ v)
      refine (dite_eq_left hv).trans (congrArg p.1 ?_)
      exact ι.injective (mem_map.1 hv).choose_spec.2

theorem splitEmb_fst (ι : V ↪ V') (σ : V' → X) : (splitEmb ι σ).1 = σ ∘ ι := rfl

theorem splitEmb_symm_comp (ι : V ↪ V') (p : (V → X) × ({b // b ∉ univ.map ι} → X)) :
    (splitEmb ι).symm p ∘ ι = p.1 :=
  congrArg Prod.fst ((splitEmb ι).apply_symm_apply p)

theorem splitEmb_symm_apply (ι : V ↪ V') (p : (V → X) × ({b // b ∉ univ.map ι} → X)) (v : V) :
    (splitEmb ι).symm p (ι v) = p.1 v :=
  congrFun (splitEmb_symm_comp ι p) v

theorem splitEmb_symm_of_notMem (ι : V ↪ V') (p : (V → X) × ({b // b ∉ univ.map ι} → X)) {b : V'}
    (hb : b ∉ univ.map ι) : (splitEmb ι).symm p b = p.2 ⟨b, hb⟩ :=
  congrFun (congrArg Prod.snd ((splitEmb ι).apply_symm_apply p)) ⟨b, hb⟩

end Split

/-! ### Operators with all blocks in a space -/

section Slices

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X] [Finite Z]
  (E : P ≃ X × Z)

/-- **The operators on `X × Z` all of whose blocks on `X` lie in `S`.** -/
def slicesM (S : Submodule ℂ (Matrix X X ℂ)) : Submodule ℂ (Matrix P P ℂ) where
  carrier := {N | ∀ z z', (Matrix.of fun x x' => N (E.symm (x, z)) (E.symm (x', z'))) ∈ S}
  add_mem' h h' z z' := S.add_mem (h z z') (h' z z')
  zero_mem' _ _ := S.zero_mem
  smul_mem' c _ h z z' := S.smul_mem c (h z z')

omit [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X] [Finite Z] in
theorem mem_slicesM {S : Submodule ℂ (Matrix X X ℂ)} {N : Matrix P P ℂ} :
    N ∈ slicesM E S ↔
      ∀ z z', (Matrix.of fun x x' => N (E.symm (x, z)) (E.symm (x', z'))) ∈ S :=
  Iff.rfl

omit [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X] [Finite Z] in
theorem slicesM_mono {S S' : Submodule ℂ (Matrix X X ℂ)} (h : S ≤ S') :
    slicesM E S ≤ slicesM E S' :=
  fun _ hN z z' => h (hN z z')

/-- **The blocks of a product** are sums of products of blocks. -/
theorem slicesM_mul_le (S S' : Submodule ℂ (Matrix X X ℂ)) :
    slicesM E S * slicesM E S' ≤ slicesM E (S * S') := by
  obtain ⟨_⟩ := nonempty_fintype Z
  refine Submodule.mul_le.2 fun N hN N' hN' z z' => ?_
  have h : (Matrix.of fun x x' => (N * N') (E.symm (x, z)) (E.symm (x', z'))) =
      ∑ z'', (Matrix.of fun x x' => N (E.symm (x, z)) (E.symm (x', z''))) *
        Matrix.of fun x x' => N' (E.symm (x, z'')) (E.symm (x', z')) := by
    ext x x'
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rw [h]
  exact Submodule.sum_mem _ fun z'' _ => Submodule.mul_mem_mul (hN z z'') (hN' z'' z')

omit [Finite Z] in
/-- The blocks of the identity. -/
theorem one_le_slicesM : 1 ≤ slicesM E (1 : Submodule ℂ (Matrix X X ℂ)) := by
  classical
  refine Submodule.one_le.2 fun z z' => ?_
  by_cases h : z = z'
  · subst h
    convert Submodule.one_le.1 (le_refl (1 : Submodule ℂ (Matrix X X ℂ))) using 1
    ext x x'
    simp [Matrix.one_apply]
  · convert Submodule.zero_mem (1 : Submodule ℂ (Matrix X X ℂ)) using 1
    ext x x'
    simp [h]

omit [DecidableEq P] [DecidableEq X] in
/-- **The slices of the image of a product vector** under an operator with all blocks in `S` are
images of the vector of `X` under operators in `S`. -/
theorem mulVec_slice_mem {S : Submodule ℂ (Matrix X X ℂ)} {N : Matrix P P ℂ}
    (hN : N ∈ slicesM E S) {Ψ : P → ℂ} {ψ : X → ℂ} {c : Z → ℂ}
    (hΨ : ∀ x z, Ψ (E.symm (x, z)) = c z * ψ x) (z : Z) :
    (fun x => (N *ᵥ Ψ) (E.symm (x, z))) ∈
      S.map ((Matrix.mulVecBilin ℂ ℂ).flip ψ : Matrix X X ℂ →ₗ[ℂ] X → ℂ) := by
  obtain ⟨_⟩ := nonempty_fintype Z
  refine ⟨∑ z', c z' • Matrix.of fun x x' => N (E.symm (x, z)) (E.symm (x', z')),
    Submodule.sum_mem _ fun z' _ => S.smul_mem _ (hN z z'), ?_⟩
  change (∑ z', c z' • Matrix.of fun x x' => N (E.symm (x, z)) (E.symm (x', z'))) *ᵥ ψ = _
  rw [Matrix.sum_mulVec]
  funext x
  rw [Finset.sum_apply]
  have h1 : (N *ᵥ Ψ) (E.symm (x, z)) =
      ∑ z', ∑ x', N (E.symm (x, z)) (E.symm (x', z')) * (c z' * ψ x') := by
    rw [Matrix.mulVec, dotProduct, ← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun z' _ => sum_congr rfl fun x' _ => by rw [hΨ]
  rw [h1]
  refine sum_congr rfl fun z' _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun x' _ => by rw [Matrix.of_apply]; ring

end Slices

/-! ### Placed operators and operators on few systems -/

section SplitSlices

variable {V V' X : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype X]
  [DecidableEq X]

omit [DecidableEq V] [Fintype X] in
/-- The blocks of a placed operator are the operator, on the diagonal, and `0`. -/
theorem lift_splitEmb_symm (ι : V ↪ V') (N : Matrix (V → X) (V → X) ℂ) (x x' : V → X)
    (z z' : {b // b ∉ univ.map ι} → X) :
    lift ι N ((splitEmb ι).symm (x, z)) ((splitEmb ι).symm (x', z')) =
      if z = z' then N x x' else 0 := by
  rw [lift_apply, splitEmb_symm_comp, splitEmb_symm_comp]
  refine if_congr ⟨fun h => funext fun b => ?_, fun h b hb => ?_⟩ rfl rfl
  · have h1 := h b.val fun a ha => b.property (ha ▸ mem_map_of_mem ι (mem_univ a))
    rwa [splitEmb_symm_of_notMem ι _ b.property, splitEmb_symm_of_notMem ι _ b.property] at h1
  · have hb' : b ∉ univ.map ι := fun hm => by
      obtain ⟨v, -, hv⟩ := mem_map.1 hm
      exact hb v hv
    rw [splitEmb_symm_of_notMem ι _ hb', splitEmb_symm_of_notMem ι _ hb', h]

/-- **The placed operators of a space have all their blocks in it.** -/
theorem map_liftA_le_slicesM (ι : V ↪ V') (S : Submodule ℂ (Matrix (V → X) (V → X) ℂ)) :
    S.map (liftA ι).toLinearMap ≤ slicesM (splitEmb ι) S := by
  rintro _ ⟨N, hN, rfl⟩ z z'
  change (Matrix.of fun x x' =>
    lift ι N ((splitEmb ι).symm (x, z)) ((splitEmb ι).symm (x', z'))) ∈ S
  by_cases h : z = z'
  · have h1 : (Matrix.of fun x x' =>
        lift ι N ((splitEmb ι).symm (x, z)) ((splitEmb ι).symm (x', z'))) = N :=
      Matrix.ext fun x x' => (lift_splitEmb_symm ι N x x' z z').trans (ite_eq_left h)
    rw [h1]
    exact hN
  · have h1 : (Matrix.of fun x x' =>
        lift ι N ((splitEmb ι).symm (x, z)) ((splitEmb ι).symm (x', z'))) = 0 :=
      Matrix.ext fun x x' => (lift_splitEmb_symm ι N x x' z z').trans (ite_eq_right h)
    rw [h1]
    exact S.zero_mem

omit [DecidableEq V] [DecidableEq X] [Fintype X] [Fintype V'] in
/-- **The blocks of an operator on the systems `T`** act on the systems of `V` in `T`. -/
theorem isSupportedOn_block (ι : V ↪ V') {N : Matrix (V' → X) (V' → X) ℂ} {T : Finset V'}
    (hN : Matrix.IsSupportedOn (X := fun _ : V' => X) N T) {S : Finset V}
    (hT : ∀ v, ι v ∈ T → v ∈ S) (z z' : {b // b ∉ univ.map ι} → X) :
    Matrix.IsSupportedOn (X := fun _ : V => X)
      (Matrix.of fun x x' => N ((splitEmb ι).symm (x, z)) ((splitEmb ι).symm (x', z'))) S := by
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · refine hN.1 _ _ ⟨ι v, fun h => hv (hT v h), ?_⟩
    rw [splitEmb_symm_apply, splitEmb_symm_apply]
    exact hne
  · have hc : ∀ (w w' : V → X) (u : {b // b ∉ univ.map ι} → X), (∀ v ∈ S, w v = w' v) →
        ∀ b ∈ T, (splitEmb ι).symm (w, u) b = (splitEmb ι).symm (w', u) b := by
      intro w w' u hw b hb
      by_cases hm : b ∈ univ.map ι
      · obtain ⟨v, -, rfl⟩ := mem_map.1 hm
        rw [splitEmb_symm_apply, splitEmb_symm_apply]
        exact hw v (hT v hb)
      · rw [splitEmb_symm_of_notMem ι _ hm, splitEmb_symm_of_notMem ι _ hm]
    refine hN.apply_eq (hc _ _ z h1) (hc _ _ z' h2) fun b _ => ?_
    by_cases hm : b ∈ univ.map ι
    · obtain ⟨v, -, rfl⟩ := mem_map.1 hm
      rw [splitEmb_symm_apply, splitEmb_symm_apply, splitEmb_symm_apply, splitEmb_symm_apply]
      by_cases hv : v ∈ S
      · exact iff_of_eq (congrArg₂ (· = ·) (h1 v hv) (h2 v hv))
      · exact iff_of_true (h3 v hv) (h4 v hv)
    · rw [splitEmb_symm_of_notMem ι _ hm, splitEmb_symm_of_notMem ι _ hm,
        splitEmb_symm_of_notMem ι _ hm, splitEmb_symm_of_notMem ι _ hm]

/-- An operator that acts on no system is a multiple of the identity. -/
theorem mem_one_of_isSupportedOn_empty {N : Matrix (V → X) (V → X) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : V => X) N ∅) :
    N ∈ (1 : Submodule ℂ (Matrix (V → X) (V → X) ℂ)) := by
  rcases isEmpty_or_nonempty (V → X) with h | ⟨⟨x₀⟩⟩
  · convert Submodule.zero_mem _ using 1
    ext x
    exact h.elim x
  · refine Submodule.mem_one.2 ⟨N x₀ x₀, ?_⟩
    ext x y
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · subst h
      exact hN.2 _ _ _ _ (fun v hv => absurd hv (notMem_empty v))
        (fun v hv => absurd hv (notMem_empty v)) (fun _ _ => rfl) fun _ _ => rfl
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
      exact (hN.1 x y ⟨v, notMem_empty v, hv⟩).symm

omit [Fintype V'] in
/-- An operator on systems outside the image of `ι` has blocks that are multiples of the
identity. -/
theorem mem_slicesM_one_of_isSupportedOn (ι : V ↪ V') {N : Matrix (V' → X) (V' → X) ℂ}
    {T : Finset V'} (hN : Matrix.IsSupportedOn (X := fun _ : V' => X) N T)
    (hT : ∀ v, ι v ∉ T) :
    N ∈ slicesM (splitEmb ι) (1 : Submodule ℂ (Matrix (V → X) (V → X) ℂ)) :=
  fun z z' => mem_one_of_isSupportedOn_empty
    (isSupportedOn_block ι hN (fun v hv => absurd hv (hT v)) z z')

end SplitSlices

/-! ### Runs through a list of blocks -/

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

namespace LocData

variable {V₁ V₂ Mm₁ Mm₂ I₁ I₂ Z κ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  [DecidableEq V₂] [Finite Z] {D₁ : LocData A V₁ Mm₁ I₁} {D₂ : LocData A V₂ Mm₂ I₂}

omit [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Finite Z] in
/-- **The memory after a list of blocks**, compared block by block. -/
theorem memL_flatMap (π : Mm₁ → Mm₂) {v₁ : ∀ i, A.Ov (D₁.sh i)} {v₂ : ∀ i, A.Ov (D₂.sh i)}
    {f : κ → List I₁} {g : κ → List I₂} : ∀ {ks : List κ},
    (∀ k ∈ ks, ∀ m, π (D₁.memL v₁ (f k) m) = D₂.memL v₂ (g k) (π m)) →
      ∀ m, π (D₁.memL v₁ (ks.flatMap f) m) = D₂.memL v₂ (ks.flatMap g) (π m)
  | [], _, _ => rfl
  | k :: ks, h, m => by
    rw [List.flatMap_cons, List.flatMap_cons, memL_append, memL_append,
      memL_flatMap π (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')), h k List.mem_cons_self]

/-- **The runs through a list of blocks**, compared block by block: if the operators of every block
`f k` have all their blocks among the operators of `g k`, so do those of the whole list. -/
theorem ops_flatMap_le (E : (V₁ → Lb) ≃ (V₂ → Lb) × Z) (π : Mm₁ → Mm₂) {F₁ : I₁ → Prop}
    {F₂ : I₂ → Prop} {v₁ : ∀ i, A.Ov (D₁.sh i)} {v₂ : ∀ i, A.Ov (D₂.sh i)} {f : κ → List I₁}
    {g : κ → List I₂} : ∀ {ks : List κ},
    (∀ k ∈ ks, ∀ m, π (D₁.memL v₁ (f k) m) = D₂.memL v₂ (g k) (π m)) →
    (∀ k ∈ ks, ∀ m, D₁.ops F₁ v₁ (f k) m ≤ slicesM E (D₂.ops F₂ v₂ (g k) (π m))) →
      ∀ m, D₁.ops F₁ v₁ (ks.flatMap f) m ≤ slicesM E (D₂.ops F₂ v₂ (ks.flatMap g) (π m))
  | [], _, _, _ => one_le_slicesM E
  | k :: ks, h, ho, m => by
    rw [List.flatMap_cons, List.flatMap_cons, ops_append, ops_append, ← h k List.mem_cons_self]
    exact (mul_le_mul'
      (ops_flatMap_le E π (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
        (fun k' hk' => ho k' (List.mem_cons_of_mem _ hk')) _) (ho k List.mem_cons_self m)).trans
      (slicesM_mul_le E _ _)

end LocData

/-! ### The decoder -/

namespace ACircuit

variable {n₁ n₂ : ℕ} {B₁ B₂ M₁ M₂ Out Z : Type} [Fintype B₁] [DecidableEq B₁] [Fintype B₂]
  [DecidableEq B₂] [Fintype Z] (C₁ : ACircuit A n₁ B₁ M₁ Out) (C₂ : ACircuit A n₂ B₂ M₂ Out)

/-- **The isometry that writes the decoded record beside the record and splits the register** (Lemma
15.7, eqs. (15.62), (15.63)). Let the register of `C₁` be that of `C₂` with further systems `Z`, and
let `ρ` read a record of `C₂` off a record of `C₁` such that the readouts agree. Then this isometry
is a decoder for all families of spaces of states such that, for every record of `C₁` and every
configuration of the further systems, the slice of a state is a state with the decoded record. -/
theorem exists_isSpanDecoder_of_slice (E : (B₁ → Lb) ≃ (B₂ → Lb) × Z) (ρ : C₁.Rec → C₂.Rec)
    (bad : Finset (Fin (n₁ + 2)) → Finset (Fin (n₂ + 2)))
    (hread : ∀ o σ, C₂.readR (ρ o, (E σ).1) = C₁.readR (o, σ)) :
    ∃ Dec : (C₁.Rec × (B₁ → Lb) → ℂ) →ₗ[ℂ] ((C₂.Rec × (B₂ → Lb)) × (C₁.Rec × Z) → ℂ),
      ∀ {S₁ : Finset (Fin (n₁ + 2)) → Submodule ℂ (C₁.Rec × (B₁ → Lb) → ℂ)}
        {S₂ : Finset (Fin (n₂ + 2)) → Submodule ℂ (C₂.Rec × (B₂ → Lb) → ℂ)},
        (∀ Φ, ∀ ξ ∈ S₁ Φ, ∀ o z, (fun y : C₂.Rec × (B₂ → Lb) =>
          if y.1 = ρ o then ξ (o, E.symm (y.2, z)) else 0) ∈ S₂ (bad Φ)) →
        IsSpanDecoder S₁ S₂ bad C₁.readR C₂.readR (C₁.Rec × Z) Dec := by
  classical
  let φ : C₁.Rec × (B₁ → Lb) ↪ (C₂.Rec × (B₂ → Lb)) × (C₁.Rec × Z) :=
    ⟨fun x => ((ρ x.1, (E x.2).1), (x.1, (E x.2).2)), fun x y h => by
      have h1 : x.1 = y.1 := congrArg (fun q => q.2.1) h
      have h2 : E x.2 = E y.2 := Prod.ext (congrArg (fun q => q.1.2) h)
        (congrArg (fun q => q.2.2) h)
      exact Prod.ext h1 (E.injective h2)⟩
  refine ⟨embDec φ, fun h => isSpanDecoder_embDec φ (fun x => hread x.1 x.2) fun Φ ξ hξ j => ?_⟩
  obtain ⟨o, z⟩ := j
  convert h Φ ξ hξ o z using 1
  funext ⟨o₂, q⟩
  by_cases ho : o₂ = ρ o
  · subst ho
    have h1 : φ (o, E.symm (q, z)) = ((ρ o, q), (o, z)) := by
      change ((ρ o, (E (E.symm (q, z))).1), (o, (E (E.symm (q, z))).2)) = _
      rw [E.apply_symm_apply]
    rw [← h1, embDec_apply]
    exact (ite_eq_left rfl).symm
  · refine (embDec_apply_of_ne φ ξ fun x hx => ho ?_).trans (ite_eq_right ho).symm
    have h1 : ρ x.1 = o₂ := congrArg (fun q => q.1.1) hx
    have h2 : x.1 = o := congrArg (fun q => q.2.1) hx
    rw [← h1, h2]

/-- **A decoder from a comparison of the runs** (Lemma 15.7, eqs. (15.62), (15.63)). Let the
register of `C₁` be that of `C₂` with further systems `Z`, let `ρ` read a record of `C₂` off a
record of `C₁` and `π` the memory of `C₂` off that of `C₁`, and let the operators of the runs of
`C₁` on `Φ` have all their blocks among the operators of the runs of `C₂` on `bad Φ`. Then the
isometry that writes the decoded record beside the record and splits the register maps the fault
runs of `C₁` on `Φ` to fault runs of `C₂` on `bad Φ`, and respects the readouts. -/
theorem exists_isSpanDecoder_of_ops_le (E : (B₁ → Lb) ≃ (B₂ → Lb) × Z) (π : M₁ → M₂)
    (ρ : C₁.Rec → C₂.Rec) (bad : Finset (Fin (n₁ + 2)) → Finset (Fin (n₂ + 2)))
    (hmem : ∀ o, π (C₁.prog.data.memL (C₁.visR o) (List.finRange (n₁ + 2)) C₁.m0) =
      C₂.prog.data.memL (C₂.visR (ρ o)) (List.finRange (n₂ + 2)) C₂.m0)
    (hops : ∀ Φ o, C₁.prog.data.ops (· ∈ Φ) (C₁.visR o) (List.finRange (n₁ + 2)) C₁.m0 ≤
      slicesM E (C₂.prog.data.ops (· ∈ bad Φ) (C₂.visR (ρ o)) (List.finRange (n₂ + 2)) C₂.m0))
    (hin : ∃ c : Z → ℂ, ∀ x z, C₁.input (E.symm (x, z)) = c z * C₂.input x)
    (hread : ∀ m σ, C₂.read (π m) (A.rdL ∘ (E σ).1) = C₁.read m (A.rdL ∘ σ)) :
    ∃ Dec : (C₁.Rec × (B₁ → Lb) → ℂ) →ₗ[ℂ] ((C₂.Rec × (B₂ → Lb)) × (C₁.Rec × Z) → ℂ),
      IsSpanDecoder C₁.runSpan C₂.runSpan bad C₁.readR C₂.readR (C₁.Rec × Z) Dec := by
  classical
  obtain ⟨c, hc⟩ := hin
  obtain ⟨Dec, hDec⟩ := C₁.exists_isSpanDecoder_of_slice C₂ E ρ bad fun o σ => by
    change C₂.read (C₂.prog.data.memL (C₂.visR (ρ o)) _ C₂.m0) (A.rdL ∘ (E σ).1) = _
    rw [← hmem, hread]
    rfl
  refine ⟨Dec, hDec fun Φ ξ hξ o z o₂ => ?_⟩
  by_cases ho : o₂ = ρ o
  · subst ho
    simp only [ite_true]
    obtain ⟨N, hN, hNξ⟩ := hξ o
    have h3 : (fun q => ξ (o, E.symm (q, z))) = fun q => (N *ᵥ C₁.input) (E.symm (q, z)) :=
      funext fun q => (congrFun hNξ (E.symm (q, z))).symm
    rw [h3]
    exact mulVec_slice_mem E (hops Φ o hN) hc z
  · simp only [ho, ite_false]
    exact Submodule.zero_mem _

end ACircuit

end Kit

end HilbertMB
