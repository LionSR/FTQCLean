/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitCopy
/-!
# The gadgets inside the circuit compiled from a kit are the gadgets alone, placed

In a realization of the compiled circuit whose faulty locations act on the blocks of their
location and the environments of these, the Kraus operators of the locations of one gadget are
operators on the systems of the gadget and their environments, placed. They form a realization
of the gadget alone, with as many faulty locations, whose Kraus operators and outcomes along
the gadget are those of the compiled circuit.

## Main statements

* `Kit.place_mul`, `Kit.place_one`, `Kit.exists_place_of_isBlockLocal`: placement.
* `Kit.exists_alone_gad`, `Kit.exists_alone_ec`: the gadget of a location and the EC gadget of
  a link inside the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section LiftPlace

variable {α β X : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq X]

/-- An operator supported on the image of an embedding is a placed operator. -/
private theorem exists_lift_of_isSupportedOn (ι : α ↪ β) {Y : Matrix (β → X) (β → X) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : β => X) Y (univ.map ι)) : ∃ N, Y = lift ι N := by
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 h
  let e := Equiv.ofBijective _ (liftRestr_bijective (X := X) ι)
  refine ⟨K.submatrix e.symm e.symm, ?_⟩
  rw [lift_eq_placeOn]
  congr 1
  ext x y
  exact congrArg₂ K (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm

/-- **An operator whose placement acts on the image of `S` acts on `S`.** -/
private theorem isSupportedOn_of_lift [Nonempty (β → X)] (ι : α ↪ β)
    {N : Matrix (α → X) (α → X) ℂ} {S : Finset α}
    (h : Matrix.IsSupportedOn (X := fun _ : β => X) (lift ι N) (S.map ι)) :
    Matrix.IsSupportedOn (X := fun _ : α => X) N S := by
  obtain ⟨d⟩ := ‹Nonempty (β → X)›
  have he : ∀ x : α → X, Function.extend ι x d ∘ ι = x := fun x =>
    Function.extend_comp ι.injective x d
  have hN : ∀ x y : α → X, N x y = lift ι N (Function.extend ι x d) (Function.extend ι y d) := by
    intro x y
    rw [lift_apply, he, he, ite_eq_left]
    intro b hb
    have hr : ¬ ∃ a, ι a = b := by
      push Not
      exact hb
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · rw [hN]
    refine h.1 _ _ ⟨ι v, fun hm => hv ?_, ?_⟩
    · obtain ⟨a, ha, hav⟩ := mem_map.1 hm
      rwa [← ι.injective hav]
    · rwa [ι.injective.extend_apply, ι.injective.extend_apply]
  · rw [hN, hN]
    have hS : ∀ b ∈ S.map ι, ∃ a ∈ S, ι a = b := fun b hb => mem_map.1 hb
    refine h.2 _ _ _ _ (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)
    · obtain ⟨a, ha, rfl⟩ := hS b hb
      rw [ι.injective.extend_apply, ι.injective.extend_apply, h1 a ha]
    · obtain ⟨a, ha, rfl⟩ := hS b hb
      rw [ι.injective.extend_apply, ι.injective.extend_apply, h2 a ha]
    · by_cases hr : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hr
        rw [ι.injective.extend_apply, ι.injective.extend_apply,
          h3 a fun ha => hb (mem_map_of_mem ι ha)]
      · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
    · by_cases hr : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hr
        rw [ι.injective.extend_apply, ι.injective.extend_apply,
          h4 a fun ha => hb (mem_map_of_mem ι ha)]
      · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]

end LiftPlace

section Place

variable {V V' E : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E]
  [DecidableEq E]

/-- Placement is multiplicative. -/
theorem place_mul (ι : V ↪ V') (N N' : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) :
    place ι (N * N') = place ι N * place ι N' := by
  simp only [place, submatrix_mul_equiv, ← lift_mul]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- The identity placed is the identity. -/
theorem place_one (ι : V ↪ V') :
    place ι (1 : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) = 1 := by
  simp only [place, submatrix_one_equiv, lift_one]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- **A block-local operator is a placed operator.** -/
theorem exists_place_of_isBlockLocal (ι : V ↪ V')
    {X : Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ} {S : Finset V'}
    (h : IsBlockLocal X S) (hS : S ⊆ univ.map ι) : ∃ N, X = place ι N := by
  obtain ⟨N, hN⟩ := exists_lift_of_isSupportedOn ι (Matrix.IsSupportedOn.mono h hS)
  refine ⟨N.submatrix (BlockCode.pairEquiv V Lb E).symm (BlockCode.pairEquiv V Lb E).symm, ?_⟩
  ext x y
  have := congrFun (congrFun hN ((BlockCode.pairEquiv V' Lb E).symm x))
    ((BlockCode.pairEquiv V' Lb E).symm y)
  simpa [regroupOp, place] using this

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- Placement commutes with the adjoint. -/
private theorem place_conjTranspose (ι : V ↪ V')
    (N : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) :
    (place ι N)ᴴ = place ι Nᴴ := by
  simp only [place, conjTranspose_submatrix, lift_conjTranspose]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- Placement commutes with finite sums. -/
private theorem place_sum {κ : Type} (s : Finset κ)
    (f : κ → Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) (ι : V ↪ V') :
    place ι (∑ k ∈ s, f k) = ∑ k ∈ s, place ι (f k) := by
  ext x y
  simp only [place, submatrix_apply, lift_apply, Matrix.sum_apply]
  split_ifs <;> simp

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- **Placement is injective** when the systems `V'` and their environments have a
configuration. -/
private theorem place_injective [Nonempty ((V' → Lb) × (V' → E))] (ι : V ↪ V') :
    Function.Injective (place (Lb := Lb) (E := E) ι) := by
  have : Nonempty (V' → Lb × E) := (BlockCode.pairEquiv V' Lb E).nonempty
  intro N N' h
  have h1 : lift ι (N.submatrix (BlockCode.pairEquiv V Lb E) (BlockCode.pairEquiv V Lb E)) =
      lift ι (N'.submatrix (BlockCode.pairEquiv V Lb E) (BlockCode.pairEquiv V Lb E)) := by
    ext x y
    simpa only [place, submatrix_apply, Equiv.symm_apply_apply] using
      congrFun (congrFun h (BlockCode.pairEquiv V' Lb E x)) (BlockCode.pairEquiv V' Lb E y)
  ext x y
  simpa only [submatrix_apply, Equiv.apply_symm_apply] using
    congrFun (congrFun (lift_injective ι h1) ((BlockCode.pairEquiv V Lb E).symm x))
      ((BlockCode.pairEquiv V Lb E).symm y)

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- **A Kronecker product placed** is the Kronecker product of the placed factors. -/
private theorem place_kronecker (ι : V ↪ V') (X : Matrix (V → Lb) (V → Lb) ℂ)
    (Y : Matrix (V → E) (V → E) ℂ) : place ι (X ⊗ₖ Y) = lift ι X ⊗ₖ lift ι Y := by
  ext ⟨σ, e⟩ ⟨τ, e'⟩
  simp only [place, lift_apply, submatrix_apply, kroneckerMap_apply,
    Equiv.arrowProdEquivProdArrow_symm_apply, Prod.mk.injEq, forall_and]
  rw [ite_zero_mul_ite_zero]
  split_ifs <;> rfl

omit [DecidableEq V] [Fintype Lb] [Fintype E] [DecidableEq Lb] [Fintype V] [DecidableEq E] in
/-- **An operator acts on the systems `S` of the register** when, regrouped system by system
with its environment, it acts on `S`. -/
private theorem regLocal_of_isSupportedOn {S : Finset V}
    {N : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : V => Lb × E)
      (N.submatrix (BlockCode.pairEquiv V Lb E) (BlockCode.pairEquiv V Lb E)) S) :
    RegLocal N S := by
  have hN : ∀ σ τ u u', N (σ, u) (τ, u') = N.submatrix (BlockCode.pairEquiv V Lb E)
      (BlockCode.pairEquiv V Lb E) (fun v => (σ v, u v)) (fun v => (τ v, u' v)) :=
    fun _ _ _ _ => rfl
  intro u u'
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · change N (σ, u) (τ, u') = 0
    rw [hN]
    exact h.1 _ _ ⟨v, hv, fun he => hne (congrArg Prod.fst he)⟩
  · change N (σ, u) (τ, u') = N (σ', u) (τ', u')
    rw [hN, hN]
    by_cases hu : ∀ v ∉ S, u v = u' v
    · exact h.2 _ _ _ _ (fun v hv => congrArg (fun x => (x, u v)) (h1 v hv))
        (fun v hv => congrArg (fun x => (x, u' v)) (h2 v hv))
        (fun v hv => Prod.ext (h3 v hv) (hu v hv)) (fun v hv => Prod.ext (h4 v hv) (hu v hv))
    · push Not at hu
      obtain ⟨v, hv, hne⟩ := hu
      rw [h.1 _ _ ⟨v, hv, fun he => hne (congrArg Prod.snd he)⟩,
        h.1 _ _ ⟨v, hv, fun he => hne (congrArg Prod.snd he)⟩]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- **An operator whose placement acts on the blocks of the image of `S` and their
environments acts on the systems `S`.** -/
private theorem regLocal_of_isBlockLocal_place [Nonempty (V' → Lb × E)] (ι : V ↪ V')
    {N : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ} {S : Finset V} {T : Finset V'}
    (h : IsBlockLocal (place ι N) T) (hT : T ⊆ S.map ι) : RegLocal N S := by
  refine regLocal_of_isSupportedOn (isSupportedOn_of_lift ι ?_)
  convert Matrix.IsSupportedOn.mono h hT using 1
  ext x y
  simp only [regroupOp, place, submatrix_apply, Equiv.symm_apply_apply]

end Place

/-! ### A circuit inside another -/

section Copy

variable {n₁ n₂ : ℕ} {V V' M₁ M₂ O₁ O₂ : Type} [Fintype V] [DecidableEq V]
  [Fintype V'] [DecidableEq V']

/-- **A copy of the circuit `G` inside the circuit `C₁` whose locations act on the placed
systems**: the location of `C₁` acts on the placed systems `S i` of the location of `G`. -/
private structure LocalCopy (C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁)
    (G : CMCircuit n₂ (V → Lb) M₂ O₂) (blk₁ : Fin (n₁ + 2) → Finset V')
    (S : Fin (n₂ + 2) → Finset V) extends Copy C₁ G where
  blk_sub : ∀ i, blk₁ (g i) ⊆ (S i).map ι

namespace LocalCopy

variable {C₁ : CMCircuit n₁ (V' → Lb) M₁ O₁} {G : CMCircuit n₂ (V → Lb) M₂ O₂}
  {blk₁ : Fin (n₁ + 2) → Finset V'} {S : Fin (n₂ + 2) → Finset V} (D : LocalCopy C₁ G blk₁ S)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n₁ + 2))}
  (r : C₁.ViewLocalRealization blk₁ Eb F')

/-- An operator cut to the systems `V` and their environments: an operator whose placement it
is, if there is one. -/
private noncomputable def cutOp (ι : V ↪ V')
    (X : Matrix ((V' → Lb) × (V' → Eb)) ((V' → Lb) × (V' → Eb)) ℂ) :
    Matrix ((V → Lb) × (V → Eb)) ((V → Lb) × (V → Eb)) ℂ := by
  classical
  exact if h : ∃ N, X = place ι N then h.choose else 0

omit [DecidableEq V] [Fintype Lb] [Fintype Eb] in
/-- A placed operator is the placement of its cut. -/
private theorem place_cutOp (ι : V ↪ V')
    {X : Matrix ((V' → Lb) × (V' → Eb)) ((V' → Lb) × (V' → Eb)) ℂ}
    (h : ∃ N, X = place ι N) : place ι (cutOp ι X) = X := by
  rw [cutOp, dite_eq_left h]
  exact h.choose_spec.symm

/-- **The cut of an operator of a location of `G` placed is the operator of `C₁`.** -/
private theorem place_cutOp_ins [Nonempty M₂] (i : Fin (n₂ + 2)) (s : M₂) (k : r.I (D.g i)) :
    place D.ι (cutOp D.ι (r.op (D.g i) (D.ins i (G.gate i s)) k)) =
      r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k := by
  rw [D.ins_gate]
  exact place_cutOp D.ι (exists_place_of_isBlockLocal D.ι (r.loc_local (D.g i) (D.ext s) k)
    ((D.blk_sub i).trans (map_subset_map.2 (subset_univ _))))

/-- The locations of the cut realization are trace preserving. -/
private theorem tp_cut [Inhabited Lb] [Nonempty M₂] (i : Fin (n₂ + 2)) (s : M₂) :
    ∑ k, (cutOp D.ι (r.op (D.g i) (D.ins i (G.gate i s)) k))ᴴ *
      cutOp D.ι (r.op (D.g i) (D.ins i (G.gate i s)) k) = 1 := by
  have := DepthOne.nonempty_of_trace_eq_one r.env_trace
  apply place_injective D.ι
  rw [place_sum, place_one]
  simp only [place_mul, ← place_conjTranspose, D.place_cutOp_ins r]
  exact r.tp (D.g i) (D.ext s)

/-- **Outside the fault path the cut locations are ideal.** -/
private theorem ideal_cut [Inhabited Lb] [Nonempty M₂] (i : Fin (n₂ + 2)) (hi : D.g i ∉ F')
    (s : M₂) :
    IdealCM (G.gateK i s)
      ⟨r.I (D.g i), fun k => cutOp D.ι (r.op (D.g i) (D.ins i (G.gate i s)) k)⟩
      (fun k => D.eO i (r.outc (D.g i) (D.ins i (G.gate i s)) k)) := by
  have hE := DepthOne.nonempty_of_trace_eq_one r.env_trace
  obtain ⟨Aenv, hA, hsum⟩ := r.ideal (D.g i) hi (D.ext s)
  have hA₁ : ∀ k, r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k =
      C₁.gate (D.g i) (D.ext s) (r.outc (D.g i) (C₁.gate (D.g i) (D.ext s)) k) ⊗ₖ Aenv k := hA
  have hloc : ∀ k, Matrix.IsSupportedOn (X := fun _ : V' => Eb) (Aenv k) (univ.map D.ι) := by
    intro k
    have h1 : IsBlockLocal (r.op (D.g i) (C₁.gate (D.g i) (D.ext s)) k) (univ.map D.ι) :=
      Matrix.IsSupportedOn.mono (r.loc_local (D.g i) (D.ext s) k)
        ((D.blk_sub i).trans (map_subset_map.2 (subset_univ _)))
    rw [hA₁ k, D.gate_eq] at h1
    refine h1.of_kronecker (isSupportedOn_lift _ _) fun h0 => ?_
    exact (G.gate_proj i s).ne _ (lift_injective D.ι (h0.trans (lift_zero D.ι).symm))
  choose A' hA' using fun k => exists_lift_of_isSupportedOn D.ι (hloc k)
  refine ⟨A', fun k => ?_, fun a => ?_⟩
  · apply place_injective D.ι
    change place D.ι (cutOp D.ι (r.op (D.g i) (D.ins i (G.gate i s)) k)) =
      place D.ι (G.gate i s (D.eO i (r.outc (D.g i) (D.ins i (G.gate i s)) k)) ⊗ₖ A' k)
    rw [D.place_cutOp_ins r, D.ins_gate, hA₁ k, place_kronecker, ← hA' k, D.gate_eq]
  · apply lift_injective D.ι
    rw [lift_sum, lift_one, D.ins_gate]
    simp only [lift_mul, ← lift_conjTranspose, ← hA']
    rw [← hsum ((D.eO i).symm a)]
    refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.eq_symm_apply _).symm

/-- **The realization of `G` cut from a realization of `C₁`** to the systems of `G` and their
environments. -/
private noncomputable abbrev real [Inhabited Lb] [Nonempty M₂] (e₀ : V → Eb) :
    G.ViewRealization (V → Eb) (univ.filter fun i => D.g i ∈ F') :=
  D.cutReal r.toViewRealization (cutOp D.ι) (D.tp_cut r) (D.ideal_cut r) e₀

/-- **The locations of the cut realization act on their systems.** -/
private theorem regLocal_real [Inhabited Lb] [Nonempty M₂] (e₀ : V → Eb) (i : Fin (n₂ + 2))
    (s : M₂) (k : r.I (D.g i)) :
    RegLocal ((D.real r e₀).op i (G.gate i s) k) (S i) := by
  have := DepthOne.nonempty_of_trace_eq_one r.env_trace
  have : Nonempty (V' → Lb × Eb) := (BlockCode.pairEquiv V' Lb Eb).nonempty
  refine regLocal_of_isBlockLocal_place D.ι ?_ (D.blk_sub i)
  rw [show place D.ι ((D.real r e₀).op i (G.gate i s) k) = _ from D.place_cutOp_ins r i s k]
  exact r.loc_local (D.g i) (D.ext s) k

end LocalCopy

end Copy

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  (K : Kit A' A W Sc Rb) [Inhabited Lb]
variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

/-- Extending twice along an injective map keeps the outer values on its range. -/
theorem extend_extend {α β γ : Type} {f : α → β} (hf : Function.Injective f)
    (g g' : α → γ) (e : β → γ) :
    Function.extend f g (Function.extend f g' e) = Function.extend f g e := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    rw [hf.extend_apply, hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
      Function.extend_apply' _ _ _ h]

/-- Extending the restriction of a function along an injective map gives back the function. -/
theorem extend_comp_self {α β γ : Type} {f : α → β} (hf : Function.Injective f)
    (e : β → γ) : Function.extend f (fun a => e (f a)) e = e := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    rw [hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]

/-- Every shape has an outcome. -/
theorem nonempty_O (σ : A.Sh) (q : A.P σ) :
    Nonempty (A.O σ) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := (A.gate_proj σ q).tp
  simp [KFam.IsTP, Finset.univ_eq_empty] at h1

/-! ### The gadget of a location inside the compiled circuit -/

section Gad

variable (j : Fin (n + 2))

/-- The location of the compiled circuit of the `i`-th location of the gadget of `j`. -/
noncomputable def gadLoc (i : Fin (K.ng (C.prog.sh j) + 2)) : Fin (K.nc C + 2) :=
  (K.locE C).symm (.inl ⟨j, i⟩)

omit [Inhabited Lb] in
/-- The `i`-th location of the gadget of `j` is that location of the compiled circuit. -/
theorem locE_gadLoc (i : Fin (K.ng (C.prog.sh j) + 2)) :
    K.locE C (K.gadLoc C j i) = .inl ⟨j, i⟩ :=
  (K.locE C).apply_symm_apply _

omit [Inhabited Lb] in
/-- The locations of the gadget of `j` run in their order. -/
theorem gadLoc_strictMono : StrictMono (K.gadLoc C j) :=
  fun i i' h => (K.locE_symm_inl_lt_iff C j i i').2 h

omit [Inhabited Lb] in
/-- **The locations of the gadget of `j` in the compiled circuit**, in time order. -/
theorem gadList_eq :
    gadList (K.ce C) j = (List.finRange (K.ng (C.prog.sh j) + 2)).map (K.gadLoc C j) :=
  K.gadList_ce_eq C j

/-- The outcomes of a location of the gadget of `j` in the compiled circuit as those of the
location of the gadget. -/
noncomputable def gadEO (i : Fin (K.ng (C.prog.sh j) + 2)) :
    (K.compile C).cm.O (K.gadLoc C j i) ≃ A.O (K.gsh (C.prog.sh j) i) :=
  Equiv.cast (congrArg (fun l => A.O (K.csh C l)) (K.locE_gadLoc C j i))

omit [Inhabited Lb] in
/-- **The instrument of a location of the gadget of `j` in the compiled circuit** is that of
the location in the gadget alone, placed on the blocks of `j`. -/
private theorem gate_gadLoc (i : Fin (K.ng (C.prog.sh j) + 2)) (m₁ : M) (b₀ : B → Sc)
    (s : Fin (A'.ar (C.prog.sh j)) → Sc) (o : (K.compile C).cm.O (K.gadLoc C j i)) :
    (K.compile C).cm.gate (K.gadLoc C j i) (m₁, Function.extend (C.prog.pos j) s b₀) o =
      lift ((C.prog.pos j).prodMap (Function.Embedding.refl W))
        (lift (K.gpos (C.prog.sh j) i) (A.gate (K.gsh (C.prog.sh j) i)
          (K.gsel (C.prog.sh j) i (C.prog.sel j m₁) s) (K.gadEO C j i o))) := by
  have key : ∀ (l : K.CLoc C) (hl : l = .inl ⟨j, i⟩) (o : A.O (K.csh C l)),
      lift (K.cpos C l) (A.gate (K.csh C l) (K.csel C l (m₁, Function.extend (C.prog.pos j) s b₀))
        o) = lift ((C.prog.pos j).prodMap (Function.Embedding.refl W))
          (lift (K.gpos (C.prog.sh j) i) (A.gate (K.gsh (C.prog.sh j) i)
            (K.gsel (C.prog.sh j) i (C.prog.sel j m₁) s)
            (cast (congrArg (fun l => A.O (K.csh C l)) hl) o))) := by
    rintro l rfl o
    rw [← lift_trans]
    simp only [cpos, csel, (C.prog.pos j).injective.extend_apply]
    rfl
  exact key _ (K.locE_gadLoc C j i) o

omit [Inhabited Lb] in
/-- **The update of the memory by a location of the gadget of `j` in the compiled circuit**:
the scratch of the blocks of `j` as in the gadget alone, the memory of `C` at the last
location only. -/
private theorem upd_gadLoc (i : Fin (K.ng (C.prog.sh j) + 2)) (m₁ : M) (b₀ : B → Sc)
    (s : Fin (A'.ar (C.prog.sh j)) → Sc) (o : (K.compile C).cm.O (K.gadLoc C j i)) :
    (K.compile C).cm.upd (K.gadLoc C j i) (m₁, Function.extend (C.prog.pos j) s b₀) o =
      (if i = Fin.last _ then C.prog.upd j m₁ (K.fin (C.prog.sh j)
          (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s (A.vis _ (K.gadEO C j i o))))
        else m₁,
        Function.extend (C.prog.pos j)
          (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s (A.vis _ (K.gadEO C j i o))) b₀) := by
  have key : ∀ (l : K.CLoc C) (hl : l = .inl ⟨j, i⟩) (o : A.O (K.csh C l)),
      K.cupd C l (m₁, Function.extend (C.prog.pos j) s b₀) (A.vis _ o) =
        (if i = Fin.last _ then C.prog.upd j m₁ (K.fin (C.prog.sh j)
          (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s
            (A.vis _ (cast (congrArg (fun l => A.O (K.csh C l)) hl) o))))
        else m₁,
        Function.extend (C.prog.pos j) (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s
          (A.vis _ (cast (congrArg (fun l => A.O (K.csh C l)) hl) o))) b₀) := by
    rintro l rfl o
    simp only [cupd, (C.prog.pos j).injective.extend_apply,
      extend_extend (C.prog.pos j).injective]
    rfl
  exact key _ (K.locE_gadLoc C j i) o

omit [Inhabited Lb] in
/-- The systems of a location of the gadget of `j` in the compiled circuit are those of the
location in the gadget alone, placed on the blocks of `j`. -/
theorem blk_gadLoc (i : Fin (K.ng (C.prog.sh j) + 2)) (p : A'.P (C.prog.sh j)) :
    (K.compile C).blk (K.gadLoc C j i) = ((K.gadAt (C.prog.sh j) p).blk i).map
      ((C.prog.pos j).prodMap (Function.Embedding.refl W)) := by
  have key : ∀ l : K.CLoc C, l = .inl ⟨j, i⟩ →
      univ.map (K.cpos C l) = (univ.map (K.gpos (C.prog.sh j) i)).map
        ((C.prog.pos j).prodMap (Function.Embedding.refl W)) := by
    rintro l rfl
    rw [Finset.map_map]
    rfl
  exact key _ (K.locE_gadLoc C j i)

/-- **The gadget of `j` alone is a copy inside the compiled circuit**, for the memory `m₁` of
`C` and the scratch `b₀` of the other blocks. -/
noncomputable def copyGad (m₁ : M) (b₀ : B → Sc) :
    Copy (K.compile C).cm (K.gadC (C.prog.sh j) (C.prog.sel j m₁)) where
  ι := (C.prog.pos j).prodMap (Function.Embedding.refl W)
  g := K.gadLoc C j
  g_mono := K.gadLoc_strictMono C j
  eO := K.gadEO C j
  ext s := (m₁, Function.extend (C.prog.pos j) s b₀)
  gate_eq i s o := K.gate_gadLoc C j i m₁ b₀ s o
  upd_eq i s o hi := by
    rw [K.upd_gadLoc C j i m₁ b₀ s o, ite_eq_right hi]
    rfl

/-- The visible outcomes of the gadget of `j` read off outcomes of the compiled circuit along a
list of its locations, `d` elsewhere. -/
private noncomputable def gadVis (d : ∀ i, A.Ov (K.gsh (C.prog.sh j) i)) :
    ∀ l : List (Fin (K.ng (C.prog.sh j) + 2)),
      (K.compile C).cm.OPath (l.map (K.gadLoc C j)) → ∀ i, A.Ov (K.gsh (C.prog.sh j) i)
  | [], _ => d
  | i :: l, o => Function.update (gadVis d l o.2) i (A.vis _ (K.gadEO C j i o.1))

/-- **Along the gadget of `j` the scratch of its blocks runs as in the gadget alone.** -/
theorem runMem_gad (m₁ : M) (b₀ : B → Sc) (s : Fin (A'.ar (C.prog.sh j)) → Sc)
    (o : (K.compile C).cm.OPath ((List.finRange (K.ng (C.prog.sh j) + 2)).map (K.gadLoc C j))) :
    (fun c => ((K.compile C).cm.runMem ((List.finRange _).map (K.gadLoc C j))
      (m₁, Function.extend (C.prog.pos j) s b₀) o).2 (C.prog.pos j c)) =
    (K.gadC (C.prog.sh j) (C.prog.sel j m₁)).runMem (List.finRange _) s
      ((K.copyGad C j m₁ b₀).opathEquiv _ o) := by
  refine (K.copyGad C j m₁ b₀).runMem_map (fun m' c => m'.2 (C.prog.pos j c)) (fun i s o => ?_)
    (fun s => funext fun c => (C.prog.pos j).injective.extend_apply s b₀ c) _
    (List.pairwise_lt_finRange _) s o
  change (fun c => ((K.compile C).cm.upd (K.gadLoc C j i)
    (m₁, Function.extend (C.prog.pos j) s b₀) o).2 (C.prog.pos j c)) = _
  rw [K.upd_gadLoc C j i m₁ b₀ s o]
  exact funext fun c => (C.prog.pos j).injective.extend_apply _ _ c

/-- Along a list of distinct locations, the gadget alone runs by the visible outcomes. -/
private theorem runMem_copyGad (m₁ : M) (b₀ : B → Sc) (d : ∀ i, A.Ov (K.gsh (C.prog.sh j) i))
    (l : List (Fin (K.ng (C.prog.sh j) + 2))) (hl : l.Nodup) (s : Fin (A'.ar (C.prog.sh j)) → Sc)
    (o : (K.compile C).cm.OPath (l.map (K.gadLoc C j))) :
    (K.gadC (C.prog.sh j) (C.prog.sel j m₁)).runMem l s ((K.copyGad C j m₁ b₀).opathEquiv l o) =
      l.foldl (fun s i => K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s (K.gadVis C j d l o i)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, o⟩ := o
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    change (K.gadC (C.prog.sh j) (C.prog.sel j m₁)).runMem l
        (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s (A.vis _ (K.gadEO C j i a)))
        ((K.copyGad C j m₁ b₀).opathEquiv l o) = _
    rw [ih (List.nodup_cons.1 hl).2, List.foldl_cons]
    change _ = l.foldl _ (K.gupd (C.prog.sh j) i (C.prog.sel j m₁) s
      (Function.update (K.gadVis C j d l o) i (A.vis _ (K.gadEO C j i a)) i))
    rw [Function.update_self]
    refine List.foldl_ext _ _ _ fun s' i' hi' => ?_
    change _ = K.gupd (C.prog.sh j) i' (C.prog.sel j m₁) s'
      (Function.update (K.gadVis C j d l o) i (A.vis _ (K.gadEO C j i a)) i')
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' hi)]

/-- **The visible outcome read off the gadget alone depends on the outcomes only**, not on the
parameter or the initial scratch. -/
theorem fin_runMem_copyGad (m₁ m₁' : M) (b₀ b₀' : B → Sc)
    (s s' : Fin (A'.ar (C.prog.sh j)) → Sc)
    (o : (K.compile C).cm.OPath ((List.finRange (K.ng (C.prog.sh j) + 2)).map (K.gadLoc C j))) :
    K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m₁)).runMem (List.finRange _) s
      ((K.copyGad C j m₁ b₀).opathEquiv _ o)) =
    K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m₁')).runMem (List.finRange _) s'
      ((K.copyGad C j m₁' b₀').opathEquiv _ o)) := by
  have d : ∀ i, A.Ov (K.gsh (C.prog.sh j) i) := fun i =>
    A.vis _ (Classical.choice (nonempty_O _ (K.gsel (C.prog.sh j) i (C.prog.sel j m₁) s)))
  rw [K.runMem_copyGad C j m₁ b₀ d _ (List.nodup_finRange _),
    K.runMem_copyGad C j m₁' b₀' d _ (List.nodup_finRange _)]
  have h := K.fin_indep (C.prog.sh j) (C.prog.sel j m₁) (C.prog.sel j m₁') s s'
    (K.gadVis C j d _ o)
  simp only [Prog.runTo] at h
  rwa [List.take_of_length_le (by simp)] at h

end Gad

/-! ### The EC gadget of a link inside the compiled circuit -/

section EC

variable (k : Layout.ULink C.blk)

/-- The location of the compiled circuit of the `i`-th location of the EC gadget of `k`. -/
noncomputable def ecLoc (i : Fin (K.ne + 2)) : Fin (K.nc C + 2) :=
  (K.locE C).symm (.inr (k, i))

omit [Inhabited Lb] in
/-- The `i`-th location of the EC gadget of `k` is that location of the compiled circuit. -/
theorem locE_ecLoc (i : Fin (K.ne + 2)) : K.locE C (K.ecLoc C k i) = .inr (k, i) :=
  (K.locE C).apply_symm_apply _

omit [Inhabited Lb] in
/-- The locations of the EC gadget of `k` run in their order. -/
theorem ecLoc_strictMono : StrictMono (K.ecLoc C k) :=
  fun i i' h => (K.locE_symm_inr_lt_iff C k i i').2 h

omit [Inhabited Lb] in
/-- **The locations of the EC gadget of `k` in the compiled circuit**, in time order. -/
theorem ecList_eq :
    ecList (K.ce C) k = (List.finRange (K.ne + 2)).map (K.ecLoc C k) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange _).filter _)
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => K.ecLoc_strictMono C k h))
    fun x => ?_
  simp only [ecList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map, K.isEC_ce_iff C x k, ecLoc, Equiv.symm_apply_eq]
  exact exists_congr fun i => eq_comm

/-- The outcomes of a location of the EC gadget of `k` in the compiled circuit as those of the
location of the EC gadget. -/
noncomputable def ecEO (i : Fin (K.ne + 2)) :
    (K.compile C).cm.O (K.ecLoc C k i) ≃ A.O (K.ec.sh i) :=
  Equiv.cast (congrArg (fun l => A.O (K.csh C l)) (K.locE_ecLoc C k i))

omit [Inhabited Lb] in
/-- The systems of a location of the EC gadget of `k` in the compiled circuit are those of the
location in the EC gadget alone, placed on the block of `k`. -/
theorem blk_ecLoc (i : Fin (K.ne + 2)) :
    (K.compile C).blk (K.ecLoc C k i) =
      (K.ec.blk i).map ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩ := by
  have key : ∀ l : K.CLoc C, l = .inr (k, i) →
      univ.map (K.cpos C l) = (univ.map (K.ec.pos i)).map
        ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩ := by
    rintro l rfl
    rw [Finset.map_map]
    rfl
  exact key _ (K.locE_ecLoc C k i)

omit [Inhabited Lb] in
/-- **The instrument of a location of the EC gadget of `k` in the compiled circuit** is that of
the location in the EC gadget alone, placed on the block of `k`. -/
private theorem gate_ecLoc (i : Fin (K.ne + 2)) (m₁ : M) (b : B → Sc) (s : Sc)
    (o : (K.compile C).cm.O (K.ecLoc C k i)) :
    (K.compile C).cm.gate (K.ecLoc C k i) (m₁, Function.update b k.val.2 s) o =
      lift ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩
        (lift (K.ec.pos i) (A.gate (K.ec.sh i) (K.ec.sel i s) (K.ecEO C k i o))) := by
  have key : ∀ (l : K.CLoc C) (hl : l = .inr (k, i)) (o : A.O (K.csh C l)),
      lift (K.cpos C l) (A.gate (K.csh C l) (K.csel C l (m₁, Function.update b k.val.2 s)) o) =
        lift ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩
          (lift (K.ec.pos i) (A.gate (K.ec.sh i) (K.ec.sel i s)
            (cast (congrArg (fun l => A.O (K.csh C l)) hl) o))) := by
    rintro l rfl o
    rw [← lift_trans]
    simp only [cpos, csel, Function.update_self]
    rfl
  exact key _ (K.locE_ecLoc C k i) o

omit [Inhabited Lb] in
/-- **The update of the memory by a location of the EC gadget of `k` in the compiled circuit**:
the scratch of the block of `k` as in the EC gadget alone. -/
private theorem upd_ecLoc (i : Fin (K.ne + 2)) (m₁ : M) (b : B → Sc) (s : Sc)
    (o : (K.compile C).cm.O (K.ecLoc C k i)) :
    (K.compile C).cm.upd (K.ecLoc C k i) (m₁, Function.update b k.val.2 s) o =
      (m₁, Function.update b k.val.2 (K.ec.upd i s (A.vis _ (K.ecEO C k i o)))) := by
  have key : ∀ (l : K.CLoc C) (hl : l = .inr (k, i)) (o : A.O (K.csh C l)),
      K.cupd C l (m₁, Function.update b k.val.2 s) (A.vis _ o) =
        (m₁, Function.update b k.val.2 (K.ec.upd i s
          (A.vis _ (cast (congrArg (fun l => A.O (K.csh C l)) hl) o)))) := by
    rintro l rfl o
    simp only [cupd, Function.update_self, Function.update_idem]
    rfl
  exact key _ (K.locE_ecLoc C k i) o

/-- **The EC gadget alone is a copy inside the compiled circuit** on the block of `k`, for the
memory `m₁` of `C` and the scratch `b` of the other blocks. -/
noncomputable def copyEC (m₁ : M) (b : B → Sc) :
    Copy (K.compile C).cm K.ecC where
  ι := ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩
  g := K.ecLoc C k
  g_mono := K.ecLoc_strictMono C k
  eO := K.ecEO C k
  ext s := (m₁, Function.update b k.val.2 s)
  gate_eq i s o := K.gate_ecLoc C k i m₁ b s o
  upd_eq i s o _ := K.upd_ecLoc C k i m₁ b s o

end EC

/-- **The gadget of `j` inside a realization of the compiled circuit is the gadget alone,
placed** (Gottesman, Definitions 10.2, 10.5): there is a realization of the gadget of the shape
of `j` alone, for the parameter selected by the memory, with the environments of its systems,
as many faulty locations, locations acting on their systems, whose Kraus operators and outcomes
along the gadget are those of the realization of the compiled circuit, and whose visible
outcome is that of the decoded outcome of the gadget. -/
theorem exists_alone_gad (j : Fin (n + 2)) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ng (C.prog.sh j) + 2)))
      (rs : (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).ViewRealization
        (Fin (A'.ar (C.prog.sh j)) × W → Eb) F)
      (φ : r.toViewRealization.PIdx (gadList (K.ce C) j) ≃
        rs.PIdx (List.finRange (K.ng (C.prog.sh j) + 2)))
      (ψ : (K.compile C).cm.OPath (gadList (K.ce C) j) ≃
        (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).OPath
          (List.finRange (K.ng (C.prog.sh j) + 2))),
      #F = nFaults F' (gadList (K.ce C) j) ∧
      (∀ i m' k, RegLocal (rs.op i ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).gate i m') k)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk i)) ∧
      (∀ pth, r.toViewRealization.pOp (gadList (K.ce C) j) m pth =
        place ((C.prog.pos j).prodMap (Function.Embedding.refl W))
          (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c))
            (φ pth))) ∧
      (∀ pth, rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (φ pth) =
        ψ (r.toViewRealization.pOut (gadList (K.ce C) j) m pth)) ∧
      ∀ o, K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).runMem
          (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) (ψ o)) =
        A'.vis (C.prog.sh j) (K.dlab C j o) := by
  have : Nonempty (Fin (A'.ar (C.prog.sh j)) → Sc) := ⟨fun _ => K.s0⟩
  obtain ⟨e⟩ := DepthOne.nonempty_of_trace_eq_one r.env_trace
  let D : LocalCopy (K.compile C).cm _ (K.compile C).blk
      (K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk :=
    { K.copyGad C j m.1 m.2 with blk_sub := fun i => (K.blk_gadLoc C j i _).le }
  have hm : D.ext (fun c => m.2 (C.prog.pos j c)) = m :=
    Prod.ext rfl (extend_comp_self (C.prog.pos j).injective m.2)
  have hl := List.pairwise_lt_finRange (K.ng (C.prog.sh j) + 2)
  simp only [dlab, Alphabet.vis_rep]
  rw [K.gadList_eq C j]
  refine ⟨_, D.real r fun c => e (D.ι c), D.pidxEquiv _ _ _ _ _ _, D.opathEquiv _, D.card_filter,
    fun i s k => D.regLocal_real r _ i s k, fun pth => ?_, fun pth => ?_, fun o => ?_⟩
  · have h := D.pOp_map (e₀ := fun c => e (D.ι c)) _ _ (D.tp_cut r) (D.ideal_cut r)
      (place_one D.ι) (place_mul D.ι) (D.place_cutOp_ins r) _ hl (fun c => m.2 (C.prog.pos j c)) pth
    rwa [hm] at h
  · have h := D.pOut_map _ _ (D.tp_cut r) (D.ideal_cut r) (fun c => e (D.ι c)) _ hl
      (fun c => m.2 (C.prog.pos j c)) pth
    rwa [hm] at h
  · have h0 : ((C.m0, fun _ => K.s0) : M × (B → Sc)) =
        (C.m0, Function.extend (C.prog.pos j) (fun _ => K.s0) fun _ => K.s0) :=
      Prod.ext rfl (extend_comp_self (C.prog.pos j).injective _).symm
    rw [h0, K.runMem_gad C j]
    exact K.fin_runMem_copyGad C j _ _ _ _ _ _ o

/-- **The EC gadget of a link inside a realization of the compiled circuit is the EC gadget
alone, placed on the block of the link.** -/
theorem exists_alone_ec (k : Layout.ULink C.blk) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ne + 2))) (rs : K.ecC.ViewRealization (W → Eb) F)
      (φ : r.toViewRealization.PIdx (ecList (K.ce C) k) ≃
        rs.PIdx (List.finRange (K.ne + 2))),
      #F = nFaults F' (ecList (K.ce C) k) ∧
      (∀ i m' k', RegLocal (rs.op i (K.ecC.gate i m') k') (K.ec.blk i)) ∧
      ∀ pth, r.toViewRealization.pOp (ecList (K.ce C) k) m pth =
        place ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩
          (rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (φ pth)) := by
  have : Nonempty Sc := ⟨K.s0⟩
  obtain ⟨e⟩ := DepthOne.nonempty_of_trace_eq_one r.env_trace
  let D : LocalCopy (K.compile C).cm _ (K.compile C).blk K.ec.blk :=
    { K.copyEC C k m.1 m.2 with blk_sub := fun i => (K.blk_ecLoc C k i).le }
  have hm : D.ext (m.2 k.val.2) = m := Prod.ext rfl (Function.update_eq_self _ _)
  rw [K.ecList_eq C k]
  refine ⟨_, D.real r fun w => e (D.ι w), D.pidxEquiv _ _ _ _ _ _, D.card_filter,
    fun i s k' => D.regLocal_real r _ i s k', fun pth => ?_⟩
  have h := D.pOp_map (e₀ := fun w => e (D.ι w)) _ _ (D.tp_cut r) (D.ideal_cut r)
    (place_one D.ι) (place_mul D.ι) (D.place_cutOp_ins r) _ (List.pairwise_lt_finRange _)
    (m.2 k.val.2) pth
  rwa [hm] at h

end Kit

end HilbertMB
