/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Local

/-!
# Lemma 15.7 for a general protocol: the state along the simulation

Gottesman, Section 15.8.3. The proof of Lemma 15.7 follows the state of the simulation gadget by
gadget, in decoded coordinates of all blocks. For a fixed fault path it is a combination of
products of a vector `X v` of the logical register and a vector `u` of the syndromes, where

* `v` is reached by a fault run of the simulated circuit;
* `X` is a product of operators on the logical systems of the blocks whose next location is bad:
  the EC gadget before a bad location may do anything to the block, and this is made a part of the
  bad location;
* `u` passes, on every block whose next location is good, the filter for the number of faults of
  the last EC gadget.

`Kit.Inv` is the space of these vectors, and this file proves how it changes under an operator on
some blocks.

## Main definitions

* `Kit.Inv`: the space of the states.

## Main statements

* `Kit.inv_step`: the step for the gadget of a location, good or bad, and for an EC gadget before
  a good location.
* `Kit.inv_step_ec_bad`: the step for an EC gadget before a bad location.
* `Kit.slice_mem_of_mem_inv`: a state without blocks in front of a bad location has its slices in
  the space of the logical vectors.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63); Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker
open OperatorQEC (tensorVec)

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb Rb Y B : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
  [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] (Q : BlockCode Y Lb Rb)

/-- **A vector of the syndromes passes the filters `R`**: on every block `b` and for every `r`
with `R b r`, it passes the `r`-filter. -/
def Passes (R : B → ℕ → Prop) (u : (B → Rb) → ℂ) : Prop :=
  ∀ b r, R b r → BlockCode.place1 b (Q.filt r) *ᵥ u = u

/-- **The states of the simulation in decoded coordinates**: the combinations of the products of
`X v` and `u`, with `v ∈ V` a vector of the logical register, `X` a product of operators on the
logical systems of the blocks `P`, and `u` a vector of the syndromes passing the filters `R`. -/
def Inv (V : Submodule ℂ ((B → Lb) → ℂ)) (P : B → Prop) (R : B → ℕ → Prop) :
    Submodule ℂ ((B → Lb) × (B → Rb) → ℂ) :=
  Submodule.span ℂ {x | ∃ (f : B → Matrix Lb Lb ℂ) (v : (B → Lb) → ℂ) (u : (B → Rb) → ℂ),
    (∀ b, ¬ P b → f b = 1) ∧ v ∈ V ∧ Passes Q R u ∧ x = tensorVec (piKron f *ᵥ v) u}

variable {Q}

theorem inv_mono {V V' : Submodule ℂ ((B → Lb) → ℂ)} {P P' : B → Prop} {R R' : B → ℕ → Prop}
    (hV : V ≤ V') (hP : ∀ b, P b → P' b) (hR : ∀ b r, R' b r → R b r) :
    Inv Q V P R ≤ Inv Q V' P' R' :=
  Submodule.span_mono fun _ ⟨f, v, u, hf, hv, hu, hx⟩ =>
    ⟨f, v, u, fun b hb => hf b fun h => hb (hP b h), hV hv, fun b r h => hu b r (hR b r h), hx⟩

/-- **A state without blocks in front of a bad location** has its slice at every syndrome in the
space of the logical vectors. -/
theorem slice_mem_of_mem_inv {V : Submodule ℂ ((B → Lb) → ℂ)} {P : B → Prop} {R : B → ℕ → Prop}
    (hP : ∀ b, ¬ P b) {x : (B → Lb) × (B → Rb) → ℂ} (hx : x ∈ Inv Q V P R) (s : B → Rb) :
    (fun l => x (l, s)) ∈ V := by
  let φ : ((B → Lb) × (B → Rb) → ℂ) →ₗ[ℂ] ((B → Lb) → ℂ) :=
    { toFun := fun x l => x (l, s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Inv Q V P R ≤ V.comap φ := Submodule.span_le.2 (by
    rintro _ ⟨f, v, u, hf, hv, -, rfl⟩
    have h1 : piKron f *ᵥ v = v := by
      rw [show f = fun _ => 1 from funext fun b => hf b (hP b), piKron_one, one_mulVec]
    have h2 : φ (tensorVec (piKron f *ᵥ v) u) = u s • v := by
      rw [h1]
      funext l
      exact mul_comm _ _
    change φ _ ∈ V
    rw [h2]
    exact V.smul_mem _ hv)
  exact h hx

section Filters

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An operator on one of the systems `α`, placed. -/
theorem lift_place1 {X : Type} [DecidableEq X] (pos : α ↪ B) (a : α)
    (N : Matrix X X ℂ) :
    lift pos (BlockCode.place1 a N) = BlockCode.place1 (pos a) N := by
  let κ : Unit ↪ α := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have h1 := lift_unit_eq_place1 κ (N.submatrix (fun x : Unit → X => x ()) fun x => x ())
  have h2 := lift_unit_eq_place1 (κ.trans pos)
    (N.submatrix (fun x : Unit → X => x ()) fun x => x ())
  rw [lift_trans, h1] at h2
  exact h2

/-- **A vector passing the filter of each of some blocks** passes their product. -/
theorem lift_gFilt_mulVec (pos : α ↪ B) (ρ : α → ℕ) {u : (B → Rb) → ℂ}
    (hu : ∀ a, BlockCode.place1 (pos a) (Q.filt (ρ a)) *ᵥ u = u) :
    lift pos (Q.gFilt univ ρ) *ᵥ u = u := by
  suffices h : ∀ S : Finset α, lift pos (Q.gFilt S ρ) *ᵥ u = u from h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h1 : Q.gFilt (∅ : Finset α) ρ = 1 := by
      rw [BlockCode.gFilt]
      simp
    rw [h1, lift_one, one_mulVec]
  | insert a S ha ih =>
    have h1 : Q.gFilt (insert a S) ρ = BlockCode.place1 a (Q.filt (ρ a)) * Q.gFilt S ρ := by
      rw [BlockCode.gFilt, BlockCode.gFilt, BlockCode.place1_mul_piKron]
      congr 1
      funext c
      by_cases hc : c = a
      · subst hc
        simp [ha]
      · simp [hc]
    rw [h1, lift_mul, ← mulVec_mulVec, ih, lift_place1, hu]

/-- One of the filters after their product. -/
theorem place1_mul_gFilt (ρ : α → ℕ) (a : α) :
    BlockCode.place1 a (Q.filt (ρ a)) * Q.gFilt univ ρ = Q.gFilt univ ρ := by
  rw [BlockCode.gFilt, BlockCode.place1_mul_piKron]
  congr 1
  funext c
  by_cases hc : c = a
  · subst hc
    simp [Q.filt_mul_self]
  · simp [hc]

end Filters

/-! ### The steps -/

section Steps

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **The step of the simulation**: an operator `M` on the blocks `pos α` that acts, on the
syndromes passing `Fi`, as a combination of the logical operators `g o`, `o ∈ s`, times operators
on the syndromes with outputs passing `Fo`, maps the states `Inv V P R` to the states
`Inv V' P' R'`, provided

* the states pass `Fi` on these blocks;
* the operators `g o` after an operator on the blocks among `pos α` with `P` map `V` to `V'`;
* `P'` holds on the other blocks with `P`;
* the filters `R'` are filters `R` on the other blocks, and are implied by `Fo` on the blocks
  `pos α`. -/
theorem inv_step {O : Type} [Fintype O] (pos : α ↪ B)
    {M : Matrix ((α → Lb) × (α → Rb)) ((α → Lb) × (α → Rb)) ℂ}
    {g : O → Matrix (α → Lb) (α → Lb) ℂ} {s : Set O} {Fi Fo : Matrix (α → Rb) (α → Rb) ℂ}
    (hM : M * ((1 : Matrix (α → Lb) (α → Lb) ℂ) ⊗ₖ Fi) ∈ prodSub g s Fo)
    {V V' : Submodule ℂ ((B → Lb) → ℂ)} {P P' : B → Prop} {R R' : B → ℕ → Prop}
    (hFi : ∀ u : (B → Rb) → ℂ, Passes Q R u → lift pos Fi *ᵥ u = u)
    (hV : ∀ o ∈ s, ∀ f₀ : α → Matrix Lb Lb ℂ, (∀ a, ¬ P (pos a) → f₀ a = 1) → ∀ v ∈ V,
      lift pos (g o * piKron f₀) *ᵥ v ∈ V')
    (hP : ∀ b, b ∉ univ.map pos → P b → P' b)
    (hR : ∀ b r, R' b r → (b ∉ univ.map pos ∧ R b r) ∨
      ∃ a, pos a = b ∧ BlockCode.place1 a (Q.filt r) * Fo = Fo)
    {x : (B → Lb) × (B → Rb) → ℂ} (hx : x ∈ Inv Q V P R) :
    dplace pos M *ᵥ x ∈ Inv Q V' P' R' := by
  obtain ⟨A, hAs, hAo, hA⟩ := hM
  have h : Inv Q V P R ≤ (Inv Q V' P' R').comap (dplace pos M).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, v, u, hf, hv, hu, rfl⟩
    change dplace pos M *ᵥ _ ∈ Inv Q V' P' R'
    have h1 : dplace pos M *ᵥ tensorVec (piKron f *ᵥ v) u =
        ∑ o, tensorVec (lift pos (g o) *ᵥ (piKron f *ᵥ v)) (lift pos (A o) *ᵥ u) := by
      have h2 : dplace pos M *ᵥ tensorVec (piKron f *ᵥ v) u =
          dplace pos (M * ((1 : Matrix (α → Lb) (α → Lb) ℂ) ⊗ₖ Fi)) *ᵥ
            tensorVec (piKron f *ᵥ v) u := by
        have h3 : dplace (B := B) pos (M * ((1 : Matrix (α → Lb) (α → Lb) ℂ) ⊗ₖ Fi)) =
            dplace pos M * dplace pos ((1 : Matrix (α → Lb) (α → Lb) ℂ) ⊗ₖ Fi) := by
          rw [dplace, dplace, dplace, klift, klift, klift, submatrix_mul_equiv,
            ← mul_kronecker_mul, Matrix.mul_one]
        rw [h3, ← mulVec_mulVec, dplace_kronecker, kronecker_mulVec_tens, lift_one, one_mulVec,
          hFi u hu]
      have h4 : dplace (B := B) pos (∑ o, g o ⊗ₖ A o) = ∑ o, lift pos (g o) ⊗ₖ lift pos (A o) := by
        simp only [← dplace_kronecker]
        ext y z
        simp only [dplace, klift, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply,
          Finset.sum_mul]
      rw [h2, hA, h4, Matrix.sum_mulVec]
      exact sum_congr rfl fun o _ => kronecker_mulVec_tens _ _ _ _
    rw [h1]
    refine Submodule.sum_mem _ fun o _ => ?_
    by_cases ho : o ∈ s
    · rw [mulVec_mulVec, lift_mul_piKron, ← mulVec_mulVec]
      refine Submodule.subset_span ⟨_, _, _, fun b hb => ?_,
        hV o ho (fun a => f (pos a)) (fun a ha => hf _ ha) v hv, fun b r hbr => ?_, rfl⟩
      · by_cases hbp : b ∈ univ.map pos
        · exact ite_eq_left hbp
        · exact (ite_eq_right hbp).trans (hf b fun h => hb (hP b hbp h))
      · rcases hR b r hbr with ⟨hbp, hbr⟩ | ⟨a, rfl, ha⟩
        · have h5 : BlockCode.place1 b (Q.filt r) * lift pos (A o) =
              lift pos (A o) * BlockCode.place1 b (Q.filt r) :=
            (lift_mul_piKron_comm pos (A o) fun a => Function.update_of_ne
              (fun h => hbp (mem_map.2 ⟨a, mem_univ a, h⟩)) _ _).symm
          rw [mulVec_mulVec, h5, ← mulVec_mulVec, hu b r hbr]
        · rw [mulVec_mulVec, ← lift_place1, ← lift_mul, ← hAo o, ← Matrix.mul_assoc, ha]
    · rw [hAs o ho, lift_zero, zero_mulVec, tens_zero]
      exact Submodule.zero_mem _
  exact h hx

/-- **The step of the simulation for an EC gadget in front of a bad location**: every operator on
one block becomes an operator of `X`. -/
theorem inv_step_ec_bad (pos : Unit ↪ B)
    (M : Matrix ((Unit → Lb) × (Unit → Rb)) ((Unit → Lb) × (Unit → Rb)) ℂ)
    {V : Submodule ℂ ((B → Lb) → ℂ)} {P P' : B → Prop} {R R' : B → ℕ → Prop}
    (hPb' : P' (pos ())) (hP : ∀ b, P b → P' b)
    (hR : ∀ b r, R' b r → b ≠ pos () ∧ R b r)
    {x : (B → Lb) × (B → Rb) → ℂ} (hx : x ∈ Inv Q V P R) :
    dplace pos M *ᵥ x ∈ Inv Q V P' R' := by
  obtain ⟨A, -, -, hA⟩ := mem_prodSub_single (Fo := (1 : Matrix (Unit → Rb) (Unit → Rb) ℂ))
    (M := M) (by rw [one_kronecker_one, Matrix.one_mul])
  have h : Inv Q V P R ≤ (Inv Q V P' R').comap (dplace pos M).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, v, u, hf, hv, hu, rfl⟩
    change dplace pos M *ᵥ _ ∈ Inv Q V P' R'
    have h4 : dplace (B := B) pos (∑ p : (Unit → Lb) × (Unit → Lb),
        single p.1 p.2 (1 : ℂ) ⊗ₖ A p) = ∑ p : (Unit → Lb) × (Unit → Lb),
          lift pos (single p.1 p.2 (1 : ℂ)) ⊗ₖ lift pos (A p) := by
      simp only [← dplace_kronecker]
      ext y z
      simp only [dplace, klift, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply,
        Finset.sum_mul]
    rw [hA, h4, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [kronecker_mulVec_tens, mulVec_mulVec, lift_unit_eq_place1, BlockCode.place1_mul_piKron]
    refine Submodule.subset_span ⟨_, _, _, fun b hb => ?_, hv, fun b r hbr => ?_, rfl⟩
    · have hb' : b ≠ pos () := fun h => hb (h ▸ hPb')
      rw [Function.update_of_ne hb']
      exact hf b fun h => hb (hP b h)
    · obtain ⟨hbp, hbr⟩ := hR b r hbr
      have h5 : BlockCode.place1 b (Q.filt r) * lift pos (A p) =
          lift pos (A p) * BlockCode.place1 b (Q.filt r) :=
        (lift_mul_piKron_comm pos (A p) fun _ => Function.update_of_ne
          (fun h => hbp h.symm) _ _).symm
      rw [mulVec_mulVec, h5, ← mulVec_mulVec, hu b r hbr]
  exact h hx

end Steps

end Kit

end HilbertMB
