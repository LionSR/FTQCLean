/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.LogicalClifford

/-!
# The two projectors of a CSS code and the count of its coset states

For a CSS code built from classical codes `C₁ ⊇ C₂⊥`, the projector onto the code space is a
product `Π = Π₁ Π₂`, where `Π₁` is the projector onto the `+1` eigenspace of the `Z`-type
generators (those derived from `C₁`) and `Π₂` the projector onto the `+1` eigenspace of the
`X`-type generators (those derived from `C₂`). In the library's notation for a CSS code `C`,
`C₁ = C.C_Z.dual` and `C₂⊥ = C.C_X`. This file states the passage of the book that describes
these projectors and the coset states they produce.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §5.1.3, eqs. (5.5)–(5.7) and the dimension count that follows them.

## Main definitions

* `CSSCode.xStabPart C`, `CSSCode.zStabPart C`: the CSS codes keeping only the `X`-type, resp.
  only the `Z`-type, stabilizers of `C`. Their projectors (`StabCode.projector`, the orthogonal
  projectors onto their code spaces by `StabCode.projector_eq_projMatrix`) are the book's `Π₂`
  and `Π₁`.

## Main statements

* `CSSCode.projector_xStabPart`, `CSSCode.projector_xStabPart_ofDualLe`: eq. (5.5),
  `Π₂ = 2^{-(n-k₂)} ∑_{x ∈ C₂⊥} P_x`.
* `CSSCode.projector_zStabPart_mulVec_single`: `Π₁` projects onto the span of the codewords of
  `C₁`.
* `CSSCode.projector_toStabCode_eq_mul`: the factorization `Π = Π₁ Π₂`.
* `CSSCode.projector_xStabPart_mulVec_single`: `Π₂ |u⟩ = |C₂⊥|⁻¹ |u + C₂⊥⟩`, eq. (5.6).
* `CSSCode.projector_toStabCode_mulVec_single`: `Π |u⟩` is the coset state `|C₂⊥|⁻¹ |u + C₂⊥⟩`
  for `u ∈ C₁` and zero otherwise.
* `CSSCode.linearIndepOn_cosetState`, `CSSCode.ncard_cosetState_image`,
  `CSSCode.ncard_cosetState_image_ofDualLe`: the distinct coset states are linearly
  independent and there are `2^{k₁+k₂-n}` of them, the dimension of the code space.
-/

open Finset Matrix Module

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The CSS code with the `X`-type stabilizers of `C` and no `Z`-type stabilizer. Its code space
is the `+1` eigenspace of the `X`-type generators, the generators derived from `C₂` in the book
(Gottesman, §5.1.3). -/
def xStabPart (C : CSSCode ι) : CSSCode ι where
  C_X := C.C_X
  C_Z := ⊥
  orth := fun x _ => LinearCode.mem_dual.2 fun z hz => by
    rw [(Submodule.mem_bot F2).1 hz, zero_dotProduct]

/-- The CSS code with the `Z`-type stabilizers of `C` and no `X`-type stabilizer. Its code space
is the `+1` eigenspace of the `Z`-type generators, the generators derived from `C₁` in the book
(Gottesman, §5.1.3). -/
def zStabPart (C : CSSCode ι) : CSSCode ι where
  C_X := ⊥
  C_Z := C.C_Z
  orth := bot_le

open scoped Classical in
/-- A sum over the stabilizer of a CSS code is a double sum over its `Z`-type and `X`-type
parts: every element is `Z^z X^x` for unique `z ∈ C_Z`, `x ∈ C_X`. -/
theorem sum_toStabCode {M : Type*} [AddCommMonoid M] (C : CSSCode ι) (f : Pauli ι → M) :
    ∑ P ∈ univ.filter (· ∈ C.toStabCode), f P =
      ∑ z ∈ univ.filter (· ∈ C.C_Z), ∑ x ∈ univ.filter (· ∈ C.C_X),
        f (Pauli.ofZ z * Pauli.ofX x) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun P => (P.z, P.x)) (fun p => Pauli.ofZ p.1 * Pauli.ofX p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hx, hz, -⟩ := mem_toStabCode.1 (Finset.mem_filter.1 hP).2
    simp [hx, hz]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_toStabCode.2 ⟨?_, ?_, ?_⟩⟩
    · simpa using hp.2
    · simpa using hp.1
    · rw [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofX_phase, GenPauli.ofZ_z,
        GenPauli.ofX_x, C.dotProduct_eq_zero' hp.2 hp.1, F2.toPhase_zero, add_zero, add_zero]
  · intro P hP
    obtain ⟨hx, hz, hp⟩ := mem_toStabCode.1 (Finset.mem_filter.1 hP).2
    refine GenPauli.ext ?_ ?_ ?_
    · simp
    · simp
    · rw [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofX_phase, GenPauli.ofZ_z,
        GenPauli.ofX_x, C.dotProduct_eq_zero' hx hz, F2.toPhase_zero, add_zero, add_zero, hp]
  · intro p _
    simp
  · intro P hP
    obtain ⟨hx, hz, hp⟩ := mem_toStabCode.1 (Finset.mem_filter.1 hP).2
    congr 1
    refine GenPauli.ext ?_ ?_ ?_
    · simp
    · simp
    · rw [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofX_phase, GenPauli.ofZ_z,
        GenPauli.ofX_x, C.dotProduct_eq_zero' hx hz, F2.toPhase_zero, add_zero, add_zero, hp]

omit [DecidableEq ι] in
/-- The stabilizer of a CSS code has `|C_Z| |C_X|` elements. -/
theorem natCard_toStabCode (C : CSSCode ι) :
    Nat.card C.toStabCode = Nat.card C.C_Z * Nat.card C.C_X := by
  classical
  have h := sum_toStabCode C (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]

open scoped Classical in
private theorem filter_mem_bot :
    univ.filter (· ∈ (⊥ : LinearCode F2 ι)) = {0} := by
  ext v
  simp [Submodule.mem_bot]

open scoped Classical in
/-- **Eq. (5.5)** (Gottesman, §5.1.3): the projector `Π₂` onto the `+1` eigenspace of the
`X`-type generators is the average `|C₂⊥|⁻¹ ∑_{x ∈ C₂⊥} P_x` of the Paulis `P_x = X^x` with
binary symplectic representation `(x|0)`; here `C₂⊥ = C.C_X`. -/
theorem projector_xStabPart (C : CSSCode ι) :
    C.xStabPart.toStabCode.projector =
      (Nat.card C.C_X : ℂ)⁻¹ • ∑ x ∈ univ.filter (· ∈ C.C_X), Pauli.toMatrix (Pauli.ofX x) := by
  classical
  rw [StabCode.projector, natCard_toStabCode, sum_toStabCode]
  have hZ : (xStabPart C).C_Z = ⊥ := rfl
  have hX : (xStabPart C).C_X = C.C_X := rfl
  rw [hZ, hX, filter_mem_bot, Finset.sum_singleton]
  simp only [GenPauli.ofZ_zero, one_mul]
  rw [show Nat.card (⊥ : LinearCode F2 ι) = 1 by simp, one_mul]

open scoped Classical in
/-- The projector `Π₁` onto the `+1` eigenspace of the `Z`-type generators is the average of the
`Z`-type stabilizers `Z^z`, `z ∈ C_Z = C₁⊥` (Gottesman, §5.1.3). -/
theorem projector_zStabPart (C : CSSCode ι) :
    C.zStabPart.toStabCode.projector =
      (Nat.card C.C_Z : ℂ)⁻¹ • ∑ z ∈ univ.filter (· ∈ C.C_Z), Pauli.toMatrix (Pauli.ofZ z) := by
  classical
  rw [StabCode.projector, natCard_toStabCode, sum_toStabCode]
  have hZ : (zStabPart C).C_Z = C.C_Z := rfl
  have hX : (zStabPart C).C_X = ⊥ := rfl
  rw [hZ, hX, filter_mem_bot]
  simp only [Finset.sum_singleton, GenPauli.ofX_zero, mul_one]
  rw [show Nat.card (⊥ : LinearCode F2 ι) = 1 by simp, mul_one]

omit [DecidableEq ι] in
private theorem natCard_dual_eq (C₂ : LinearCode F2 ι) :
    Nat.card C₂.dual = 2 ^ (Fintype.card ι - finrank F2 C₂) := by
  classical
  have h := LinearCode.finrank_dual_add_finrank C₂
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2), ZMod.card]
  congr 1
  omega

open scoped Classical in
/-- **Eq. (5.5)** with the book's normalization (Gottesman, §5.1.3): for the CSS code of
`[n, k₁]` and `[n, k₂]` codes `C₁ ⊇ C₂⊥`,
`Π₂ = 2^{-(n-k₂)} ∑_{x ∈ C₂⊥} P_x`. -/
theorem projector_xStabPart_ofDualLe (C₁ C₂ : LinearCode F2 ι) (h : C₂.dual ≤ C₁) :
    (ofDualLe C₁ C₂ h).xStabPart.toStabCode.projector =
      ((2 : ℂ) ^ (Fintype.card ι - finrank F2 C₂))⁻¹ •
        ∑ x ∈ univ.filter (· ∈ C₂.dual), Pauli.toMatrix (Pauli.ofX x) := by
  rw [projector_xStabPart, ofDualLe_C_X, natCard_dual_eq]
  push_cast
  rfl

open scoped Classical in
/-- `Π₁` projects onto the span of the codewords of `C₁ = C.C_Z.dual` (Gottesman, §5.1.3):
`Π₁ |y⟩ = |y⟩` for `y ∈ C₁` and `Π₁ |y⟩ = 0` otherwise. -/
theorem projector_zStabPart_mulVec_single (C : CSSCode ι) (y : ι → F2) :
    C.zStabPart.toStabCode.projector *ᵥ Pi.single y 1 =
      if y ∈ C.C_Z.dual then Pi.single y 1 else 0 := by
  classical
  have hcard : (Nat.card C.C_Z : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card C.C_Z := Nat.card_pos_iff.2 ⟨⟨0, C.C_Z.zero_mem⟩, inferInstance⟩
    exact_mod_cast hpos.ne'
  have hchar : ∑ v : ι → F2, (if v ∈ C.C_Z then (-1 : ℂ) ^ (v ⬝ᵥ y).val else 0) =
      if y ∈ C.C_Z.dual then (Nat.card C.C_Z : ℂ) else 0 := by
    rw [← Finset.sum_filter]
    convert LinearCode.sum_neg_one_pow_dotProduct (R := ℂ) C.C_Z y
  ext t
  rw [projector_zStabPart, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  simp only [Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero,
    show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]
  by_cases hty : t = y
  · subst hty
    simp only [↓reduceIte]
    rw [Finset.sum_filter, hchar]
    split_ifs
    · rw [inv_mul_cancel₀ hcard, Pi.single_eq_same]
    · simp
  · simp only [hty, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    split_ifs <;> simp [hty]

/-- **Eq. (5.6)** (Gottesman, §5.1.3): `Π₂ |u⟩ = |C₂⊥|⁻¹ |u + C₂⊥⟩`, so applying `Π₂` to a
basis state gives, up to normalization, the coset state `∑_{v ∈ C₂⊥} |u + v⟩`. -/
theorem projector_xStabPart_mulVec_single (C : CSSCode ι) (u : ι → F2) :
    C.xStabPart.toStabCode.projector *ᵥ Pi.single u 1 =
      (Nat.card C.C_X : ℂ)⁻¹ • C.cosetState u := by
  classical
  ext y
  rw [projector_xStabPart, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase,
    zero_dotProduct, show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl,
    pow_zero, mul_one, cosetState]
  have hiff : ∀ x : ι → F2, (y = u + x ↔ x = y - u) := fun x => by
    constructor
    · rintro rfl; abel
    · rintro rfl; abel
  simp only [hiff]
  rw [Finset.sum_ite_eq']
  simp

open scoped Classical in
/-- **The factorization `Π = Π₁ Π₂`** (Gottesman, §5.1.3): the projector onto the code space of
a CSS code is the product of the projector `Π₁` onto the `+1` eigenspace of the `Z`-type
generators and the projector `Π₂` onto the `+1` eigenspace of the `X`-type generators. -/
theorem projector_toStabCode_eq_mul (C : CSSCode ι) :
    C.toStabCode.projector =
      C.zStabPart.toStabCode.projector * C.xStabPart.toStabCode.projector := by
  classical
  rw [projector_zStabPart, projector_xStabPart, StabCode.projector, natCard_toStabCode,
    sum_toStabCode, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul_sum]
  simp only [map_mul]
  congr 1
  push_cast
  rw [mul_inv]

/-- A stabilizer projector is Hermitian. -/
private theorem conjTranspose_projector (S : StabCode ι) : S.projectorᴴ = S.projector := by
  rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]

/-- The two projectors of a CSS code commute: `Π = Π₂ Π₁` as well as `Π₁ Π₂` (Gottesman,
§5.1.3). -/
theorem projector_toStabCode_eq_mul' (C : CSSCode ι) :
    C.toStabCode.projector =
      C.xStabPart.toStabCode.projector * C.zStabPart.toStabCode.projector := by
  have h := congrArg Matrix.conjTranspose (projector_toStabCode_eq_mul C)
  rwa [Matrix.conjTranspose_mul, conjTranspose_projector, conjTranspose_projector,
    conjTranspose_projector] at h

open scoped Classical in
/-- The code space of a CSS code is spanned by the images under `Π = Π₂ Π₁` of the basis states
(Gottesman, §5.1.3): `Π₁` passes exactly the codewords `u` of `C₁ = C.C_Z.dual`, and `Π` sends
such a codeword to the coset state `|C₂⊥|⁻¹ |u + C₂⊥⟩`. -/
theorem projector_toStabCode_mulVec_single (C : CSSCode ι) (u : ι → F2) :
    C.toStabCode.projector *ᵥ Pi.single u 1 =
      if u ∈ C.C_Z.dual then (Nat.card C.C_X : ℂ)⁻¹ • C.cosetState u else 0 := by
  rw [projector_toStabCode_eq_mul', ← Matrix.mulVec_mulVec, projector_zStabPart_mulVec_single]
  split_ifs
  · exact projector_xStabPart_mulVec_single C u
  · exact Matrix.mulVec_zero _

/-- The distinct coset states `|u + C₂⊥⟩`, `u ∈ C₁`, are linearly independent (Gottesman,
§5.1.3, eq. (5.7)). -/
theorem linearIndepOn_cosetState (C : CSSCode ι) :
    LinearIndepOn ℂ id (C.cosetState '' (C.C_Z.dual : Set (ι → F2))) := by
  classical
  have hcard : (Nat.card C.C_X : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card C.C_X := Nat.card_pos_iff.2 ⟨⟨0, C.C_X.zero_mem⟩, inferInstance⟩
    exact_mod_cast hpos.ne'
  have horth : ∀ a ∈ C.cosetState '' (C.C_Z.dual : Set (ι → F2)),
      ∀ b ∈ C.cosetState '' (C.C_Z.dual : Set (ι → F2)),
      star a ⬝ᵥ b = if a = b then (Nat.card C.C_X : ℂ) else 0 := by
    rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩
    split_ifs with hab
    · rw [hab, star_cosetState_dotProduct_self]
    · exact star_cosetState_dotProduct_eq_zero fun h => hab (cosetState_eq_of_sub_mem h)
  rw [LinearIndepOn, linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun w => star (i : (ι → F2) → ℂ) ⬝ᵥ w) hg
  simp only [id, dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h
  rw [Finset.sum_eq_single i] at h
  · rw [horth _ i.property _ i.property, ite_eq_left rfl] at h
    exact (mul_eq_zero.1 h).resolve_right hcard
  · intro j _ hji
    rw [horth _ i.property _ j.property, ite_eq_right fun h => hji (Subtype.ext h.symm), mul_zero]
  · intro hni
    exact absurd hi hni

/-- **The count of coset states** (Gottesman, §5.1.3): there are exactly `2^k` distinct coset
states `|u + C₂⊥⟩`, `u ∈ C₁`, where `2^k` is the dimension of the code space; they form a basis
of it (`span_cosetState_eq_codeSpace`, `linearIndepOn_cosetState`). -/
theorem ncard_cosetState_image (C : CSSCode ι) :
    (C.cosetState '' (C.C_Z.dual : Set (ι → F2))).ncard = 2 ^ C.toStabCode.numLogical := by
  rw [← finrank_span_set_eq_ncard C.linearIndepOn_cosetState, span_cosetState_eq_codeSpace,
    StabCode.finrank_codeSpace]

/-- **The count `2^{k₁+k₂-n}`** (Gottesman, §5.1.3): for the CSS code of `[n, k₁]` and
`[n, k₂]` codes `C₁ ⊇ C₂⊥`, the coset states `|u + C₂⊥⟩`, `u ∈ C₁`, take exactly
`2^{k₁+k₂-n}` distinct values, the dimension of the code space. -/
theorem ncard_cosetState_image_ofDualLe (C₁ C₂ : LinearCode F2 ι) (h : C₂.dual ≤ C₁) :
    ((ofDualLe C₁ C₂ h).cosetState '' (C₁ : Set (ι → F2))).ncard =
      2 ^ (finrank F2 C₁ + finrank F2 C₂ - Fintype.card ι) := by
  have hk := numLogical_ofDualLe C₁ C₂ h
  have h1 := ncard_cosetState_image (ofDualLe C₁ C₂ h)
  rw [ofDualLe_C_Z, LinearCode.dual_dual] at h1
  rw [h1]
  congr 1
  omega

end CSSCode
