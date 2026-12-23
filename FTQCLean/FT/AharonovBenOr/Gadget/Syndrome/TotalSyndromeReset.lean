/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Total resetting in a syndrome frame

The input coordinates are a logical label and a syndrome, in an arbitrary chosen
frame. Discarding the syndrome and preparing the neutral one gives a trace-preserving
positive retraction, including after adjoining any untouched finite reference.

The result supplies an algebraic coded-range condition on arbitrary inputs. It does
not supply the physical noisy recovery or spread statement in the threshold proof.
-/

namespace FTQCLean.AharonovBenOr.TotalSyndromeReset

open scoped BigOperators ComplexOrder

section Frame

variable {L S I R : Type*} (e : L × S ≃ I)

/-- Adjoin a reference without changing its label. -/
def withReference : (L × R) × S ≃ I × R where
  toFun x := (e (x.1.1, x.2), x.1.2)
  invFun x := (((e.symm x.1).1, x.2), (e.symm x.1).2)
  left_inv := by
    rintro ⟨⟨l, r⟩, s⟩
    simp
  right_inv := by
    rintro ⟨i, r⟩
    exact Prod.ext (e.apply_symm_apply i) rfl

variable [Fintype S]

/-- A fixed syndrome block retains all logical matrix entries. -/
def extract (ρ : Matrix I I ℂ) (s : S) : Matrix L L ℂ :=
  ρ.submatrix (fun l => e (l, s)) (fun l => e (l, s))

/-- Discard the syndrome, summing all the blocks rather than accepting a subset. -/
def decode (ρ : Matrix I I ℂ) : Matrix L L ℂ :=
  ∑ s : S, extract e ρ s

/-- Embed the logical matrix into the chosen physical syndrome sector. -/
noncomputable def encode (s : S) (ρ : Matrix L L ℂ) : Matrix I I ℂ := by
  classical
  exact fun i j =>
    if (e.symm i).2 = s ∧ (e.symm j).2 = s then ρ (e.symm i).1 (e.symm j).1 else 0

/-- Ignore the input report and reset to a fixed output syndrome. -/
noncomputable def reset (s : S) (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  encode e s (decode e ρ)

omit [Fintype S] in
open Classical in
@[simp] theorem encode_apply (s a b : S) (ρ : Matrix L L ℂ) (i j : L) :
    encode e s ρ (e (i, a)) (e (j, b)) = if a = s ∧ b = s then ρ i j else 0 := by
  classical
  simp [encode]

theorem decode_apply (ρ : Matrix I I ℂ) (i j : L) :
    decode e ρ i j = ∑ s : S, ρ (e (i, s)) (e (j, s)) := by
  simp [decode, extract, Matrix.sum_apply]

omit [Fintype S] in
open Classical in
@[simp] theorem extract_encode (s t : S) (ρ : Matrix L L ℂ) :
    extract e (encode e s ρ) t = if t = s then ρ else 0 := by
  classical
  ext i j
  by_cases h : t = s <;> simp [extract, h]

@[simp] theorem decode_encode (s : S) (ρ : Matrix L L ℂ) :
    decode e (encode e s ρ) = ρ := by
  classical
  simp [decode]

@[simp] theorem reset_encode (s t : S) (ρ : Matrix L L ℂ) :
    reset e s (encode e t ρ) = encode e s ρ := by
  simp [reset]

/-- Linearity is on the operator space, not restricted to normalized states. -/
noncomputable def resetLinear (s : S) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun := reset e s
  map_add' ρ τ := by
    classical
    ext i j
    by_cases h : (e.symm i).2 = s ∧ (e.symm j).2 = s
    · simp [reset, encode, h, decode_apply, Finset.sum_add_distrib]
    · simp [reset, encode, h]
  map_smul' c ρ := by
    classical
    ext i j
    by_cases h : (e.symm i).2 = s ∧ (e.symm j).2 = s
    · simp [reset, encode, h, decode_apply, Finset.mul_sum, smul_eq_mul]
    · simp [reset, encode, h]

@[simp] theorem resetLinear_apply (s : S) (ρ : Matrix I I ℂ) :
    resetLinear e s ρ = reset e s ρ := rfl

@[simp] theorem decode_reset (s : S) (ρ : Matrix I I ℂ) :
    decode e (reset e s ρ) = decode e ρ := by
  simp [reset]

@[simp] theorem reset_reset (s t : S) (ρ : Matrix I I ℂ) :
    reset e s (reset e t ρ) = reset e s ρ := by
  simp [reset]

omit [Fintype S] in
theorem extract_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) (s : S) :
    (extract e ρ s).PosSemidef :=
  h.submatrix _

theorem decode_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (decode e ρ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun s _ => extract_posSemidef e h s)

omit [Fintype S] in
/-- The encoding written as a compression of a zero-padded positive matrix. -/
theorem encode_posSemidef [Finite L] (s : S) {ρ : Matrix L L ℂ} (h : ρ.PosSemidef) :
    (encode e s ρ).PosSemidef := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let V : Matrix L I ℂ := Matrix.of fun l i => if e.symm i = (l, s) then 1 else 0
  have he : V.conjTranspose * ρ * V = encode e s ρ := by
    ext i j
    obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective j
    rw [Matrix.mul_apply, encode_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Equiv.symm_apply_apply, Prod.mk.injEq]
    by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy]
  rw [← he]
  exact h.conjTranspose_mul_mul_same V

theorem trace_decode [Fintype L] [Fintype I] (ρ : Matrix I I ℂ) : (decode e ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, decode_apply]
  rw [← Fintype.sum_prod_type (fun p : L × S => ρ (e p) (e p))]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [Fintype S] in
theorem trace_encode [Fintype L] [Fintype I] [Finite S] (s : S) (ρ : Matrix L L ℂ) :
    (encode e s ρ).trace = ρ.trace := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [Matrix.trace, Matrix.trace]
  calc
    ∑ i : I, encode e s ρ i i =
        ∑ p : L × S, encode e s ρ (e p) (e p) :=
      Fintype.sum_equiv e.symm _ _ (by simp)
    _ = ∑ l : L, ∑ t : S, if t = s then ρ l l else 0 := by
      rw [Fintype.sum_prod_type]
      simp
    _ = _ := by simp [Matrix.diag]

theorem reset_posSemidef [Finite L] (s : S) {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (reset e s ρ).PosSemidef :=
  encode_posSemidef e s (decode_posSemidef e h)

@[simp] theorem trace_reset [Finite L] [Fintype I] (s : S) (ρ : Matrix I I ℂ) :
    (reset e s ρ).trace = ρ.trace := by
  let : Fintype L := Fintype.ofFinite L
  rw [reset, trace_encode, trace_decode]

/-- Only the declared output sector may have nonzero matrix entries. -/
theorem reset_supported (s : S) (ρ : Matrix I I ℂ) {i j : I}
    (h : (e.symm i).2 ≠ s ∨ (e.symm j).2 ≠ s) : reset e s ρ i j = 0 := by
  classical
  rcases h with h | h <;> simp [reset, encode, h]

/-- For an arbitrary joint input, the logical-reference matrix is a state if the input is.
The reset does not discard the reference or replace correlations by a product. -/
theorem joint_codedRange [Fintype L] [Fintype I] [Fintype R] (s : S) (ρ : Matrix (I × R) (I × R) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      reset (withReference e) s ρ = encode (withReference e) s σ :=
  ⟨decode (withReference e) ρ, decode_posSemidef _ hp, (trace_decode _ _).trans ht, rfl⟩

end Frame

section Additive

variable {A S : Type*} [AddCommGroup A] [AddCommGroup S]
variable (σ : A →+ S) (leader : S → A) (hσ : ∀ s, σ (leader s) = s)

/-- Choose one leader for every syndrome, including those outside the bounded decoder. -/
def cosetFrame : σ.ker × S ≃ A where
  toFun x := x.1.val + leader x.2
  invFun a := (⟨a - leader (σ a), by
    change σ (a - leader (σ a)) = 0
    rw [map_sub, hσ, sub_self]⟩, σ a)
  left_inv := by
    rintro ⟨⟨a, ha⟩, s⟩
    change σ a = 0 at ha
    have hs : σ (a + leader s) = s := by rw [map_add, ha, hσ, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a + leader s - leader (σ (a + leader s)) = a
      rw [hs, add_sub_cancel_right]
    · exact hs
  right_inv a := sub_add_cancel a _

@[simp] theorem cosetFrame_syndrome (a : A) :
    ((cosetFrame σ leader hσ).symm a).2 = σ a := rfl

theorem cosetFrame_zero (h0 : leader 0 = 0) (a : σ.ker) :
    cosetFrame σ leader hσ (a, 0) = a.val := by
  change a.val + leader 0 = a.val
  rw [h0, add_zero]

theorem cosetFrame_eq_add (s : S) (a : σ.ker) :
    cosetFrame σ leader hσ (a, s) = a.val + leader s := rfl

/-- Pull matrix indices back along a uniform additive shift. -/
def shiftMatrix (x : A) (ρ : Matrix A A ℂ) : Matrix A A ℂ :=
  ρ.submatrix (fun a => a - x) (fun a => a - x)

/-- Every selected leader, not merely a low-weight one, moves the neutral sector
to its own sector without changing logical entries. -/
theorem shift_encode_zero (h0 : leader 0 = 0) (s : S) (ρ : Matrix σ.ker σ.ker ℂ) :
    shiftMatrix (leader s) (encode (cosetFrame σ leader hσ) 0 ρ) =
      encode (cosetFrame σ leader hσ) s ρ := by
  ext i j
  obtain ⟨⟨a, t⟩, rfl⟩ := (cosetFrame σ leader hσ).surjective i
  obtain ⟨⟨b, u⟩, rfl⟩ := (cosetFrame σ leader hσ).surjective j
  let e := cosetFrame σ leader hσ
  have ht : σ (e (a, t) - leader s) = t - s := by
    rw [map_sub, hσ]
    exact congrArg (fun p : σ.ker × S => p.2 - s) (e.symm_apply_apply (a, t))
  have hu : σ (e (b, u) - leader s) = u - s := by
    rw [map_sub, hσ]
    exact congrArg (fun p : σ.ker × S => p.2 - s) (e.symm_apply_apply (b, u))
  change encode e 0 ρ (e (a, t) - leader s) (e (b, u) - leader s) =
    encode e s ρ (e (a, t)) (e (b, u))
  by_cases ha : t = s <;> by_cases hb : u = s
  · subst t
    subst u
    have hh (c : σ.ker) : e (c, s) - leader s = e (c, 0) := by
      change c.val + leader s - leader s = e (c, 0)
      rw [add_sub_cancel_right, cosetFrame_zero σ leader hσ h0]
    simp [hh]
  · simp [encode, e, ht, hu, hb, sub_eq_zero]
  · simp [encode, e, ht, hu, ha, sub_eq_zero]
  · simp [encode, e, ht, hu, ha, sub_eq_zero]

theorem reset_shift_encode_zero [Fintype S] (h0 : leader 0 = 0) (s : S)
    (ρ : Matrix σ.ker σ.ker ℂ) :
    reset (cosetFrame σ leader hσ) 0
      (shiftMatrix (leader s) (encode (cosetFrame σ leader hσ) 0 ρ)) =
        encode (cosetFrame σ leader hσ) 0 ρ := by
  rw [shift_encode_zero σ leader hσ h0, reset_encode]

/-- The residual of an arbitrary shift after subtracting the selected leader is
a logical translation in the kernel, not necessarily zero. -/
def residual (x : A) : σ.ker :=
  ⟨x - leader (σ x), by
    change σ (x - leader (σ x)) = 0
    rw [map_sub, hσ, sub_self]⟩

/-- An arbitrary additive shift of a neutral word is in the recorded sector, with
exactly its coset residual acting on the logical matrix. -/
theorem shift_encode_residual (h0 : leader 0 = 0) (x : A) (ρ : Matrix σ.ker σ.ker ℂ) :
    shiftMatrix x (encode (cosetFrame σ leader hσ) 0 ρ) =
      encode (cosetFrame σ leader hσ) (σ x)
        (shiftMatrix (residual σ leader hσ x) ρ) := by
  ext i j
  let e := cosetFrame σ leader hσ
  obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, u⟩, rfl⟩ := e.surjective j
  have hs (c : σ.ker) (v : S) : σ (e (c, v) - x) = v - σ x := by
    rw [map_sub]
    exact congrArg (fun p : σ.ker × S => p.2 - σ x) (e.symm_apply_apply (c, v))
  change encode e 0 ρ (e (a, t) - x) (e (b, u) - x) =
    encode e (σ x) (shiftMatrix (residual σ leader hσ x) ρ) (e (a, t)) (e (b, u))
  by_cases ha : t = σ x <;> by_cases hb : u = σ x
  · subst t
    subst u
    have hh (c : σ.ker) : e (c, σ x) - x = e (c - residual σ leader hσ x, 0) := by
      rw [cosetFrame_zero σ leader hσ h0]
      change c.val + leader (σ x) - x = c.val - (x - leader (σ x))
      abel
    simp [hh, shiftMatrix]
  · simp [encode, e, hs, hb, sub_eq_zero]
  · simp [encode, e, hs, ha, sub_eq_zero]
  · simp [encode, e, hs, ha, sub_eq_zero]

theorem reset_shift_encode_residual [Fintype S] (h0 : leader 0 = 0) (x : A)
    (ρ : Matrix σ.ker σ.ker ℂ) :
    reset (cosetFrame σ leader hσ) 0
      (shiftMatrix x (encode (cosetFrame σ leader hσ) 0 ρ)) =
        encode (cosetFrame σ leader hσ) 0 (shiftMatrix (residual σ leader hσ x) ρ) := by
  rw [shift_encode_residual σ leader hσ h0, reset_encode]

end Additive

end FTQCLean.AharonovBenOr.TotalSyndromeReset
