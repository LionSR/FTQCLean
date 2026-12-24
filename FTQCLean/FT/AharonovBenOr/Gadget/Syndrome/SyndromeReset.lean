/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reset of two syndromes

Fourier frames for the syndrome coordinates, and the simultaneous reset of both syndromes on
arbitrary inputs.
-/

/-!
## Total resetting in a syndrome frame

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

/-!
## Simultaneous coded range for two syndromes

Each reset retains the other syndrome coordinate. In a common joint frame, the two
orders of nonselective reset agree with discarding both syndrome coordinates at once.
We also transport the resulting contract through a unitary basis change.
-/

namespace FTQCLean.AharonovBenOr.JointSyndromeReset

open TotalSyndromeReset
open scoped BigOperators ComplexOrder Matrix Kronecker

section Coordinate

variable {L X Z I : Type*} (e : L × (X × Z) ≃ I)

/-- Treat the second syndrome as part of the retained index. -/
def firstFrame : (L × Z) × X ≃ I where
  toFun x := e (x.1.1, x.2, x.1.2)
  invFun i := (((e.symm i).1, (e.symm i).2.2), (e.symm i).2.1)
  left_inv := by rintro ⟨⟨l, z⟩, x⟩; simp
  right_inv i := e.apply_symm_apply i

/-- Treat the first syndrome as part of the retained index. -/
def secondFrame : (L × X) × Z ≃ I where
  toFun x := e (x.1.1, x.1.2, x.2)
  invFun i := (((e.symm i).1, (e.symm i).2.1), (e.symm i).2.2)
  left_inv := by rintro ⟨⟨l, x⟩, z⟩; simp
  right_inv i := e.apply_symm_apply i

@[simp] theorem firstFrame_apply (l : L) (x : X) (z : Z) :
    firstFrame e ((l, z), x) = e (l, x, z) := rfl

@[simp] theorem secondFrame_apply (l : L) (x : X) (z : Z) :
    secondFrame e ((l, x), z) = e (l, x, z) := rfl

variable [Fintype X] [Fintype Z]

omit [Fintype Z] in
open Classical in
theorem first_apply (ρ : Matrix I I ℂ) (a x y : X) (u v : Z) (i j : L) :
    reset (firstFrame e) a ρ (e (i, x, u)) (e (j, y, v)) =
      if x = a ∧ y = a then ∑ t : X, ρ (e (i, t, u)) (e (j, t, v)) else 0 := by
  change reset (firstFrame e) a ρ (firstFrame e ((i, u), x))
    (firstFrame e ((j, v), y)) = _
  rw [reset, encode_apply, decode_apply]
  rfl

omit [Fintype X] in
open Classical in
theorem second_apply (ρ : Matrix I I ℂ) (b u v : Z) (x y : X) (i j : L) :
    reset (secondFrame e) b ρ (e (i, x, u)) (e (j, y, v)) =
      if u = b ∧ v = b then ∑ t : Z, ρ (e (i, x, t)) (e (j, y, t)) else 0 := by
  change reset (secondFrame e) b ρ (secondFrame e ((i, x), u))
    (secondFrame e ((j, y), v)) = _
  rw [reset, encode_apply, decode_apply]
  rfl

open Classical in
theorem both_apply (ρ : Matrix I I ℂ) (a x y : X) (b u v : Z) (i j : L) :
    reset e (a, b) ρ (e (i, x, u)) (e (j, y, v)) =
      if (x, u) = (a, b) ∧ (y, v) = (a, b) then
        ∑ t : X, ∑ s : Z, ρ (e (i, t, s)) (e (j, t, s)) else 0 := by
  rw [reset, encode_apply, decode_apply]
  congr 1
  exact Fintype.sum_prod_type (fun p : X × Z => ρ (e (i, p)) (e (j, p)))

/-- Resetting the first report and then the second preserves the full
logical block summed over *all* joint reports. No probability factorization is used. -/
theorem second_first (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (secondFrame e) b (reset (firstFrame e) a ρ) = reset e (a, b) ρ := by
  classical
  ext i j
  obtain ⟨⟨i, x, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j, y, v⟩, rfl⟩ := e.surjective j
  rw [second_apply, both_apply]
  simp only [first_apply, Prod.mk.injEq]
  have hcomm : (∑ z : Z, ∑ x : X, ρ (e (i, x, z)) (e (j, x, z))) =
      ∑ x : X, ∑ z : Z, ρ (e (i, x, z)) (e (j, x, z)) := Finset.sum_comm
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    by_cases hu : u = b <;> by_cases hv : v = b <;>
    simp [hx, hy, hu, hv, hcomm]

theorem first_second (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (firstFrame e) a (reset (secondFrame e) b ρ) = reset e (a, b) ρ := by
  classical
  ext i j
  obtain ⟨⟨i, x, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j, y, v⟩, rfl⟩ := e.surjective j
  rw [first_apply, both_apply]
  simp only [second_apply, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    by_cases hu : u = b <;> by_cases hv : v = b <;>
    simp [hx, hy, hu, hv]

theorem commute (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (firstFrame e) a (reset (secondFrame e) b ρ) =
      reset (secondFrame e) b (reset (firstFrame e) a ρ) := by
  rw [first_second, second_first]

/-- In particular, the two-stage result on arbitrary entangled input is a
logical-reference density operator in the joint target sector. -/
theorem joint_codedRange_twoStage {R : Type*} [Fintype L] [Fintype I] [Fintype R]
    (a : X) (b : Z) (ρ : Matrix (I × R) (I × R) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      reset (secondFrame (withReference e)) b (reset (firstFrame (withReference e)) a ρ) =
        encode (withReference e) (a, b) σ := by
  rw [second_first]
  exact joint_codedRange e (a, b) ρ hp ht

end Coordinate

section Physical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An orthonormal frame is allowed to be a genuine basis change, not a
permutation of the computational basis. -/
structure OrthonormalFrame (I : Type*) [Fintype I] [DecidableEq I] where
  matrix : Matrix I I ℂ
  adjoint_mul : matrixᴴ * matrix = 1
  mul_adjoint : matrix * matrixᴴ = 1

namespace OrthonormalFrame

variable (U : OrthonormalFrame I)

def intoCoordinates (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  U.matrixᴴ * ρ * U.matrix

def fromCoordinates (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  U.matrix * ρ * U.matrixᴴ

@[simp] theorem into_from (ρ : Matrix I I ℂ) :
    U.intoCoordinates (U.fromCoordinates ρ) = ρ := by
  unfold intoCoordinates fromCoordinates
  calc
    U.matrixᴴ * (U.matrix * ρ * U.matrixᴴ) * U.matrix =
        (U.matrixᴴ * U.matrix) * ρ * (U.matrixᴴ * U.matrix) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [U.adjoint_mul, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem from_into (ρ : Matrix I I ℂ) :
    U.fromCoordinates (U.intoCoordinates ρ) = ρ := by
  unfold intoCoordinates fromCoordinates
  calc
    U.matrix * (U.matrixᴴ * ρ * U.matrix) * U.matrixᴴ =
        (U.matrix * U.matrixᴴ) * ρ * (U.matrix * U.matrixᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [U.mul_adjoint, Matrix.one_mul, Matrix.mul_one]

theorem into_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (U.intoCoordinates ρ).PosSemidef :=
  h.conjTranspose_mul_mul_same U.matrix

theorem from_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (U.fromCoordinates ρ).PosSemidef := by
  simpa [fromCoordinates] using h.conjTranspose_mul_mul_same U.matrixᴴ

@[simp] theorem trace_into (ρ : Matrix I I ℂ) : (U.intoCoordinates ρ).trace = ρ.trace := by
  rw [intoCoordinates, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.mul_adjoint,
    Matrix.one_mul]

@[simp] theorem trace_from (ρ : Matrix I I ℂ) : (U.fromCoordinates ρ).trace = ρ.trace := by
  rw [fromCoordinates, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.adjoint_mul,
    Matrix.one_mul]

variable {L S X Z : Type*} [Fintype S]

/-- Conjugate the coordinate reset into the physical basis. -/
noncomputable def physicalReset (e : L × S ≃ I) (a : S) (ρ : Matrix I I ℂ) :
    Matrix I I ℂ :=
  U.fromCoordinates (reset e a (U.intoCoordinates ρ))

theorem physical_posSemidef [Finite L] (e : L × S ≃ I) (a : S)
    {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) : (U.physicalReset e a ρ).PosSemidef :=
  U.from_posSemidef (reset_posSemidef e a (U.into_posSemidef h))

@[simp] theorem trace_physical [Finite L] (e : L × S ≃ I) (a : S) (ρ : Matrix I I ℂ) :
    (U.physicalReset e a ρ).trace = ρ.trace := by
  simp [physicalReset]

@[simp] theorem physical_onFrame (e : L × S ≃ I) (a b : S) (ρ : Matrix L L ℂ) :
    U.physicalReset e a (U.fromCoordinates (encode e b ρ)) =
      U.fromCoordinates (encode e a ρ) := by
  simp [physicalReset]

variable [Fintype X] [Fintype Z]

theorem physical_second_first (e : L × (X × Z) ≃ I) (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    U.physicalReset (secondFrame e) b (U.physicalReset (firstFrame e) a ρ) =
      U.physicalReset e (a, b) ρ := by
  simp [physicalReset, second_first]

theorem physical_first_second (e : L × (X × Z) ≃ I) (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    U.physicalReset (firstFrame e) a (U.physicalReset (secondFrame e) b ρ) =
      U.physicalReset e (a, b) ρ := by
  simp [physicalReset, first_second]

theorem physical_codedRange [Fintype L] (e : L × (X × Z) ≃ I) (a : X) (b : Z)
    (ρ : Matrix I I ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix L L ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      U.physicalReset (secondFrame e) b (U.physicalReset (firstFrame e) a ρ) =
        U.fromCoordinates (encode e (a, b) σ) := by
  refine ⟨decode e (U.intoCoordinates ρ), decode_posSemidef e (U.into_posSemidef hp), ?_, ?_⟩
  · rwa [trace_decode, trace_into]
  · rw [physical_second_first]
    rfl

/-- The same physical basis change with identity on an untouched reference. -/
def onReference (R : Type*) [Fintype R] [DecidableEq R] : OrthonormalFrame (I × R) where
  matrix := U.matrix ⊗ₖ (1 : Matrix R R ℂ)
  adjoint_mul := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, U.adjoint_mul, Matrix.one_mul, Matrix.one_kronecker_one]
  mul_adjoint := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, U.mul_adjoint, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The physical joint-settling contract holds on arbitrary data-reference
states, with the basis change tensored by identity rather than chosen anew. -/
theorem physical_jointReference {R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (e : L × (X × Z) ≃ I) (a : X) (b : Z)
    (ρ : Matrix (I × R) (I × R) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      (U.onReference R).physicalReset (secondFrame (withReference e)) b
        ((U.onReference R).physicalReset (firstFrame (withReference e)) a ρ) =
        (U.onReference R).fromCoordinates (encode (withReference e) (a, b) σ) :=
  (U.onReference R).physical_codedRange (withReference e) a b ρ hp ht

end OrthonormalFrame

end Physical

end FTQCLean.AharonovBenOr.JointSyndromeReset

/-!
## Fourier frames for a split syndrome coordinate

A square character table with distinct columns is normalized to a unitary.
A partial Fourier transform acts on the shift-syndrome coordinate while
leaving the logical and the diagonal-syndrome coordinates unchanged.
-/

namespace FTQCLean.AharonovBenOr.CharacterSyndromeFrame

open JointSyndromeReset
open scoped BigOperators Matrix Kronecker ComplexOrder

variable {T : Type*} [AddCommGroup T]

/-- A square set of distinct unit-modulus characters of the translation coordinate. -/
structure CharacterTable (T : Type*) [AddCommGroup T] where
  value : T → T → ℂ
  value_add : ∀ r s j, value (r + s) j = value r j * value s j
  value_unit : ∀ r j, star (value r j) * value r j = 1
  separates : ∀ {i j}, i ≠ j → ∃ r, value r i ≠ value r j

namespace CharacterTable

variable (C : CharacterTable T)

theorem value_ne_zero (r j : T) : C.value r j ≠ 0 := by
  intro h
  simpa [h] using C.value_unit r j

@[simp] theorem value_zero (j : T) : C.value 0 j = 1 := by
  have hm : 1 * C.value 0 j = C.value 0 j * C.value 0 j := by
    simpa only [one_mul, zero_add] using C.value_add 0 0 j
  exact (mul_right_cancel₀ (C.value_ne_zero 0 j) hm).symm

theorem overlap_add (r s i j : T) :
    star (C.value (r + s) i) * C.value (r + s) j =
      (star (C.value r i) * C.value r j) * (star (C.value s i) * C.value s j) := by
  simp only [C.value_add, star_mul]
  ring

theorem overlap_ne_one {i j r : T} (h : C.value r i ≠ C.value r j) :
    star (C.value r i) * C.value r j ≠ 1 := by
  intro h1
  have he : C.value r i * (star (C.value r i) * C.value r j) = C.value r j := by
    rw [← mul_assoc, mul_comm (C.value r i) (star (C.value r i)), C.value_unit, one_mul]
  rw [h1, mul_one] at he
  exact h he

variable [Fintype T] [DecidableEq T]

/-- Orthogonality uses translation of the finite sum by a distinguishing coordinate. -/
theorem overlap_sum (i j : T) :
    (∑ r : T, star (C.value r i) * C.value r j) =
      if i = j then (Fintype.card T : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    calc
      (∑ r : T, star (C.value r i) * C.value r i) = ∑ _r : T, (1 : ℂ) :=
        Finset.sum_congr rfl (fun r _ => C.value_unit r i)
      _ = _ := by simp
  · obtain ⟨d, hd⟩ := C.separates hij
    let f : T → ℂ := fun r => star (C.value r i) * C.value r j
    have hs : ∑ r : T, f r = f d * ∑ r : T, f r := by
      calc
        ∑ r : T, f r = ∑ r : T, f (d + r) :=
          (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun _ => rfl)).symm
        _ = ∑ r : T, f d * f r := by
          exact Finset.sum_congr rfl (fun r _ => C.overlap_add d r i j)
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [ite_eq_right hij]
    change (∑ r : T, f r) = 0
    by_contra hh
    have he : (1 : ℂ) * (∑ r : T, f r) = f d * (∑ r : T, f r) := by
      simpa only [one_mul] using hs
    exact C.overlap_ne_one hd (mul_right_cancel₀ hh he).symm

/-- Normalize by the inverse square root of the number of coordinates. -/
noncomputable def scale (T : Type*) [Fintype T] : ℂ :=
  ((Real.sqrt (Fintype.card T : ℝ))⁻¹ : ℝ)

theorem scale_norm (T : Type*) [Fintype T] [Nonempty T] :
    star (scale T) * scale T * (Fintype.card T : ℂ) = 1 := by
  have h : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : Real.sqrt (Fintype.card T : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  unfold scale
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  norm_cast
  field_simp
  exact (Real.sq_sqrt h.le).symm

/-- The columns use the positive character convention. -/
noncomputable def fourier : Matrix T T ℂ :=
  Matrix.of fun r j => scale T * C.value r j

theorem fourier_adjoint_mul : C.fourierᴴ * C.fourier = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, fourier, Matrix.of_apply, star_mul]
  calc
    ∑ r : T, (star (C.value r i) * star (scale T)) * (scale T * C.value r j) =
        ∑ r : T, (star (scale T) * scale T) * (star (C.value r i) * C.value r j) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (star (scale T) * scale T) * (if i = j then (Fintype.card T : ℂ) else 0) := by
      rw [← Finset.mul_sum, C.overlap_sum]
    _ = _ := by
      split
      · exact scale_norm T
      · exact mul_zero _

noncomputable def frame : OrthonormalFrame T where
  matrix := C.fourier
  adjoint_mul := C.fourier_adjoint_mul
  mul_adjoint := mul_eq_one_comm.mp C.fourier_adjoint_mul

omit [DecidableEq T] in
/-- Pullback by positive translation uses the positive phase convention. -/
theorem fourier_add (r d j : T) :
    C.fourier (r + d) j = C.value d j * C.fourier r j := by
  simp only [fourier, Matrix.of_apply, C.value_add]
  ring

omit [DecidableEq T] in
theorem fourier_active_shift (r d j : T) :
    C.fourier (r - d) j = C.value (-d) j * C.fourier r j := by
  simpa only [sub_eq_add_neg] using C.fourier_add r (-d) j

end CharacterTable

section Product

variable {L Z I : Type*} [Finite L] [Finite Z] [Fintype I]
  [DecidableEq L] [DecidableEq Z] [DecidableEq I] [Fintype T]

variable (e : L × (Z × T) ≃ I) (C : CharacterTable T)

private def flat : (L × Z) × T ≃ I :=
  (Equiv.prodAssoc L Z T).trans e

private theorem reindex_mul_eq_one {M : Type*} [Fintype M] [DecidableEq M]
    (q : M ≃ I) (A B : Matrix M M ℂ) (h : A * B = 1) :
    Matrix.reindex q q A * Matrix.reindex q q B = 1 := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ q
  change f A * f B = 1
  rw [← map_mul, h, map_one]

/-- Fourier-transform just the shift coordinate in the physical register. -/
noncomputable def partialFrame : OrthonormalFrame I := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype Z := Fintype.ofFinite Z
  let U : Matrix ((L × Z) × T) ((L × Z) × T) ℂ :=
    (1 : Matrix (L × Z) (L × Z) ℂ) ⊗ₖ C.fourier
  exact {
    matrix := Matrix.reindex (flat e) (flat e) U
    adjoint_mul := by
      rw [Matrix.conjTranspose_reindex]
      apply reindex_mul_eq_one
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, C.fourier_adjoint_mul,
        Matrix.one_kronecker_one]
    mul_adjoint := by
      rw [Matrix.conjTranspose_reindex]
      apply reindex_mul_eq_one
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [show C.fourier * C.fourierᴴ = 1 from C.frame.mul_adjoint, Matrix.one_kronecker_one]
  }

theorem partialFrame_entry (i j : L) (a b : Z) (r s : T) :
    (partialFrame e C).matrix (e (i, a, r)) (e (j, b, s)) =
      if i = j ∧ a = b then C.fourier r s else 0 := by
  change (Matrix.reindex (flat e) (flat e)
    ((1 : Matrix (L × Z) (L × Z) ℂ) ⊗ₖ C.fourier))
    (flat e ((i, a), r)) (flat e ((j, b), s)) = _
  simp [Matrix.reindex_apply, Matrix.one_apply, Prod.mk.injEq]

/-- A shift-translated physical row retains logical and diagonal-report support. -/
theorem partialFrame_active_shift (i j : L) (a b : Z) (r s d : T) :
    (partialFrame e C).matrix (e (i, a, r - d)) (e (j, b, s)) =
      C.value (-d) s * (partialFrame e C).matrix (e (i, a, r)) (e (j, b, s)) := by
  rw [partialFrame_entry, partialFrame_entry, C.fourier_active_shift]
  split <;> simp

/-- Computational-basis observables of the diagonal report stay diagonal after
the partial Fourier transform, including projectors onto any one report. -/
theorem diagonal_intertwine (f : Z → ℂ) :
    Matrix.diagonal (fun p : I => f (e.symm p).2.1) * (partialFrame e C).matrix =
      (partialFrame e C).matrix * Matrix.diagonal (fun p : I => f (e.symm p).2.1) := by
  ext i j
  obtain ⟨⟨l, a, r⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨m, b, s⟩, rfl⟩ := e.surjective j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, partialFrame_entry]
  simp only [Equiv.symm_apply_apply]
  split
  · rename_i h
    rw [h.2, mul_comm]
  · simp

/-- The resulting frame supplies the all-outcomes two-reset range theorem,
with the same physical basis change on the data and identity on the reference. -/
theorem twoReset_codedRange {R : Type*} [Fintype L] [Fintype Z] [Fintype R] [DecidableEq R]
    (a : Z) (b : T) (ρ : Matrix (I × R) (I × R) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      ((partialFrame e C).onReference R).physicalReset (secondFrame
        (TotalSyndromeReset.withReference e)) b
        (((partialFrame e C).onReference R).physicalReset (firstFrame
          (TotalSyndromeReset.withReference e)) a ρ) =
        ((partialFrame e C).onReference R).fromCoordinates
          (TotalSyndromeReset.encode (TotalSyndromeReset.withReference e) (a, b) σ) :=
  (partialFrame e C).physical_jointReference e a b ρ hp ht

end Product

end FTQCLean.AharonovBenOr.CharacterSyndromeFrame
