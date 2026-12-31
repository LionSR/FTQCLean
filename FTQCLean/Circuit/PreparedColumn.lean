/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordedGram
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Rectangular preparations represented on a certified blank wire

A family of prepared columns is complete on its true singleton input.
Its square representation instead has the effect of a rank-one
projector onto the designated blank value. This distinction matters
when combining initialization with physical addressed continuations.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.CircuitGram

variable {A B C D : Type}

/-- Select the certified blank input without inventing an action on
any other input basis state. -/
def blankRow [DecidableEq D] (z : D) : Matrix PUnit D ℂ :=
  Matrix.of fun _ x => if x = z then 1 else 0

theorem blankRow_gram [DecidableEq D] (z : D) :
    (blankRow z)ᴴ * blankRow z = Matrix.single z z (1 : ℂ) := by
  ext x y
  by_cases hx : x = z
  · subst x
    simp [blankRow, ← Matrix.diagonal_single, Matrix.mul_apply, Matrix.diagonal_apply, eq_comm]
  · simp [blankRow, ← Matrix.diagonal_single, Matrix.mul_apply, Matrix.diagonal_apply, hx]

/-- A rectangular preparation fills only the designated blank column. -/
noncomputable abbrev blankFamily [DecidableEq D] (K : KrausFamily PUnit D) (z : D) :
    KrausFamily D D :=
  KrausFamily.precomp K (blankRow z)

theorem blankFamily_entry [DecidableEq D] (K : KrausFamily PUnit D) (z : D)
    (i : K.Index) (x y : D) :
    (blankFamily K z).op i x y = if y = z then K.op i x PUnit.unit else 0 := by
  change (K.op i * blankRow z) x y = _
  by_cases h : y = z <;> simp [Matrix.mul_apply, blankRow, h]

/-- Ideal preparation of the designated blank is just its projector
when viewed as a square operator on a preexisting index. -/
theorem blankFamily_prepare_op [DecidableEq D] (z : D)
    (i : (KrausFamily.prepare z).Index) :
    (blankFamily (KrausFamily.prepare z) z).op i = Matrix.single z z (1 : ℂ) := by
  have h : (KrausFamily.prepare z).op i = (blankRow z)ᴴ := by
    ext x y
    cases y
    change Matrix.single z () (1 : ℂ) x () = star (blankRow z () x)
    by_cases hx : x = z
    · subst x
      simp [blankRow]
    · simp [blankRow, hx, Ne.symm hx]
  change (KrausFamily.prepare z).op i * blankRow z = _
  rw [h, blankRow_gram]

/-- Complete preparation families need only be normalized in sum:
no individual environmental alternative must have norm one. -/
theorem blankFamily_effect [Fintype D] [DecidableEq D] {K : KrausFamily PUnit D}
    (hK : K.IsTP) (z : D) : (blankFamily K z).effect = Matrix.single z z (1 : ℂ) := by
  rw [KrausFamily.effect_precomp, KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.mul_one,
    blankRow_gram]

/-- A valid initializer is not a square trace-preserving operation
if the ambient register has any nonblank basis state. -/
theorem blankFamily_isTP_iff [Fintype D] [DecidableEq D] {K : KrausFamily PUnit D}
    (hK : K.IsTP) (z : D) : (blankFamily K z).IsTP ↔ ∀ a : D, a = z := by
  rw [KrausFamily.isTP_iff_effect_eq_one, blankFamily_effect hK]
  constructor
  · intro h a
    by_contra ha
    have h' := congrFun (congrFun h a) a
    simp [← Matrix.diagonal_single, ha] at h'
  · intro h
    ext a b
    simp [← Matrix.diagonal_single, Matrix.diagonal_apply, Matrix.one_apply, h a]

/-- An addressed blank projector fixes precisely the known-blank
columns, independently of all spectator coordinates. -/
theorem placeAt_blank_column {S : Type} [Fintype S] [DecidableEq S] [DecidableEq D]
    (s : S) (z : D) (y x : S → D) (hx : x s = z) :
    ManyBody.placeAt (X := fun _ : S => D) s (Matrix.single z z (1 : ℂ)) y x =
      (1 : Matrix (S → D) (S → D) ℂ) y x := by
  rw [← ManyBody.placeAt_one (X := fun _ : S => D) s]
  simp only [ManyBody.placeAt_apply, ← Matrix.diagonal_single, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases h : y s = x s
  · simp [h, hx]
  · simp [h]

/-- Entrywise control at the real allocated columns suffices to fix
the rectangular embedding; no claim on other columns is needed. -/
theorem fixes_basisInclusion [Fintype D] [DecidableEq D]
    (M : Matrix D D ℂ) (e : A ↪ D)
    (hM : ∀ y x, M y (e x) = (1 : Matrix D D ℂ) y (e x)) :
    M * Matrix.basisInclusion e = Matrix.basisInclusion e := by
  ext y x
  exact (Matrix.mul_basisInclusion_apply e M y x).trans (hM y x)

/-- Append a deterministic isometry without losing the earlier
environment index or the underlying conditional effects. -/
noncomputable abbrev followMatrix [Fintype B] (K : KrausFamily A B) (U : Matrix C B ℂ) :
    KrausFamily A C :=
  FTQCLean.RecordedKraus.replaceOps K fun i => U * K.op i

theorem followMatrix_effect [Fintype B] [Fintype C] [DecidableEq B]
    (K : KrausFamily A B) {U : Matrix C B ℂ} (hU : Uᴴ * U = 1) :
    (followMatrix K U).effect = K.effect := by
  apply FTQCLean.RecordedKraus.replaceOps_effect
  intro i
  rw [gram_mul, hU, Matrix.mul_one]

/-- A square family with restricted input support can nevertheless
be complete after a physical prefix whose image it supports. -/
theorem precomp_isTP_of_effect_fixes [Fintype B] [Fintype C] [DecidableEq A]
    (K : KrausFamily B C) (V : Matrix B A ℂ) (hV : Vᴴ * V = 1)
    (hK : K.effect * V = V) : (KrausFamily.precomp K V).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_precomp, Matrix.mul_assoc, hK, hV]

/-- Physical placement in a homogeneous register preserves products,
sums and the identity, including on states outside the blank input. -/
noncomputable def addressedHom {S : Type} [Fintype S] [DecidableEq S] [Fintype D]
    [DecidableEq D] (s : S) : Matrix D D ℂ →+* Matrix (S → D) (S → D) ℂ where
  toFun := ManyBody.placeAt (X := fun _ : S => D) s
  map_zero' := by
    ext y x
    simp [ManyBody.placeAt_apply]
  map_one' := ManyBody.placeAt_one (X := fun _ : S => D) s
  map_add' := ManyBody.placeAt_add (X := fun _ : S => D) s
  map_mul' := fun E F => ManyBody.placeAt_mul (X := fun _ : S => D) s E F

theorem addressedHom_star {S : Type} [Fintype S] [DecidableEq S] [Fintype D]
    [DecidableEq D] (s : S) (E : Matrix D D ℂ) :
    addressedHom s Eᴴ = (addressedHom s E)ᴴ :=
  ManyBody.placeAt_conjTranspose (X := fun _ : S => D) s E

/-- Carry a live left factor through a right-side matrix program. -/
noncomputable def rightTensorHom (A : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] : Matrix B B ℂ →+* Matrix (A × B) (A × B) ℂ where
  toFun := fun E => (1 : Matrix A A ℂ) ⊗ₖ E
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' := Matrix.kronecker_add _
  map_mul' := fun E F => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rightTensorHom_star (A : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : Matrix B B ℂ) :
    rightTensorHom A Eᴴ = (rightTensorHom A E)ᴴ := by
  change _ = ((1 : Matrix A A ℂ) ⊗ₖ E)ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

/-- Tensor the identity on any left spectator. The quantum state of the
spectator need not factor from the channel input. -/
noncomputable abbrev withLeftIdentity (S : Type) [DecidableEq S] (K : KrausFamily A B) :
    KrausFamily (S × A) (S × B) :=
  ⟨K.Index, fun t => (1 : Matrix S S ℂ) ⊗ₖ K.op t⟩

theorem withLeftIdentity_effect (S : Type) [Fintype S] [DecidableEq S] [Fintype B]
    (K : KrausFamily A B) :
    (withLeftIdentity S K).effect = (1 : Matrix S S ℂ) ⊗ₖ K.effect := by
  simp only [KrausFamily.effect, withLeftIdentity, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext ⟨s, x⟩ ⟨t, y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

theorem withLeftIdentity_isTP (S : Type) [Fintype S] [DecidableEq S]
    [DecidableEq A] [Fintype B] {K : KrausFamily A B} (hK : K.IsTP) :
    (withLeftIdentity S K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, withLeftIdentity_effect,
    KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.one_kronecker_one]

/-- Carry a channel output through a basis equivalence while preserving
each environment alternative. -/
noncomputable abbrev reindexOutput (K : KrausFamily A B) (e : C ≃ B) :
    KrausFamily A C :=
  ⟨K.Index, fun t => (K.op t).submatrix e id⟩

theorem reindexOutput_effect [Fintype B] [Fintype C]
    (K : KrausFamily A B) (e : C ≃ B) :
    (reindexOutput K e).effect = K.effect :=
  Finset.sum_congr rfl fun t _ => gram_reindex_rows (K.op t) e

theorem reindexOutput_isTP [DecidableEq A] [Fintype B] [Fintype C]
    {K : KrausFamily A B} (hK : K.IsTP) (e : C ≃ B) :
    (reindexOutput K e).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, reindexOutput_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hK

end FTQCLean.CircuitGram
