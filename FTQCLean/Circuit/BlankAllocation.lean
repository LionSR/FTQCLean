/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Local columns across blank allocation

A basis embedding can append blank sites while preserving a resident
site. A local operator samples only the input columns obtained by
updating that site, including when other sites already hold data.
-/

open Matrix

namespace FTQCLean.BlankAllocation

variable {S T A R : Type} [Fintype S] [Fintype T] [Fintype A]
variable [DecidableEq S] [DecidableEq T] [DecidableEq A]

/-- A right-hand placed operator samples the input coordinate
without changing any other site. -/
theorem mul_placeAt_apply (M : Matrix R (S → A) ℂ) (s : S) (K : Matrix A A ℂ)
    (y : R) (x : S → A) :
    (M * ManyBody.placeAt (X := fun _ : S => A) s K) y x =
      ∑ a : A, M y (Function.update x s a) * K a (x s) := by
  let P := ManyBody.placeAt (X := fun _ : S => A) s K
  have ht : Pᵀ = ManyBody.placeAt (X := fun _ : S => A) s Kᵀ := by
    ext u v
    change ManyBody.placeAt (X := fun _ : S => A) s K v u =
      ManyBody.placeAt (X := fun _ : S => A) s Kᵀ u v
    rw [ManyBody.placeAt_apply, ManyBody.placeAt_apply,
      Matrix.transpose_apply]
    exact if_congr ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩ rfl rfl
  change (M * P) y x = _
  rw [← Matrix.transpose_apply (M := M * P), Matrix.transpose_mul, ht]
  change (ManyBody.placeAt s Kᵀ *ᵥ fun z => M y z) x = _
  rw [ManyBody.placeAt_mulVec_apply]
  simp only [Matrix.transpose_apply, mul_comm]

/-- Transport a placed operator on one input column through an
embedding. Only the affected digit and its update family must agree. -/
theorem transport_entry (M : Matrix R (T → A) ℂ) (J : (S → A) ↪ (T → A))
    (s : S) (t : T) (K : Matrix A A ℂ) (x : S → A) (y : R)
    (hin : J x t = x s)
    (h : ∀ a, J (Function.update x s a) = Function.update (J x) t a) :
    (M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : S => A) s K) y x =
      (M * ManyBody.placeAt (X := fun _ : T => A) t K) y (J x) := by
  rw [mul_placeAt_apply, mul_placeAt_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_basisInclusion_apply, h, hin]

/-- Allocate absent sites in zero while retaining every existing digit. -/
def appendZero (live : T → Prop) [DecidablePred live] [Zero A] : ({t // live t} → A) ↪ (T → A) where
  toFun x t := if ht : live t then x ⟨t, ht⟩ else 0
  inj' := by
    intro x y h
    funext t
    simpa [t.property] using congrFun h t.val

omit [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A] in
/-- Restricting the expanded word to a live site returns its original value. -/
theorem appendZero_at (live : T → Prop) [DecidablePred live] [Zero A]
    (x : {t // live t} → A) (s : {t // live t}) : appendZero live x s.val = x s := by
  change (if h : live s.val then x ⟨s.val, h⟩ else 0) = x s
  rw [dite_eq_left s.property]

omit [Fintype T] [Fintype A] [DecidableEq A] in
/-- A one-site update commutes with allocating the other sites. -/
theorem appendZero_update (live : T → Prop) [DecidablePred live] [Zero A]
    (x : {t // live t} → A) (s : {t // live t}) (a : A) :
    appendZero live (Function.update x s a) = Function.update (appendZero live x) s.val a := by
  funext t
  by_cases hs : t = s.val
  · subst t
    rw [appendZero_at, Function.update_self, Function.update_self]
  · change (if ht : live t then Function.update x s a ⟨t, ht⟩ else 0) = _
    rw [Function.update_of_ne hs]
    change _ = (if ht : live t then x ⟨t, ht⟩ else 0)
    split_ifs with ht
    · rw [Function.update_of_ne (fun h => hs (congrArg Subtype.val h))]
    · rfl

/-- Exact allocation transport on a general input column, including
already populated sites. The output suffix may itself be rectangular. -/
theorem appendZero_transport_entry (live : T → Prop) [DecidablePred live] [Zero A]
    [Fintype {t // live t}] (M : Matrix R (T → A) ℂ) (s : {t // live t})
    (K : Matrix A A ℂ) (x : {t // live t} → A) (y : R) :
    (M * Matrix.basisInclusion (appendZero (A := A) live) *
        ManyBody.placeAt (X := fun _ : {t // live t} => A) s K) y x =
      (M * ManyBody.placeAt (X := fun _ : T => A) s.val K) y (appendZero live x) :=
  transport_entry M (appendZero live) s s.val K x y (appendZero_at live x s)
    (appendZero_update live x s)

/-- Move a single local operator from a partially allocated blank
input to the same site of the completed allocation. The coordinate
condition describes the only input words on which its column acts.
The rectangular suffix is arbitrary. -/
theorem transport_zero_entry [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (t : T) (K : Matrix A A ℂ)
    (h : ∀ a : A, J (Function.update (0 : S → A) s a) = Function.update (0 : T → A) t a) (y : R) :
    (M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : S => A) s K) y (0 : S → A) =
      (M * ManyBody.placeAt (X := fun _ : T => A) t K) y (0 : T → A) := by
  have hzero : J 0 = 0 := by simpa using h 0
  simpa only [hzero] using transport_entry M J s t K 0 y (by simp [hzero])
    (fun a => by rw [h, hzero])

/-- Allocate a register in its blank basis state. -/
noncomputable def zeroColumn (B : Type) [Zero B] [DecidableEq B] : Matrix B Unit ℂ :=
  Matrix.basisInclusion ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Apply a local operator to a blank partial register, then
allocate the remaining sites and run the supplied suffix. -/
noncomputable def waitColumn [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (K : Matrix A A ℂ) : Matrix R Unit ℂ :=
  M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : S => A) s K *
    zeroColumn (S → A)

/-- The rectangular blank column retains the entire output, including
any registers or reference carried by the suffix. -/
theorem transport_zero_column [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (t : T) (K : Matrix A A ℂ)
    (h : ∀ a : A, J (Function.update (0 : S → A) s a) = Function.update (0 : T → A) t a) :
    waitColumn M J s K =
      Matrix.of fun y (_ : Unit) => (M * ManyBody.placeAt (X := fun _ : T => A) t K) y 0 := by
  ext y u
  rw [waitColumn, zeroColumn, Matrix.mul_basisInclusion_apply]
  exact transport_zero_entry M J s t K h y

end FTQCLean.BlankAllocation
