/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.Instrument
import FTQCLean.Circuit.LocalPull

/-!
# Observables of an embedded data register

Input and output carriers may be arbitrary different injections. Placement is dual
to discard. Initialization compresses the Heisenberg map to a submatrix. This connects
the actual accepted-record semantics to propagation through the complete circuit.
-/

open Finset Matrix

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

local notation "D" => Matrix (δ → F2) (δ → F2) ℂ
local notation "H" => Matrix (A → F2) (A → F2) ℂ

omit [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] in
theorem fill_apply (g : δ ↪ A) (a : A → F2) (x : δ → F2) (i : δ) :
    fill g a x (g i) = x i := g.injective.extend_apply _ _ _

omit [Fintype A] [DecidableEq A] [DecidableEq δ] in
theorem fill_outside (g : δ ↪ A) (a : A → F2) (x : δ → F2) {i : A}
    (hi : i ∉ univ.map g) : fill g a x i = a i :=
  Function.extend_apply' _ _ _ (by simpa using hi)

omit [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] in
theorem fill_injective (g : δ ↪ A) (a : A → F2) : Function.Injective (fill g a) :=
  fun x y h => funext fun i => by simpa only [fill_apply] using congrFun h (g i)

/-- Relabel configurations by their physical carriers. -/
noncomputable def carrierEquiv (f : δ ↪ A) :
    (δ → F2) ≃ ({i // i ∈ univ.map f} → F2) where
  toFun := relabel f
  invFun x i := x ⟨f i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  left_inv x := funext fun i => fill_apply f 0 x i
  right_inv x := by
    funext ⟨j, hj⟩
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    simp only [relabel, fill_apply]

/-- Place a data observable on the full array, acting identically on the other atoms. -/
noncomputable def placeData (f : δ ↪ A) (P : D) : H :=
  placeOn (X := fun _ => F2) (univ.map f)
    (P.submatrix (carrierEquiv f).symm (carrierEquiv f).symm)

omit [DecidableEq δ] in
theorem placeData_apply (f : δ ↪ A) (P : D) (x y : A → F2) :
    placeData f P x y = if ∀ i ∉ univ.map f, x i = y i then P (x ∘ f) (y ∘ f) else 0 := by
  rw [placeData, placeOn_apply]
  rfl

omit [DecidableEq δ] in
theorem placeData_one (f : δ ↪ A) : placeData f 1 = 1 := by
  rw [placeData, submatrix_one_equiv, placeOn_one]

theorem placeData_mul (f : δ ↪ A) (P Q : D) :
    placeData f (P * Q) = placeData f P * placeData f Q := by
  rw [placeData, placeData, placeData, ← placeOn_mul, submatrix_mul_equiv]

omit [DecidableEq δ] in
theorem placeData_adjoint (f : δ ↪ A) (P : D) : (placeData f P)ᴴ = placeData f Pᴴ := by
  rw [placeData, placeData, placeOn_conjTranspose, conjTranspose_submatrix]

omit [DecidableEq δ] in
theorem placeData_support (f : δ ↪ A) {P : D} {U : Finset δ} (hp : P.IsSupportedOn U) :
    (placeData f P).IsSupportedOn (U.map f) := by
  have hs : U.map f ⊆ univ.map f := map_subset_map.mpr (subset_univ _)
  have hm (i : δ) : f i ∈ U.map f ↔ i ∈ U := by simp
  constructor
  · rintro x y ⟨i, hi, hxy⟩
    rw [placeData_apply]
    split_ifs with h
    · have hw : i ∈ univ.map f := by_contra fun hn => hxy (h i hn)
      obtain ⟨j, _, rfl⟩ := mem_map.mp hw
      exact hp.apply_eq_zero (mt (hm j).mpr hi) hxy
    · rfl
  · intro x y x' y' hx hy h h'
    rw [placeData_apply, placeData_apply, ite_eq_left (fun i hi => h i (mt (@hs i) hi)),
      ite_eq_left (fun i hi => h' i (mt (@hs i) hi))]
    exact hp.2 _ _ _ _ (fun i hi => hx _ ((hm i).mpr hi)) (fun i hi => hy _ ((hm i).mpr hi))
      (fun i hi => h _ (mt (hm i).mp hi)) (fun i hi => h' _ (mt (hm i).mp hi))

theorem trace_discard_mul (f : δ ↪ A) (X : H) (P : D) :
    (discard f X * P).trace = (X * placeData f P).trace := by
  rw [trace_mul_comm X, placeData, trace_placeOn_mul, trace_mul_comm,
    ← trace_submatrix_equiv (carrierEquiv f), ← submatrix_mul_equiv _ _ _ (carrierEquiv f),
    submatrix_submatrix]
  simp only [Equiv.symm_comp_self, submatrix_id_id]
  rfl

omit [Fintype δ] [DecidableEq δ] in
theorem compress_initAncilla (g : δ ↪ A) (a : A → F2) (X : H) :
    (initAncilla g a)ᴴ * X * initAncilla g a = X.submatrix (fill g a) (fill g a) := by
  rw [Matrix.mul_assoc, mul_initAncilla, initAncilla, conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]

theorem placeData_initAncilla (g : δ ↪ A) (a : A → F2) (P : D) :
    placeData g P * initAncilla g a = initAncilla g a * P := by
  rw [mul_initAncilla]
  ext x y
  rw [submatrix_apply, id_eq, placeData_apply, Matrix.mul_apply]
  have hf (z : δ → F2) : fill g a z ∘ g = z := funext (fill_apply g a z)
  rw [hf, sum_eq_single_of_mem (x ∘ g) (mem_univ _) (by
    intro z _ hn
    have hne : x ≠ fill g a z := fun he => hn (by rw [he, hf])
    simp [initAncilla, hne])]
  have he : (∀ i ∉ univ.map g, x i = fill g a y i) ↔ x = fill g a (x ∘ g) := by
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ univ.map g
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
        rw [fill_apply, Function.comp_apply]
      · rw [h i hi, fill_outside g a _ hi, fill_outside g a _ hi]
    · intro h i hi
      exact (congrFun h i).trans ((fill_outside g a _ hi).trans (fill_outside g a _ hi).symm)
  simp only [he, initAncilla, submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]

end AtomArray.Transport
