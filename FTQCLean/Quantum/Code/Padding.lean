/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Alphabet
import Mathlib.Data.Finset.Preimage

/-!
# Adding fixed sites to a quantum code

Extend the computational basis along an injection of coordinate sets,
using the same fixed letter at each unused position. The inverse image
of the support controls the compressed error, including errors that act
on both new and old sites. This also covers reindexing and empty blocks.
-/

open Matrix Module Finset

namespace QCode

variable {ι κ X : Type*}

/-- Put a basis word on the sites specified by an embedding. -/
noncomputable def padBasis (e : ι ↪ κ) (a : X) : (ι → X) ↪ (κ → X) where
  toFun x := Function.extend e x (fun _ => a)
  inj' x y h := funext fun i => by
    simpa only [e.injective.extend_apply] using congrFun h (e i)

@[simp] theorem padBasis_apply (e : ι ↪ κ) (a : X) (x : ι → X) (i : ι) :
    padBasis e a x (e i) = x i := e.injective.extend_apply x (fun _ => a) i

theorem padBasis_eq (e : ι ↪ κ) (a : X) (x : ι → X) {j : κ} (hj : j ∉ Set.range e) :
    padBasis e a x j = a := Function.extend_apply' x (fun _ => a) j hj

/-- Restriction of a local operator to the extended basis. -/
theorem _root_.Matrix.IsSupportedOn.padBasis {S : Finset κ} {E : Matrix (κ → X) (κ → X) ℂ}
    (h : E.IsSupportedOn S) (e : ι ↪ κ) (a : X) :
    (E.submatrix (QCode.padBasis e a) (QCode.padBasis e a)).IsSupportedOn
      (S.preimage e e.injective.injOn) := by
  have agree (P : κ → Prop) (x y : ι → X) (hxy : ∀ i, P (e i) → x i = y i)
      (j : κ) (hj : P j) : QCode.padBasis e a x j = QCode.padBasis e a y j := by
    by_cases hj' : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj'
      simpa using hxy i hj
    · rw [padBasis_eq _ _ _ hj',padBasis_eq _ _ _ hj']
  have hon := agree (· ∈ S)
  have hoff := agree (· ∉ S)
  simp only [IsSupportedOn,mem_preimage]
  refine ⟨?_,fun x y x' y' hx hy hxy hxy' =>
    h.2 _ _ _ _ (hon x x' hx) (hon y y' hy) (hoff x y hxy) (hoff x' y' hxy')⟩
  rintro x y ⟨i,hi,he⟩
  exact h.1 _ _ ⟨e i,hi,by simpa⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- Adding any number of fixed sites preserves the dimension and
minimum distance guarantee. No choice of ordering is needed. -/
theorem HasParams.pad {Q : QCode (ι → X)} {K d : ℕ} (h : HasParams Q K d)
    (a : X) (hc : Fintype.card ι ≤ Fintype.card κ) :
    ∃ Q' : QCode (κ → X), HasParams Q' K d := by
  classical
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let U := (1 : Matrix (κ → X) (κ → X) ℂ).submatrix id (padBasis e a)
  have hu : Uᴴ * U = 1 := by
    ext x y
    simp [U,Matrix.mul_apply,Matrix.one_apply,(padBasis e a).injective.eq_iff]
  refine ⟨Q.map U.mulVecLin,?_,?_⟩
  · exact (Submodule.equivMapOfInjective _
      (mulVec_injective_of_isometry hu) Q).finrank_eq.symm.trans
      h.finrank_eq
  intro S hS E hE
  refine mem_detectable_map_of hu ?_
  have he : Uᴴ * E * U = E.submatrix (padBasis e a) (padBasis e a) := by
    ext x y
    simp [U,Matrix.mul_apply,Matrix.one_apply]
  rw [he]
  exact h.distGE (S.preimage e e.injective.injOn)
    (by rw [card_preimage]; exact (card_filter_le _ _).trans_lt hS)
    (Matrix.IsSupportedOn.padBasis hE e a)

end QCode
