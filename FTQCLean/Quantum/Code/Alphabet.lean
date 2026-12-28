/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Concatenation

/-!
# Local embeddings of quantum codes

A code may use a subset of the levels of each physical register. An
isometric inclusion of the local computational bases preserves the
dimension and every lower bound on the distance. This gives a common
interface between finite-field constructions and bounds obtained in
cyclic coordinates, including for mixed local alphabets.
-/

open Matrix Module

namespace QCode

variable {ι : Type*} {X Y : ι → Type*}

/-- Apply the local injections to each configuration. -/
def embedBasis (e : ∀ i, X i ↪ Y i) : (∀ i, X i) ↪ (∀ i, Y i) where
  toFun x i := e i (x i)
  inj' := fun _ _ h => funext fun i => (e i).injective (congrFun h i)

/-- Compression along local injections preserves support. -/
theorem _root_.Matrix.IsSupportedOn.embedBasis {S : Finset ι} {E : Matrix (∀ i, Y i) (∀ i, Y i) ℂ}
    (h : E.IsSupportedOn S) (e : ∀ i, X i ↪ Y i) :
    (E.submatrix (QCode.embedBasis e) (QCode.embedBasis e)).IsSupportedOn S := by
  refine ⟨fun x y ⟨i,hi,he⟩ => h.1 _ _ ⟨i,hi,fun h' => he ((e i).injective h')⟩,?_⟩
  intro x y x' y' hx hy hxy hxy'
  exact h.2 _ _ _ _ (fun i hi => congrArg (e i) (hx i hi))
    (fun i hi => congrArg (e i) (hy i hi)) (fun i hi => congrArg (e i) (hxy i hi))
    (fun i hi => congrArg (e i) (hxy' i hi))

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

/-- The isometry that puts each local letter at its new address. -/
def alphabetMap (e : ∀ i, X i ↪ Y i) : Matrix (∀ i, Y i) (∀ i, X i) ℂ :=
  (1 : Matrix (∀ i, Y i) (∀ i, Y i) ℂ).submatrix id (embedBasis e)

omit [∀ i, Fintype (X i)] in
theorem alphabetMap_isometry (e : ∀ i, X i ↪ Y i) :
    (alphabetMap e)ᴴ * alphabetMap e = 1 := by
  ext x y
  simp [alphabetMap,Matrix.mul_apply, Matrix.one_apply, (embedBasis e).injective.eq_iff]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem alphabetMap_compression (e : ∀ i, X i ↪ Y i) (E : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) :
    (alphabetMap e)ᴴ * E * alphabetMap e = E.submatrix (embedBasis e) (embedBasis e) := by
  ext x y
  simp [alphabetMap,Matrix.mul_apply,Matrix.one_apply]

/-- A code using a subset of each local alphabet, with zero amplitudes
on configurations that use any of the extra levels. -/
def embedAlphabet (Q : QCode (∀ i, X i)) (e : ∀ i, X i ↪ Y i) : QCode (∀ i, Y i) :=
  Q.map (alphabetMap e).mulVecLin

omit [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] in
theorem finrank_embedAlphabet [∀ i, Finite (Y i)] (Q : QCode (∀ i, X i))
    (e : ∀ i, X i ↪ Y i) :
    finrank ℂ (embedAlphabet Q e) = finrank ℂ Q := by
  classical
  let _ : ∀ i, Fintype (Y i) := fun i => Fintype.ofFinite _
  exact (Submodule.equivMapOfInjective _ (mulVec_injective_of_isometry
    (alphabetMap_isometry e)) Q).finrank_eq.symm

theorem DistGE.embedAlphabet {Q : QCode (∀ i, X i)} {d : ℕ} (h : DistGE Q d)
    (e : ∀ i, X i ↪ Y i) : DistGE (QCode.embedAlphabet Q e) d := by
  intro S hS E hE
  refine mem_detectable_map_of (alphabetMap_isometry e) ?_
  rw [alphabetMap_compression]
  exact h S hS (Matrix.IsSupportedOn.embedBasis hE e)

theorem HasParams.embedAlphabet {Q : QCode (∀ i, X i)} {K d : ℕ} (h : HasParams Q K d)
    (e : ∀ i, X i ↪ Y i) : HasParams (QCode.embedAlphabet Q e) K d :=
  ⟨(finrank_embedAlphabet Q e).trans h.finrank_eq,h.distGE.embedAlphabet e⟩

/-- Local cardinality comparison suffices for transferring existence
of a quantum code with specified parameters. -/
theorem HasParams.of_card_le {Q : QCode (∀ i, X i)} {K d : ℕ} (h : HasParams Q K d)
    (hc : ∀ i, Fintype.card (X i) ≤ Fintype.card (Y i)) :
    ∃ Q' : QCode (∀ i, Y i), HasParams Q' K d := by
  let e : ∀ i, X i ↪ Y i := fun i =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (hc i))
  exact ⟨_,h.embedAlphabet e⟩

end QCode
