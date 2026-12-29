/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Fintype.SumArrow
import FTQCLean.Quantum.Register.Support

/-!
# Data operators and workspace blocks

The data part of a register is indexed by `ι`, the workspace by `η`.
Extending a data operator by the identity preserves support. Conversely
each matrix block between two workspace configurations has data weight
no greater than the full operator weight.
-/

open Finset

namespace Matrix

variable {ι η X : Type*}

/-- The data operator tensored with the identity on an arbitrary workspace. -/
def dataOp (η : Type*) [Fintype η] [DecidableEq X] (M : Matrix (ι → X) (ι → X) ℂ) :
    Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ :=
  sumKron (Z := fun _ : ι ⊕ η => X) (W := fun _ => X) M 1

/-- A data block between the specified output and input workspace strings. -/
def dataBlock (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (u v : η → X) :
    Matrix (ι → X) (ι → X) ℂ := E.submatrix (fun x => Sum.elim x u) (fun y => Sum.elim y v)

theorem ext_dataBlock {E F : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}
    (h : ∀ u v, E.dataBlock u v = F.dataBlock u v) : E = F := by
  ext x y
  have he (z : ι ⊕ η → X) :
      Sum.elim (fun i => z (.inl i)) (fun j => z (.inr j)) = z := by
    funext i
    cases i <;> rfl
  have hc := congrFun (congrFun (h (fun i => x (.inr i)) (fun j => y (.inr j)))
    (fun i => x (.inl i))) (fun j => y (.inl j))
  simpa only [dataBlock, submatrix_apply, he] using hc

variable [Fintype η] [DecidableEq X]

theorem dataOp_apply (M : Matrix (ι → X) (ι → X) ℂ) (x y : ι ⊕ η → X) :
    dataOp η M x y = if (fun i => x (.inr i)) = (fun i => y (.inr i)) then
      M (fun i => x (.inl i)) (fun i => y (.inl i)) else 0 := by
  simp [dataOp, sumKron_apply, Matrix.one_apply]

@[simp] theorem dataOp_zero : dataOp η (0 : Matrix (ι → X) (ι → X) ℂ) = 0 := by
  ext x y
  simp [dataOp_apply]

theorem dataOp_elim (M : Matrix (ι → X) (ι → X) ℂ) (x y : ι → X) (u v : η → X) :
    dataOp η M (Sum.elim x u) (Sum.elim y v) = if u = v then M x y else 0 := by
  rw [dataOp_apply]
  rfl

theorem dataOp_conjTranspose (M : Matrix (ι → X) (ι → X) ℂ) :
    (dataOp η M)ᴴ = dataOp η Mᴴ := by simp [dataOp, sumKron_conjTranspose]

variable [Fintype ι] [DecidableEq ι] [DecidableEq η] [Fintype X]

theorem dataOp_mul (M N : Matrix (ι → X) (ι → X) ℂ) :
    dataOp η (M * N) = dataOp η M * dataOp η N := by
  rw [dataOp, dataOp, dataOp, sumKron_mul, Matrix.mul_one]

theorem dataOp_mulVec (M : Matrix (ι → X) (ι → X) ℂ)
    (v : (ι ⊕ η → X) → ℂ) (u : η → X) :
    (fun x => (dataOp η M *ᵥ v) (Sum.elim x u)) =
      M *ᵥ (fun y => v (Sum.elim y u)) := by
  funext x
  rw [mulVec, dotProduct, Fintype.sum_sumArrow]
  simp [dataOp_elim, ite_mul, mulVec, dotProduct]

theorem dataBlock_dataOp_mul (M : Matrix (ι → X) (ι → X) ℂ)
    (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (u v : η → X) :
    (dataOp η M * E).dataBlock u v = M * E.dataBlock u v := by
  ext x y
  rw [dataBlock, submatrix_apply, Matrix.mul_apply, Fintype.sum_sumArrow]
  simp [dataOp_elim, ite_mul, dataBlock, Matrix.mul_apply]

theorem dataBlock_mul_dataOp (M : Matrix (ι → X) (ι → X) ℂ)
    (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (u v : η → X) :
    (E * dataOp η M).dataBlock u v = E.dataBlock u v * M := by
  ext x y
  rw [dataBlock, submatrix_apply, Matrix.mul_apply, Fintype.sum_sumArrow]
  simp [dataOp_elim, mul_ite, dataBlock, Matrix.mul_apply]

omit [Fintype ι] [Fintype X] in
theorem IsSupportedOn.dataOp {M : Matrix (ι → X) (ι → X) ℂ} {S : Finset ι}
    (hM : M.IsSupportedOn S) :
    (Matrix.dataOp η M).IsSupportedOn (S.image Sum.inl) := by
  constructor
  · rintro x y ⟨i, hi, hxy⟩
    rw [dataOp_apply]
    cases i with
    | inl i =>
      have hs : i ∉ S := fun his => hi (mem_image_of_mem _ his)
      split
      · exact hM.apply_eq_zero hs hxy
      · rfl
    | inr j =>
      split
      · rename_i he
        exact (hxy (congrFun he j)).elim
      · rfl
  · intro x y z t hx hy hxy hzt
    have he : (fun i => x (.inr i)) = (fun i => y (.inr i)) :=
      funext fun i => hxy _ (by simp)
    have he' : (fun i => z (.inr i)) = (fun i => t (.inr i)) :=
      funext fun i => hzt _ (by simp)
    rw [dataOp_apply, dataOp_apply, ite_eq_left he, ite_eq_left he']
    exact hM.2 _ _ _ _ (fun _ hi => hx _ (mem_image_of_mem _ hi))
      (fun _ hi => hy _ (mem_image_of_mem _ hi))
      (fun _ hi => hxy _ (by simpa using hi)) (fun _ hi => hzt _ (by simpa using hi))

omit [DecidableEq X] [Fintype X] in
theorem opWeight_dataBlock_le (E : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) (u v : η → X) :
    (E.dataBlock u v).opWeight ≤ E.opWeight := by
  classical
  let A := univ.filter fun i => Sum.inl i ∈ E.opSupport
  have hE := isSupportedOn_opSupport E
  have hA : (E.dataBlock u v).IsSupportedOn A := by
    constructor
    · rintro x y ⟨i, hi, hxy⟩
      exact hE.apply_eq_zero (v := .inl i) (fun he => hi (mem_filter.2 ⟨mem_univ _, he⟩)) hxy
    · intro x y z t hx hy hxy hzt
      apply hE.apply_eq
      · rintro (i | j) hi
        · exact hx i (mem_filter.2 ⟨mem_univ _, hi⟩)
        · rfl
      · rintro (i | j) hi
        · exact hy i (mem_filter.2 ⟨mem_univ _, hi⟩)
        · rfl
      · rintro (i | j) hi
        · have hn : i ∉ A := fun h' => hi (mem_filter.1 h').2
          exact iff_of_true (hxy i hn) (hzt i hn)
        · rfl
  refine hA.opWeight_le.trans ?_
  exact card_le_card_of_injOn Sum.inl (fun _ hi => (mem_filter.1 hi).2)
    Sum.inl_injective.injOn

omit [Fintype X] in
/-- Extending a local family by the identity preserves check size and
degree. The union of the extended supports uses only data sites. -/
theorem exists_dataOp_supports {κ : Type*} [Fintype κ] (η : Type*) [Fintype η]
    [DecidableEq η] {C : κ → Matrix (ι → X) (ι → X) ℂ} {w δ : ℕ}
    (A : κ → Finset ι) (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hw : ∀ a, (A a).card ≤ w) (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) :
    ∃ A' : κ → Finset (ι ⊕ η), (∀ a, (dataOp η (C a)).IsSupportedOn (A' a)) ∧
      (∀ a, (A' a).card ≤ w) ∧ (∀ i, #{a | i ∈ A' a} ≤ δ) ∧
      (univ.biUnion A').card ≤ Fintype.card ι := by
  let A' (a : κ) : Finset (ι ⊕ η) := (A a).image Sum.inl
  have hw' (a : κ) : (A' a).card ≤ w := card_image_le.trans (hw a)
  have hδ' (i : ι ⊕ η) : #{a | i ∈ A' a} ≤ δ := by
    cases i with
    | inl i => simpa [A'] using hδ i
    | inr j => simp [A']
  have hcard : (univ.biUnion A').card ≤ Fintype.card ι := by
    have hs' : univ.biUnion A' ⊆ (univ : Finset ι).image Sum.inl := by
      intro i hi
      obtain ⟨a, _, ha⟩ := mem_biUnion.1 hi
      obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      exact mem_image_of_mem _ (mem_univ j)
    exact (card_le_card hs').trans (card_image_le.trans_eq card_univ)
  exact ⟨A', fun a => (hs a).dataOp, hw', hδ', hcard⟩

end Matrix
