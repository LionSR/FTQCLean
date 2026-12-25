/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryLevelEC

/-!
# Compositions of lists of families of Kraus operators

Consecutive locations of a noisy circuit are one location, whose family of Kraus operators is the
composition of theirs (Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Definitions 10.2 and 14.1). A property of operators that is kept by products passes to the
composition: action on a set of blocks and their environments, action on a set of blocks and one
shared environment. Locations that act on the environment only change no ideal location.

## Main definitions

* `KFam.ofList`: the composition of a list of families.
* `KFam.IsEnvTP`: a trace-preserving family acting on the environment only.

## Main statements

* `KFam.app_ofList`, `KFam.isTP_ofList`, `KFam.ofList_op_of`: the action of a composition, and the
  properties that it inherits; `KFam.isBlockLocal_ofList`: action on blocks and their environments.
* `HilbertMB.isSupportedOn_slice_mul`: the same for products of two operators whose slices between
  states of one environment act on given blocks.
* `IdealCM.comp_isEnvTP`: an ideal location preceded by a family acting on the environment only is
  an ideal location.
-/

open Finset
open scoped Kronecker Matrix

/-! ### Families acting on the environment only -/

namespace HilbertStrip

namespace KFam

variable {X L R : Type} [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **The composition of a list of families**, the first member of the list applied first. -/
def ofList [Fintype X] [DecidableEq X] : List (KFam X) → KFam X
  | [] => one
  | F :: l => (ofList l).comp F

/-- The action of a composition of a list of families is the composition of their actions. -/
theorem app_ofList [Fintype X] [DecidableEq X] (l : List (KFam X)) (ρ : Matrix X X ℂ) :
    (ofList l).app ρ = HilbertStrip.listComp (fun F => F.app) l ρ := by
  induction l generalizing ρ with
  | nil => exact app_one ρ
  | cons F l ih => exact (app_comp _ _ ρ).trans (ih _)

/-- A composition of trace-preserving families is trace preserving. -/
theorem isTP_ofList [Fintype X] [DecidableEq X] :
    ∀ {l : List (KFam X)}, (∀ F ∈ l, F.IsTP) → (ofList l).IsTP
  | [], _ => isTP_one
  | F :: _, h => (isTP_ofList fun G hG => h G (List.mem_cons_of_mem F hG)).comp
      (h F List.mem_cons_self)

/-- **A trace-preserving family acting on the environment only**: every Kraus operator is
`1 ⊗ A k`, with `∑ (A k)† A k = 1`. -/
def IsEnvTP (K : KFam (L × R)) : Prop :=
  ∃ A : K.idx → Matrix R R ℂ, (∀ k, K.op k = 1 ⊗ₖ A k) ∧ ∑ k, (A k)ᴴ * A k = 1

/-- The identity acts on the environment only. -/
theorem isEnvTP_one : (one : KFam (L × R)).IsEnvTP :=
  ⟨fun _ => 1, fun _ => Matrix.one_kronecker_one.symm, by
    change ∑ _k : Unit, (1 : Matrix R R ℂ)ᴴ * 1 = 1
    simp⟩

/-- Families acting on the environment only compose to such a family. -/
theorem IsEnvTP.comp [Fintype L] {F G : KFam (L × R)} (hF : F.IsEnvTP) (hG : G.IsEnvTP) :
    (F.comp G).IsEnvTP := by
  obtain ⟨A, hA, hsA⟩ := hF
  obtain ⟨B, hB, hsB⟩ := hG
  refine ⟨fun p => A p.2 * B p.1, fun p => ?_, ?_⟩
  · change F.op p.2 * G.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [sum_comp_idx]
    calc ∑ g, ∑ k, (A k * B g)ᴴ * (A k * B g) = ∑ g, (B g)ᴴ * (∑ k, (A k)ᴴ * A k) * B g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [hsA, Matrix.mul_one, hsB]

/-- A composition of a list of families acting on the environment only acts on the environment
only. -/
theorem isEnvTP_ofList [Fintype L] :
    ∀ {l : List (KFam (L × R))}, (∀ F ∈ l, F.IsEnvTP) → (ofList l).IsEnvTP
  | [], _ => isEnvTP_one
  | F :: _, h => (isEnvTP_ofList fun G hG => h G (List.mem_cons_of_mem F hG)).comp
      (h F List.mem_cons_self)

end KFam

/-- **An ideal location followed by a family acting on the environment only** (applied first) is
an ideal location of the same instrument, reporting the same outcomes. -/
theorem IdealCM.comp_isEnvTP {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {G : KFam L} {F E : KFam (L × R)} {cl : F.idx → G.idx} (h : IdealCM G F cl)
    (hE : E.IsEnvTP) : IdealCM G (F.comp E) fun p => cl p.2 := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨B, hB, hsB⟩ := hE
  refine ⟨fun p => A p.2 * B p.1, fun p => ?_, fun a => ?_⟩
  · change F.op p.2 * E.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · have ha := hs a
    rw [Finset.sum_filter] at ha ⊢
    rw [KFam.sum_comp_idx]
    calc ∑ g, ∑ k, (if cl k = a then (A k * B g)ᴴ * (A k * B g) else 0)
        = ∑ g, (B g)ᴴ * (∑ k, if cl k = a then (A k)ᴴ * A k else 0) * B g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [ha, Matrix.mul_one, hsB]

end HilbertStrip

/-- **Block-locality on a larger set of blocks.** -/
theorem HilbertMB.IsBlockLocal.mono {B Lb Eb : Type}
    {M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {S T : Finset B}
    (h : HilbertMB.IsBlockLocal M S) (hST : S ⊆ T) : HilbertMB.IsBlockLocal M T :=
  Matrix.IsSupportedOn.mono h hST

/-- **A property of operators kept by products holds for a composition of a list of families** if it
holds for every member. -/
theorem HilbertStrip.KFam.ofList_op_of {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℂ → Prop} (h1 : P 1) (hmul : ∀ M N, P M → P N → P (M * N)) :
    ∀ {l : List (KFam X)}, (∀ F ∈ l, ∀ k, P (F.op k)) → ∀ k, P ((ofList l).op k)
  | [], _, _ => h1
  | F :: _, h, k => hmul _ _
      (ofList_op_of h1 hmul (fun G hG => h G (List.mem_cons_of_mem F hG)) k.2)
      (h F List.mem_cons_self k.1)

/-- **A composition of a list of block-local families is block-local.** -/
theorem HilbertStrip.KFam.isBlockLocal_ofList {B Lb Eb : Type} [Fintype B] [DecidableEq B]
    [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] {S : Finset B}
    {l : List (KFam ((B → Lb) × (B → Eb)))} (h : ∀ F ∈ l, ∀ k, HilbertMB.IsBlockLocal (F.op k) S) :
    ∀ k, HilbertMB.IsBlockLocal ((ofList l).op k) S :=
  ofList_op_of (P := fun M => HilbertMB.IsBlockLocal M S) (HilbertMB.MemTower.isBlockLocal_one' S)
    (fun _ _ => HilbertMB.IsBlockLocal.mul) h

/-- The slices of the identity between two states of the environment act on no block. -/
theorem HilbertMB.isSupportedOn_slice_one {B Lb R : Type} [Fintype B] [DecidableEq Lb]
    [DecidableEq R] (S : Finset B) (u u' : R) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb)
      (fun σ τ => (1 : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ) (σ, u) (τ, u')) S := by
  by_cases h : u = u'
  · subst h
    refine (congrArg (Matrix.IsSupportedOn (X := fun _ : B => Lb) · S) ?_).mp
      (Matrix.isSupportedOn_one S)
    ext σ τ
    simp [Matrix.one_apply]
  · refine (congrArg (Matrix.IsSupportedOn (X := fun _ : B => Lb) · S) ?_).mp
      (Matrix.IsSupportedOn.zero S)
    ext σ τ
    simp [h]

/-- **A product of operators whose slices act on the blocks of `S`** has slices that act on the
blocks of `S`. -/
theorem HilbertMB.isSupportedOn_slice_mul {B Lb R : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
    [Fintype R] {S : Finset B} {M N : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ}
    (hM : ∀ u u', Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => M (σ, u) (τ, u')) S)
    (hN : ∀ u u', Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => N (σ, u) (τ, u')) S)
    (u u' : R) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => (M * N) (σ, u) (τ, u')) S := by
  refine (congrArg (Matrix.IsSupportedOn (X := fun _ : B => Lb) · S) ?_).mp
    (Finset.sum_induction _ (fun K => Matrix.IsSupportedOn K S)
      (fun _ _ => Matrix.IsSupportedOn.add) (Matrix.IsSupportedOn.zero S)
      fun v (_ : v ∈ Finset.univ) => (hM u v).mul (hN v u'))
  ext σ τ
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  rfl
