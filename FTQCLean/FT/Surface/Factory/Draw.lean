/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Process

/-!
# Private factory histories at a fixed physical fault draw

All physical outcomes, including rejects, stay in the sum. Sequential
sampling retains both records. Simultaneous independent sampling is
used only for disjoint preparations conditional on the entire physical
draw. No independence is imposed on their physical faults.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


structure Draw (A : Type) where
  Tape : Type
  [finite : Fintype Tape]
  weight : Tape → ℝ
  value : Tape → A
  nonneg : ∀ t, 0 ≤ weight t
  total : ∑ t, weight t = 1

attribute [instance] Draw.finite

namespace Draw

variable {A B I : Type} [Fintype I] [DecidableEq I]

noncomputable def point (x : A) : Draw A :=
  ⟨Unit, fun _ => 1, fun _ => x, fun _ => zero_le_one, by simp⟩

noncomputable def bind (K : Draw A) (L : A → Draw B) : Draw B where
  Tape := Σ t : K.Tape, (L (K.value t)).Tape
  weight t := K.weight t.1 * (L (K.value t.1)).weight t.2
  value t := (L (K.value t.1)).value t.2
  nonneg _ := mul_nonneg (K.nonneg _) ((L _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, total, mul_one]

noncomputable def map (K : Draw A) (f : A → B) : Draw B :=
  ⟨K.Tape, K.weight, f ∘ K.value, K.nonneg, K.total⟩

noncomputable def all (K : I → Draw A) : Draw (I → A) where
  Tape := ∀ i, (K i).Tape
  weight t := ∏ i, (K i).weight (t i)
  value t i := (K i).value (t i)
  nonneg _ := prod_nonneg fun i _ => (K i).nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [total, prod_const_one]

/-- Only positive-weight histories assert a property of their returned data. -/
def Ensures (K : Draw A) (P : A → Prop) : Prop :=
  ∀ t, 0 < K.weight t → P (K.value t)

variable {P : A → Prop} {Q : B → Prop} {K : Draw A} {L : A → Draw B}

theorem Ensures.mono {Q : A → Prop} (h : K.Ensures P) (h' : ∀ x, P x → Q x) : K.Ensures Q :=
  fun t ht => h' _ (h t ht)

theorem Ensures.bind (h : K.Ensures P) (g : ∀ x, P x → (L x).Ensures Q) :
    (K.bind L).Ensures Q := by
  intro t ht
  have h₁ : 0 < K.weight t.1 := lt_of_le_of_ne (K.nonneg _) <| by
    intro he
    exact ht.ne (by change 0 = K.weight _ * _; rw [← he, zero_mul])
  have h₂ : 0 < (L (K.value t.1)).weight t.2 := lt_of_le_of_ne ((L _).nonneg _) <| by
    intro he
    exact ht.ne (by change 0 = _ * (L (K.value t.1)).weight _; rw [← he, mul_zero])
  exact g _ (h _ h₁) _ h₂

theorem Ensures.map {f : A → B} (h : K.Ensures P) (g : ∀ x, P x → Q (f x)) :
    (K.map f).Ensures Q := fun t ht => g _ (h t ht)

theorem ensures_all {F : I → Draw A} {P : I → A → Prop} (h : ∀ i, (F i).Ensures (P i)) :
    (all F).Ensures (fun x => ∀ i, P i (x i)) := by
  intro t ht i
  apply h i (t i)
  exact lt_of_le_of_ne ((F i).nonneg _) fun he =>
    ht.ne (prod_eq_zero (mem_univ i) he.symm).symm

end Draw

variable {X Y A B : Type} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Run an input-independent preparation, weighting each tape with
the squared norm of its unnormalized Kraus output. -/
noncomputable def Process.draw (K : Process X Y A) (ψ : X → ℂ) (unit : mass ψ = 1)
    (f : K.Tape → B) : Draw B :=
  ⟨K.Tape, fun t => mass (K.run ψ t), f, fun _ => mass_nonneg _, (K.total ψ).trans unit⟩

theorem Process.ensures_draw (K : Process X Y A) (ψ : X → ℂ) (unit : mass ψ = 1)
    (f : K.Tape → B) (P : B → Prop) (h : ∀ t, K.run ψ t ≠ 0 → P (f t)) :
    (K.draw ψ unit f).Ensures P :=
  fun t ht => h t (mt (mass_eq_zero_iff _).mpr ht.ne')

end LatticeSurgery.Seam.Parallel.Register.Factory
