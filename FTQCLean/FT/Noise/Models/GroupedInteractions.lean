/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.FT.Noise.Models.SharedBath

/-!
# Composing repeated interactions at a single circuit location

Tag different microscopic interactions by the same decoder charge.
The physical product keeps its order on an arbitrary shared bath.
The norm cost at a tag is at most the sum of the deviations of its
interactions. The normalized fault at that tag may be a sum of paths.
-/

open Finset Matrix AmplitudeMasks
open scoped MatrixOrder Kronecker ComplexOrder

namespace PersistentEnv

noncomputable section

variable {A E L I : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

omit [Fintype A] [DecidableEq A] in
theorem expand_joint (R : Joint A E) :
    R = ∑ i, ∑ j, envBlock R i j ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sum_apply]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [Matrix.single_apply, envBlock, mul_ite]
  · intro i _ hi
    simp [hi]

omit [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] in
/-- Membership in the local operator space can be tested blockwise. -/
theorem supported_joint [Finite E] {S : Finset A} {P : Joint A E}
    (h : ∀ i j, (envBlock P i j).IsSupportedOn S) : P ∈ interactionsOn S := by
  classical
  let _ := Fintype.ofFinite E
  rw [expand_joint P]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨_, _, h i j, rfl⟩

/-- An ordered noise process with normalized exact substitutions.
A fault substitution is confined to the union of the marked supports. -/
structure Burst (S : L → Finset A) (E : Type) [Fintype E] [DecidableEq E] (w : L → ℝ) where
  eval : (L → Mode) → Joint A E
  nonneg : ∀ l, 0 ≤ w l
  varies : Grouped.Varying eval w
  gram : ∀ a, (eval a)ᴴ * eval a ≤ 1
  full : (eval fun _ => .actual)ᴴ * eval (fun _ => .actual) = 1
  block_support : ∀ {a : L → Mode} {Z : Finset A}, (∀ l, a l ≠ .ideal → S l ⊆ Z) →
    ∀ i j, (envBlock (eval a) i j).IsSupportedOn Z

variable {S : L → Finset A} {w : L → ℝ}

def Couplings.burst (P : Couplings S E w) : Burst S E w :=
  ⟨P.eval,P.nonneg,P.varies,P.gram,P.full,P.block_support⟩

namespace Burst

variable (P : Burst S E w) {T : I → Finset A} {v : I → ℝ} (Q : Burst T E v)

/-- The right-hand process runs first. -/
def product : Burst (Sum.elim S T) E (Sum.elim w v) where
  eval a := P.eval (a ∘ Sum.inl) * Q.eval (a ∘ Sum.inr)
  nonneg l := by cases l with
    | inl i => exact P.nonneg i
    | inr i => exact Q.nonneg i
  varies := by
    rintro (l | l) a ha
    · have he (m) : a m ∘ Sum.inr = a .actual ∘ Sum.inr :=
        funext fun i => ha.away (.inr i) (by simp) _
      simp only [he]
      exact (P.varies l (fun m => a m ∘ Sum.inl) ⟨ha.here,
        fun i hi => ha.away (.inl i) (by simpa)⟩).right _
    · have he (m) : a m ∘ Sum.inl = a .actual ∘ Sum.inl :=
        funext fun i => ha.away (.inl i) (by simp) _
      simp only [he]
      exact (Q.varies l (fun m => a m ∘ Sum.inr) ⟨ha.here,
        fun i hi => ha.away (.inr i) (by simpa)⟩).left _
  gram _ := gram_mul_le (P.gram _) (Q.gram _)
  full := by
    change (P.eval (fun _ => .actual) * Q.eval (fun _ => .actual))ᴴ * _ = _
    simp only [Function.comp_def]
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (P.eval _)ᴴ, P.full,
      Matrix.mul_one, Q.full]
  block_support := by
    intro a Z h i j
    rw [envBlock_mul]
    change _ ∈ supportedOperators (fun _ : A => F2) Z
    refine sum_mem fun b _ => ?_
    exact (P.block_support (fun l => h (.inl l)) i b).mul
      (Q.block_support (fun l => h (.inr l)) b j)

variable [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

def collect (f : L → I) (hs : ∀ l, S l ⊆ T (f l))
    {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, Grouped.load f w i ≤ η) :
    Burst T E (fun _ => η) where
  eval := Grouped.group f w P.eval η
  nonneg _ := hη
  varies := Grouped.expands f w P.eval P.varies P.nonneg h
  gram := Grouped.gram f w P.eval P.gram hη P.nonneg h
  full := by rw [Grouped.actual, P.full]
  block_support := by
    intro a Z ha i j
    change envBlockLM i j _ ∈ supportedOperators (fun _ : A => F2) Z
    rw [Grouped.group, map_sum]
    refine sum_mem fun d _ => ?_
    rw [map_smul]
    refine (P.block_support (a := Grouped.expand f a d) (Z := Z) ?_ i j).smul _
    intro l hl
    refine (hs l).trans (ha _ ?_)
    intro he
    exact hl (by simp [Grouped.expand, he, Grouped.assign])

theorem collect_actual (f : L → I) (hs : ∀ l, S l ⊆ T (f l))
    {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, Grouped.load f w i ≤ η) :
    (P.collect f hs hη h).eval (fun _ => .actual) = P.eval (fun _ => .actual) :=
  Grouped.actual _ _ _

variable {u : L → ℝ} (R : Burst S E u)

/-- Physical composition with additive tag budget. The two
processes may have different orders and overlapping supports. -/
def combine {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, w i + u i ≤ η) : Burst S E (fun _ => η) :=
  (P.product R).collect (T := S) (Sum.elim id id) (by rintro (_ | _) <;> exact Subset.rfl)
    hη fun i => by
      rw [Grouped.load, Fintype.sum_sum_type]
      have hx (g : L → ℝ) : (∑ j, if j = i then g j else 0) = g i := by
        rw [sum_eq_single_of_mem i (mem_univ i)]
        · simp
        · exact fun _ _ h => ite_eq_right h
      exact (congrArg₂ (· + ·) (hx w) (hx u)).trans_le (h i)

theorem combine_actual {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, w i + u i ≤ η) :
    (P.combine R hη h).eval (fun _ => .actual) =
      P.eval (fun _ => .actual) * R.eval (fun _ => .actual) := by
  rw [combine, collect_actual]
  rfl

end Burst

end

end PersistentEnv
