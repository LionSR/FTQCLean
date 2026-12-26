/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Products of operators that depend on different locations

A noisy circuit is a product of matrices. Every location `s` has a vector `v s` of coefficients of
its operator, and every factor depends on some locations. This file has two properties of such
products, which hold for a product if they hold for its factors and these depend on disjoint sets of
locations.

* `Expansion A f`: the matrix `f v` is multilinear in the vectors `v s`, `s ∈ A`, in the form that
  is needed: it is the sum over all choices of a basis vector for every location.
* `Complete a A f`: if every location has a family `a s j` of vectors, the matrices
  for all choices `j` form a complete family of Kraus operators, `∑ j, (f j)ᴴ * f j = 1`.
-/

open Finset Matrix

namespace LocalFamilies

variable {S X : Type*} [Fintype S] [DecidableEq S] [Fintype X]

/-- The functions that are arbitrary on `A` and equal to `x₀` elsewhere. -/
def choices (A : Finset S) (x₀ : X) : Finset (S → X) :=
  Fintype.piFinset fun s => if s ∈ A then univ else {x₀}

theorem mem_choices {A : Finset S} {x₀ : X} {g : S → X} :
    g ∈ choices A x₀ ↔ ∀ s ∉ A, g s = x₀ := by
  rw [choices, Fintype.mem_piFinset]
  refine forall_congr' fun s => ?_
  by_cases h : s ∈ A <;> simp [h]

theorem choices_univ (x₀ : X) : choices (univ : Finset S) x₀ = univ :=
  eq_univ_of_forall fun _ => mem_choices.2 fun s h => absurd (mem_univ s) h

theorem choices_empty (x₀ : X) : choices (∅ : Finset S) x₀ = {fun _ => x₀} := by
  ext g
  rw [mem_choices, mem_singleton, funext_iff]
  simp

/-- Two choices together. -/
def merge (A : Finset S) (g g' : S → X) : S → X := fun s => if s ∈ A then g s else g' s

/-- **A sum over the choices for two disjoint sets of locations.** -/
theorem sum_choices_union {M : Type*} [AddCommMonoid M] {A B : Finset S} (h : Disjoint A B)
    (x₀ : X) (F : (S → X) → M) : ∑ g ∈ choices (A ∪ B) x₀, F g =
      ∑ g ∈ choices A x₀, ∑ g' ∈ choices B x₀, F (merge A g g') := by
  rw [← sum_product']
  refine (sum_nbij' (fun g => merge A g.1 g.2)
    (fun g => (merge A g fun _ => x₀, merge A (fun _ => x₀) g)) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨g, g'⟩ hg
    obtain ⟨-, h2⟩ := mem_product.1 hg
    refine mem_choices.2 fun s hs => ?_
    rw [mem_union, not_or] at hs
    exact (ite_eq_right hs.1).trans (mem_choices.1 h2 s hs.2)
  · intro g hg
    refine mem_product.2 ⟨mem_choices.2 fun s hs => ite_eq_right hs,
      mem_choices.2 fun s hs => ?_⟩
    by_cases hA : s ∈ A
    · exact ite_eq_left hA
    · exact (ite_eq_right hA).trans (mem_choices.1 hg s (by simp [hA, hs]))
  · rintro ⟨g, g'⟩ hg
    obtain ⟨h1, h2⟩ := mem_product.1 hg
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> by_cases hA : s ∈ A
    · simp [merge, hA]
    · exact (ite_eq_right hA).trans (mem_choices.1 h1 s hA).symm
    · exact (ite_eq_left hA).trans (mem_choices.1 h2 s (Finset.disjoint_left.1 h hA)).symm
    · simp [merge, hA]
  · intro g _
    funext s
    by_cases hA : s ∈ A <;> simp [merge, hA]
  · intro g _; rfl

theorem sum_choices_singleton {M : Type*} [AddCommMonoid M] (s : S) (x₀ : X) (F : X → M) :
    ∑ g ∈ choices {s} x₀, F (g s) = ∑ x, F x := by
  refine sum_nbij' (fun g => g s) (fun x => Function.update (fun _ => x₀) s x)
    (fun _ _ => mem_univ _)
    (fun x _ => mem_choices.2 fun s' hs' => ?_) (fun g hg => funext fun s' => ?_)
    (fun x _ => Function.update_self _ _ _) fun _ _ => rfl
  · exact Function.update_of_ne (fun h => hs' (mem_singleton.2 h)) _ _
  · by_cases h : s' = s
    · subst h; exact Function.update_self _ _ _
    · rw [Function.update_of_ne h]
      exact (mem_choices.1 hg s' fun h' => h (mem_singleton.1 h')).symm

/-! ### The two properties -/

variable {n m l : Type*}

/-- The matrix depends only on the locations in `A`. -/
def DependsOn {V : Type*} (A : Finset S) (f : (S → V) → Matrix n m ℂ) : Prop :=
  ∀ v v', (∀ s ∈ A, v s = v' s) → f v = f v'

/-- The choice of basis vectors. -/
def basis [DecidableEq X] (ω : S → X) : S → X → ℂ := fun s => Pi.single (ω s) 1

/-- **The expansion of a matrix** in the choices of basis vectors. -/
structure Expansion [DecidableEq X] (x₀ : X) (A : Finset S) (f : (S → X → ℂ) → Matrix n m ℂ) :
    Prop where
  depends : DependsOn A f
  eq_sum : ∀ v, f v = ∑ ω ∈ choices A x₀, (∏ s ∈ A, v s (ω s)) • f (basis ω)

/-- **A complete family of Kraus operators.** -/
structure Complete [Fintype n] [DecidableEq m] {V J : Type*} [Fintype J] (j₀ : J) (a : S → J → V)
    (A : Finset S) (f : (S → V) → Matrix n m ℂ) : Prop where
  depends : DependsOn A f
  sum_eq_one : ∑ j ∈ choices A j₀, (f fun s => a s (j s))ᴴ * f (fun s => a s (j s)) = 1

omit [Fintype X] [Fintype S] in
theorem merge_left {A : Finset S} {g g' : S → X} {s : S} (h : s ∈ A) : merge A g g' s = g s :=
  ite_eq_left h

omit [Fintype X] [Fintype S] in
theorem merge_right {A B : Finset S} (hd : Disjoint A B) {g g' : S → X} {s : S} (h : s ∈ B) :
    merge A g g' s = g' s := ite_eq_right (Finset.disjoint_right.1 hd h)

omit [Fintype S] in
theorem DependsOn.mul {V : Type*} {A B : Finset S} {f : (S → V) → Matrix n m ℂ}
    {g : (S → V) → Matrix m l ℂ} [Fintype m] (hf : DependsOn A f) (hg : DependsOn B g) :
    DependsOn (A ∪ B) fun v => f v * g v := fun v v' h => by
  dsimp only
  rw [hf v v' fun s hs => h s (mem_union_left _ hs), hg v v' fun s hs => h s (mem_union_right _ hs)]

theorem Expansion.mul [DecidableEq X] [Fintype m] {x₀ : X} {A B : Finset S} (hd : Disjoint A B)
    {f : (S → X → ℂ) → Matrix n m ℂ} {g : (S → X → ℂ) → Matrix m l ℂ} (hf : Expansion x₀ A f)
    (hg : Expansion x₀ B g) : Expansion x₀ (A ∪ B) fun v => f v * g v where
  depends := hf.depends.mul hg.depends
  eq_sum v := by
    rw [sum_choices_union hd]
    conv_lhs => rw [hf.eq_sum v, hg.eq_sum v, Matrix.sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    have h1 : f (basis (merge A ω ω')) = f (basis ω) := hf.depends _ _ fun s hs => by
      unfold basis; rw [merge_left hs]
    have h2 : g (basis (merge A ω ω')) = g (basis ω') := hg.depends _ _ fun s hs => by
      unfold basis; rw [merge_right hd hs]
    rw [h1, h2, prod_union hd, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 2
    · exact prod_congr rfl fun s hs => by rw [merge_left hs]
    · exact prod_congr rfl fun s hs => by rw [merge_right hd hs]

/-- A complete family on the left does not change the sum of `gᴴ * g`. -/
theorem Complete.mul' [Fintype n] [Fintype m] [DecidableEq m] {V J : Type*} [Fintype J] {j₀ : J}
    {a : S → J → V} {A B : Finset S} {f : (S → V) → Matrix n m ℂ} (hf : Complete j₀ a A f)
    (hd : Disjoint A B) (g : (S → V) → Matrix m l ℂ) (hg : DependsOn B g) :
    ∑ j ∈ choices (A ∪ B) j₀, (f (fun s => a s (j s)) * g fun s => a s (j s))ᴴ *
      (f (fun s => a s (j s)) * g fun s => a s (j s)) =
        ∑ j ∈ choices B j₀, (g fun s => a s (j s))ᴴ * g fun s => a s (j s) := by
  rw [sum_choices_union hd, sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  have h2 : ∀ j, g (fun s => a s (merge A j j' s)) = g fun s => a s (j' s) := fun j =>
    hg _ _ fun s hs => by rw [merge_right hd hs]
  have h1 : ∀ j, f (fun s => a s (merge A j j' s)) = f fun s => a s (j s) := fun j =>
    hf.depends _ _ fun s hs => by rw [merge_left hs]
  simp only [h1, h2, conjTranspose_mul]
  calc _ = ∑ j ∈ choices A j₀, (g fun s => a s (j' s))ᴴ *
        ((f fun s => a s (j s))ᴴ * f fun s => a s (j s)) * g fun s => a s (j' s) :=
        sum_congr rfl fun j _ => by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hf.sum_eq_one, Matrix.mul_one]

theorem Complete.mul [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq l] {V J : Type*}
    [Fintype J] {j₀ : J} {a : S → J → V}
    {A B : Finset S} (hd : Disjoint A B) {f : (S → V) → Matrix n m ℂ}
    {g : (S → V) → Matrix m l ℂ} (hf : Complete j₀ a A f) (hg : Complete j₀ a B g) :
    Complete j₀ a (A ∪ B) fun v => f v * g v where
  depends := hf.depends.mul hg.depends
  sum_eq_one := (hf.mul' hd g hg.depends).trans hg.sum_eq_one

theorem expansion_const [DecidableEq X] (x₀ : X) (C : Matrix n m ℂ) :
    Expansion x₀ (∅ : Finset S) fun _ => C where
  depends _ _ _ := rfl
  eq_sum v := by rw [choices_empty, sum_singleton, prod_empty, one_smul]

theorem complete_const [Fintype n] [DecidableEq m] {V J : Type*} [Fintype J] (j₀ : J)
    (a : S → J → V) {C : Matrix n m ℂ} (hC : Cᴴ * C = 1) :
    Complete j₀ a (∅ : Finset S) fun _ => C where
  depends _ _ _ := rfl
  sum_eq_one := by rw [choices_empty, sum_singleton, hC]

/-- The operator of one location. -/
theorem expansion_single [DecidableEq X] (x₀ : X) (s : S) (P : X → Matrix n m ℂ) :
    Expansion x₀ {s} fun v => ∑ x, v s x • P x where
  depends v v' h := by dsimp only; rw [h s (mem_singleton_self s)]
  eq_sum v := by
    have h : ∀ ω : S → X, ∑ x, basis ω s x • P x = P (ω s) := fun ω => by
      rw [sum_eq_single_of_mem (ω s) (mem_univ _) fun x _ hx => by simp [basis, hx]]
      simp [basis]
    simp only [h, prod_singleton]
    exact (sum_choices_singleton s x₀ fun x => v s x • P x).symm

theorem complete_single [Fintype n] [DecidableEq m] {V J : Type*} [Fintype J] (j₀ : J)
    (a : S → J → V) (s : S) (K : V → Matrix n m ℂ) (h : ∑ j, (K (a s j))ᴴ * K (a s j) = 1) :
    Complete j₀ a {s} fun v => K (v s) where
  depends v v' h := by dsimp only; rw [h s (mem_singleton_self s)]
  sum_eq_one := (sum_choices_singleton s j₀ fun j => (K (a s j))ᴴ * K (a s j)).trans h

/-- The product of the operators of the locations in a list, where only those in `A` act. -/
theorem expansion_list [DecidableEq X] [Fintype n] [DecidableEq n] (x₀ : X)
    (P : S → X → Matrix n n ℂ) (p : S → Prop) [DecidablePred p]
    {ls : List S} (hl : ls.Nodup) : Expansion x₀ (ls.toFinset.filter p) fun v =>
      (ls.map fun s => if p s then ∑ x, v s x • P s x else 1).prod := by
  induction ls with
  | nil => simpa using expansion_const x₀ (1 : Matrix n n ℂ)
  | cons s ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 := ih h2
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, filter_insert]
    by_cases hp : p s
    · simp only [hp, ite_true]
      rw [insert_eq]
      exact (expansion_single x₀ s (P s)).mul (by simp [h1]) h3
    · simp only [hp, ite_false, one_mul]
      exact h3

theorem complete_list [Fintype n] [DecidableEq n] {V J : Type*} [Fintype J] (j₀ : J) (a : S → J → V)
    (K : S → V → Matrix n n ℂ) (p : S → Prop) [DecidablePred p]
    (h : ∀ s, p s → ∑ j, (K s (a s j))ᴴ * K s (a s j) = 1) {ls : List S} (hl : ls.Nodup) :
    Complete j₀ a (ls.toFinset.filter p) fun v =>
      (ls.map fun s => if p s then K s (v s) else 1).prod := by
  induction ls with
  | nil => simpa using complete_const j₀ a (C := (1 : Matrix n n ℂ)) (by simp)
  | cons s ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 := ih h2
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, filter_insert]
    by_cases hp : p s
    · simp only [hp, ite_true]
      rw [insert_eq]
      exact (complete_single j₀ a s (K s) (h s hp)).mul (by simp [h1]) h3
    · simp only [hp, ite_false, one_mul]
      exact h3

end LocalFamilies
