/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Basic

/-!
# Sensitivity, block sensitivity, certificates and decision trees

For a Boolean function `f : {0,1}ⁿ → {0,1}` and an input `x`:

* a coordinate `i` is **sensitive** if flipping `xᵢ` changes `f`;
* a block `B` is **sensitive** if flipping all of `x_B` changes `f`; the **block sensitivity**
  is the largest number of pairwise disjoint sensitive blocks;
* a set `S` is a **certificate** if every `y` agreeing with `x` on `S` has `f y = f x`;
* a **decision tree** computes `f` by adaptively querying coordinates.

Main results, giving the chain `s(f, x) ≤ bs(f, x) ≤ C(f, x) ≤ D(f)`:

* `ComplexityMeasures.card_sensitive_eq_blocks`: the sensitive coordinates form a family of
  disjoint sensitive (singleton) blocks, so `s ≤ bs`;
* `ComplexityMeasures.card_blocks_le_cert`: every family of disjoint sensitive blocks is at most
  as large as any certificate, so `bs ≤ C`;
* `ComplexityMeasures.exists_cert_le_depth`: the coordinates queried by a decision tree on input
  `x` form a certificate of size at most its depth, so `C ≤ D`;
* `ComplexityMeasures.sensitivity_le_depth`: in particular `s(f, x) ≤ D(f)`.

## References

* H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theoret. Comput. Sci. 288 (2002).
* N. Nisan, *CREW PRAMs and decision trees*, SIAM J. Comput. 20 (1991).
-/

open Finset

namespace ComplexityMeasures

variable {n : ℕ}

/-- Flip the coordinates of `x` in `B`. -/
def flipSet (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ B then !x j else x j

/-- `B` is a sensitive block of `f` at `x`. -/
def Sensitive (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (B : Finset (Fin n)) : Prop :=
  f (flipSet x B) ≠ f x

/-- The sensitive coordinates of `f` at `x`. -/
def sens (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => f (flipSet x {i}) ≠ f x

/-- `S` is a certificate for `f` at `x`. -/
def IsCert (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = f x

/-- A family of pairwise disjoint sensitive blocks. -/
def IsBlockFamily (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, Sensitive f x B) ∧ ∀ B ∈ F, ∀ B' ∈ F, B ≠ B' → Disjoint B B'

/-- **`s ≤ bs`.** The singletons of sensitive coordinates form a family of disjoint sensitive
blocks of the same size. -/
theorem card_sensitive_eq_blocks (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    IsBlockFamily f x ((sens f x).image fun i => {i}) ∧
      ((sens f x).image fun i => ({i} : Finset (Fin n))).card = (sens f x).card := by
  refine ⟨⟨fun B hB => ?_, fun B hB B' hB' hne => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hi).2
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hB
    obtain ⟨j, -, rfl⟩ := mem_image.mp hB'
    rw [disjoint_singleton]
    rintro rfl
    exact hne rfl
  · exact card_image_of_injective _ fun i j h => singleton_injective h

/-- **`bs ≤ C`.** Every sensitive block meets every certificate; disjoint blocks meet it in
distinct points. -/
theorem card_blocks_le_cert {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {F : Finset (Finset (Fin n))} (hF : IsBlockFamily f x F) {S : Finset (Fin n)}
    (hS : IsCert f x S) : F.card ≤ S.card := by
  classical
  have hmeet : ∀ B ∈ F, (B ∩ S).Nonempty := by
    intro B hB
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hF.1 B hB (hS _ fun i hi => ?_)
    have : i ∉ B := fun hiB => by
      have : i ∈ B ∩ S := mem_inter.mpr ⟨hiB, hi⟩
      rw [h] at this
      exact absurd this (notMem_empty i)
    simp [flipSet, this]
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint fun B => B ∩ S :=
    fun B hB B' hB' hne => (hF.2 B hB B' hB' hne).mono inter_subset_left inter_subset_left
  calc F.card = ∑ _B ∈ F, 1 := by simp
    _ ≤ ∑ B ∈ F, (B ∩ S).card := sum_le_sum fun B hB => (hmeet B hB).card_pos
    _ = (F.biUnion fun B => B ∩ S).card := (card_biUnion hdisj).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun B _ => inter_subset_right)

/-- A Boolean decision tree on `n` variables. -/
inductive BTree (n : ℕ) : Type
  | leaf (b : Bool) : BTree n
  | node (i : Fin n) (t0 t1 : BTree n) : BTree n

namespace BTree

/-- The value computed by a decision tree. -/
def eval : BTree n → (Fin n → Bool) → Bool
  | leaf b, _ => b
  | node i t0 t1, x => if x i then eval t1 x else eval t0 x

/-- The depth of a decision tree. -/
def depth : BTree n → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max (depth t0) (depth t1) + 1

/-- The coordinates queried on input `x`. -/
def queried : BTree n → (Fin n → Bool) → Finset (Fin n)
  | leaf _, _ => ∅
  | node i t0 t1, x => insert i (if x i then queried t1 x else queried t0 x)

theorem card_queried_le (T : BTree n) (x : Fin n → Bool) : (T.queried x).card ≤ T.depth := by
  induction T with
  | leaf b => simp [queried, depth]
  | node i t0 t1 ih0 ih1 =>
    simp only [queried, depth]
    refine (card_insert_le _ _).trans ?_
    split_ifs
    · have := ih1; omega
    · have := ih0; omega

/-- The queried coordinates form a certificate. -/
theorem isCert_queried (T : BTree n) (x : Fin n → Bool) : IsCert T.eval x (T.queried x) := by
  induction T with
  | leaf b => intro y _; rfl
  | node i t0 t1 ih0 ih1 =>
    intro y hy
    have hi : y i = x i := hy i (mem_insert_self _ _)
    simp only [eval, hi]
    split_ifs with hx
    · refine ih1 y fun j hj => hy j ?_
      simp only [queried, hx, ite_true]
      exact mem_insert_of_mem hj
    · refine ih0 y fun j hj => hy j ?_
      simp only [queried, hx]
      exact mem_insert_of_mem hj

end BTree

/-- **`C ≤ D`.** If a depth-`d` decision tree computes `f`, every input has a certificate of size
at most `d`. -/
theorem exists_cert_le_depth {f : (Fin n → Bool) → Bool} {T : BTree n}
    (hT : ∀ x, T.eval x = f x) (x : Fin n → Bool) :
    ∃ S, IsCert f x S ∧ S.card ≤ T.depth := by
  refine ⟨T.queried x, fun y hy => ?_, T.card_queried_le x⟩
  rw [← hT, ← hT]
  exact T.isCert_queried x y hy

/-- **The chain `s ≤ bs ≤ C ≤ D`**: the sensitivity at any input is at most the depth of any
decision tree computing `f`; more precisely every family of disjoint sensitive blocks has at most
`D(f)` members. -/
theorem blocks_le_depth {f : (Fin n → Bool) → Bool} {T : BTree n} (hT : ∀ x, T.eval x = f x)
    {x : Fin n → Bool} {F : Finset (Finset (Fin n))} (hF : IsBlockFamily f x F) :
    F.card ≤ T.depth := by
  obtain ⟨S, hS, hcard⟩ := exists_cert_le_depth hT x
  exact (card_blocks_le_cert hF hS).trans hcard

theorem sensitivity_le_depth {f : (Fin n → Bool) → Bool} {T : BTree n}
    (hT : ∀ x, T.eval x = f x) (x : Fin n → Bool) : (sens f x).card ≤ T.depth := by
  obtain ⟨hF, hcard⟩ := card_sensitive_eq_blocks f x
  rw [← hcard]
  exact blocks_le_depth hT hF

/-- **Parity is maximally hard**: any decision tree computing the parity of `n` bits has depth
`n`, since every coordinate is sensitive at every input. -/
theorem parity_depth {T : BTree n}
    (hT : ∀ x, T.eval x = decide (Odd (univ.filter fun i => x i = true).card)) :
    n ≤ T.depth := by
  have h := sensitivity_le_depth hT (fun _ => false)
  have hs : sens (fun x : Fin n → Bool => decide (Odd (univ.filter fun i => x i = true).card))
      (fun _ => false) = univ := by
    ext i
    simp only [sens, mem_filter, mem_univ, true_and, iff_true, flipSet]
    have : (univ.filter fun j : Fin n => (if j ∈ ({i} : Finset (Fin n)) then !false else false)
        = true) = {i} := by
      ext j
      simp
    rw [this]
    simp
  rw [hs, card_univ, Fintype.card_fin] at h
  exact h

end ComplexityMeasures
