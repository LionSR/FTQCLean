/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Deterministic communication complexity: rectangles and fooling sets

A deterministic two-party **protocol** (`CommunicationComplexity.Protocol X Y`) is a binary tree
whose internal nodes are owned by Alice (who holds `x : X` and sends a bit `f x`) or Bob (who holds
`y : Y` and sends `g y`), and whose leaves are labelled by output bits. Its cost is its depth.

* `CommunicationComplexity.path_rect`: the **rectangle property**: if `(x, y)` and `(x', y')`
  produce the same transcript, so does `(x, y')`. Hence each transcript's input set is a
  combinatorial rectangle.
* `CommunicationComplexity.card_leafPaths_le`: a depth-`d` protocol has at most `2^d` transcripts.
* `CommunicationComplexity.fooling_set`: if `S` is a **fooling set** for `f` with value `b`
  (`f = b` on `S`, and for distinct `(x, y), (x', y') ∈ S` one of `f x y'`, `f x' y` differs
  from `b`), any protocol computing `f` has at least `|S|` transcripts with output `b`; so
  `|S| ≤ 2^depth`, and `|S| + 1 ≤ 2^depth` if `f` is not constant.
* `CommunicationComplexity.eq_lower_bound`: **equality on `n` bits needs `n + 1` bits** of
  communication.

## References

* A. C.-C. Yao, *Some complexity questions related to distributive computing*, STOC (1979).
* E. Kushilevitz, N. Nisan, *Communication Complexity*, CUP 1997, ch. 1.
-/

open Finset

namespace CommunicationComplexity

universe u v

/-- A deterministic two-party protocol. -/
inductive Protocol (X : Type u) (Y : Type v) : Type (max u v)
  | leaf (b : Bool) : Protocol X Y
  | alice (f : X → Bool) (p0 p1 : Protocol X Y) : Protocol X Y
  | bob (g : Y → Bool) (p0 p1 : Protocol X Y) : Protocol X Y

namespace Protocol

variable {X : Type u} {Y : Type v}

/-- The output of a protocol. -/
def eval : Protocol X Y → X → Y → Bool
  | leaf b, _, _ => b
  | alice f p0 p1, x, y => if f x then eval p1 x y else eval p0 x y
  | bob g p0 p1, x, y => if g y then eval p1 x y else eval p0 x y

/-- The communication cost (depth). -/
def depth : Protocol X Y → ℕ
  | leaf _ => 0
  | alice _ p0 p1 => max (depth p0) (depth p1) + 1
  | bob _ p0 p1 => max (depth p0) (depth p1) + 1

/-- The transcript (sequence of bits exchanged). -/
def path : Protocol X Y → X → Y → List Bool
  | leaf _, _, _ => []
  | alice f p0 p1, x, y => if f x then true :: path p1 x y else false :: path p0 x y
  | bob g p0 p1, x, y => if g y then true :: path p1 x y else false :: path p0 x y

/-- The transcripts ending in a leaf labelled `b`. -/
def leafPaths (b : Bool) : Protocol X Y → Finset (List Bool)
  | leaf c => if c = b then {[]} else ∅
  | alice _ p0 p1 => (leafPaths b p0).image (List.cons false) ∪
      (leafPaths b p1).image (List.cons true)
  | bob _ p0 p1 => (leafPaths b p0).image (List.cons false) ∪
      (leafPaths b p1).image (List.cons true)

/-- `P` computes `F`. -/
def Computes (P : Protocol X Y) (F : X → Y → Bool) : Prop := ∀ x y, P.eval x y = F x y

end Protocol

open Protocol

variable {X : Type u} {Y : Type v}

theorem path_mem (P : Protocol X Y) (x : X) (y : Y) : P.path x y ∈ P.leafPaths (P.eval x y) := by
  induction P with
  | leaf b => simp [path, leafPaths, eval]
  | alice f p0 p1 ih0 ih1 =>
    simp only [path, leafPaths, eval]
    split_ifs
    · exact mem_union_right _ (mem_image_of_mem _ ih1)
    · exact mem_union_left _ (mem_image_of_mem _ ih0)
  | bob g p0 p1 ih0 ih1 =>
    simp only [path, leafPaths, eval]
    split_ifs
    · exact mem_union_right _ (mem_image_of_mem _ ih1)
    · exact mem_union_left _ (mem_image_of_mem _ ih0)

/-- The output is determined by the transcript. -/
theorem eval_eq_of_path {P : Protocol X Y} {x x' : X} {y y' : Y}
    (h : P.path x y = P.path x' y') : P.eval x y = P.eval x' y' := by
  induction P with
  | leaf b => rfl
  | alice f p0 p1 ih0 ih1 =>
    simp only [path] at h
    simp only [eval]
    split_ifs at h ⊢ <;> simp_all
  | bob g p0 p1 ih0 ih1 =>
    simp only [path] at h
    simp only [eval]
    split_ifs at h ⊢ <;> simp_all

/-- **The rectangle property.** -/
theorem path_rect {P : Protocol X Y} {x x' : X} {y y' : Y}
    (h : P.path x y = P.path x' y') : P.path x y' = P.path x y := by
  induction P with
  | leaf b => rfl
  | alice f p0 p1 ih0 ih1 =>
    simp only [path] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  | bob g p0 p1 ih0 ih1 =>
    simp only [path] at h ⊢
    split_ifs at h ⊢ <;> simp_all

/-- A depth-`d` protocol has at most `2^d` transcripts. -/
theorem card_leafPaths_le (P : Protocol X Y) :
    (P.leafPaths true).card + (P.leafPaths false).card ≤ 2 ^ P.depth := by
  induction P with
  | leaf b => cases b <;> simp [leafPaths, depth]
  | alice f p0 p1 ih0 ih1 =>
    simp only [leafPaths, depth]
    have h1 := card_union_le ((p0.leafPaths true).image (List.cons false))
      ((p1.leafPaths true).image (List.cons true))
    have h2 := card_union_le ((p0.leafPaths false).image (List.cons false))
      ((p1.leafPaths false).image (List.cons true))
    have := card_image_le (s := p0.leafPaths true) (f := List.cons false)
    have := card_image_le (s := p1.leafPaths true) (f := List.cons true)
    have := card_image_le (s := p0.leafPaths false) (f := List.cons false)
    have := card_image_le (s := p1.leafPaths false) (f := List.cons true)
    have e0 : 2 ^ p0.depth ≤ 2 ^ max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have e1 : 2 ^ p1.depth ≤ 2 ^ max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega
  | bob g p0 p1 ih0 ih1 =>
    simp only [leafPaths, depth]
    have h1 := card_union_le ((p0.leafPaths true).image (List.cons false))
      ((p1.leafPaths true).image (List.cons true))
    have h2 := card_union_le ((p0.leafPaths false).image (List.cons false))
      ((p1.leafPaths false).image (List.cons true))
    have := card_image_le (s := p0.leafPaths true) (f := List.cons false)
    have := card_image_le (s := p1.leafPaths true) (f := List.cons true)
    have := card_image_le (s := p0.leafPaths false) (f := List.cons false)
    have := card_image_le (s := p1.leafPaths false) (f := List.cons true)
    have e0 : 2 ^ p0.depth ≤ 2 ^ max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have e1 : 2 ^ p1.depth ≤ 2 ^ max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega

/-- `S` is a fooling set for `F` with value `b`. -/
def IsFooling (F : X → Y → Bool) (b : Bool) (S : Finset (X × Y)) : Prop :=
  (∀ p ∈ S, F p.1 p.2 = b) ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → F p.1 q.2 ≠ b ∨ F q.1 p.2 ≠ b

/-- **Fooling set bound**: a fooling set with value `b` injects into the `b`-transcripts. -/
theorem card_le_leafPaths {F : X → Y → Bool} {b : Bool} {S : Finset (X × Y)}
    (hS : IsFooling F b S) {P : Protocol X Y} (hP : P.Computes F) :
    S.card ≤ (P.leafPaths b).card := by
  refine card_le_card_of_injOn (fun p => P.path p.1 p.2) (fun p hp => ?_) ?_
  · have := path_mem P p.1 p.2
    rwa [hP, hS.1 p hp] at this
  · intro p hp q hq hpq
    by_contra hne
    have h1 := eval_eq_of_path (path_rect hpq)
    have h2 := eval_eq_of_path (path_rect hpq.symm)
    rw [hP, hP, hS.1 p hp] at h1
    rw [hP, hP, hS.1 q hq] at h2
    rcases hS.2 p hp q hq hne with h | h
    · exact h h1
    · exact h h2

/-- **Fooling set lower bound** on the depth. -/
theorem fooling_set {F : X → Y → Bool} {b : Bool} {S : Finset (X × Y)}
    (hS : IsFooling F b S) {P : Protocol X Y} (hP : P.Computes F) : S.card ≤ 2 ^ P.depth := by
  have h := card_le_leafPaths hS hP
  have := card_leafPaths_le P
  cases b <;> omega

/-- If moreover `F` takes the other value somewhere, `|S| + 1 ≤ 2^depth`. -/
theorem fooling_set_succ {F : X → Y → Bool} {b : Bool} {S : Finset (X × Y)}
    (hS : IsFooling F b S) {x₀ : X} {y₀ : Y} (h₀ : F x₀ y₀ ≠ b) {P : Protocol X Y}
    (hP : P.Computes F) : S.card + 1 ≤ 2 ^ P.depth := by
  have h := card_le_leafPaths hS hP
  have := card_leafPaths_le P
  have hmem := path_mem P x₀ y₀
  rw [hP] at hmem
  have hpos : 0 < (P.leafPaths (F x₀ y₀)).card := card_pos.mpr ⟨_, hmem⟩
  cases b <;> cases hF : F x₀ y₀ <;> rw [hF] at hpos h₀ <;> simp at h₀ <;> omega

/-- **Equality needs `n + 1` bits.** Any protocol computing `EQ(x, y) = [x = y]` on `n ≥ 1` bit
strings has depth at least `n + 1`. -/
theorem eq_lower_bound {n : ℕ} (hn : 0 < n) {P : Protocol (Fin n → Bool) (Fin n → Bool)}
    (hP : P.Computes fun x y => decide (x = y)) : n + 1 ≤ P.depth := by
  classical
  let S : Finset ((Fin n → Bool) × (Fin n → Bool)) := univ.image fun x => (x, x)
  have hcard : S.card = 2 ^ n := by
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hS : IsFooling (fun x y => decide (x = y)) true S := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => Or.inl ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      simp
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      obtain ⟨y, -, rfl⟩ := mem_image.mp hq
      have : x ≠ y := fun h => hpq (h ▸ rfl)
      simpa using this
  have h0 : (fun x y : Fin n → Bool => decide (x = y)) (fun _ => false) (fun _ => true) ≠ true := by
    have : (fun _ : Fin n => false) ≠ fun _ => true := fun h => by
      simpa using congrFun h ⟨0, hn⟩
    simpa using this
  have := fooling_set_succ hS h0 hP
  rw [hcard] at this
  by_contra hlt
  have : 2 ^ P.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CommunicationComplexity
