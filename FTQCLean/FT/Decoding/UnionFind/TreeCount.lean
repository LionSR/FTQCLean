/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Local
import Mathlib.Basic.Real.Basic

/-!
# The weight of the connected edge sets of a graph

Let every edge `e` of a finite graph with open vertices have a weight `w e ≥ 0`, and let the weight
of a set of edges be the product of the weights of its elements. Two edges are adjacent if they
share a vertex that is not open. The sum of the weights of all connected sets that contain a given
edge is finite uniformly in the size of the graph if the weights are small. The criterion used here
is that of a branching process: if a function `τ ≥ 1` on the vertices satisfies

  `∏ (1 + w e · τ (other end of e)) ≤ τ v`

for every vertex `v` that is not open, where `e` ranges over all edges at `v` except any one of
them, then the connected sets that contain the edge `e₀ = {a, b}` have total weight at most
`w e₀ · τ a · τ b` (`sum_connected_le`). For equal weights on a graph of degree `Δ` this holds up to
`w = (Δ - 2)^(Δ - 2) / (Δ - 1)^(Δ - 1)`, the critical weight of the trees of degree `Δ`. The usual
bound for the number of connected sets corresponds to `1 / (e Δ')` with the larger degree `Δ'` of
the edge graph.

The proof explores a connected set from a vertex `v`: an edge `e` of the set at `v` splits it into
the part that is connected to `v` without `e` and a part connected to the other end of `e`.
-/

open Finset

namespace UnionFind

variable {V E : Type*} [DecidableEq V] {ends : E → V × V} {O : V → Prop}

variable (ends) in
/-- The end of `e` that is not `v`; it is `v` for a loop at `v`. -/
def otherEnd (e : E) (v : V) : V := if (ends e).1 = v then (ends e).2 else (ends e).1

theorem inc_otherEnd (e : E) (v : V) : Inc ends e (otherEnd ends e v) := by
  unfold otherEnd Inc
  split_ifs <;> simp

theorem eq_or_eq_of_inc {e : E} {v x : V} (hv : Inc ends e v) (hx : Inc ends e x) :
    x = v ∨ x = otherEnd ends e v := by
  unfold otherEnd
  unfold Inc at hv hx
  split_ifs with h
  · rcases hx with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr h'.symm
  · have h2 := hv.resolve_left h
    rcases hx with h' | h'
    · exact Or.inr h'.symm
    · exact Or.inl (h'.symm.trans h2)

variable (ends O) in
/-- The edges of `T` that can be reached from the vertex `v` through edges of `T` and vertices that
are not open. -/
inductive Reach (T : Finset E) (v : V) : E → Prop
  | root {e : E} : e ∈ T → ¬ O v → Inc ends e v → Reach T v e
  | step {e f : E} {x : V} : Reach T v e → f ∈ T → ¬ O x → Inc ends e x → Inc ends f x →
      Reach T v f

omit [DecidableEq V] in
theorem Reach.mem {T : Finset E} {v : V} {e : E} (h : Reach ends O T v e) : e ∈ T := by
  cases h <;> assumption

variable (ends O) in
/-- All edges of `T` can be reached from `v`. -/
def Rooted (v : V) (T : Finset E) : Prop := ∀ e ∈ T, Reach ends O T v e

omit [DecidableEq V] in
theorem Rooted.eq_empty_of_open {v : V} {T : Finset E} (h : Rooted ends O v T) (hv : O v) :
    T = ∅ := by
  have key : ∀ e, ¬ Reach ends O T v e := by
    intro e he
    induction he with
    | root _ h => exact h hv
    | step _ _ _ _ _ ih => exact ih
  exact eq_empty_of_forall_notMem fun e he => key e (h e he)

omit [DecidableEq V] in
theorem Rooted.eq_empty_of_forall {v : V} {T : Finset E} (h : Rooted ends O v T)
    (hv : ∀ e ∈ T, ¬ Inc ends e v) : T = ∅ := by
  have key : ∀ e, ¬ Reach ends O T v e := by
    intro e he
    induction he with
    | root he _ h => exact hv _ he h
    | step _ _ _ _ _ ih => exact ih
  exact eq_empty_of_forall_notMem fun e he => key e (h e he)

variable [DecidableEq E]

open Classical in
/-- **Splitting at an edge.** A set rooted at `v` that contains the edge `e` at `v` consists of `e`,
a set rooted at `v` and a set rooted at the other end of `e`. -/
theorem Rooted.split {v : V} {T : Finset E} {e : E} (h : Rooted ends O v T) (he : e ∈ T)
    (hev : Inc ends e v) : Rooted ends O v ((T.erase e).filter (Reach ends O (T.erase e) v)) ∧
      Rooted ends O (otherEnd ends e v)
        ((T.erase e).filter fun f => ¬ Reach ends O (T.erase e) v f) := by
  set T' := T.erase e
  set A := T'.filter (Reach ends O T' v)
  set B := T'.filter fun f => ¬ Reach ends O T' v f with hB
  have hA : ∀ f, Reach ends O T' v f → Reach ends O A v f := by
    intro f hf
    induction hf with
    | root h1 h2 h3 => exact .root (mem_filter.2 ⟨h1, .root h1 h2 h3⟩) h2 h3
    | step h1 h2 h3 h4 h5 ih =>
      exact .step ih (mem_filter.2 ⟨h2, .step h1 h2 h3 h4 h5⟩) h3 h4 h5
  refine ⟨fun f hf => hA f (mem_filter.1 hf).2, ?_⟩
  have key : ∀ f, Reach ends O T v f →
      f = e ∨ Reach ends O T' v f ∨ Reach ends O B (otherEnd ends e v) f := by
    intro f hf
    induction hf with
    | @root f h1 h2 h3 =>
      by_cases hfe : f = e
      · exact Or.inl hfe
      · exact Or.inr (Or.inl (.root (mem_erase.2 ⟨hfe, h1⟩) h2 h3))
    | @step g f x _ h2 h3 h4 h5 ih =>
      by_cases hfe : f = e
      · exact Or.inl hfe
      have hf' : f ∈ T' := mem_erase.2 ⟨hfe, h2⟩
      by_cases hfA : Reach ends O T' v f
      · exact Or.inr (Or.inl hfA)
      have hfB : f ∈ B := mem_filter.2 ⟨hf', hfA⟩
      rcases ih with rfl | ih | ih
      · rcases eq_or_eq_of_inc hev h4 with rfl | rfl
        · exact Or.inr (Or.inl (.root hf' h3 h5))
        · exact Or.inr (Or.inr (.root hfB h3 h5))
      · exact absurd (.step ih hf' h3 h4 h5) hfA
      · exact Or.inr (Or.inr (.step ih hfB h3 h4 h5))
  intro f hf
  obtain ⟨h1, h2⟩ := mem_filter.1 hf
  obtain ⟨h3, h4⟩ := mem_erase.1 h1
  exact ((key f (h f h4)).resolve_left h3).resolve_left h2

/-! ### The sum over rooted sets -/

variable {w : E → ℝ} {τ : V → ℝ}

open Classical in
variable (ends O w) in
/-- The total weight of the subsets of `S` rooted at `v`. -/
noncomputable def rootedSum (S : Finset E) (v : V) : ℝ :=
  ∑ T ∈ S.powerset with Rooted ends O v T, ∏ e ∈ T, w e

omit [DecidableEq V] [DecidableEq E] in
theorem rootedSum_nonneg (hw : ∀ e, 0 ≤ w e) (S : Finset E) (v : V) :
    0 ≤ rootedSum ends O w S v :=
  sum_nonneg fun _ _ => prod_nonneg fun e _ => hw e

open Classical in
/-- The sets that contain the edge `e` at `v`. -/
theorem sum_rooted_mem_le (hw : ∀ e, 0 ≤ w e) {S : Finset E} {v : V} {e : E}
    (hev : Inc ends e v) :
    ∑ T ∈ S.powerset with Rooted ends O v T ∧ e ∈ T, ∏ f ∈ T, w f ≤
      w e * (rootedSum ends O w (S.erase e) v *
        rootedSum ends O w (S.erase e) (otherEnd ends e v)) := by
  let φ : Finset E → Finset E × Finset E := fun T =>
    ((T.erase e).filter (Reach ends O (T.erase e) v),
      (T.erase e).filter fun f => ¬ Reach ends O (T.erase e) v f)
  have hunion : ∀ T, (φ T).1 ∪ (φ T).2 = T.erase e := fun T => filter_union_filter_not_eq _ _
  have hinj : Set.InjOn φ (S.powerset.filter fun T => Rooted ends O v T ∧ e ∈ T) := by
    intro T hT T' hT' h
    rw [← insert_erase (mem_filter.1 hT).2.2, ← insert_erase (mem_filter.1 hT').2.2, ← hunion,
      ← hunion T', h]
  rw [rootedSum, rootedSum, sum_mul_sum, ← sum_product', mul_sum]
  calc _ = ∑ x ∈ (S.powerset.filter fun T => Rooted ends O v T ∧ e ∈ T).image φ,
        w e * ((∏ f ∈ x.1, w f) * ∏ f ∈ x.2, w f) := by
        rw [sum_image hinj]
        refine sum_congr rfl fun T hT => ?_
        rw [← mul_prod_erase _ _ (mem_filter.1 hT).2.2]
        congr 1
        exact (prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
          mul_nonneg (hw e) (mul_nonneg (prod_nonneg fun f _ => hw f) (prod_nonneg fun f _ => hw f))
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hx
        obtain ⟨hTS, hTr, heT⟩ := mem_filter.1 hT
        obtain ⟨h1, h2⟩ := hTr.split heT hev
        have hsub : T.erase e ⊆ S.erase e := erase_subset_erase e (mem_powerset.1 hTS)
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hsub), h1⟩,
          mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hsub), h2⟩⟩

variable [Fintype E]

open Classical in
/-- **The rooted sets have bounded weight.** -/
theorem rootedSum_le (hw : ∀ e, 0 ≤ w e) (hτ1 : ∀ v, 1 ≤ τ v)
    (hτ : ∀ v, ¬ O v → ∀ e₀, Inc ends e₀ v →
      ∏ e with Inc ends e v ∧ e ≠ e₀, (1 + w e * τ (otherEnd ends e v)) ≤ τ v)
    (S : Finset E) (v : V) : rootedSum ends O w S v ≤
      ∏ e ∈ S with Inc ends e v, (1 + w e * τ (otherEnd ends e v)) := by
  have hpos : ∀ e v, 1 ≤ 1 + w e * τ (otherEnd ends e v) := fun e v =>
    le_add_of_nonneg_right (mul_nonneg (hw e) (zero_le_one.trans (hτ1 _)))
  induction hn : #S using Nat.strong_induction_on generalizing S v with
  | _ n ih =>
    have hone : ∀ v, (∀ T ⊆ S, Rooted ends O v T → T = ∅) → rootedSum ends O w S v ≤ 1 := by
      intro v h
      refine (sum_le_sum_of_subset_of_nonneg (t := {∅}) (fun T hT => ?_) fun T _ _ =>
        prod_nonneg fun e _ => hw e).trans (by simp)
      obtain ⟨h1, h2⟩ := mem_filter.1 hT
      exact mem_singleton.2 (h T (mem_powerset.1 h1) h2)
    have hprod : ∀ S : Finset E, 1 ≤ ∏ e ∈ S, (1 + w e * τ (otherEnd ends e v)) := fun S =>
      one_le_prod₀ fun e _ => hpos e v
    by_cases hv : O v
    · exact (hone v fun T _ hT => hT.eq_empty_of_open hv).trans (hprod _)
    by_cases hS : ∃ e ∈ S, Inc ends e v
    swap
    · push Not at hS
      exact (hone v fun T hTS hT => hT.eq_empty_of_forall fun e he => hS e (hTS he)).trans
        (hprod _)
    obtain ⟨e, heS, hev⟩ := hS
    have hlt : #(S.erase e) < n := hn ▸ card_erase_lt_of_mem heS
    have h1 := ih _ hlt (S.erase e) v rfl
    -- the other end
    have h2 : rootedSum ends O w (S.erase e) (otherEnd ends e v) ≤ τ (otherEnd ends e v) := by
      set u := otherEnd ends e v
      by_cases hu : O u
      · refine le_trans ?_ (hτ1 u)
        refine (sum_le_sum_of_subset_of_nonneg (t := {∅}) (fun T hT => ?_) fun T _ _ =>
          prod_nonneg fun e _ => hw e).trans (by simp)
        exact mem_singleton.2 ((mem_filter.1 hT).2.eq_empty_of_open hu)
      · refine (ih _ hlt (S.erase e) u rfl).trans ((prod_le_prod_of_subset_of_one_le₀
          (fun f hf => ?_) (fun f _ => zero_le_one.trans (hpos f u)) fun f _ _ => hpos f u).trans
          (hτ u hu e (inc_otherEnd e v)))
        obtain ⟨h3, h4⟩ := mem_filter.1 hf
        exact mem_filter.2 ⟨mem_univ _, h4, (mem_erase.1 h3).1⟩
    -- the sets with and without `e`
    have h3 : rootedSum ends O w S v ≤ rootedSum ends O w (S.erase e) v +
        w e * (rootedSum ends O w (S.erase e) v *
          rootedSum ends O w (S.erase e) (otherEnd ends e v)) := by
      have h4 : rootedSum ends O w S v =
          ∑ T ∈ S.powerset with Rooted ends O v T ∧ e ∉ T, ∏ f ∈ T, w f +
          ∑ T ∈ S.powerset with Rooted ends O v T ∧ e ∈ T, ∏ f ∈ T, w f := by
        rw [rootedSum, ← sum_filter_not_add_sum_filter _ (fun T => e ∈ T), filter_filter,
          filter_filter]
      rw [h4]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ =>
        prod_nonneg fun e _ => hw e) (sum_rooted_mem_le hw hev)
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨mem_powerset.2 (subset_erase.2 ⟨mem_powerset.1 h5, h7⟩), h6⟩
    have h5 : ∏ f ∈ S with Inc ends f v, (1 + w f * τ (otherEnd ends f v)) =
        (1 + w e * τ (otherEnd ends e v)) *
          ∏ f ∈ (S.erase e) with Inc ends f v, (1 + w f * τ (otherEnd ends f v)) := by
      rw [filter_erase]
      exact (mul_prod_erase (S.filter fun f => Inc ends f v)
        (fun f => 1 + w f * τ (otherEnd ends f v)) (mem_filter.2 ⟨heS, hev⟩)).symm
    have h0 := rootedSum_nonneg (ends := ends) (O := O) hw (S.erase e) v
    rw [h5]
    calc _ ≤ rootedSum ends O w (S.erase e) v +
          w e * (rootedSum ends O w (S.erase e) v * τ (otherEnd ends e v)) := by
          refine h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 h0) (hw e)))
      _ = (1 + w e * τ (otherEnd ends e v)) * rootedSum ends O w (S.erase e) v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (hpos e v))

open Classical in
/-- A set rooted at an end of `e` that does not use `e` has weight at most `τ`. -/
theorem rootedSum_erase_le (hw : ∀ e, 0 ≤ w e) (hτ1 : ∀ v, 1 ≤ τ v)
    (hτ : ∀ v, ¬ O v → ∀ e₀, Inc ends e₀ v →
      ∏ e with Inc ends e v ∧ e ≠ e₀, (1 + w e * τ (otherEnd ends e v)) ≤ τ v)
    (S : Finset E) {v : V} {e : E} (hev : Inc ends e v) :
    rootedSum ends O w (S.erase e) v ≤ τ v := by
  by_cases hv : O v
  · refine le_trans ?_ (hτ1 v)
    refine (sum_le_sum_of_subset_of_nonneg (t := {∅}) (fun T hT => ?_) fun T _ _ =>
      prod_nonneg fun e _ => hw e).trans (by simp)
    exact mem_singleton.2 ((mem_filter.1 hT).2.eq_empty_of_open hv)
  · have hpos : ∀ f, 1 ≤ 1 + w f * τ (otherEnd ends f v) := fun f =>
      le_add_of_nonneg_right (mul_nonneg (hw f) (zero_le_one.trans (hτ1 _)))
    refine (rootedSum_le hw hτ1 hτ (S.erase e) v).trans ((prod_le_prod_of_subset_of_one_le₀
      (fun f hf => ?_) (fun f _ => zero_le_one.trans (hpos f)) fun f _ _ => hpos f).trans
      (hτ v hv e hev))
    obtain ⟨h3, h4⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨mem_univ _, h4, (mem_erase.1 h3).1⟩

/-! ### Connected sets -/

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A connected set can be reached from every end of one of its edges that is not open. -/
theorem rooted_of_connected {T : Finset E} (hT : (edgeGraph ends O).IsConnectedFinset T) {e : E}
    (he : e ∈ T) {v : V} (hv : ¬ O v) (hev : Inc ends e v) : Rooted ends O v T := by
  intro f hf
  have key : ∀ (x y : (T : Set E)) (_ : ((edgeGraph ends O).induce (T : Set E)).Walk x y),
      Reach ends O T v x.val → Reach ends O T v y.val := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y _ h _ ih =>
      intro hx
      obtain ⟨-, u, hu, h1, h2⟩ := h
      exact ih (.step hx (mem_coe.1 y.property) hu h1 h2)
  obtain ⟨p⟩ := hT.preconnected ⟨e, mem_coe.2 he⟩ ⟨f, mem_coe.2 hf⟩
  exact key _ _ p (.root he hv hev)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A connected set that contains an edge between open vertices has no other edge. -/
theorem eq_of_connected_of_open {T : Finset E} (hT : (edgeGraph ends O).IsConnectedFinset T)
    {e f : E} (he : e ∈ T) (hf : f ∈ T) (h1 : O (ends e).1) (h2 : O (ends e).2) : f = e := by
  obtain ⟨p⟩ := hT.preconnected ⟨e, mem_coe.2 he⟩ ⟨f, mem_coe.2 hf⟩
  cases p with
  | nil => rfl
  | cons h _ =>
    obtain ⟨-, u, hu, h3 | h3, -⟩ := h
    · exact absurd (h3 ▸ h1) hu
    · exact absurd (h3 ▸ h2) hu

open Classical in
/-- **The connected sets that contain the edge `e₀`** have total weight at most
`w e₀ · τ a · τ b`, where `a` and `b` are its ends. -/
theorem sum_connected_mem_le (hw : ∀ e, 0 ≤ w e) (hτ1 : ∀ v, 1 ≤ τ v)
    (hτ : ∀ v, ¬ O v → ∀ e₀, Inc ends e₀ v →
      ∏ e with Inc ends e v ∧ e ≠ e₀, (1 + w e * τ (otherEnd ends e v)) ≤ τ v) (e₀ : E) :
    ∑ T ∈ (univ : Finset E).powerset with (edgeGraph ends O).IsConnectedFinset T ∧ e₀ ∈ T,
      ∏ e ∈ T, w e ≤ w e₀ * (τ (ends e₀).1 * τ (ends e₀).2) := by
  have hτ0 : ∀ v, 0 ≤ τ v := fun v => zero_le_one.trans (hτ1 v)
  have key : ∀ v, ¬ O v → Inc ends e₀ v →
      ∑ T ∈ (univ : Finset E).powerset with (edgeGraph ends O).IsConnectedFinset T ∧ e₀ ∈ T,
        ∏ e ∈ T, w e ≤ w e₀ * (τ v * τ (otherEnd ends e₀ v)) := by
    intro v hv hev
    refine (sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ =>
      prod_nonneg fun e _ => hw e).trans ((sum_rooted_mem_le (O := O) hw hev).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (rootedSum_erase_le hw hτ1 hτ univ hev)
          (rootedSum_erase_le hw hτ1 hτ univ (inc_otherEnd e₀ v)) (rootedSum_nonneg hw _ _)
          (hτ0 v)) (hw e₀)))
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hT
    exact mem_filter.2 ⟨h1, rooted_of_connected h2 h3 hv hev, h3⟩
  by_cases h1 : O (ends e₀).1
  · by_cases h2 : O (ends e₀).2
    · refine (sum_le_sum_of_subset_of_nonneg (t := {{e₀}}) (fun T hT => ?_) fun T _ _ =>
        prod_nonneg fun e _ => hw e).trans ?_
      · obtain ⟨-, h3, h4⟩ := mem_filter.1 hT
        refine mem_singleton.2 (eq_singleton_iff_unique_mem.2 ⟨h4, fun f hf => ?_⟩)
        exact eq_of_connected_of_open h3 h4 hf h1 h2
      · rw [sum_singleton, prod_singleton]
        exact le_mul_of_one_le_right (hw e₀) (one_le_mul_of_one_le_of_one_le (hτ1 _) (hτ1 _))
    · have h3 : otherEnd ends e₀ (ends e₀).2 = (ends e₀).1 :=
        ite_eq_right fun h : (ends e₀).1 = (ends e₀).2 => h2 (h ▸ h1)
      have := key _ h2 (Or.inr rfl)
      rwa [h3, mul_comm (τ _)] at this
  · have h3 : otherEnd ends e₀ (ends e₀).1 = (ends e₀).2 := ite_eq_left rfl
    have := key _ h1 (Or.inl rfl)
    rwa [h3] at this

end UnionFind
