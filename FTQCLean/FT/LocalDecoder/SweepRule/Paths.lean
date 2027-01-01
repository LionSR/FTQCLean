/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Explanation

/-!
# Explanations of connected sets

`System.reg_cluster` explains one cluster. Here a path of points of the times `s` and `s + 1` is
explained. The two times together are needed to compare the errors before and after a round.

* `System.rep`: a point of the time `s + 1` that is not a noise point is represented by its excuses.
* `System.exists_cover_path`: **the points along a path have a common explanation.**
-/

open Finset

namespace SweepRule.System

variable {V ι : Type} [Fintype ι] {Y : System V ι} {G : SimpleGraph (ℕ × V)} {ℓ : ι → V → ℤ}
  {lam α β φ : ℤ} {s : ℕ}

/-- The points that carry clusters: all points of the time `s`, noise points of the time `s + 1`. -/
def Item (Y : System V ι) (s : ℕ) (j : ℕ × V) : Prop :=
  j.1 = s ∧ j.2 ∈ Y.occ s ∨ j.1 = s + 1 ∧ j.2 ∈ Y.noise (s + 1)

/-- A union of clusters with explanations. -/
def CoverP (Y : System V ι) (G : SimpleGraph (ℕ × V)) (ℓ : ι → V → ℤ) (lam α β : ℤ)
    (X : Set (ℕ × V)) : Prop :=
  Reg G (fun k z => ℓ k z.2) lam α β (⋃ j ∈ X, Y.cluster j.1 j.2) (⋃ j ∈ X, Y.noiseBelow j.1 j.2)

theorem time_le_of_mem_noiseBelow {t : ℕ} {x : V} {z : ℕ × V} (h : z ∈ Y.noiseBelow t x) :
    z.1 ≤ t := by
  obtain ⟨⟨y, -, hy⟩, -⟩ := h
  exact time_le_of_mem_past hy

theorem noiseBelow_of_noise {t : ℕ} {x : V} (hx : x ∈ Y.noise t) :
    Y.noiseBelow t x ⊆ {(t, x)} := by
  rintro z ⟨⟨y, hy, hz⟩, -⟩
  rw [eq_of_conn_noise hx hy] at hz
  cases t with
  | zero => exact hz
  | succ t =>
    rcases hz with rfl | ⟨h, -⟩
    exacts [rfl, absurd hx h.2]

theorem disjoint_items {i j : ℕ × V} (hi : Y.Item s i) (hj : Y.Item s j)
    (h : ¬ (i.1 = j.1 ∧ Y.Conn i.1 i.2 j.2)) :
    Disjoint (Y.noiseBelow i.1 i.2) (Y.noiseBelow j.1 j.2) := by
  obtain ⟨t, x⟩ := i
  obtain ⟨t', x'⟩ := j
  by_cases ht : t = t'
  · subst ht
    exact disjoint_noiseBelow fun hc => h ⟨rfl, hc⟩
  · have key : ∀ {a b : V}, b ∈ Y.noise (s + 1) →
        Disjoint (Y.noiseBelow s a) (Y.noiseBelow (s + 1) b) := fun hb =>
      Set.disjoint_left.2 fun z hz hz' => by
        rw [Set.mem_singleton_iff.1 (noiseBelow_of_noise hb hz')] at hz
        exact absurd (time_le_of_mem_noiseBelow hz) (by simp)
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only at h1 h2 h3 h4 <;> subst h1
    · exact absurd h3.symm ht
    · subst h3
      exact key h4
    · subst h3
      exact (key h2).symm
    · exact absurd h3.symm ht

/-- One more item, with a link to the others. -/
theorem CoverP.insert {X : Set (ℕ × V)} (h : Y.CoverP G ℓ lam α β X) (hX : ∀ j ∈ X, Y.Item s j)
    (hβ : 0 ≤ β) (hα : 2 * lam + β * φ ≤ α) {x j : ℕ × V} (hx : x ∈ X) (hj : Y.Item s j)
    (hreg : Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster j.1 j.2) (Y.noiseBelow j.1 j.2))
    (hxj : x = j ∨ G.Adj x j ∧ LinkCost (fun k z => ℓ k z.2) φ x j) :
    Y.CoverP G ℓ lam α β (Insert.insert j X) := by
  by_cases hc : ∃ i ∈ X, i.1 = j.1 ∧ Y.Conn i.1 i.2 j.2
  · obtain ⟨i, hi, hij, hc⟩ := hc
    refine Reg.mono h ?_ (Set.biUnion_mono (Set.subset_insert _ _) fun _ _ => subset_rfl)
    rw [Set.biUnion_insert]
    refine Set.union_subset (Set.Subset.trans ?_ (Set.subset_biUnion_of_mem hi)) subset_rfl
    rw [← hij]
    exact cluster_subset hc
  · push Not at hc
    rcases hxj with rfl | ⟨hadj, hcost⟩
    · exact absurd (conn_refl _ _) (hc x hx rfl)
    · unfold CoverP
      rw [Set.biUnion_insert, Set.biUnion_insert, Set.union_comm,
        Set.union_comm (Y.noiseBelow j.1 j.2)]
      refine Reg.glue h hreg ?_ hβ hα (Set.mem_biUnion hx (mem_cluster_self _ _))
        (mem_cluster_self _ _) hadj hcost
      exact Set.disjoint_iUnion₂_left.2 fun i hi => disjoint_items (hX i hi) hj fun h' =>
        hc i hi h'.1 h'.2

open Classical in
/-- The points that represent a point of the time `s` or `s + 1`, one for every function. -/
noncomputable def rep (Y : System V ι) (s : ℕ) (z : V) (k : ι) : ℕ × V :=
  if z ∈ Y.occ s then (s, z) else if z ∈ Y.noise (s + 1) then (s + 1, z) else (s, Y.exc s z k)

theorem rep_cases (Y : System V ι) (s : ℕ) (z : V) (k : ι) (hz : z ∈ Y.occ s ∪ Y.occ (s + 1)) :
    Y.Item s (Y.rep s z k) ∧ (Y.rep s z k = (s, z) ∨ Y.rep s z k = (s + 1, z) ∨
      Y.Alive (s + 1) z ∧ Y.rep s z k = (s, Y.exc s z k)) := by
  unfold rep
  split_ifs with h1 h2
  · exact ⟨.inl ⟨rfl, h1⟩, .inl rfl⟩
  · exact ⟨.inr ⟨rfl, h2⟩, .inr (.inl rfl)⟩
  · have h3 := hz.resolve_left h1
    exact ⟨.inl ⟨rfl, Y.exc_mem s z k h3 h2⟩, .inr (.inr ⟨⟨h3, h2⟩, rfl⟩)⟩

/-- **The points along a path have a common explanation.** `r x y` is the relation between
neighbours, and their representatives are linked. -/
theorem exists_cover_path [Nonempty ι] (hβ : 0 ≤ β) (hα : 2 * lam + β * φ ≤ α)
    (hℓ : ∀ x, ∑ i, ℓ i x ≤ 0)
    (hreg : ∀ x ∈ Y.occ s, Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s x) (Y.noiseBelow s x))
    {r : V → V → Prop} (hr : ∀ x, x ∈ Y.occ s ∪ Y.occ (s + 1) → r x x)
    (hlink : ∀ x y, r x y → x ∈ Y.occ s ∪ Y.occ (s + 1) ∧ y ∈ Y.occ s ∪ Y.occ (s + 1) ∧
      ∀ k k', Y.rep s x k = Y.rep s y k' ∨ G.Adj (Y.rep s x k) (Y.rep s y k') ∧
        LinkCost (fun k z => ℓ k z.2) φ (Y.rep s x k) (Y.rep s y k'))
    {x y : V} (hx : x ∈ Y.occ s ∪ Y.occ (s + 1)) (h : Relation.ReflTransGen r x y) :
    ∃ X, Y.CoverP G ℓ lam α β X ∧ (∀ k, Y.rep s x k ∈ X ∧ Y.rep s y k ∈ X) ∧
      ∀ j ∈ X, Y.Item s j := by
  classical
  have hitem : ∀ j, Y.Item s j →
      Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster j.1 j.2) (Y.noiseBelow j.1 j.2) := by
    rintro ⟨t, z⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only at h1 h2 <;> subst h1
    exacts [hreg z h2, reg_noise hβ hℓ h2]
  -- add all representatives of a neighbour
  have hadd : ∀ {a b : V}, r a b → ∀ (I : Finset ι) (X : Set (ℕ × V)), Y.CoverP G ℓ lam α β X →
      (∀ j ∈ X, Y.Item s j) → (∃ k, Y.rep s a k ∈ X) → ∃ X', X ⊆ X' ∧ Y.CoverP G ℓ lam α β X' ∧
        (∀ j ∈ X', Y.Item s j) ∧ ∀ k ∈ I, Y.rep s b k ∈ X' := by
    intro a b hab I X h1 h2 h3
    obtain ⟨k₀, hk₀⟩ := h3
    obtain ⟨-, hb, hl⟩ := hlink a b hab
    induction I using Finset.induction_on with
    | empty => exact ⟨X, subset_rfl, h1, h2, by simp⟩
    | insert i I hi ih =>
      obtain ⟨X', e1, e2, e3, e4⟩ := ih
      have hb' := (rep_cases Y s b i hb).1
      refine ⟨Insert.insert (Y.rep s b i) X', e1.trans (Set.subset_insert _ _),
        e2.insert e3 hβ hα (e1 hk₀) hb' (hitem _ hb') (hl k₀ i), ?_, ?_⟩
      · rintro j (rfl | hj)
        exacts [hb', e3 j hj]
      · intro k hk
        rcases mem_insert.1 hk with rfl | hk
        exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (e4 k hk)]
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hx0 := (rep_cases Y s x k₀ hx).1
  obtain ⟨X₀, -, e2, e3, e4⟩ := hadd (hr x hx) univ {Y.rep s x k₀}
    (by unfold CoverP; rw [Set.biUnion_singleton, Set.biUnion_singleton]; exact hitem _ hx0)
    (by rintro j rfl; exact hx0) ⟨k₀, rfl⟩
  have key : ∃ X, X₀ ⊆ X ∧ Y.CoverP G ℓ lam α β X ∧ (∀ j ∈ X, Y.Item s j) ∧
      ∀ k, Y.rep s y k ∈ X := by
    induction h with
    | refl => exact ⟨X₀, subset_rfl, e2, e3, fun k => e4 k (mem_univ k)⟩
    | tail _ hbc ih =>
      obtain ⟨X, f1, f2, f3, f4⟩ := ih
      obtain ⟨X', g1, g2, g3, g4⟩ := hadd hbc univ X f2 f3 ⟨k₀, f4 k₀⟩
      exact ⟨X', f1.trans g1, g2, g3, fun k => g4 k (mem_univ k)⟩
  obtain ⟨X, f1, f2, f3, f4⟩ := key
  exact ⟨X, f2, fun k => ⟨f1 (e4 k (mem_univ k)), f4 k⟩, f3⟩

end SweepRule.System
