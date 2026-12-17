/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Basic.Real.Basic

/-!
# Envy-cycle elimination: EF1 allocations for monotone valuations

Indivisible goods `G` are to be split among agents `N` whose valuations `v i : Finset G → ℝ`
are only assumed **monotone** (not additive). An allocation is **EF1** if every agent `i`, for
every other bundle `A j`, stops envying it after the removal of at most one good.

**Theorem** (`EnvyCycle.exists_ef1`; Lipton, Markakis, Mossel, Saberi 2004). An EF1 allocation of
all goods always exists.

**Proof** (envy-cycle elimination). Add the goods one at a time, keeping an EF1 allocation.
Before adding a good, make sure some agent is envied by nobody: if every agent is envied,
following enviers backwards closes a cycle `i₀ ← i₁ ← ⋯`, and rotating the bundles along it
(each agent of the cycle receives the bundle it envies) keeps EF1, keeps the set of bundles,
and strictly decreases the number of envious pairs (`EnvyCycle.rotate`). Then give the new good
to the unenvied agent: nobody envied that bundle before, so after the addition everyone is
envy-free up to that one good.
-/

namespace EnvyCycle

open Finset

variable {G N : Type*} [DecidableEq G] (v : N → Finset G → ℝ)

/-- `A` partitions `S` into bundles. -/
structure IsPartition (A : N → Finset G) (S : Finset G) : Prop where
  sub : ∀ i, A i ⊆ S
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  cover : ∀ g ∈ S, ∃ i, g ∈ A i

/-- Envy-freeness up to one good. -/
def EF1 (A : N → Finset G) : Prop :=
  ∀ i j, ∃ X ⊆ A j, X.card ≤ 1 ∧ v i (A j \ X) ≤ v i (A i)

/-- Number of envious (agent, agent) pairs. -/
noncomputable def envy [Fintype N] (A : N → Finset G) : ℕ :=
  ((univ : Finset (N × N)).filter fun p => v p.1 (A p.1) < v p.1 (A p.2)).card

/-- A self-map of a finite type has a periodic point. -/
lemma exists_periodic [Finite N] (f : N → N) (x : N) : ∃ c k, 0 < k ∧ f^[k] c = c := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => f^[j] x)
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨f^[a] x, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, he]
  · refine ⟨f^[b] x, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, he]

/-- **Cycle rotation.** If every agent is envied, rotating the bundles along an envy cycle gives
an EF1 partition of the same goods with strictly fewer envious pairs. -/
theorem rotate [Fintype N] [Nonempty N] {A : N → Finset G} {S : Finset G} (hA : IsPartition A S)
    (hef : EF1 v A) (hno : ∀ k, ∃ i, v i (A i) < v i (A k)) :
    ∃ A', IsPartition A' S ∧ EF1 v A' ∧ envy v A' < envy v A := by
  classical
  choose f hf using hno
  obtain ⟨c, k, hk, hc⟩ := exists_periodic f (Classical.arbitrary N)
  -- the orbit of `c`
  set C : Set N := {i | ∃ t, f^[t] c = i} with hC
  have hper : ∀ i ∈ C, f^[k] i = i := by
    rintro _ ⟨t, rfl⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc]
  have hclos : ∀ i ∈ C, f^[k - 1] i ∈ C := by
    rintro _ ⟨t, rfl⟩
    exact ⟨k - 1 + t, by rw [Function.iterate_add_apply]⟩
  have hback : ∀ i ∈ C, f (f^[k - 1] i) = i := by
    intro i hi
    rw [← Function.iterate_succ_apply' f (k - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hk,
      hper i hi]
  let π : N → N := fun i => if i ∈ C then f^[k - 1] i else i
  have hπinj : Function.Injective π := by
    intro i j h
    simp only [π] at h
    split_ifs at h with hi hj hj
    · rw [← hback i hi, ← hback j hj, h]
    · exact absurd (h ▸ hclos i hi) hj
    · exact absurd (h.symm ▸ hclos j hj) hi
    · exact h
  have hπbij : Function.Bijective π := Finite.injective_iff_bijective.mp hπinj
  set e := Equiv.ofBijective π hπbij
  have hup : ∀ i, v i (A i) ≤ v i (A (π i)) := by
    intro i
    by_cases hi : i ∈ C
    · have := hf (π i)
      simp only [π, hi, ↓reduceIte, hback i hi] at this ⊢
      exact this.le
    · simp [π, hi]
  have hcC : c ∈ C := ⟨0, rfl⟩
  have hstrict : v c (A c) < v c (A (π c)) := by
    have := hf (π c)
    simp only [π, hcC, ↓reduceIte, hback c hcC] at this ⊢
    exact this
  refine ⟨fun i => A (π i), ⟨fun i => hA.sub _, fun i j hij => hA.disj _ _ (hπinj.ne hij),
    fun g hg => ?_⟩, fun i j => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hA.cover g hg
    obtain ⟨i, rfl⟩ := hπbij.2 j
    exact ⟨i, hj⟩
  · obtain ⟨X, hX, hXc, hXv⟩ := hef i (π j)
    exact ⟨X, hX, hXc, hXv.trans (hup i)⟩
  · unfold envy
    have heq : ((univ : Finset (N × N)).filter fun p => v p.1 (A (π p.1)) < v p.1 (A (π p.2))).card
        = ((univ : Finset (N × N)).filter fun p => v p.1 (A (π p.1)) < v p.1 (A p.2)).card :=
      card_equiv ((Equiv.refl N).prodCongr e) fun p => by simp [e]
    rw [heq]
    refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact (hup p.1).trans_lt hp
    · have := hsub (mem_filter.mpr ⟨mem_univ (c, π c), hstrict⟩)
      simp at this

/-- **An unenvied agent can always be arranged** without losing EF1. -/
theorem exists_unenvied [Fintype N] [Nonempty N] {S : Finset G} :
    ∀ (n : ℕ) (A : N → Finset G), envy v A = n → IsPartition A S → EF1 v A →
      ∃ A', IsPartition A' S ∧ EF1 v A' ∧ ∃ k, ∀ i, v i (A' k) ≤ v i (A' i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn hA hef
    by_cases h : ∃ k, ∀ i, v i (A k) ≤ v i (A i)
    · exact ⟨A, hA, hef, h⟩
    · simp only [not_exists, not_forall, not_le] at h
      obtain ⟨A', hA', hef', hlt⟩ := rotate v hA hef h
      exact ih _ (hn ▸ hlt) A' rfl hA' hef'

/-- **Lipton–Markakis–Mossel–Saberi.** For monotone valuations, every finite set of goods has an
EF1 allocation. -/
theorem exists_ef1_of [Finite N] [Nonempty N] (hmono : ∀ i a b, a ⊆ b → v i a ≤ v i b)
    (S : Finset G) : ∃ A : N → Finset G, IsPartition A S ∧ EF1 v A := by
  classical
  have := Fintype.ofFinite N
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, ⟨fun _ => subset_rfl, fun _ _ _ => disjoint_empty_left _, by simp⟩,
      fun i j => ⟨∅, empty_subset _, by simp, by simp⟩⟩
  | insert g S hg ih =>
    obtain ⟨A₀, hA₀, hef₀⟩ := ih
    obtain ⟨A, hA, hef, k, hk⟩ := exists_unenvied v _ A₀ rfl hA₀ hef₀
    have hgk : g ∉ A k := fun h => hg (hA.sub k h)
    have hgrow : ∀ i, A i ⊆ Function.update A k (insert g (A k)) i := by
      intro i
      by_cases hi : i = k
      · subst hi; simp [subset_insert]
      · simp [hi]
    refine ⟨Function.update A k (insert g (A k)), ⟨fun i => ?_, fun i j hij => ?_, ?_⟩,
      fun i j => ?_⟩
    · by_cases hi : i = k
      · subst hi; simpa using insert_subset_insert g (hA.sub i)
      · simpa [hi] using (hA.sub i).trans (subset_insert g S)
    · have hgi : ∀ l, l ≠ k → g ∉ A l := fun l _ h => hg (hA.sub l h)
      by_cases hi : i = k
      · subst hi
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        exact disjoint_insert_left.mpr ⟨hgi j (Ne.symm hij), hA.disj _ _ hij⟩
      · by_cases hj : j = k
        · subst hj
          simp only [Function.update_self, Function.update_of_ne hi]
          exact disjoint_insert_right.mpr ⟨hgi i hi, hA.disj _ _ hij⟩
        · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
          exact hA.disj _ _ hij
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨k, by simp⟩
      · obtain ⟨i, hi⟩ := hA.cover x hx
        exact ⟨i, hgrow i hi⟩
    · by_cases hj : j = k
      · subst hj
        refine ⟨{g}, by simp, by simp, ?_⟩
        rw [Function.update_self, sdiff_singleton_eq_erase, erase_insert hgk]
        exact (hk i).trans (hmono i _ _ (hgrow i))
      · obtain ⟨X, hX, hXc, hXv⟩ := hef i j
        refine ⟨X, by simpa [hj] using hX, hXc, ?_⟩
        rw [Function.update_of_ne hj]
        exact hXv.trans (hmono i _ _ (hgrow i))

/-- **EF1 allocations exist** for monotone valuations over a finite set of goods. -/
theorem exists_ef1 [Fintype G] [Finite N] [Nonempty N]
    (hmono : ∀ i a b, a ⊆ b → v i a ≤ v i b) :
    ∃ A : N → Finset G, IsPartition A univ ∧ EF1 v A :=
  exists_ef1_of v hmono univ

end EnvyCycle
