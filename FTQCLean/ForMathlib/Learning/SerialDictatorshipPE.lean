/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.SerialDictatorship
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.EquivFin

/-!
# Every Pareto-efficient assignment is a serial dictatorship

Agents (natural numbers) have strict preferences over a finite set `H` of houses, given by
injective utilities `U a : H → ℕ`. `run l T` is the serial dictatorship in which the agents of
the list `l` choose in order, the houses of `T` being unavailable.

* `SerialDictatorshipPE.exists_top`: in a Pareto-efficient assignment of the agents `A` to
  houses outside `T`, some agent receives its favourite available house. (Otherwise every agent
  points to the holder of its favourite house; a cycle of this map is a trading cycle
  improving everyone on it.)
* `SerialDictatorshipPE.pareto_is_sd` (Abdulkadiroğlu–Sönmez 1998): every Pareto-efficient
  assignment is the outcome of serial dictatorship for some ordering of the agents.

## References

* A. Abdulkadiroğlu, T. Sönmez, *Random serial dictatorship and the core from random endowments
  in house allocation problems*, Econometrica 66 (1998).
-/

namespace SerialDictatorshipPE

open Finset SerialDictatorship

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H] (U : ℕ → H → ℕ)

/-- Serial dictatorship along the list `l`, with the houses `T` unavailable. -/
noncomputable def run : List ℕ → Finset H → ℕ → H
  | [], _ => fun _ => Classical.arbitrary H
  | a :: l, T => Function.update (run l (insert (pick (univ \ T) (U a)) T)) a
      (pick (univ \ T) (U a))

/-- `μ` is a Pareto-efficient assignment of the agents `A` to houses outside `T`. -/
def ParetoOn (A : Finset ℕ) (T : Finset H) (μ : ℕ → H) : Prop :=
  ¬ ∃ ν : ℕ → H, (∀ a ∈ A, ν a ∉ T) ∧ Set.InjOn ν A ∧ (∀ a ∈ A, U a (μ a) ≤ U a (ν a)) ∧
    ∃ a ∈ A, U a (μ a) < U a (ν a)

omit [Fintype H] [DecidableEq H] in
/-- **Some agent gets its favourite available house.** -/
theorem exists_top [Finite H] {A : Finset ℕ} {T : Finset H} {μ : ℕ → H} (hA : A.Nonempty)
    (hμT : ∀ a ∈ A, μ a ∉ T) (hinj : Set.InjOn μ A) (hpe : ParetoOn U A T μ) :
    ∃ a ∈ A, ∀ x ∉ T, U a x ≤ U a (μ a) := by
  classical
  have := Fintype.ofFinite H
  by_contra hno
  push Not at hno
  -- favourite houses
  have hne : ∀ a ∈ A, (univ \ T).Nonempty := fun a ha =>
    ⟨μ a, mem_sdiff.2 ⟨mem_univ _, hμT a ha⟩⟩
  obtain ⟨a₀, ha₀⟩ := hA
  set f : ℕ → H := fun a => pick (univ \ T) (U a)
  have hf : ∀ a ∈ A, f a ∉ T ∧ U a (μ a) < U a (f a) := by
    intro a ha
    obtain ⟨x, hxT, hx⟩ := hno a ha
    obtain ⟨h1, h2⟩ := pick_spec (hne a ha) (U a)
    exact ⟨(mem_sdiff.1 h1).2, lt_of_lt_of_le hx (h2 x (mem_sdiff.2 ⟨mem_univ _, hxT⟩))⟩
  -- every favourite house is held by some agent of `A`
  have hheld : ∀ a ∈ A, ∃ b ∈ A, μ b = f a := by
    intro a ha
    by_contra hn
    push Not at hn
    refine hpe ⟨Function.update μ a (f a), ?_, ?_, ?_, a, ha, ?_⟩
    · intro b hb
      by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; exact (hf b hb).1
      · rw [Function.update_of_ne hba]; exact hμT b hb
    · intro b hb c hc h
      by_cases hba : b = a <;> by_cases hca : c = a
      · rw [hba, hca]
      · subst hba
        simp only [Function.update_self, Function.update_of_ne hca] at h
        exact absurd h.symm (hn c hc)
      · subst hca
        simp only [Function.update_self, Function.update_of_ne hba] at h
        exact absurd h (hn b hb)
      · simp only [Function.update_of_ne hba, Function.update_of_ne hca] at h
        exact hinj hb hc h
    · intro b hb
      by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; exact (hf b hb).2.le
      · rw [Function.update_of_ne hba]
    · simp only [Function.update_self]; exact (hf a ha).2
  choose! g hgA hg using hheld
  -- a cycle of `g`
  have hgmaps : ∀ a ∈ A, g a ∈ A := hgA
  have hiter : ∀ t, g^[t] a₀ ∈ A := by
    intro t
    induction t with
    | zero => exact ha₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hgmaps _ ih
  obtain ⟨i, j, hij, hijeq⟩ : ∃ i j, i < j ∧ g^[i] a₀ = g^[j] a₀ := by
    obtain ⟨i, -, j, -, hne', heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (A.card + 1)) (t := A) (f := fun t => g^[t] a₀)
      (by rw [card_range]; omega) (fun t _ => hiter t)
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  set b := g^[i] a₀
  set p := j - i
  have hp : 0 < p := by omega
  have hbper : g^[p] b = b := by
    change g^[j - i] (g^[i] a₀) = g^[i] a₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← hijeq]
  set C : Finset ℕ := (range p).image fun t => g^[t] b
  have hCA : ∀ x ∈ C, x ∈ A := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    change g^[t] (g^[i] a₀) ∈ A
    rw [← Function.iterate_add_apply]; exact hiter _
  have hgC : ∀ x ∈ C, g x ∈ C := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    rw [mem_range] at ht
    rcases Nat.lt_or_ge (t + 1) p with h | h
    · exact mem_image.2 ⟨t + 1, mem_range.2 h, Function.iterate_succ_apply' _ _ _⟩
    · have : t + 1 = p := by omega
      refine mem_image.2 ⟨0, mem_range.2 hp, ?_⟩
      rw [← Function.iterate_succ_apply' g t b, Nat.succ_eq_add_one, this, hbper]; rfl
  have hgCinj : Set.InjOn g C := by
    have hsurj : C ⊆ C.image g := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      rw [mem_range] at ht
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · refine mem_image.2 ⟨g^[p - 1] b, mem_image.2 ⟨p - 1, mem_range.2 (by omega), rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' g (p - 1) b, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hp, hbper]; rfl
      · refine mem_image.2 ⟨g^[t - 1] b, mem_image.2 ⟨t - 1, mem_range.2 (by omega), rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' g (t - 1) b, Nat.succ_eq_add_one,
          Nat.sub_add_cancel htp]
    have hcard : (C.image g).card = C.card :=
      le_antisymm card_image_le (card_le_card hsurj)
    exact fun x hx y hy h => (card_image_iff.1 hcard) hx hy h
  have hbC : b ∈ C := mem_image.2 ⟨0, mem_range.2 hp, rfl⟩
  -- trade along the cycle
  refine hpe ⟨fun x => if x ∈ C then μ (g x) else μ x, ?_, ?_, ?_, b, hCA b hbC, ?_⟩
  · intro x hx
    simp only
    split_ifs with hxC
    · exact hμT _ (hgmaps x hx)
    · exact hμT x hx
  · intro x hx y hy h
    simp only at h
    split_ifs at h with hxC hyC hyC
    · exact hgCinj hxC hyC (hinj (hgmaps x hx) (hgmaps y hy) h)
    · exact absurd (hinj (hgmaps x hx) hy h ▸ hgC x hxC) hyC
    · exact absurd (hinj hx (hgmaps y hy) h ▸ hgC y hyC) hxC
    · exact hinj hx hy h
  · intro x hx
    simp only
    split_ifs with hxC
    · rw [hg x hx]; exact (hf x hx).2.le
    · exact le_rfl
  · simp only [hbC, ↓reduceIte]
    rw [hg b (hCA b hbC)]; exact (hf b (hCA b hbC)).2

/-- **Abdulkadiroğlu–Sönmez.** Every Pareto-efficient assignment of the agents `A` to houses
outside `T` is produced by serial dictatorship along some ordering of `A`. -/
theorem pareto_is_sd (hU : ∀ a, Function.Injective (U a)) :
    ∀ (A : Finset ℕ) (T : Finset H) (μ : ℕ → H), (∀ a ∈ A, μ a ∉ T) → Set.InjOn μ A →
      ParetoOn U A T μ → ∃ l : List ℕ, l.Nodup ∧ l.toFinset = A ∧ ∀ a ∈ A, run U l T a = μ a := by
  intro A
  induction hc : A.card generalizing A with
  | zero =>
    intro T μ _ _ _
    rw [card_eq_zero] at hc
    subst hc
    exact ⟨[], List.nodup_nil, rfl, fun a ha => absurd ha (notMem_empty a)⟩
  | succ k ih =>
    intro T μ hμT hinj hpe
    have hA : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha, htop⟩ := exists_top U hA hμT hinj hpe
    have hne : (univ \ T).Nonempty := ⟨μ a, mem_sdiff.2 ⟨mem_univ _, hμT a ha⟩⟩
    have hpick : pick (univ \ T) (U a) = μ a := by
      obtain ⟨h1, h2⟩ := pick_spec hne (U a)
      exact hU a (le_antisymm (htop _ (mem_sdiff.1 h1).2)
        (h2 _ (mem_sdiff.2 ⟨mem_univ _, hμT a ha⟩)))
    set A' := A.erase a
    set T' := insert (μ a) T
    have hA'card : A'.card = k := by rw [card_erase_of_mem ha]; omega
    have hμT' : ∀ b ∈ A', μ b ∉ T' := by
      intro b hb
      obtain ⟨hba, hbA⟩ := mem_erase.1 hb
      rw [mem_insert, not_or]
      exact ⟨fun h => hba (hinj hbA ha h), hμT b hbA⟩
    have hinj' : Set.InjOn μ A' := hinj.mono (fun b hb => mem_of_mem_erase hb)
    have hpe' : ParetoOn U A' T' μ := by
      rintro ⟨ν, hνT, hνinj, hge, c, hc, hlt⟩
      refine hpe ⟨Function.update ν a (μ a), ?_, ?_, ?_, c, mem_of_mem_erase hc, ?_⟩
      · intro b hb
        by_cases hba : b = a
        · subst hba; simp only [Function.update_self]; exact hμT b hb
        · rw [Function.update_of_ne hba]
          exact fun h => hνT b (mem_erase.2 ⟨hba, hb⟩) (mem_insert_of_mem h)
      · intro b hb d hd h
        by_cases hba : b = a <;> by_cases hda : d = a
        · rw [hba, hda]
        · subst hba
          simp only [Function.update_self, Function.update_of_ne hda] at h
          exact absurd (h ▸ mem_insert_self _ _) (hνT d (mem_erase.2 ⟨hda, hd⟩))
        · subst hda
          simp only [Function.update_self, Function.update_of_ne hba] at h
          exact absurd (h ▸ mem_insert_self _ _) (hνT b (mem_erase.2 ⟨hba, hb⟩))
        · simp only [Function.update_of_ne hba, Function.update_of_ne hda] at h
          exact hνinj (mem_erase.2 ⟨hba, hb⟩) (mem_erase.2 ⟨hda, hd⟩) h
      · intro b hb
        by_cases hba : b = a
        · subst hba; simp
        · rw [Function.update_of_ne hba]; exact hge b (mem_erase.2 ⟨hba, hb⟩)
      · rw [Function.update_of_ne (ne_of_mem_erase hc)]; exact hlt
    obtain ⟨l, hl, hlA, hrun⟩ := ih A' hA'card T' μ hμT' hinj' hpe'
    have hal : a ∉ l := by
      intro h
      have : a ∈ A' := hlA ▸ List.mem_toFinset.2 h
      exact (mem_erase.1 this).1 rfl
    refine ⟨a :: l, List.nodup_cons.2 ⟨hal, hl⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, hlA, insert_erase ha]
    · intro b hb
      simp only [run, hpick]
      by_cases hba : b = a
      · subst hba; simp
      · rw [Function.update_of_ne hba]
        exact hrun b (mem_erase.2 ⟨hba, hb⟩)

end SerialDictatorshipPE
