/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Staggered

/-!
# Reserved sites and a variable number of slots at the end of a clock

Set aside a collection of sites which must finish ordinary work
before the last `b` ticks. The other sites can still use the spare
ports during those ticks. A Hall assignment fills one such tick
at a time and the variable-capacity theorem handles the prefix.
-/

open Finset

namespace PauliReadout

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
  {S : κ → Finset ι} {C : κ → ℕ → ℕ} {T b : ℕ} {W : Finset ι}

/-- An ordinary timetable with a set of sites closed from time `T`
onward. The entries outside the requested sets are irrelevant. -/
def Reserved (S : κ → Finset ι) (C : κ → ℕ → ℕ) (T b : ℕ) (W : Finset ι) : Prop :=
  ∃ τ : κ → ι → Fin (T + b),
    (∀ j t, #((S j).filter fun i => τ j i = t) ≤ C j t.val) ∧
    (∀ i j k, i ∈ S j → i ∈ S k → τ j i = τ k i → j = k) ∧
    ∀ j i, i ∈ S j → i ∈ W → (τ j i).val < T

omit [Fintype κ] in
theorem Reserved.extend {U : κ → Finset ι}
    (h : Reserved (fun j => S j \ U j) C T b W)
    (hc : ∀ j, #(U j) ≤ C j (T + b))
    (hd : ∀ i j k, i ∈ U j → i ∈ U k → j = k)
    (hw : ∀ j i, i ∈ U j → i ∉ W) : Reserved S C T (b + 1) W := by
  obtain ⟨τ, hh, hi, ht⟩ := h
  let σ := fun j i => if i ∈ U j then Fin.last (T + b) else (τ j i).castSucc
  refine ⟨σ, fun j t => ?_, fun i j k hj hk he => ?_, fun j i hs hu => ?_⟩
  · change Fin (T + b + 1) at t
    cases t using Fin.lastCases with
    | last =>
      refine le_trans (card_le_card ?_) (hc j)
      intro i hi
      by_contra h'
      exact (Fin.castSucc_ne_last (τ j i)) (by simpa [σ, h'] using (mem_filter.mp hi).2)
    | cast t =>
      refine le_trans (card_le_card ?_) (hh j t)
      intro i hi
      obtain ⟨hs, he⟩ := mem_filter.mp hi
      by_cases hu : i ∈ U j
      · exact (Fin.castSucc_ne_last t (by simpa [σ, hu] using he.symm)).elim
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, hu⟩, by simpa [σ, hu] using he⟩
  · by_cases h₁ : i ∈ U j <;> by_cases h₂ : i ∈ U k
    · exact hd i j k h₁ h₂
    · exact (Fin.castSucc_ne_last (τ k i) (by simpa [σ, h₁, h₂] using he.symm)).elim
    · simp [σ, h₁, h₂] at he
    exact hi i j k (mem_sdiff.mpr ⟨hj, h₁⟩) (mem_sdiff.mpr ⟨hk, h₂⟩)
      (by simpa [σ, h₁, h₂] using he)
  have hu' : i ∉ U j := fun he => hw j i he hu
  simpa only [σ, hu', ↓reduceIte, Fin.val_castSucc] using
    ht j i (mem_sdiff.mpr ⟨hs, hu'⟩) hu

/-- A sufficient amount of room for Hall's theorem at each
reserved tick. One may use overlaps or just the per-row bound. -/
def Room (S : κ → Finset ι) (W : Finset ι) (c b : ℕ) : Prop :=
  ∀ J : Finset κ, ∃ I ⊆ J, #J * c + #I * (b * c) ≤ #(I.biUnion fun j => S j \ W)

variable {c : ℕ}

theorem Room.of_rows (hs : ∀ j, (Fintype.card κ + b) * c ≤ #(S j \ W)) :
    Room S W c b := by
  intro J
  rcases J.eq_empty_or_nonempty with h | ⟨j, hj⟩
  · exact ⟨∅, empty_subset _, by simp [h]⟩
  refine ⟨{j}, singleton_subset_iff.mpr hj, ?_⟩
  rw [card_singleton, one_mul, ← add_mul, singleton_biUnion]
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_univ _) _)).trans ?_
  exact hs j

omit [Fintype κ] in
/-- A reserved tick uses disjoint ordinary sites, even with
different demands from the different rows. -/
theorem Room.pick (h : Room S W c b) (a : κ → ℕ) (ha : ∀ j, a j ≤ c) :
    ∃ U : κ → Finset ι, (∀ j, U j ⊆ S j \ W) ∧ (∀ j, #(U j) = a j) ∧
      ∀ i j k, i ∈ U j → i ∈ U k → j = k := by
  classical
  let P : (Σ j, Fin (a j)) → Finset ι := fun u => S u.1 \ W
  have hh (X : Finset (Σ j, Fin (a j))) : #X ≤ #(X.biUnion P) := by
    let J := X.image Sigma.fst
    have hX : X ⊆ J.sigma (fun j => (univ : Finset (Fin (a j)))) :=
      fun u hu => mem_sigma.mpr ⟨mem_image_of_mem _ hu, mem_univ _⟩
    have h₁ : #X ≤ ∑ j ∈ J, a j := by simpa [card_sigma] using card_le_card hX
    have h₂ : J.biUnion (fun j => S j \ W) ⊆ X.biUnion P := by
      intro i hi
      obtain ⟨j, hj, hs⟩ := mem_biUnion.mp hi
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
      exact mem_biUnion.mpr ⟨u, hu, hs⟩
    obtain ⟨I, hi, hl⟩ := h J
    have hu := card_le_card ((biUnion_subset_biUnion_of_subset_left (fun j => S j \ W) hi).trans h₂)
    refine h₁.trans (le_trans ?_ ((Nat.le_add_right _ _).trans (hl.trans hu)))
    simpa using sum_le_card_nsmul J a c (fun j _ => ha j)
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hh
  let g := fun j (u : Fin (a j)) => f ⟨j, u⟩
  refine ⟨fun j => univ.image (g j), fun j => image_subset_iff.mpr fun u _ => hmem ⟨j, u⟩,
    fun j => ?_, fun i j k hj hk => ?_⟩
  · have hg : Function.Injective (g j) := fun _ _ he => by simpa using hf he
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  obtain ⟨x, _, rfl⟩ := mem_image.mp hj
  obtain ⟨y, _, he⟩ := mem_image.mp hk
  exact congrArg Sigma.fst (hf he.symm)

omit [Fintype κ] in
theorem Room.erase (h : Room S W c (b + 1)) {U : κ → Finset ι} (hu : ∀ j, #(U j) ≤ c) :
    Room (fun j => S j \ U j) W c b := by
  intro J
  obtain ⟨I, hi, hl⟩ := h J
  refine ⟨I, hi, ?_⟩
  have he : I.biUnion (fun j => S j \ W) ⊆
      (I.biUnion (fun j => (S j \ U j) \ W)) ∪ I.biUnion U := by
    intro i he
    obtain ⟨j, hj, hs⟩ := mem_biUnion.mp he
    obtain ⟨hs, hw⟩ := mem_sdiff.mp hs
    by_cases h' : i ∈ U j
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, h'⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hs, h'⟩, hw⟩⟩)
  have hh : #(I.biUnion U) ≤ #I * c :=
    card_biUnion_le.trans (by
      simpa using sum_le_card_nsmul I (fun j => #(U j)) c (fun j _ => hu j))
  have := (card_le_card he).trans (card_union_le _ _)
  rw [add_mul, one_mul, mul_add] at hl
  dsimp only
  omega

variable [Finite ι] {D h : ℕ}

/-- Fill the last `b` ticks first. The prefix has `D` final ticks
at full capacity after `h` ticks of arbitrary capacity. -/
theorem reserved_of_tail (hd : 0 < D) (hc : 0 < c)
    (hi : ∀ i, #(univ.filter fun j => i ∈ S j) ≤ D)
    (hcap : ∀ j t, C j t ≤ c) (hfull : ∀ j t, h ≤ t → t < D + h → C j t = c)
    (hs : ∀ j, #(S j) ≤ ∑ t ∈ range (D + h + b), C j t)
    (hr : Room S W c b) : Reserved S C (D + h) b W := by
  induction b generalizing S with
  | zero =>
    let C' := fun j t => if t < D + h then C j t else c
    have hf (j : κ) (t : ℕ) (ht : h ≤ t) : C' j t = c := by
      unfold C'
      split
      · exact hfull _ _ ht (by assumption)
      rfl
    have hu (j : κ) : #(S j) ≤ ∑ t ∈ range (D + h), C' j t :=
      (hs j).trans_eq (sum_congr rfl fun t ht => (ite_eq_left (mem_range.mp ht)).symm)
    obtain ⟨τ, ht, hτ⟩ := booking_of_tail (a := fun _ => c) hd (fun _ => hc) hi
      (fun j t => by unfold C'; split <;> first | exact hcap j t | rfl) hf hu
    exact ⟨τ, fun j t => by simpa [C', t.isLt] using ht j t, hτ, fun j i _ _ => (τ j i).isLt⟩
  | succ b ih =>
    obtain ⟨U, hu, hcard, hu'⟩ := hr.pick (fun j => C j (D + h + b)) (fun _ => hcap _ _)
    refine Reserved.extend (U := U) ?_ (fun j => (hcard j).le) hu'
      (fun j _ hj => (mem_sdiff.mp (hu j hj)).2)
    have hsub (j : κ) : U j ⊆ S j := (hu j).trans sdiff_subset
    refine ih (fun i => le_trans (card_le_card ?_) (hi i)) (fun j => ?_)
      (hr.erase fun j => (hcard j).le.trans (hcap _ _))
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hj).2).1⟩
    have hh := hs j
    rw [← Nat.add_assoc, sum_range_succ] at hh
    rw [card_sdiff_of_subset (hsub j), hcard]
    omega

end PauliReadout
