/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Isotropic.NoThreshold
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Reduction

/-!
# Schedules for the isotropic rule exist

`exists_schedule`: for every `L` the faces of `(ℤ/L)^4` can be updated in classes without common
edges, so that every face occurs in every window of 21 steps. So the hypotheses of `no_threshold` on
the schedule can be satisfied with `w = 21` for all `L`. A face has common edges with at most 20
other faces, so 21 colours are enough for a greedy colouring; they are used in turn.
-/

open Finset

namespace SweepRule.Isotropic

variable {L : ℕ}

theorem mem_edges {c x : Cell 4 L} (hc : #c.2 = 2) (hx : x ∈ edges c) :
    #x.2 = 1 ∧ c ∈ Unitary.cof x := by
  obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
  have h1 : #(c.2.erase i) = 1 := by rw [card_erase_of_mem hi, hc]
  have h2 : i ∈ (c.2.erase i)ᶜ := mem_compl.2 (notMem_erase i _)
  have key : ∀ s, c ∈ Unitary.cof ((c.1 + Unitary.sh s i, c.2.erase i) : Cell 4 L) := fun s =>
    mem_biUnion.2 ⟨i, h2, mem_image.2 ⟨s, mem_univ _,
      Prod.ext (add_sub_cancel_right _ _) (insert_erase hi)⟩⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨h1, by simpa [Unitary.sh] using key false⟩
  · rw [mem_singleton.1 hx]
    exact ⟨h1, by simpa [Unitary.sh] using key true⟩

theorem card_edges_le {c : Cell 4 L} (hc : #c.2 = 2) : #(edges c) ≤ 4 :=
  (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two).trans (by rw [hc])

/-- A greedy colouring. -/
theorem exists_colouring (S : Finset (Cell 4 L)) : ∃ f : Cell 4 L → Fin 21, ∀ c ∈ S, ∀ c' ∈ S,
    #c.2 = 2 → #c'.2 = 2 → c ≠ c' → f c = f c' → Disjoint (edges c) (edges c') := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases h2 : #a.2 = 2
    swap
    · refine ⟨f, fun c hc c' hc' h h' => hf c ?_ c' ?_ h h'⟩
      · exact (mem_insert.1 hc).resolve_left fun h3 => h2 (h3 ▸ h)
      · exact (mem_insert.1 hc').resolve_left fun h3 => h2 (h3 ▸ h')
    -- the faces with an edge of `a`
    let N : Finset (Cell 4 L) := (edges a).biUnion fun x => (Unitary.cof x).erase a
    have hN : #N ≤ 20 := by
      refine (card_biUnion_le_card_mul _ _ 5 fun x hx => ?_).trans
        (Nat.mul_le_mul_right 5 (card_edges_le h2))
      obtain ⟨h3, h4⟩ := mem_edges h2 hx
      have := Unitary.card_cof h3
      rw [card_erase_of_mem h4]
      omega
    obtain ⟨k, hk⟩ : ∃ k, k ∉ N.image f := by
      by_contra h
      push Not at h
      have h3 := card_le_card (fun k _ => h k : (univ : Finset (Fin 21)) ⊆ N.image f)
      rw [card_univ, Fintype.card_fin] at h3
      have := h3.trans card_image_le
      omega
    have key : ∀ c ∈ S, #c.2 = 2 → k = f c → Disjoint (edges a) (edges c) := by
      intro c hc h h3
      by_contra h4
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h4
      exact hk (mem_image.2 ⟨c, mem_biUnion.2 ⟨x, hx, mem_erase.2
        ⟨fun h5 => ha (h5 ▸ hc), (mem_edges h hx').2⟩⟩, h3.symm⟩)
    have hfa : ∀ c ∈ S, Function.update f a k c = f c := fun c hc =>
      Function.update_of_ne (fun h : c = a => ha (h ▸ hc)) _ _
    refine ⟨Function.update f a k, fun c hc c' hc' h h' hne he => ?_⟩
    rcases mem_insert.1 hc with rfl | h1 <;> rcases mem_insert.1 hc' with rfl | h1'
    · exact absurd rfl hne
    · rw [Function.update_self, hfa c' h1'] at he
      exact key c' h1' h' he
    · rw [Function.update_self, hfa c h1] at he
      exact (key c h1 h he.symm).symm
    · rw [hfa c h1, hfa c' h1'] at he
      exact hf c h1 c' h1' h h' hne he

/-- **A schedule as in `no_threshold` exists for every `L`**, with windows of 21 steps. -/
theorem exists_schedule (L : ℕ) [NeZero L] : ∃ F : ℕ → Finset (Cell 4 L),
    (∀ t, ∀ c ∈ F t, ∀ c' ∈ F t, c ≠ c' → Disjoint (edges c) (edges c')) ∧
      ∀ s c, #c.2 = 2 → ∃ t, s ≤ t ∧ t < s + 21 ∧ c ∈ F t := by
  obtain ⟨f, hf⟩ := exists_colouring (univ : Finset (Cell 4 L))
  refine ⟨fun t => univ.filter fun c => #c.2 = 2 ∧ (f c : ℕ) = t % 21, fun t c hc c' hc' h => ?_,
    fun s c hc => ⟨s + (f c + 21 - s % 21) % 21, by omega, by omega, ?_⟩⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hc'
    exact hf c (mem_univ _) c' (mem_univ _) h1 h3 h (Fin.ext (h2.trans h4.symm))
  · have := (f c).isLt
    exact mem_filter.2 ⟨mem_univ _, hc, by omega⟩

open Classical in
/-- **`no_threshold` without a hypothesis on the schedule.** For all `0 < p < 1` and `ε > 0` there
are `L₀` and `T₀` such that, for every `L ≥ L₀`, the schedule of `exists_schedule` (classes of
faces without common edges, every face in every window of 21 steps) has, for every `T ≥ T₀`, a
noise that is local stochastic with the rate `p` for all coins and under which the memory fails
(`Fails`) with probability at least `1 − ε`. -/
theorem no_threshold_of_schedule {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ L₀ T₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ F : ℕ → Finset (Cell 4 L),
      (∀ t, ∀ c ∈ F t, ∀ c' ∈ F t, c ≠ c' → Disjoint (edges c) (edges c')) ∧
      (∀ s c, #c.2 = 2 → ∃ t, s ≤ t ∧ t < s + 21 ∧ c ∈ F t) ∧ ∀ T ≥ T₀,
        ∃ P : Finset (Loc T 4 L) → Finset (Loc T 4 L) → ℝ,
          (∀ Γ, IsLocalStochastic (P Γ) fun _ => p) ∧
          ∑ Γ, faultWeight (fun _ => 1 / 2) Γ *
            ∑ Φ with ¬ Fails (errors F Γ Φ T), P Γ Φ ≤ ε := by
  obtain ⟨L₀, T₀, h⟩ := no_threshold hp hp1 hε 21
  refine ⟨L₀, T₀, fun L _ hL => ?_⟩
  obtain ⟨F, hF1, hF2⟩ := exists_schedule L
  exact ⟨F, hF1, hF2, h L hL F hF1 hF2⟩

end SweepRule.Isotropic
