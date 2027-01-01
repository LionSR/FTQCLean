/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Cells

/-!
# Coarsening correctable cells without increasing cost

Every two parts of a minimal light partition must together contain
at least `d` sites. Thus at most `max 1 ⌊2n/d⌋` approximation
penalties are needed, even when the data occupy many small tiles.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {pos : ι → Point} {d : ℕ} {E : List Link}
  {A : Finset ι} {F : Finset (Finset Point)} {U V : Finset Point}

theorem sites_union (pos : ι → Point) (U V : Finset Point) :
    sites pos (U ∪ V) = sites pos U ∪ sites pos V := by ext; simp

theorem crossings_union (E : List Link) (U V : Finset Point) :
    crossings E (U ∪ V) ≤ crossings E U + crossings E V := by
  induction E with
  | nil => simp [crossings]
  | cons e E ih =>
    have h : crosses (U ∪ V) e ≤ crosses U e + crosses V e := by
      simp only [crosses, mem_union]
      split_ifs <;> first | decide | omega | tauto
    simp only [crossings, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem Light.merge (hf : Light pos d F A) (hu : U ∈ F) (hv : V ∈ F) (hne : U ≠ V)
    (hs : (sites pos U).card + (sites pos V).card < d) (E : List Link) :
    ∃ G, Light pos d G A ∧ G.card < F.card ∧
      (∑ W ∈ G, crossings E W) ≤ ∑ W ∈ F, crossings E W := by
  let R := (F.erase U).erase V
  have hv' := mem_erase.mpr ⟨hne.symm, hv⟩
  have hr : R ⊆ F := (erase_subset ..).trans (erase_subset ..)
  have hR : Light pos d R (R.biUnion (sites pos)) :=
    ⟨rfl, fun _ ha _ hb => hf.disjoint (hr ha) (hr hb), fun _ hw => hf.small _ (hr hw)⟩
  have hS : Light pos d {U ∪ V} (sites pos (U ∪ V)) :=
    .single (by rw [sites_union]; exact (card_union_le _ _).trans_lt hs)
  have hd : Disjoint (sites pos (U ∪ V)) (R.biUnion (sites pos)) := by
    rw [sites_union, disjoint_biUnion_right]
    intro W hw
    have hw' := mem_erase.mp hw
    exact disjoint_union_left.mpr
      ⟨hf.disjoint hu (hr hw) (mem_erase.mp hw'.2).1.symm, hf.disjoint hv (hr hw) hw'.1.symm⟩
  refine ⟨{U ∪ V} ∪ R, ?_, ?_, ?_⟩
  · have he : sites pos (U ∪ V) ∪ R.biUnion (sites pos) = A := by
      rw [sites_union, union_assoc, ← biUnion_insert, ← biUnion_insert]
      simpa [R, insert_erase hv', insert_erase hu] using hf.cover
    exact he ▸ hS.union hR hd
  · refine (card_union_le _ _).trans_lt ?_
    rw [card_singleton, show R.card = F.card - 1 - 1 by
      unfold R; rw [card_erase_of_mem hv', card_erase_of_mem hu]]
    have := card_pos.mpr ⟨V, hv'⟩
    rw [card_erase_of_mem hu] at this
    omega
  have h₁ := sum_union_inter (f := crossings E) (s₁ := {U ∪ V}) (s₂ := R)
  have h₂ := sum_erase_add F (crossings E) hu
  have h₃ := sum_erase_add (F.erase U) (crossings E) hv'
  rw [sum_singleton] at h₁
  unfold R at *
  have := crossings_union E U V
  omega

private theorem Light.count (hf : Light pos d F A) (hd : 0 < d)
    (hpair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → d ≤ (sites pos U).card + (sites pos V).card) :
    F.card ≤ max 1 (2 * A.card / d) := by
  rcases le_or_gt F.card 1 with h | h
  · exact le_max_of_le_left h
  let b := F.card - 1
  let w := fun U => (sites pos U).card
  have hw : ∑ U ∈ F, w U = A.card := (card_biUnion hf.disjoint).symm.trans
    (congrArg card hf.cover)
  have hu (U) (hm : U ∈ F) : b * d + w U ≤ b * w U + A.card := by
    have hl : ∑ _ ∈ F.erase U, d ≤ ∑ V ∈ F.erase U, (w U + w V) := by
      refine sum_le_sum fun V hv => ?_
      exact hpair U hm V (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    rw [sum_add_distrib, sum_const, sum_const, card_erase_of_mem hm, smul_eq_mul,
      smul_eq_mul] at hl
    unfold b
    rw [← hw, ← sum_erase_add F w hm, ← add_assoc]
    exact Nat.add_le_add_right hl _
  have hs := sum_le_sum hu
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← mul_sum, hw] at hs
  apply le_max_of_le_right
  rw [Nat.le_div_iff_mul_le hd]
  have hb : 0 < b := by unfold b; omega
  apply Nat.le_of_mul_le_mul_left _ hb
  have he : F.card * A.card = b * A.card + A.card := by
    rw [← add_one_mul, show b + 1 = F.card by unfold b; omega]
  rw [he] at hs
  nlinarith only [hs]

/-- Merge parts as long as their total size is below `d`.
Crossings are subadditive under union. -/
theorem Light.coarsen (hf : Light pos d F A) (hd : 0 < d) (E : List Link) :
    ∃ G, Light pos d G A ∧ G.card ≤ max 1 (2 * A.card / d) ∧
      (∑ U ∈ G, crossings E U) ≤ ∑ U ∈ F, crossings E U := by
  classical
  have hex : ∃ b : ℕ, ∃ G, Light pos d G A ∧ G.card = b ∧
      (∑ U ∈ G, crossings E U) ≤ ∑ U ∈ F, crossings E U := ⟨_, F, hf, rfl, le_rfl⟩
  obtain ⟨G, hg, he, hc⟩ := Nat.find_spec hex
  refine ⟨G, hg, hg.count hd ?_, hc⟩
  intro U hu V hv hne
  by_contra! hs
  obtain ⟨H, hh, hlt, hw⟩ := hg.merge hu hv hne hs E
  exact Nat.find_min hex (hlt.trans_eq he) ⟨H, hh, rfl, hw.trans hc⟩

end AtomArray.Transport
