/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CrowdStep
import FTQCLean.FT.Readout.Clocks.SwitchPlan

/-!
# A partial opening tick and two reserved closing ticks

At large width, all pair switches fit in two ticks. The last
doubling layer can also carry interactions. Book the busiest
sites on these three ticks and apply the ordinary maximum-degree
theorem to the interval between them.
-/

open Finset

namespace PauliReadout

variable {n r T b a c D h : ℕ} {S U : Fin r → Finset (Fin n)}
  {W : Finset (Fin n)} {C : Fin r → ℕ → ℕ}

private def idleBefore (C : Fin r → ℕ → ℕ) (h : ℕ) :=
  fun j t => if h ≤ t then C j t else 0

/-- Restore a previously reserved tick during fanout. -/
theorem Reserved.insert_tick (hU : Service S W a U) (ht : h < T)
    (hc : ∀ j, a ≤ C j h)
    (hr : Reserved (fun j => S j \ U j) (idleBefore C (h + 1)) T b W) :
    Reserved S C T b W := by
  obtain ⟨τ, hu, hi, he⟩ := hr
  let u : Fin (T + b) := ⟨h, by omega⟩
  let σ := fun j i => if i ∈ U j then u else τ j i
  have hn (j : Fin r) (i : Fin n) (hs : i ∈ S j) (hh : i ∉ U j) : τ j i ≠ u := by
    intro h'
    have hf := card_pos.mpr (show ((S j \ U j).filter fun x => τ j x = u).Nonempty from
      ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, hh⟩, h'⟩⟩)
    have hl := hu j u
    simp only [idleBefore, u, Nat.not_succ_le_self, ↓reduceIte] at hl
    exact (not_lt_of_ge hl) hf
  refine ⟨σ, fun j t => ?_, fun i j k hj hk hh => ?_, fun j i hs hw => ?_⟩
  · by_cases hh : t = u
    · subst t
      refine le_trans (card_le_card ?_) ((hU.size j).le.trans (hc j))
      intro i hi
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      by_contra he
      exact hn j i h₁ he (by simpa [σ, he] using h₂)
    have hl : idleBefore C (h + 1) j t.val ≤ C j t.val := by
      unfold idleBefore
      split <;> omega
    refine le_trans (card_le_card ?_) ((hu j t).trans hl)
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    by_cases hf : i ∈ U j
    · exact (hh (by simpa [σ, hf] using h₂.symm)).elim
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₁, hf⟩, by simpa [σ, hf] using h₂⟩
  · by_cases h₁ : i ∈ U j <;> by_cases h₂ : i ∈ U k
    · exact hU.unique _ _ _ h₁ h₂
    · exact (hn k i hk h₂ (by simpa [σ, h₁, h₂] using hh.symm)).elim
    · exact (hn j i hj h₁ (by simpa [σ, h₁, h₂] using hh)).elim
    exact hi _ _ _ (mem_sdiff.mpr ⟨hj, h₁⟩) (mem_sdiff.mpr ⟨hk, h₂⟩)
      (by simpa [σ, h₁, h₂] using hh)
  have hn' : i ∉ U j := fun hi => hU.open_site _ _ hi hw
  simpa only [σ, hn', ↓reduceIte] using he j i (mem_sdiff.mpr ⟨hs, hn'⟩) hw

/-- A full ordinary interval shifted by the length of the
initial idle interval. -/
private theorem interval (hD : 0 < D) (hc : 0 < c) (hh : ∀ j t, h ≤ t → t < D + h → C j t = c)
    (hs : ∀ j, #(S j) ≤ D * c) (hi : ∀ i, #(pending S i) ≤ D) :
    Reserved S (idleBefore C h) (D + h) 0 W := by
  let A := fun (_ : Fin r) (t : ℕ) => if h ≤ t then c else 0
  have hf (j : Fin r) (t : ℕ) (hl : h ≤ t) : A j t = c := ite_eq_left hl
  have hw (j : Fin r) : #(S j) ≤ ∑ t ∈ range (D + h), A j t := by
    rw [add_comm, sum_range_add]
    refine (hs j).trans (le_trans ?_ (Nat.le_add_left _ _))
    have hu (t : ℕ) : A j (h + t) = c := hf j _ (Nat.le_add_right _ _)
    simp [hu]
  obtain ⟨τ, hu, hd⟩ := booking_of_tail (a := fun _ => c) hD (fun _ => hc) hi
    (fun j t => by unfold A; split <;> omega) hf hw
  refine ⟨τ, fun j t => (hu j t).trans_eq ?_, hd, fun j i _ _ => (τ j i).isLt⟩
  unfold A idleBefore
  split
  · exact (hh _ _ (by assumption) t.isLt).symm
  rfl

namespace SwitchClock

variable (f : SwitchClock r c 1)

theorem two_ticks (j : Fin r) (t : ℕ) (ht : T ≤ t) (ht' : t < T + 2) :
    f.load T j t = r := by
  unfold load
  have hh (u : Fin r × Bool) : f.reference T j u = T + if u.2 then 0 else 1 := by
    simp [reference, Fin.eq_zero (f (j + u.1)).2]
  refine Eq.trans (b := #(univ : Finset (Fin r))) ?_ (by simp)
  refine card_bij (fun u _ => u.1) (fun _ _ => mem_univ _) ?_ ?_
  · rintro ⟨k, a⟩ ha ⟨l, b⟩ hb (rfl : k = l)
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [hh, hh] at he
    cases a <;> cases b <;> first | rfl | simp at he
  intro k _
  rcases (show t = T ∨ t = T + 1 by omega) with rfl | rfl
  · exact ⟨(k, true), mem_filter.mpr ⟨mem_univ _, by simp [hh]⟩, rfl⟩
  exact ⟨(k, false), mem_filter.mpr ⟨mem_univ _, by simp [hh]⟩, rfl⟩

theorem end_free (ht : c ≤ 2 ^ T) (j : Fin r) (t : ℕ) (hl : T ≤ t) (hu : t < T + 2) :
    f.free T j t = c - r := by
  rw [free, f.two_ticks j t hl hu, slots_full (ht.trans (Nat.pow_le_pow_right (by decide) hl))]

/-- Stitch the three chosen services onto an optimal schedule
for the remaining incidence graph. -/
theorem three_ticks {P V : Fin r → Finset (Fin n)} (hD : 0 < D) (hc : 0 < c)
    (hh : c ≤ 2 ^ (h + 1)) (ha : a ≤ slots c h)
    (hP : Service S W a P)
    (hU : Service (fun j => S j \ P j) W (c - r) U)
    (hV : Service (fun j => (S j \ P j) \ U j) W (c - r) V)
    (hi : ∀ i, #(pending (fun j => ((S j \ P j) \ U j) \ V j) i) ≤ D)
    (hw : ∀ j, #(S j) ≤ D * c + a + (c - r) + (c - r)) :
    Reserved S (f.free (D + (h + 1))) (D + (h + 1)) (2 * 1) W := by
  let t := D + (h + 1)
  have ht : c ≤ 2 ^ t := hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hl : h < t := by unfold t; omega
  have hp (j : Fin r) : a ≤ f.free t j h := by
    rwa [free, f.before j hl, Nat.sub_zero]
  have hf (j : Fin r) (u : ℕ) (hle : t ≤ u) (hlt : u < t + 2) :
      idleBefore (f.free t) (h + 1) j u = c - r := by
    rw [idleBefore, ite_eq_left (by omega : h + 1 ≤ u), f.end_free ht j u hle hlt]
  refine Reserved.insert_tick hP hl hp ?_
  refine Reserved.extend (U := U) ?_ (fun j => (hU.size j).le.trans_eq
    (hf j (t + 1) (by omega) (by omega)).symm) hU.unique hU.open_site
  refine Reserved.extend (U := V) ?_ (fun j => (hV.size j).le.trans_eq
    (hf j t le_rfl (by omega)).symm) hV.unique hV.open_site
  refine interval hD hc ?_ (fun j => ?_) hi
  · intro j u h₁ h₂
    rw [free, f.before j h₂, Nat.sub_zero,
      slots_full (hh.trans (Nat.pow_le_pow_right (by decide) h₁))]
  rw [hV.size_after, hU.size_after, hP.size_after]
  have := hw j
  omega

end SwitchClock
end PauliReadout
