/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CriticalClock
import FTQCLean.FT.Readout.Bounds.PackedPrice

/-!
# Independent order switches near the minimum possible depth

Exclude the highest load sites from private and shared gates
separately. After setting the special gates aside, every reserved
site already fits in the middle interval. Three simultaneous
matching steps then reduce the peak on the remaining sites.
-/

open Finset StabCode Symp.Checks

namespace PauliReadout

variable {n r w c D a h s : ℕ} {M : Fin r → Pauli (Fin n)}

namespace SwitchSites

variable (p : SwitchSites M)

/-- On the ordinary graph at least one incidence has disappeared
at a private site and at least two at a shared site. -/
theorem residual (hr : ∀ i, #(rows M i) ≤ D + 3)
    (hp : ∀ j u, if u.2 = true ∧ j ≠ u.1 then
      p.site j u ∉ crowded M (D + 3) else p.site j u ∉ crowded M (D + 2)) :
    Residual M p.allSites D p.ordinary (2 * r) (D + 3) := by
  have hsub (j : Fin r) : p.ordinary j ⊆ (M j).support := sdiff_subset
  refine ⟨hsub, fun j => ?_,
    fun i => (card_le_card (pending_sub hsub i)).trans (hr i), fun i hi => ?_⟩
  · rw [ordinary, sdiff_sdiff_self_left, inter_eq_right.mpr (p.belongs j), p.block_size]
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  obtain ⟨u, _, rfl⟩ := mem_image.mp hj
  let i := p.site j u
  let A := pending p.ordinary i
  have he (k : Fin r) (hk : i ∈ p.block k) : k ∉ A := by
    intro hl
    exact (mem_sdiff.mp (mem_filter.mp hl).2).2 hk
  have hx : j ∉ A := he _ (p.hit _ _)
  have hs : insert j A ⊆ rows M i :=
    insert_subset (mem_rows.mpr (p.mem _ _)) (pending_sub hsub _)
  have hu := hp j u
  change #A ≤ D
  split at hu
  · rename_i h
    have hk : i ∈ p.block u.1 := by
      have heq : i = p.site u.1 (j, true) := by
        rw [← p.same, show (u.1, true) = u by rw [← h.1]]
      rw [heq]
      exact p.hit _ _
    have hv := card_le_card (insert_subset (mem_rows.mpr (p.belongs _ hk)) hs)
    have hm : u.1 ∉ insert j A := by simp [h.2.symm, he _ hk]
    rw [card_insert_of_notMem hm, card_insert_of_notMem hx] at hv
    exact le_of_not_gt fun hh => hu (mem_filter.mpr ⟨mem_univ _, by
      change D + 3 ≤ #(rows M i)
      omega⟩)
  have hv := card_le_card hs
  rw [card_insert_of_notMem hx] at hv
  exact le_of_not_gt fun hh => hu (mem_filter.mpr ⟨mem_univ _, by
    change D + 2 ≤ #(rows M i)
    omega⟩)

/-- Existence of a switch layout whose special sites require
no further access on any of the three selected ticks. -/
theorem critical {S : StabCode (Fin n)} (h : PackedWeight n r w)
    (hm : S.IsBasis M) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical) (hr : ∀ i, #(rows M i) ≤ D + 3)
    (hu : 2 * r ^ 2 + #(crowded M (D + 2)) ≤ w)
    (hv : 2 * n + 2 * r ^ 2 + #(crowded M (D + 3)) ≤ 3 * w) :
    ∃ p : SwitchSites M, Residual M p.allSites D p.ordinary (2 * r) (D + 3) := by
  obtain ⟨p, hp⟩ := exists_avoiding (crowded M (D + 2)) (crowded M (D + 3)) (M := M)
    (fun j => by
      refine le_trans ?_ (le_card_sdiff _ _)
      rw [← GenPauli.weight_eq_card_support]
      have := h.row hd hk hm j
      omega)
    (fun j k hj => by
      refine le_trans ?_ (le_card_sdiff _ _)
      have := packed_clashes h hd hk hm hj.ne
      omega)
  exact ⟨p, p.residual hr hp⟩

/-- The three load conditions suffice even after the deletions
needed to choose all earlier service sets. -/
theorem critical_schedule (hs : Residual M p.allSites D p.ordinary (2 * r) (D + 3))
    (hm : Separate (fun j => (M j).toSymp)) (hw : ∀ j, (M j).weight = w)
    (hD : 0 < D) (hc : 0 < c) (hr : r ≤ c) (hh : c ≤ 2 ^ (h + 1)) (ha : a ≤ slots c h)
    (hu : w ≤ (D + 2) * c + a)
    (hb : Broad n r w c (2 * r + a + c + 2 * r ^ 2) s)
    (h₃ : #(crowded M (D + 3)) ≤ (D + 3) * a)
    (h₂ : #(crowded M (D + 2)) ≤ (D + 2) * (c - r))
    (h₁ : #(crowded M (D + 1)) ≤ (D + 1) * (c - r)) :
    ∃ τ : Schedule M (fun _ => c) (D + (h + 1) + 2), τ.DuringTree ∧ τ.Even := by
  have hsize := p.size
  obtain ⟨P, hp, h'⟩ := hs.step (by omega) hm hw (ha.trans (min_le_left _ _)) hb (by omega) h₃
  obtain ⟨U, hj, h''⟩ := h'.step (by omega) hm hw (Nat.sub_le c r) hb (by omega) h₂
  obtain ⟨V, hk, h'''⟩ := h''.step le_rfl hm hw (Nat.sub_le c r) hb (by omega) h₁
  obtain ⟨f⟩ := SwitchClock.exists_clock (b := 1) (by simpa using hr)
  have ht : c ≤ 2 ^ (D + (h + 1)) :=
    hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply p.complete f hc ht
  refine f.three_ticks hD hc hh ha hp hj hk h'''.peak ?_
  intro j
  rw [ordinary, card_sdiff_of_subset (p.belongs j), p.block_size,
    ← GenPauli.weight_eq_card_support, hw]
  rw [add_mul] at hu
  omega

end SwitchSites
end PauliReadout
