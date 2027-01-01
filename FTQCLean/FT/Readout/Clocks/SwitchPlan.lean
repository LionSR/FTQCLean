/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Reserved
import FTQCLean.FT.Readout.Clocks.SwitchOrder
import FTQCLean.FT.Readout.EvenPlan

/-!
# Eliminating sign gates without increasing depth

Use a small number of the final interaction slots as programmable
comparisons. All the reserved operations are required data gates,
so no extra work is incurred. Fanout can still overlap extraction.
-/

open Finset

namespace PauliReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {n k r c b T D h : ℕ} {M : Fin r → Pauli ι}

namespace SwitchClock

variable (f : SwitchClock r c b)

/-- Slots still available for ordinary work. -/
def free (T : ℕ) (j : Fin r) (t : ℕ) := slots c t - f.load T j t

theorem free_add (ht : c ≤ 2 ^ T) (j : Fin r) (t : ℕ) :
    f.free T j t + f.load T j t = slots c t := by
  apply Nat.sub_add_cancel
  rcases lt_or_ge t T with hh | hh
  · rw [f.before j hh]
    exact Nat.zero_le _
  rw [slots_full (ht.trans (Nat.pow_le_pow_right (by decide) hh))]
  exact f.load_le _

theorem free_sum (hc : 0 < c) (ht : c ≤ 2 ^ T) (hh : Nat.clog 2 c < T + 2 * b)
    (j : Fin r) :
    (∑ t ∈ range (T + 2 * b), f.free T j t) + 2 * r = throughput c (T + 2 * b) := by
  rw [← f.total T j, ← sum_add_distrib, ← slots_sum hc hh]
  exact sum_congr rfl fun t _ => f.free_add ht j t

end SwitchClock

namespace SwitchSites

variable (p : SwitchSites M) (f : SwitchClock r c b) (τ : Fin r → ι → Fin (T + 2 * b))

theorem load_bound (x : Fin r → Fin r → F2) (j : Fin r) (t : Fin (T + 2 * b)) :
    #((M j).support.filter fun i => p.place f τ x j i = t) ≤
      #((p.ordinary j).filter fun i => τ j i = t) + f.load T j t.val := by
  let U := univ.filter fun u : Fin r × Bool => f.time x T j u = t.val
  have hi : (M j).support.filter (fun i => p.place f τ x j i = t) ⊆
      ((p.ordinary j).filter fun i => τ j i = t) ∪ U.image (p.site j) := by
    intro i hi
    obtain ⟨hs, ht⟩ := mem_filter.mp hi
    by_cases hb : i ∈ p.block j
    · obtain ⟨u, _, rfl⟩ := mem_image.mp hb
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
        (p.special_place f τ x j u).symm.trans (congrArg Fin.val ht)⟩))
    rw [p.ordinary_place f τ x hb] at ht
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, hb⟩, ht⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans (f.load_eq x j).le) _))

/-- Any ordinary assignment respecting the reservations can be
completed without a separate layer for crossing signs. -/
theorem complete (hc : 0 < c) (ht : c ≤ 2 ^ T)
    (hb : Reserved p.ordinary (f.free T) T (2 * b) p.allSites) :
    ∃ s : Schedule M (fun _ => c) (T + 2 * b), s.DuringTree ∧ s.Even := by
  obtain ⟨τ, hu, hd, he⟩ := hb
  have hτ : p.Clear τ := ⟨hd, he⟩
  let σ := p.place f τ (p.baseline τ)
  have hs (j : Fin r) (t : Fin (T + 2 * b)) :
      #((M j).support.filter fun i => σ j i = t) ≤ slots c t.val :=
    (p.load_bound f τ _ j t).trans ((Nat.add_le_add_right (hu j t) _).trans_eq
      (f.free_add ht _ _))
  have hh : Timetable M (fun _ => c) σ := by
    refine ⟨fun j t => (hs j t).trans (min_le_left _ _), ?_⟩
    intro i j hj k hk hx
    rcases lt_trichotomy j k with hl | h | hl
    · exact (p.different f τ _ hτ hl (mem_rows.mp hj) (mem_rows.mp hk) hx).elim
    · exact h
    exact (p.different f τ _ hτ hl (mem_rows.mp hk) (mem_rows.mp hj) hx.symm).elim
  obtain ⟨s, hσ, hp⟩ := hh.realize_ports (fun _ => hc)
    (fun j t => available (fun _ => c) j t.val) (fun j t => by rw [card_available]; exact hs j t)
  exact ⟨s, hp, p.even f τ hτ hσ⟩

/-- **No sign gates at full interaction throughput.** The prefix
ends in `D` full ticks, the final `2b` ticks contain the programmable
pair comparisons. `Room` is a Hall condition for their unused ports. -/
theorem schedule (hd : 0 < D) (hc : 0 < c) (hh : c ≤ 2 ^ h)
    (hi : ∀ i, #(rows M i) ≤ D)
    (hw : ∀ j, (M j).weight ≤ throughput c (D + h + 2 * b))
    (hr : Room p.ordinary p.allSites c (2 * b)) (hb : r ≤ b * c) :
    ∃ s : Schedule M (fun _ => c) (D + h + 2 * b), s.DuringTree ∧ s.Even := by
  obtain ⟨g⟩ := SwitchClock.exists_clock hb
  have ht : c ≤ 2 ^ (D + h) :=
    hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply p.complete g hc ht
  refine reserved_of_tail hd hc (fun i => le_trans (card_le_card ?_) (hi i))
    (fun _ _ => (Nat.sub_le _ _).trans (min_le_left _ _)) ?_ (fun j => ?_) hr
  · intro j hj
    exact mem_rows.mpr (mem_sdiff.mp (mem_filter.mp hj).2).1
  · intro j t hl hu
    rw [SwitchClock.free, g.before j hu, Nat.sub_zero,
      slots_full (hh.trans (Nat.pow_le_pow_right (by decide) hl))]
  have hl := Nat.clog_le_of_le_pow hh
  have hs := g.free_sum hc ht (by omega) j
  have he := hw j
  rw [ordinary, card_sdiff_of_subset (p.belongs j), p.block_size,
    ← GenPauli.weight_eq_card_support]
  omega

end SwitchSites

/-- The control, gate and time budgets of the resulting actual
unitary extraction. All signs vanish by the interaction order. -/
theorem Direct.of_switches {S : StabCode (Fin n)} {N : Fin r → Pauli (Fin n)}
    (hm : S.IsGeneratedBy N) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (p : SwitchSites N) (hD : 0 < D) (hc : 0 < c) (hh : c ≤ 2 ^ h)
    (hi : ∀ i, #(rows N i) ≤ D)
    (hw : ∀ j, (N j).weight ≤ throughput c (D + h + 2 * b))
    (hr : Room p.ordinary p.allSites c (2 * b)) (hb : r ≤ b * c) :
    Direct n k (r * c) ((∑ j, (N j).weight) + r * c - r) (D + h + 2 * b) := by
  obtain ⟨s, hs, he⟩ := p.schedule hD hc hh hi hw hr hb
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    Direct.of_even_during hm hd hk (fun _ => hc) (fun _ => hh) (by omega) hs he

end PauliReadout
