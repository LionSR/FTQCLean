/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.Assembly
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckSelection

/-!
# Tagged single-error correction at arbitrary even lengths

For any `s ≥ 6`, the same `s+2` rows suffice for every even
length from six to `2^s - 6` inclusive, and also for `2^s`.
Only the last two packets need be incomplete. This avoids rounding
the length down to a multiple of eight and fixing the remainder.
-/

open Finset Function

namespace Symp.Checks.Packets

variable {n m s : ℕ}

private theorem two_packets (hn : 6 ≤ n) (he : 2 ∣ n) (hu : n ≤ 26 ∨ n = 32) :
    ∃ a b, Nonempty (Packet a) ∧ Nonempty (Packet b) ∧ a + b = n := by
  have hz : Nonempty (Packet 0) := by
    refine ⟨fun _ => 0, fun _ => 0, ⟨fun p => Fin.elim0 p.1, fun p => Fin.elim0 p.1⟩, ?_⟩
    intro i j
    simp [form_eq_add, dotProduct]
  have h : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨
      n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 32 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, hz, six, rfl⟩
  · exact ⟨_, _, hz, eight, rfl⟩
  · exact ⟨_, _, hz, ten, rfl⟩
  · exact ⟨_, _, six, six, rfl⟩
  · exact ⟨_, _, six, eight, rfl⟩
  · exact ⟨_, _, eight, eight, rfl⟩
  · exact ⟨_, _, eight, ten, rfl⟩
  · exact ⟨_, _, ten, ten, rfl⟩
  · exact ⟨_, _, six, full, rfl⟩
  · exact ⟨_, _, eight, full, rfl⟩
  · exact ⟨_, _, ten, full, rfl⟩
  exact ⟨_, _, full, full, rfl⟩

/-- Leave at most two partial packets. -/
theorem lengths (hm : 2 ≤ m) (hn : 6 ≤ n) (he : 2 ∣ n)
    (hu : n + 6 ≤ m * 16 ∨ n = m * 16) :
    ∃ (k : ℕ) (l : Fin k ⊕ Bool → ℕ), k + 2 ≤ m ∧
      (∀ i, Nonempty (Packet (l i))) ∧ Fintype.card (Σ i, Fin (l i)) = n := by
  let k := min ((n - 6) / 16) (m - 2)
  have hk : k + 2 ≤ m := by unfold k; omega
  have hl : 6 ≤ n - k * 16 := by unfold k; omega
  have hb : n - k * 16 ≤ 26 ∨ n - k * 16 = 32 := by unfold k; omega
  obtain ⟨a, b, ha, hb, hh⟩ := two_packets hl (by omega) hb
  refine ⟨k, Sum.elim (fun _ => 16) (fun j => if j then a else b), hk, ?_, ?_⟩
  · rintro (i | (_ | _))
    · exact full
    · exact hb
    exact ha
  simp only [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl,
    Sum.elim_inr, Fintype.card_fin, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
    smul_eq_mul]
  omega

/-- Fill a binary address space up to a gap of six, or fill
it completely. No assumption of even address width. -/
theorem tagged_even (hs : 6 ≤ s) (hn : 6 ≤ n) (he : 2 ∣ n)
    (hu : n + 6 ≤ 2 ^ s ∨ n = 2 ^ s) :
    ∃ x y : Fin n → Fin (s - 4) ⊕ Fin 4 → F2, Separate (tagged x y) ∧
      ∀ j k, form (tagged x y j) (tagged x y k) = 0 := by
  let m := 2 ^ (s - 4)
  have hm : 2 ≤ m := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s - 4 by omega)
  have hc : 2 ^ s = m * 16 := by
    conv_lhs => rw [show s = s - 4 + 4 by omega, pow_add]
    rfl
  rw [hc] at hu
  obtain ⟨k, l, hk, hl, hh⟩ := lengths hm hn he hu
  let P := fun i => Classical.choice (hl i)
  have htri := F2.Triangles.paired_bits (s - 6)
  have hw : s - 6 + 2 = s - 4 := by omega
  rw [hw] at htri
  obtain ⟨x, y, z, hx⟩ := htri
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Fin k ⊕ Bool)
    (β := Fin (2 ^ (s - 6 + 1)) × Bool) (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rwa [← pow_succ, hw])
  have ht := hx.restrict f.injective
  let e : Fin n ≃ (Σ i, Fin (l i)) := Fintype.equivOfCardEq (by simp [hh])
  refine ⟨join (x ∘ f) (fun d => (P d).x) ∘ e, join (y ∘ f) (fun d => (P d).y) ∘ e,
    (separate P (Tagged.separate ht.add ht.left ht.right ht.output)).pick e.toEmbedding, ?_⟩
  have hr (j) : tagged (join (x ∘ f) (fun d => (P d).x) ∘ e)
      (join (y ∘ f) (fun d => (P d).y) ∘ e) j =
      reindex e.symm (assembly P (x ∘ f) (y ∘ f) j) := by funext i; cases i <;> rfl
  intro j k
  rw [hr, hr, form_reindex, commute]

end Symp.Checks.Packets
namespace StabCode

/-- Single-error correction with no extra padding sites. -/
theorem dense_even {s n : ℕ} (hs : 6 ≤ s) (hn : 6 ≤ n) (he : 2 ∣ n)
    (hu : n + 6 ≤ 2 ^ s ∨ n = 2 ^ s) :
    ∃ S : StabCode (Fin n), S.rank ≤ s + 2 ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 := by
  obtain ⟨x, y, hp, hc⟩ := Symp.Checks.Packets.tagged_even hs hn he hu
  obtain ⟨S, M, hm, hd, hp, _⟩ := hp.realize hc
  have := hm.rank_le_card
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at this
  exact ⟨S, by omega, hd, hp⟩

end StabCode
