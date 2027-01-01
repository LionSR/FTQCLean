/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.EvenPlan
import FTQCLean.FT.Readout.Latin.Booking
import FTQCLean.FT.Readout.Latin.Cosets

/-!
# Pipelined direct plans on the Latin square family

Use batches of `2b` interactions, with up to `m` batches per
row on each full tick and `l` on the final CNOT layer. This avoids
all sign corrections while exploiting partially live groups.
-/

open Finset Symp.Checks.Latin

namespace PauliReadout.Latin

variable {u d b h m l B : ℕ}

/-- A full circuit under integer batch capacities. For instance,
in the six-incidence design the number of uniform groups is `6b`
and the batch size is `2b`. No divisibility by six is needed. -/
theorem overlapped (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d)
    (hw : 2 * b * (b * B) = b ^ (2 * u)) (hm : 0 < m) (hl : l ≤ m) (hn : B ≤ d * m + l)
    (hh : 0 < h) (hc : (m + l) * (2 * b) ≤ 2 ^ h) :
    let n := b ^ (2 * u)
    let r := 3 * u * b
    let A := r * (m * (2 * b))
    Direct n (n - r) A (3 * u * n + A - r) (h + d) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hu
  have hb' : 0 < b / 2 := Nat.div_pos (Nat.le_of_dvd hb he) (by decide)
  let : NeZero (b / 2) := ⟨hb'.ne'⟩
  let Y := Fin (b / 2)
  let X := Letters Y
  let H := Phases t Y
  have hx : Fintype.card X = b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_div_cancel' he]
  have hs : Fintype.card (Site (t + 2) X) = b ^ (2 * (t + 2)) := by rw [site_card, hx]
  have hk : Fintype.card H = B := by
    have hi : 2 * Fintype.card H = b ^ (2 * t + 2) := (phase_card t Y).trans (by rw [hx])
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (b * b) by positivity)
    calc
      _ = 2 * Fintype.card H * b ^ 2 := by ring
      _ = _ := by rw [hi, ← pow_add, show 2 * t + 2 + 2 = 2 * (t + 2) by omega, ← hw]; ring
  let p := Fintype.equivFinOfCardEq hs
  let e := (Fintype.equivFinOfCardEq
    ((row_card (t + 2) X).trans (by rw [hx] : _ = 3 * (t + 2) * b))).symm
  have hp := (separate (X := X) (by omega : 0 < t + 2)).relabel p e
  have he' : 2 ∣ Fintype.card X := by rwa [hx]
  obtain ⟨S, M, hM, hD, _, ht⟩ := hp.realize
    fun j k => (Symp.form_reindex p _ _).trans (orthogonal hu he' (e j) (e k))
  obtain ⟨σ, hσ, hi⟩ := batch_booking hk (by omega : 0 < d) hd hm hl hn hh hc
  have ha : 0 < m * (2 * b) := by positivity
  have hc' : m * (2 * b) ≤ 2 ^ h := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hc
  have hdiv : 2 * Fintype.card (X × X × H) ∣ Fintype.card (Site (t + 2) X) := by
    rw [hs, Fintype.card_prod, Fintype.card_prod (α := X) (β := H), hx, hk, ← hw, mul_assoc]
  have hsize : 2 * b * Fintype.card (X × H) = Fintype.card (Site (t + 2) X) := by
    rw [hs, Fintype.card_prod, hx, hk, hw]
  obtain ⟨τ, hτ, hE⟩ := lift_booking joint_differences hdiv ht hsize ha σ hσ hi
  have hr := hM.rank_le_card
  have hk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr hk
  have hx := Direct.of_even_during hM hD (k := b ^ (2 * (t + 2)) - 3 * (t + 2) * b)
    (by omega) (fun _ => ha) (fun _ => hc') (Nat.le_add_left _ _) hτ hE
  have hd' (i : Fin (b ^ (2 * (t + 2)))) : #(rows M i) = 3 * (t + 2) := by
    refine Eq.trans ?_ (site_load (p.symm i))
    exact card_equiv e fun j => by
      rw [mem_rows, touches ht, mem_filter]
      simp only [mem_univ, true_and, mem]
  have hg : ∑ j, (M j).weight = 3 * (t + 2) * b ^ (2 * (t + 2)) := by
    simp only [sum_rows, hd', sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rwa [hg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, add_comm d h] at hx

end PauliReadout.Latin
