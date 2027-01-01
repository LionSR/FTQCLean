/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Clock
import FTQCLean.FT.Readout.Staggered

/-!
# Sharing the last copy layer in a structured sparse readout

First schedule only the additive classes, treating each class
as an indivisible batch of `w` gates at a row. Each row family has
the same requests. A timetable for this small problem lifts to
all `b^(2u)` physical sites with zero ordering signs.
-/

open Finset Function Symp.Checks.Latin

namespace PauliReadout.Latin

variable {u d b c h m w l T n r : ℕ}

/-- Reserve room for `l` batches on the last copy tick and `m`
batches per full data tick. The last copy tick still needs the
other ports for CNOTs. -/
theorem batch_booking {H : Type*} [Fintype H] (hcard : Fintype.card H = b)
    (hd : 0 < d) (hu : 3 * u ≤ d) (hm : 0 < m) (hl : l ≤ m)
    (hb : b ≤ d * m + l) (hh : 0 < h) (hw : (m + l) * w ≤ 2 ^ h) :
    ∃ σ : Bank u → H → Fin (d + h),
      (∀ j t, #(univ.filter fun i => σ j i = t) * w ≤ slots (m * w) t.val) ∧
      ∀ i j k, σ j i = σ k i → j = k := by
  classical
  let q := fun t => if h ≤ t then m else if h = t + 1 then l else 0
  have hq : ∀ t, q t ≤ m := by intro t; unfold q; split_ifs <;> omega
  have hf (t : ℕ) (ht : h ≤ t) : q t = m := ite_eq_left ht
  have hs : b ≤ ∑ t ∈ range (d + h), q t := by
    rw [add_comm, sum_range_add]
    have he (t : ℕ) : q (h + t) = m := hf _ (by omega)
    have he' : q (h - 1) = l := by unfold q; split_ifs <;> omega
    have hv : l ≤ ∑ t ∈ range h, q t := by
      rw [← he']
      exact single_le_sum (fun i _ => Nat.zero_le (q i)) (mem_range.mpr (by omega))
    simp only [he, sum_const, card_range, smul_eq_mul]
    omega
  have hc (t : ℕ) : q t * w ≤ slots (m * w) t := by
    by_cases ht : h ≤ t
    · have ha : m * w ≤ 2 ^ t :=
        (Nat.mul_le_mul_right _ (Nat.le_add_right m l)).trans
          (hw.trans (Nat.pow_le_pow_right (by decide) ht))
      rw [slots_full ha, hf t ht]
    rw [slots, le_min_iff]
    refine ⟨Nat.mul_le_mul_right _ (hq t), ?_⟩
    by_cases ht' : h = t + 1
    · rw [show q t = l by simp [q, ht']]
      rw [ht', add_mul] at hw
      omega
    simp [q, ht, ht']
  obtain ⟨σ, hσ, hi⟩ := booking_of_tail (S := fun _ : Bank u => (univ : Finset H))
    (a := fun _ => m) (c := fun _ => q) (h := h) hd (fun _ => hm)
    (fun i => by simpa [mul_comm] using hu) (fun _ => hq) (fun _ => hf)
    (fun _ => by simpa [hcard] using hs)
  exact ⟨σ, fun j t => (Nat.mul_le_mul_right _ (hσ j t)).trans (hc _),
    fun i j k => hi i j k (mem_univ _) (mem_univ _)⟩

variable {X H : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    {p : Site u X ≃ Fin n} {e : Fin r ≃ Row u X} {M : Fin r → Pauli (Fin n)}
    {φ : Site u X →+ H}

theorem batch_size (hj : ∀ i, Surjective ((label i).prod φ))
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    (hw : w * Fintype.card (X × H) = Fintype.card (Site u X)) (j : Fin r) (t : H) :
    #((M j).support.filter fun i => φ (p.symm i) = t) = w := by
  let f := (label (e j).1).prod φ
  let y := ((e j).2, t)
  have h : #((M j).support.filter fun i => φ (p.symm i) = t) =
      #(univ.filter fun x => f x = y) := by
    apply card_equiv p.symm
    intro i
    rw [mem_filter, touches hm, mem_filter]
    simp only [mem_univ, true_and, f, y, AddMonoidHom.prod_apply, Prod.mk.injEq]
  rw [h]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card (X × H) by positivity)
  rw [AddMonoidHom.fiber_mul_card_of_surjective (hj _), hw]

omit [DecidableEq H] in
/-- Lift the booking. The gate on a row and a site uses the tick
for that row's bank and that site's shift class. -/
theorem lift_booking (hj : ∀ i, Surjective ((label i).prod φ))
    (hd : 2 * Fintype.card (X × X × H) ∣ Fintype.card (Site u X))
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    (hw : w * Fintype.card (X × H) = Fintype.card (Site u X)) (hc : 0 < c) (σ : Bank u → H → Fin T)
    (hs : ∀ j t, #(univ.filter fun i => σ j i = t) * w ≤ slots c t.val)
    (hi : ∀ i j k, σ j i = σ k i → j = k) :
    ∃ τ : Schedule M (fun _ => c) T, τ.DuringTree ∧ τ.Even := by
  classical
  let q := fun (j : Fin r) (i : Fin n) => σ (e j).1 (φ (p.symm i))
  have hcap (j : Fin r) (t : Fin T) :
      #((M j).support.filter fun i => q j i = t) ≤ slots c t.val := by
    let F := univ.filter fun i => σ (e j).1 i = t
    let U := (M j).support.filter fun i => q j i = t
    have hf : (U : Set (Fin n)).MapsTo (fun i => φ (p.symm i)) F :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have he (x : H) : #(U.filter fun i => φ (p.symm i) = x) ≤ w := by
      rw [← batch_size hj hm hw j x]
      exact card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hh := sum_le_card_nsmul F (fun x => #(U.filter fun i => φ (p.symm i) = x))
      w (fun x _ => he x)
    rw [← card_eq_sum_card_fiberwise hf, smul_eq_mul] at hh
    exact hh.trans (hs _ _)
  have ht : Timetable M (fun _ => c) q := by
    refine ⟨fun j t => (hcap j t).trans (min_le_left _ _), ?_⟩
    intro i j hj k hk h
    have hj' := (touches hm j i).mp (mem_rows.mp hj)
    have hk' := (touches hm k i).mp (mem_rows.mp hk)
    have he := hi (φ (p.symm i)) (e j).1 (e k).1 h
    exact e.injective (Prod.ext he (hj'.symm.trans (by rwa [he])))
  obtain ⟨τ, hτ, hp⟩ := ht.realize_ports (fun _ => hc)
    (fun j t => available (fun _ => c) j t.val)
    (fun j t => by rw [card_available]; exact hcap j t)
  exact ⟨τ, fun j i => hp j i, sign_free_classes φ (σ := σ) hd hm hτ⟩

end PauliReadout.Latin
