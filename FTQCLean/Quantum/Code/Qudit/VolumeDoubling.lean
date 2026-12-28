/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritBridge

/-!
# Multiplicity in splitting Pauli errors

New volume comparison. Every error of weight at most `2t` has at
least `choose (2t) t` decompositions as a sum of two radius-`t` errors,
provided `2t ≤ n`. This saves a central binomial factor when comparing
the redundancy sufficient in the Gilbert–Varshamov bound to that
required by the quantum Hamming bound. The proof uses the balanced
increment identity of Zhang–Chen (arXiv:2606.22538v2, eq. (12)).
-/

open Finset

namespace QuditBridge

variable {c : ℤ} {s t n : ℕ}

private theorem coeff_Phi_nonneg (hc : 1 ≤ c) (s m p q : ℕ) :
    0 ≤ ((Phi c s m).coeff q).coeff p := by
  have hc' : 0 ≤ c - 1 := by omega
  have hc0 : 0 ≤ c := by omega
  rw [coeff_Phi]
  refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
  split <;> positivity

/-- The number of common words of two radius-`t` balls decreases
when the centres are moved apart by one site. -/
theorem Cnt_step (hc : 1 ≤ c) (t : ℕ) (hs : s < n) :
    Cnt c t (s + 1) (n - (s + 1)) ≤ Cnt c t s (n - s) := by
  rw [show n - s = n - (s + 1) + 1 by omega,← sub_nonneg,Cnt_sub]
  exact coeff_Phi_nonneg hc _ _ _ _

theorem Cnt_antitone (hc : 1 ≤ c) (t : ℕ) {w : ℕ} (hs : s ≤ w) (hw : w ≤ n) :
    Cnt c t w (n - w) ≤ Cnt c t s (n - s) := by
  induction w,hs using Nat.le_induction with
  | base => exact le_rfl
  | succ w _ ih => exact (Cnt_step hc t hw).trans (ih (by omega))

private theorem edge_count (hc : 1 ≤ c) (t m : ℕ) :
    ((2 * t).choose t : ℤ) ≤ Cnt c t (2 * t) m := by
  have hc0 : 0 ≤ c := by omega
  have hc' : 0 ≤ c - 1 := by omega
  have ht := mem_range.mpr (Nat.lt_succ_self t)
  unfold Cnt
  refine le_trans ?_ (single_le_sum (fun p _ =>
    sum_nonneg fun q _ => coeff_Phi_nonneg hc (2 * t) m p q) ht)
  refine le_trans ?_ (single_le_sum (fun q _ => coeff_Phi_nonneg hc (2 * t) m t q) ht)
  rw [coeff_Phi_tt,Isum]
  refine le_trans ?_ (single_le_sum (s := range (t + 1)) (f := fun j =>
    if 2 * j + 2 * t ≤ 2 * t then
      (m.choose j : ℤ) * c ^ j * (2 * t).choose (t - j) *
        ((t - j).choose (2 * t - 2 * j - 2 * t) : ℤ) * (c - 1) ^ (2 * t - 2 * j - 2 * t)
    else 0) (fun j _ => by split <;> positivity) (mem_range.mpr (Nat.succ_pos t)))
  simp

/-- Uniform lower bound on two-centre intersections in the whole
overlap region. -/
theorem choose_le_Cnt (hc : 1 ≤ c) (hs : s ≤ 2 * t) (ht : 2 * t ≤ n) :
    ((2 * t).choose t : ℤ) ≤ Cnt c t s (n - s) :=
  (edge_count hc t _).trans (Cnt_antitone hc t hs ht)

end QuditBridge

namespace QuditPauli

open QCode QuditBridge

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

private def errors (d : ℕ) [NeZero d] (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :=
  univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y ≤ t)

private theorem card_errors (d : ℕ) [NeZero d] (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    #(errors d ι t) = quditVolume d t (Fintype.card ι) := by
  simpa only [errors,zero_sub,Symp.weight_neg,and_self,quditVolume] using
    card_ball (d := d) (ι := ι) t

theorem choose_le_twoCentre (hd : 2 ≤ d) (ht : 2 * t ≤ Fintype.card ι)
    (z : Symp ι (ZMod d)) (hz : Symp.weight z ≤ 2 * t) :
    (2 * t).choose t ≤ #{y : Symp ι (ZMod d) |
      Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t} := by
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hc : 1 ≤ (d : ℤ) ^ 2 - 1 := by nlinarith
  have h := choose_le_Cnt hc hz ht
  rw [← card_twoCentre_eq_Cnt] at h
  exact_mod_cast h

private theorem choose_le_fiber (hd : 2 ≤ d) (ht : 2 * t ≤ Fintype.card ι)
    (z : Symp ι (ZMod d)) (hz : Symp.weight z ≤ 2 * t) :
    (2 * t).choose t ≤ #{p ∈ (errors d ι t) ×ˢ (errors d ι t) | p.1 + p.2 = z} := by
  refine (choose_le_twoCentre hd ht z hz).trans (card_le_card_of_injOn
    (fun y => (y,z-y)) ?_ (fun a _ b _ h => congrArg Prod.fst h))
  intro y hy
  obtain ⟨hy,hz⟩ := (mem_filter.mp hy).2
  simp [errors,hy,hz]

private theorem fiber_sum (d n t : ℕ) [NeZero d] :
    ∑ z ∈ errors d (Fin n) (2 * t),
      #{p ∈ errors d (Fin n) t ×ˢ errors d (Fin n) t | p.1 + p.2 = z} ≤
        quditVolume d t n ^ 2 := by
  let B := errors d (Fin n) t
  have hB : #B = quditVolume d t n := by simpa [B] using card_errors d (Fin n) t
  let f := fun p : Symp (Fin n) (ZMod d) × Symp (Fin n) (ZMod d) => p.1 + p.2
  rw [← hB,sq,← card_product,card_eq_sum_card_fiberwise (s := B ×ˢ B) (f := f) (t := univ)
    (fun p _ => mem_univ _)]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Excluding the zero error removes a full copy of the smaller ball
from the pair count. This is the form used for projective counting. -/
theorem volume_doubling_sub_one (d n t : ℕ) (hd : 2 ≤ d) (ht : 2 * t ≤ n) :
    (2 * t).choose t * (quditVolume d (2 * t) n - 1) ≤
      quditVolume d t n * (quditVolume d t n - 1) := by
  let : NeZero d := ⟨by omega⟩
  let B := errors d (Fin n) t
  let E := errors d (Fin n) (2 * t)
  have hB : #B = quditVolume d t n := by simpa [B] using card_errors d (Fin n) t
  have hE : #E = quditVolume d (2 * t) n := by simpa [E] using card_errors d (Fin n) (2 * t)
  have h0 : 0 ∈ E := by simp [E,errors]
  let g := fun z : Symp (Fin n) (ZMod d) => #{p ∈ B ×ˢ B | p.1 + p.2 = z}
  have hg : #B ≤ g 0 := by
    refine card_le_card_of_injOn (fun y => (y,-y)) ?_ (fun a _ b _ e => congrArg Prod.fst e)
    intro y hy
    have hy' := (mem_filter.mp hy).2
    simp [B,errors,Symp.weight_neg,hy']
  have hf : (∑ z ∈ E.erase 0, g z) + g 0 ≤ #B ^ 2 := by
    rw [sum_erase_add _ _ h0,hB]
    exact fiber_sum d n t
  rw [← hE,← hB,← card_erase_of_mem h0,mul_comm,← Nat.nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ z ∈ E.erase 0, g z) ?_ ?_
  · exact sum_le_sum fun z hz => choose_le_fiber hd (by simpa) z
      (mem_filter.mp (mem_of_mem_erase hz)).2
  · rw [Nat.mul_sub_left_distrib,mul_one,← sq]
    omega

/-- **Volume doubling with multiplicity.** The volume used in the
distance-`2t+1` existence bound is at most the square of the packing
volume divided by the central binomial coefficient. -/
theorem volume_doubling (d n t : ℕ) (hd : 2 ≤ d) (ht : 2 * t ≤ n) :
    (2 * t).choose t * quditVolume d (2 * t) n ≤ quditVolume d t n ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  let E := errors d (Fin n) (2 * t)
  have hE : #E = quditVolume d (2 * t) n := by simpa [E] using card_errors d (Fin n) (2 * t)
  rw [← hE,mul_comm,← Nat.nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum fun z hz => choose_le_fiber hd (by simpa) z (mem_filter.mp hz).2)
    (fiber_sum d n t)

end QuditPauli
