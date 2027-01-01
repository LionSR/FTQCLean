/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.SupportVolume
import FTQCLean.Symplectic.SupportSeparation

/-!
# Labeled packing under a maximum incidence condition

A new Hamming bound for arbitrary support families. If each site
occurs in a small enough fraction of the allowed labeled errors,
all their labels count at full price, even for degenerate codes.

Each collision permits erasing at most `2t` sites and dropping at
least one check dimension. Stop after a bounded number of steps,
using commuting packing on the remaining supports if necessary.
No isotropy hypothesis is needed at any step.
-/

open Finset Module

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Submodule F2 (Symp ι F2)}
  {G : Finset (Finset ι)} {t d L : ℕ}

theorem SeparatesSupports.cut (h : SeparatesSupports U G) (ht : ∀ A ∈ G, #A ≤ t)
    (hd : IncidenceLE G d) (L : ℕ) :
    ∃ k ≤ L, 2 ^ k * (labelCount G - k * (2 * t * d)) ≤
      (if k = L then 3 ^ t else 1) * 2 ^ finrank F2 U := by
  induction L generalizing U G with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [pow_zero, zero_mul, Nat.sub_zero, one_mul, ↓reduceIte]
    rw [mul_comm]
    exact (labelCount_le ht).trans
      (Nat.mul_le_mul_right _ (by simpa only [F2, ZMod.card] using h.packing))
  | succ L ih =>
    by_cases hp : SeparatesLabels U G
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simpa only [labelCount_eq, pow_zero, zero_mul, Nat.sub_zero, one_mul, Nat.zero_ne_add_one,
        ↓reduceIte, F2, ZMod.card] using hp.packing
    unfold SeparatesLabels at hp
    push Not at hp
    obtain ⟨v, hv, w, hw, he, hn⟩ := hp
    let R := (v - w).support
    have hr := away_rank (h _ hv _ hw he) (sub_ne_zero.mpr hn)
    have hm : #R ≤ 2 * t := by
      have ha := weight_add_le v (-w)
      rw [← sub_eq_add_neg, weight_neg] at ha
      change weight (v - w) ≤ _
      have h₁ : weight v ≤ t := ht _ hv
      have h₂ : weight w ≤ t := ht _ hw
      omega
    obtain ⟨k, hk, hc⟩ := ih (h.away R) (fun A ha => ht A (mem_filter.mp ha).1)
      (hd.mono (filter_subset _ _))
    have ha : labelCount G ≤ labelCount (G.filter (Disjoint · R)) + 2 * t * d :=
      (hd.remove R).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hm) _)
    have hl : labelCount G - (k + 1) * (2 * t * d) ≤
        labelCount (G.filter (Disjoint · R)) - k * (2 * t * d) := by
      rw [add_mul, one_mul]
      omega
    refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
    rw [pow_succ', mul_assoc]
    simp only [Nat.succ_inj]
    refine (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left _ hl).trans hc)).trans ?_
    rw [mul_left_comm, ← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)

private theorem finish {V W a b k : ℕ} (hb : 0 < b) (h : b * V + 2 ^ L * (L * a) ≤ 2 ^ L * V)
    (hk : k ≤ L) (hc : 2 ^ k * (V - k * a) ≤ (if k = L then b else 1) * W) :
    V ≤ W := by
  have hp : 0 < 2 ^ L := by positivity
  have hv := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h) hp
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [ite_eq_left rfl, Nat.mul_sub] at hc
    exact Nat.le_of_mul_le_mul_left (by omega : b * V ≤ b * W) hb
  rw [ite_eq_right hk.ne, one_mul] at hc
  have h₁ : (k + 1) * a ≤ V := (Nat.mul_le_mul_right a hk).trans hv
  have h₂ : V ≤ (k + 1) * (V - k * a) := by
    rw [Nat.mul_sub]
    exact Nat.le_sub_of_add_le (by
      nlinarith only [Nat.mul_le_mul_left k h₁])
  exact h₂.trans ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k))).trans hc)

/-- Charge all `3^w` Pauli labels on every support of weight `w`.
The cutoff `L` is free and can be optimized for the chosen radius. -/
theorem SeparatesSupports.labeled (h : SeparatesSupports U G) (ht : ∀ A ∈ G, #A ≤ t)
    (hd : IncidenceLE G d) (L : ℕ)
    (hc : 3 ^ t * labelCount G + 2 ^ L * (L * (2 * t * d)) ≤ 2 ^ L * labelCount G) :
    labelCount G ≤ 2 ^ finrank F2 U := by
  obtain ⟨k, hk, hh⟩ := h.cut ht hd L
  exact finish (by positivity) hc hk hh

/-- At weight at most two it suffices for each site to touch at
most one in 28 allowed labeled errors. -/
theorem SeparatesSupports.doubles (h : SeparatesSupports U G) (ht : ∀ A ∈ G, #A ≤ 2)
    (hd : IncidenceLE G d) (hc : 28 * d ≤ labelCount G) :
    labelCount G ≤ 2 ^ finrank F2 U := by
  apply h.labeled ht hd 5
  norm_num
  omega

end Symp
