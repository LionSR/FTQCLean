/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.BallIncidence

/-!
# Packing one family in the presence of a second family

New local Hamming alternative. Either every label of a given
family costs one address, or a short collision at least doubles
the cost of another family after a few sites are removed. Neither
family has to contain a full ball.
-/

open Finset Module

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Submodule F2 (Symp ι F2)}
  {G H : Finset (Finset ι)} {t s d L v : ℕ}

/-- A certified lower bound on the family size is enough to
charge that many labels. -/
theorem SeparatesSupports.target (h : SeparatesSupports U H)
    (hs : ∀ A ∈ H, #A ≤ s) (hd : IncidenceLE H d) (hv : v ≤ labelCount H)
    (hc : 3 ^ s * v + 2 ^ L * (L * (2 * s * d)) ≤ 2 ^ L * v) :
    v ≤ 2 ^ finrank F2 U := by
  rcases eq_zero_or_pos v with hz | hz
  · simp [hz]
  apply hv.trans (h.labeled hs hd L ?_)
  have hh := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hc) hz
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hv
  rw [hm, mul_add, mul_add (2 ^ L) v m]
  have := Nat.mul_le_mul_right m hh
  omega

theorem SeparatesSupports.alternative (h : SeparatesSupports U G) (h' : SeparatesSupports U H)
    (ht : ∀ A ∈ G, #A ≤ t) (hs : ∀ A ∈ H, #A ≤ s) (hd : IncidenceLE H d)
    (hv : v + 2 * t * d ≤ labelCount H)
    (hc : 3 ^ s * v + 2 ^ L * (L * (2 * s * d)) ≤ 2 ^ L * v) :
    labelCount G ≤ 2 ^ finrank F2 U ∨ 2 * v ≤ 2 ^ finrank F2 U := by
  by_cases hp : SeparatesLabels U G
  · left
    simpa only [labelCount_eq, F2, ZMod.card] using hp.packing
  right
  unfold SeparatesLabels at hp
  push Not at hp
  obtain ⟨a, ha, b, hb, he, hn⟩ := hp
  let R := (a - b).support
  have hr := away_rank (h _ ha _ hb he) (sub_ne_zero.mpr hn)
  have hm : #R ≤ 2 * t := by
    have hw := weight_add_le a (-b)
    rw [← sub_eq_add_neg, weight_neg] at hw
    change weight (a - b) ≤ _
    have h₁ : weight a ≤ t := ht _ ha
    have h₂ : weight b ≤ t := ht _ hb
    omega
  let J := H.filter (Disjoint · R)
  have hl : v ≤ labelCount J := Nat.le_of_add_le_add_right
    (hv.trans ((hd.remove R).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hm) _)))
  have hh := (h'.away R).target (fun A ha => hs A (mem_filter.mp ha).1)
    (hd.mono (filter_subset _ _)) hl hc
  apply (Nat.mul_le_mul_left 2 hh).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hr

/-- If one site accounts for at most three strings in the
second family, a four-site deletion costs at most twelve. -/
theorem SeparatesSupports.pair_alternative (h : SeparatesSupports U G)
    (h' : SeparatesSupports U H) (ht : ∀ A ∈ G, #A ≤ 2) (hs : ∀ A ∈ H, #A ≤ 1)
    (hd : IncidenceLE H 3) (hv : 41 ≤ labelCount H) :
    labelCount G ≤ 2 ^ finrank F2 U ∨ 2 * (labelCount H - 12) ≤ 2 ^ finrank F2 U := by
  apply h.alternative h' ht hs hd (L := 3) (by omega)
  norm_num
  omega

end Symp
