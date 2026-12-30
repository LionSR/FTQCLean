/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.LeastGauge
import Mathlib.Algebra.Order.Floor.Div

/-!
# The one-channel profile for exact storage

For a fixed logical dimension a, let e(g) be the least rank of the
noisy code projector divided by a among correctable codes with input
gauge dimension g. This is a positive integer whenever such a code
exists. We use zero as the value on an empty feasible set.

A control with k Kraus operators changes e(g) to ⌈e(g)/k⌉, provided
the ambient dimensions permit the control and the result fits in
the register. Thus the channel optimization is independent of the
control budget. The formula includes all integer rounding losses.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (A : Type) [Fintype A] [DecidableEq A]

/-- The outgoing gauge dimensions realized before control. -/
def ImageSize (N : KrausFamily X Y) (g e : ℕ) : Prop :=
  0 < g ∧ 0 < e ∧ ∃ W : Matrix X (A × Fin g) ℂ,
    Wᴴ * W = 1 ∧ Correctable N W ∧ outputRank W N = Fintype.card A * e

/-- Minimum output gauge dimension, with zero denoting impossibility. -/
noncomputable def profile (N : KrausFamily X Y) (g : ℕ) : ℕ :=
  sInf {e | ImageSize A N g e}

variable {A} {N : KrausFamily X Y} {g h m e : ℕ} {r : Round X}

omit [DecidableEq X] in
theorem ImageSize.minimum (he : ImageSize A N g e) : ImageSize A N g (profile A N g) :=
  Nat.sInf_mem (s := {n | ImageSize A N g n}) ⟨_, he⟩

omit [DecidableEq X] in
theorem ImageSize.profile_le (he : ImageSize A N g e) : profile A N g ≤ e :=
  Nat.sInf_le he

omit [DecidableEq X] in
theorem imageSize_of_pos (hp : 0 < profile A N g) : ImageSize A N g (profile A N g) := by
  by_cases he : ∃ n, ImageSize A N g n
  · obtain ⟨_, h⟩ := he
    exact h.minimum
  · have h : {n | ImageSize A N g n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ he ⟨n, hn⟩
    rw [profile, h, Nat.sInf_empty] at hp
    exact False.elim (Nat.lt_irrefl _ hp)

variable [Nonempty A]

theorem profile_le_rank {W : Matrix X (A × Fin g) ℂ} (hg : 0 < g) (hn : N.IsTP)
    (hw : Wᴴ * W = 1) (hc : Correctable N W) :
    0 < profile A N g ∧ Fintype.card A * profile A N g ≤ outputRank W N := by
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨e, _, he, hr, _⟩ := hc.minimum hw hn
  have hs : ImageSize A N g e := ⟨hg, he, W, hw, hc, hr⟩
  exact ⟨hs.minimum.2.1, hr.symm ▸ Nat.mul_le_mul_left _ hs.profile_le⟩

/-- The feasible input gauges form an initial interval of the positive
integers, on which the profile is nondecreasing. -/
theorem profile_mono (hn : N.IsTP) (hh : 0 < h) (hle : h ≤ g) (hp : 0 < profile A N g) :
    0 < profile A N h ∧ profile A N h ≤ profile A N g := by
  obtain ⟨_, _, W, hw, hc, hr⟩ := imageSize_of_pos hp
  obtain ⟨V, hv, hc', hr'⟩ := restrict_gauge hn hw hc hh hle
  obtain ⟨hpos, hu⟩ := profile_le_rank hh hn hv hc'
  exact ⟨hpos, Nat.le_of_mul_le_mul_left (hu.trans (hr'.trans hr.le)) Fintype.card_pos⟩

/-- The only quantum optimization needed for a transition is the
one-channel profile. -/
theorem step_iff_profile :
    Step A g r m ↔ Fits A X m ∧ Fintype.card r.Y ≤ Fintype.card X * r.budget ∧
      0 < profile A r.noise g ∧ profile A r.noise g ≤ m * r.budget := by
  constructor
  · rintro ⟨hg, hm, hy, W, hw, hc, hr⟩
    obtain ⟨hp, hl⟩ := profile_le_rank hg r.tp hw hc
    rw [Nat.mul_assoc] at hr
    exact ⟨hm, hy, hp, Nat.le_of_mul_le_mul_left (hl.trans hr) Fintype.card_pos⟩
  · rintro ⟨hm, hy, hp, hr⟩
    obtain ⟨hg, _, W, hw, hc, he⟩ := imageSize_of_pos hp
    exact ⟨hg, hm, hy, W, hw, hc, by rw [he, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr⟩

/-- Whenever a transition exists, the minimum outgoing dimension is the
rounded quotient. -/
theorem Step.advance_eq (s : Step A g r m) :
    advance A g r = profile A r.noise g ⌈/⌉ r.budget := by
  obtain ⟨hm, hy, hp, hr⟩ := step_iff_profile.mp s.minimum
  have hk : 0 < r.budget := Nat.pos_of_mul_pos_left (hp.trans_le hr)
  have he := (ceilDiv_le_iff_le_mul hk).mpr (hr.trans_eq (Nat.mul_comm _ _))
  have hl := (ceilDiv_le_iff_le_mul hk).mp
    (le_refl (profile A r.noise g ⌈/⌉ r.budget))
  have ht := Nat.pos_of_mul_pos_left (hp.trans_le hl)
  have hf : Fits A X (profile A r.noise g ⌈/⌉ r.budget) :=
    ⟨ht, (Nat.mul_le_mul_left _ he).trans hm.2⟩
  exact le_antisymm (step_iff_profile.mpr
    ⟨hf, hy, hp, hl.trans_eq (Nat.mul_comm _ _)⟩).advance_le he

/-- Closed recursion with failure at zero. -/
theorem advance_eq (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (g : ℕ)
    (r : Round X) :
    let e := profile A r.noise g
    let m := e ⌈/⌉ r.budget
    advance A g r =
      if 0 < e ∧ 0 < r.budget ∧ Fintype.card r.Y ≤ Fintype.card X * r.budget ∧
          Fintype.card A * m ≤ Fintype.card X then m else 0 := by
  intro e m
  split
  · rename_i h
    obtain ⟨hp, hk, hy, hm⟩ := h
    have hl := (ceilDiv_le_iff_le_mul hk).mp (le_refl m)
    have ht : 0 < m := Nat.pos_of_mul_pos_left (hp.trans_le hl)
    exact (step_iff_profile.mpr
      ⟨⟨ht, hm⟩, hy, hp, hl.trans_eq (Nat.mul_comm _ _)⟩).advance_eq
  · rename_i h
    by_contra! hne
    have hs := step_of_advance_pos (Nat.pos_of_ne_zero hne)
    obtain ⟨hm, hy, hp, hr⟩ := step_iff_profile.mp hs
    rw [hs.advance_eq] at hm
    exact h ⟨hp, Nat.pos_of_mul_pos_left (hp.trans_le hr), hy, hm.2⟩

end Reliability.ExactMemory
