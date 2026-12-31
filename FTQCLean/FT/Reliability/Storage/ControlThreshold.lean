/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.GaugeProfile
import FTQCLean.FT.Reliability.Storage.PeriodicControl

/-!
# Threshold in the number of Kraus operators of the control

For one fixed noise channel, arbitrarily long exact storage with
possibly time-dependent controls is equivalent to one inequality for
the one-channel profile. We include the dimension condition on the
entire noisy register. It can matter if the noise changes its size.

One can also omit the final support constraint. The finite test then
takes at most ⌊|X| / |A|⌋ periods. Here |X| and |A| are Hilbert space
dimensions, so the bound can be exponential in the number of qubits.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Nonempty A] {g b m : ℕ} {p : List (Round X)} {r : Round X}

omit [Fintype X] in
theorem periods_singleton (r : Round X) (n : ℕ) :
    periods [r] n = List.replicate n r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [periods, ih, List.replicate_succ, List.singleton_append]

/-- A fixed point of the dimension inequality gives a single control
which returns the logical system to its original encoding. -/
theorem returns_singleton_iff : Returns A m [r] ↔ Step A m r m := by
  rw [returns_iff, stores_cons]
  refine ⟨?_, fun s ↦ ⟨m, s, stores_nil.mpr ⟨s.fits, le_rfl⟩⟩⟩
  rintro ⟨t, hs, ht⟩
  obtain ⟨_, hy, hp, hr⟩ := step_iff_profile.mp hs
  exact step_iff_profile.mpr ⟨hs.fits, hy, hp,
    hr.trans (Nat.mul_le_mul_right _ (stores_nil.mp ht).2)⟩

/-- Sharp budget criterion. For each candidate gauge m, the two lower
bounds on the budget come from the physical dimensions and the ratio
of the minimum noisy gauge to m. -/
theorem threshold (hg : 0 < g) (hb : g ≤ b) :
    (∀ n, Stores A g (List.replicate n r) b) ↔
      Fintype.card r.Y ≤ Fintype.card X * r.budget ∧
        ∃ m, g ≤ m ∧ m ≤ b ∧ 0 < profile A r.noise m ∧
          profile A r.noise m ⌈/⌉ m ≤ r.budget := by
  simp only [← periods_singleton, all_periods_iff hg hb, returns_singleton_iff, step_iff_profile]
  constructor
  · rintro ⟨m, hm, hmb, hf, hy, hp, hr⟩
    exact ⟨hy, m, hm, hmb, hp, (ceilDiv_le_iff_le_mul hf.1).mpr hr⟩
  · rintro ⟨hy, m, hm, hmb, hp, hk⟩
    obtain ⟨hpos, _, _, hw, _⟩ := imageSize_of_pos hp
    exact ⟨m, hm, hmb, fits_of_embedding hpos hw, hy, hp,
      (ceilDiv_le_iff_le_mul hpos).mp hk⟩

/-- Exact storage with a free final decoder and no terminal support bound. -/
def Protects (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (p : List (Round X)) : Prop :=
  0 < g ∧ ∃ (W : Matrix X (A × Fin g) ℂ) (R : KrausFamily X X),
    Wᴴ * W = 1 ∧ Run p R ∧ Correctable R W

theorem protects_iff :
    Protects A g p ↔ Stores A g p (Fintype.card X / Fintype.card A) := by
  constructor
  · rintro ⟨hg, W, R, hw, run, hc⟩
    let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    obtain ⟨m, _, _, he, _⟩ := hc.minimum hw run.tp
    refine ⟨hg, W, R, hw, run, hc, ?_⟩
    rw [he]
    apply Nat.mul_le_mul_left
    rw [Nat.le_div_iff_mul_le Fintype.card_pos, Nat.mul_comm, ← he]
    exact outputRank_le _ _
  · rintro ⟨hg, W, R, hw, run, hc, _⟩
    exact ⟨hg, W, R, hw, run, hc⟩

omit [DecidableEq X] [DecidableEq A] in
theorem Fits.le_capacity (h : Fits A X g) : g ≤ Fintype.card X / Fintype.card A :=
  (Nat.le_div_iff_mul_le Fintype.card_pos).mpr ((Nat.mul_comm _ _).trans_le h.2)

/-- With no final support bound, this one finite horizon decides whether
exact storage of A is possible for every number of periods. -/
theorem protects_finite_test (hg : Fits A X g) :
    Protects A g (periods p (Fintype.card X / Fintype.card A + 1 - g)) ↔
    ∀ n, Protects A g (periods p n) := by
  simp only [protects_iff]
  have h := hg.le_capacity
  rw [all_periods_iff hg.1 h, finite_test hg.1 h (by omega)]

/-- The indefinite storage criterion for a single repeated channel. -/
theorem protects_threshold (hg : Fits A X g) :
    (∀ n, Protects A g (List.replicate n r)) ↔
      Fintype.card r.Y ≤ Fintype.card X * r.budget ∧
        ∃ m, g ≤ m ∧ 0 < profile A r.noise m ∧
          profile A r.noise m ⌈/⌉ m ≤ r.budget := by
  simp only [protects_iff, threshold hg.1 hg.le_capacity]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, hgm, _, hp, hk⟩
    exact ⟨m, hgm, hp, hk⟩
  · rintro ⟨m, hgm, hp, hk⟩
    obtain ⟨hm, _, _, hw, _⟩ := imageSize_of_pos hp
    exact ⟨m, hgm, (fits_of_embedding hm hw).le_capacity, hp, hk⟩

end Reliability.ExactMemory
