/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ClockLifetime
import FTQCLean.Quantum.Code.Subsystem.PureEnvironment

/-!
# The exact price of extending the lifetime of the clock

A control of cost r may use at most 2^r Kraus operators. In a register
of fixed size this is equivalent to adjoining r pure qubits, applying a
unitary and discarding r qubits by `KrausFamily.pureEnvironment_iff`.
Costs may be distributed in time at will. The final decoder is free.

With B clock positions and an initial gauge of dimension g < B,
the lifetime with total cost at most C is exactly

  B − g + C ⌊B/2⌋.

This holds against arbitrary controls in the model. The construction
uses one fresh qubit at a time, waiting until the clock fills up before
compressing it to ⌈B/2⌉ positions.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory.MeasuredClock

variable {d g m k n C : ℕ}

/-- The controller may discard k qubits after this round. -/
noncomputable def supplied (d k : ℕ) : Round (Space d) :=
  ⟨Space d, noise d, tp d, 2 ^ k⟩

theorem profile_eq_succ (hg : 0 < g) (h : g ≤ d) :
    profile Bool (noise d) g = g + 1 := by
  have he := (step hg h).advance_eq
  rw [advance_eq_succ hg h] at he
  change g + 1 = profile Bool (noise d) g ⌈/⌉ 1 at he
  simpa using he.symm

theorem fits_iff : Fits Bool (Space d) g ↔ 0 < g ∧ g ≤ d + 1 := by
  simp [Fits, Space, Time]

/-- At the last input size, even an unrestricted control would be
too late. The measurement has already destroyed the qubit. -/
theorem profile_pos_iff : 0 < profile Bool (noise d) g ↔ 0 < g ∧ g ≤ d := by
  constructor
  · intro hp
    obtain ⟨hg, _, W, hw, hc, _⟩ := imageSize_of_pos hp
    have hf := fits_of_embedding hg hw
    have hl := (fits_iff.mp hf).2
    refine ⟨hg, ?_⟩
    by_contra! h
    apply no_return d g
    refine ⟨hg, hf, (Nat.mul_one _).ge, W, hw, hc, ?_⟩
    have he : g = d + 1 := by omega
    exact (outputRank_le W (noise d)).trans (by
      change Fintype.card (Space d) ≤ Fintype.card Bool * g * 1
      simp [Space, Time, he])
  · rintro ⟨hg, h⟩
    rw [profile_eq_succ hg h]
    exact Nat.succ_pos g

theorem supplied_step_iff :
    Step Bool g (supplied d k) m ↔
      0 < g ∧ g ≤ d ∧ 0 < m ∧ m ≤ d + 1 ∧ g + 1 ≤ m * 2 ^ k := by
  rw [step_iff_profile, fits_iff]
  change ((0 < m ∧ m ≤ d + 1) ∧ Fintype.card (Space d) ≤ Fintype.card (Space d) * 2 ^ k ∧
    0 < profile Bool (noise d) g ∧ profile Bool (noise d) g ≤ m * 2 ^ k) ↔ _
  rw [profile_pos_iff]
  constructor
  · rintro ⟨⟨hm, hm'⟩, _, ⟨hg, h⟩, hr⟩
    rw [profile_eq_succ hg h] at hr
    exact ⟨hg, h, hm, hm', hr⟩
  · rintro ⟨hg, h, hm, hm', hr⟩
    exact ⟨⟨hm, hm'⟩, Nat.le_mul_of_pos_right _ (by positivity), ⟨hg, h⟩,
      (profile_eq_succ hg h).trans_le hr⟩

/-- Each bit of cost can remove at most half the positions, rounded
down. Charging several bits at once cannot improve the bound. -/
theorem saved_le {B e : ℕ} (hB : e ≤ B) (h : e ≤ m * 2 ^ k) :
    e ≤ m + k * (B / 2) := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', ← Nat.mul_assoc] at h
    have hl : e ≤ min (m * 2) B * 2 ^ k := by
      rcases le_total (m * 2) B with h' | h'
      · rwa [min_eq_left h']
      · rw [min_eq_right h']
        exact hB.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hu := ih hl
    rw [Nat.succ_mul]
    omega

theorem supply_bound {ks : List ℕ}
    (hs : Stores Bool g (ks.map (supplied d)) (d + 1)) :
    g + ks.length ≤ d + 1 + ks.sum * ((d + 1) / 2) := by
  induction ks generalizing g with
  | nil => simpa using (stores_nil.mp hs).2
  | cons k ks ih =>
    obtain ⟨m, hm, ht⟩ := stores_cons.mp hs
    obtain ⟨_, h, _, _, hr⟩ := supplied_step_iff.mp hm
    have hu := saved_le (B := d + 1) (Nat.succ_le_succ h) hr
    have hl := ih ht
    rw [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

/-- A schedule using one qubit whenever the final position would
otherwise be occupied, except that no supply is needed at the last
step itself. The one-qubit controls need only occur at those times. -/
theorem supply_attained (hg : 0 < g) (h : g ≤ d)
    (hu : g + n ≤ d + 1 + C * ((d + 1) / 2)) :
    ∃ ks : List ℕ, ks.length = n ∧ ks.sum ≤ C ∧ (∀ k ∈ ks, k ≤ 1) ∧
      Stores Bool g (ks.map (supplied d)) (d + 1) := by
  induction n generalizing g C with
  | zero =>
    exact ⟨[], rfl, Nat.zero_le _, by simp,
      stores_nil.mpr ⟨fits_iff.mpr ⟨hg, by omega⟩, by omega⟩⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨[0], rfl, by simp, by simp, stores_cons.mpr ⟨g + 1, ?_, ?_⟩⟩
      · exact supplied_step_iff.mpr ⟨hg, h, by omega, by omega, by simp⟩
      · exact stores_nil.mpr ⟨fits_iff.mpr ⟨by omega, by omega⟩, by omega⟩
    by_cases ht : g < d
    · obtain ⟨ks, he, hk, hs, hr⟩ := ih (g := g + 1) (C := C) (by omega) ht (by omega)
      refine ⟨0 :: ks, by simp [he], by simpa using hk, by simpa using hs,
        stores_cons.mpr ⟨g + 1, ?_, hr⟩⟩
      exact supplied_step_iff.mpr ⟨hg, h, by omega, by omega, by simp⟩
    cases C with
    | zero => rw [Nat.zero_mul] at hu; omega
    | succ C =>
      let m := d + 1 - (d + 1) / 2
      have hm : 0 < m := by unfold m; omega
      have hd : m ≤ d := by unfold m; omega
      rw [Nat.succ_mul] at hu
      obtain ⟨ks, he, hk, hs, hr⟩ := ih (C := C) hm hd (by unfold m; omega)
      refine ⟨1 :: ks, by simp [he], by simp only [List.sum_cons]; omega, by simpa using hs,
        stores_cons.mpr ⟨m, ?_, hr⟩⟩
      exact supplied_step_iff.mpr ⟨hg, h, hm, by omega, by rw [pow_one]; unfold m; omega⟩

/-- Exact supply versus lifetime, optimized over both the schedule
and all control channels with the prescribed bounds. -/
theorem supply_iff (hg : 0 < g) (h : g ≤ d) :
    (∃ ks : List ℕ, ks.length = n ∧ ks.sum ≤ C ∧
      Protects Bool g (ks.map (supplied d))) ↔
      g + n ≤ d + 1 + C * ((d + 1) / 2) := by
  constructor
  · rintro ⟨ks, rfl, hk, hs⟩
    rw [protects_iff, capacity] at hs
    exact (supply_bound hs).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  · intro hu
    obtain ⟨ks, he, hk, _, hs⟩ := supply_attained hg h hu
    exact ⟨ks, he, hk, by rwa [protects_iff, capacity]⟩

end Reliability.ExactMemory.MeasuredClock
