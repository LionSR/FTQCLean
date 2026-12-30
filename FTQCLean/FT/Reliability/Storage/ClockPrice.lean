/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.MeanSupply
import FTQCLean.FT.Reliability.Storage.UniversalClock

/-!
# The smallest positive price of exact storage

Write B for the largest gauge dimension and d = ⌊B/2⌋. In the absence
of a unitary return the gauge dimension itself gives a lower bound of
one fresh qubit per d rounds. A run of d consecutive gauges with
profile e(x) = x + 1, starting at a gauge at least d, attains the bound.
In particular the bound is sharp for every B ≥ 2.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {hn : N.IsTP} {a d n g b : ℕ} {ks : List ℕ}

/-- An interval on which the profile increases the gauge by one. -/
def UnitGrowth (A : Type) [Fintype A] [DecidableEq A]
    (N : KrausFamily X X) (a d : ℕ) : Prop :=
  ∀ x, a ≤ x → x < a + d → profile A N x = x + 1

/-- A period of d positive-time steps with just one fresh qubit at the end. -/
def pulse (d : ℕ) : List ℕ := List.replicate (d - 1) 0 ++ [1]

theorem length_pulse (hd : 0 < d) : (pulse d).length = d := by
  simp [pulse, Nat.sub_add_cancel hd]

@[simp] theorem sum_pulse (d : ℕ) : (pulse d).sum = 1 := by simp [pulse]

theorem pulse_initial (d t : ℕ) : d * ((pulse d).take t).sum ≤ t := by
  by_cases h : t < d
  · rw [pulse, List.take_append_of_le_length (by simp; omega)]
    simp
  by_cases hd : d = 0
  · simp [hd]
  rw [List.take_of_length_le (by rw [length_pulse (by omega)]; omega), sum_pulse, Nat.mul_one]
  omega

variable [Nonempty A]

/-- Every stored path pays for its net growth in addition to the rounds
of noise. This includes arbitrary terminal support constraints. -/
theorem Stores.growth_bound (h : ∀ m, ¬ Returns A m [fresh hn 0])
    (s : Stores A g (ks.map (fresh hn)) b) :
    g + ks.length ≤ b + ks.sum * ((Fintype.card X / Fintype.card A) / 2) := by
  induction ks generalizing g with
  | nil => simpa using (stores_nil.mp s).2
  | cons k ks ih =>
    obtain ⟨m, hs, ht⟩ := stores_cons.mp s
    obtain ⟨_, hp, hr⟩ := fresh_step_iff.mp hs
    have hg := grows_of_no_return (h g) hp
    have he := MeasuredClock.saved_le (imageSize_of_pos hp).output_fits.le_capacity hr
    have hu := ih ht
    rw [List.length_cons, List.sum_cons, Nat.add_mul]
    omega

/-- With no unitary return, the potential is just the gauge dimension. -/
theorem growth_dual (h : ∀ m, ¬ Returns A m [fresh hn 0]) :
    RateDual 1 ((Fintype.card X / Fintype.card A) / 2) (fun i : Gauge A N ↦ i.val) := by
  intro i j
  have hs : Step A i.val (fresh hn (edge i j)) j.val :=
    fresh_step_iff_charge.mpr ⟨(imageSize_of_pos j.property).fits, i.property, le_rfl⟩
  have hu := MeasuredClock.saved_le (imageSize_of_pos i.property).output_fits.le_capacity
    (fresh_step_iff.mp hs).2.2
  have hg := grows_of_no_return (h i.val) i.property
  rw [Nat.mul_comm, Nat.add_comm _ j.val]
  exact (Nat.succ_le_of_lt hg).trans hu

/-- Achievability uses one fresh qubit after d steps of unit growth.
At that point the support fits in twice the original gauge dimension. -/
theorem UnitGrowth.returns (u : UnitGrowth A N a d) (hn : N.IsTP)
    (hd : 0 < d) (ha : d ≤ a) : Returns A a ((pulse d).map (fresh hn)) := by
  have hp : 0 < profile A N a := by rw [u a le_rfl (by omega)]; omega
  have hf := (imageSize_of_pos hp).fits
  have hz (x n : ℕ) (hx : a ≤ x) (he : x + n + 1 = a + d) :
      Stores A x ((List.replicate n 0 ++ [1]).map (fresh hn)) a := by
    induction n generalizing x with
    | zero =>
      have hr := u x hx (by omega)
      refine stores_cons.mpr ⟨a, fresh_step_iff.mpr ⟨hf, ?_, ?_⟩,
        stores_nil.mpr ⟨hf, le_rfl⟩⟩
      · omega
      · rw [pow_one]; omega
    | succ n ih =>
      have ht := ih (x + 1) (by omega) (by omega)
      rw [List.replicate_succ, List.cons_append, List.map_cons]
      refine stores_cons.mpr ⟨x + 1, fresh_step_iff.mpr ⟨ht.fits, ?_, ?_⟩, ht⟩
      · rw [u x hx (by omega)]; omega
      · rw [u x hx (by omega), pow_zero, Nat.mul_one]
  exact returns_iff.mpr (hz a (d - 1) le_rfl (by omega))

theorem UnitGrowth.optimal (u : UnitGrowth A N a d)
    (h : ∀ m, ¬ Returns A m [fresh hn 0]) (hd : 0 < d) (ha : d ≤ a)
    (hb : (Fintype.card X / Fintype.card A) / 2 = d) :
    OptimalPeriod A hn a (pulse d) := by
  refine ⟨by rwa [length_pulse hd], by rw [length_pulse hd]; omega, u.returns hn hd ha,
    fun t ↦ ?_, ?_⟩
  · rw [length_pulse hd, sum_pulse, Nat.one_mul]
    exact pulse_initial d t
  · rw [length_pulse hd, sum_pulse, ← hb]
    exact ⟨_, growth_dual h⟩

/-- The measured clock attains the minimum possible positive rate.
The period has exactly ⌊(d+1)/2⌋ steps. -/
theorem MeasuredClock.optimal (hd : 0 < d) :
    OptimalPeriod Bool (tp d) ((d + 1) / 2) (pulse ((d + 1) / 2)) := by
  have h : UnitGrowth Bool (noise d) ((d + 1) / 2) ((d + 1) / 2) :=
    fun x ha hb ↦ profile_eq_succ (by omega) (by omega)
  exact h.optimal (fun m s ↦ no_return d m (returns_singleton_iff.mp s))
    (by omega) le_rfl (by rw [capacity])

end Reliability.ExactMemory
