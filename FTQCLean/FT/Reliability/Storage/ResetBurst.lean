/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.BurstProfile
import FTQCLean.FT.Reliability.Storage.CleanBlocks
import FTQCLean.FT.Reliability.Storage.ControlledHistories
import FTQCLean.FT.Reliability.Storage.LastSupply
import FTQCLean.Quantum.Code.Subsystem.CleanDistance

/-!
# Repeated protection with one fresh qubit per burst

Allow t faults on unknown sites between successive supplies. A code
of distance 2t+1 with one clean auxiliary qubit gives a repeatable
protocol with one qubit supplied each time. This is the least possible
constant integer supply, even if the register is initially pure apart
from the logical qubit.

In the opposite direction the code used by the controller need not
occupy half the register. A relative growth bound still forces at least
(2t+1)(2t)² physical sites if a single fresh qubit suffices.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  {t g u k : ℕ}

/-- The supply is needed only at the end of the group of rounds.
All sites may be faulty throughout, including the clean auxiliary. -/
theorem clean_return (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    {ts : List ℕ} (ht : ts.sum + u ≤ t) (hk : 0 < k) :
    Returns F2 (Fintype.card (Majority.Rest ι))
      (ts.map (round ι) ++ [fresh (tp ι u) k]) := by
  obtain ⟨W, V, hw, hv, hh⟩ := clean_carries hc hι
  rw [returns_last]
  change Stores _ _ (ts.map (round ι) ++ [round ι u]) _
  rw [← List.map_singleton, ← List.map_append]
  refine hh.stores hw hv (by simpa using ht) Fintype.card_pos le_rfl ?_
  rw [Fintype.card_prod, Nat.mul_comm, show Fintype.card F2 = 2 from ZMod.card _]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)

/-- The class of bursts for which an arbitrarily large number of
repetitions can be protected with constant supply k. -/
theorem repeated_iff [Nonempty A] (hf : Fits A (Word ι) g) :
    (∀ n, Defends A g (List.replicate n (fresh (tp ι t) k))) ↔
      ∃ m, g ≤ m ∧ Returns A m [fresh (tp ι t) k] := by
  simp only [defends_iff, protects_threshold hf, fresh, returns_singleton_iff]
  constructor
  · rintro ⟨_, m, hm, hp, hk⟩
    exact ⟨m, hm, fresh_step_iff.mpr ⟨(imageSize_of_pos hp).fits, hp,
      (ceilDiv_le_iff_le_mul (imageSize_of_pos hp).1).mp hk⟩⟩
  rintro ⟨m, hm, hs⟩
  obtain ⟨hf', hp, hk⟩ := fresh_step_iff.mp hs
  exact ⟨Nat.le_mul_of_pos_right _ (by positivity), m, hm, hp,
    (ceilDiv_le_iff_le_mul hf'.1).mpr hk⟩

/-- No fixed width permits indefinite storage with no supply, even
with the encoder and controls chosen anew at each time horizon. -/
theorem no_supply [Nontrivial A] (ht : 0 < t) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ¬ ∀ n, Defends A g (List.replicate n (fresh (tp ι t) 0)) := by
  intro h
  let n := Fintype.card ι
  have hh : Protects A g ((List.replicate n t).map (round ι)) := by
    rw [List.map_replicate]
    exact defends_iff.mp (h n)
  have he : 2 * (n * t) < n := by simpa [List.sum_replicate] using lifetime hh
  have := Nat.le_mul_of_pos_right n ht
  omega

/-- For every positive burst size admitting the one-clean-qubit code,
the least constant integer supply is exactly one. This includes every
input gauge up to the one used by the code. -/
theorem clean_supply_iff (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    (ht : 0 < t) (hg : 0 < g) (hi : g ≤ Fintype.card (Majority.Rest ι)) :
    (∀ n, Defends F2 g (List.replicate n (fresh (tp ι t) k))) ↔ 0 < k := by
  constructor
  · intro h
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle] at h
    exact no_supply ht ι h
  intro hk
  have hr : Returns F2 (Fintype.card (Majority.Rest ι)) [fresh (tp ι t) k] :=
    clean_return (ts := []) hc hι (by simp) hk
  have hf := (returns_iff.mp hr).fits
  exact (repeated_iff ⟨hg, (Nat.mul_le_mul_left _ hi).trans hf.2⟩).mpr ⟨_, hi, hr⟩

variable [Nontrivial A]

/-- Every single-qubit supply must pay the cubic width cost, whatever
the occupied fraction or the form of the recovery. -/
theorem return_width (h : Returns A g [fresh (tp ι t) 1]) (ht : 0 < t) :
    (2 * t + 1) * (2 * t) ^ 2 ≤ Fintype.card ι := by
  have hs := returns_singleton_iff.mp h
  obtain ⟨hg, _, _, W, hw, hc, _⟩ := returns_singleton_iff.mp h
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨_, _, _, hv, _, he⟩ := carries_image hw (tp ι t) hc (span_test ι t).ge
  have hn := (he.distance hw hv).lt_width (by omega)
  have hh := step_chebyshev hs le_rfl hn
  rw [pow_one, mul_comm (g : ℝ)] at hh
  have hu := (mul_le_mul_iff_left₀ (show (0 : ℝ) < g by exact_mod_cast hg)).mp hh
  have ha : (((2 * t + 1 : ℕ) : ℝ) - 1) * Window.angle (Fintype.card ι) (2 * t + 1) / 2 =
      (t : ℝ) * Window.angle (Fintype.card ι) (2 * t + 1) := by push_cast; ring
  simpa only [Nat.add_sub_cancel] using Window.cubic (by omega) hn (by rwa [ha])

/-- The same obstruction applies even without asking for the same
encoder or a return to a prescribed code at successive steps. -/
theorem repeated_width (h : ∀ n, Defends A g (List.replicate n (fresh (tp ι t) 1)))
    (ht : 0 < t) : (2 * t + 1) * (2 * t) ^ 2 ≤ Fintype.card ι := by
  have hf := (protects_iff.mp (defends_iff.mp (h 0))).fits
  obtain ⟨_, _, hr⟩ := (repeated_iff hf).mp h
  exact return_width hr ht

end Reliability.ExactMemory.LocalFaults
