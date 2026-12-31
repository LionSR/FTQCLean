/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ControlThreshold
import FTQCLean.Quantum.Code.Subsystem.PureEnvironment
import Mathlib.Data.Nat.Log

/-!
# Exact control on a fixed register with fresh qubits

A control of cost k can adjoin k qubits in a pure state, apply a global
unitary and discard k qubits. By `KrausFamily.pureEnvironment_iff` it
suffices to count Kraus operators up to 2^k. Only the noisy register can
carry information between rounds.

We charge the least integer number of qubits for a transition. The
charge is defined for all pairs of positive, feasible input and output
gauge sizes, including pairs that require different codes.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {g h m b k : ℕ}

/-- A fixed-size noise step followed by a control with k clean qubits. -/
def fresh (hn : N.IsTP) (k : ℕ) : Round X :=
  ⟨X, N, hn, 2 ^ k⟩

omit [DecidableEq X] in
theorem ImageSize.fits {Y : Type} [Fintype Y] [DecidableEq Y] {M : KrausFamily X Y}
    (h : ImageSize A M g m) : Fits A X g := by
  obtain ⟨hg, _, _, hw, _⟩ := h
  exact fits_of_embedding hg hw

omit [DecidableEq X] in
theorem ImageSize.output_fits {Y : Type} [Fintype Y] [DecidableEq Y] {M : KrausFamily X Y}
    (h : ImageSize A M g m) : Fits A Y m := by
  obtain ⟨_, hm, W, _, _, he⟩ := h
  exact ⟨hm, he.ge.trans (outputRank_le W M)⟩

variable [Nonempty A] {hn : N.IsTP}

theorem fresh_step_iff :
    Step A g (fresh hn k) m ↔ Fits A X m ∧ 0 < profile A N g ∧
      profile A N g ≤ m * 2 ^ k := by
  rw [step_iff_profile]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦
    ⟨h.1, Nat.le_mul_of_pos_right _ (show 0 < 2 ^ k by positivity), h.2⟩⟩

variable (A) in
/-- Minimum number of fresh qubits on a transition, when the input is
correctable and the output fits. -/
noncomputable def charge (N : KrausFamily X X) (g m : ℕ) : ℕ :=
  Nat.clog 2 (profile A N g ⌈/⌉ m)

theorem fresh_step_iff_charge :
    Step A g (fresh hn k) m ↔ Fits A X m ∧ 0 < profile A N g ∧ charge A N g m ≤ k := by
  rw [fresh_step_iff, charge, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact and_congr_right fun hm ↦ and_congr_right fun _ ↦ (ceilDiv_le_iff_le_mul hm.1).symm

/-- The input gauges on which any storage step is possible are precisely
the positive values of the profile domain. -/
theorem exists_fresh_step_iff (hn : N.IsTP) (k : ℕ) :
    (∃ m, Step A g (fresh hn k) m) ↔ 0 < profile A N g := by
  refine ⟨fun ⟨_, s⟩ ↦ (fresh_step_iff.mp s).2.1, fun h ↦ ?_⟩
  exact ⟨_, fresh_step_iff.mpr ⟨(imageSize_of_pos h).output_fits, h,
    Nat.le_mul_of_pos_right _ (by positivity)⟩⟩

/-- A positive charge from g to itself means that even the least
possible noisy gauge is strictly larger than g. -/
theorem grows_of_no_return (h : ¬ Returns A g [fresh hn 0]) (hp : 0 < profile A N g) :
    g < profile A N g := by
  by_contra! hle
  exact h (returns_singleton_iff.mpr (fresh_step_iff.mpr
    ⟨(imageSize_of_pos hp).fits, hp, by simpa using hle⟩))

end Reliability.ExactMemory
