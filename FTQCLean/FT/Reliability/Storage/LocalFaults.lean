/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.FreshQubits
import FTQCLean.Quantum.Code.Subsystem.BallVolume
import FTQCLean.Quantum.Code.Subsystem.GaugeBall
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Exact storage against errors on unknown sites

One round allows the linear span of all operators on at most t qubits.
We use a test channel with exactly this Kraus span. The distribution
only serves to put every local error in the span. The controller acts
on the entire register, with Kraus budget one, so only a unitary is
allowed. There is no fresh supply.

For an input gauge containing as many states as a ball of radius r,
the final gauge needs at least a ball whose radius is r plus the sum of
the fault budgets. A nontrivial logical system therefore requires the
latter radius to be strictly below half the register width.
-/

open Matrix OperatorQEC

noncomputable section

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Pauli errors with at most t nonidentity sites. -/
abbrev Allowed (t : ℕ) := {P : Pauli ι // P.weight ≤ t}

instance (t : ℕ) : Nonempty (Allowed ι t) := ⟨⟨1, by simp⟩⟩

private def mass (t : ℕ) : ℝ := (Fintype.card (Allowed ι t) : ℝ)⁻¹

private theorem mass_pos (t : ℕ) : 0 < mass ι t := by unfold mass; positivity

/-- Uniform test channel including every allowed Pauli. -/
def test (t : ℕ) : KrausFamily (Word ι) (Word ι) :=
  KrausFamily.mixture (fun _ : Allowed ι t ↦ mass ι t) fun i ↦ i.val.toMatrix

theorem tp (t : ℕ) : (test ι t).IsTP := by
  apply KrausFamily.isTP_mixture (fun _ ↦ (mass_pos ι t).le)
  · simp [mass, Fintype.card_ne_zero]
  · exact fun i ↦ (Pauli.toMatrix_mem_unitaryGroup i.val).1

theorem test_mem (t : ℕ) (i : (test ι t).Index) :
    (test ι t).op i ∈ siteErrors (fun _ : ι ↦ F2) t := by
  change (↑(Real.sqrt (mass ι t)) : ℂ) • (show Allowed ι t from i).val.toMatrix ∈ _
  exact Submodule.smul_mem _ _ (Pauli.toMatrix_mem_siteErrors i.property)

/-- The Kraus span, including all coherent linear combinations. -/
theorem span_test (t : ℕ) :
    Submodule.span ℂ (Set.range (test ι t).op) = siteErrors (fun _ : ι ↦ F2) t := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact test_mem ι t i
  rw [← Pauli.span_toMatrix_weight_le, Submodule.span_le]
  rintro _ ⟨P, hp, rfl⟩
  let c : ℂ := ↑(Real.sqrt (mass ι t))
  have hc : c ≠ 0 := by
    unfold c
    exact_mod_cast (Real.sqrt_pos.mpr (mass_pos ι t)).ne'
  have hm : c • P.toMatrix ∈ Submodule.span ℂ (Set.range (test ι t).op) :=
    Submodule.subset_span ⟨(⟨P, hp⟩ : Allowed ι t), rfl⟩
  change P.toMatrix ∈ Submodule.span ℂ (Set.range (test ι t).op)
  simpa only [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hm

/-- Noise followed by a unitary on the register. -/
def round (t : ℕ) : Round (Word ι) := fresh (tp ι t) 0

variable {ι} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {g b t r : ℕ}
  {ts : List ℕ}

/-- A single unitary cannot reduce the required ball volume. -/
theorem step_ball (h : Step A g (round ι t) b)
    (hr : hammingBallCard 2 (Fintype.card ι) r ≤ g) :
    hammingBallCard 2 (Fintype.card ι) (r + t) ≤ b := by
  obtain ⟨hg, _, _, W, hw, hc, hk⟩ := h
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have he := rank_ball hw (tp ι t) hc (span_test ι t).ge (r := r) (by simpa using hr)
  change outputRank W (test ι t) ≤ Fintype.card A * b * 1 at hk
  rw [Nat.mul_one] at hk
  exact Nat.le_of_mul_le_mul_left (he.trans hk) Fintype.card_pos

/-- The fault budgets add even with different unitaries between rounds. -/
theorem stores_ball (h : Stores A g (ts.map (round ι)) b)
    (hr : hammingBallCard 2 (Fintype.card ι) r ≤ g) :
    hammingBallCard 2 (Fintype.card ι) (r + ts.sum) ≤ b := by
  induction ts generalizing r g with
  | nil => exact hr.trans (stores_nil.mp h).2
  | cons t ts ih =>
    obtain ⟨m, hs, ht⟩ := stores_cons.mp h
    rw [List.sum_cons, ← Nat.add_assoc]
    exact ih ht (step_ball hs hr)

/-- A finite space bound with no constraint on the final decoder. -/
theorem volume_bound (h : Protects A g (ts.map (round ι)))
    (hr : hammingBallCard 2 (Fintype.card ι) r ≤ g) :
    Fintype.card A * hammingBallCard 2 (Fintype.card ι) (r + ts.sum) ≤
      2 ^ Fintype.card ι := by
  have hle := stores_ball (protects_iff.mp h) hr
  rw [Nat.le_div_iff_mul_le Fintype.card_pos, Nat.mul_comm] at hle
  simpa [Word, Fintype.card_fun, ZMod.card] using hle

/-- Exact storage of a nontrivial quantum system without any supply
requires fewer than half as many faults as there are qubits. -/
theorem lifetime [Nontrivial A] (h : Protects A g (ts.map (round ι))) :
    2 * ts.sum < Fintype.card ι := by
  have he := volume_bound (r := 0) h (by rw [hammingBallCard_zero]; exact h.1)
  rw [Nat.zero_add] at he
  by_contra! hle
  exact (not_le_of_gt (half_lt hle))
    ((Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card A from Fintype.one_lt_card)).trans he)

end Reliability.ExactMemory.LocalFaults

end
