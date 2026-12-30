/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.GaugeChannel

/-!
# Unitary recovery and the dimension of the output gauge

Kribs and Spekkens, *Quantum Error Correcting Subsystems are Unitarily
Recoverable Subsystems* (arXiv:quant-ph/0608045), Theorem 1 and equation (8).

The logical factor comes first here. We specify the embedding V of the
desired output code in advance. If the code is correctable, a unitary on
the noisy output suffices precisely when the dimension of the specified
code is at least the rank of the corrupted code projector. Equality is
attainable. In particular the least gauge dimension is independent of the
choice of Kraus representation.
-/

open Matrix

namespace OperatorQEC

variable {X Y Z A G H : Type}

/-- An isometric embedding preserves the rank of every operator. -/
theorem rank_conjugate [Fintype Y] [DecidableEq Y] [Fintype Z]
    {U : Matrix Z Y ℂ} (hu : Uᴴ * U = 1) (M : Matrix Y Y ℂ) :
    (U * M * Uᴴ).rank = M.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have h : Uᴴ * (U * M * Uᴴ) * U = M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, hu, Matrix.mul_one,
      ← Matrix.mul_assoc, hu, Matrix.one_mul]
  calc
    M.rank = (Uᴴ * (U * M * Uᴴ) * U).rank := by rw [h]
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

variable [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype A] [Fintype G]
  {N : KrausFamily X Y} {W : Matrix X (A × G) ℂ}

theorem outputRank_isometry [Fintype Z] {U : Matrix Z Y ℂ} (hu : Uᴴ * U = 1) :
    outputRank W ((KrausFamily.single U).comp N) = outputRank W N := by
  rw [outputRank, KrausFamily.map_comp, KrausFamily.map_single, rank_conjugate hu]
  rfl

variable [DecidableEq G] [Fintype H]

/-- Equation (8) of Kribs and Spekkens, with a prescribed embedding of
the output subsystem and the logical factor written first. -/
def UnitaryRecovery (N : KrausFamily X Y) (W : Matrix X (A × G) ℂ)
    (V : Matrix Y (A × H) ℂ) : Prop :=
  ∃ U : Matrix Y Y ℂ, U.IsUnitaryBetween ∧ Transmits ((KrausFamily.single U).comp N) W V

variable [DecidableEq A] [Nonempty A] [Nonempty G] [DecidableEq H]
  {V : Matrix Y (A × H) ℂ}

theorem UnitaryRecovery.correctable (h : UnitaryRecovery N W V) (hv : Vᴴ * V = 1) :
    Correctable N W := by
  obtain ⟨U, hu, hr⟩ := h
  exact (hr.correctable hv).before (single_tp hu.1)

omit [DecidableEq A] [Nonempty A] [Nonempty G] [DecidableEq H] in
theorem UnitaryRecovery.outputRank_le (h : UnitaryRecovery N W V) :
    outputRank W N ≤ Fintype.card (A × H) := by
  obtain ⟨U, hu, hr⟩ := h
  exact (outputRank_isometry hu.1).symm.trans_le hr.outputRank_le

variable [DecidableEq X]

/-- Sharp form of Kribs and Spekkens, Theorem 1, for a prescribed output
code. In particular taking V = W characterizes *unitary correction*, where
the gauge must fit back in its original space. -/
theorem unitaryRecovery_iff (hw : Wᴴ * W = 1) (hn : N.IsTP) (hv : Vᴴ * V = 1) :
    UnitaryRecovery N W V ↔ Correctable N W ∧ outputRank W N ≤ Fintype.card (A × H) := by
  refine ⟨fun h ↦ ⟨h.correctable hv, h.outputRank_le⟩, ?_⟩
  rintro ⟨hc, hr⟩
  obtain ⟨U, hu, he⟩ := ((correctable_iff_oqec hw hn).mp hc).fit hv le_rfl hr
  refine ⟨U, IsIsometry.isUnitaryBetween_of_card_eq _ hu rfl,
    transmits_of_kraus hw hv ((single_tp hu).comp hn) ?_⟩
  rintro ⟨_, i⟩
  simpa only [KrausFamily.comp_op, KrausFamily.single_op, Matrix.mul_assoc] using he i

/-- Attainment of the minimum. The new subsystem occupies exactly as
many dimensions as the support of the noisy code. -/
theorem Correctable.minimum (h : Correctable N W) (hw : Wᴴ * W = 1) (hn : N.IsTP) :
    ∃ (m : ℕ) (e : A × Fin m ↪ Y), 0 < m ∧
      outputRank W N = Fintype.card A * m ∧ UnitaryRecovery N W (basisInclusion e) := by
  obtain ⟨m, hm⟩ := ((correctable_iff_oqec hw hn).mp h).dvd_outputRank
  have he : Fintype.card (A × Fin m) = outputRank W N := by
    rw [Fintype.card_prod, Fintype.card_fin, hm]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (he.trans_le (outputRank_le W N))
  have hr := (unitaryRecovery_iff hw hn (V := basisInclusion e)
    (basisInclusion_isIsometry e)).mpr ⟨h, he.ge⟩
  refine ⟨m, e, ?_, hm, hr⟩
  obtain ⟨_, _, F, hf, _⟩ := hr
  obtain ⟨i⟩ := hf.nonempty_target
  exact Nat.zero_lt_of_lt i.isLt

/-- Kribs and Spekkens, Theorem 1. A subsystem is correctable if and
only if it can be recovered by a unitary, allowing a different gauge.
The input and output spaces of the noise may even have different sizes. -/
theorem correctable_iff_unitaryRecovery (hw : Wᴴ * W = 1) (hn : N.IsTP) :
    Correctable N W ↔ ∃ (m : ℕ) (e : A × Fin m ↪ Y),
      0 < m ∧ UnitaryRecovery N W (basisInclusion e) := by
  constructor
  · intro h
    obtain ⟨m, e, hm, _, he⟩ := h.minimum hw hn
    exact ⟨m, e, hm, he⟩
  · rintro ⟨m, e, _, he⟩
    exact he.correctable (basisInclusion_isIsometry e)

end OperatorQEC
