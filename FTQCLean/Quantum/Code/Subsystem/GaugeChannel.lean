/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.CoherentInfo
import FTQCLean.Quantum.Code.Subsystem.GaugeRank
import FTQCLean.Quantum.Channel.Operations

/-!
# Exact transmission to a specified subsystem

We put the protected factor first. For an input encoding W and an output
encoding V, `Transmits N W V` says that N acts, in these coordinates, as
the identity on the first factor and a channel on the gauge. Both encoders
are taken to be isometries in the theorems below. The matrix equality
holds on all operators, including correlations between the two factors.
-/

open Matrix
open scoped Kronecker

namespace OperatorQEC

variable {X Y Z A G H : Type}

/-- An ordinary decoder need only return the protected factor. -/
def Correctable [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype A] [Fintype G]
    (N : KrausFamily X Y) (W : Matrix X (A × G) ℂ) : Prop :=
  ∃ D : KrausFamily Y A, D.IsTP ∧
    ∀ ρ : Matrix (A × G) (A × G) ℂ, D.map (N.map (W * ρ * Wᴴ)) = traceGauge ρ

/-- Exact transmission of the logical state, allowing an arbitrary channel
on the gauge and requiring the output to be in the specified code. -/
def Transmits [Fintype X] [Fintype A] [Fintype G] [DecidableEq G] [Fintype H]
    (N : KrausFamily X Y) (W : Matrix X (A × G) ℂ) (V : Matrix Y (A × H) ℂ) : Prop :=
  ∃ F : KrausFamily G H, F.IsTP ∧ ∀ ρ : Matrix (A × G) (A × G) ℂ,
    N.map (W * ρ * Wᴴ) = V * idTensorMap F.map ρ * Vᴴ

/-- An isometry as a channel with one Kraus operator. -/
theorem single_tp [Fintype Y] [DecidableEq X] {U : Matrix Y X ℂ} (h : Uᴴ * U = 1) :
    (KrausFamily.single U).IsTP := by
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]

theorem tensor_gauge [Fintype A] [DecidableEq A] [Fintype G]
    (F : KrausFamily G H) (ρ : Matrix (A × G) (A × G) ℂ) :
    idTensorMap F.map ρ =
      ∑ i, ((1 : Matrix A A ℂ) ⊗ₖ F.op i) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ F.op i)ᴴ := by
  classical
  ext ⟨a, h⟩ ⟨b, k⟩
  rw [idTensorMap_apply, KrausFamily.map_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    apply_ite (starRingEnd ℂ), Matrix.one_apply, bipartiteBlock_apply, Finset.sum_ite_irrel]

variable [Fintype X] [Fintype A] [Fintype G] [DecidableEq G] [Fintype H]
  {N : KrausFamily X Y} {W : Matrix X (A × G) ℂ} {V : Matrix Y (A × H) ℂ}

theorem Transmits.outputRank_le [Finite Y] (h : Transmits N W V) :
    outputRank W N ≤ Fintype.card (A × H) := by
  classical
  obtain ⟨F, _, hF⟩ := h
  have he := hF 1
  rw [Matrix.mul_one] at he
  rw [outputRank, he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans V.rank_le_card_width)

variable [Fintype Y] [DecidableEq Y] [Nonempty A] [Nonempty G]

/-- Every isometric subsystem encoding has a decoder for the identity
channel, defined and trace preserving on the whole ambient space. -/
theorem decode_embedding [DecidableEq A] [DecidableEq H] [Nonempty H] (hv : Vᴴ * V = 1) :
    ∃ D : KrausFamily Y A, D.IsTP ∧
      ∀ ρ : Matrix (A × H) (A × H) ℂ, D.map (V * ρ * Vᴴ) = traceGauge ρ := by
  have ht := single_tp (U := (1 : Matrix Y Y ℂ)) (by simp)
  have hc : OQECCondition V (Set.range (KrausFamily.single (1 : Matrix Y Y ℂ)).op) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨1, by simp [hv]⟩
  obtain ⟨D, hD, h⟩ := (exists_recovery_iff_oqec hv ht).mpr hc
  exact ⟨D, hD, fun ρ ↦ by simpa [KrausFamily.map_single] using h ρ⟩

theorem Transmits.correctable (h : Transmits N W V) [DecidableEq A] [DecidableEq H]
    (hv : Vᴴ * V = 1) : Correctable N W := by
  obtain ⟨F, hf, he⟩ := h
  have := hf.nonempty_target
  obtain ⟨D, hd, hD⟩ := decode_embedding hv
  refine ⟨D, hd, fun ρ ↦ ?_⟩
  rw [he, hD]
  exact partialTraceRight_idTensorMap (KrausFamily.trace_map hf) ρ

variable [DecidableEq A] [DecidableEq X]

theorem correctable_iff_oqec (hw : Wᴴ * W = 1) (hn : N.IsTP) :
    Correctable N W ↔ OQECCondition W (Set.range N.op) :=
  exists_recovery_iff_oqec hw hn

omit [DecidableEq G] [Nonempty G] [DecidableEq A] [Nonempty A] [DecidableEq X] in
theorem Correctable.before [Fintype Z] [DecidableEq Z] {D : KrausFamily Y Z}
    (h : Correctable (D.comp N) W) (hd : D.IsTP) : Correctable N W := by
  obtain ⟨R, hr, hR⟩ := h
  refine ⟨R.comp D, hr.comp hd, fun ρ ↦ ?_⟩
  rw [KrausFamily.map_comp, ← KrausFamily.map_comp D N]
  exact hR ρ

omit [DecidableEq Y] [Nonempty G] in
/-- If every Kraus operator acts only on the gauge in the specified
coordinates, those gauge operators form a trace-preserving family. -/
theorem transmits_of_kraus [DecidableEq H] (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hn : N.IsTP) (h : ∀ i, ∃ B : Matrix H G ℂ, N.op i * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B)) :
    Transmits N W V := by
  choose B hB using h
  let F : KrausFamily G H := ⟨N.Index, B⟩
  have ht : ∑ i, (N.op i * W)ᴴ * (N.op i * W) = 1 := by
    have hh := congrArg (fun L : Matrix X X ℂ ↦ Wᴴ * L * W)
      (KrausFamily.isTP_iff_effect_eq_one.mp hn)
    simpa only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one,
      hw, conjTranspose_mul, Matrix.mul_assoc] using hh
  have hg (i : N.Index) : (N.op i * W)ᴴ * (N.op i * W) =
      (1 : Matrix A A ℂ) ⊗ₖ ((B i)ᴴ * B i) := by
    rw [hB, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv,
      Matrix.one_mul, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul]
  refine ⟨F, ?_, fun ρ ↦ ?_⟩
  · let a := Classical.arbitrary A
    change ∑ i, (B i)ᴴ * B i = 1
    ext g k
    have hh := congrArg (fun M : Matrix (A × G) (A × G) ℂ ↦ M (a, g) (a, k)) ht
    simpa only [Matrix.sum_apply, hg, kronecker_apply, one_apply_eq,
      one_mul, Matrix.one_apply, Prod.mk.injEq, true_and] using hh
  · rw [KrausFamily.map_apply, tensor_gauge, Matrix.mul_sum, Matrix.sum_mul]
    change _ = ∑ i, V * (((1 : Matrix A A ℂ) ⊗ₖ B i) * ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ B i)ᴴ) * Vᴴ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      _ = (N.op i * W) * ρ * (N.op i * W)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hB]; simp only [conjTranspose_mul, Matrix.mul_assoc]

end OperatorQEC
