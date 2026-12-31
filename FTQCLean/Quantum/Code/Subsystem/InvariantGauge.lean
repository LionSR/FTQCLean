/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.UnitaryCriterion

/-!
# When the identity belongs to the Kraus span

Suppose a channel has the identity in the linear span of its Kraus
operators. If a unitary correction returns the protected system to
the same code, then the code was already noiseless. Indeed the
correcting unitary must itself preserve the code and act there on the
gauge alone, by applying the correction equation to the identity.
No unitality hypothesis is needed.
-/

open Matrix
open scoped Kronecker

namespace OperatorQEC

variable {X Y A G H : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype G]
  {N : KrausFamily X X} {W : Matrix X (A × G) ℂ}

/-- Acting on the gauge alone, in the specified coordinates. -/
def GaugeAction (W : Matrix X (A × G) ℂ) (E : Matrix X X ℂ) : Prop :=
  ∃ B : Matrix G G ℂ, E * W = W * ((1 : Matrix A A ℂ) ⊗ₖ B)

theorem GaugeAction.mul {E F : Matrix X X ℂ} (h : GaugeAction W E) (k : GaugeAction W F) :
    GaugeAction W (E * F) := by
  obtain ⟨B, hb⟩ := h
  obtain ⟨C, hc⟩ := k
  exact ⟨B * C, by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc,
    ← mul_kronecker_mul, one_mul]⟩

omit [Fintype G] in
/-- The factorization on Kraus operators extends by linearity. -/
theorem factor_span [Fintype Y] [Fintype H] {M : KrausFamily X Y}
    {U : Matrix Y Y ℂ} {V : Matrix Y (A × H) ℂ}
    (h : ∀ i, ∃ B : Matrix H G ℂ, U * (M.op i * W) = V * ((1 : Matrix A A ℂ) ⊗ₖ B))
    {E : Matrix Y X ℂ} (he : E ∈ Submodule.span ℂ (Set.range M.op)) :
    ∃ B : Matrix H G ℂ, U * (E * W) = V * ((1 : Matrix A A ℂ) ⊗ₖ B) := by
  induction he using Submodule.span_induction with
  | mem E he =>
    obtain ⟨i, rfl⟩ := he
    exact h i
  | zero => exact ⟨0, by simp⟩
  | add E F _ _ hE hF =>
    obtain ⟨B, hb⟩ := hE
    obtain ⟨C, hc⟩ := hF
    exact ⟨B + C, by rw [Matrix.add_mul, Matrix.mul_add, hb, hc, kronecker_add, Matrix.mul_add]⟩
  | smul c E _ hE =>
    obtain ⟨B, hb⟩ := hE
    exact ⟨c • B, by rw [Matrix.smul_mul, Matrix.mul_smul, hb, kronecker_smul, Matrix.mul_smul]⟩

variable [DecidableEq G] [DecidableEq X]

theorem GaugeAction.adjoint {U : Matrix X X ℂ} (h : GaugeAction W U)
    (hw : Wᴴ * W = 1) (hu : Uᴴ * U = 1) : GaugeAction W Uᴴ := by
  obtain ⟨B, hb⟩ := h
  let T := (1 : Matrix A A ℂ) ⊗ₖ B
  have ht : Tᴴ * T = 1 := by
    have hi : (W * T)ᴴ * (W * T) = 1 := by
      rw [← hb]
      exact IsIsometry.mul U W hu hw
    rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul] at hi
  have hu' : T * Tᴴ = 1 := (IsIsometry.isUnitaryBetween_of_card_eq _ ht rfl).2
  have he : Uᴴ * (W * T) = W := by rw [← hb, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  refine ⟨Bᴴ, ?_⟩
  calc
    _ = Uᴴ * (W * T) * Tᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hu', Matrix.mul_one]
    _ = _ := by rw [he]; simp only [T, conjTranspose_kronecker, conjTranspose_one]

/-- A rank-one coordinate projection acting only on the gauge must
vanish on a code with more than one protected dimension. -/
theorem GaugeAction.single_zero [Nontrivial A] {x : X} (h : GaugeAction W (single x x 1))
    (hw : Wᴴ * W = 1) (p : A × G) : W x p = 0 := by
  obtain ⟨B, he⟩ := h
  have ht : Wᴴ * (single x x (1 : ℂ) * W) = (1 : Matrix A A ℂ) ⊗ₖ B := by
    rw [he, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  obtain ⟨a, g⟩ := p
  obtain ⟨b, hb⟩ := exists_ne a
  have hj (i j : A) :
      star (W x (i, g)) * W x (j, g) = (if i = j then B g g else 0) := by
    have hh := congrArg (fun M : Matrix (A × G) (A × G) ℂ ↦ M (i, g) (j, g)) ht
    rw [Matrix.mul_apply, Finset.sum_eq_single x] at hh
    · simpa [single_mul_apply_same, Matrix.one_apply] using hh
    · intro y _ hy
      rw [single_mul_apply_of_ne _ _ _ _ _ hy, mul_zero]
    · simp
  have ha := hj a a
  have hb' := hj b b
  have hab := hj b a
  rw [ite_eq_left rfl] at ha hb'
  rw [ite_eq_right hb, mul_eq_zero, star_eq_zero] at hab
  rcases hab with he' | he'
  · rw [he', star_zero, zero_mul] at hb'
    rw [← hb', mul_eq_zero, star_eq_zero] at ha
    exact ha.elim id id
  · exact he'

variable [Nonempty G] [Nonempty A]

/-- Every element of the error span acts on the gauge alone if the
channel is correctable without increasing the gauge dimension and the
identity is in the span. -/
theorem Correctable.gaugeAction (hc : Correctable N W) (hw : Wᴴ * W = 1) (hn : N.IsTP)
    (hr : outputRank W N ≤ Fintype.card (A × G))
    (hid : (1 : Matrix X X ℂ) ∈ Submodule.span ℂ (Set.range N.op))
    {E : Matrix X X ℂ} (he : E ∈ Submodule.span ℂ (Set.range N.op)) : GaugeAction W E := by
  obtain ⟨U, hu, hf⟩ := ((correctable_iff_oqec hw hn).mp hc).fit hw le_rfl hr
  have hg : GaugeAction W U := by
    simpa only [GaugeAction, Matrix.one_mul] using factor_span hf hid
  have ha : GaugeAction W (U * E) := by
    simpa only [GaugeAction, Matrix.mul_assoc] using factor_span hf he
  have h := (hg.adjoint hw hu).mul ha
  rwa [← Matrix.mul_assoc, hu, Matrix.one_mul] at h

/-- Under the identity hypothesis unitary correction to the same code
is equivalent to noiseless transmission in those coordinates. -/
theorem unitaryRecovery_iff_transmits (hw : Wᴴ * W = 1) (hn : N.IsTP)
    (hid : (1 : Matrix X X ℂ) ∈ Submodule.span ℂ (Set.range N.op)) :
    UnitaryRecovery N W W ↔ Transmits N W W := by
  rw [unitaryRecovery_iff hw hn hw]
  refine ⟨?_, fun ht ↦ ⟨ht.correctable hw, ht.outputRank_le⟩⟩
  rintro ⟨hc, hr⟩
  exact transmits_of_kraus hw hw hn fun i ↦
    hc.gaugeAction hw hn hr hid (Submodule.subset_span ⟨i, rfl⟩)

end OperatorQEC
