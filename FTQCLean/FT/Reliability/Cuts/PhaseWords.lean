/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.PhaseCut
import FTQCLean.Pauli.Matrix.Qubit

/-!
# Binary phase changes at a cut

The transcript t is fixed before factoring a branch, so the two factors
need not be independent channels. Summing over any list of distinct
phase errors costs at most the dimension crossing the cut, divided by
the dimension of the logical system. The binary signs are exactly those
of FTQCLean's Pauli Z matrices.
-/

open Matrix Capacity Finset
open scoped ComplexConjugate

namespace Reliability.PhaseCut

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The diagonal entry at x of the phase change specified by z. -/
def sign (z x : ι → F2) : ℂ :=
  Pauli.phaseChar (F2.toPhase (z ⬝ᵥ x))

theorem sign_eq (z x : ι → F2) : sign z x = (-1 : ℂ) ^ (z ⬝ᵥ x).val :=
  Pauli.phaseChar_toPhase _

variable [DecidableEq ι]

theorem sign_matrix (z x : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ z) x x = sign z x := by
  simp [Pauli.toMatrix_apply, sign_eq]

theorem orthogonal_sign : Orthogonal (sign (ι := ι)) := by
  intro x y
  have he (z : ι → F2) : conj (sign z x) * sign z y =
      GenPauli.dotChar (Pauli.phaseChar.compAddMonoidHom F2.toPhase) (x + y) z := by
    have hc : conj (sign z x) = sign z x := by simp [sign_eq]
    rw [hc, GenPauli.dotChar_apply, AddChar.compAddMonoidHom_apply, dotProduct_comm,
      dotProduct_add, map_add, AddChar.map_add_eq_mul]
    rfl
  have hxy : x + y = 0 ↔ x = y := by
    have hy : y + y = 0 := funext fun _ ↦ F2.add_self _
    rw [← hy, add_left_inj]
  simp_rw [he]
  rw [GenPauli.sum_dotChar Pauli.isPrimitive_phaseChar_toPhase, if_congr hxy rfl rfl,
    Fintype.card_fun, Nat.cast_pow]

variable {K T R : Type} [Fintype K] [DecidableEq K] [Fintype T] [Fintype R]

/-- A factorization for each fixed transcript and word on the crossing wires.
R is an auxiliary quantum system that may also pass through the cut. -/
def crossing (B : T → (ι → F2) → Matrix K R ℂ)
    (A : T → (ι → F2) → Matrix R K ℂ) (z : ι → F2) : KrausFamily K K :=
  channel sign (fun t x ↦ B t x * A t x) z

variable {B : T → (ι → F2) → Matrix K R ℂ} {A : T → (ι → F2) → Matrix R K ℂ}

/-- For each distinct binary error word count its entire entanglement fidelity. -/
theorem list_bound (htp : ∀ z, (crossing B A z).IsTP) (S : Finset (ι → F2)) :
    (∑ z ∈ S, entFidelity (crossing B A z).map) * Fintype.card K ≤
      (Fintype.card R : ℝ) * 2 ^ Fintype.card ι := by
  have h := sum_entFidelity_mul_card_le orthogonal_sign
    (A := fun t x ↦ B t x * A t x) htp
    (fun t x ↦ (rank_mul_le_left _ _).trans (rank_le_card_width (B t x)))
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ ↦ entFidelity_map_nonneg (crossing B A i))

/-- The best mass of a prescribed number of words is an upper bound even
with both factors allowed to depend on the classical transcript. -/
theorem top_mass (htp : ∀ z, (crossing B A z).IsTP)
    (p : (ι → F2) → ℝ) (S : Finset (ι → F2))
    (hsize : Fintype.card R * 2 ^ Fintype.card ι ≤ S.card * Fintype.card K)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ z ∈ S, c ≤ p z) (ho : ∀ z ∉ S, p z ≤ c)
    [Nonempty K] :
    (∑ z, p z * entFidelity (crossing B A z).map) ≤ ∑ z ∈ S, p z := by
  have h := weighted orthogonal_sign (A := fun t x ↦ B t x * A t x) htp
    (fun t x ↦ (rank_mul_le_left _ _).trans (rank_le_card_width (B t x))) p hc
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at h
  have ht : ∑ z, max (p z - c) 0 = ∑ z ∈ S, p z - S.card * c := by
    rw [← Finset.sum_subset (subset_univ S)
      (show ∀ z ∈ univ, z ∉ S → max (p z - c) 0 = 0 from
        fun z _ hz ↦ max_eq_right (sub_nonpos.mpr (ho z hz)))]
    rw [Finset.sum_congr rfl (show ∀ z ∈ S, max (p z - c) 0 = p z - c from
      fun z hz ↦ max_eq_left (sub_nonneg.mpr (hs z hz))), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
  rw [ht] at h
  have hc' : (Fintype.card R : ℝ) * 2 ^ Fintype.card ι ≤
      S.card * (Fintype.card K : ℝ) := by exact_mod_cast hsize
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card K by positivity)
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hc' hc) le_rfl).trans_eq (by ring))

end

end Reliability.PhaseCut
