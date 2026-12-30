/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.Environment
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Tensorization with entangled inputs

The complementary map of a product is a product. The resulting lower
bound on Hilbert–Schmidt norms applies to arbitrary input matrices,
including off-diagonal entries between entangled vectors.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The order on complementary maps used in the memory converse. -/
def Separates (K : KrausFamily A B) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ X, a * hs X ≤ hs (env K X)

theorem separates_qubit {K : KrausFamily Q Q} (hk : K.IsTP) :
    Separates K (loss (K.map 1)) := by
  refine ⟨loss_nonneg
    ((KrausFamily.isKrausCPTP_map hk).map_posSemidef PosSemidef.one).isHermitian ?_,
    environment_lower hk⟩
  rw [KrausFamily.trace_map hk]
  norm_num [Q]

private theorem hs_entries (X : Matrix A B ℂ) :
    hs X = ∑ j, ∑ i, (star (X i j) * X i j).re := by
  simp only [hs, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]

private theorem hs_blocks (X : Matrix (A × B) (A × B) ℂ) :
    hs X = ∑ j, ∑ i, hs (bipartiteBlock X i j) := by
  simp only [hs_entries, Fintype.sum_prod_type, bipartiteBlock_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem hs_slices (X : Matrix (A × B) (A × B) ℂ) :
    hs X = ∑ j, ∑ i, hs (bipartiteSlice X i j) := by
  simp only [hs_entries, Fintype.sum_prod_type, bipartiteSlice_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem env_prod (K : KrausFamily A B) (L : KrausFamily C D) :
    env (K.prod L) = (idTensorMapLM (env L)).comp (tensorMapIdLM (env K)) := by
  apply linearMap_ext_kronecker
  intro X Y
  change env (K.prod L) (X ⊗ₖ Y) = idTensorMap (env L) (tensorMapId (env K) (X ⊗ₖ Y))
  erw [tensorMapId_kronecker, idTensorMap_kronecker]
  ext ⟨i, j⟩ ⟨k, l⟩
  change ((K.op i ⊗ₖ L.op j) * (X ⊗ₖ Y) * (K.op k ⊗ₖ L.op l)ᴴ).trace =
    (K.op i * X * (K.op k)ᴴ).trace * (L.op j * Y * (L.op l)ᴴ).trace
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker]

/-- Squared singular value lower bounds multiply without any condition on
the input, in particular without a product-state restriction. -/
theorem Separates.prod {K : KrausFamily A B} {L : KrausFamily C D} {a b : ℝ}
    (hk : Separates K a) (hl : Separates L b) : Separates (K.prod L) (a * b) := by
  refine ⟨mul_nonneg hk.1 hl.1, fun X ↦ ?_⟩
  rw [env_prod, mul_comm a, mul_assoc]
  change b * (a * hs X) ≤ hs (idTensorMap (env L) (tensorMapId (env K) X))
  refine le_trans (b := b * hs (tensorMapId (env K) X))
    (mul_le_mul_of_nonneg_left ?_ hl.1) ?_
  · rw [hs_slices, hs_slices (tensorMapId _ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hk.2 (bipartiteSlice X i j)
  · rw [hs_blocks, hs_blocks (idTensorMap _ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hl.2 (bipartiteBlock (tensorMapId (env K) X) i j)

/-- An n-qubit register with a distinguished first tensor factor. -/
def Wires : ℕ → Type
  | 0 => Unit
  | n + 1 => Q × Wires n

instance instFiniteWires : (n : ℕ) → Fintype (Wires n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd Q (Wires n) _ (instFiniteWires n)

instance instDecidableWires : (n : ℕ) → DecidableEq (Wires n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd Q (Wires n) _ (instDecidableWires n)

instance instNonemptyWires : (n : ℕ) → Nonempty (Wires n)
  | 0 => ⟨()⟩
  | n + 1 => ⟨(0, Classical.choice (instNonemptyWires n))⟩

/-- Independent applications of the given qubit noise. -/
def noise (K : KrausFamily Q Q) : (n : ℕ) → KrausFamily (Wires n) (Wires n)
  | 0 => KrausFamily.single (1 : Matrix Unit Unit ℂ)
  | n + 1 => K.prod (noise K n)

theorem noise_tp {K : KrausFamily Q Q} (hk : K.IsTP) (n : ℕ) : (noise K n).IsTP := by
  induction n with
  | zero =>
    change (KrausFamily.single (1 : Matrix Unit Unit ℂ)).IsTP
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, conjTranspose_one, one_mul]
  | succ n ih => exact hk.prod ih

theorem noise_separates {K : KrausFamily Q Q} (hk : K.IsTP) (n : ℕ) :
    Separates (noise K n) (loss (K.map 1) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change Separates (KrausFamily.single (1 : Matrix Unit Unit ℂ)) 1
    refine ⟨zero_le_one, ?_⟩
    intro X
    have he : env (KrausFamily.single (1 : Matrix Unit Unit ℂ)) X = X := by
      ext ⟨⟩ ⟨⟩
      change ((1 : Matrix Unit Unit ℂ) * X * 1ᴴ).trace = X () ()
      simp [Matrix.trace]
    rw [he, one_mul]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact (separates_qubit hk).prod ih

end

end Reliability.Bath
