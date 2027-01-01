/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Syndrome

/-!
# The compressed 15-to-1 circuit and Protocol 13.2

Each column in the physical implementation uses the complemented
parity. Complementing the corresponding teleportation report aligns
it with the convention of DistillationHilbert.protocol132Kraus.
The following equality is pointwise in all fifteen child amplitudes,
the fifteen reported parities and the four X checks. Its scalar is
independent of all three.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

noncomputable def vector (f : F2 → ℂ) (a : F2) := magicStateT a * f a

noncomputable def diagonalFactor (f : Factors) (x : Word15) := ∏ i, f i (x i)

noncomputable def translated (f : Factors) (b : Word15) : Factors :=
  fun i t => f i (b i + t)

theorem magic_zero : magicStateT 0 ≠ 0 := by
  rw [magicStateT_apply]
  exact mul_ne_zero (Complex.exp_ne_zero _) (by positivity)

theorem magic_phase (t : F2) : magicStateT t = magicStateT 0 * tPhase ^ t.val := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp
  rw [magicStateT_apply, magicStateT_apply, mul_right_comm (Complex.exp _), tPhase,
    show (1 : F2).val = 1 from rfl, pow_one, ← Complex.exp_add]
  congr 2
  norm_num
  ring

theorem product_input (f : Factors) :
    prodVec (fun i => vector (f i)) =
      Clifford.transversalT QRM15Point *ᵥ (Matrix.diagonal
          (diagonalFactor f) *ᵥ plusState QRM15Point) := by
  obtain ⟨u, hu, -⟩ := exists_diagonal_transversalT QRM15Point
  rw [hu, diagonal_mulVec_comm, ← hu, ← magicState, magicState_transversalT]
  funext x
  rw [Matrix.mulVec_diagonal, prodVec, diagonalFactor, mul_comm]
  simp only [vector, prod_mul_distrib]

private theorem data_step (b : Word15) (ξ : Word15 → ℂ) :
    preProj b *ᵥ (Clifford.transversalT QRM15Point *ᵥ ξ) =
      transversalSdg QRM15Point *ᵥ (Clifford.transversalT QRM15Point *ᵥ
        (fun x => ξ (x + b) * (QRM15.encoder *ᵥ ketPlus) x)) := by
  simp only [preProj, ← Matrix.mulVec_mulVec, attachData_mulVec, protocol132_data]

private theorem diagonal_step (d : Word15 → ℂ) :
    transversalSdg QRM15Point *ᵥ (Clifford.transversalT QRM15Point *ᵥ
      (fun x => d x * (QRM15.encoder *ᵥ ketPlus) x)) =
      Matrix.diagonal d *ᵥ (QRM15.encoder *ᵥ magicStateT) := by
  have ha : (fun x => d x * (QRM15.encoder *ᵥ ketPlus) x) =
      Matrix.diagonal d *ᵥ (QRM15.encoder *ᵥ ketPlus) := by
    funext x
    rw [Matrix.mulVec_diagonal]
  obtain ⟨u, hu, -⟩ := exists_diagonal_transversalT QRM15Point
  obtain ⟨v, hv⟩ := transversalSdg_eq_diagonal QRM15Point
  rw [ha, hu, diagonal_mulVec_comm _ d, hv, diagonal_mulVec_comm _ d,
    ← hv, ← hu, transversalSdg_mulVec_transversalT_mulVec_plusBar]

theorem pre_state (f : Factors) (b : Word15) :
    preProj b *ᵥ prodVec (fun i => vector (f i)) =
      Matrix.diagonal (fun x => diagonalFactor f (x + b) * telNorm QRM15Point) *ᵥ
        (QRM15.encoder *ᵥ magicStateT) := by
  rw [product_input, data_step]
  simp only [Matrix.mulVec_diagonal, plusState_apply]
  exact diagonal_step (fun x => diagonalFactor f (x + b) * telNorm QRM15Point)

theorem input_query (f : Factors) (b : Word15) (t : F2) (x : Four) :
    diagonalFactor f (word t x + (1 + b)) =
      ∏ u, translated f b u (query u t x) := by
  refine prod_congr rfl fun u _ => ?_
  rw [translated, query, word, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, simplex]
  congr 1
  abel

noncomputable def ratio : ℂ :=
  tPhase ^ 7 * invRoot ^ 5 / (telNorm QRM15Point * magicStateT 0 * (4 : ℂ)⁻¹)

theorem normalized_sector (f : Factors) (b : Word15) (y : Four) :
    result (post (translated f b)) y =
      ratio • (sector y *ᵥ (preProj (1 + b) *ᵥ prodVec (fun i => vector (f i)))) := by
  funext t
  rw [pre_state, Pi.smul_apply, smul_eq_mul, sector_apply, result, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, encoded_word, input_query, post, join_head, tail_join,
    prep, amplitude_eq, magic_phase t, ratio]
  change _ = _ * (_ * ∏ i, coeff (y i) (x i))
  have h : telNorm QRM15Point ≠ 0 := by unfold telNorm; positivity
  field_simp [magic_zero]

theorem accepted_protocol (f : Factors) (b : Word15) :
    result (post (translated f b)) 0 =
      ratio • (protocol132Kraus (1 + b) *ᵥ prodVec (fun i => vector (f i))) := by
  rw [normalized_sector, sector_zero, protocol132Kraus_eq, QRM15.decoder_mul_projector,
    Matrix.mulVec_mulVec]

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
