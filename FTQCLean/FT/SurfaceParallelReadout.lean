/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceParallelFrame
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Normalization of the physical readout operations

The sums are over actual records. In particular, the merged X checks may
have dependent rows and the reported bits may include a fixed translation.
All identities hold on the entire input space, even for bad fault histories.
-/

open Finset Matrix ZFrame SurfaceComputation
open Toric.Extraction (bitSign sign_add)
open LatticeSurgery.Seam.Noise (DataBits bridgeRead)
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel

section Composition

variable {X Y Z I J : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype Z]

/-- Sum out a later instrument for a fixed earlier record. -/
theorem effect_after [DecidableEq Y] {K : I → Matrix Z Y ℂ} (tp : Kraus.IsTP K)
    (A : Matrix Y X ℂ) :
    ∑ i, (K i * A)ᴴ * (K i * A) = Aᴴ * A := by
  unfold Kraus.IsTP at tp
  simp only [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc Aᴴ, ← Matrix.mul_sum, tp, Matrix.mul_one]

theorem tp_after [DecidableEq X] [DecidableEq Y] {K : I → Matrix Z Y ℂ}
    (tp : Kraus.IsTP K) {A : Matrix Y X ℂ} (h : Aᴴ * A = 1) :
    Kraus.IsTP fun i => K i * A :=
  (effect_after tp A).trans h

theorem tp_correct [DecidableEq X] [DecidableEq Y] {K : I → Matrix Y X ℂ}
    (tp : Kraus.IsTP K) {A : I → Matrix Z Y ℂ} (h : ∀ i, (A i)ᴴ * A i = 1) :
    Kraus.IsTP fun i => A i * K i := by
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (show ∑ i, (K i)ᴴ * K i = 1 from tp)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A i)ᴴ, h, Matrix.one_mul]

theorem tp_pair [DecidableEq X] [DecidableEq Y] {K : I → Matrix Y X ℂ}
    (tp : Kraus.IsTP K) {L : I → J → Matrix Z Y ℂ} (tp' : ∀ i, Kraus.IsTP (L i)) :
    Kraus.IsTP fun r : I × J => L r.1 r.2 * K r.1 := by
  unfold Kraus.IsTP
  rw [Fintype.sum_prod_type]
  exact (sum_congr rfl fun i _ => effect_after (tp' i) (K i)).trans tp

theorem tp_relabel [DecidableEq X] {K : I → Matrix Y X ℂ} (tp : Kraus.IsTP K)
    (e : J ≃ I) : Kraus.IsTP fun j => K (e j) :=
  (e.sum_comp fun i => (K i)ᴴ * K i).trans tp

theorem tp_phase [DecidableEq X] {K : I → Matrix Y X ℂ} (tp : Kraus.IsTP K)
    {a : ℂ} (h : ‖a‖ = 1) : Kraus.IsTP fun i => a • K i := by
  have ha : a * star a = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    norm_num
  unfold Kraus.IsTP
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ha, one_smul]
  exact tp

theorem tp_diagonal [DecidableEq X] [Fintype X] [DecidableEq I] (s : X → I) :
    Kraus.IsTP (fun i => diagonal fun x => if s x = i then (1 : ℂ) else 0) := by
  unfold Kraus.IsTP
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · simp [h]

end Composition

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem shift_adjoint (u : ι → F2) : (shift u)ᴴ = shift u := by
  calc
    _ = (shift u)ᴴ * (shift u * shift u) := by
      rw [Time.shift_mul_shift, F2.vec_add_self, shift_zero', Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, shift, (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)), Matrix.one_mul]

private theorem xMeas_adjoint (H : Matrix κ ι F2) (r : κ → F2) :
    (xMeas H r)ᴴ = xMeas H r := by
  simp [xMeas, Matrix.conjTranspose_sum, shift_adjoint, bitSign]

private theorem shift_xMeas (H : Matrix κ ι F2) (r g : κ → F2) :
    shift (Hᵀ *ᵥ g) * xMeas H r = bitSign (r ⬝ᵥ g) • xMeas H r := by
  rw [xMeas, Matrix.mul_smul, smul_comm (bitSign _), Matrix.mul_sum]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft g)
  intro v
  rw [show (Equiv.addLeft g) v = g + v from rfl, Matrix.mul_smul, Time.shift_mul_shift,
    Matrix.mulVec_add, dotProduct_add, sign_add, smul_smul, ← mul_assoc, ZFrame.sign_sq, one_mul]

/-- Redundant checks are permitted. Only character orthogonality is used. -/
theorem tp_xMeas (H : Matrix κ ι F2) : Kraus.IsTP (xMeas H) := by
  refine Eq.trans (sum_congr rfl fun r _ => ?_) (sum_xMeas H)
  rw [xMeas_adjoint]
  apply Matrix.mulVec_injective
  funext ψ
  rw [← Matrix.mulVec_mulVec]
  refine (xMeas_eigen H r r ?_).trans (ite_eq_left rfl)
  intro g
  rw [Matrix.mulVec_mulVec, shift_xMeas, Matrix.smul_mulVec]

variable {m T : ℕ}

theorem tp_parity (m : ℕ) : Kraus.IsTP (Split.parityProj m) := by
  unfold Kraus.IsTP
  simp only [Split.parityProj, logical_ZZ, zproj]
  exact tp_diagonal (fun x => mask m ⬝ᵥ x)

theorem parity_mul (m : ℕ) (b c : F2) :
    Split.parityProj m b * Split.parityProj m c =
      if b = c then Split.parityProj m c else 0 := by
  simp only [Split.parityProj, logical_ZZ, zproj, diagonal_mul_diagonal]
  ext x y
  split_ifs with h
  · subst c
    simp only [diagonal_apply]
    split_ifs <;> simp
  · by_cases hx : mask m ⬝ᵥ x = b
    · simp [diagonal_apply, hx, h]
    · simp [diagonal_apply, hx]

theorem tp_measured (fs : List (Mark m)) : Kraus.IsTP (measured fs) := by
  obtain ⟨c, hc, h⟩ := measured_factor fs
  rw [funext h]
  apply tp_phase _ hc
  apply tp_after
  · have ho : Kraus.IsTP (@Time.observe m) := by
      unfold Kraus.IsTP
      simp_rw [serial_diag]
      exact tp_diagonal (fun x => surfaceMergeHZ m *ᵥ x)
    exact tp_relabel ho (Equiv.addRight _)
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (zph _)ᴴ,
      zph, (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)), Matrix.one_mul, shift, (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))]

private theorem amp_pair (m : ℕ) :
    star (plusAmp ^ m) * plusAmp ^ m = ((2 : ℂ)⁻¹) ^ m := by
  simp only [plusAmp, map_pow, map_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

/-- All fresh bridges start in normalized plus states. -/
theorem attach_isometry (m : ℕ) : (attach m)ᴴ * attach m = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← (Equiv.sumArrowEquivProdArrow (Patches m) (Fin m) F2).symm.sum_comp,
    Fintype.sum_prod_type, Matrix.one_apply]
  have proj (z : Early.Word m) (g : Fin m → F2) :
      (Equiv.sumArrowEquivProdArrow (Patches m) (Fin m) F2).symm (z, g) ∘ Sum.inl = z := rfl
  simp only [Matrix.conjTranspose_apply, attach, proj, apply_ite star, star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : x = y
  · subst y
    simp only [amp_pair]
    simp [F2, ZMod.card, nsmul_eq_mul]
  · simp [h, Ne.symm h]

private theorem bridge_entry (t : Fin m → F2) (x y : DataBits m) :
    ((bridgeRead t)ᴴ * bridgeRead t) x y =
      if x ∘ Sum.inl = y ∘ Sum.inl then
        ((2 : ℂ)⁻¹ ^ m) * bitSign ((x ∘ Sum.inr + y ∘ Sum.inr) ⬝ᵥ t)
      else 0 := by
  have word : Split.word ((Split.wordEquiv m).symm t) = t := (Split.wordEquiv m).apply_symm_apply t
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, bridgeRead, Split.readOp_apply, word,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, eq_comm (a := y ∘ Sum.inl) (b := x ∘ Sum.inl)]
  split_ifs
  · rw [add_dotProduct, dotProduct_comm _ t, dotProduct_comm _ t, sign_add]
    have realSign (b : F2) : star (bitSign b) = bitSign b := by simp [bitSign]
    rw [star_mul', realSign, ← amp_pair]
    ring
  · rfl

/-- The physical destructive X read on the bridges is complete. -/
theorem tp_bridgeRead (m : ℕ) : Kraus.IsTP (@bridgeRead m) := by
  unfold Kraus.IsTP
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp_rw [bridge_entry]
  by_cases h : x ∘ Sum.inl = y ∘ Sum.inl
  · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_bitSign_dot, Fintype.card_fin]
    have eq : x ∘ Sum.inr + y ∘ Sum.inr = 0 ↔ x = y := by
      constructor
      · intro he
        funext q
        cases q with
        | inl q => exact congrFun h q
        | inr q => exact CharTwo.add_eq_zero.mp (congrFun he q)
      · rintro rfl
        exact F2.vec_add_self _
    simp only [eq]
    split_ifs <;> simp
  · have ne : x ≠ y := fun e => h (congrArg (· ∘ Sum.inl) e)
    simp [h, ne]

theorem tp_frame (dec : Decoder (outProblem m T)) (o : Time.Tape m T) :
    Kraus.IsTP (frameKraus dec o) :=
  tp_correct (tp_diagonal Early.oldWord) (A := fun w => shift (frameCorrection dec o w))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

theorem tp_zFrame (dec : Decoder (splitProblem m T))
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) : Kraus.IsTP (zFrameKraus dec xo) :=
  tp_correct (tp_xMeas (mergePatchHX m)) (A := fun w => zph (zCorrection dec xo w))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

end LatticeSurgery.Seam.Parallel
