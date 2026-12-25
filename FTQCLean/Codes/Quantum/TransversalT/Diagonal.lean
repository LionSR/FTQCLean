/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Hilbert

/-!
# Diagonal unitaries preserving a code: the projector criterion

A diagonal unitary `D = diag(d)` maps a subspace `V` of `ℂ^N` into itself exactly when the
orthogonal projector `Π` onto `V` has `Π s t = 0` whenever `d s ≠ d t`
(`diagonal_mem_iff_projMatrix`). For transversal `T` on `n` qubits, `d s` is a global phase times
`e^{iπ wt s / 4}`, so `T^{⊗n}` preserves a code space `V` (stabilizer or not) exactly when `Π`
only links bit strings whose weights agree modulo 8 (`transversalT_mem_iff_projMatrix`).
-/

open Finset Matrix

namespace TransversalT

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem eq_projMatrix_of_isHermitian' {Q : Submodule ℂ (n → ℂ)} {P : Matrix n n ℂ}
    (hH : P.IsHermitian) (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ) fun ψ hψ => ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

/-- **Projector criterion.** A diagonal unitary `diag(d)` maps `V` into itself iff the orthogonal
projector onto `V` vanishes at every `(s, t)` with `d s ≠ d t`. -/
theorem diagonal_mem_iff_projMatrix (V : Submodule ℂ (n → ℂ)) (d : n → ℂ)
    (hd : ∀ s, star (d s) * d s = 1) :
    (∀ ψ ∈ V, (Matrix.diagonal d) *ᵥ ψ ∈ V) ↔ ∀ s t, V.projMatrix s t ≠ 0 → d s = d t := by
  set D := Matrix.diagonal d
  set Ds := Matrix.diagonal fun s => star (d s)
  have hDsD : Ds * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext hd)
  have hDDs : D * Ds = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun s => by rw [mul_comm]; exact hd s)
  constructor
  · intro hV s t hst
    -- `D` maps `V` onto `V`, so `Ds = D⁻¹` maps `V` into `V`.
    have hmap : V.map D.mulVecLin ≤ V := by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact hV ψ hψ
    have hinj : Function.Injective D.mulVecLin := fun x y h => by
      have := congrArg (Ds *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, hDsD] using this
    have heq : V.map D.mulVecLin = V :=
      Submodule.eq_of_le_of_finrank_eq hmap
        (Submodule.equivMapOfInjective _ hinj V).finrank_eq.symm
    have hDs : ∀ ψ ∈ V, Ds *ᵥ ψ ∈ V := fun ψ hψ => by
      rw [← heq] at hψ
      obtain ⟨φ, hφ, rfl⟩ := hψ
      simpa [Matrix.mulVec_mulVec, hDsD] using hφ
    have hM : D * V.projMatrix * Ds = V.projMatrix := by
      refine eq_projMatrix_of_isHermitian' ?_ (fun ψ => ?_) (fun ψ hψ => ?_)
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          V.conjTranspose_projMatrix, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        have e1 : (star fun s => star (d s)) = d := funext fun s => star_star _
        rw [e1]
        rfl
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact hV _ (V.projMatrix_mulVec_mem _)
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          V.projMatrix_mulVec_of_mem (hDs ψ hψ), Matrix.mulVec_mulVec, hDDs,
          Matrix.one_mulVec]
    have e := congrFun (congrFun hM s) t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    have h1 : d s * star (d t) = 1 :=
      mul_left_cancel₀ hst (by linear_combination e)
    calc d s = d s * (star (d t) * d t) := by rw [hd t, mul_one]
      _ = d t := by rw [← mul_assoc, h1, one_mul]
  · intro h ψ hψ
    have hcomm : D * V.projMatrix = V.projMatrix * D := by
      ext s t
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hst : V.projMatrix s t = 0
      · simp [hst]
      · rw [h s t hst, mul_comm]
    have : D *ᵥ ψ = V.projMatrix *ᵥ (D *ᵥ ψ) := by
      conv_lhs => rw [← V.projMatrix_mulVec_of_mem hψ]
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    rw [this]
    exact V.projMatrix_mulVec_mem _

section T

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem exp_eq_of_mod_eight {m m' : ℕ} (h : m % 8 = m' % 8) :
    Complex.exp ((m : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((m' : ℂ) * (Real.pi / 4) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((m : ℤ) - m') / 8, ?_⟩
  have h8 : (8 : ℤ) ∣ (m : ℤ) - m' := by omega
  obtain ⟨k, hk⟩ := h8
  rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  have : (m : ℂ) = m' + 8 * k := by
    have : ((m : ℤ) : ℂ) = ((m' + 8 * k : ℤ) : ℂ) := by rw [← hk]; ring
    push_cast at this
    exact this
  rw [this]
  ring

omit [DecidableEq ι] in
theorem star_mul_self_tEntry (s : ι → F2) :
    star (tPhase ι * Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I)) *
      (tPhase ι * Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I)) = 1 := by
  have e : tPhase ι * Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp (((-(Fintype.card ι : ℝ) * (Real.pi / 8) + hammingNorm s * (Real.pi / 4) : ℝ) :
        ℂ) * Complex.I) := by
    rw [tPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **Transversal `T` and the projector.** `T^{⊗n}` maps a code `V` into itself iff the
orthogonal projector onto `V` only links bit strings whose weights agree modulo 8. This holds for
every code, stabilizer or not. -/
theorem transversalT_mem_iff_projMatrix (V : Submodule ℂ ((ι → F2) → ℂ)) :
    (∀ ψ ∈ V, (Clifford.transversalT ι) *ᵥ ψ ∈ V) ↔
      ∀ s t, V.projMatrix s t ≠ 0 → hammingNorm s % 8 = hammingNorm t % 8 := by
  rw [Clifford.transversalT_eq_diagonal]
  rw [diagonal_mem_iff_projMatrix V _ fun s => by
    have := star_mul_self_tEntry s
    rwa [tPhase] at this]
  refine forall₂_congr fun s t => imp_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact mod_eight_of_exp_eq (mul_left_cancel₀ (tPhase_ne_zero (ι := ι)) h)
  · change tPhase ι * _ = tPhase ι * _
    rw [exp_eq_of_mod_eight h]

end T

end TransversalT
