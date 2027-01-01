/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirling.FrameSquaringMatrix
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# The twirl identity for system ⊗ bath unitaries

Surround a system ⊗ bath unitary `U` by a uniformly random Pauli frame `P_F ⊗ 1`. The average of
the conjugated map `X ↦ (P_F* U P_F) X (P_F* U P_F)*` is `X ↦ ∑_E (P_E ⊗ K_E) X (P_E ⊗ K_E)*`,
with `K_E = coef U E` the bath coefficients of `FrameSquaringMatrix` (`twirl_eq`).

* `ptr_twirl_eq`: on the input `ρ ⊗ σ`, followed by the partial trace over the bath, this is the
  Pauli channel `ρ ↦ ∑_E tr (K_E σ K_E*) P_E ρ P_E*`.
* `trace_mul_vecMulVec`: for `σ = ψ ψ*` the weight is `∑_b ‖(K_E ψ) b‖²`. So the numbers bounded in
  `twirled_errorProb_le` are the probabilities of the twirled channel.

This generalizes `PairTwirl` and `KBodyTwirl` to any system ⊗ bath unitary and both frame types.
-/

open Finset Matrix PairPhases
open scoped Matrix.Norms.L2Operator Kronecker

namespace FrameSquaring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Type} [Fintype B] [DecidableEq B]

/-- The sign `(-1)^{⟨F, E⟩}` of the symplectic product of two Pauli labels `(x, z)`. -/
noncomputable def sgn (F E : (ι → F2) × (ι → F2)) : ℂ := ph F.2 E.1 * ph E.2 F.1

omit [DecidableEq ι] in
theorem star_sgn (F E : (ι → F2) × (ι → F2)) : star (sgn F E) = sgn F E := by
  simp [sgn, star_ph]

/-- Orthogonality of the signs: `∑_F sgn F E * sgn F E' = 4ⁿ [E = E']`. -/
theorem sum_sgn_mul (E E' : (ι → F2) × (ι → F2)) :
    ∑ F, sgn F E * sgn F E' = if E = E' then (2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι
      else 0 := by
  have h1 : ∀ F, sgn F E * sgn F E' = ph F.2 (E.1 + E'.1) * ph (E.2 + E'.2) F.1 := fun F => by
    simp only [sgn, ph_add, ph_add_left]; ring
  have hsym : ∀ w : ι → F2, ∑ f, ph w f = ∑ f, ph f w :=
    fun w => sum_congr rfl fun f _ => by simp only [ph, dotProduct_comm]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul]
  rw [← mul_sum, hsym, sum_ph, sum_ph]
  have h2 : ∀ c d : F2, c + d = 0 ↔ c = d := by decide
  have h3 : ∀ y y' : ι → F2, y + y' = 0 ↔ y = y' := fun y y' =>
    ⟨fun h => funext fun a => (h2 _ _).1 (congrFun h a), fun h => h ▸ F2.vec_add_self _⟩
  simp only [h3, Prod.ext_iff]
  split_ifs <;> simp_all

/-- A frame `P_F ⊗ 1` conjugates a Pauli component into itself times the sign. -/
theorem frame_conj (F E : (ι → F2) × (ι → F2)) (K : Matrix B B ℂ) :
    (star (pauli F.1 F.2 * lift 1) * (pauli E.1 E.2 * lift K) * (pauli F.1 F.2 * lift 1) :
      Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) = sgn F E • (pauli E.1 E.2 * lift K) := by
  have h : (star (pauli F.1 F.2 * lift 1) * (pauli E.1 E.2 * lift K) *
      (pauli F.1 F.2 * lift 1) : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) =
      pauli F.1 F.2 * lift 1 * (pauli E.1 E.2 * lift K) * star (pauli F.1 F.2 * lift 1) := by
    simp only [star_pauli_mul_lift, conjTranspose_one, smul_mul_assoc, mul_smul_comm]
  rw [h, conj_pauli_mul_lift]
  rfl

/-- The twirled unitary is the Pauli expansion with signs. -/
theorem frame_conj_unitary (F : (ι → F2) × (ι → F2))
    (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) :
    star (pauli F.1 F.2 * lift 1) * U * (pauli F.1 F.2 * lift 1) =
      ∑ E : (ι → F2) × (ι → F2), sgn F E • (pauli E.1 E.2 * lift (coef U E.1 E.2)) := by
  conv_lhs => rw [← pauli_mul_lift_sum_coef U, ← Fintype.sum_prod_type']
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun E _ => frame_conj F E _

/-- **The twirl identity.** The average over uniformly random frames `F` of the conjugation by
`P_F* U P_F` is the map `X ↦ ∑_E (P_E ⊗ K_E) X (P_E ⊗ K_E)*`, with `K_E = coef U E`. -/
theorem twirl_eq (U X : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) :
    ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ •
      ∑ F : (ι → F2) × (ι → F2), star (pauli F.1 F.2 * lift 1) * U * (pauli F.1 F.2 * lift 1) *
        X * star (star (pauli F.1 F.2 * lift 1) * U * (pauli F.1 F.2 * lift 1)) =
      ∑ E : (ι → F2) × (ι → F2), pauli E.1 E.2 * lift (coef U E.1 E.2) * X *
        star (pauli E.1 E.2 * lift (coef U E.1 E.2)) := by
  have hN : ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι) ≠ 0 := by positivity
  simp_rw [frame_conj_unitary, star_sum, star_smul, star_sgn]
  have h : ∀ (c : (ι → F2) × (ι → F2) → Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ)
      (F : (ι → F2) × (ι → F2)), (∑ E, sgn F E • c E) * X * ∑ E', sgn F E' • star (c E') =
      ∑ E, ∑ E', (sgn F E * sgn F E') • (c E * X * star (c E')) := fun c F => by
    rw [mul_sum]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun E' _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  simp only [h fun E => pauli E.1 E.2 * lift (coef U E.1 E.2)]
  rw [sum_comm]
  rw [sum_congr rfl fun y _ => sum_comm]
  simp_rw [← sum_smul, sum_sgn_mul, ite_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true, smul_sum, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- The Pauli string `X^x Z^z` on the system alone. -/
noncomputable def sysPauli (x z : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  fun s t => if s = t + x then ph z t else 0

theorem pauli_mul_lift_eq_kronecker (x z : ι → F2) (K : Matrix B B ℂ) :
    (pauli x z * lift K : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) = sysPauli x z ⊗ₖ K := by
  ext p q
  rw [pauli_mul_lift_apply, kroneckerMap_apply, sysPauli]
  split_ifs <;> simp

/-- The partial trace over the bath. -/
def ptr (M : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  fun s t => ∑ b, M (s, b) (t, b)

omit [Fintype ι] [DecidableEq ι] [DecidableEq B] in
theorem ptr_kronecker (A : Matrix (ι → F2) (ι → F2) ℂ) (C : Matrix B B ℂ) :
    ptr (A ⊗ₖ C) = trace C • A := by
  ext s t
  simp [ptr, kroneckerMap_apply, trace, mul_sum, mul_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq B] in
theorem ptr_sum {α : Type*} (u : Finset α) (f : α → Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ) :
    ptr (∑ i ∈ u, f i) = ∑ i ∈ u, ptr (f i) := by
  ext s t
  simp only [ptr, Matrix.sum_apply]
  exact sum_comm

/-- **The twirled channel on the system.** For the input `ρ ⊗ σ`, the frame average followed by
the partial trace over the bath is the Pauli channel `ρ ↦ ∑_E p(E) P_E ρ P_E*` with
`p(E) = tr (K_E σ K_E*)`, `K_E = coef U E`. -/
theorem ptr_twirl_eq (U : Matrix ((ι → F2) × B) ((ι → F2) × B) ℂ)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) (σ : Matrix B B ℂ) :
    ptr (((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ •
      ∑ F : (ι → F2) × (ι → F2), star (pauli F.1 F.2 * lift 1) * U * (pauli F.1 F.2 * lift 1) *
        (ρ ⊗ₖ σ) * star (star (pauli F.1 F.2 * lift 1) * U * (pauli F.1 F.2 * lift 1))) =
      ∑ E : (ι → F2) × (ι → F2), trace (coef U E.1 E.2 * σ * (coef U E.1 E.2)ᴴ) •
        (sysPauli E.1 E.2 * ρ * (sysPauli E.1 E.2)ᴴ) := by
  rw [twirl_eq, ptr_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [pauli_mul_lift_eq_kronecker, star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ptr_kronecker]

omit [Fintype ι] [DecidableEq ι] [DecidableEq B] in
/-- For a pure bath state `σ = ψ ψ*` the weight is `p(E) = ‖K_E ψ‖²`, the weight of
`twirled_errorProb_le`. -/
theorem trace_mul_vecMulVec (K : Matrix B B ℂ) (ψ : B → ℂ) :
    trace (K * vecMulVec ψ (star ψ) * Kᴴ) = ((∑ b, ‖(K *ᵥ ψ) b‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm,
    ← Matrix.star_dotProduct_self_eq_sum]

end FrameSquaring
