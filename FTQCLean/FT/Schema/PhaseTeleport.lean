/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.LogicalTeleport
import FTQCLean.FT.Tower.CSSInputPauli

/-!
# Gate teleportation in the phase-point calculus

Gottesman (arXiv:1310.2984, Section 6, l.441) performs a gate `U` by teleporting the data
through the state `(I ⊗ U)|Φ⟩` and correcting by a Pauli operator. This file proves the
state-level form of one such step in the phase-point calculus of `CSSInput.ppCoef`.

Let `U` act on a register `ι` of `n` qubits and normalize the Pauli operators with the frame map
`Γ`: `U X^a Z^b = c X^{a'} Z^{b'} U` with `(a' | b') = Γ (a | b)` and `|c| = 1`. Let
`Φ_U = 2^{-n} ∑_{a, b} |a⟩⟨b| ⊗ U|a⟩⟨b|U†` be the vectorization state of `U` on `ι ⊕ ι`
(`PhaseTeleport.teleState`). Then the phase-point coefficients of `U ρ U†` are the signed
pushforward of the product of the coefficients of `ρ` and of `Φ_U` under the map
`(d, u₁, u₂) ↦ Γ u₁ + u₂ + Γ d` (`PhaseTeleport.sum_ppCoef_conj_mul`), the map that the Pauli
frame of a teleported gate applies to the data point `d` and the pair point `(u₁, u₂)`. The data
register may carry spectators `κ` on which `U` does not act; they keep their point
(`PhaseTeleport.sum_ppCoef_conj_spectator_mul`).

## Signs

The coefficients are not covariant under `U` itself: for the Hadamard gate `H` on one qubit,
`H A(0, 0) H = |0⟩⟨0| + |0⟩⟨1|` has the coefficients `1/2, 1/2, 1/2, -1/2` at the four points,
while `A(0, 0)` has the single coefficient `1` at `(0, 0)`. So `ppCoef (U ρ U†)` is in general
not `ppCoef ρ` moved by `Γ⁻¹`, and the coefficients of `Φ_U` are in general not supported on the
graph `Γ u₁ = u₂`. For the phase gate `S` they are not even real: `S A(0, 0) S†` has the
coefficients `(1 ± i)/2` at `(0, 0)` and `(0, 1)`. What holds for every Pauli normalizer is:

* covariance under the Pauli operators, with the phases `c` cancelling in `c c̄ = 1`
  (`PhaseTeleport.ppCoef_conj_pmat_conj`);
* the coefficients of `Φ_U` are `4^{-n}` times the coefficients of `U A(u₁) U†` at `u₂`
  (`PhaseTeleport.ppCoef_teleState`).

These two facts give the teleportation identity, in which the phases appear nowhere. Without a
normaliser hypothesis, keeping the Bell outcome `m` of the step, the data is conjugated by
`X^{Γ m} U X^m` (`PhaseTeleport.bellGate`) for every additive frame map `Γ`
(`PhaseTeleport.sum_ppCoef_teleState_bell`); for a Pauli normaliser this gate is `U` up to a phase
(`PhaseTeleport.bellGate_eq_smul_of_normalizer`). For a
logical CNOT circuit `|x⟩ ↦ |M x⟩` (`LogicalTeleport.permMat`, the phases are trivial and
`U = 1` is the case `M = 1`) the calculus is covariant: the coefficients are pushed forward
along the frame map (`PhaseTeleport.sum_ppCoef_permMat_conj_mul`), and those of `Φ_U` are
uniform, `4^{-n}`, on the graph of the frame map (`PhaseTeleport.ppCoef_teleState_permMat`).

## Main statements

* `PhaseTeleport.ppCoef_teleState`: the coefficients of the vectorization state.
* `PhaseTeleport.ppCoef_conj_pmat_conj`: Pauli covariance through a Pauli normalizer.
* `PhaseTeleport.sum_ppCoef_conj_mul`: the one-step teleportation identity.
* `PhaseTeleport.sum_ppCoef_conj_spectator_mul_eq`: the expansion of a gate with spectators, for
  any gate; `PhaseTeleport.sum_ppCoef_conj_spectator_mul`: the teleportation identity with
  spectators.
* `PhaseTeleport.bellGate`, `PhaseTeleport.sum_ppCoef_teleState_bell`: one step with its Bell
  outcome, for any gate.
* `PhaseTeleport.ppCoef_teleState_permMat`, `PhaseTeleport.sum_ppCoef_permMat_conj_mul`: logical
  CNOT circuits.
-/

open Matrix Finset CSSTower CSSInput

namespace PhaseTeleport

/-! ### Points -/

section Points

variable {ι : Type}

/-- The symplectic point over `F2` of the bit point `(x, z)`. -/
def bpt (x z : ι → Bool) : Symp ι F2 := Symp.mk (toF x) (toF z)

theorem bpt_add (x z a b : ι → Bool) : bpt (x + a) (z + b) = bpt x z + bpt a b := by
  simp [bpt, toF_add]

/-- `0 = x + a` for bit vectors exactly when `x` is `a` over `F2`. -/
theorem zero_eq_add_ofF_iff (x : ι → Bool) (a : ι → F2) : 0 = x + ofF a ↔ toF x = a := by
  constructor
  · intro h
    have h' := congrArg toF h
    rw [toF_zero, toF_add, toF_ofF] at h'
    rw [← add_zero (toF x), h', ← add_assoc, F2.vec_add_self, zero_add]
  · rintro rfl
    rw [ofF_toF]
    funext q
    simp only [Pi.add_apply, Pi.zero_apply]
    cases x q <;> rfl

theorem bpt_ofF (p : Symp ι F2) : bpt (ofF (Symp.x p)) (ofF (Symp.z p)) = p := by
  simp [bpt, toF_ofF]

variable [Fintype ι] [DecidableEq ι]

/-- Shifting both summation variables of a double sum over bit points. -/
theorem sum_add_right (f : (ι → Bool) → (ι → Bool) → ℂ) (a b : ι → Bool) :
    ∑ x, ∑ z, f (x + a) (z + b) = ∑ x, ∑ z, f x z := by
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun z => rfl

/-- A sum over the functions on `ι ⊕ κ` is a double sum over their two restrictions. -/
theorem sum_sumArrow {κ R M : Type} [Fintype κ] [Fintype R] [DecidableEq κ]
    [AddCommMonoid M] (f : (ι ⊕ κ → R) → M) :
    ∑ u, f u = ∑ a : ι → R, ∑ b : κ → R, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ R) _ _ fun u =>
    congrArg f (Sum.elim_comp_inl_inr u).symm

omit [Fintype ι] [DecidableEq ι] in
theorem toF_elim {κ : Type} (x : ι → Bool) (y : κ → Bool) :
    toF (Sum.elim x y) = Sum.elim (toF x) (toF y) := by
  funext q
  cases q <;> rfl

end Points

/-! ### Expansion in the phase-point operators -/

section Expansion

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Expansion of a conjugated state in the phase-point operators**: a weighted sum of the
coefficients of `V ρ V†` is the sum over the points `d` of `ρ` of the coefficient of `ρ` at `d`
times the weighted sum of the coefficients of `V A(d) V†`. -/
theorem sum_ppCoef_conj_mul_eq (V ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (G : (Q → Bool) → (Q → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (V * ρ * Vᴴ) x z * G x z =
      ∑ x, ∑ z, ppCoef ρ x z * ∑ x', ∑ z', ppCoef (V * ppoB x z * Vᴴ) x' z' * G x' z' := by
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ppCoef_sum, ppCoef_smul,
    Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _))) _ _ fun _ => by simp [mul_assoc]

end Expansion

/-! ### Tensor products along `ι ⊕ κ` -/

section SumTensor

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The tensor product along a sum of registers**: the entry at `(u, v)` is the product of the
entries of `σ` at the restrictions to `ι` and of `τ` at the restrictions to `κ`. -/
noncomputable def sumTensor (σ : Matrix (ι → F2) (ι → F2) ℂ) (τ : Matrix (κ → F2) (κ → F2) ℂ) :
    Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ :=
  Matrix.of fun u v => σ (fun q => u (Sum.inl q)) (fun q => v (Sum.inl q)) *
    τ (fun q => u (Sum.inr q)) (fun q => v (Sum.inr q))

theorem sumTensor_mul (σ σ' : Matrix (ι → F2) (ι → F2) ℂ) (τ τ' : Matrix (κ → F2) (κ → F2) ℂ) :
    sumTensor σ τ * sumTensor σ' τ' = sumTensor (σ * σ') (τ * τ') := by
  ext u v
  simp only [Matrix.mul_apply, sumTensor, of_apply]
  rw [sum_sumArrow, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem conjTranspose_sumTensor (σ : Matrix (ι → F2) (ι → F2) ℂ)
    (τ : Matrix (κ → F2) (κ → F2) ℂ) : (sumTensor σ τ)ᴴ = sumTensor σᴴ τᴴ := by
  ext u v
  simp [sumTensor]

/-- **The coefficients of a tensor product along `ι ⊕ κ`** are the products of the coefficients
of the factors at the restricted points. -/
theorem ppCoef_sumTensor (σ : Matrix (ι → F2) (ι → F2) ℂ) (τ : Matrix (κ → F2) (κ → F2) ℂ)
    (x₁ z₁ : ι → Bool) (x₂ z₂ : κ → Bool) :
    ppCoef (sumTensor σ τ) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) = ppCoef σ x₁ z₁ * ppCoef τ x₂ z₂ :=
  by
  unfold ppCoef sumTensor
  rw [Fintype.card_sum, pow_add, mul_inv, sum_sumArrow, mul_mul_mul_comm, Finset.sum_mul_sum]
  simp only [of_apply, toF_elim, Sum.elim_inl, Sum.elim_inr, ← Sum.elim_add_add,
    sumElim_dotProduct_sumElim, sg_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- The phase-point operator of a point of `ι ⊕ κ` is the tensor product of those of its
restrictions. -/
theorem ppoB_elim (x₁ z₁ : ι → Bool) (x₂ z₂ : κ → Bool) :
    ppoB (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) = sumTensor (ppoB x₁ z₁) (ppoB x₂ z₂) := by
  ext u v
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr u).symm⟩
  obtain ⟨a', b', rfl⟩ : ∃ a b, v = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  simp only [ppoB, ppo_apply, sumTensor, of_apply, toF_elim, Sum.elim_inl, Sum.elim_inr,
    ← Sum.elim_add_add, sumElim_dotProduct_sumElim, sg_add, Sum.elim_eq_iff]
  by_cases h₁ : a' = toF x₁ <;> by_cases h₂ : b' = toF x₂ <;>
    simp only [h₁, h₂, ↓reduceIte, and_self, and_false, false_and, mul_zero, zero_mul]

end SumTensor

/-! ### Pauli normalizers -/

section Normalizer

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix (ι → F2) (ι → F2) ℂ}
  {Γ : Symp ι F2 → Symp ι F2}

/-- **Pauli covariance through a Pauli normalizer**: if `U X^a Z^b = c X^{a'} Z^{b'} U` with
`(a' | b') = Γ (a | b)` and `|c| = 1`, then the coefficients of `U P σ P† U†`, `P = X^a Z^b`,
are those of `U σ U†` shifted by `Γ (a | b)`. The phase `c` cancels against its conjugate. -/
theorem ppCoef_conj_pmat_conj
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (σ : Matrix (ι → F2) (ι → F2) ℂ) (a b x z : ι → Bool) :
    ppCoef (U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ) x z =
      ppCoef (U * σ * Uᴴ) (x + ofF (Symp.x (Γ (bpt a b)))) (z + ofF (Symp.z (Γ (bpt a b)))) := by
  obtain ⟨c, hc, h⟩ := hU (bpt a b)
  rw [show Symp.x (bpt a b) = toF a from rfl, show Symp.z (bpt a b) = toF b from rfl] at h
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have e : U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ =
      pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))) * (U * σ * Uᴴ) *
        (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))))ᴴ := by
    calc U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ
        = (U * pmat (toF a) (toF b)) * σ * (U * pmat (toF a) (toF b))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (star c * c) • (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))) * (U * σ * Uᴴ) *
            (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))))ᴴ) := by
          rw [h]
          simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
      _ = _ := by rw [hcc, one_smul]
  rw [e, ← toF_ofF (Symp.x (Γ (bpt a b))), ← toF_ofF (Symp.z (Γ (bpt a b))), ppCoef_pmat_conj,
    toF_ofF, toF_ofF]

/-- The coefficients of `U A(x, z) U†` are those of `U A(0, 0) U†` shifted by `Γ (x | z)`. -/
theorem ppCoef_conj_ppoB
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (x z x' z' : ι → Bool) :
    ppCoef (U * ppoB x z * Uᴴ) x' z' =
      ppCoef (U * ppoB 0 0 * Uᴴ) (x' + ofF (Symp.x (Γ (bpt x z))))
        (z' + ofF (Symp.z (Γ (bpt x z)))) := by
  rw [← ppCoef_conj_pmat_conj hU, pmat_conj_ppoB, zero_add, zero_add]

end Normalizer

/-! ### The vectorization state -/

section TeleState

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The vectorization state of `U`**, `(I ⊗ U)|Φ⟩⟨Φ|(I ⊗ U)†` with
`|Φ⟩ = 2^{-n/2} ∑_a |a⟩ ⊗ |a⟩`, on the register `ι ⊕ ι` (first half on the left summand): the
entry at `(u, v)` is `2^{-n} U(u₂, u₁) conj (U(v₂, v₁))` (Gottesman arXiv:1310.2984, Section 6,
l.441). -/
noncomputable def teleState (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ :=
  Matrix.of fun u v => ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
    (U (fun q => u (Sum.inr q)) (fun q => u (Sum.inl q)) *
      star (U (fun q => v (Sum.inr q)) (fun q => v (Sum.inl q))))

/-- **The coefficients of the vectorization state**: the coefficient of `Φ_U` at the pair point
`(u₁, u₂)` is `4^{-n}` times the coefficient of `U A(u₁) U†` at `u₂`. It is signed, and for a
gate that is not a logical CNOT circuit it is in general not supported on the graph of the frame
map. -/
theorem ppCoef_teleState (U : Matrix (ι → F2) (ι → F2) ℂ) (x₁ z₁ x₂ z₂ : ι → Bool) :
    ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ ^ 2 * ppCoef (U * ppoB x₁ z₁ * Uᴴ) x₂ z₂ := by
  unfold ppCoef teleState
  rw [Fintype.card_sum, sum_sumArrow]
  simp only [of_apply, toF_elim, Sum.elim_inl, Sum.elim_inr]
  simp only [← Sum.elim_add_add, sumElim_dotProduct_sumElim, sg_add, Matrix.mul_apply, ppoB,
    ppo_apply, conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_mul, zero_mul, Finset.sum_ite_eq']
  rw [Finset.sum_comm, pow_add]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ => ?_
  ring

end TeleState

/-! ### One step of gate teleportation -/

section Teleport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix (ι → F2) (ι → F2) ℂ}
  {Γ : Symp ι F2 → Symp ι F2}

/-- **Teleporting a phase-point operator**: the coefficients of `U A(d) U†`, weighted by `G`, are
the coefficients of the vectorization state `Φ_U` at the pair points `(u₁, u₂)`, weighted by `G`
at `Γ u₁ + u₂ + Γ d`. -/
theorem sum_ppCoef_conj_ppoB_mul
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (x z : ι → Bool) (G : Symp ι F2 → ℂ) :
    ∑ x', ∑ z', ppCoef (U * ppoB x z * Uᴴ) x' z' * G (bpt x' z') =
      ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂, ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) *
        G (Γ (bpt x₁ z₁) + bpt x₂ z₂ + Γ (bpt x z)) := by
  set c : ℂ := ((2 : ℂ) ^ Fintype.card ι)⁻¹
  have key : ∀ x₁ z₁ : ι → Bool, ∑ x₂, ∑ z₂, ppCoef (teleState U) (Sum.elim x₁ x₂)
      (Sum.elim z₁ z₂) * G (Γ (bpt x₁ z₁) + bpt x₂ z₂ + Γ (bpt x z)) = c ^ 2 *
        ∑ x₂, ∑ z₂, ppCoef (U * ppoB 0 0 * Uᴴ) x₂ z₂ * G (bpt x₂ z₂ + Γ (bpt x z)) := by
    intro x₁ z₁
    conv_rhs => rw [← sum_add_right _ (ofF (Symp.x (Γ (bpt x₁ z₁))))
      (ofF (Symp.z (Γ (bpt x₁ z₁))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [ppCoef_teleState, ppCoef_conj_ppoB hU, bpt_add, bpt_ofF,
      add_comm (Γ (bpt x₁ z₁)) (bpt x₂ z₂)]
    ring
  have hS : ∑ x₂, ∑ z₂, ppCoef (U * ppoB 0 0 * Uᴴ) x₂ z₂ * G (bpt x₂ z₂ + Γ (bpt x z)) =
      ∑ x', ∑ z', ppCoef (U * ppoB x z * Uᴴ) x' z' * G (bpt x' z') := by
    rw [← sum_add_right _ (ofF (Symp.x (Γ (bpt x z)))) (ofF (Symp.z (Γ (bpt x z))))]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [ppCoef_conj_ppoB hU x z, bpt_add, bpt_ofF, add_assoc, F2.vec_add_self, add_zero]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← hS]
  simp only [c]
  field_simp

/-- **One step of gate teleportation in the phase-point calculus** (Gottesman
arXiv:1310.2984, Section 6, l.441). Let `U` normalize the Pauli operators with the frame map `Γ`,
`U X^a Z^b = c X^{a'} Z^{b'} U`, `(a' | b') = Γ (a | b)`, `|c| = 1`. Then the coefficients of
`U ρ U†`, weighted by any `G`, are the products of the coefficients of `ρ` at the data point `d`
and of the vectorization state `Φ_U` at the pair point `(u₁, u₂)`, weighted by `G` at
`Γ u₁ + u₂ + Γ d`: the phase-point coefficients of the teleported state are the signed
pushforward of those of `ρ ⊗ Φ_U` under the map of the Pauli frame of the teleported gate. -/
theorem sum_ppCoef_conj_mul
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) (G : Symp ι F2 → ℂ) :
    ∑ x, ∑ z, ppCoef (U * ρ * Uᴴ) x z * G (bpt x z) =
      ∑ x, ∑ z, ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂, ppCoef ρ x z *
        ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) *
          G (Γ (bpt x₁ z₁) + bpt x₂ z₂ + Γ (bpt x z)) := by
  rw [sum_ppCoef_conj_mul_eq U ρ fun x z => G (bpt x z)]
  simp only [sum_ppCoef_conj_ppoB_mul hU]
  simp only [Finset.mul_sum, mul_assoc]

/-- **Expansion of a gate with spectators in the phase-point operators**: for any matrix `V` on
`ι`, the coefficients of `(V ⊗ 1) ρ (V ⊗ 1)†`, weighted by `G` at the restrictions of the point
to `ι` and to `κ`, are the sum over the points `d` of `ρ` of the coefficient of `ρ` at `d` times
the coefficients of `V A(d_ι) V†`, weighted by `G` with the unchanged point `d_κ` on `κ`. -/
theorem sum_ppCoef_conj_spectator_mul_eq {κ : Type} [Fintype κ] [DecidableEq κ]
    (V : Matrix (ι → F2) (ι → F2) ℂ) (ρ : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ)
    (G : Symp ι F2 → Symp κ F2 → ℂ) :
    ∑ x, ∑ z, ppCoef (sumTensor V 1 * ρ * (sumTensor V 1)ᴴ) x z *
        G (bpt (x ∘ Sum.inl) (z ∘ Sum.inl)) (bpt (x ∘ Sum.inr) (z ∘ Sum.inr)) =
      ∑ x, ∑ z, ppCoef ρ x z * ∑ x', ∑ z',
        ppCoef (V * ppoB (x ∘ Sum.inl) (z ∘ Sum.inl) * Vᴴ) x' z' *
          G (bpt x' z') (bpt (x ∘ Sum.inr) (z ∘ Sum.inr)) := by
  rw [sum_ppCoef_conj_mul_eq (sumTensor V 1) ρ fun x z =>
    G (bpt (x ∘ Sum.inl) (z ∘ Sum.inl)) (bpt (x ∘ Sum.inr) (z ∘ Sum.inr))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  obtain ⟨a', b', rfl⟩ : ∃ a b, z = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  rw [ppoB_elim, conjTranspose_sumTensor, sumTensor_mul, sumTensor_mul, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, sum_sumArrow]
  simp only [sum_sumArrow, Sum.elim_comp_inl, Sum.elim_comp_inr, ppCoef_sumTensor, ppCoef_ppoB,
    ite_and, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **One step of gate teleportation with spectators** (Gottesman arXiv:1310.2984, Section 6,
l.441). The data register `ι` is part of the register `ι ⊕ κ`, the gate `U ⊗ 1` acts on `ι`
only, and `U` normalizes the Pauli operators with the frame map `Γ`. Then the coefficients of
`(U ⊗ 1) ρ (U ⊗ 1)†`, weighted by `G` at the restrictions of the point to `ι` and to `κ`, are the
products of the coefficients of `ρ` at `d` and of `Φ_U` at `(u₁, u₂)`, weighted by `G` at
`Γ u₁ + u₂ + Γ d_ι` on `ι` and at the unchanged `d_κ` on `κ`. -/
theorem sum_ppCoef_conj_spectator_mul {κ : Type} [Fintype κ] [DecidableEq κ]
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (ρ : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ) (G : Symp ι F2 → Symp κ F2 → ℂ) :
    ∑ x, ∑ z, ppCoef (sumTensor U 1 * ρ * (sumTensor U 1)ᴴ) x z *
        G (bpt (x ∘ Sum.inl) (z ∘ Sum.inl)) (bpt (x ∘ Sum.inr) (z ∘ Sum.inr)) =
      ∑ x, ∑ z, ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂, ppCoef ρ x z *
        ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) *
          G (Γ (bpt x₁ z₁) + bpt x₂ z₂ + Γ (bpt (x ∘ Sum.inl) (z ∘ Sum.inl)))
            (bpt (x ∘ Sum.inr) (z ∘ Sum.inr)) := by
  rw [sum_ppCoef_conj_spectator_mul_eq U ρ G]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [sum_ppCoef_conj_ppoB_mul hU _ _ fun p => G p _]
  simp only [Finset.mul_sum, mul_assoc]

end Teleport

/-! ### Gate teleportation with a recorded Bell outcome -/

section Bell

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The gate applied by a teleportation with Bell outcome `m`**: teleporting through
`(I ⊗ U)|Φ⟩` with the Bell outcome `m` and the Pauli correction `Γ m` applies
`X^{Γ m} U X^m` (with `X^m` the Pauli operator `X^a Z^b` of `m = (a | b)`) to the data
(Gottesman arXiv:1310.2984, Section 6, l.441). For a Pauli normaliser `U` with frame map `Γ` it is
`U` up to a phase; in general it depends on `m`. -/
noncomputable def bellGate (U : Matrix (ι → F2) (ι → F2) ℂ) (Γ : Symp ι F2 → Symp ι F2)
    (m : Symp ι F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  pmat (Symp.x (Γ m)) (Symp.z (Γ m)) * U * pmat (Symp.x m) (Symp.z m)

/-- **For a Pauli normaliser the Bell outcome is a phase**: if `U X^a Z^b = c X^{a'} Z^{b'} U`
with `(a' | b') = Γ (a | b)` and `|c| = 1`, then `X^{Γ m} U X^m` is `U` times a phase. -/
theorem bellGate_eq_smul_of_normalizer {U : Matrix (ι → F2) (ι → F2) ℂ}
    {Γ : Symp ι F2 → Symp ι F2}
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U)) (m : Symp ι F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ bellGate U Γ m = c • U := by
  obtain ⟨c, hc, h⟩ := hU m
  have hsq : ∀ a b : ι → F2, pmat a b * pmat a b = sg (a ⬝ᵥ b) • 1 := by
    intro a b
    have h1 := pmat_conjTranspose_mul_self a b
    rw [pmat_conjTranspose, Matrix.smul_mul] at h1
    rw [← h1, smul_smul, sg_mul_self, one_smul]
  have hs : ∀ t : F2, ‖sg t‖ = 1 := by
    intro t
    have h2 : ‖sg t‖ * ‖sg t‖ = 1 := by rw [← norm_mul, sg_mul_self, norm_one]
    nlinarith [norm_nonneg (sg t)]
  refine ⟨c * sg (Symp.x (Γ m) ⬝ᵥ Symp.z (Γ m)), by rw [norm_mul, hc, hs, one_mul], ?_⟩
  rw [bellGate, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, hsq, Matrix.smul_mul,
    Matrix.one_mul, smul_smul]

/-- **One step of gate teleportation with its Bell outcome**, for any gate `U` and any additive
frame map `Γ` (Gottesman arXiv:1310.2984, Section 6, l.441). The coefficients of the
vectorization state `Φ_U` at the pair point `(u₁, u₂)`, weighted by `G` at the Bell outcome
`u₁ + d` of the data point `d` and at the corrected output point `Γ u₁ + u₂ + Γ d`, are `4^{-n}`
times the sum over the Bell outcomes `m` of the coefficients of `V_m A(d) V_m†`,
`V_m = X^{Γ m} U X^m` (`PhaseTeleport.bellGate`), weighted by `G` at `m` and at the output
point. No Pauli normaliser hypothesis is needed. -/
theorem sum_ppCoef_teleState_bell (U : Matrix (ι → F2) (ι → F2) ℂ)
    (Γ : Symp ι F2 → Symp ι F2) (hΓ : ∀ p q, Γ (p + q) = Γ p + Γ q) (x z : ι → Bool)
    (G : Symp ι F2 → Symp ι F2 → ℂ) :
    ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂, ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) *
        G (bpt x₁ z₁ + bpt x z) (Γ (bpt x₁ z₁) + bpt x₂ z₂ + Γ (bpt x z)) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ ^ 2 * ∑ a, ∑ b, ∑ x', ∑ z',
        ppCoef (bellGate U Γ (bpt a b) * ppoB x z * (bellGate U Γ (bpt a b))ᴴ) x' z' *
          G (bpt a b) (bpt x' z') := by
  rw [← sum_add_right _ x z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : bpt (a + x) (b + z) + bpt x z = bpt a b := by
    rw [bpt_add, add_assoc, F2.vec_add_self, add_zero]
  have hA : ppoB (a + x) (b + z) = pmat (toF a) (toF b) * ppoB x z * (pmat (toF a) (toF b))ᴴ := by
    rw [pmat_conj_ppoB, add_comm x a, add_comm z b]
  have hV : bellGate U Γ (bpt a b) * ppoB x z * (bellGate U Γ (bpt a b))ᴴ =
      pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))) * (U * ppoB (a + x) (b + z) * Uᴴ) *
        (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))))ᴴ := by
    rw [hA, bellGate]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rfl
  rw [← sum_add_right _ (ofF (Symp.x (Γ (bpt a b)))) (ofF (Symp.z (Γ (bpt a b)))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  have hG : Γ (bpt (a + x) (b + z)) +
      bpt (x' + ofF (Symp.x (Γ (bpt a b)))) (z' + ofF (Symp.z (Γ (bpt a b)))) +
      Γ (bpt x z) = bpt x' z' := by
    rw [bpt_add, bpt_add, bpt_ofF, hΓ, add_right_comm (Γ (bpt a b) + Γ (bpt x z)),
      add_assoc (Γ (bpt a b)),
      F2.vec_add_self, add_zero, add_comm (Γ (bpt a b)), add_assoc, F2.vec_add_self, add_zero]
  rw [ppCoef_teleState, hm, hG, hV, ← ppCoef_pmat_conj, toF_ofF, toF_ofF, mul_assoc]

end Bell

/-! ### Gates permuting the computational basis -/

section Perm

open LogicalTeleport

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A logical CNOT circuit `|x⟩ ↦ |M x⟩` normalizes the Pauli operators with the frame map
`(a | b) ↦ (M a | M^{-T} b)`, with trivial phases. -/
theorem permMat_normalizes (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (p : Symp ι F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ permMat M * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (permFrame M p)) (Symp.z (permFrame M p)) * permMat M) :=
  ⟨1, norm_one, by rw [one_smul, permMat_mul_pmat]; rfl⟩

/-- A logical CNOT circuit fixes the phase-point operator `A(0, 0) = ∑_u |u⟩⟨0|`. -/
theorem permMat_conj_ppoB_zero (M : (ι → F2) ≃ₗ[F2] (ι → F2)) :
    permMat M * ppoB 0 0 * (permMat M)ᴴ = ppoB 0 0 := by
  ext u v
  simp only [permMat, Matrix.mul_apply, of_apply, ppo_apply, toF_zero, add_zero,
    zero_dotProduct, sg_zero, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_boole,
    sum_const_zero, conjTranspose_apply, RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero]
  rw [Finset.sum_eq_single 0 (fun x _ hx => by simp [hx]) (by simp)]
  have hcard : (Finset.univ.filter fun x => u = M x).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨M.symm u, by ext x; simp [LinearEquiv.eq_symm_apply, eq_comm]⟩
  simp [hcard]

/-- **A logical CNOT circuit is covariant in the phase-point calculus**: it moves `A(d)` to the
single point `permFrame M d`, with coefficient `1`. -/
theorem ppCoef_permMat_conj_ppoB (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (x z x' z' : ι → Bool) :
    ppCoef (permMat M * ppoB x z * (permMat M)ᴴ) x' z' =
      if bpt x' z' = permFrame M (bpt x z) then 1 else 0 := by
  rw [ppCoef_conj_ppoB (permMat_normalizes M), permMat_conj_ppoB_zero, ppCoef_ppoB]
  refine if_congr ?_ rfl rfl
  rw [zero_eq_add_ofF_iff, zero_eq_add_ofF_iff, Symp.ext_xz_iff]
  rfl

/-- **Sanity check: for a logical CNOT circuit the vectorization state is supported on the
graph of the frame map.** The coefficients of `Φ_M` are `4^{-n}` on the pair points with
`u₂ = permFrame M u₁` and vanish elsewhere; the phases are trivial. -/
theorem ppCoef_teleState_permMat (M : (ι → F2) ≃ₗ[F2] (ι → F2)) (x₁ z₁ x₂ z₂ : ι → Bool) :
    ppCoef (teleState (permMat M)) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) =
      if bpt x₂ z₂ = permFrame M (bpt x₁ z₁) then ((2 : ℂ) ^ Fintype.card ι)⁻¹ ^ 2 else 0 := by
  rw [ppCoef_teleState, ppCoef_permMat_conj_ppoB, mul_ite, mul_one, mul_zero]

/-- **Sanity check: a logical CNOT circuit pushes the coefficients forward along its frame
map.** The weighted coefficients of `P_M ρ P_M†` are those of `ρ` with the weight read at
`permFrame M d`. -/
theorem sum_ppCoef_permMat_conj_mul (M : (ι → F2) ≃ₗ[F2] (ι → F2))
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) (G : Symp ι F2 → ℂ) :
    ∑ x, ∑ z, ppCoef (permMat M * ρ * (permMat M)ᴴ) x z * G (bpt x z) =
      ∑ x, ∑ z, ppCoef ρ x z * G (permFrame M (bpt x z)) := by
  rw [sum_ppCoef_conj_mul_eq (permMat M) ρ fun x z => G (bpt x z)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  simp only [ppCoef_permMat_conj_ppoB, ite_mul, one_mul, zero_mul, ← Fintype.sum_prod_type']
  set p := permFrame M (bpt x z)
  rw [Finset.sum_eq_single (ofF (Symp.x p), ofF (Symp.z p))]
  · simp only [bpt_ofF, ↓reduceIte]
  · rintro ⟨a, b⟩ _ hab
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hab
    rw [← bpt_ofF p] at h
    obtain ⟨ha, hb⟩ := Symp.mk_inj.mp h
    exact Prod.ext (toF_injective ha) (toF_injective hb)
  · simp

end Perm

end PhaseTeleport
