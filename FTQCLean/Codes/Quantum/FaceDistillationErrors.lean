/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.MacWilliams
import FTQCLean.Codes.Quantum.Distillation

/-!
# Face-state distillation on the five-qubit code: wrong inputs and transversal `R`

Gottesman's analysis of Protocol 13.5 (Section 13.5.3) projects five face states `|R±1⟩` onto
the five-qubit code. Five equal inputs are accepted with probability `1/6` (eq. (13.37)), a
single wrong input is always rejected (eq. (13.42)), and "if we put in 3 `|R+1⟩` states and
2 `|R-1⟩` states, the projection is non-zero again". This file computes the acceptance
probability for every set `K` of wrong inputs at once: with `k = |K|`,

`tr ((⨂ⱼ |R±⟩⟨R±|) Π₅) = (1 + (-1)^k (5 - 2k)/3) / 16`,

which is `1/6` for `k ∈ {0, 5}`, `1/12` for `k ∈ {2, 3}` and `0` for `k ∈ {1, 4}`. In particular
the projection vanishes exactly when one or four inputs are wrong.

The second part proves the Hilbert-space step of eqs. (13.38)-(13.41): transversal `R` permutes
the stabilizers of the five-qubit code with their signs, so `R^{⊗5}` commutes with `Π₅`; on
`Π₅ |R±⟩^{⊗5}` it acts with eigenvalue `e^{±5iπ/3} = e^{∓iπ/3}`; and on the code space it is the
logical `R` with the book's phase, `φ = 0`: decoding `R^{⊗5}` gives `R` itself.

## Main statements

* `FaceDistillation.sum_powersetCard_four_neg_one_pow`: the signed count of `4`-subsets.
* `FaceDistillation.trace_signedFace_mul_projector`: the acceptance probability for the inputs
  `|R-⟩` on `K` and `|R+⟩` elsewhere.
* `FaceDistillation.trace_signedFace_mul_projector_eq_zero_iff`: it vanishes iff `|K| = 1` or
  `|K| = 4`.
* `FaceDistillation.transversalR_mul_toMatrix`, `FaceDistillation.rConj_stabElt`: transversal `R`
  conjugates Pauli operators, and permutes the stabilizers of the five-qubit code.
* `FaceDistillation.transversalR_mul_projector`: `R^{⊗5} Π₅ = Π₅ R^{⊗5}`.
* `FaceDistillation.transversalR_mul_projector_mul_projRPlus`,
  `FaceDistillation.transversalR_mul_projector_mul_projRMinus`: eqs. (13.38)-(13.40).
* `FaceDistillation.transversalR_mul_encoderMatrix`,
  `FaceDistillation.toQubit_decode_transversalR`: `R^{⊗5}` is the logical `R` with `φ = 0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.3 (eqs. (13.31)-(13.42) and the sentence after (13.42), pp. 242-244).
-/

open Finset Matrix MagicTwirl FiveQubit513

namespace FaceDistillation

/-- For a set `K` of five sites, `∑_{|T| = 4} (-1)^{|T ∩ K|} = (-1)^{|K|} (5 - 2 |K|)`. -/
theorem sum_powersetCard_four_neg_one_pow (K : Finset (Fin 5)) :
    ∑ T ∈ powersetCard 4 (univ : Finset (Fin 5)), (-1 : ℤ) ^ #(T ∩ K) =
      (-1) ^ #K * (5 - 2 * (#K : ℤ)) := by
  revert K
  decide

/-- The product over four sites of the face parameters of the inputs `|R-⟩` on `K` and `|R+⟩`
elsewhere. -/
private theorem prod_signedFace (K T : Finset (Fin 5)) (hT : #T = 4) :
    ∏ j ∈ T, (if j ∈ K then -invSqrt3 else invSqrt3) =
      (((-1 : ℤ) ^ #(T ∩ K) : ℤ) : ℂ) * invSqrt3 ^ 4 := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter]
  have h := card_filter_add_card_filter_not (s := T) (fun j => j ∈ K)
  rw [filter_mem_eq_inter] at h
  have h4 : #(T.filter fun j => j ∉ K) = 4 - #(T ∩ K) := by omega
  have hle : #(T ∩ K) ≤ 4 := by omega
  rw [h4, neg_pow]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

/-- **Five face states with wrong inputs on `K`** (Gottesman, Section 13.5.3): for the inputs
`|R-⟩` on the sites of `K` and `|R+⟩` elsewhere, the projection onto the five-qubit code is
accepted with probability `(1 + (-1)^|K| (5 - 2 |K|)/3) / 16`. This contains eq. (13.37)
(`K = ∅` or `K = univ`: `1/6`), eq. (13.42) (`|K| = 1`: `0`), and the remark after it
(`|K| = 2`: `1/12`, non-zero). -/
theorem trace_signedFace_mul_projector (K : Finset (Fin 5)) :
    (piKronecker (fun j => faceState (if j ∈ K then -invSqrt3 else invSqrt3)) *
      cyclic.projector).trace = (1 + (-1) ^ #K * (5 - 2 * (#K : ℂ)) / 3) / 16 := by
  rw [trace_piKronecker_faceState_mul_projector,
    sum_congr rfl fun T hT => prod_signedFace K T (mem_powersetCard.1 hT).2, ← sum_mul,
    ← Int.cast_sum, sum_powersetCard_four_neg_one_pow,
    show invSqrt3 ^ 4 = (invSqrt3 ^ 2) ^ 2 by ring, invSqrt3_sq]
  push_cast
  ring

/-- **The projection vanishes exactly for one or four wrong inputs** (Gottesman, eq. (13.42) and
the sentence after it): the five-qubit code rejects the inputs `|R-⟩` on `K`, `|R+⟩` elsewhere,
with certainty iff `|K| = 1` or `|K| = 4`. -/
theorem trace_signedFace_mul_projector_eq_zero_iff (K : Finset (Fin 5)) :
    (piKronecker (fun j => faceState (if j ∈ K then -invSqrt3 else invSqrt3)) *
      cyclic.projector).trace = 0 ↔ #K = 1 ∨ #K = 4 := by
  rw [trace_signedFace_mul_projector]
  have hk : #K ≤ 5 := by simpa using card_le_univ K
  generalize #K = k at hk ⊢
  interval_cases k <;> norm_num

/-! ### Transversal `R` on the five-qubit code (eqs. (13.38)-(13.41)) -/

section TransversalR

open Pauli

/-- The phase `i^k` that `R` picks up when it moves past `X^x Z^z`:
`R X^x Z^z = i^k X^z Z^(x + z) R` (from `R : X ↦ Z ↦ Y ↦ X`). -/
def rPhase (x z : F2) : ZMod 4 := if z = 0 then 0 else if x = 0 then 1 else 3

theorem rGate_mul_xzMat (x z : F2) :
    rGate * xzMat x z = phaseChar (rPhase x z) • (xzMat z (x + z) * rGate) := by
  have h10 : (1 : F2) ≠ 0 := by decide
  have h11 : (1 : F2) + 1 = 0 := rfl
  rcases F2_cases x with rfl | rfl <;> rcases F2_cases z with rfl | rfl <;>
  · ext a b
    simp only [rPhase, h10, h11, ↓reduceIte, AddChar.map_zero_eq_one, phaseChar_one,
      phaseChar_three, rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, F2.sum_eq,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, xzMat_apply, smul_eq_mul]
    rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
      simp [h10, h11, F2_val_one] <;> ring_nf <;> simp [Complex.I_sq, Complex.I_pow_three] <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Pauli operator `R^{⊗n} P R^{†⊗n}`: the site exponents `(x, z)` go to `(z, x + z)` and
the phase collects `rPhase` at every site. -/
def rConj (P : Pauli ι) : Pauli ι :=
  ⟨P.z, P.x + P.z, P.phase + ∑ j, rPhase (P.x j) (P.z j)⟩

omit [DecidableEq ι] in
/-- Sitewise scalars of a Kronecker product multiply. -/
theorem piKronecker_smul_pi (c : ι → ℂ) (K : ι → Matrix F2 F2 ℂ) :
    piKronecker (fun j => c j • K j) = (∏ j, c j) • piKronecker K := by
  ext x y
  simp [Finset.prod_mul_distrib]

/-- **Transversal `R` conjugates Pauli operators**: `R^{⊗n} P = (rConj P) R^{⊗n}`. -/
theorem transversalR_mul_toMatrix (P : Pauli ι) :
    piKronecker (fun _ : ι => rGate) * toMatrix P =
      toMatrix (rConj P) * piKronecker (fun _ : ι => rGate) := by
  rw [toMatrix_eq_smul_piKronecker, toMatrix_eq_smul_piKronecker, Matrix.mul_smul,
    Matrix.smul_mul, piKronecker_mul, piKronecker_mul]
  simp_rw [rGate_mul_xzMat]
  rw [piKronecker_smul_pi, smul_smul]
  rw [rConj, AddChar.map_add_eq_mul, AddChar.map_sum_eq_prod]
  rfl

end TransversalR

/-- The relabelling of the sixteen stabilizers induced by transversal `R`. -/
def rVec (b : Fin 4 → F2) : Fin 4 → F2 :=
  ![b 0 + b 1 + b 3, b 2 + b 3, b 0 + b 1, b 0 + b 2 + b 3]

/-- Transversal `R` permutes the sixteen stabilizers of the five-qubit code, signs included. -/
theorem rConj_stabElt : ∀ b, rConj (stabElt b) = stabElt (rVec b) := by decide

theorem rVec_bijective : Function.Bijective rVec := by decide

/-- **Transversal `R` commutes with the projector onto the five-qubit code** (Gottesman,
Section 13.5.3, before eq. (13.38): "`R^{⊗5}` maps the code subspace into itself, meaning `Π₅`
and `R^{⊗5}` commute"). -/
theorem transversalR_mul_projector :
    piKronecker (fun _ : Fin 5 => rGate) * cyclic.projector =
      cyclic.projector * piKronecker (fun _ : Fin 5 => rGate) := by
  rw [projector_cyclic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg (HSMul.hSMul (16 : ℂ)⁻¹) ?_
  simp_rw [transversalR_mul_toMatrix, rConj_stabElt]
  exact Fintype.sum_bijective rVec rVec_bijective _ _ fun _ => rfl

/-- `R |R+⟩ = e^{iπ/3} |R+⟩` (eq. (13.31)), for the projector `|R+⟩⟨R+|`. -/
theorem rGate_mul_projRPlus : rGate * projRPlus = zeta6 • projRPlus := by
  rw [rGate_eq_spectral, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, projRPlus_mul_self,
    projRMinus_mul_projRPlus, smul_zero, add_zero]

/-- `R |R-⟩ = e^{-iπ/3} |R-⟩` (eq. (13.31)), for the projector `|R-⟩⟨R-|`. -/
theorem rGate_mul_projRMinus : rGate * projRMinus = zeta6bar • projRMinus := by
  rw [rGate_eq_spectral, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, projRPlus_mul_projRMinus,
    projRMinus_mul_self, smul_zero, zero_add]

/-- `e^{5iπ/3} = e^{-iπ/3}`. -/
theorem zeta6_pow_five : zeta6 ^ 5 = zeta6bar := by
  rw [show zeta6 ^ 5 = zeta6 ^ 3 * zeta6 ^ 2 by ring, zeta6_pow_three, zeta6_sq,
    ← sub_eq_of_eq_add (zeta6_add_zeta6bar).symm]
  ring

/-- `e^{-5iπ/3} = e^{iπ/3}`. -/
theorem zeta6bar_pow_five : zeta6bar ^ 5 = zeta6 := by
  rw [show zeta6bar ^ 5 = zeta6bar ^ 3 * zeta6bar ^ 2 by ring, zeta6bar_pow_three, zeta6bar_sq,
    ← sub_eq_of_eq_add' (zeta6_add_zeta6bar).symm]
  ring

/-- `R^{⊗5} |R+⟩^{⊗5} = e^{5iπ/3} |R+⟩^{⊗5} = e^{-iπ/3} |R+⟩^{⊗5}`, as rank-one projectors. -/
theorem transversalR_mul_piKronecker_projRPlus :
    piKronecker (fun _ : Fin 5 => rGate) * piKronecker (fun _ : Fin 5 => projRPlus) =
      zeta6bar • piKronecker (fun _ : Fin 5 => projRPlus) := by
  rw [piKronecker_mul]
  simp_rw [rGate_mul_projRPlus]
  rw [piKronecker_smul, Fintype.card_fin, zeta6_pow_five]

/-- `R^{⊗5} |R-⟩^{⊗5} = e^{iπ/3} |R-⟩^{⊗5}`, as rank-one projectors. -/
theorem transversalR_mul_piKronecker_projRMinus :
    piKronecker (fun _ : Fin 5 => rGate) * piKronecker (fun _ : Fin 5 => projRMinus) =
      zeta6 • piKronecker (fun _ : Fin 5 => projRMinus) := by
  rw [piKronecker_mul]
  simp_rw [rGate_mul_projRMinus]
  rw [piKronecker_smul, Fintype.card_fin, zeta6bar_pow_five]

/-- **Eqs. (13.38)-(13.40)**: `Π₅ |R±⟩^{⊗5}` is an eigenvector of `R^{⊗5}` with eigenvalue
`e^{±5iπ/3} = e^{∓iπ/3}`; written for the operators `Π₅ (|R±⟩⟨R±|)^{⊗5}`, whose columns span the
states `Π₅ |R±⟩^{⊗5}`. -/
theorem transversalR_mul_projector_mul_projRPlus :
    piKronecker (fun _ : Fin 5 => rGate) *
        (cyclic.projector * piKronecker (fun _ : Fin 5 => projRPlus)) =
      zeta6bar • (cyclic.projector * piKronecker (fun _ : Fin 5 => projRPlus)) := by
  rw [← Matrix.mul_assoc, transversalR_mul_projector, Matrix.mul_assoc,
    transversalR_mul_piKronecker_projRPlus, Matrix.mul_smul]

/-- **Eqs. (13.38)-(13.40)** for `|R-⟩`: `R^{⊗5} Π₅ |R-⟩^{⊗5} = e^{iπ/3} Π₅ |R-⟩^{⊗5}`. -/
theorem transversalR_mul_projector_mul_projRMinus :
    piKronecker (fun _ : Fin 5 => rGate) *
        (cyclic.projector * piKronecker (fun _ : Fin 5 => projRMinus)) =
      zeta6 • (cyclic.projector * piKronecker (fun _ : Fin 5 => projRMinus)) := by
  rw [← Matrix.mul_assoc, transversalR_mul_projector, Matrix.mul_assoc,
    transversalR_mul_piKronecker_projRMinus, Matrix.mul_smul]

/-- Both states `Π₅ |R±⟩^{⊗5}` are non-zero (Gottesman, after eq. (13.37)). -/
theorem projector_mul_piKronecker_faceState_ne_zero {c : ℂ}
    (hc : c = invSqrt3 ∨ c = -invSqrt3) :
    cyclic.projector * piKronecker (fun _ : Fin 5 => faceState c) ≠ 0 := by
  intro h
  have ht := trace_perfect_mul_projector hc
  rw [Matrix.trace_mul_comm, h, Matrix.trace_zero] at ht
  norm_num at ht

section Logical

variable (z : cyclicTransversalFrame.ZeroState)

/-- Reading a logical operator on one qubit commutes with scalars. -/
theorem toQubit_smul (c : ℂ) (M : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    toQubit (c • M) = c • toQubit M := rfl

/-- **Transversal `R` preserves the code space** (eq. (13.39)): `R^{⊗5} D = D (D† R^{⊗5} D)` for
the encoder `D`, so `R^{⊗5}` acts on encoded states as the logical operator `D† R^{⊗5} D`. -/
theorem transversalR_mul_encoderMatrix :
    piKronecker (fun _ : Fin 5 => rGate) * cyclicTransversalFrame.encoderMatrix z =
      cyclicTransversalFrame.encoderMatrix z * ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
        piKronecker (fun _ : Fin 5 => rGate) * cyclicTransversalFrame.encoderMatrix z) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, encoderMatrix_mul_conjTranspose,
    ← transversalR_mul_projector, Matrix.mul_assoc, projector_mul_encoderMatrix]

/-- Decoding `Π₅ (|R±⟩⟨R±|)^{⊗5} Π₅` gives `(1/6) |R∓⟩⟨R∓|` (eq. (13.41)). -/
theorem decode_perfect {c : ℂ} (hc : c = invSqrt3 ∨ c = -invSqrt3) :
    toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
      (cyclic.projector * piKronecker (fun _ : Fin 5 => faceState c) * cyclic.projector) *
        cyclicTransversalFrame.encoderMatrix z) = (6 : ℂ)⁻¹ • faceState (-c) := by
  have h2 : c ^ 2 = 3⁻¹ := by rcases hc with rfl | rfl <;> simp [invSqrt3_sq]
  rw [decode_faceState, show c ^ 4 = (c ^ 2) ^ 2 by ring, show c ^ 5 = (c ^ 2) ^ 2 * c by ring,
    show c ^ 3 = c ^ 2 * c by ring, h2, faceState]
  module

/-- **Transversal `R` is the logical `R` with `φ = 0`** (Gottesman, eqs. (13.38)-(13.41)):
decoding `R^{⊗5}` on the five-qubit code gives `R` itself, with no extra global phase. -/
theorem toQubit_decode_transversalR :
    toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ * piKronecker (fun _ : Fin 5 => rGate) *
      cyclicTransversalFrame.encoderMatrix z) = rGate := by
  set E := cyclicTransversalFrame.encoderMatrix z
  set Rt := piKronecker (fun _ : Fin 5 => rGate)
  set M := toQubit (Eᴴ * Rt * E)
  have hER : Eᴴ * Rt * E * Eᴴ = Eᴴ * Rt := by
    rw [Matrix.mul_assoc _ E, encoderMatrix_mul_conjTranspose, Matrix.mul_assoc,
      transversalR_mul_projector, ← Matrix.mul_assoc, conjTranspose_encoderMatrix_mul_projector]
  have hM : ∀ X, M * toQubit (Eᴴ * X * E) = toQubit (Eᴴ * (Rt * X) * E) := fun X => by
    rw [← toQubit_mul]
    congr 1
    rw [show Eᴴ * Rt * E * (Eᴴ * X * E) = Eᴴ * Rt * E * Eᴴ * X * E by
      simp only [Matrix.mul_assoc], hER]
    simp only [Matrix.mul_assoc]
  have hcomm : ∀ P : Matrix (Fin 5 → F2) (Fin 5 → F2) ℂ,
      Rt * (cyclic.projector * P * cyclic.projector) =
        cyclic.projector * (Rt * P) * cyclic.projector := fun P => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transversalR_mul_projector, Matrix.mul_assoc _ Rt]
  have h6 : (6 : ℂ)⁻¹ ≠ 0 := by norm_num
  have hminus : M * projRMinus = zeta6bar • projRMinus := by
    have h := hM (cyclic.projector * piKronecker (fun _ : Fin 5 => projRPlus) * cyclic.projector)
    rw [hcomm, transversalR_mul_piKronecker_projRPlus, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, toQubit_smul] at h
    rw [projRPlus, decode_perfect z (Or.inl rfl)] at h
    rw [Matrix.mul_smul, smul_comm] at h
    exact smul_right_injective _ h6 h
  have hplus : M * projRPlus = zeta6 • projRPlus := by
    have h := hM (cyclic.projector * piKronecker (fun _ : Fin 5 => projRMinus) * cyclic.projector)
    rw [hcomm, transversalR_mul_piKronecker_projRMinus, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, toQubit_smul] at h
    rw [projRMinus, decode_perfect z (Or.inr rfl), neg_neg] at h
    rw [Matrix.mul_smul, smul_comm] at h
    exact smul_right_injective _ h6 h
  rw [← Matrix.mul_one M, ← projRPlus_add_projRMinus, Matrix.mul_add, hplus, hminus,
    rGate_eq_spectral]

end Logical

end FaceDistillation
