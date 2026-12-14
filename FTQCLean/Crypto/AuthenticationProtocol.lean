/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.Authentication
import FTQCLean.Quantum.EntanglementDistillation
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.ForMathlib.Matrix.StarDotProduct
import QICLean.Analysis.TraceNorm.TraceDistance
import Mathlib.Algebra.Order.Chebyshev

/-!
# The quantum authentication protocol, and why authentication requires encryption

**The protocol** (Barnum-Crépeau-Gottesman-Smith-Tapp 2002). Alice and Bob share a secret key
`(κ, v)`. To send a message, Alice encodes it into the stabilizer code `S_κ` chosen by `κ` from a
purity testing family (the encoded message is a unit vector `φ_κ` of the code space of `S_κ`) and
encrypts the `n` qubits with the Pauli one-time pad `σ_v`. Eve applies an arbitrary channel `A`
to the transmitted qubits. Bob undoes the pad and measures the syndrome of `S_κ`: he accepts when
the state is in the code space (projector `Π_κ`) and then decodes. The message is *damaged* when
the decoded state is not the original one, so the probability that Bob accepts a damaged
message is `tr ((Π_κ - |φ_κ⟩⟨φ_κ|) ρ_B)`, with `ρ_B = σ_v A(σ_v |φ_κ⟩⟨φ_κ| σ_v) σ_v` the state Bob
holds after undoing the pad.

**Soundness against every attack** (`QAuth.average_acceptDamaged_le`). Averaged over the pad
`v` the received state is the Pauli channel `∑_w χ_{w w}(A) σ_w |φ⟩⟨φ| σ_w`
(`HermitianErrorBasis.map_twirl`). A Pauli error of `Ŝ_κ` multiplies the code state by a phase
(no damage), an error outside the normalizer `N(S_κ)` moves it to a space orthogonal to the code
space (rejected), and only an undetected logical error can be accepted with damage
(`QAuth.acceptDamaged_pauli_le`). For a purity testing family with error `ε`, the probability,
averaged over the whole key, that Bob accepts a damaged message is therefore at most
`ε (1 - χ_{I I}(A)) ≤ ε`, for **every** channel `A` of the adversary. With the family of all
`[[n, k]]` stabilizer codes this is `2^{-(n - k)}` (`QAuth.average_acceptDamaged_le_numLogical`).
Without attack Bob always accepts the intact message (`QAuth.acceptDamaged_no_attack`,
`QAuth.accept_no_attack`).

**Authentication requires encryption** (`QAuth.traceDistance_cipherState_le`, Barnum et al.
2002, Section 5). Consider any scheme in which the key `κ` selects an isometric encoding `V_κ` of
the messages into the ciphertext space, Bob accepts when the received state lies in the range of
`V_κ` and decodes with `V_κᴴ`. Suppose that against every unitary attack `U` and for every message
`χ` the probability, averaged over the key, of accepting a damaged message is at most `ε`. Then
the ciphertexts of any two orthogonal messages, averaged over the key (all that Eve sees), are
within trace distance `√ε`: the scheme hides the message. The proof is the attack in which Eve
applies the reflection `U = 1 - 2 P` through the projection `P` that best distinguishes the two
ciphertext states: on the superposition `(ψ + φ)/√2` it rotates the encoding towards that of
`(ψ - φ)/√2`, which Bob accepts, and the probability of this undetected damage is at least the
square of the distinguishing advantage. The protocol above satisfies the hypothesis with the
purity-testing error `ε` (`QAuth.unitaryAcceptDamaged_le`), so the theorem applies to it
(`QAuth.traceDistance_cipherState_le_of_isPurityTest`); for this protocol the Pauli one-time pad
already makes the two ciphertext states equal (`IsUnitaryErrorBasis.map_oneTimePad`).

Sources:
* H. Barnum, C. Crépeau, D. Gottesman, A. Smith, A. Tapp, *Authentication of quantum messages*,
  FOCS 2002 (arXiv:quant-ph/0205128): the authentication scheme from purity testing codes, its
  security, and the theorem that quantum authentication requires encryption.
* A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private quantum channels*, FOCS 2000.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.2
  (title only); Section 3.4 (the code projector).

## Main definitions

* `QAuth.acceptDamaged C φ ρ`: the probability that Bob accepts the state `ρ` with projector `C`
  and the decoded message differs from the encoded state `φ`.
* `QAuth.cipherState V ψ`, `QAuth.unitaryAcceptDamaged V U ψ`: the general scheme of the
  converse.

## Main statements

* `QAuth.re_star_dotProduct_projMatrix_mulVec_le`: `⟨x|Π x⟩ ≤ ⟨x|x⟩`.
* `QAuth.exists_toMatrix_herm_mulVec_eq_smul`, `QAuth.star_dotProduct_toMatrix_herm_mulVec_eq_zero`:
  stabilizer and detected errors.
* `QAuth.acceptDamaged_pauli_le`, `QAuth.average_acceptDamaged_le`,
  `QAuth.average_acceptDamaged_le_numLogical`: **soundness of the authentication protocol**.
* `QAuth.acceptDamaged_no_attack`, `QAuth.accept_no_attack`: completeness.
* `QAuth.norm_sq_add_norm_sq_le`, `QAuth.norm_sq_le_acceptDamaged`,
  `QAuth.re_trace_mul_cipherState_sub`, `QAuth.traceDistance_cipherState_le`: **authentication
  requires encryption**.
* `QAuth.unitaryAcceptDamaged_le`, `QAuth.traceDistance_cipherState_le_of_isPurityTest`: the
  converse applied to the protocol.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace QAuth

/-! ### Orthogonal projections -/

section Projection

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The real part of `⟨x|x⟩` is nonnegative. -/
theorem re_star_dotProduct_self_nonneg (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.nonneg_iff.1 (star_dotProduct_self_nonneg x)).1

/-- **An orthogonal projection does not increase lengths**: `⟨x|Π x⟩ ≤ ⟨x|x⟩`. -/
theorem re_star_dotProduct_projMatrix_mulVec_le (Q : Submodule ℂ (n → ℂ)) (x : n → ℂ) :
    (star x ⬝ᵥ (Q.projMatrix *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  set P := Q.projMatrix
  have hPP : P * P = P := Q.projMatrix_mul_self
  have hPH : Pᴴ = P := Q.conjTranspose_projMatrix
  have h1 : star x ⬝ᵥ (P *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [star_mulVec_dotProduct_mulVec, hPH, hPP]
  have h2 : star (P *ᵥ x) ⬝ᵥ x = star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← star_dotProduct_conjTranspose_mulVec_eq, hPH, h1]
  have h3 : star (x - P *ᵥ x) ⬝ᵥ (x - P *ᵥ x) = star x ⬝ᵥ x - star x ⬝ᵥ (P *ᵥ x) := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    rw [h2, ← h1]
    ring
  have h4 := re_star_dotProduct_self_nonneg (x - P *ᵥ x)
  rw [h3, Complex.sub_re] at h4
  linarith

/-- A vector orthogonal to the subspace is killed by the projection. -/
theorem projMatrix_mulVec_eq_zero (Q : Submodule ℂ (n → ℂ)) {x : n → ℂ}
    (hx : ∀ ψ ∈ Q, star ψ ⬝ᵥ x = 0) : Q.projMatrix *ᵥ x = 0 := by
  refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem x) Q.zero_mem fun ψ hψ => ?_
  rw [Q.star_dotProduct_projMatrix_mulVec hψ, hx ψ hψ, dotProduct_zero]

end Projection

/-! ### Pauli errors on a stabilizer code -/

section PauliErrors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **An error of `Ŝ` acts on the code space by a phase**: for `w ∈ Ŝ` there is a unimodular `c`
with `σ_w φ = c φ` for every code vector `φ`. -/
theorem exists_toMatrix_herm_mulVec_eq_smul {S : StabCode ι} {w : Symp ι F2} (hw : w ∈ S.hat) :
    ∃ c : ℂ, star c * c = 1 ∧ ∀ φ ∈ S.codeSpace,
      Pauli.toMatrix (Pauli.herm w) *ᵥ φ = c • φ := by
  obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hw
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      Pauli.toMatrix P = Complex.I ^ k • Pauli.toMatrix (Pauli.herm P.toSymp) := by
    refine ⟨(P.phase - (Pauli.numY P.toSymp : ZMod 4)).val, ?_⟩
    conv_lhs => rw [BellPair.eq_scalar_mul_herm P]
    rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨star (Complex.I ^ k), ?_, fun φ hφ => ?_⟩
  · rw [star_star, mul_comm, BellPair.star_I_pow_mul_self]
  · have h1 : Pauli.toMatrix P *ᵥ φ = φ := StabCode.mem_codeSpace.1 hφ P hP
    rw [hk, smul_mulVec] at h1
    conv_rhs => rw [← h1]
    rw [smul_smul, BellPair.star_I_pow_mul_self, one_smul]

/-- **A detected error leaves the code space**: if `w` is not in the normalizer `N(S)`, then
`σ_w φ` is orthogonal to the code space for every code vector `φ`. -/
theorem star_dotProduct_toMatrix_herm_mulVec_eq_zero {S : StabCode ι} {w : Symp ι F2}
    (hw : w ∉ Symp.dual S.hat) {φ ψ : (ι → F2) → ℂ} (hφ : φ ∈ S.codeSpace)
    (hψ : ψ ∈ S.codeSpace) : star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.herm w) *ᵥ φ) = 0 := by
  rw [Symp.mem_dual] at hw
  push Not at hw
  obtain ⟨u, hu, hform⟩ := hw
  obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hu
  have h1 : Symp.form P.toSymp (Pauli.herm w).toSymp = 1 := by
    rw [Pauli.toSymp_herm]
    rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp w) with h | h
    · exact absurd h hform
    · exact h
  have hanti := Pauli.toMatrix_mul_eq_neg_iff.2 h1
  have hherm : (Pauli.toMatrix P)ᴴ = Pauli.toMatrix P :=
    (Pauli.isHermitian_toMatrix_iff.2 (S.isHermitian hP)).eq
  have hPφ : Pauli.toMatrix P *ᵥ φ = φ := StabCode.mem_codeSpace.1 hφ P hP
  have hPψ : Pauli.toMatrix P *ᵥ ψ = ψ := StabCode.mem_codeSpace.1 hψ P hP
  set x := Pauli.toMatrix (Pauli.herm w) *ᵥ φ
  have hx : Pauli.toMatrix P *ᵥ x = -x := by
    change Pauli.toMatrix P *ᵥ (Pauli.toMatrix (Pauli.herm w) *ᵥ φ) =
      -(Pauli.toMatrix (Pauli.herm w) *ᵥ φ)
    rw [mulVec_mulVec, hanti, neg_mulVec, ← mulVec_mulVec, hPφ]
  have h2 : star ψ ⬝ᵥ x = -(star ψ ⬝ᵥ x) := by
    calc star ψ ⬝ᵥ x = star (Pauli.toMatrix P *ᵥ ψ) ⬝ᵥ x := by rw [hPψ]
      _ = star ψ ⬝ᵥ (Pauli.toMatrix P *ᵥ x) := by
          rw [star_mulVec_dotProduct_mulVec, hherm, ← mulVec_mulVec]
      _ = -(star ψ ⬝ᵥ x) := by rw [hx, dotProduct_neg]
  linear_combination h2 / 2

end PauliErrors

/-! ### Soundness of the authentication protocol -/

section Soundness

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The probability that Bob, holding the state `ρ` after undoing the pad, **accepts** (projector
`C` onto the code space) and **the message is damaged** (the decoded state is not the encoded
state `φ`): `tr ((C - |φ⟩⟨φ|) ρ)`. -/
noncomputable def acceptDamaged (C : Matrix (ι → F2) (ι → F2) ℂ) (φ : (ι → F2) → ℂ)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) : ℝ :=
  ((C - vecMulVec φ (star φ)) * ρ).trace.re

/-- On a pure state `|x⟩⟨x|`, the accept-and-damaged probability is `⟨x|C x⟩ - |⟨φ|x⟩|²`. -/
theorem acceptDamaged_vecMulVec (C : Matrix (ι → F2) (ι → F2) ℂ) (φ x : (ι → F2) → ℂ) :
    acceptDamaged C φ (vecMulVec x (star x)) =
      (star x ⬝ᵥ (C *ᵥ x)).re - ‖star φ ⬝ᵥ x‖ ^ 2 := by
  rw [acceptDamaged, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, sub_mulVec,
    dotProduct_sub, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    Complex.sub_re]
  congr 1
  have h : star x ⬝ᵥ φ = star (star φ ⬝ᵥ x) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The damage due to one Pauli error.** For a unit code vector `φ` of `S`, the probability
that Bob accepts the damaged message `σ_w φ` is at most `1` if `w` is an undetected logical
error and `0` otherwise. -/
theorem acceptDamaged_pauli_le (S : StabCode ι) {φ : (ι → F2) → ℂ} (hφ : φ ∈ S.codeSpace)
    (hφ1 : star φ ⬝ᵥ φ = 1) (w : Symp ι F2) [Decidable (S.IsUndetectedLogical w)] :
    acceptDamaged S.codeSpace.projMatrix φ
        (vecMulVec (Pauli.toMatrix (Pauli.herm w) *ᵥ φ)
          (star (Pauli.toMatrix (Pauli.herm w) *ᵥ φ))) ≤
      if S.IsUndetectedLogical w then 1 else 0 := by
  rw [acceptDamaged_vecMulVec]
  set x := Pauli.toMatrix (Pauli.herm w) *ᵥ φ
  have hσ : (Pauli.toMatrix (Pauli.herm w))ᴴ * Pauli.toMatrix (Pauli.herm w) = 1 := by
    rw [(Pauli.isHermitian_toMatrix_herm w).eq,
      Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_herm w)]
  have hx1 : star x ⬝ᵥ x = 1 := by
    rw [star_mulVec_dotProduct_mulVec_of_isometry hσ, hφ1]
  have hsq := sq_nonneg ‖star φ ⬝ᵥ x‖
  by_cases hS : w ∈ S.hat
  · -- an element of the stabilizer: no damage
    have hnot : ¬ S.IsUndetectedLogical w := fun h => h.2 hS
    simp only [hnot, ↓reduceIte]
    obtain ⟨c, hc, hcφ⟩ := exists_toMatrix_herm_mulVec_eq_smul hS
    have hxc : x = c • φ := hcφ φ hφ
    have hC : S.codeSpace.projMatrix *ᵥ x = x := S.codeSpace.projMatrix_mulVec_of_mem
      (hxc ▸ S.codeSpace.smul_mem c hφ)
    rw [hC, hx1, hxc, dotProduct_smul, hφ1, smul_eq_mul, mul_one]
    have : ‖c‖ ^ 2 = 1 := by
      have h := congrArg Complex.re hc
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at h
      exact h
    rw [this]
    simp
  · by_cases hN : w ∈ Symp.dual S.hat
    · -- an undetected logical error: at most one
      have hyes : S.IsUndetectedLogical w := ⟨hN, hS⟩
      simp only [hyes, ↓reduceIte]
      have := re_star_dotProduct_projMatrix_mulVec_le S.codeSpace x
      rw [hx1, Complex.one_re] at this
      linarith
    · -- a detected error: rejected
      have hnot : ¬ S.IsUndetectedLogical w := fun h => hN h.1
      simp only [hnot, ↓reduceIte]
      have hC : S.codeSpace.projMatrix *ᵥ x = 0 := projMatrix_mulVec_eq_zero _ fun ψ hψ =>
        star_dotProduct_toMatrix_herm_mulVec_eq_zero hN hφ hψ
      rw [hC, dotProduct_zero, Complex.zero_re]
      linarith

open Classical in
/-- **Soundness of quantum authentication against every attack** (Barnum-Crépeau-Gottesman-Smith-
Tapp 2002). Let `S_κ` be a stabilizer purity testing family with error `ε`, and let `φ_κ` be the
unit code vector of `S_κ` encoding the message under the key `κ`. Alice sends `σ_v φ_κ`, Eve
applies an arbitrary channel `A`, Bob undoes the pad and measures the syndrome. Averaged over the
key `(κ, v)`, the probability that Bob accepts a damaged message is at most
`ε (1 - χ_{I I}(A))`. -/
theorem average_acceptDamaged_le {K : Type} [Fintype K] [Nonempty K] {S : K → StabCode ι}
    {ε : ℝ} (hS : StabCode.IsPurityTest S ε) (φ : K → (ι → F2) → ℂ)
    (hφ : ∀ κ, φ κ ∈ (S κ).codeSpace) (hφ1 : ∀ κ, star (φ κ) ⬝ᵥ φ κ = 1)
    (A : KrausFamily (ι → F2) (ι → F2)) (hA : A.IsTP) :
    (Fintype.card K : ℝ)⁻¹ * ∑ κ, (Fintype.card (Symp ι F2) : ℝ)⁻¹ * ∑ v,
        acceptDamaged (S κ).codeSpace.projMatrix (φ κ)
          ((Pauli.hermBasis ι).op v *
            A.map ((Pauli.hermBasis ι).op v * vecMulVec (φ κ) (star (φ κ)) *
              (Pauli.hermBasis ι).op v) * (Pauli.hermBasis ι).op v) ≤
      ε * (1 - (Pauli.hermBasis ι).chiDiag A 0) := by
  set F := Pauli.hermBasis ι
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := hS.sum_le (F.chiDiag A) (F.chiDiag_nonneg A)
  have h1 : ∑ v, F.chiDiag A v = 1 := F.sum_chiDiag_of_isTP hA
  have hsum2 : (∑ κ, ∑ w, (if (S κ).IsUndetectedLogical w then F.chiDiag A w else 0)) ≤
      ε * Fintype.card K * (∑ v, F.chiDiag A v - F.chiDiag A 0) := by
    convert hsum
  rw [h1] at hsum2
  have hfin : (Fintype.card K : ℝ)⁻¹ * ∑ κ, ∑ w,
      (if (S κ).IsUndetectedLogical w then F.chiDiag A w else 0) ≤
      ε * (1 - F.chiDiag A 0) := by
    rw [inv_mul_le_iff₀ hK]
    linarith
  refine le_trans ?_ hfin
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun κ _ => ?_) (by positivity)
  -- average over the pad: the Pauli twirl
  have htw : (Fintype.card (Symp ι F2) : ℝ)⁻¹ * ∑ v, acceptDamaged (S κ).codeSpace.projMatrix
        (φ κ) (F.op v * A.map (F.op v * vecMulVec (φ κ) (star (φ κ)) * F.op v) * F.op v) =
      ∑ w, F.chiDiag A w * acceptDamaged (S κ).codeSpace.projMatrix (φ κ)
        (vecMulVec (F.op w *ᵥ φ κ) (star (F.op w *ᵥ φ κ))) := by
    have h2 : ∀ w, F.op w * vecMulVec (φ κ) (star (φ κ)) * F.op w =
        vecMulVec (F.op w *ᵥ φ κ) (star (F.op w *ᵥ φ κ)) := fun w => by
      rw [← BellPair.mul_vecMulVec_star_mul, F.conjTranspose_op]
    have e1 : (Fintype.card (Symp ι F2) : ℝ)⁻¹ * ∑ v, acceptDamaged (S κ).codeSpace.projMatrix
        (φ κ) (F.op v * A.map (F.op v * vecMulVec (φ κ) (star (φ κ)) * F.op v) * F.op v) =
        acceptDamaged (S κ).codeSpace.projMatrix (φ κ) ((Fintype.card (Symp ι F2) : ℂ)⁻¹ •
          ∑ v, F.op v * A.map (F.op v * vecMulVec (φ κ) (star (φ κ)) * F.op v) * F.op v) := by
      simp only [acceptDamaged, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum,
        smul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    rw [e1, ← F.map_twirl_eq_average, F.map_twirl]
    simp only [h2, acceptDamaged, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [htw]
  refine sum_le_sum fun w _ => ?_
  have hle := acceptDamaged_pauli_le (S κ) (hφ κ) (hφ1 κ) w
  have h0 := F.chiDiag_nonneg A w
  simp only [F, Pauli.hermBasis_op] at hle ⊢
  split_ifs with hu
  · simp only [hu, ↓reduceIte] at hle
    nlinarith
  · simp only [hu, ↓reduceIte] at hle
    nlinarith

open Classical in
/-- **Authentication with random `[[n, k]]` stabilizer codes** (Barnum et al. 2002; Aharonov,
Ben-Or, Eban 2008): when the key selects a uniformly random stabilizer code with `k` logical
qubits, every attack makes Bob accept a damaged message with probability, averaged over the
key, at most `2^{-(n - k)} (1 - χ_{I I}(A))`. -/
theorem average_acceptDamaged_le_numLogical {k : ℕ} (hk : k ≤ Fintype.card ι)
    [Fintype {S : StabCode ι // S.numLogical = k}] [Nonempty {S : StabCode ι // S.numLogical = k}]
    (φ : {S : StabCode ι // S.numLogical = k} → (ι → F2) → ℂ)
    (hφ : ∀ S, φ S ∈ S.val.codeSpace) (hφ1 : ∀ S, star (φ S) ⬝ᵥ φ S = 1)
    (A : KrausFamily (ι → F2) (ι → F2)) (hA : A.IsTP) :
    (Fintype.card {S : StabCode ι // S.numLogical = k} : ℝ)⁻¹ *
        ∑ S : {S : StabCode ι // S.numLogical = k}, (Fintype.card (Symp ι F2) : ℝ)⁻¹ * ∑ v,
          acceptDamaged S.val.codeSpace.projMatrix (φ S)
            ((Pauli.hermBasis ι).op v *
              A.map ((Pauli.hermBasis ι).op v * vecMulVec (φ S) (star (φ S)) *
                (Pauli.hermBasis ι).op v) * (Pauli.hermBasis ι).op v) ≤
      ((2 : ℝ) ^ (Fintype.card ι - k))⁻¹ * (1 - (Pauli.hermBasis ι).chiDiag A 0) := by
  refine (average_acceptDamaged_le (StabCode.isPurityTest_numLogical hk) φ hφ hφ1 A hA).trans ?_
  refine mul_le_mul_of_nonneg_right (StabCode.undetectedFraction_le hk) ?_
  have := (Pauli.hermBasis ι).sum_chiDiag_of_isTP hA
  have hle : (Pauli.hermBasis ι).chiDiag A 0 ≤ 1 := by
    rw [← this]
    exact Finset.single_le_sum (fun v _ ↦ (Pauli.hermBasis ι).chiDiag_nonneg A v)
      (Finset.mem_univ 0)
  linarith

/-- **Completeness**: without an attack Bob never accepts a damaged message. -/
theorem acceptDamaged_no_attack (S : StabCode ι) {φ : (ι → F2) → ℂ} (hφ : φ ∈ S.codeSpace)
    (hφ1 : star φ ⬝ᵥ φ = 1) (v : Symp ι F2) :
    acceptDamaged S.codeSpace.projMatrix φ ((Pauli.hermBasis ι).op v *
      ((Pauli.hermBasis ι).op v * vecMulVec φ (star φ) * (Pauli.hermBasis ι).op v) *
        (Pauli.hermBasis ι).op v) = 0 := by
  have hσ := (Pauli.hermBasis ι).op_mul_self v
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hσ, Matrix.one_mul, Matrix.mul_assoc, hσ,
    Matrix.mul_one, acceptDamaged_vecMulVec, S.codeSpace.projMatrix_mulVec_of_mem hφ, hφ1]
  simp

/-- **Completeness**: without an attack Bob accepts with certainty. -/
theorem accept_no_attack (S : StabCode ι) {φ : (ι → F2) → ℂ} (hφ : φ ∈ S.codeSpace)
    (hφ1 : star φ ⬝ᵥ φ = 1) (v : Symp ι F2) :
    (S.codeSpace.projMatrix * ((Pauli.hermBasis ι).op v *
      ((Pauli.hermBasis ι).op v * vecMulVec φ (star φ) * (Pauli.hermBasis ι).op v) *
        (Pauli.hermBasis ι).op v)).trace = 1 := by
  have hσ := (Pauli.hermBasis ι).op_mul_self v
  rw [← Matrix.mul_assoc ((Pauli.hermBasis ι).op v), ← Matrix.mul_assoc
    ((Pauli.hermBasis ι).op v), hσ, Matrix.one_mul, Matrix.mul_assoc, hσ, Matrix.mul_one,
    mul_vecMulVec, trace_vecMulVec, S.codeSpace.projMatrix_mulVec_of_mem hφ, dotProduct_comm,
    hφ1]

end Soundness

/-! ### Authentication requires encryption -/

section AuthEnc

/-- **Bessel's inequality for two orthonormal vectors**:
`|⟨χ|z⟩|² + |⟨χ'|z⟩|² ≤ ⟨z|z⟩`. -/
theorem norm_sq_add_norm_sq_le {m : Type} [Fintype m] {χ χ' : m → ℂ}
    (h1 : star χ ⬝ᵥ χ = 1) (h2 : star χ' ⬝ᵥ χ' = 1) (h12 : star χ ⬝ᵥ χ' = 0) (z : m → ℂ) :
    ‖star χ ⬝ᵥ z‖ ^ 2 + ‖star χ' ⬝ᵥ z‖ ^ 2 ≤ (star z ⬝ᵥ z).re := by
  set α := star χ ⬝ᵥ z
  set β := star χ' ⬝ᵥ z
  have h21 : star χ' ⬝ᵥ χ = 0 := by rw [star_dotProduct, h12, star_zero]
  have hzχ : star z ⬝ᵥ χ = star α := star_dotProduct z χ
  have hzχ' : star z ⬝ᵥ χ' = star β := star_dotProduct z χ'
  set w := z - α • χ - β • χ'
  have hw : star w ⬝ᵥ w = star z ⬝ᵥ z - star α * α - star β * β := by
    simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2, h12, h21, hzχ, hzχ']
    rw [show star χ ⬝ᵥ z = α from rfl, show star χ' ⬝ᵥ z = β from rfl]
    ring
  have hnn := re_star_dotProduct_self_nonneg w
  rw [hw, Complex.sub_re, Complex.sub_re] at hnn
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hnn
  linarith

variable {K m c : Type} [Fintype K] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- **Eve's view of an authenticated message**: the ciphertext of the message `ψ` averaged over
the uniformly random key, `|K|⁻¹ ∑_κ V_κ |ψ⟩⟨ψ| V_κᴴ`. -/
noncomputable def cipherState (V : K → Matrix c m ℂ) (ψ : m → ℂ) : Matrix c c ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ κ, vecMulVec (V κ *ᵥ ψ) (star (V κ *ᵥ ψ))

/-- The probability, averaged over the key, that Bob **accepts a damaged message** after the
unitary attack `U` on the ciphertext of `ψ`: Bob accepts when the state is in the range of the
encoding `V_κ` and decodes with `V_κᴴ`, so this is `tr ((V_κ (1 - |ψ⟩⟨ψ|) V_κᴴ) U ρ_κ Uᴴ)`. -/
noncomputable def unitaryAcceptDamaged (V : K → Matrix c m ℂ) (U : Matrix c c ℂ) (ψ : m → ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ κ, ((V κ * (1 - vecMulVec ψ (star ψ)) * (V κ)ᴴ) *
    (U * vecMulVec (V κ *ᵥ ψ) (star (V κ *ᵥ ψ)) * Uᴴ)).trace.re

omit [Fintype K] [DecidableEq c] in
/-- **The damage of one key.** For an encoding `V` and orthonormal messages `χ`, `χ'`,
the probability that Bob accepts the attacked ciphertext `U V χ` and decodes it to something other
than `χ` is at least `|⟨V χ'| U V χ⟩|²`, the weight of the encoding of `χ'`. -/
theorem norm_sq_le_acceptDamaged (V : Matrix c m ℂ) (U : Matrix c c ℂ)
    {χ χ' : m → ℂ} (h1 : star χ ⬝ᵥ χ = 1) (h2 : star χ' ⬝ᵥ χ' = 1) (h12 : star χ ⬝ᵥ χ' = 0) :
    ‖star (V *ᵥ χ') ⬝ᵥ (U *ᵥ (V *ᵥ χ))‖ ^ 2 ≤
      ((V * (1 - vecMulVec χ (star χ)) * Vᴴ) *
        (U * vecMulVec (V *ᵥ χ) (star (V *ᵥ χ)) * Uᴴ)).trace.re := by
  set y := U *ᵥ (V *ᵥ χ)
  set z := Vᴴ *ᵥ y
  have htr : ((V * (1 - vecMulVec χ (star χ)) * Vᴴ) *
      (U * vecMulVec (V *ᵥ χ) (star (V *ᵥ χ)) * Uᴴ)).trace =
      star y ⬝ᵥ ((V * (1 - vecMulVec χ (star χ)) * Vᴴ) *ᵥ y) := by
    rw [BellPair.mul_vecMulVec_star_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [htr]
  have hz : star y ⬝ᵥ ((V * (1 - vecMulVec χ (star χ)) * Vᴴ) *ᵥ y) =
      star z ⬝ᵥ z - star (star χ ⬝ᵥ z) * (star χ ⬝ᵥ z) := by
    conv_lhs => rw [← conjTranspose_conjTranspose V]
    rw [star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_conjTranspose, sub_mulVec,
      one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_dotProduct (Vᴴ *ᵥ y) χ, mul_comm]
  have hχ' : star χ' ⬝ᵥ z = star (V *ᵥ χ') ⬝ᵥ y := star_dotProduct_conjTranspose_mulVec_eq V χ' y
  have hB := norm_sq_add_norm_sq_le h1 h2 h12 z
  rw [hz, Complex.sub_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]
  rw [hχ'] at hB
  linarith [sq_nonneg ‖star χ ⬝ᵥ z‖]

omit [Fintype K] [DecidableEq m] [DecidableEq c] in
/-- The real part of `⟨a - b| U (a + b)⟩ / 2` for a Hermitian `U` is
`(Re ⟨a|U a⟩ - Re ⟨b|U b⟩) / 2`. -/
theorem re_star_sub_dotProduct_mulVec_add {U : Matrix c c ℂ} (hU : Uᴴ = U) (s : ℝ)
    (a b : c → ℂ) :
    (star ((s : ℂ) • (a - b)) ⬝ᵥ (U *ᵥ ((s : ℂ) • (a + b)))).re =
      s ^ 2 * ((star a ⬝ᵥ (U *ᵥ a)).re - (star b ⬝ᵥ (U *ᵥ b)).re) := by
  have hba : star b ⬝ᵥ (U *ᵥ a) = star (star a ⬝ᵥ (U *ᵥ b)) := by
    rw [star_star_dotProduct_mulVec, hU]
  simp only [star_smul, star_sub, mulVec_smul, mulVec_add, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_add, smul_eq_mul, hba, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.add_re, Complex.sub_im, Complex.add_im, Complex.conj_re, Complex.conj_im, zero_mul,
    sub_zero]
  ring

omit [DecidableEq m] [DecidableEq c] in
/-- The expectation of an observable `Q` in the difference of two ciphertext states. -/
theorem re_trace_mul_cipherState_sub (V : K → Matrix c m ℂ) (Q : Matrix c c ℂ) (ψ φ : m → ℂ) :
    (Q * (cipherState V ψ - cipherState V φ)).trace.re = (Fintype.card K : ℝ)⁻¹ *
      ∑ κ, ((star (V κ *ᵥ ψ) ⬝ᵥ (Q *ᵥ (V κ *ᵥ ψ))).re -
        (star (V κ *ᵥ φ) ⬝ᵥ (Q *ᵥ (V κ *ᵥ φ))).re) := by
  simp only [cipherState, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, mul_vecMulVec,
    trace_sub, trace_smul, trace_sum, trace_vecMulVec, smul_eq_mul]
  rw [← mul_sub, ← sum_sub_distrib, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [Complex.sub_re, dotProduct_comm, dotProduct_comm (Q *ᵥ (V κ *ᵥ φ))]

/-- **Authentication requires encryption** (Barnum-Crépeau-Gottesman-Smith-Tapp 2002). Consider a
scheme in which the key `κ` (uniform on `K`) selects an isometric encoding `V_κ` of the messages
into the ciphertext space, and Bob accepts when the received state lies in the range of `V_κ`,
then decodes with `V_κᴴ`. If against every unitary attack `U` and for every message `χ` the
probability, averaged over the key, that Bob accepts a damaged message is at most `ε`, then for
any two orthogonal messages `ψ`, `φ` the ciphertexts averaged over the key, which are all that
Eve sees, are within trace distance `√ε`: the message is hidden from Eve. -/
theorem traceDistance_cipherState_le [Nonempty K] {V : K → Matrix c m ℂ}
    (hV : ∀ κ, (V κ)ᴴ * V κ = 1) {ε : ℝ}
    (hsec : ∀ U : Matrix c c ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ χ : m → ℂ, star χ ⬝ᵥ χ = 1 →
      unitaryAcceptDamaged V U χ ≤ ε)
    {ψ φ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) (hψφ : star ψ ⬝ᵥ φ = 0) :
    traceDistance (cipherState V ψ) (cipherState V φ) ≤ √ε := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hKc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- the two ciphertext states
  have hherm : ∀ x : m → ℂ, (cipherState V x).IsHermitian := by
    intro x
    unfold Matrix.IsHermitian cipherState
    rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
    congr 1
    refine sum_congr rfl fun κ _ => ?_
    rw [conjTranspose_vecMulVec, star_star]
  have htr : ∀ x : m → ℂ, star x ⬝ᵥ x = 1 → (cipherState V x).trace = 1 := by
    intro x hx
    rw [cipherState, trace_smul, trace_sum]
    simp only [trace_vecMulVec, dotProduct_comm _ (star _),
      star_mulVec_dotProduct_mulVec_of_isometry (hV _), hx, sum_const, card_univ, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ hKc
  set ρψ := cipherState V ψ
  set ρφ := cipherState V φ
  have hY := (hherm ψ).sub (hherm φ)
  set P := hY.posPartSupportProj
  have hPH : Pᴴ = P := hY.posPartSupportProj_posSemidef.isHermitian.eq
  have hPP : P * P = P := hY.posPartSupportProj_mul_posPartSupportProj
  -- the attack: the reflection through the distinguishing projection
  set U : Matrix c c ℂ := 1 - (2 : ℂ) • P
  have hUH : Uᴴ = U := by
    simp only [U, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hPH]
    norm_num
  have hUU : U * U = 1 := by
    simp only [U, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hPP]
    module
  -- the probe message `(ψ + φ)/√2`, and `(ψ - φ)/√2`
  set s : ℝ := (√2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hss : (s : ℂ) * s = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, hs2]
    norm_num
  have hφψ : star φ ⬝ᵥ ψ = 0 := by rw [star_dotProduct, hψφ, star_zero]
  set χ : m → ℂ := (s : ℂ) • (ψ + φ)
  set χ' : m → ℂ := (s : ℂ) • (ψ - φ)
  have hsr : star (s : ℂ) = s := Complex.conj_ofReal s
  have hχ1 : star χ ⬝ᵥ χ = 1 := by
    simp only [χ, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
      dotProduct_add, hψ, hφ, hψφ, hφψ, smul_eq_mul, hsr]
    linear_combination 2 * hss
  have hχ'1 : star χ' ⬝ᵥ χ' = 1 := by
    simp only [χ', star_smul, star_sub, smul_dotProduct, dotProduct_smul, sub_dotProduct,
      dotProduct_sub, hψ, hφ, hψφ, hφψ, smul_eq_mul, hsr]
    linear_combination 2 * hss
  have hχχ' : star χ ⬝ᵥ χ' = 0 := by
    simp only [χ, χ', star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
      dotProduct_sub, hψ, hφ, hψφ, hφψ, smul_eq_mul]
    ring
  -- the distinguishing advantage of each key
  set pa : K → ℝ := fun κ => (star (V κ *ᵥ ψ) ⬝ᵥ (P *ᵥ (V κ *ᵥ ψ))).re
  set pb : K → ℝ := fun κ => (star (V κ *ᵥ φ) ⬝ᵥ (P *ᵥ (V κ *ᵥ φ))).re
  have hδ : traceDistance ρψ ρφ = (Fintype.card K : ℝ)⁻¹ * ∑ κ, (pa κ - pb κ) := by
    rw [← (re_trace_posPart_eq_traceDistance (hherm ψ) (hherm φ)
      ((htr ψ hψ).trans (htr φ hφ).symm)).1, ← hY.posPartSupportProj_mul_self,
      re_trace_mul_cipherState_sub]
  -- the damage of each key is at least the square of its advantage
  have hdam : ∀ κ, (pa κ - pb κ) ^ 2 ≤ ((V κ * (1 - vecMulVec χ (star χ)) * (V κ)ᴴ) *
      (U * vecMulVec (V κ *ᵥ χ) (star (V κ *ᵥ χ)) * Uᴴ)).trace.re := by
    intro κ
    refine le_trans ?_ (norm_sq_le_acceptDamaged (V κ) U hχ1 hχ'1 hχχ')
    have hre := re_star_sub_dotProduct_mulVec_add hUH s (V κ *ᵥ ψ) (V κ *ᵥ φ)
    have hcv : V κ *ᵥ χ = (s : ℂ) • (V κ *ᵥ ψ + V κ *ᵥ φ) := by
      simp only [χ, mulVec_smul, mulVec_add]
    have hcv' : V κ *ᵥ χ' = (s : ℂ) • (V κ *ᵥ ψ - V κ *ᵥ φ) := by
      simp only [χ', mulVec_smul, mulVec_sub]
    have hUa : ∀ x : c → ℂ, star x ⬝ᵥ x = 1 →
        (star x ⬝ᵥ (U *ᵥ x)).re = 1 - 2 * (star x ⬝ᵥ (P *ᵥ x)).re := by
      intro x hx
      simp only [U, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hx,
        smul_eq_mul, Complex.sub_re, Complex.one_re]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    have hna := star_mulVec_dotProduct_mulVec_of_isometry (hV κ) ψ ψ
    have hnb := star_mulVec_dotProduct_mulVec_of_isometry (hV κ) φ φ
    rw [hψ] at hna
    rw [hφ] at hnb
    rw [hUa _ hna, hUa _ hnb, hs2] at hre
    rw [hcv, hcv']
    have hle : (star ((s : ℂ) • (V κ *ᵥ ψ - V κ *ᵥ φ)) ⬝ᵥ
        (U *ᵥ ((s : ℂ) • (V κ *ᵥ ψ + V κ *ᵥ φ)))).re ^ 2 ≤
        ‖star ((s : ℂ) • (V κ *ᵥ ψ - V κ *ᵥ φ)) ⬝ᵥ
          (U *ᵥ ((s : ℂ) • (V κ *ᵥ ψ + V κ *ᵥ φ)))‖ ^ 2 := by
      have := Complex.abs_re_le_norm (star ((s : ℂ) • (V κ *ᵥ ψ - V κ *ᵥ φ)) ⬝ᵥ
        (U *ᵥ ((s : ℂ) • (V κ *ᵥ ψ + V κ *ᵥ φ))))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [hre] at hle
    have : (1 / 2 * (1 - 2 * pa κ - (1 - 2 * pb κ))) ^ 2 = (pa κ - pb κ) ^ 2 := by ring
    rw [this] at hle
    exact hle
  -- average and Jensen
  have hsecU := hsec U (by rw [hUH, hUU]) (by rw [hUH, hUU]) χ hχ1
  have havg : (Fintype.card K : ℝ)⁻¹ * ∑ κ, (pa κ - pb κ) ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun κ _ => hdam κ) (by positivity)).trans hsecU
  have hjensen := sq_sum_le_card_mul_sum_sq (s := (univ : Finset K)) (f := fun κ => pa κ - pb κ)
  rw [card_univ] at hjensen
  have hsq : (traceDistance ρψ ρφ) ^ 2 ≤ ε := by
    rw [hδ, mul_pow]
    calc ((Fintype.card K : ℝ)⁻¹) ^ 2 * (∑ κ, (pa κ - pb κ)) ^ 2
        ≤ ((Fintype.card K : ℝ)⁻¹) ^ 2 * (Fintype.card K * ∑ κ, (pa κ - pb κ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hjensen) (by positivity)
      _ = (Fintype.card K : ℝ)⁻¹ * ∑ κ, (pa κ - pb κ) ^ 2 := by
          field_simp
      _ ≤ ε := havg
  exact Real.le_sqrt_of_sq_le hsq

end AuthEnc

/-! ### The protocol hides the message -/

section Bridge

/-- Cyclicity of the trace: `tr (σ D σ Y) = tr (D (σ Y σ))`. -/
theorem trace_conj_mul {n : Type} [Fintype n] (σ D Y : Matrix n n ℂ) :
    (σ * D * σ * Y).trace = (D * (σ * Y * σ)).trace := by
  rw [Matrix.mul_assoc σ D σ, Matrix.mul_assoc σ, trace_mul_comm σ]
  simp only [Matrix.mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The authentication protocol meets the hypothesis of the converse.** Let the key `κ` select
the code `S_κ` of a purity testing family with error `ε ≥ 0`, encoded by an isometry `W_κ` onto its
code space, and let the full key `(κ, v)` encode by `σ_v W_κ`. Then against every unitary attack
and for every message, the probability of accepting a damaged message is at most `ε`. -/
theorem unitaryAcceptDamaged_le {K : Type} [Fintype K] [Nonempty K] {S : K → StabCode ι}
    {ε : ℝ} (hS : StabCode.IsPurityTest S ε) (hε : 0 ≤ ε) {m : Type} [Fintype m]
    [DecidableEq m] {W : K → Matrix (ι → F2) m ℂ} (hW : ∀ κ, (W κ)ᴴ * W κ = 1)
    (hWr : ∀ κ, LinearMap.range (W κ).mulVecLin = (S κ).codeSpace)
    {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : Uᴴ * U = 1) {χ : m → ℂ} (hχ : star χ ⬝ᵥ χ = 1) :
    unitaryAcceptDamaged (fun p : K × Symp ι F2 => (Pauli.hermBasis ι).op p.2 * W p.1) U χ ≤
      ε := by
  set F := Pauli.hermBasis ι
  set A : KrausFamily (ι → F2) (ι → F2) := KrausFamily.single U
  have hA : A.IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hU]
  have hφ : ∀ κ, W κ *ᵥ χ ∈ (S κ).codeSpace := fun κ => by
    rw [← hWr κ]
    exact LinearMap.mem_range_self _ χ
  have hφ1 : ∀ κ, star (W κ *ᵥ χ) ⬝ᵥ (W κ *ᵥ χ) = 1 := fun κ => by
    rw [star_mulVec_dotProduct_mulVec_of_isometry (hW κ), hχ]
  have hmain := average_acceptDamaged_le hS (fun κ => W κ *ᵥ χ) hφ hφ1 A hA
  have hχ0 : 0 ≤ 1 - F.chiDiag A 0 := by
    have := F.sum_chiDiag_of_isTP hA
    have hle : F.chiDiag A 0 ≤ 1 := by
      rw [← this]
      exact Finset.single_le_sum (fun v _ ↦ F.chiDiag_nonneg A v) (Finset.mem_univ 0)
    linarith
  have hχ1 : 1 - F.chiDiag A 0 ≤ 1 := by linarith [F.chiDiag_nonneg A 0]
  refine le_trans (le_of_eq ?_) (hmain.trans (by nlinarith))
  -- rewrite each term of the converse's damage as the protocol's damage
  have hterm : ∀ κ v, (((F.op v * W κ) * (1 - vecMulVec χ (star χ)) * (F.op v * W κ)ᴴ) *
      (U * vecMulVec ((F.op v * W κ) *ᵥ χ) (star ((F.op v * W κ) *ᵥ χ)) * Uᴴ)).trace.re =
      acceptDamaged (S κ).codeSpace.projMatrix (W κ *ᵥ χ)
        (F.op v * A.map (F.op v * vecMulVec (W κ *ᵥ χ) (star (W κ *ᵥ χ)) * F.op v) *
          F.op v) := by
    intro κ v
    have hPr : (S κ).codeSpace.projMatrix = W κ * (W κ)ᴴ :=
      Submodule.projMatrix_eq_mul_conjTranspose (hW κ) (hWr κ)
    have hσ : (F.op v)ᴴ = F.op v := F.conjTranspose_op v
    have hD : W κ * (1 - vecMulVec χ (star χ)) * (W κ)ᴴ =
        (S κ).codeSpace.projMatrix - vecMulVec (W κ *ᵥ χ) (star (W κ *ᵥ χ)) := by
      rw [hPr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_vecMulVec, vecMulVec_mul,
        star_mulVec]
    have hρ : vecMulVec ((F.op v * W κ) *ᵥ χ) (star ((F.op v * W κ) *ᵥ χ)) =
        F.op v * vecMulVec (W κ *ᵥ χ) (star (W κ *ᵥ χ)) * F.op v := by
      rw [← mulVec_mulVec, ← BellPair.mul_vecMulVec_star_mul, hσ]
    have e : (F.op v * W κ) * (1 - vecMulVec χ (star χ)) * (F.op v * W κ)ᴴ =
        F.op v * (W κ * (1 - vecMulVec χ (star χ)) * (W κ)ᴴ) * F.op v := by
      rw [conjTranspose_mul, hσ]
      simp only [Matrix.mul_assoc]
    rw [acceptDamaged, KrausFamily.map_single, ← hρ, e, trace_conj_mul, hD]
  simp only [unitaryAcceptDamaged, Fintype.sum_prod_type, hterm]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Finset.mul_sum, mul_assoc]
  rfl

/-- **The authentication protocol hides the message** (Barnum et al. 2002): by the converse
`QAuth.traceDistance_cipherState_le`, for a purity testing family with error `ε`, the
ciphertexts of two orthogonal messages, averaged over the key, are within trace distance
`√ε`. -/
theorem traceDistance_cipherState_le_of_isPurityTest {K : Type} [Fintype K] [Nonempty K]
    {S : K → StabCode ι} {ε : ℝ} (hS : StabCode.IsPurityTest S ε) (hε : 0 ≤ ε) {m : Type}
    [Fintype m] [DecidableEq m] {W : K → Matrix (ι → F2) m ℂ} (hW : ∀ κ, (W κ)ᴴ * W κ = 1)
    (hWr : ∀ κ, LinearMap.range (W κ).mulVecLin = (S κ).codeSpace) {ψ φ : m → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) (hψφ : star ψ ⬝ᵥ φ = 0) :
    traceDistance
        (cipherState (fun p : K × Symp ι F2 => (Pauli.hermBasis ι).op p.2 * W p.1) ψ)
        (cipherState (fun p : K × Symp ι F2 => (Pauli.hermBasis ι).op p.2 * W p.1) φ) ≤
      √ε := by
  refine traceDistance_cipherState_le (fun p => ?_)
    (fun U hU _ χ hχ => unitaryAcceptDamaged_le hS hε hW hWr hU hχ) hψ hφ hψφ
  rw [conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((Pauli.hermBasis ι).op p.2)ᴴ, (Pauli.hermBasis ι).conjTranspose_op,
    (Pauli.hermBasis ι).op_mul_self, Matrix.one_mul, hW]

end Bridge

end QAuth
