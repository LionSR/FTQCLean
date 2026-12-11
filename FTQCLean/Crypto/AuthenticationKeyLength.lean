/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AuthenticationProtocol

/-!
# Key length of approximate quantum encryption and authentication

`FTQCLean.Crypto.Authentication` proves that an *exactly* private quantum channel on `n` qubits
needs `4^n` keys, and `FTQCLean.Crypto.AuthenticationProtocol` that an authentication scheme
secure against unitary attacks hides orthogonal messages (Barnum-Crépeau-Gottesman-Smith-Tapp
2002, "authentication requires encryption"). This file proves the approximate key bounds and
extends the implication.

**The rank bound** (`QAuth.one_sub_mul_card_le_traceDistance`). A mixture
`τ = ∑_j w_j |χ_j⟩⟨χ_j|` of `r` pure states is far from every state `ω ≤ λ 1`:
`δ(τ, ω) ≥ 1 - λ r`. The projection onto the span of the `χ_j` accepts `τ` with certainty and
`ω` with probability at most `λ r` (Helstrom).

**Approximate encryption with a reference needs `2 n` bits**
(`QAuth.one_sub_mul_card_sq_le_card_key`, `QAuth.one_sub_mul_four_pow_le_card_key`). The key `k`
(probability `q k`) selects an isometric encoding `V k` of the `d`-dimensional message together with
a private ancilla in the maximally mixed state (mixed encodings). Encrypt half of a maximally
entangled state `|Φ⁺⟩` of the message and a reference system. If the joint state of the reference
and the ciphertext is within trace distance `δ` of the decoupled state `1/d ⊗ σ` (`σ` the ciphertext
alone, `QAuth.partialTraceLeft_refCipher`), then at least `(1 - δ) d²` keys have positive
probability: `(1 - δ) 4^n` for `n` qubits, i.e. `2 n + log₂ (1 - δ)` bits. The encrypted state is a
mixture of `|K| a` pure states (`a` the ancilla dimension), while the decoupled state is at most
`(d² a)⁻¹ 1`, so the private randomness of a mixed encoding does not reduce the key.

**Authentication against arbitrary attacks hides every message**
(`QAuth.traceDistance_cipherState_le_of_channel`,
`QAuth.traceDistance_cipherState_le_two_mul_sqrt`).
The security hypothesis may be stated for every quantum channel of the adversary (a unitary
attack is the channel with one Kraus operator, `QAuth.unitaryAcceptDamaged_eq`); and for
messages of dimension at least three, the averaged ciphertexts of *any* two messages, not only
orthogonal ones, are within `2 √ε` (compare both with a common orthogonal message).

**The key length that authentication alone forces** (`QAuth.one_sub_sqrt_mul_card_le_card_key`).
A scheme with uniform key and isometric encodings that authenticates with error `ε` against
unitary attacks has at least `(1 - √ε) d` keys: the ciphertext of a basis message is within `√ε`
of the ciphertext of the maximally mixed message (`QAuth.traceDistance_cipherState_mixedCipher_le`,
by convexity of the trace distance), and the rank bound applies.

Left out: the passage from authentication of messages to privacy *against a distinguisher holding
a reference system entangled with the message*. With it, the `2 n`-bit bound for encryption above
would give the `2 n`-bit bound for authentication claimed by Barnum et al.; the implication
proved here (and in `FTQCLean.Crypto.AuthenticationProtocol`) is for messages without reference,
and from it only the `n`-bit bound follows (approximate encryption of unentangled messages can use
fewer than `2 n` bits, Hayden-Leung-Shor-Winter 2004).

Sources:
* H. Barnum, C. Crépeau, D. Gottesman, A. Smith, A. Tapp, *Authentication of quantum messages*,
  FOCS 2002 (arXiv:quant-ph/0205128).
* A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private quantum channels*, FOCS 2000.
* P. Hayden, D. Leung, P. W. Shor, A. Winter, *Randomizing quantum states*, Commun. Math. Phys.
  250 (2004) 371.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.2
  (title only).

## Main definitions

* `QAuth.refVec`, `QAuth.refCipher`, `QAuth.cipherAvg`, `QAuth.decoupled`: encryption of half of
  a maximally entangled state.
* `QAuth.channelAcceptDamaged`: undetected damage under an arbitrary channel attack.
* `QAuth.mixedCipher`: the ciphertext of the maximally mixed message.

## Main statements

* `QAuth.traceDistance_sum_smul_le`, `QAuth.traceDistance_le_add`: convexity and the triangle
  inequality for the trace distance.
* `QAuth.one_sub_mul_card_le_traceDistance`: the rank bound.
* `QAuth.one_sub_mul_card_sq_le_card_key`, `QAuth.one_sub_mul_four_pow_le_card_key`.
* `QAuth.traceDistance_cipherState_le_of_channel`,
  `QAuth.traceDistance_cipherState_le_two_mul_sqrt`.
* `QAuth.traceDistance_cipherState_mixedCipher_le`, `QAuth.one_sub_sqrt_mul_card_le_card_key`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace QAuth

/-! ### Effects and the trace distance -/

section Effects

variable {N : Type} [Fintype N] [DecidableEq N]

omit [Fintype N] [DecidableEq N] in
/-- A real combination of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum_ofReal_smul {J : Type} [Fintype J] (w : J → ℝ) {A : J → Matrix N N ℂ}
    (hA : ∀ j, (A j).IsHermitian) : (∑ j, (w j : ℂ) • A j).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, (hA j).eq, Complex.star_def, Complex.conj_ofReal]

/-- An orthogonal projection is positive semidefinite. -/
theorem projMatrix_nonneg (Q : Submodule ℂ (N → ℂ)) : 0 ≤ Q.projMatrix := by
  rw [nonneg_iff_posSemidef]
  have h : Q.projMatrix = Q.projMatrixᴴ * Q.projMatrix := by
    rw [Q.conjTranspose_projMatrix, Q.projMatrix_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- An orthogonal projection is at most the identity. -/
theorem projMatrix_le_one (Q : Submodule ℂ (N → ℂ)) : Q.projMatrix ≤ 1 := by
  rw [Matrix.le_iff]
  have h : 1 - Q.projMatrix = (1 - Q.projMatrix)ᴴ * (1 - Q.projMatrix) := by
    rw [conjTranspose_sub, conjTranspose_one, Q.conjTranspose_projMatrix, sub_mul, mul_sub,
      mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Q.projMatrix_mul_self]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- If `X ≤ λ 1`, then `tr (Π X) ≤ λ dim Q` for the projection `Π` onto `Q`. -/
theorem re_trace_projMatrix_mul_le (Q : Submodule ℂ (N → ℂ)) {X : Matrix N N ℂ} {l : ℝ}
    (hX : X ≤ (l : ℂ) • (1 : Matrix N N ℂ)) :
    (Q.projMatrix * X).trace.re ≤ l * Module.finrank ℂ Q := by
  set P := Q.projMatrix
  have hY : ((l : ℂ) • (1 : Matrix N N ℂ) - X).PosSemidef := Matrix.le_iff.1 hX
  have h0 := (hY.conjTranspose_mul_mul_same P).trace_nonneg
  have hcyc : (Pᴴ * ((l : ℂ) • (1 : Matrix N N ℂ) - X) * P).trace =
      (l : ℂ) * (Module.finrank ℂ Q : ℂ) - (P * X).trace := by
    rw [Q.conjTranspose_projMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Q.projMatrix_mul_self, trace_sub, trace_smul,
      Q.trace_projMatrix, smul_eq_mul, trace_mul_cycle, Q.projMatrix_mul_self]
  rw [hcyc] at h0
  have h1 := (Complex.nonneg_iff.1 h0).1
  rw [Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  linarith

/-- **Convexity of the trace distance**: `δ(ρ, ∑_j p_j σ_j) ≤ ∑_j p_j δ(ρ, σ_j)` for Hermitian
matrices of equal trace. -/
theorem traceDistance_sum_smul_le {J : Type} [Fintype J] {ρ : Matrix N N ℂ}
    (hρ : ρ.IsHermitian) {σ : J → Matrix N N ℂ} (hσ : ∀ j, (σ j).IsHermitian)
    (ht : ∀ j, (σ j).trace = ρ.trace) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    traceDistance ρ (∑ j, (p j : ℂ) • σ j) ≤ ∑ j, p j * traceDistance ρ (σ j) := by
  set S := ∑ j, (p j : ℂ) • σ j
  have hS : S.IsHermitian := isHermitian_sum_ofReal_smul p hσ
  have hSt : ρ.trace = S.trace := by
    simp only [S, trace_sum, trace_smul, ht, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hp1, Complex.ofReal_one, one_mul]
  have hY := hρ.sub hS
  set P := hY.posPartSupportProj
  have hP0 : 0 ≤ P := nonneg_iff_posSemidef.2 hY.posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := hY.posPartSupportProj_le_one
  rw [← (re_trace_posPart_eq_traceDistance hρ hS hSt).1, ← hY.posPartSupportProj_mul_self]
  have hsplit : (P * (ρ - S)).trace.re = ∑ j, p j * ((P * ρ).trace.re - (P * σ j).trace.re) := by
    have hρsum : ρ = ∑ j, (p j : ℂ) • ρ := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]
    conv_lhs => rw [hρsum]
    simp only [S, ← Finset.sum_sub_distrib, ← smul_sub, Matrix.mul_sum, Matrix.mul_smul,
      trace_sum, trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, Matrix.mul_sub,
      trace_sub, Complex.sub_re]
  rw [hsplit]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (re_trace_mul_sub_le_traceDistance hρ (hσ j) (ht j).symm hP0 hP1) (hp j)

end Effects

/-! ### The rank bound -/

section RankBound

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J]

/-- **Few pure components cannot look spread out.** Let `τ = ∑_j w_j |χ_j⟩⟨χ_j|` be a state that
is a mixture of the pure states `χ_j`, and let `ω` be a state with `ω ≤ λ 1`. Then
`δ(τ, ω) ≥ 1 - λ |{j : w_j ≠ 0}|`: the projection onto the span of the `χ_j` with `w_j ≠ 0`
accepts `τ` with certainty and `ω` with probability at most `λ` times its rank. -/
theorem one_sub_mul_card_le_traceDistance (w : J → ℝ) (χ : J → N → ℂ)
    {ω : Matrix N N ℂ} (hωH : ω.IsHermitian) {l : ℝ} (hl : 0 ≤ l)
    (hωl : ω ≤ (l : ℂ) • (1 : Matrix N N ℂ))
    (htr : (∑ j, (w j : ℂ) • vecMulVec (χ j) (star (χ j))).trace = 1) (hωtr : ω.trace = 1) :
    1 - l * #{j | w j ≠ 0} ≤
      traceDistance (∑ j, (w j : ℂ) • vecMulVec (χ j) (star (χ j))) ω := by
  classical
  set τ := ∑ j, (w j : ℂ) • vecMulVec (χ j) (star (χ j))
  set S : Finset J := univ.filter fun j => w j ≠ 0
  set Q : Submodule ℂ (N → ℂ) := Submodule.span ℂ ((S.image χ : Finset (N → ℂ)) : Set (N → ℂ))
  set P := Q.projMatrix
  have hτH : τ.IsHermitian := isHermitian_sum_ofReal_smul w fun j => by
    unfold Matrix.IsHermitian
    rw [conjTranspose_vecMulVec, star_star]
  have hPτ : P * τ = τ := by
    simp only [τ, Matrix.mul_sum, Matrix.mul_smul, mul_vecMulVec]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : w j = 0
    · simp [hj]
    · have hmem : χ j ∈ Q := Submodule.subset_span (by
        simp only [S, coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨j, hj, rfl⟩)
      rw [Q.projMatrix_mulVec_of_mem hmem]
  have hfin : (Module.finrank ℂ Q : ℝ) ≤ #S := by
    have h1 := finrank_span_finset_le_card (R := ℂ) (S.image χ)
    have h2 := card_image_le (s := S) (f := χ)
    exact_mod_cast h1.trans h2
  have hhel := re_trace_mul_sub_le_traceDistance hτH hωH (htr.trans hωtr.symm)
    (projMatrix_nonneg Q) (projMatrix_le_one Q)
  rw [hPτ, htr, Complex.one_re] at hhel
  have hPω := re_trace_projMatrix_mul_le Q hωl
  have : l * (Module.finrank ℂ Q : ℝ) ≤ l * #S := mul_le_mul_of_nonneg_left hfin hl
  linarith

end RankBound

/-! ### Isometries -/

section Isometry

variable {m c : Type} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- For an isometry `V`, the complement `1 - V Vᴴ` of the range projection is a projection. -/
theorem conjTranspose_mul_one_sub {V : Matrix c m ℂ} (hV : Vᴴ * V = 1) :
    (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    show V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ by simp only [Matrix.mul_assoc], hV,
    Matrix.mul_one]
  abel

/-- The range projection of an isometry is at most the identity. -/
theorem posSemidef_one_sub_mul_conjTranspose {V : Matrix c m ℂ} (hV : Vᴴ * V = 1) :
    (1 - V * Vᴴ).PosSemidef := by
  rw [← conjTranspose_mul_one_sub hV]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq c] in
/-- The trace of `V Vᴴ` for an isometry `V` is the dimension of its domain. -/
theorem trace_mul_conjTranspose {V : Matrix c m ℂ} (hV : Vᴴ * V = 1) :
    (V * Vᴴ).trace = Fintype.card m := by
  rw [trace_mul_comm, hV, trace_one]

end Isometry

/-! ### Encryption with a reference system needs `2 log d` bits of key -/

section Reference

variable {m c A K : Type} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
  [Fintype A] [DecidableEq A] [Fintype K]

/-- The encrypted half of a maximally entangled state: the vector `(1 ⊗ V) (|Φ⁺⟩ ⊗ |α⟩)` of the
reference system `m` and the ciphertext `c`, for the encoding isometry `V` of the message
together with a private ancilla in the basis state `α`. -/
noncomputable def refVec (V : Matrix c (m × A) ℂ) (α : A) : m × c → ℂ :=
  fun p => BellPair.amp m * V p.2 (p.1, α)

/-- **The view of a distinguisher holding the reference**: Alice encrypts half of the maximally
entangled state `|Φ⁺⟩` of the message and the reference; the key `k` has probability `q k` and
selects the encoding isometry `V k`, which also takes a private ancilla in the maximally mixed
state (mixed encodings). -/
noncomputable def refCipher (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    Matrix (m × c) (m × c) ℂ :=
  ∑ j : K × A, ((q j.1 / Fintype.card A : ℝ) : ℂ) •
    vecMulVec (refVec (V j.1) j.2) (star (refVec (V j.1) j.2))

/-- **Eve's view of the ciphertext alone**: the encryption of the maximally mixed message,
`∑_k q_k V_k (1/d ⊗ 1/a) V_kᴴ`. -/
noncomputable def cipherAvg (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) : Matrix c c ℂ :=
  ∑ k, ((q k / (Fintype.card m * Fintype.card A) : ℝ) : ℂ) • (V k * (V k)ᴴ)

/-- The **decoupled** state: the reference maximally mixed and independent of the ciphertext. -/
noncomputable def decoupled (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    Matrix (m × c) (m × c) ℂ :=
  ((Fintype.card m : ℂ)⁻¹ • (1 : Matrix m m ℂ)) ⊗ₖ cipherAvg q V

omit [DecidableEq c] [Fintype A] in
/-- The encrypted half of `|Φ⁺⟩` is a unit vector. -/
theorem star_refVec_dotProduct_self [Nonempty m] {V : Matrix c (m × A) ℂ} (hV : Vᴴ * V = 1)
    (α : A) :
    star (refVec V α) ⬝ᵥ refVec V α = 1 := by
  classical
  have h : ∀ r : m, ∑ y : c, star (V y (r, α)) * V y (r, α) = 1 := fun r => by
    have := congrFun (congrFun hV (r, α)) (r, α)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [dotProduct, refVec, Pi.star_apply, star_mul', BellPair.star_amp,
    Fintype.sum_prod_type]
  have h2 : ∀ r : m, ∑ y : c, BellPair.amp m * star (V y (r, α)) * (BellPair.amp m * V y (r, α)) =
      BellPair.amp m * BellPair.amp m := fun r => by
    calc ∑ y : c, BellPair.amp m * star (V y (r, α)) * (BellPair.amp m * V y (r, α))
        = BellPair.amp m * BellPair.amp m * ∑ y : c, star (V y (r, α)) * V y (r, α) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ = BellPair.amp m * BellPair.amp m := by rw [h r, mul_one]
  simp only [h2, sum_const, card_univ, nsmul_eq_mul, BellPair.amp_mul_amp]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [DecidableEq m] [Fintype c] [DecidableEq c] [DecidableEq A] in
/-- **Eve's view is the reduced state**: tracing the reference out of `refCipher` leaves the
encryption of the maximally mixed message. -/
theorem partialTraceLeft_refCipher (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    partialTraceLeft (refCipher q V) = cipherAvg q V := by
  ext y y'
  simp only [partialTraceLeft_apply, refCipher, cipherAvg, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, refVec, Pi.star_apply, star_mul', BellPair.star_amp, smul_eq_mul,
    Matrix.mul_apply,
    conjTranspose_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun α _ => ?_
  have h := BellPair.amp_mul_amp (n := m)
  push_cast
  linear_combination ((q k : ℂ) / (Fintype.card A : ℂ) * (V k y (r, α) * star (V k y' (r, α)))) * h

omit [Fintype c] [DecidableEq c] [DecidableEq A] in
/-- The decoupled state is the mixture of the states `1/d ⊗ V_k (1/d ⊗ 1/a) V_kᴴ`. -/
theorem decoupled_eq (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    decoupled q V = ∑ k, ((q k / ((Fintype.card m : ℝ) ^ 2 * Fintype.card A) : ℝ) : ℂ) •
      ((1 : Matrix m m ℂ) ⊗ₖ (V k * (V k)ᴴ)) := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  simp only [decoupled, cipherAvg, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  split_ifs <;> ring

omit [Fintype c] [DecidableEq c] [DecidableEq A] in
theorem isHermitian_decoupled (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    (decoupled q V).IsHermitian := by
  rw [decoupled_eq]
  refine isHermitian_sum_ofReal_smul _ fun k => ?_
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **The decoupled state is spread out**: `ω ≤ (d² a)⁻¹ 1`. -/
theorem decoupled_le {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1) :
    decoupled q V ≤
      ((((Fintype.card m : ℝ) ^ 2 * Fintype.card A)⁻¹ : ℝ) : ℂ) • (1 : Matrix (m × c) _ ℂ) := by
  rw [Matrix.le_iff, decoupled_eq]
  have h1 : ((((Fintype.card m : ℝ) ^ 2 * Fintype.card A)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix (m × c) (m × c) ℂ) = ∑ k, ((q k / ((Fintype.card m : ℝ) ^ 2 *
        Fintype.card A) : ℝ) : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix c c ℂ)) := by
    rw [one_kronecker_one, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.sum_div, hq1,
      one_div]
  rw [h1, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun k _ => ?_
  rw [← smul_sub]
  have h2 : (1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix c c ℂ) - (1 : Matrix m m ℂ) ⊗ₖ (V k * (V k)ᴴ) =
      (1 : Matrix m m ℂ) ⊗ₖ (1 - V k * (V k)ᴴ) := by
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [h2]
  refine PosSemidef.smul (PosSemidef.one.kronecker (posSemidef_one_sub_mul_conjTranspose (hV k)))
    ?_
  exact Complex.zero_le_real.2 (div_nonneg (hq k) (by positivity))

omit [DecidableEq c] in
/-- The decoupled state has trace one. -/
theorem trace_decoupled [Nonempty m] [Nonempty A] {q : K → ℝ} (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1) : (decoupled q V).trace = 1 := by
  rw [decoupled_eq, trace_sum]
  simp only [trace_smul, trace_kronecker, trace_one, trace_mul_conjTranspose (hV _),
    Fintype.card_prod, smul_eq_mul]
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∀ k, ((q k / ((Fintype.card m : ℝ) ^ 2 * Fintype.card A) : ℝ) : ℂ) *
      ((Fintype.card m : ℂ) * ((Fintype.card m * Fintype.card A : ℕ) : ℂ)) = (q k : ℂ) := by
    intro k
    push_cast
    field_simp
  simp only [this]
  rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]

omit [DecidableEq c] in
/-- The encrypted half of `|Φ⁺⟩` has trace one. -/
theorem trace_refCipher [Nonempty m] [Nonempty A] {q : K → ℝ} (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1) : (refCipher q V).trace = 1 := by
  rw [refCipher, trace_sum]
  simp only [trace_smul, trace_vecMulVec, dotProduct_comm _ (star _),
    star_refVec_dotProduct_self (hV _), smul_eq_mul, mul_one, Fintype.sum_prod_type]
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∀ k, ∑ _α : A, ((q k / Fintype.card A : ℝ) : ℂ) = (q k : ℂ) := by
    intro k
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [this]
  rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]

/-- **Encrypting half of a maximally entangled state needs `2 log d` bits of key** (the approximate
form of Ambainis-Mosca-Tapp-de Wolf 2000; the key bound used by Barnum-Crépeau-Gottesman-Smith-Tapp
2002). Let the key `k` have probability `q k` and select an isometric encoding `V k` of the
message together with a private ancilla in the maximally mixed state (mixed encodings are
allowed). If the reference and the ciphertext of the encrypted half of `|Φ⁺⟩` are within trace
distance `δ` of the decoupled state (reference maximally mixed and independent of the
ciphertext), then the number of keys of positive probability is at least `(1 - δ) d²`. The
private ancilla does not help: the bound does not depend on its dimension. -/
theorem one_sub_mul_card_sq_le_card_key [Nonempty m] [Nonempty A] {q : K → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) {V : K → Matrix c (m × A) ℂ}
    (hV : ∀ k, (V k)ᴴ * V k = 1) {δ : ℝ}
    (hδ : traceDistance (refCipher q V) (decoupled q V) ≤ δ) :
    (1 - δ) * (Fintype.card m : ℝ) ^ 2 ≤ #{k | q k ≠ 0} := by
  classical
  have hm : (0 : ℝ) < (Fintype.card m : ℝ) ^ 2 := by positivity
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcore := one_sub_mul_card_le_traceDistance (J := K × A)
    (fun j => q j.1 / Fintype.card A) (fun j => refVec (V j.1) j.2) (isHermitian_decoupled q V)
    (by positivity) (decoupled_le hq hq1 hV) (trace_refCipher hq1 hV) (trace_decoupled hq1 hV)
  have hcard : #{j : K × A | q j.1 / Fintype.card A ≠ 0} = #{k | q k ≠ 0} * Fintype.card A := by
    rw [← card_univ (α := A), ← card_product]
    congr 1
    ext ⟨k, α⟩
    simp [hA.ne']
  rw [hcard] at hcore
  change 1 - _ ≤ traceDistance (refCipher q V) (decoupled q V) at hcore
  have h1 : (((Fintype.card m : ℝ) ^ 2 * Fintype.card A)⁻¹ : ℝ) *
      ((#{k | q k ≠ 0} * Fintype.card A : ℕ) : ℝ) = #{k | q k ≠ 0} / (Fintype.card m : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [h1] at hcore
  have h2 : 1 - δ ≤ #{k | q k ≠ 0} / (Fintype.card m : ℝ) ^ 2 := by linarith
  exact (le_div_iff₀ hm).1 h2

/-- **For `n` qubits, `2 n` bits of key**: `(1 - δ) 4^n` keys are necessary. -/
theorem one_sub_mul_four_pow_le_card_key {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty A]
    {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c ((ι → F2) × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1) {δ : ℝ}
    (hδ : traceDistance (refCipher q V) (decoupled q V) ≤ δ) :
    (1 - δ) * (4 : ℝ) ^ Fintype.card ι ≤ #{k | q k ≠ 0} := by
  have h := one_sub_mul_card_sq_le_card_key hq hq1 hV hδ
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm _ 2,
    pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num] at h
  exact h

end Reference

/-! ### Authentication against arbitrary attacks hides the message -/

section Channel

variable {K m c : Type} [Fintype K] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- The probability, averaged over the uniformly random key, that Bob **accepts a damaged
message** after an arbitrary attack: a quantum channel `Att` on the ciphertext, given by its
Kraus operators (Eve may entangle the ciphertext with her own systems; her Kraus operators
describe the effect on the ciphertext). -/
noncomputable def channelAcceptDamaged (V : K → Matrix c m ℂ) (Att : KrausFamily c c)
    (ψ : m → ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ κ, ((V κ * (1 - vecMulVec ψ (star ψ)) * (V κ)ᴴ) *
    Att.map (vecMulVec (V κ *ᵥ ψ) (star (V κ *ᵥ ψ)))).trace.re

omit [DecidableEq c] in
/-- A unitary attack is the channel with the single Kraus operator `U`. -/
theorem unitaryAcceptDamaged_eq (V : K → Matrix c m ℂ) (U : Matrix c c ℂ) (ψ : m → ℂ) :
    unitaryAcceptDamaged V U ψ = channelAcceptDamaged V (KrausFamily.single U) ψ := by
  simp only [unitaryAcceptDamaged, channelAcceptDamaged, KrausFamily.map_single]

/-- **Authentication against arbitrary attacks requires encryption** (Barnum-Crépeau-Gottesman-
Smith-Tapp 2002). If, against every quantum channel `Att` of the adversary and for every
message, the probability of accepting a damaged message is at most `ε`, then the ciphertexts of
any two orthogonal messages, averaged over the key, are within trace distance `√ε`. -/
theorem traceDistance_cipherState_le_of_channel [Nonempty K] {V : K → Matrix c m ℂ}
    (hV : ∀ κ, (V κ)ᴴ * V κ = 1) {ε : ℝ}
    (hsec : ∀ Att : KrausFamily c c, Att.IsTP → ∀ χ : m → ℂ, star χ ⬝ᵥ χ = 1 →
      channelAcceptDamaged V Att χ ≤ ε)
    {ψ φ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) (hψφ : star ψ ⬝ᵥ φ = 0) :
    traceDistance (cipherState V ψ) (cipherState V φ) ≤ √ε :=
  traceDistance_cipherState_le hV (fun U hU _ χ hχ => by
    rw [unitaryAcceptDamaged_eq]
    exact hsec _ (KrausFamily.isTP_iff_effect_eq_one.2 (by rw [KrausFamily.effect_single, hU]))
      χ hχ) hψ hφ hψφ

omit [DecidableEq m] [Fintype c] [DecidableEq c] in
/-- The averaged ciphertext is Hermitian. -/
theorem isHermitian_cipherState (V : K → Matrix c m ℂ) (ψ : m → ℂ) :
    (cipherState V ψ).IsHermitian := by
  unfold Matrix.IsHermitian cipherState
  rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [conjTranspose_vecMulVec, star_star]

omit [DecidableEq c] in
/-- The averaged ciphertext of a unit vector has trace one. -/
theorem trace_cipherState [Nonempty K] {V : K → Matrix c m ℂ} (hV : ∀ κ, (V κ)ᴴ * V κ = 1)
    {ψ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : (cipherState V ψ).trace = 1 := by
  rw [cipherState, trace_smul, trace_sum]
  simp only [trace_vecMulVec, dotProduct_comm _ (star _),
    star_mulVec_dotProduct_mulVec_of_isometry (hV _), hψ, sum_const, card_univ, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The ciphertext of the maximally mixed message**: the average of the ciphertexts of the
basis messages. -/
noncomputable def mixedCipher (V : K → Matrix c m ℂ) : Matrix c c ℂ :=
  ∑ j : m, (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) • cipherState V (Pi.single j 1)

omit [Fintype c] [DecidableEq c] in
theorem mixedCipher_eq (V : K → Matrix c m ℂ) :
    mixedCipher V = ∑ κ, (((Fintype.card K : ℝ)⁻¹ * (Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) •
      (V κ * (V κ)ᴴ) := by
  ext y y'
  simp only [mixedCipher, cipherState, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply, mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

omit [Fintype c] [DecidableEq c] in
theorem isHermitian_mixedCipher (V : K → Matrix c m ℂ) : (mixedCipher V).IsHermitian := by
  rw [mixedCipher_eq]
  refine isHermitian_sum_ofReal_smul _ fun κ => ?_
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The ciphertext of the maximally mixed message is spread out: `σ ≤ d⁻¹ 1`. -/
theorem mixedCipher_le [Nonempty K] {V : K → Matrix c m ℂ} (hV : ∀ κ, (V κ)ᴴ * V κ = 1) :
    mixedCipher V ≤ (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix c c ℂ) := by
  rw [Matrix.le_iff, mixedCipher_eq]
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix c c ℂ) =
      ∑ κ : K, (((Fintype.card K : ℝ)⁻¹ * (Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) •
        (1 : Matrix c c ℂ) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hK, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun κ _ => ?_
  rw [← smul_sub]
  exact (posSemidef_one_sub_mul_conjTranspose (hV κ)).smul
    (Complex.zero_le_real.2 (by positivity))

omit [DecidableEq c] in
theorem trace_mixedCipher [Nonempty K] [Nonempty m] {V : K → Matrix c m ℂ}
    (hV : ∀ κ, (V κ)ᴴ * V κ = 1) : (mixedCipher V).trace = 1 := by
  rw [mixedCipher_eq, trace_sum]
  simp only [trace_smul, trace_mul_conjTranspose (hV _), smul_eq_mul, sum_const, card_univ,
    nsmul_eq_mul]
  have hK : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  field_simp

/-- The trace distance of a matrix to itself is zero. -/
theorem traceDistance_self_eq_zero {N : Type} [Fintype N] [DecidableEq N] (ρ : Matrix N N ℂ) :
    traceDistance ρ ρ = 0 := by
  simp [traceDistance]

/-- **Authentication makes every basis message look maximally mixed.** If the scheme
authenticates with error `ε` against unitary attacks, the ciphertext of a basis message is within
trace distance `√ε` of the ciphertext of the maximally mixed message. -/
theorem traceDistance_cipherState_mixedCipher_le [Nonempty K] {V : K → Matrix c m ℂ}
    (hV : ∀ κ, (V κ)ᴴ * V κ = 1) {ε : ℝ}
    (hsec : ∀ U : Matrix c c ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ χ : m → ℂ, star χ ⬝ᵥ χ = 1 →
      unitaryAcceptDamaged V U χ ≤ ε) (j₀ : m) :
    traceDistance (cipherState V (Pi.single j₀ 1)) (mixedCipher V) ≤ √ε := by
  have hunit : ∀ j : m, star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single j 1 = 1 := fun j => by
    simp [dotProduct, Pi.single_apply]
  have hm : (Fintype.card m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j₀⟩).ne'
  have hconv := traceDistance_sum_smul_le (isHermitian_cipherState V (Pi.single j₀ 1))
    (fun j => isHermitian_cipherState V (Pi.single j 1))
    (fun j => (trace_cipherState hV (hunit j)).trans (trace_cipherState hV (hunit j₀)).symm)
    (p := fun _ => (Fintype.card m : ℝ)⁻¹) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm])
  refine hconv.trans ?_
  have hterm : ∀ j : m, traceDistance (cipherState V (Pi.single j₀ 1))
      (cipherState V (Pi.single j 1)) ≤ √ε := by
    intro j
    by_cases hj : j = j₀
    · rw [hj, traceDistance_self_eq_zero]
      exact Real.sqrt_nonneg _
    · refine traceDistance_cipherState_le hV hsec (hunit j₀) (hunit j) ?_
      simpa [dotProduct, Pi.single_apply] using hj
  calc ∑ j : m, (Fintype.card m : ℝ)⁻¹ * traceDistance (cipherState V (Pi.single j₀ 1))
        (cipherState V (Pi.single j 1))
      ≤ ∑ _j : m, (Fintype.card m : ℝ)⁻¹ * √ε :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (by positivity)
    _ = √ε := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- **Key length of quantum authentication from the hiding of basis messages.** A scheme with
uniformly random key and isometric encodings that authenticates `d`-dimensional messages with
error `ε` against unitary attacks has at least `(1 - √ε) d` keys: the ciphertext of a basis
message has rank at most `|K|`, while it must be `√ε`-close to the ciphertext of the maximally
mixed message, which is spread out (`σ ≤ d⁻¹ 1`). For `n` qubits this is `n + log (1 - √ε)`
bits; the `2 n`-bit bound needs privacy against a distinguisher holding a reference system
entangled with the message (`QAuth.one_sub_mul_card_sq_le_card_key`). -/
theorem one_sub_sqrt_mul_card_le_card_key [Nonempty K] [Nonempty m] {V : K → Matrix c m ℂ}
    (hV : ∀ κ, (V κ)ᴴ * V κ = 1) {ε : ℝ}
    (hsec : ∀ U : Matrix c c ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ χ : m → ℂ, star χ ⬝ᵥ χ = 1 →
      unitaryAcceptDamaged V U χ ≤ ε) :
    (1 - √ε) * Fintype.card m ≤ Fintype.card K := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty m)
  have hunit : star (Pi.single j₀ (1 : ℂ)) ⬝ᵥ Pi.single j₀ 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmpos : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hform : cipherState V (Pi.single j₀ 1) = ∑ κ, (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) •
      vecMulVec (V κ *ᵥ Pi.single j₀ 1) (star (V κ *ᵥ Pi.single j₀ 1)) := by
    rw [cipherState, Finset.smul_sum]
    push_cast
    rfl
  have hcore := one_sub_mul_card_le_traceDistance (J := K) (fun _ => (Fintype.card K : ℝ)⁻¹)
    (fun κ => V κ *ᵥ Pi.single j₀ 1) (isHermitian_mixedCipher V) (by positivity)
    (mixedCipher_le hV) (by rw [← hform]; exact trace_cipherState hV hunit)
    (trace_mixedCipher hV)
  rw [← hform] at hcore
  have hcard : #{κ : K | (Fintype.card K : ℝ)⁻¹ ≠ 0} = Fintype.card K := by
    rw [Finset.filter_true_of_mem fun κ _ => inv_ne_zero hK, card_univ]
  rw [hcard] at hcore
  have h1 := hcore.trans (traceDistance_cipherState_mixedCipher_le hV hsec j₀)
  have h2 : 1 - √ε ≤ Fintype.card K / (Fintype.card m : ℝ) := by
    rw [div_eq_inv_mul]
    linarith
  exact (le_div_iff₀ hmpos).1 h2

/-- **The triangle inequality for the trace distance** of Hermitian matrices of equal trace. -/
theorem traceDistance_le_add {N : Type} [Fintype N] [DecidableEq N] {ρ σ χ : Matrix N N ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hχ : χ.IsHermitian) (hρσ : ρ.trace = σ.trace)
    (hχσ : χ.trace = σ.trace) :
    traceDistance ρ σ ≤ traceDistance ρ χ + traceDistance χ σ := by
  have hY := hρ.sub hσ
  set P := hY.posPartSupportProj
  have hP0 : 0 ≤ P := nonneg_iff_posSemidef.2 hY.posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := hY.posPartSupportProj_le_one
  rw [← (re_trace_posPart_eq_traceDistance hρ hσ hρσ).1, ← hY.posPartSupportProj_mul_self,
    Matrix.mul_sub, trace_sub, Complex.sub_re]
  have h1 := re_trace_mul_sub_le_traceDistance hρ hχ (hρσ.trans hχσ.symm) hP0 hP1
  have h2 := re_trace_mul_sub_le_traceDistance hχ hσ hχσ hP0 hP1
  linarith

/-- In dimension at least three, any two vectors have a common orthogonal unit vector. -/
theorem exists_unit_orthogonal {N : Type} [Fintype N] (hN : 3 ≤ Fintype.card N)
    (ψ φ : N → ℂ) : ∃ χ : N → ℂ, star χ ⬝ᵥ χ = 1 ∧ star ψ ⬝ᵥ χ = 0 ∧ star φ ⬝ᵥ χ = 0 := by
  classical
  set A : Matrix (Fin 2) N ℂ := Matrix.of ![star ψ, star φ]
  have hrank := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range A.mulVecLin)
    simpa using this
  rw [Module.finrank_fintype_fun_eq_card] at hrank
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrank
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hAx : A *ᵥ x = 0 := hx
  have hψx : star ψ ⬝ᵥ x = 0 := congrFun hAx 0
  have hφx : star φ ⬝ᵥ x = 0 := congrFun hAx 1
  have hs0 : 0 ≤ star x ⬝ᵥ x := star_dotProduct_self_nonneg x
  have hsne : star x ⬝ᵥ x ≠ 0 := fun h => hx0 (star_dotProduct_self_eq_zero.1 h)
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hs0
  set r := (star x ⬝ᵥ x).re
  have hs : star x ⬝ᵥ x = (r : ℂ) := Complex.ext rfl (by simp [← him])
  have hr0 : 0 < r := by
    rcases hre.eq_or_lt with h | h
    · exact absurd (by rw [hs, ← h, Complex.ofReal_zero]) hsne
    · exact h
  refine ⟨((√r)⁻¹ : ℂ) • x, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hs, smul_eq_mul, smul_eq_mul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : (√r : ℂ) * √r = r := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]
    have hne : (√r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr0).ne'
    rw [← hsq]
    field_simp
  · rw [dotProduct_smul, hψx, smul_zero]
  · rw [dotProduct_smul, hφx, smul_zero]

/-- **Authentication hides every message** (all pairs, not only orthogonal ones). If the scheme
authenticates `d ≥ 3` dimensional messages with error `ε` against unitary attacks, the averaged
ciphertexts of any two messages are within trace distance `2 √ε`: compare both with a message
orthogonal to them. -/
theorem traceDistance_cipherState_le_two_mul_sqrt [Nonempty K] (hm : 3 ≤ Fintype.card m)
    {V : K → Matrix c m ℂ} (hV : ∀ κ, (V κ)ᴴ * V κ = 1) {ε : ℝ}
    (hsec : ∀ U : Matrix c c ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ χ : m → ℂ, star χ ⬝ᵥ χ = 1 →
      unitaryAcceptDamaged V U χ ≤ ε)
    {ψ φ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    traceDistance (cipherState V ψ) (cipherState V φ) ≤ 2 * √ε := by
  obtain ⟨χ, hχ, hψχ, hφχ⟩ := exists_unit_orthogonal hm ψ φ
  have hχφ : star χ ⬝ᵥ φ = 0 := by rw [star_dotProduct, hφχ, star_zero]
  have h1 := traceDistance_cipherState_le hV hsec hψ hχ hψχ
  have h2 := traceDistance_cipherState_le hV hsec hχ hφ hχφ
  have htri := traceDistance_le_add (isHermitian_cipherState V ψ) (isHermitian_cipherState V φ)
    (isHermitian_cipherState V χ)
    ((trace_cipherState hV hψ).trans (trace_cipherState hV hφ).symm)
    ((trace_cipherState hV hχ).trans (trace_cipherState hV hφ).symm)
  linarith

end Channel

end QAuth
