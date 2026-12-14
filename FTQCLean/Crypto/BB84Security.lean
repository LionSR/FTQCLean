/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84Classical
import FTQCLean.Quantum.EntanglementDistillation
import QICLean.ManyBody.Sites.Product.ProductFamily
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.Analysis.TraceNorm.PureStateTraceDistance

/-!
# Security of BB84: fidelity of the distilled pairs and Eve's information

This file proves the quantum half of the Shor-Preskill security proof of BB84, in the language of
density matrices and trace distance. The classical half (parameter estimation, random CSS codes
and the key rate `1 - 2 H(δ)`) is `FTQCLean.Crypto.BB84Classical`.

**Trace distance contracts under channels** (`KrausFamily.traceDistance_map_le`). For a
trace-preserving Kraus family `K` and Hermitian `ρ`, `σ` of equal trace,
`δ(K ρ, K σ) ≤ δ(ρ, σ)`: the positive-part projection `P` of `K ρ - K σ` pulls back to the effect
`K†(P)`, with `0 ≤ K†(P) ≤ 1`.

**Distillation sees only the Bell-basis statistics** (`BB84.sum_mem_hat_hashingOutput_eq`). The
one-way distillation protocol of a stabilizer code (`BellPair.hashingOutput`: bilateral
measurement of the generators, then Bob's Pauli correction) applied to an *arbitrary* state `ρ`
of the pairs, not necessarily Bell-diagonal, has fidelity (weight on the Bell states with labels
in `Ŝ`) equal to the decoding success probability for the Pauli error distribution
`p_v = ⟨Φ_v| ρ |Φ_v⟩` given by the diagonal of `ρ` in the Bell basis. The off-diagonal Bell
coherences created by Eve do not matter; this is why only the bit and phase error statistics need
to be estimated (Lo-Chau 1999, Shor-Preskill 2000). The library's
`BellPair.sum_mem_hat_hashingOutput` is the Bell-diagonal special case.

**Fidelity bounds Eve's information** (`BB84.traceDistance_keyMeasurement_le`). Let `Ψ` be a pure
state of Alice's and Bob's key registers `κ × κ` and Eve's system `E` (Eve may be assumed to
hold a purification), and let `F = ⟨Φ⁺| tr_E |Ψ⟩⟨Ψ| |Φ⁺⟩` be the fidelity of Alice and Bob's state
with the maximally entangled state. After Alice and Bob measure their registers in the
computational basis, the joint state of the two keys and Eve is within trace distance `√(1 - F)`
of `κ_ideal ⊗ ω_E`, where `κ_ideal = |κ|⁻¹ ∑_a |a a⟩⟨a a|` is a uniformly random key shared
perfectly by Alice and Bob and `ω_E` is a state of Eve **independent of the key**. This is the
fidelity argument of Lo-Chau and Shor-Preskill, in the trace-distance form of composable
security; the reduced statement for Eve's view follows by the partial trace
(`Matrix.traceDistance_partialTraceRight_le`).

**End to end** (`BB84.average_trace_sub_fidelity_le`, `BB84.bb84_security`). Combining with
`BB84.average_passes_not_decodes_le`: the probability that the test passes and the CSS
distillation output is not the ideal Bell state, averaged over the roles and the random CSS code,
is at most `2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`. The link between
the quantum state and the classical Bell-label statistics is the hypothesis that the Bell-basis
weights of the post-test state of the key pairs are the passing marginals of the Bell-label law
`P`; this holds because every test measurement is diagonal in the Bell basis (`BellPair`), and its
derivation from the tensor-product structure of the `3 N` pairs is not formalized here.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* H.-K. Lo, H. F. Chau, *Unconditional security of quantum key distribution over arbitrarily long
  distances*, Science 283, 2050 (1999).
* C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters, *Mixed-state entanglement and
  quantum error correction*, Phys. Rev. A 54 (1996) 3824.
* M. Wolf, *Quantum Channels & Operations: Guided Tour* (2012), Theorem 8.16 (contractivity).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.1
  (title only).

## Main definitions

* `BB84.keyProj`, `BB84.keyMeasurement κ E`: Alice and Bob measure their key registers.
* `BB84.idealKey κ`: the uniform perfectly correlated key.
* `BB84.eveVec Ψ`: Eve's (unnormalized) state conditioned on `|Φ⁺⟩`.
* `BB84.checks`, `BB84.decTable`: the syndrome measurement and decoding table of the random CSS
  code.

## Main statements

* `KrausFamily.isHermitian_map`, `KrausFamily.traceDistance_map_le`.
* `HermitianErrorBasis.conjTranspose_mulVec_bellVec`,
  `BB84.star_pauliBell_dotProduct_hashingOutput_mulVec`, `BB84.sum_mem_hat_hashingOutput_eq`.
* `BB84.star_phiPlus_partialTraceRight`, `BB84.keyMeasurement_map_phiPlus`,
  `BB84.traceDistance_keyMeasurement_le`, `BB84.traceDistance_keyMeasurement_le_sqrt`.
* `BB84.checks_isGeneratedBy`, `BB84.decTable_sympSyndrome`, `BB84.trace_sub_fidelity_le`,
  `BB84.average_trace_sub_fidelity_le`, `BB84.bb84_security`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Trace distance contracts under channels -/

namespace KrausFamily

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- A Kraus family maps Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_map (K : KrausFamily α β) {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    (K.map ρ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [map_apply, conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]

/-- **Trace distance contracts under quantum channels** (Wolf, Theorem 8.16): for a
trace-preserving Kraus family and Hermitian matrices of equal trace,
`δ(K ρ, K σ) ≤ δ(ρ, σ)`. -/
theorem traceDistance_map_le (K : KrausFamily α β) (hK : K.IsTP) {ρ σ : Matrix α α ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (ht : ρ.trace = σ.trace) :
    traceDistance (K.map ρ) (K.map σ) ≤ traceDistance ρ σ := by
  have hKρ := K.isHermitian_map hρ
  have hKσ := K.isHermitian_map hσ
  have hKt : (K.map ρ).trace = (K.map σ).trace := by rw [trace_map hK, trace_map hK, ht]
  have hY := hKρ.sub hKσ
  set P := hY.posPartSupportProj
  have hP0 : P.PosSemidef := hY.posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := hY.posPartSupportProj_le_one
  set E := K.adjoint.map P
  have hadj1 : K.adjoint.map 1 = 1 := by
    rw [map_apply]
    simp only [adjoint, conjTranspose_conjTranspose, Matrix.mul_one]
    exact hK
  have hE0 : 0 ≤ E := nonneg_iff_posSemidef.2 (K.adjoint.map_posSemidef hP0)
  have hE1 : E ≤ 1 := by
    rw [Matrix.le_iff] at hP1 ⊢
    have : 1 - E = K.adjoint.map (1 - P) := by rw [map_sub, hadj1]
    rw [this]
    exact K.adjoint.map_posSemidef hP1
  rw [← (re_trace_posPart_eq_traceDistance hKρ hKσ hKt).1, ← hY.posPartSupportProj_mul_self]
  have : (P * (K.map ρ - K.map σ)).trace = (E * ρ).trace - (E * σ).trace := by
    rw [trace_mul_comm, ← map_sub, trace_map_mul, trace_mul_comm, Matrix.mul_sub, trace_sub]
  rw [this, Complex.sub_re]
  exact re_trace_mul_sub_le_traceDistance hρ hσ ht hE0 hE1

end KrausFamily

/-! ### Distillation sees only the Bell-basis statistics -/

namespace HermitianErrorBasis

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

/-- Every vector is expanded in the Bell basis: `w = ∑_v ⟨Φ_v|w⟩ |Φ_v⟩`. -/
theorem eq_sum_bellVec [Nonempty n] (w : n × n → ℂ) :
    w = ∑ v, (star (F.bellVec v) ⬝ᵥ w) • F.bellVec v := by
  conv_lhs => rw [← Matrix.one_mulVec w, ← F.sum_vecMulVec_bellVec]
  rw [Matrix.sum_mulVec]
  simp only [vecMulVec_mulVec, op_smul_eq_smul]

/-- If the Bell states are eigenvectors of `A`, they are eigenvectors of `Aᴴ` with the conjugate
eigenvalues. -/
theorem conjTranspose_mulVec_bellVec [Nonempty n] {A : Matrix (n × n) (n × n) ℂ} {c : V → ℂ}
    (hA : ∀ v, A *ᵥ F.bellVec v = c v • F.bellVec v) (v : V) :
    Aᴴ *ᵥ F.bellVec v = star (c v) • F.bellVec v := by
  rw [F.eq_sum_bellVec (Aᴴ *ᵥ F.bellVec v)]
  have hc : ∀ x, star (F.bellVec x) ⬝ᵥ (Aᴴ *ᵥ F.bellVec v) = if x = v then star (c v) else 0 := by
    intro x
    rw [dotProduct_mulVec, ← conjTranspose_conjTranspose A, ← star_mulVec,
      conjTranspose_conjTranspose, hA x, star_smul, smul_dotProduct, F.star_bellVec_dotProduct,
      smul_eq_mul]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  simp only [hc, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end HermitianErrorBasis

namespace BB84

open BellPair HermitianErrorBasis

section Distillation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bilateral syndrome projector is diagonal in the Bell basis, and so is its adjoint. -/
theorem conjTranspose_syndromeProj_mulVec_pauliBell {r : ℕ} (M : Fin r → Pauli ι)
    (s : Fin r → F2) (v : Symp ι F2) :
    (syndromeProj M s)ᴴ *ᵥ pauliBell v =
      (if StabCode.sympSyndrome M v = s then (1 : ℂ) else 0) • pauliBell v := by
  have hA : ∀ w, syndromeProj M s *ᵥ (Pauli.hermBasis ι).bellVec w =
      (if StabCode.sympSyndrome M w = s then (1 : ℂ) else 0) • (Pauli.hermBasis ι).bellVec w := by
    intro w
    have h := syndromeProj_mulVec_pauliBell M s w
    simp only [pauliBell] at h
    rw [h]
    split_ifs <;> simp
  rw [pauliBell, (Pauli.hermBasis ι).conjTranspose_mulVec_bellVec hA v]
  split_ifs <;> simp

/-- Bob's Pauli correction is Hermitian. -/
theorem conjTranspose_one_kronecker_herm (q : Symp ι F2) :
    ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Pauli.toMatrix (Pauli.herm q))ᴴ =
      (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Pauli.toMatrix (Pauli.herm q) := by
  rw [conjTranspose_kronecker, conjTranspose_one, (Pauli.isHermitian_toMatrix_herm q).eq]

/-- **One branch of the distillation protocol in the Bell basis.** For the syndrome outcome `s`
and Bob's correction `σ_q`, the weight of the output on the Bell state `|Φ_x⟩` is the diagonal
Bell weight of the input at the label `q + x`, if that label has syndrome `s`. -/
theorem star_pauliBell_dotProduct_branch_mulVec {r : ℕ} (M : Fin r → Pauli ι) (q : Symp ι F2)
    (s : Fin r → F2) (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ)
    (x : Symp ι F2) :
    star (pauliBell x) ⬝ᵥ (((1 ⊗ₖ Pauli.toMatrix (Pauli.herm q)) *
        (syndromeProj M s * ρ * (syndromeProj M s)ᴴ) *
        (1 ⊗ₖ Pauli.toMatrix (Pauli.herm q))ᴴ) *ᵥ pauliBell x) =
      if StabCode.sympSyndrome M (q + x) = s then
        star (pauliBell (q + x)) ⬝ᵥ (ρ *ᵥ pauliBell (q + x)) else 0 := by
  set B := (1 ⊗ₖ Pauli.toMatrix (Pauli.herm q)) * syndromeProj M s
  have hB : (1 ⊗ₖ Pauli.toMatrix (Pauli.herm q)) * (syndromeProj M s * ρ * (syndromeProj M s)ᴴ) *
      (1 ⊗ₖ Pauli.toMatrix (Pauli.herm q))ᴴ = B * ρ * Bᴴ := by
    simp only [B, conjTranspose_mul, Matrix.mul_assoc]
  have hgen : ∀ w : (ι → F2) × (ι → F2) → ℂ,
      star w ⬝ᵥ ((B * ρ * Bᴴ) *ᵥ w) = star (Bᴴ *ᵥ w) ⬝ᵥ (ρ *ᵥ (Bᴴ *ᵥ w)) := by
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      conjTranspose_conjTranspose]
  obtain ⟨k, hk⟩ := exists_one_kronecker_mulVec_pauliBell q x
  have hBx : Bᴴ *ᵥ pauliBell x = (Complex.I ^ k *
      (if StabCode.sympSyndrome M (q + x) = s then (1 : ℂ) else 0)) • pauliBell (q + x) := by
    simp only [B, conjTranspose_mul, ← mulVec_mulVec, conjTranspose_one_kronecker_herm, hk,
      mulVec_smul, conjTranspose_syndromeProj_mulVec_pauliBell, smul_smul]
  rw [hB, hgen, hBx, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  have hI := star_I_pow_mul_self k
  split_ifs
  · rw [mul_one, hI, one_mul]
  · simp

/-- **The output weight of the distillation protocol on a Bell state** depends only on the diagonal
Bell weights of the input: it is the sum over the syndromes `s` of the weight of the label
`Q s + x`, when that label has syndrome `s`. -/
theorem star_pauliBell_dotProduct_hashingOutput_mulVec {r : ℕ} (M : Fin r → Pauli ι)
    (Q : (Fin r → F2) → Symp ι F2) (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ)
    (x : Symp ι F2) :
    star (pauliBell x) ⬝ᵥ (hashingOutput M Q ρ *ᵥ pauliBell x) =
      ∑ s, if StabCode.sympSyndrome M (Q s + x) = s then
        star (pauliBell (Q s + x)) ⬝ᵥ (ρ *ᵥ pauliBell (Q s + x)) else 0 := by
  rw [hashingOutput, Matrix.sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun s _ => star_pauliBell_dotProduct_branch_mulVec M (Q s) s ρ x

open Classical in
/-- **Distillation from an arbitrary state** (Lo-Chau 1999, Shor-Preskill 2000). For every
Hermitian state `ρ` of the pairs, Bell-diagonal or not, the fidelity of the one-way distillation
protocol of a stabilizer code (the weight of the output on the Bell states with labels in `Ŝ`) is
the decoding success probability for the Pauli error distribution `p_v = ⟨Φ_v| ρ |Φ_v⟩`, the
diagonal of `ρ` in the Bell basis. -/
theorem sum_mem_hat_hashingOutput_eq (S : StabCode ι) {r : ℕ} (M : Fin r → Pauli ι)
    (Q : (Fin r → F2) → Symp ι F2)
    {ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ} (hρ : ρ.IsHermitian) :
    (∑ x, if x ∈ S.hat then star (pauliBell x) ⬝ᵥ (hashingOutput M Q ρ *ᵥ pauliBell x)
      else 0) =
      (CosetDecoding.succProb S.hat.toAddSubgroup (StabCode.sympSyndrome M)
        (fun v => (star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v)).re) Q : ℂ) := by
  set p : Symp ι F2 → ℝ := fun v => (star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v)).re
  have hreal : ∀ v, star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v) = (p v : ℂ) := by
    intro v
    have hs : star (star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v)) =
        star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v) := by
      rw [← star_dotProduct, star_mulVec, hρ.eq, ← dotProduct_mulVec]
    exact (Complex.conj_eq_iff_re.1 hs).symm
  rw [← sum_mem_hat_hashingOutput S M Q p]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [star_pauliBell_dotProduct_hashingOutput_mulVec,
      star_pauliBell_dotProduct_hashingOutput_mulVec]
    refine sum_congr rfl fun s _ => ?_
    rw [pauliBell, star_bellVec_dotProduct_bellDiag_mulVec]
    simp only [↓reduceIte]
    rw [← hreal]
  · rfl

end Distillation

/-! ### Fidelity bounds Eve's information -/

section KeySecurity

/-- `⟨x|x⟩` is the sum of the squared moduli. -/
theorem star_dotProduct_self_eq {n : Type} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- A vector with `⟨x|x⟩ = 1` is a unit vector of the Euclidean space. -/
theorem norm_toLp_eq_one {n : Type} [Fintype n] {x : n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ = 1 := by
  have h2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := congrArg Complex.re ((star_dotProduct_self_eq x).symm.trans hx)
    rw [Complex.ofReal_re, Complex.one_re] at h
    exact h
  have h0 := norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ n)
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ - 1)]

variable {κ E : Type} [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]

/-- The projector onto the outcome `ab` of Alice's and Bob's key registers, with the identity on
Eve's system. -/
def keyProj (ab : κ × κ) : Matrix ((κ × κ) × E) ((κ × κ) × E) ℂ :=
  diagonal fun p => if p.1 = ab then 1 else 0

variable (κ E) in
/-- **The key measurement**: Alice and Bob measure their key registers in the computational basis
and keep the outcomes; Eve's system is left alone. -/
def keyMeasurement : KrausFamily ((κ × κ) × E) ((κ × κ) × E) :=
  ⟨κ × κ, keyProj⟩

/-- The key measurement removes the coherences between different key outcomes. -/
theorem keyMeasurement_map_apply (X : Matrix ((κ × κ) × E) ((κ × κ) × E) ℂ)
    (p q : (κ × κ) × E) :
    (keyMeasurement κ E).map X p q = if p.1 = q.1 then X p q else 0 := by
  rw [KrausFamily.map_apply]
  change (∑ ab : κ × κ,
    (keyProj ab * X * (keyProj ab)ᴴ : Matrix ((κ × κ) × E) ((κ × κ) × E) ℂ)) p q = _
  rw [Matrix.sum_apply]
  simp only [keyProj, diagonal_conjTranspose, diagonal_mul, mul_diagonal]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hp : p.1 = b
    · have : q.1 ≠ b := fun hq => h (hp.trans hq.symm)
      simp [hp, this]
    · simp [hp]

/-- The key measurement is a quantum channel. -/
theorem isTP_keyMeasurement : (keyMeasurement κ E).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ ab : κ × κ, (keyProj ab)ᴴ * keyProj ab = (1 : Matrix ((κ × κ) × E) _ ℂ)
  ext p q
  simp only [keyProj, diagonal_conjTranspose, diagonal_mul_diagonal,
    Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : p = q
  · simp [h]
  · simp [h]

variable (κ) in
/-- **The ideal key**: a uniformly random key `a`, held identically by Alice and Bob,
`|κ|⁻¹ ∑_a |a a⟩⟨a a|`. -/
noncomputable def idealKey : Matrix (κ × κ) (κ × κ) ℂ :=
  diagonal fun ab => if ab.1 = ab.2 then (Fintype.card κ : ℂ)⁻¹ else 0

/-- Measuring the key registers of `|Φ⁺⟩ ⊗ |e⟩` gives the ideal key, independent of Eve's state
`|e⟩⟨e|`. -/
theorem keyMeasurement_map_phiPlus (e : E → ℂ) :
    (keyMeasurement κ E).map (vecMulVec (fun p => phiPlus κ p.1 * e p.2)
        (star fun p => phiPlus κ p.1 * e p.2)) = idealKey κ ⊗ₖ vecMulVec e (star e) := by
  ext p q
  rw [keyMeasurement_map_apply]
  simp only [vecMulVec_apply, Pi.star_apply, kroneckerMap_apply, idealKey, diagonal_apply,
    star_mul']
  by_cases h : p.1 = q.1
  · simp only [h, ↓reduceIte]
    simp only [phiPlus]
    split_ifs with hab
    · rw [← amp_mul_amp, star_amp]
      ring
    · simp
  · simp [h]

/-- **Eve's conditional state**: `(⟨Φ⁺| ⊗ 1) |Ψ⟩`, Eve's unnormalized state when Alice's and
Bob's registers are projected onto `|Φ⁺⟩`. -/
noncomputable def eveVec (Ψ : (κ × κ) × E → ℂ) : E → ℂ :=
  fun ε => ∑ ab, star (phiPlus κ ab) * Ψ (ab, ε)

omit [DecidableEq E] in
/-- The fidelity `⟨Φ⁺| tr_E |Ψ⟩⟨Ψ| |Φ⁺⟩` of Alice and Bob's state with `|Φ⁺⟩` is the squared norm
of Eve's conditional vector. -/
theorem star_phiPlus_partialTraceRight (Ψ : (κ × κ) × E → ℂ) :
    star (phiPlus κ) ⬝ᵥ (partialTraceRight (vecMulVec Ψ (star Ψ)) *ᵥ phiPlus κ) =
      star (eveVec Ψ) ⬝ᵥ eveVec Ψ := by
  simp only [dotProduct, mulVec, partialTraceRight_apply, vecMulVec_apply, Pi.star_apply,
    eveVec, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext ab; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq E] in
/-- The overlap of `|Φ⁺⟩ ⊗ |e⟩` with `|Ψ⟩` is the overlap of `|e⟩` with Eve's conditional
vector. -/
theorem star_prod_dotProduct (e : E → ℂ) (Ψ : (κ × κ) × E → ℂ) :
    star (fun p : (κ × κ) × E => phiPlus κ p.1 * e p.2) ⬝ᵥ Ψ = star e ⬝ᵥ eveVec Ψ := by
  simp only [dotProduct, Pi.star_apply, star_mul', eveVec, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ab _ => by ring

/-- `|Φ⁺⟩` is a unit vector. -/
theorem star_phiPlus_dotProduct_self [Nonempty κ] : star (phiPlus κ) ⬝ᵥ phiPlus κ = 1 := by
  simp only [dotProduct, Pi.star_apply, phiPlus, Fintype.sum_prod_type]
  have h : ∀ a b : κ, star (if a = b then amp κ else 0) * (if a = b then amp κ else 0) =
      if a = b then (Fintype.card κ : ℂ)⁻¹ else 0 := by
    intro a b
    split_ifs
    · rw [star_amp, amp_mul_amp]
    · simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [DecidableEq E] in
/-- There is a unit vector of Eve whose overlap with her conditional vector `e` is `‖e‖`. -/
theorem exists_unit_overlap [Nonempty E] (e : E → ℂ) :
    ∃ e' : E → ℂ, star e' ⬝ᵥ e' = 1 ∧
      ‖star e' ⬝ᵥ e‖ ^ 2 = (star e ⬝ᵥ e).re := by
  classical
  set F : ℝ := ∑ i, ‖e i‖ ^ 2 with hF
  have heF : star e ⬝ᵥ e = (F : ℂ) := star_dotProduct_self_eq e
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [heF, Complex.ofReal_re]
  by_cases he : F = 0
  · obtain ⟨ε₀⟩ := (inferInstance : Nonempty E)
    refine ⟨Pi.single ε₀ 1, ?_, ?_⟩
    · simp [dotProduct, Pi.single_apply]
    · have : e = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖e j‖).1 he i
          (Finset.mem_univ _)
        simpa using this
      simp [this, he]
  · have hFpos : 0 < F := lt_of_le_of_ne hF0 (Ne.symm he)
    refine ⟨((√F)⁻¹ : ℂ) • e, ?_, ?_⟩
    · rw [star_smul, smul_dotProduct, dotProduct_smul, heF, smul_eq_mul, smul_eq_mul]
      have hs : (√F : ℂ) * √F = F := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hF0]
      have hs0 : (√F : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hFpos).ne'
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← hs]
      field_simp
    · rw [star_smul, smul_dotProduct, heF, smul_eq_mul, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg F), Real.norm_of_nonneg hF0, mul_pow, inv_pow,
        Real.sq_sqrt hF0]
      field_simp

/-- **Fidelity bounds Eve's information** (Lo-Chau 1999, Shor-Preskill 2000). Let `Ψ` be a pure
state of Alice's and Bob's key registers and Eve's system (Eve holding a purification), and let
`F = ⟨Φ⁺| tr_E |Ψ⟩⟨Ψ| |Φ⁺⟩` be the fidelity of Alice and Bob's state with `|Φ⁺⟩`. After Alice and
Bob measure their registers in the computational basis, the state of the two keys and Eve's
system is within trace distance `√(1 - F)` of `κ_ideal ⊗ |e⟩⟨e|`: a uniformly random key shared
perfectly by Alice and Bob, and a state of Eve independent of it. -/
theorem traceDistance_keyMeasurement_le [Nonempty κ] (Ψ : (κ × κ) × E → ℂ)
    (hΨ : star Ψ ⬝ᵥ Ψ = 1) :
    ∃ e : E → ℂ, star e ⬝ᵥ e = 1 ∧
      traceDistance ((keyMeasurement κ E).map (vecMulVec Ψ (star Ψ)))
          (idealKey κ ⊗ₖ vecMulVec e (star e)) ≤
        √(1 - (star (phiPlus κ) ⬝ᵥ
          (partialTraceRight (vecMulVec Ψ (star Ψ)) *ᵥ phiPlus κ)).re) := by
  have hE : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp [dotProduct] at hΨ
  obtain ⟨e, he1, hov⟩ := exists_unit_overlap (eveVec Ψ)
  refine ⟨e, he1, ?_⟩
  set φ : (κ × κ) × E → ℂ := fun p => phiPlus κ p.1 * e p.2 with hφ
  have hφ1 : star φ ⬝ᵥ φ = 1 := by
    have h := star_prod_dotProduct e φ
    rw [h]
    have : eveVec φ = e := by
      funext ε
      simp only [eveVec, φ, ← mul_assoc, ← Finset.sum_mul]
      rw [show ∑ ab, star (phiPlus κ ab) * phiPlus κ ab = star (phiPlus κ) ⬝ᵥ phiPlus κ from rfl,
        star_phiPlus_dotProduct_self, one_mul]
    rw [this, he1]
  have hherm : ∀ x : (κ × κ) × E → ℂ, (vecMulVec x (star x)).IsHermitian :=
    fun x => (posSemidef_vecMulVec_self_star x).isHermitian
  have htr : ∀ x : (κ × κ) × E → ℂ, star x ⬝ᵥ x = 1 → (vecMulVec x (star x)).trace = 1 := by
    intro x hx
    rw [trace_vecMulVec, dotProduct_comm, hx]
  have hcontr := (keyMeasurement κ E).traceDistance_map_le isTP_keyMeasurement (hherm Ψ) (hherm φ)
    ((htr Ψ hΨ).trans (htr φ hφ1).symm)
  rw [keyMeasurement_map_phiPlus] at hcontr
  refine hcontr.trans (le_of_eq ?_)
  have hpure := traceDistance_vecMulVec_eq (norm_toLp_eq_one hΨ) (norm_toLp_eq_one hφ1)
  have hov' := star_prod_dotProduct e Ψ
  rw [← hφ] at hov'
  rw [hpure, EuclideanSpace.inner_toLp_toLp, star_phiPlus_partialTraceRight, ← hov,
    dotProduct_comm, star_dotProduct, norm_star, hov']

/-- **Fidelity `1 - ε` gives `√ε`-security**: if Alice and Bob's state has fidelity at least
`1 - ε` with `|Φ⁺⟩`, the measured key and Eve's system are within trace distance `√ε` of an ideal
key independent of Eve. -/
theorem traceDistance_keyMeasurement_le_sqrt [Nonempty κ] (Ψ : (κ × κ) × E → ℂ)
    (hΨ : star Ψ ⬝ᵥ Ψ = 1) {ε : ℝ}
    (hF : 1 - ε ≤ (star (phiPlus κ) ⬝ᵥ
      (partialTraceRight (vecMulVec Ψ (star Ψ)) *ᵥ phiPlus κ)).re) :
    ∃ e : E → ℂ, star e ⬝ᵥ e = 1 ∧
      traceDistance ((keyMeasurement κ E).map (vecMulVec Ψ (star Ψ)))
        (idealKey κ ⊗ₖ vecMulVec e (star e)) ≤ √ε := by
  obtain ⟨e, he, h⟩ := traceDistance_keyMeasurement_le Ψ hΨ
  exact ⟨e, he, h.trans (Real.sqrt_le_sqrt (by linarith))⟩

end KeySecurity

/-! ### End to end -/

section EndToEnd

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The trace of an operator on pairs is the sum of its diagonal Bell weights. -/
theorem trace_eq_sum_pauliBell (ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    ρ.trace = ∑ v, star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v) := by
  conv_lhs => rw [← Matrix.mul_one ρ, ← (Pauli.hermBasis G).sum_vecMulVec_bellVec]
  rw [Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- The bilateral checks of the random CSS code, as one family indexed by `Fin r`. -/
noncomputable def checks (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) :
    Fin (Fintype.card (RX ⊕ RZ)) → Pauli G :=
  fun j => CSSCode.checkGenerators (xChecks M RX) (zChecks M RZ)
    ((Fintype.equivFin (RX ⊕ RZ)).symm j)

/-- The checks generate the stabilizer of the random CSS code: the distillation protocol measures
exactly this code's syndrome. -/
theorem checks_isGeneratedBy (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ) :
    (cssCode M RX RZ h).toStabCode.IsGeneratedBy (checks M RX RZ) := by
  have hr : Set.range (checks M RX RZ) =
      Set.range (CSSCode.checkGenerators (xChecks M RX) (zChecks M RZ)) :=
    (Fintype.equivFin (RX ⊕ RZ)).symm.surjective.range_comp _
  rw [StabCode.IsGeneratedBy, hr]
  exact CSSCode.ofCheck_isGeneratedBy _ _ _

/-- The **decoding table** of the random CSS code: typical-set decoding of the `Z` syndrome for the
bit flips and of the `X` syndrome for the phase flips. -/
noncomputable def decTable (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (t : ℕ)
    (s : Fin (Fintype.card (RX ⊕ RZ)) → F2) : Symp G F2 :=
  Symp.mk (typDecoder (zChecks M RZ) t fun b => s (Fintype.equivFin _ (Sum.inr b)))
    (typDecoder (xChecks M RX) t fun a => s (Fintype.equivFin _ (Sum.inl a)))

/-- On the syndrome of a Bell label, the decoding table decodes the `Z` and `X` syndromes. -/
theorem decTable_sympSyndrome (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (t : ℕ)
    (v : Symp G F2) :
    decTable M RX RZ t (StabCode.sympSyndrome (checks M RX RZ) v) =
      Symp.mk (typDecoder (zChecks M RZ) t (zChecks M RZ *ᵥ Symp.x v))
        (typDecoder (xChecks M RX) t (xChecks M RX *ᵥ Symp.z v)) := by
  have hs : ∀ k : RX ⊕ RZ, StabCode.sympSyndrome (checks M RX RZ) v
      (Fintype.equivFin _ k) =
        Sum.elim (xChecks M RX *ᵥ Symp.z v) (zChecks M RZ *ᵥ Symp.x v) k := by
    intro k
    rw [StabCode.sympSyndrome, Pauli.syndrome_apply, checks, Equiv.symm_apply_apply,
      ← Pauli.syndrome_apply, CSSCode.syndrome_checkGenerators]
    simp
  simp only [decTable, hs, Sum.elim_inl, Sum.elim_inr]

/-- If the random CSS code corrects the Bell label `v`, the decoding table returns `v`. -/
theorem decTable_eq_of_decodes {M : (Matrix G G F2)ˣ} {RX RZ : Finset G} {t : ℕ}
    {v : Symp G F2} (hv : Decodes M RX RZ t v) :
    decTable M RX RZ t (StabCode.sympSyndrome (checks M RX RZ) v) = v := by
  rw [decTable_sympSyndrome, hv.1, hv.2, Symp.mk_x_z]

open Classical in
/-- **The infidelity of the distilled pairs is at most the weight of the uncorrected labels.**
For every state `ρ` of the key pairs (positive semidefinite, not necessarily normalized or
Bell-diagonal), the trace of `ρ` minus the fidelity of the output of the CSS distillation
protocol is at most the total Bell weight of the labels that the code does not correct. -/
theorem trace_sub_fidelity_le (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ)
    (t : ℕ) {ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ} (hρ : ρ.PosSemidef) :
    ρ.trace.re - (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
        star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) ρ *ᵥ
          pauliBell x) else 0).re ≤
      ∑ v, if ¬ Decodes M RX RZ t v then (star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v)).re
        else 0 := by
  set p : Symp G F2 → ℝ := fun v => (star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v)).re
  have hp : ∀ v, 0 ≤ p v := fun v => by
    have := hρ.dotProduct_mulVec_nonneg (pauliBell v)
    exact (Complex.nonneg_iff.1 this).1
  rw [sum_mem_hat_hashingOutput_eq _ _ _ hρ.isHermitian, Complex.ofReal_re,
    trace_eq_sum_pauliBell, Complex.re_sum, CosetDecoding.succProb]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hd : Decodes M RX RZ t v
  · have : v - decTable M RX RZ t (StabCode.sympSyndrome (checks M RX RZ) v) ∈
        (cssCode M RX RZ h).toStabCode.hat.toAddSubgroup := by
      rw [decTable_eq_of_decodes hd, sub_self]
      exact zero_mem _
    simp only [this, ↓reduceIte, hd, not_true_eq_false, sub_self, le_refl]
  · simp only [hd, not_false_eq_true, ↓reduceIte]
    split_ifs
    · linarith [hp v]
    · simp

variable {G : Type} [Fintype G] [DecidableEq G]

open Classical in
/-- **From the post-test state to the Bell-label law.** Suppose that, for every role assignment
`ω`, the (unnormalized) post-test state `ρ ω` of the key pairs has as Bell weights the marginal on
the key positions of the passing part of the Bell-label law `P`. Then the average over the roles
and the codes of `tr ρ - F` (the probability of passing times the infidelity of the distilled
pairs) is at most the probability that the test passes and the code fails. -/
theorem average_trace_sub_fidelity_le_average (P : Symp (G × Fin 3) F2 → ℝ) (s t : ℕ)
    (RX RZ : Finset G) (h : Disjoint RX RZ)
    (ρ : Roles G → Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (hρ : ∀ ω, (ρ ω).PosSemidef)
    (hρP : ∀ ω v, (star (pauliBell v) ⬝ᵥ (ρ ω *ᵥ pauliBell v)).re =
      ∑ e, if Passes s ω e ∧ keyLabel ω e = v then P e else 0) :
    ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ((ρ ω).trace.re -
        (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
          star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) (ρ ω) *ᵥ
            pauliBell x) else 0).re) ≤
      ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
        (if Passes s ω e ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) := by
  refine sum_le_sum fun ω _ => sum_le_sum fun M _ => ?_
  refine (trace_sub_fidelity_le M h t (hρ ω)).trans (le_of_eq ?_)
  simp only [hρP]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_filter, Finset.sum_eq_single (keyLabel ω e)]
  · by_cases h1 : Passes s ω e <;> by_cases h2 : Decodes M RX RZ t (keyLabel ω e) <;>
      simp [h1, h2]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

open Classical in
/-- **Security of BB84 with explicit finite-size bounds** (Shor-Preskill 2000). For every attack
(every law `P` of the Bell label of the `3 N` transmitted pairs, with post-test key-pair states
`ρ ω` whose Bell weights are its passing marginals), the probability that the test with
threshold `s` passes times the infidelity of the pairs distilled with the random CSS code,
averaged over the roles and the codes, is at most
`2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`. -/
theorem average_trace_sub_fidelity_le (P : Symp (G × Fin 3) F2 → ℝ) (hP : ∀ e, 0 ≤ P e)
    (hP1 : ∑ e, P e = 1) {s t : ℕ} (hst : s ≤ t) (hN : 0 < Fintype.card G)
    (RX RZ : Finset G) (h : Disjoint RX RZ)
    (ρ : Roles G → Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (hρ : ∀ ω, (ρ ω).PosSemidef)
    (hρP : ∀ ω v, (star (pauliBell v) ⬝ᵥ (ρ ω *ᵥ pauliBell v)).re =
      ∑ e, if Passes s ω e ∧ keyLabel ω e = v then P e else 0) :
    ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ((ρ ω).trace.re -
          (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
            star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) (ρ ω) *ᵥ
              pauliBell x) else 0).re) ≤
      2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
        hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) :=
  (mul_le_mul_of_nonneg_left (average_trace_sub_fidelity_le_average P s t RX RZ h ρ hρ hρP)
    (by positivity)).trans (average_passes_not_decodes_le P hP hP1 hst hN RX RZ)

open Classical in
/-- **Security of BB84 at the key rate `1 - 2 H(δ)`** (Shor-Preskill 2000). Let `δ < 1/2` be the
tolerated error rate and `0 ≤ R < 1 - 2 H₂(δ)`. For every `ε > 0` and all large `N` there are a
decoding threshold and check sets such that every CSS code of the random ensemble yields at least
`R N` key bits and, for **every attack**, the probability of passing the test with threshold
`⌊δ N⌋` times the infidelity of the distilled pairs, averaged over the roles and the codes, is at
most `ε`. By `BB84.traceDistance_keyMeasurement_le`, infidelity `1 - F` of the final pairs puts
the key and Eve's system within trace distance `√(1 - F)` of an ideal key independent of Eve. -/
theorem bb84_security {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)) (h : Disjoint RX RZ),
      (∀ M : (Matrix (Fin N) (Fin N) F2)ˣ,
        R * N ≤ (cssCode M RX RZ h).toStabCode.numLogical) ∧
      ∀ P : Symp (Fin N × Fin 3) F2 → ℝ, (∀ e, 0 ≤ P e) → ∑ e, P e = 1 →
      ∀ ρ : Roles (Fin N) → Matrix ((Fin N → F2) × (Fin N → F2)) ((Fin N → F2) × (Fin N → F2)) ℂ,
        (∀ ω, (ρ ω).PosSemidef) →
        (∀ ω v, (star (pauliBell v) ⬝ᵥ (ρ ω *ᵥ pauliBell v)).re =
          ∑ e, if Passes ⌊δ * N⌋₊ ω e ∧ keyLabel ω e = v then P e else 0) →
        ((6 : ℝ) ^ N * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
          ∑ ω : Roles (Fin N), ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ, ((ρ ω).trace.re -
            (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
              star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) (ρ ω) *ᵥ
                pauliBell x) else 0).re) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := keyRate hδ0 hδ hR0 hR hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, h, hk, hfail⟩ := hN₀ N hN
  refine ⟨t, RX, RZ, h, hk, fun P hP hP1 ρ hρ hρP => ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (average_trace_sub_fidelity_le_average P _ t RX RZ h ρ hρ hρP) (by positivity)).trans
    (hfail P hP hP1)

end EndToEnd

end BB84
