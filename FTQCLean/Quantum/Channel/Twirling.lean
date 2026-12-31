/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.CharacterSum
import FTQCLean.Quantum.Channel.Noise
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Pauli expansions, the process matrix and Pauli twirling

A *Hermitian error basis* of the operators on `ℂ^n` is a family of operators `σ_v`, indexed by a
finite set `V` of size `|n|^2`, that are Hermitian, square to the identity, are orthogonal for the
trace pairing, and conjugate each other up to a sign: `σ_u σ_v σ_u = s(u, v) σ_v`, the sign
characters `u ↦ s(u, v)` being orthogonal. The Pauli matrices `I`, `X`, `Y`, `Z` of one qubit,
the tensor products of Pauli matrices on `n` qubits, and tensor products of such bases are the
examples. Everything here is proved once for such a basis.

Every operator is a combination of the basis operators, with coefficients read off by the trace
(Gottesman, Section 2.4.4, proof of Corollary 2.5: the Pauli operators form a basis of the
operators). Expanding the Kraus operators of a channel `E` gives its *process matrix*
`χ_{v w} = ∑_k c_{k v} conj(c_{k w})`, with `E(ρ) = ∑_{v, w} χ_{v w} σ_v ρ σ_w`. The process
matrix depends only on the map, not on the chosen Kraus operators (the superoperators
`ρ ↦ σ_v ρ σ_w` are linearly independent), even though the Kraus decomposition itself is not
unique (Gottesman, Section 1.1, p. 10, and the two decompositions of the dephasing channel,
Section 1.2.2, p. 12).

*Pauli twirling* averages a channel over conjugation by the basis operators:
`T(E)(ρ) = |V|⁻¹ ∑_u σ_u E(σ_u ρ σ_u) σ_u`. The off-diagonal part of the process matrix averages
out and the twirled channel is the Pauli channel whose probabilities are the diagonal of the
process matrix (Gottesman, Definitions 1.4 and 1.7, pp. 15 and 17). Pauli channels are diagonal in
the basis: `E(σ_w) = λ_w σ_w`, and the eigenvalues `λ` determine the probabilities by a
character inversion; this is the "shrinking of the Bloch sphere to an ellipsoid" of Section
1.2.3 (p. 15).

## Main definitions

* `HermitianErrorBasis V n`: the structure described above.
* `HermitianErrorBasis.coeff F A v`: the coefficient `tr(σ_v A) / |n|` of `A` on `σ_v`.
* `HermitianErrorBasis.chi F K`: the process matrix of a Kraus family, and `chiDiag` its
  diagonal, as nonnegative reals.
* `HermitianErrorBasis.pauliMixture F p`: the Pauli channel `ρ ↦ ∑_v p_v σ_v ρ σ_v`.
* `HermitianErrorBasis.twirl F K`: the Pauli twirl of a Kraus family.
* `HermitianErrorBasis.eigenvalue F p w`: the eigenvalue `∑_v p_v s(v, w)` of a Pauli channel.
* `HermitianErrorBasis.pi F`: the tensor product of Hermitian error bases on a register.
* `Pauli.hermBasis ι`: the Hermitian Pauli matrices on the qubits `ι`, indexed by the binary
  symplectic space.
* `multiQubitPauliChannel`, `correlatedDephasingChannel`: Definition 1.7 and a correlated
  noise example.

## Main statements

* `HermitianErrorBasis.eq_sum_coeff`: the operator-basis expansion of any operator.
* `HermitianErrorBasis.sum_normSq_coeff`, `HermitianErrorBasis.sum_sq_norm_coeff`: Parseval's
  identity for the expansion.
* `HermitianErrorBasis.map_eq_sum_chi`: `E(ρ) = ∑_{v, w} χ_{v w} σ_v ρ σ_w`.
* `HermitianErrorBasis.chi_eq_of_map_eq`: the process matrix depends only on the map.
* `HermitianErrorBasis.sum_chiDiag_of_isTP`: the diagonal of the process matrix of a channel is
  a probability distribution.
* `HermitianErrorBasis.map_twirl`, `HermitianErrorBasis.twirl_map_eq_pauliMixture`: **Pauli
  twirling** yields the Pauli channel with the diagonal of the process matrix as
  probabilities; `HermitianErrorBasis.isTP_twirl`: the twirl of a channel is a channel.
* `HermitianErrorBasis.chiDiag_pauliMixture`, `HermitianErrorBasis.eq_of_pauliMixture_map_eq`:
  the probabilities of a Pauli channel are determined by the channel.
* `HermitianErrorBasis.map_pauliMixture_op`, `HermitianErrorBasis.eq_sum_eigenvalue`: Pauli
  channels are diagonal on the basis, and the eigenvalues determine the probabilities.
* `HermitianErrorBasis.conj_map_pauliMixture`: conjugating a Pauli channel by a unitary that
  permutes the basis up to phases relabels its probabilities.
* `HermitianErrorBasis.map_pi_pauliMixture`: an independent product of Pauli channels is the
  Pauli channel of the product basis with the product probabilities (Definitions 1.7, 1.8).
* `correlatedDephasingChannel_not_isSiteErrors`: the correlated dephasing channel applying
  `Z ⊗ ⋯ ⊗ Z` with probability `p > 0` has no Kraus decomposition into errors on fewer than
  `n` qubits, although its total error probability is only `p`.
-/

open Matrix

/-- A Hermitian error basis of the operators on `ℂ^n`, indexed by `V`: Hermitian operators
squaring to the identity, orthogonal for the trace pairing, `|n|^2` of them, conjugating each
other to `σ_u σ_v σ_u = s(u, v) σ_v` with orthogonal sign characters. The Pauli matrices are the
model (Gottesman, eq. (1.3), p. 11, and Section 3.1, p. 46). -/
structure HermitianErrorBasis (V n : Type) [Fintype V] [DecidableEq V] [Fintype n]
    [DecidableEq n] where
  /-- The operators of the basis. -/
  op : V → Matrix n n ℂ
  /-- The sign of the conjugation of `σ v` by `σ u`. -/
  sign : V → V → ℂ
  conjTranspose_op : ∀ v, (op v)ᴴ = op v
  op_mul_self : ∀ v, op v * op v = 1
  op_mul_op_mul_op : ∀ u v, op u * op v * op u = sign u v • op v
  sum_sign_mul_star : ∀ v w, ∑ u, sign u v * star (sign u w) =
    if v = w then (Fintype.card V : ℂ) else 0
  trace_op_mul_op : ∀ v w, (op v * op w).trace = if v = w then (Fintype.card n : ℂ) else 0
  card_eq : Fintype.card V = Fintype.card n ^ 2

namespace HermitianErrorBasis

/-- The cardinality of a nonempty finite type is nonzero in `ℂ`. -/
theorem cardC_ne_zero (n : Type) [Fintype n] [Nonempty n] : (Fintype.card n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem sqrt_inv_card_mul_self (V : Type) [Fintype V] :
    ((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) * ((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) =
      (Fintype.card V : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

/-- The sign of the identity operator is one. -/
theorem sign_eq_one_of_op_eq_one [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) (u : V) :
    F.sign u v₀ = 1 := by
  have h := F.op_mul_op_mul_op u v₀
  rw [h₀, Matrix.mul_one, F.op_mul_self] at h
  obtain ⟨a⟩ := ‹Nonempty n›
  have := congrFun (congrFun h a) a
  simpa using this.symm

section Expansion

/-- Pairing a combination of the basis operators with one of them by the trace reads off its
coefficient, times `|n|`. -/
theorem trace_op_mul_sum_smul (c : V → ℂ) (w : V) :
    (F.op w * ∑ v, c v • F.op v).trace = (Fintype.card n : ℂ) * c w := by
  simp [Matrix.mul_sum, Matrix.trace_sum, F.trace_op_mul_op, mul_comm]

/-- The trace pairing of two combinations of the basis operators. -/
theorem trace_sum_smul_mul_sum_smul (a b : V → ℂ) :
    ((∑ v, a v • F.op v) * ∑ w, b w • F.op w).trace =
      (Fintype.card n : ℂ) * ∑ v, a v * b v := by
  rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_op_mul_sum_smul, smul_eq_mul]
  ring

include F in
/-- The number of basis operators is nonzero in `ℂ` when `n` is nonempty. -/
theorem cardV_ne_zero [Nonempty n] : (Fintype.card V : ℂ) ≠ 0 := by
  rw [F.card_eq, Nat.cast_pow]
  exact pow_ne_zero _ (cardC_ne_zero n)

/-- The basis operators are linearly independent. -/
theorem linearIndependent_op [Nonempty n] : LinearIndependent ℂ F.op := by
  refine Fintype.linearIndependent_iff.mpr fun c hc w ↦ ?_
  have h := F.trace_op_mul_sum_smul c w
  rw [hc, Matrix.mul_zero, Matrix.trace_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (cardC_ne_zero n)

/-- The basis operators span all operators: there are `|n|^2` of them. -/
theorem span_range_op [Nonempty n] : Submodule.span ℂ (Set.range F.op) = ⊤ := by
  refine F.linearIndependent_op.span_eq_top_of_card_eq_finrank' ?_
  rw [Module.finrank_matrix, Module.finrank_self, F.card_eq]
  ring

/-- The coefficient `tr(σ_v A) / |n|` of an operator `A` on the basis operator `σ_v`. -/
noncomputable def coeff (A : Matrix n n ℂ) (v : V) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ * (F.op v * A).trace

/-- The coefficients of a combination of the basis operators are its weights. -/
theorem coeff_sum_smul [Nonempty n] (c : V → ℂ) (w : V) :
    F.coeff (∑ v, c v • F.op v) w = c w := by
  rw [coeff, trace_op_mul_sum_smul, inv_mul_cancel_left₀ (cardC_ne_zero n)]

/-- The coefficients of a basis operator. -/
theorem coeff_op [Nonempty n] (u w : V) : F.coeff (F.op u) w = if w = u then 1 else 0 := by
  rw [coeff, trace_op_mul_op]
  split_ifs
  · exact inv_mul_cancel₀ (cardC_ne_zero n)
  · exact mul_zero _

theorem coeff_add (A B : Matrix n n ℂ) (v : V) :
    F.coeff (A + B) v = F.coeff A v + F.coeff B v := by
  simp only [coeff, Matrix.trace_add, mul_add]

theorem coeff_smul (c : ℂ) (A : Matrix n n ℂ) (v : V) :
    F.coeff (c • A) v = c * F.coeff A v := by
  simp only [coeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem coeff_zero (v : V) : F.coeff 0 v = 0 := by
  simp [coeff]

/-- **Operator-basis expansion** (Gottesman, Section 2.4.4, proof of Corollary 2.5, p. 33): every
operator is the combination `A = ∑_v (tr(σ_v A) / |n|) σ_v` of the basis operators. -/
theorem eq_sum_coeff [Nonempty n] (A : Matrix n n ℂ) : A = ∑ v, F.coeff A v • F.op v := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (F.span_range_op.ge (Submodule.mem_top (x := A)))
  exact Finset.sum_congr rfl fun v _ ↦ by rw [coeff_sum_smul]

/-- The expansion is unique: an operator that is a combination of the basis operators has the
coefficients of the expansion as weights. -/
theorem coeff_eq_of_eq_sum [Nonempty n] {A : Matrix n n ℂ} {c : V → ℂ}
    (h : A = ∑ v, c v • F.op v) : F.coeff A = c :=
  funext fun w ↦ by rw [h, coeff_sum_smul]

/-- Two operators with the same coefficients are equal. -/
theorem ext_coeff [Nonempty n] {A B : Matrix n n ℂ} (h : ∀ v, F.coeff A v = F.coeff B v) :
    A = B := by
  rw [F.eq_sum_coeff A, F.eq_sum_coeff B]
  simp only [h]

/-- The coefficients of the adjoint are the conjugate coefficients. -/
theorem coeff_conjTranspose [Nonempty n] (A : Matrix n n ℂ) (v : V) :
    F.coeff Aᴴ v = star (F.coeff A v) := by
  have h : Aᴴ = ∑ v, star (F.coeff A v) • F.op v := by
    conv_lhs => rw [F.eq_sum_coeff A]
    simp [Matrix.conjTranspose_sum, F.conjTranspose_op]
  rw [F.coeff_eq_of_eq_sum h]

/-- A coefficient functional vanishes on the span of a set on which it vanishes. -/
theorem coeff_eq_zero_of_mem_span {s : Set (Matrix n n ℂ)} {v : V}
    (h : ∀ A ∈ s, F.coeff A v = 0) {A : Matrix n n ℂ} (hA : A ∈ Submodule.span ℂ s) :
    F.coeff A v = 0 := by
  induction hA using Submodule.span_induction with
  | mem A hA => exact h A hA
  | zero => exact F.coeff_zero v
  | add A B _ _ hA hB => rw [coeff_add, hA, hB, add_zero]
  | smul c A _ hA => rw [coeff_smul, hA, mul_zero]

/-- **Parseval's identity** for the expansion: `∑_v |c_v|^2 = tr(Aᴴ A) / |n|`. -/
theorem sum_normSq_coeff [Nonempty n] (A : Matrix n n ℂ) :
    ((∑ v, Complex.normSq (F.coeff A v) : ℝ) : ℂ) =
      (Fintype.card n : ℂ)⁻¹ * (Aᴴ * A).trace := by
  have hAH : Aᴴ = ∑ v, star (F.coeff A v) • F.op v := by
    conv_lhs => rw [F.eq_sum_coeff A]
    simp [Matrix.conjTranspose_sum, F.conjTranspose_op]
  have h2 : (Aᴴ * A).trace =
      ((∑ v, star (F.coeff A v) • F.op v) * ∑ v, F.coeff A v • F.op v).trace := by
    rw [← hAH, ← F.eq_sum_coeff A]
  rw [h2, trace_sum_smul_mul_sum_smul, inv_mul_cancel_left₀ (cardC_ne_zero n), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

/-- The coefficient of a finite combination of arbitrary operators. -/
theorem coeff_sum_smul' {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix n n ℂ) (v : V) :
    F.coeff (∑ i ∈ s, c i • A i) v = ∑ i ∈ s, c i * F.coeff (A i) v := by
  simp only [coeff, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval's identity with norms and entries: `∑_v |c_v(A)|² = |n|⁻¹ ∑_{x, y} |A x y|²`. -/
theorem sum_sq_norm_coeff [Nonempty n] (A : Matrix n n ℂ) :
    ∑ v, ‖F.coeff A v‖ ^ 2 = (Fintype.card n : ℝ)⁻¹ * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  have h := congrArg Complex.re (F.sum_normSq_coeff A)
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    trace_conjTranspose_mul_self_re_eq_sum_norm_sq, Finset.sum_comm] at h
  simpa only [Complex.normSq_eq_norm_sq] using h

/-- Sandwiching between two combinations of the basis operators:
`(∑ a_v σ_v) ρ (∑ b_w σ_w)ᴴ = ∑_{v, w} a_v conj(b_w) σ_v ρ σ_w`. -/
theorem sum_smul_mul_mul_sum_smul (a b : V → ℂ) (ρ : Matrix n n ℂ) :
    (∑ v, a v • F.op v) * ρ * (∑ w, b w • F.op w)ᴴ =
      ∑ v, ∑ w, (a v * star (b w)) • (F.op v * ρ * F.op w) := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, F.conjTranspose_op,
    Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (star (b w))]

/-- The sandwich `A ρ Bᴴ` in the basis: `∑_{v, w} c_v(A) conj(c_w(B)) σ_v ρ σ_w`. -/
theorem mul_mul_conjTranspose_eq_sum [Nonempty n] (A B ρ : Matrix n n ℂ) :
    A * ρ * Bᴴ = ∑ v, ∑ w, (F.coeff A v * star (F.coeff B w)) • (F.op v * ρ * F.op w) := by
  conv_lhs => rw [F.eq_sum_coeff A, F.eq_sum_coeff B]
  exact F.sum_smul_mul_mul_sum_smul _ _ ρ

/-- The superoperators `ρ ↦ σ_v ρ σ_w` are linearly independent: a combination of them that
vanishes on every operator has zero coefficients. -/
theorem eq_zero_of_forall_sum_smul_eq_zero [Nonempty n] {c : V → V → ℂ}
    (h : ∀ ρ : Matrix n n ℂ, ∑ v, ∑ w, c v w • (F.op v * ρ * F.op w) = 0) : c = 0 := by
  have hli := Fintype.linearIndependent_iff.mp F.linearIndependent_op
  have hentry : ∀ i j x y, ∑ v, ∑ w, c v w * (F.op v x i * F.op w j y) = 0 := by
    intro i j x y
    have := congrFun (congrFun (h (Matrix.single i j 1)) x) y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this
    convert this using 3 with v _ w _
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hrow : ∀ v j y, ∑ w, c v w * F.op w j y = 0 := by
    intro v j y
    refine hli (fun v ↦ ∑ w, c v w * F.op w j y) ?_ v
    ext x i
    rw [Matrix.sum_apply, Matrix.zero_apply, ← hentry i j x y]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  ext v w
  refine hli (c v) ?_ w
  ext j y
  rw [Matrix.sum_apply, Matrix.zero_apply, ← hrow v j y]
  simp only [Matrix.smul_apply, smul_eq_mul]

end Expansion

section ProcessMatrix

/-- The process matrix (`χ` matrix) of a Kraus family in the basis: expanding the Kraus operators
as `K_k = ∑_v c_{k v} σ_v`, it is `χ_{v w} = ∑_k c_{k v} conj(c_{k w})`. -/
noncomputable def chi (K : KrausFamily n n) (v w : V) : ℂ :=
  ∑ k, F.coeff (K.op k) v * star (F.coeff (K.op k) w)

/-- The diagonal of the process matrix, `χ_{v v} = ∑_k |c_{k v}|^2`, as nonnegative reals. -/
noncomputable def chiDiag (K : KrausFamily n n) (v : V) : ℝ :=
  ∑ k, Complex.normSq (F.coeff (K.op k) v)

theorem chi_self (K : KrausFamily n n) (v : V) : F.chi K v v = F.chiDiag K v := by
  simp only [chi, chiDiag, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

theorem chiDiag_nonneg (K : KrausFamily n n) (v : V) : 0 ≤ F.chiDiag K v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- The process matrix is Hermitian. -/
theorem star_chi (K : KrausFamily n n) (v w : V) : star (F.chi K v w) = F.chi K w v := by
  simp only [chi, star_sum, star_mul', star_star, mul_comm]

/-- **Process-matrix form of a channel**: `E(ρ) = ∑_{v, w} χ_{v w} σ_v ρ σ_w`. -/
theorem map_eq_sum_chi [Nonempty n] (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    K.map ρ = ∑ v, ∑ w, F.chi K v w • (F.op v * ρ * F.op w) := by
  rw [KrausFamily.map_apply]
  simp_rw [F.mul_mul_conjTranspose_eq_sum (K.op _) (K.op _) ρ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [chi, Finset.sum_smul]

/-- **The process matrix depends only on the map** (Gottesman, Section 1.1, p. 10: the Kraus
decomposition is not unique, but the channel is): two Kraus families with the same map have the
same process matrix. -/
theorem chi_eq_of_map_eq [Nonempty n] {K L : KrausFamily n n} (h : ∀ ρ, K.map ρ = L.map ρ) :
    F.chi K = F.chi L := by
  have h0 := F.eq_zero_of_forall_sum_smul_eq_zero (c := fun v w ↦ F.chi K v w - F.chi L v w)
    fun ρ ↦ by
      simp only [sub_smul, Finset.sum_sub_distrib, ← map_eq_sum_chi, h, sub_self]
  funext v w
  exact sub_eq_zero.mp (congrFun (congrFun h0 v) w)

/-- The diagonal of the process matrix depends only on the map. -/
theorem chiDiag_eq_of_map_eq [Nonempty n] {K L : KrausFamily n n} (h : ∀ ρ, K.map ρ = L.map ρ) :
    F.chiDiag K = F.chiDiag L := by
  funext v
  have := congrFun (congrFun (F.chi_eq_of_map_eq h) v) v
  rw [chi_self, chi_self] at this
  exact_mod_cast this

/-- The diagonal of the process matrix sums to the normalized trace of the effect. -/
theorem sum_chiDiag [Nonempty n] (K : KrausFamily n n) :
    ((∑ v, F.chiDiag K v : ℝ) : ℂ) = (Fintype.card n : ℂ)⁻¹ * K.effect.trace := by
  simp only [chiDiag]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  simp only [F.sum_normSq_coeff, KrausFamily.effect, Matrix.trace_sum, Finset.mul_sum]

/-- The diagonal of the process matrix of a quantum channel is a probability distribution. -/
theorem sum_chiDiag_of_isTP [Nonempty n] {K : KrausFamily n n} (h : K.IsTP) :
    ∑ v, F.chiDiag K v = 1 := by
  have := F.sum_chiDiag K
  rw [KrausFamily.isTP_iff_effect_eq_one.mp h, Matrix.trace_one,
    inv_mul_cancel₀ (cardC_ne_zero n)] at this
  exact_mod_cast this

/-- The diagonal entry of the process matrix at the identity is `∑_k |tr K_k|^2 / |n|^2`, the
entanglement fidelity of the channel. -/
theorem chiDiag_of_op_eq_one {v₀ : V} (h₀ : F.op v₀ = 1) (K : KrausFamily n n) :
    F.chiDiag K v₀ = (∑ k, Complex.normSq (K.op k).trace) / (Fintype.card n : ℝ) ^ 2 := by
  simp only [chiDiag, coeff, h₀, Matrix.one_mul, Complex.normSq_mul, Complex.normSq_inv,
    Complex.normSq_natCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

end ProcessMatrix

section PauliMixture

/-- The Pauli channel of the basis with probabilities `p`: `ρ ↦ ∑_v p_v σ_v ρ σ_v`
(Gottesman, Definition 1.4, p. 15, and Definition 1.7, p. 17). -/
noncomputable def pauliMixture (p : V → ℝ) : KrausFamily n n :=
  KrausFamily.mixture p F.op

/-- A Pauli channel with a probability distribution is a quantum channel. -/
theorem isTP_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hsum : ∑ v, p v = 1) :
    (F.pauliMixture p).IsTP :=
  KrausFamily.isTP_mixture hp hsum fun v ↦ by rw [F.conjTranspose_op, F.op_mul_self]

theorem pauliMixture_op (p : V → ℝ) (v : V) :
    (F.pauliMixture p).op v = ((√(p v) : ℝ) : ℂ) • F.op v :=
  rfl

theorem map_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (ρ : Matrix n n ℂ) :
    (F.pauliMixture p).map ρ = ∑ v, (p v : ℂ) • (F.op v * ρ * F.op v) := by
  rw [pauliMixture, KrausFamily.map_mixture hp]
  simp only [F.conjTranspose_op]

variable [Nonempty n]

/-- The process matrix of a Pauli channel is diagonal, with the probabilities on the diagonal. -/
theorem chi_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (v w : V) :
    F.chi (F.pauliMixture p) v w = if v = w then (p v : ℂ) else 0 := by
  change ∑ u : V, F.coeff ((F.pauliMixture p).op u) v *
    star (F.coeff ((F.pauliMixture p).op u) w) = _
  simp only [pauliMixture_op, coeff_smul, coeff_op]
  rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [Ne.symm hu]) (by simp)]
  by_cases h : v = w
  · subst h
    simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp v)]
  · simp [h, Ne.symm h]

/-- The diagonal of the process matrix of a Pauli channel is its probability distribution. -/
theorem chiDiag_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    F.chiDiag (F.pauliMixture p) = p := by
  funext v
  have := F.chi_pauliMixture hp v v
  rw [chi_self] at this
  simp only [↓reduceIte] at this
  exact_mod_cast this

/-- **The probabilities of a Pauli channel are determined by the channel**: two Pauli channels
with the same map have the same probabilities. -/
theorem eq_of_pauliMixture_map_eq {p q : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (h : ∀ ρ, (F.pauliMixture p).map ρ = (F.pauliMixture q).map ρ) : p = q := by
  rw [← F.chiDiag_pauliMixture hp, ← F.chiDiag_pauliMixture hq]
  exact F.chiDiag_eq_of_map_eq h

end PauliMixture

section Twirl

/-- **Pauli twirl** of a Kraus family: the operators `|V|^{-1/2} σ_u K_k σ_u`, so that
`T(E)(ρ) = |V|⁻¹ ∑_u σ_u E(σ_u ρ σ_u) σ_u`. -/
noncomputable def twirl (K : KrausFamily n n) : KrausFamily n n :=
  ⟨V × K.Index, fun x ↦ ((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • (F.op x.1 * K.op x.2 * F.op x.1)⟩

/-- The twirl is the average of the conjugated channels `σ_u ∘ E ∘ σ_u`. -/
theorem map_twirl_eq_average (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    (F.twirl K).map ρ =
      (Fintype.card V : ℂ)⁻¹ • ∑ u, F.op u * K.map (F.op u * ρ * F.op u) * F.op u := by
  rw [KrausFamily.map_apply]
  change ∑ x : V × K.Index, _ = _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [twirl, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, F.conjTranspose_op,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    sqrt_inv_card_mul_self V, Matrix.mul_assoc]

/-- The twirl of a quantum channel is a quantum channel. -/
theorem isTP_twirl [Nonempty n] {K : KrausFamily n n} (h : K.IsTP) : (F.twirl K).IsTP := by
  have hK : ∑ k, (K.op k)ᴴ * K.op k = 1 := h
  have hu : ∀ u : V, ∑ k : K.Index,
      ((((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • (F.op u * K.op k * F.op u))ᴴ *
        (((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • (F.op u * K.op k * F.op u))) =
      (Fintype.card V : ℂ)⁻¹ • (1 : Matrix n n ℂ) := fun u ↦ by
    have hA : ∀ k, (F.op u * K.op k * F.op u)ᴴ * (F.op u * K.op k * F.op u) =
        F.op u * ((K.op k)ᴴ * K.op k) * F.op u := fun k ↦ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, F.conjTranspose_op]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (F.op u) (F.op u), F.op_mul_self, Matrix.one_mul]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, sqrt_inv_card_mul_self V, hA]
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hK, Matrix.mul_one,
      F.op_mul_self]
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ x : V × K.Index,
      ((((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • (F.op x.1 * K.op x.2 * F.op x.1))ᴴ *
        (((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • (F.op x.1 * K.op x.2 * F.op x.1))) = 1
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun u _ ↦ hu u, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ F.cardV_ne_zero,
    one_smul]

end Twirl

section Twirl2

variable [Nonempty n]

/-- Conjugating by a basis operator multiplies each coefficient by a sign:
`σ_u A σ_u = ∑_v s(u, v) c_v(A) σ_v`. -/
theorem op_mul_mul_op_eq_sum (u : V) (A : Matrix n n ℂ) :
    F.op u * A * F.op u = ∑ v, (F.sign u v * F.coeff A v) • F.op v := by
  conv_lhs => rw [F.eq_sum_coeff A]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    F.op_mul_op_mul_op, smul_smul]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm]

/-- Conjugating by a basis operator multiplies each coefficient by the sign:
`c_v(σ_u A σ_u) = s(u, v) c_v(A)`. -/
theorem coeff_op_mul_mul_op (u v : V) (A : Matrix n n ℂ) :
    F.coeff (F.op u * A * F.op u) v = F.sign u v * F.coeff A v := by
  rw [F.op_mul_mul_op_eq_sum u A, F.coeff_sum_smul]

/-- The heart of Pauli twirling: averaging `(σ_u A σ_u) ρ (σ_u A σ_u)ᴴ` over `u` removes the
cross terms of the expansion of `A`. -/
theorem sum_conj_sandwich (A ρ : Matrix n n ℂ) :
    ∑ u, (F.op u * A * F.op u) * ρ * (F.op u * A * F.op u)ᴴ =
      (Fintype.card V : ℂ) • ∑ v, (Complex.normSq (F.coeff A v) : ℂ) • (F.op v * ρ * F.op v) := by
  have hterm : ∀ v w, ∑ u, F.sign u v * F.coeff A v * star (F.sign u w * F.coeff A w) =
      if v = w then (Fintype.card V : ℂ) * Complex.normSq (F.coeff A v) else 0 := by
    intro v w
    have : ∀ u, F.sign u v * F.coeff A v * star (F.sign u w * F.coeff A w) =
        (F.sign u v * star (F.sign u w)) * (F.coeff A v * star (F.coeff A w)) := fun u ↦ by
      rw [star_mul']
      ring
    simp_rw [this]
    rw [← Finset.sum_mul, F.sum_sign_mul_star]
    split_ifs with h
    · subst h
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm (F.coeff A v)]
    · exact zero_mul _
  simp_rw [F.op_mul_mul_op_eq_sum _ A, F.sum_smul_mul_mul_sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hterm, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, smul_smul]

/-- **Pauli twirling** (Gottesman, Definitions 1.4 and 1.7, pp. 15 and 17): the twirl of a
channel is the Pauli channel whose probability of `σ_v` is the diagonal entry `χ_{v v}` of the
process matrix: `T(E)(ρ) = ∑_v χ_{v v} σ_v ρ σ_v`. -/
theorem map_twirl (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    (F.twirl K).map ρ = ∑ v, (F.chiDiag K v : ℂ) • (F.op v * ρ * F.op v) := by
  have hV : (Fintype.card V : ℂ) ≠ 0 := F.cardV_ne_zero
  have hu : ∀ u, F.op u * K.map (F.op u * ρ * F.op u) * F.op u =
      ∑ k, (F.op u * K.op k * F.op u) * ρ * (F.op u * K.op k * F.op u)ᴴ := fun u ↦ by
    rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, F.conjTranspose_op, Matrix.mul_assoc]
  rw [map_twirl_eq_average]
  simp_rw [hu]
  rw [Finset.sum_comm]
  simp_rw [F.sum_conj_sandwich]
  rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hV, one_smul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_smul, chiDiag, Complex.ofReal_sum]

/-- The Pauli twirl of a channel is the Pauli channel with the diagonal of the process matrix as
its probabilities. -/
theorem twirl_map_eq_pauliMixture (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    (F.twirl K).map ρ = (F.pauliMixture (F.chiDiag K)).map ρ := by
  rw [map_twirl, map_pauliMixture _ (F.chiDiag_nonneg K)]

/-- The twirl depends only on the map of the channel, not on its Kraus operators. -/
theorem twirl_map_eq_of_map_eq {K L : KrausFamily n n} (h : ∀ ρ, K.map ρ = L.map ρ)
    (ρ : Matrix n n ℂ) : (F.twirl K).map ρ = (F.twirl L).map ρ := by
  rw [map_twirl, map_twirl, F.chiDiag_eq_of_map_eq h]

/-- Twirling leaves a Pauli channel unchanged. -/
theorem twirl_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (ρ : Matrix n n ℂ) :
    (F.twirl (F.pauliMixture p)).map ρ = (F.pauliMixture p).map ρ := by
  rw [twirl_map_eq_pauliMixture, F.chiDiag_pauliMixture hp]

/-- Twirling is idempotent. -/
theorem twirl_twirl (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    (F.twirl (F.twirl K)).map ρ = (F.twirl K).map ρ := by
  rw [F.twirl_map_eq_of_map_eq (F.twirl_map_eq_pauliMixture K), twirl_pauliMixture _
    (F.chiDiag_nonneg K), twirl_map_eq_pauliMixture]

/-- The twirl keeps the diagonal of the process matrix: the probability `χ_{v v}` of each basis
error, in particular the entanglement fidelity, is unchanged by twirling. -/
theorem chiDiag_twirl (K : KrausFamily n n) : F.chiDiag (F.twirl K) = F.chiDiag K := by
  rw [F.chiDiag_eq_of_map_eq (F.twirl_map_eq_pauliMixture K),
    F.chiDiag_pauliMixture (F.chiDiag_nonneg K)]

end Twirl2

section Eigenvalue

/-- The eigenvalue `λ_w = ∑_v p_v s(v, w)` of the Pauli channel with probabilities `p` on the
basis operator `σ_w`. -/
noncomputable def eigenvalue (p : V → ℝ) (w : V) : ℂ :=
  ∑ v, (p v : ℂ) * F.sign v w

/-- **A Pauli channel is diagonal on the basis** (Gottesman, Section 1.2.3, p. 15: a Pauli
channel shrinks the Bloch sphere to an ellipsoid along the axes): `E(σ_w) = λ_w σ_w`. -/
theorem map_pauliMixture_op {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (w : V) :
    (F.pauliMixture p).map (F.op w) = F.eigenvalue p w • F.op w := by
  rw [map_pauliMixture _ hp, eigenvalue, Finset.sum_smul]
  simp only [F.op_mul_op_mul_op, smul_smul]

variable [Nonempty n]

/-- The sign characters are also orthogonal in the second argument:
`∑_w s(v, w) conj(s(v', w)) = |V| δ_{v v'}`. -/
theorem sum_sign_mul_star' (v v' : V) :
    ∑ w, F.sign v w * star (F.sign v' w) = if v = v' then (Fintype.card V : ℂ) else 0 := by
  have hV : (Fintype.card V : ℂ) ≠ 0 := F.cardV_ne_zero
  set S : Matrix V V ℂ := Matrix.of F.sign with hS
  have h1 : ((Fintype.card V : ℂ)⁻¹ • Sᴴ) * S = 1 := by
    ext a b
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    have : ∑ u, Sᴴ a u * S u b = if b = a then (Fintype.card V : ℂ) else 0 := by
      rw [← F.sum_sign_mul_star b a]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [S, Matrix.conjTranspose_apply, mul_comm]
    rw [this]
    by_cases hab : a = b
    · subst hab
      simp [hV]
    · simp [hab, Ne.symm hab]
  have h2 : (S * ((Fintype.card V : ℂ)⁻¹ • Sᴴ)) v v' = (1 : Matrix V V ℂ) v v' := by
    rw [mul_eq_one_comm.mp h1]
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul] at h2
  have h3 : ∑ w, S v w * Sᴴ w v' = ∑ w, F.sign v w * star (F.sign v' w) :=
    Finset.sum_congr rfl fun w _ ↦ by simp [S, Matrix.conjTranspose_apply]
  rw [h3] at h2
  by_cases h : v = v'
  · subst h
    simp only [↓reduceIte] at h2 ⊢
    rw [← mul_right_inj' (inv_ne_zero hV), h2, inv_mul_cancel₀ hV]
  · simp only [h, ↓reduceIte] at h2 ⊢
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hV)

/-- **Inversion formula**: the probabilities of a Pauli channel are recovered from its
eigenvalues, `p_v = |V|⁻¹ ∑_w λ_w conj(s(v, w))`. -/
theorem eq_sum_eigenvalue (p : V → ℝ) (v : V) :
    (p v : ℂ) = (Fintype.card V : ℂ)⁻¹ * ∑ w, F.eigenvalue p w * star (F.sign v w) := by
  have hV : (Fintype.card V : ℂ) ≠ 0 := F.cardV_ne_zero
  simp only [eigenvalue, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, F.sum_sign_mul_star', mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ hV, mul_one]

/-- Pauli channels with the same eigenvalues have the same probabilities. -/
theorem eq_of_eigenvalue_eq {p q : V → ℝ} (h : F.eigenvalue p = F.eigenvalue q) : p = q := by
  funext v
  have := F.eq_sum_eigenvalue p v
  rw [h, ← F.eq_sum_eigenvalue q v] at this
  exact_mod_cast this

end Eigenvalue

section Relabel

/-- **Conjugating a Pauli channel by a Clifford-type unitary** (Gottesman, Section 1.4, p. 24: a
gate changes the type of an error): if `U σ_v Uᴴ = c_v σ_{π v}` with `|c_v| = 1`, then
`U E_p(Uᴴ ρ U) Uᴴ` is the Pauli channel with the relabelled probabilities `p ∘ π⁻¹`. -/
theorem conj_map_pauliMixture {U : Matrix n n ℂ} (π : V ≃ V) (c : V → ℂ)
    (hc : ∀ v, star (c v) * c v = 1) (hU : ∀ v, U * F.op v * Uᴴ = c v • F.op (π v))
    {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (ρ : Matrix n n ℂ) :
    U * (F.pauliMixture p).map (Uᴴ * ρ * U) * Uᴴ =
      (F.pauliMixture (p ∘ π.symm)).map ρ := by
  rw [map_pauliMixture _ hp, F.map_pauliMixture (p := p ∘ π.symm) fun v ↦ hp _, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Fintype.sum_equiv π _ _ fun v ↦ ?_
  have hH : U * F.op v * Uᴴ = (U * F.op v * Uᴴ)ᴴ := by
    simp [Matrix.conjTranspose_mul, F.conjTranspose_op, Matrix.mul_assoc]
  have h : U * ((p v : ℂ) • (F.op v * (Uᴴ * ρ * U) * F.op v)) * Uᴴ =
      (p v : ℂ) • ((U * F.op v * Uᴴ) * ρ * (U * F.op v * Uᴴ)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h]
  conv_lhs => rw [show (U * F.op v * Uᴴ) * ρ * (U * F.op v * Uᴴ) =
    (U * F.op v * Uᴴ) * ρ * (U * F.op v * Uᴴ)ᴴ by rw [← hH]]
  rw [hU, Matrix.conjTranspose_smul, F.conjTranspose_op]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc, mul_one]

end Relabel

end HermitianErrorBasis

namespace HermitianErrorBasis

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V n : ι → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

omit [DecidableEq ι] in
/-- A product operator with scalar multiples as factors is the product of the scalars times the
product operator. -/
theorem piKron_smul' {X Y : ι → Type} (c : ι → ℂ) (A : ∀ i, Matrix (X i) (Y i) ℂ) :
    piKron (fun i ↦ c i • A i) = (∏ i, c i) • piKron A := by
  ext x y
  simp only [piKron_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- The tensor product of Hermitian error bases on the sites of a register: the operator of
`j : ∀ i, V i` is `⨂ i, σ_{j i}` (Gottesman, Definition 1.7, p. 17: tensor products of `I`,
`X`, `Y`, `Z`). -/
noncomputable def pi (F : ∀ i, HermitianErrorBasis (V i) (n i)) :
    HermitianErrorBasis (∀ i, V i) (∀ i, n i) where
  op j := piKron fun i ↦ (F i).op (j i)
  sign u v := ∏ i, (F i).sign (u i) (v i)
  conjTranspose_op j := by
    rw [piKron_conjTranspose]
    exact congrArg piKron (funext fun i ↦ (F i).conjTranspose_op _)
  op_mul_self j := by
    rw [piKron_mul]
    exact (congrArg piKron (funext fun i ↦ (F i).op_mul_self _)).trans piKron_one
  op_mul_op_mul_op u v := by
    rw [piKron_mul, piKron_mul, ← piKron_smul']
    exact congrArg piKron (funext fun i ↦ (F i).op_mul_op_mul_op _ _)
  sum_sign_mul_star v w := by
    have h : ∀ u : ∀ i, V i, (∏ i, (F i).sign (u i) (v i)) * star (∏ i, (F i).sign (u i) (w i)) =
        ∏ i, (F i).sign (u i) (v i) * star ((F i).sign (u i) (w i)) := fun u ↦ by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h]
    rw [← Fintype.prod_sum (fun i k ↦ (F i).sign k (v i) * star ((F i).sign k (w i)))]
    simp_rw [(F _).sum_sign_mul_star]
    rw [Fintype.card_pi, Nat.cast_prod]
    by_cases hvw : v = w
    · subst hvw
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
      simp only [hvw, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  trace_op_mul_op v w := by
    rw [piKron_mul, trace_piKron]
    simp_rw [(F _).trace_op_mul_op]
    rw [Fintype.card_pi, Nat.cast_prod]
    by_cases hvw : v = w
    · subst hvw
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
      simp only [hvw, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  card_eq := by
    rw [Fintype.card_pi, Fintype.card_pi, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ (F i).card_eq

theorem pi_op (F : ∀ i, HermitianErrorBasis (V i) (n i)) (j : ∀ i, V i) :
    (pi F).op j = piKron fun i ↦ (F i).op (j i) :=
  rfl

/-- **An independent product of Pauli channels is a Pauli channel** (Gottesman, Definitions 1.7
and 1.8, p. 17): the product of the Pauli channels `E_{p_i}` on the sites is the Pauli channel
of the product basis whose probability of `⨂ i, σ_{j i}` is `∏ i, p_i (j i)`. -/
theorem map_pi_pauliMixture (F : ∀ i, HermitianErrorBasis (V i) (n i)) {p : ∀ i, V i → ℝ}
    (hp : ∀ i v, 0 ≤ p i v) (ρ : Matrix (∀ i, n i) (∀ i, n i) ℂ) :
    (KrausFamily.pi fun i ↦ (F i).pauliMixture (p i)).map ρ =
      ((pi F).pauliMixture fun j ↦ ∏ i, p i (j i)).map ρ := by
  rw [map_pauliMixture _ fun j ↦ Finset.prod_nonneg fun i _ ↦ hp i (j i), KrausFamily.map_apply]
  refine Finset.sum_congr rfl fun (j : ∀ i, V i) _ ↦ ?_
  have hop : (KrausFamily.pi fun i ↦ (F i).pauliMixture (p i)).op j =
      ((∏ i, √(p i (j i)) : ℝ) : ℂ) • (pi F).op j := by
    change piKron (fun i ↦ ((√(p i (j i)) : ℝ) : ℂ) • (F i).op (j i)) = _
    rw [piKron_smul', Complex.ofReal_prod]
    rfl
  rw [hop, Matrix.conjTranspose_smul, (pi F).conjTranspose_op]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Real.mul_self_sqrt (hp _ _)]

end Pi

end HermitianErrorBasis

/-! ### The Pauli basis of `n` qubits -/

namespace Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The character sum of the symplectic form: `∑_u (-1)^{⟨u, x⟩} = 4^n` if `x = 0` and `0`
otherwise. -/
theorem sum_neg_one_pow_form (x : Symp ι F2) :
    ∑ u : Symp ι F2, (-1 : ℂ) ^ (Symp.form u x).val =
      if x = 0 then (Fintype.card (Symp ι F2) : ℂ) else 0 := by
  classical
  have hs := F2.sum_neg_one_pow_hom (R := ℂ) (Symp.form.flip x).toAddMonoidHom
  have hx : (Symp.form.flip x).toAddMonoidHom = 0 ↔ x = 0 :=
    ⟨fun h => Symp.form_nondegenerate.2 x fun u => DFunLike.congr_fun h u,
      fun h => by subst h; ext; simp⟩
  simp only [hx] at hs
  exact hs

omit [Fintype ι] [DecidableEq ι] in
/-- In characteristic two, `v + w = 0` exactly when `v = w`. -/
theorem symp_add_eq_zero_iff {v w : Symp ι F2} : v + w = 0 ↔ v = w := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    revert this
    generalize v i = a
    generalize w i = b
    revert a b
    decide
  · rintro rfl
    funext i
    exact CharTwo.add_self_eq_zero _

/-- The Hermitian Pauli matrices of `n` qubits, the tensor products of `I`, `X`, `Y`, `Z`, as a
Hermitian error basis indexed by the binary symplectic space; the sign of the conjugation is
`(-1)` to the symplectic form (Gottesman, Section 3.1, p. 46, and Proposition 3.14, p. 56). -/
noncomputable def hermBasis (ι : Type) [Fintype ι] [DecidableEq ι] :
    HermitianErrorBasis (Symp ι F2) (ι → F2) where
  op v := toMatrix (herm v)
  sign u v := (-1 : ℂ) ^ (Symp.form u v).val
  conjTranspose_op v := (isHermitian_toMatrix_herm v).eq
  op_mul_self v := toMatrix_mul_self_of_isHermitian (isHermitian_herm v)
  op_mul_op_mul_op u v := by
    rcases F2.eq_zero_or_eq_one (Symp.form u v) with h | h
    · have hc : toMatrix (herm u) * toMatrix (herm v) = toMatrix (herm v) * toMatrix (herm u) :=
        toMatrix_mul_eq_iff.mpr (by simpa using h)
      rw [hc, Matrix.mul_assoc, toMatrix_mul_self_of_isHermitian (isHermitian_herm u),
        Matrix.mul_one, h]
      simp
    · have hc : toMatrix (herm u) * toMatrix (herm v) =
          -(toMatrix (herm v) * toMatrix (herm u)) :=
        toMatrix_mul_eq_neg_iff.mpr (by simpa using h)
      rw [hc, Matrix.neg_mul, Matrix.mul_assoc,
        toMatrix_mul_self_of_isHermitian (isHermitian_herm u), Matrix.mul_one, h]
      simp [show (1 : ZMod 2).val = 1 from rfl]
  sum_sign_mul_star v w := by
    have h : ∀ u : Symp ι F2,
        (-1 : ℂ) ^ (Symp.form u v).val * star ((-1 : ℂ) ^ (Symp.form u w).val) =
          (-1 : ℂ) ^ (Symp.form u (v + w)).val := fun u ↦ by
      rw [map_add, F2.neg_one_pow_val_add, star_pow, star_neg, star_one]
    simp_rw [h, sum_neg_one_pow_form, symp_add_eq_zero_iff]
  trace_op_mul_op v w := by
    rw [trace_toMatrix_herm_mul]
    simp [ZMod.card]
  card_eq := by
    simp only [Fintype.card_fun, Fintype.card_sum, ZMod.card]
    ring

theorem hermBasis_op (v : Symp ι F2) : (hermBasis ι).op v = toMatrix (herm v) :=
  rfl

end Pauli

/-- The Pauli channel on `n` qubits with probability `p v` of the Hermitian Pauli operator
`σ_v` (Gottesman, Definition 1.7, p. 17). -/
noncomputable def multiQubitPauliChannel (ι : Type) [Fintype ι] [DecidableEq ι]
    (p : Symp ι F2 → ℝ) : KrausFamily (ι → F2) (ι → F2) :=
  (Pauli.hermBasis ι).pauliMixture p

/-! ### Correlated noise -/

section Correlated

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The symplectic vector of `Z ⊗ Z ⊗ ⋯ ⊗ Z`. -/
def allZ (ι : Type) : Symp ι F2 :=
  Symp.mk 0 1

omit [DecidableEq ι] in
theorem weight_allZ : Symp.weight (allZ ι) = Fintype.card ι := by
  rw [Symp.weight, allZ, Symp.support_mk]
  simp

/-- The correlated dephasing channel: with probability `1 - p` nothing happens and with
probability `p` every qubit undergoes a phase flip, `Z ⊗ Z ⊗ ⋯ ⊗ Z` (an example of correlated,
non-independent noise; Gottesman, Section 1.3, pp. 17-19). -/
noncomputable def correlatedDephasingChannel (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    KrausFamily (ι → F2) (ι → F2) :=
  KrausFamily.mixture ![1 - p, p] ![1, Pauli.toMatrix (Pauli.herm (allZ ι))]

/-- The correlated dephasing channel with `0 ≤ p ≤ 1` is a quantum channel. -/
theorem isTP_correlatedDephasingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (correlatedDephasingChannel ι p).IsTP := by
  refine KrausFamily.isTP_mixture (fun i ↦ ?_) (by simp [Fin.sum_univ_two]) fun i ↦ ?_
  · fin_cases i
    exacts [sub_nonneg.mpr hp1, hp]
  · fin_cases i
    · simp
    · exact ((Pauli.hermBasis ι).conjTranspose_op _).symm ▸ (Pauli.hermBasis ι).op_mul_self _

/-- The coefficient of an error on at most `t` qubits on the all-`Z` operator vanishes when
`t < n`. -/
theorem coeff_allZ_eq_zero_of_mem_siteErrors {t : ℕ} (ht : t < Fintype.card ι)
    {A : Matrix (ι → F2) (ι → F2) ℂ} (hA : A ∈ siteErrors (fun _ : ι ↦ F2) t) :
    (Pauli.hermBasis ι).coeff A (allZ ι) = 0 := by
  rw [← Pauli.span_toMatrix_weight_le] at hA
  refine (Pauli.hermBasis ι).coeff_eq_zero_of_mem_span ?_ hA
  rintro _ ⟨P, hP, rfl⟩
  have hne : (Pauli.herm (allZ ι) * P).toSymp ≠ 0 := by
    rw [GenPauli.toSymp_mul, Pauli.toSymp_herm, ne_eq, Pauli.symp_add_eq_zero_iff]
    intro h
    have h1 : Symp.weight (allZ ι) ≤ t := by
      rw [h]
      exact hP
    rw [weight_allZ] at h1
    omega
  rw [HermitianErrorBasis.coeff, Pauli.hermBasis_op, ← map_mul, Pauli.trace_toMatrix]
  simp only [hne, ↓reduceIte, mul_zero]

/-- **Correlated noise is not a `t`-qubit error channel** (Gottesman, Sections 1.3.3-1.3.4,
pp. 18-19): the correlated dephasing channel with `p > 0`, although its only error occurs with
probability `p`, has no Kraus decomposition into errors on fewer than `n` qubits: every Kraus
family with the same map has a Kraus operator that is not an error on at most `t < n`
qubits. -/
theorem correlatedDephasingChannel_not_isSiteErrors {p : ℝ} (hp : 0 < p)
    {t : ℕ} (ht : t < Fintype.card ι) {L : KrausFamily (ι → F2) (ι → F2)}
    (hL : ∀ ρ, L.map ρ = (correlatedDephasingChannel ι p).map ρ) : ¬ L.IsSiteErrors t := by
  intro hLt
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h0 : (Pauli.hermBasis ι).chiDiag L (allZ ι) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [coeff_allZ_eq_zero_of_mem_siteErrors ht (hLt k), map_zero]
  have hz : allZ ι ≠ 0 := by
    intro h
    have := weight_allZ (ι := ι)
    rw [h, Symp.weight_zero] at this
    omega
  have h1 : (Pauli.hermBasis ι).chiDiag (correlatedDephasingChannel ι p) (allZ ι) = p := by
    have hI : (Pauli.hermBasis ι).coeff 1 (allZ ι) = 0 := by
      rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) = (Pauli.hermBasis ι).op 0 by
        rw [Pauli.hermBasis_op, Pauli.herm_zero, map_one], HermitianErrorBasis.coeff_op]
      simp [hz]
    have hZ : (Pauli.hermBasis ι).coeff (Pauli.toMatrix (Pauli.herm (allZ ι))) (allZ ι) = 1 := by
      rw [← Pauli.hermBasis_op, HermitianErrorBasis.coeff_op]
      simp
    change ∑ k : Fin 2, Complex.normSq ((Pauli.hermBasis ι).coeff
      (((√((![1 - p, p] : Fin 2 → ℝ) k) : ℝ) : ℂ) •
        (![1, Pauli.toMatrix (Pauli.herm (allZ ι))] : Fin 2 → Matrix _ _ ℂ) k) (allZ ι)) = p
    rw [Fin.sum_univ_two]
    simp only [HermitianErrorBasis.coeff_smul, Matrix.cons_val_zero, Matrix.cons_val_one, hI, hZ,
      mul_zero, mul_one, map_zero, zero_add, Complex.normSq_ofReal, Real.mul_self_sqrt hp.le]
  rw [(Pauli.hermBasis ι).chiDiag_eq_of_map_eq hL, h1] at h0
  exact hp.ne' h0

end Correlated
