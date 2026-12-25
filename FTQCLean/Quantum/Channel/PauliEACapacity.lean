/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.MutualInfoAdditivity
import FTQCLean.Quantum.Channel.ErrorModels

/-!
# The channel mutual information of Pauli channels

For a Pauli channel `E_p(ρ) = ∑_v p_v σ_v ρ σ_v` of a Hermitian error basis `{σ_v}` on a
`d`-dimensional system that contains the identity (the qubit Pauli group, or any nice error
basis of `Twirling`), the channel mutual information is

  `I_max(E_p) = 2 log d - H(p)`   (`chanMutualInfo_pauliMixture`),

with `H(p) = ∑_v -p_v log p_v` the Shannon entropy of the error distribution, so by the
single-letter converse of `FTQCLean.Quantum.Channel.MutualInfoAdditivity` the
entanglement-assisted capacity satisfies `Q_E(E_p) ≤ (2 log d - H(p)) / (2 log 2)`
(`eaCapacity_pauliMixture_le`). For a qubit Pauli channel this is `Q_E ≤ 1 - H₂(p)/2`
(`eaCapacity_pauliChannel_le`), and for the depolarizing channel of Gottesman's Definition 1.3
`Q_E(D_p) ≤ 1 - (h₂(p) + p log₂ 3)/2` (`eaCapacity_depolarizingChannel_le`). These are exactly
the rates achieved by EA stabilizer codes with maximal assistance
(`EAQECC.ea_hashing_bound_maximal`, `EAQECC.ea_hashing_bound_depolarizing`), so for Pauli
channels the EA hashing bound is optimal.

**The upper bound.** Let `ρ` be an input on the system and a reference `S`.

* *Twirl* (`refMutualInfo_le_twirlState`). Apply `σ_u` to the system with probability `1/|V|` and
  record `u` in the reference (`twirlState`). The Pauli channel is covariant under the `σ_u`
  (`HermitianErrorBasis.map_pauliMixture_conj`), so the output is the uniform mixture of the
  orthogonal copies `(σ_u ⊗ |·,u⟩) σ (σ_u ⊗ |·,u⟩)ᴴ` of the old output `σ`. The joint entropy and
  the reference entropy both grow by exactly `log |V|` (`traceEntropy_uniform_isometry_mix`),
  and the system marginal becomes maximally mixed (`ptrR_twirlState`, from the full twirl
  `∑_u σ_u Y σ_u = d tr(Y) · 1`, `HermitianErrorBasis.sum_op_mul_mul_op`); since
  `S(B) ≤ log d`, the mutual information does not decrease.
* *Purify* (`purifyCol`, `ptrRefR_purifyCol`) the twirled input and enlarge the reference; by
  strong subadditivity (`refMutualInfo_ptrRefR_le`) this does not decrease `I(R; B)` either.
* *Pure input with maximally mixed marginal* (`refMutualInfo_blockExt_pauliMixture_col`). The
  vectors `(σ_v ⊗ 1)|ψ⟩` are orthonormal (`col_orthonormal`: `⟨ψ|σ_vσ_w ⊗ 1|ψ⟩ = tr(σ_vσ_w)/d`),
  so the output has entropy `H(p)`; the reference marginal is unchanged and has the entropy
  `log d` of the system marginal (`traceEntropy_ptrL_col`); and the output system marginal is
  `1/d`. Hence `I = 2 log d - H(p)`.

**The lower bound** is the maximally entangled input
(`refMutualInfo_blockExt_pauliMixture_maxEntState`).

**Restrictions.** The equality `Q_E = I_max/(2 log 2)` is not stated as one theorem: the
converse is in the Hilbert-space model of `RegularizedConverse` (codes are arbitrary encoding
and decoding channels with shared maximally entangled pairs), while the achievability
`EAQECC.ea_hashing_bound_maximal` counts the rates of EA stabilizer codes against Pauli noise
in the Pauli-frame model. Bridging the two models (turning a good EA stabilizer code into an
`EACode` of high entanglement fidelity) is not done here.

Sources: C. H. Bennett, P. W. Shor, J. A. Smolin, A. V. Thapliyal, *Entanglement-assisted
classical capacity of noisy quantum channels*, Phys. Rev. Lett. 83 (1999) 3081, and IEEE Trans.
Inf. Theory 48 (2002) 2637 (the value for Pauli and depolarizing channels); T. Brun,
I. Devetak, M.-H. Hsieh, *Correcting quantum errors with entanglement*, Science 314 (2006) 436
(EA stabilizer codes); M. M. Wilde, *Quantum Information Theory*, 2nd ed., Section 21.6;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 18.4
and Chapter 19.

## Main definitions

* `ptrRefR Ω`: discarding a part `K` of the reference `S × K`.
* `purifyCol ρ`: the purification `(√ρ ⊗ 1)|Φ⟩`.
* `tagIso S u`, `twirlOp F u`, `twirlState F ρ`: the twirl with a classical label.

## Main statements

* `blockExt_kron_conj`: a covariant channel commutes with `A ⊗ J`.
* `HermitianErrorBasis.map_pauliMixture_conj`, `HermitianErrorBasis.sum_op_mul_mul_op`:
  covariance and the full twirl.
* `refMutualInfo_ptrRefR_le`: data processing on the reference (strong subadditivity).
* `traceEntropy_ptrL_col`: the two marginals of a pure state have equal entropy.
* `traceEntropy_blockExt_pauliMixture_col`, `refMutualInfo_blockExt_pauliMixture_col`: the
  pure-state formulas.
* `traceEntropy_uniform_isometry_mix`, `refMutualInfo_le_twirlState`: the twirl.
* `chanMutualInfo_pauliMixture`: **`I_max(E_p) = 2 log d - H(p)`**.
* `eaCapacity_pauliMixture_le`, `eaCapacity_pauliChannel_le`,
  `chanMutualInfo_depolarizingChannel`, `eaCapacity_depolarizingChannel_le`: the EA capacity
  converse for Pauli and depolarizing channels.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Conjugating by product operators -/

section KronConj

variable {n S S' : Type} [Fintype n] [Fintype S]

omit [Fintype n] [Fintype S] in
theorem blk_apply' (Y : Matrix (n × S) (n × S) ℂ) (s t : S) (a a' : n) :
    blk Y s t a a' = Y (a, s) (a', t) :=
  rfl

/-- The entries of `(A ⊗ J) X (A ⊗ J)ᴴ`. -/
theorem kron_conj_apply (A : Matrix n n ℂ) (J : Matrix S' S ℂ) (X : Matrix (n × S) (n × S) ℂ)
    (a a' : n) (s t : S') :
    ((A ⊗ₖ J) * X * (A ⊗ₖ J)ᴴ) (a, s) (a', t) =
      ∑ p, ∑ q, A a p.1 * J s p.2 * X p q * (star (A a' q.1) * star (J t q.2)) := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, Finset.sum_mul, star_mul']
  exact Finset.sum_comm

/-- Reversing a three-fold sum. -/
theorem sum_reverse_three {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℂ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z := by
  calc ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ z, ∑ y, f x y z :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, f x y z := Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm

/-- The blocks of `(A ⊗ J) X (A ⊗ J)ᴴ`. -/
theorem blk_kron_conj (A : Matrix n n ℂ) (J : Matrix S' S ℂ) (X : Matrix (n × S) (n × S) ℂ)
    (s t : S') :
    blk ((A ⊗ₖ J) * X * (A ⊗ₖ J)ᴴ) s t =
      ∑ s₁, ∑ t₁, (J s s₁ * star (J t t₁)) • (A * blk X s₁ t₁ * Aᴴ) := by
  ext a a'
  rw [blk_apply', kron_conj_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, blk_apply', Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [sum_reverse_three]
  refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
    Finset.sum_congr rfl fun a₁ _ ↦ ?_
  ring

omit [Fintype n] [Fintype S] in
theorem blk_blockExt (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix (n × S) (n × S) ℂ)
    (s t : S) : blk (blockExt Φ S X) s t = Φ (blk X s t) := by
  ext a a'
  rfl

/-- **A channel covariant under `A` commutes with conjugation by `A ⊗ J`**, for any operator
`J` on the reference. -/
theorem blockExt_kron_conj (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {A : Matrix n n ℂ}
    (hΦ : ∀ Y, Φ (A * Y * Aᴴ) = A * Φ Y * Aᴴ) (J : Matrix S' S ℂ)
    (X : Matrix (n × S) (n × S) ℂ) :
    blockExt Φ S' ((A ⊗ₖ J) * X * (A ⊗ₖ J)ᴴ) = (A ⊗ₖ J) * blockExt Φ S X * (A ⊗ₖ J)ᴴ := by
  ext ⟨b, s⟩ ⟨b', t⟩
  rw [IndependentNoise.blockExt_apply,
    ← blk_apply' ((A ⊗ₖ J) * blockExt Φ S X * (A ⊗ₖ J)ᴴ) s t b b', blk_kron_conj,
    blk_kron_conj]
  simp only [map_sum, map_smul, hΦ, blk_blockExt]

omit [Fintype S] in
/-- A partial trace entry is the trace of a block. -/
theorem ptrL_apply_eq_trace_blk (M : Matrix (n × S) (n × S) ℂ) (s t : S) :
    ptrL M s t = (blk M s t).trace :=
  rfl

omit [Fintype n] in
/-- The partial trace over the system is the sum of the diagonal blocks. -/
theorem ptrR_eq_sum_blk (M : Matrix (n × S) (n × S) ℂ) : ptrR M = ∑ s, blk M s s := by
  ext a a'
  simp only [ptrR, Matrix.sum_apply, blk_apply']

/-- Conjugating the system by an isometry does not change the reference marginal. -/
theorem ptrL_kron_conj [DecidableEq n] {A : Matrix n n ℂ} (hA : Aᴴ * A = 1) (J : Matrix S' S ℂ)
    (X : Matrix (n × S) (n × S) ℂ) :
    ptrL ((A ⊗ₖ J) * X * (A ⊗ₖ J)ᴴ) = J * ptrL X * Jᴴ := by
  ext s t
  rw [ptrL_apply_eq_trace_blk, blk_kron_conj]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hA' : ∀ Y : Matrix n n ℂ, (A * Y * Aᴴ).trace = Y.trace := fun Y ↦ by
    rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul]
  simp only [hA', Matrix.mul_apply, conjTranspose_apply, ptrL_apply_eq_trace_blk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
  ring

/-- Conjugating the reference by an isometry does not change the system marginal. -/
theorem ptrR_kron_conj [Fintype S'] [DecidableEq S] (A : Matrix n n ℂ) {J : Matrix S' S ℂ}
    (hJ : Jᴴ * J = 1) (X : Matrix (n × S) (n × S) ℂ) :
    ptrR ((A ⊗ₖ J) * X * (A ⊗ₖ J)ᴴ) = A * ptrR X * Aᴴ := by
  rw [ptrR_eq_sum_blk, ptrR_eq_sum_blk, Matrix.mul_sum, Matrix.sum_mul]
  simp only [blk_kron_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ t₁, ∑ s, J s s₁ * star (J s t₁) = if t₁ = s₁ then 1 else 0 := fun t₁ ↦ by
    have := congrFun (congrFun hJ t₁) s₁
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end KronConj

end Capacity

/-! ### Signs, covariance and the full twirl of an error basis -/

namespace HermitianErrorBasis

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

/-- The conjugation signs square to one. -/
theorem sign_mul_sign [Nonempty n] (u v : V) : F.sign u v * F.sign u v = 1 := by
  have h1 : F.op u * F.op v * F.op u * (F.op u * F.op v * F.op u) = 1 := by
    calc F.op u * F.op v * F.op u * (F.op u * F.op v * F.op u)
        = F.op u * (F.op v * ((F.op u * F.op u) * F.op v)) * F.op u := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [F.op_mul_self, Matrix.one_mul, F.op_mul_self, Matrix.mul_one, F.op_mul_self]
  rw [F.op_mul_op_mul_op, Matrix.smul_mul, Matrix.mul_smul, smul_smul, F.op_mul_self] at h1
  obtain ⟨a⟩ := ‹Nonempty n›
  have := congrFun (congrFun h1 a) a
  simpa using this

/-- The conjugation signs have modulus one. -/
theorem star_sign_mul_sign [Nonempty n] (u v : V) : star (F.sign u v) * F.sign u v = 1 := by
  rcases mul_self_eq_one_iff.mp (F.sign_mul_sign u v) with h | h <;> simp [h]

/-- The sign of the identity operator is one. -/
theorem sign_eq_one_of_op_eq_one [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) (u : V) :
    F.sign u v₀ = 1 := by
  have h := F.op_mul_op_mul_op u v₀
  rw [h₀, Matrix.mul_one, F.op_mul_self] at h
  obtain ⟨a⟩ := ‹Nonempty n›
  have := congrFun (congrFun h a) a
  simpa using this.symm

/-- **Pauli channels are covariant under the basis operators**:
`E_p(σ_k Y σ_k) = σ_k E_p(Y) σ_k`. -/
theorem map_pauliMixture_conj [Nonempty n] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (k : V)
    (Y : Matrix n n ℂ) :
    (F.pauliMixture p).map (F.op k * Y * (F.op k)ᴴ) =
      F.op k * (F.pauliMixture p).map Y * (F.op k)ᴴ := by
  have h := F.conj_map_pauliMixture (U := F.op k) (Equiv.refl V) (F.sign k)
    (fun v ↦ F.star_sign_mul_sign k v)
    (fun v ↦ by rw [F.conjTranspose_op, F.op_mul_op_mul_op]; rfl) hp (F.op k * Y * (F.op k)ᴴ)
  have hY : (F.op k)ᴴ * (F.op k * Y * (F.op k)ᴴ) * F.op k = Y := by
    rw [F.conjTranspose_op]
    calc F.op k * (F.op k * Y * F.op k) * F.op k =
          (F.op k * F.op k) * Y * (F.op k * F.op k) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [F.op_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hY] at h
  exact h.symm

/-- **The full twirl**: `∑_u σ_u Y σ_u = d tr(Y) · 1` when the basis contains the identity. -/
theorem sum_op_mul_mul_op [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) (Y : Matrix n n ℂ) :
    ∑ u, F.op u * Y * F.op u = ((Fintype.card n : ℂ) * Y.trace) • (1 : Matrix n n ℂ) := by
  have hs : ∀ v, ∑ u, F.sign u v = if v = v₀ then (Fintype.card V : ℂ) else 0 := by
    intro v
    have := F.sum_sign_mul_star v v₀
    simpa [F.sign_eq_one_of_op_eq_one h₀] using this
  conv_lhs => rw [F.eq_sum_coeff Y]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    F.op_mul_op_mul_op, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, hs, mul_ite, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h₀, coeff, h₀, Matrix.one_mul, F.card_eq]
  have hn : (Fintype.card n : ℂ) ≠ 0 := cardC_ne_zero n
  congr 1
  push_cast
  field_simp

end HermitianErrorBasis

namespace Capacity

/-! ### Linearity of the partial traces -/

section PtrLinear

variable {m k ι : Type} [Fintype m] [Fintype k]

omit [Fintype m] in
theorem ptrR_sum' (s : Finset ι) (f : ι → Matrix (m × k) (m × k) ℂ) :
    ptrR (∑ i ∈ s, f i) = ∑ i ∈ s, ptrR (f i) := by
  ext a a'
  simp only [ptrR, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype m] in
theorem ptrR_csmul (c : ℂ) (A : Matrix (m × k) (m × k) ℂ) : ptrR (c • A) = c • ptrR A := by
  ext a a'
  simp [ptrR, Finset.mul_sum]

omit [Fintype k] in
theorem ptrL_sum' (s : Finset ι) (f : ι → Matrix (m × k) (m × k) ℂ) :
    ptrL (∑ i ∈ s, f i) = ∑ i ∈ s, ptrL (f i) := by
  ext a a'
  simp only [ptrL, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype k] in
theorem ptrL_csmul (c : ℂ) (A : Matrix (m × k) (m × k) ℂ) : ptrL (c • A) = c • ptrL A := by
  ext a a'
  simp [ptrL, Finset.mul_sum]

end PtrLinear

/-! ### Discarding part of the reference -/

section DiscardRef

variable {B S K : Type} [Fintype K]

/-- Discarding the part `K` of the reference: the marginal on `B × S` of a matrix on
`B × (S × K)`. -/
noncomputable def ptrRefR (Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ) : Matrix (B × S) (B × S) ℂ :=
  ptrR (reindex (Equiv.prodAssoc B S K).symm (Equiv.prodAssoc B S K).symm Ω)

theorem ptrRefR_apply (Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ) (b b' : B) (s t : S) :
    ptrRefR Ω (b, s) (b', t) = ∑ k, Ω (b, (s, k)) (b', (t, k)) :=
  rfl

theorem ptrR_ptrRefR [Fintype S] (Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ) :
    ptrR (ptrRefR Ω) = ptrR Ω := by
  ext b b'
  simp only [ptrR, ptrRefR_apply, Fintype.sum_prod_type]

theorem trace_ptrRefR [Fintype B] [Fintype S] (Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ) :
    (ptrRefR Ω).trace = Ω.trace := by
  classical
  rw [ptrRefR, trace_ptrR]
  change (reindexHom (Equiv.prodAssoc B S K).symm Ω).trace = _
  rw [ConditionalMovement.QuantumSSA.reindexHom_trace]

theorem ptrRefR_posSemidef [Finite B] [Finite S] {Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ}
    (hΩ : Ω.PosSemidef) :
    (ptrRefR Ω).PosSemidef :=
  ConditionalMovement.QuantumSSA.ptrR_posSemidef (hΩ.submatrix _)

/-- **Data processing for the mutual information** (strong subadditivity): discarding part of the
reference does not increase `I(R; B)`. -/
theorem refMutualInfo_ptrRefR_le [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    [DecidableEq K] {Ω : Matrix (B × (S × K)) (B × (S × K)) ℂ}
    (hΩ : Ω.PosSemidef) (hΩ1 : Ω.trace = 1) : refMutualInfo (ptrRefR Ω) ≤ refMutualInfo Ω := by
  obtain ⟨⟨b, s, k⟩⟩ := Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one hΩ1
  have : Nonempty B := ⟨b⟩
  have : Nonempty K := ⟨k⟩
  set A := reindex (Equiv.prodAssoc B S K).symm (Equiv.prodAssoc B S K).symm Ω with hAdef
  have hA : A.PosSemidef := hΩ.submatrix _
  have hssa := ConditionalMovement.QuantumSSA.strong_subadditivity hA
  have hassoc : ConditionalMovement.QuantumSSA.assocMatrix A = Ω := by
    ext p q
    rfl
  rw [hassoc] at hssa
  have hS : traceEntropy A = traceEntropy Ω := traceEntropy_reindex _ hΩ.isHermitian
  have h2 : ptrL (ptrR A) = ptrR (ptrL Ω) := by
    ext x x'
    simp only [ptrL, ptrR, hAdef, reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply]
    exact Finset.sum_comm
  have h1 : ptrR (ptrR A) = ptrR Ω := ptrR_ptrRefR Ω
  rw [hS] at hssa
  unfold refMutualInfo
  rw [ptrR_ptrRefR]
  change traceEntropy (ptrR Ω) + traceEntropy (ptrL (ptrR A)) - traceEntropy (ptrR A) ≤ _
  rw [h2]
  linarith

/-- Tracing out part of the reference commutes with a channel on the system. -/
theorem ptrRefR_blockExt {α : Type} (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix B B ℂ)
    (Ω : Matrix (α × (S × K)) (α × (S × K)) ℂ) :
    ptrRefR (blockExt Φ (S × K) Ω) = blockExt Φ S (ptrRefR Ω) := by
  ext ⟨b, s⟩ ⟨b', t⟩
  rw [ptrRefR_apply, IndependentNoise.blockExt_apply]
  have h : blk (ptrRefR Ω) s t = ∑ k, blk Ω (s, k) (t, k) := by
    ext a a'
    simp only [blk_apply', ptrRefR_apply, Matrix.sum_apply]
  rw [h, map_sum, Matrix.sum_apply]
  rfl

end DiscardRef

/-! ### Purification -/

section Purification

variable {n S : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S]

/-- The purification `|ψ⟩ = (√ρ ⊗ 1)|Φ⟩` of a state `ρ` on `n × S`, with the copy `n × S` of
the system as the purifying part of the reference. -/
noncomputable def purifyCol (ρ : Matrix (n × S) (n × S) ℂ) : Matrix (n × (S × (n × S))) Unit ℂ :=
  Matrix.of fun x _ ↦ CFC.sqrt ρ (x.1, x.2.1) x.2.2

/-- **Purification**: discarding the purifying part of the reference recovers `ρ`. -/
theorem ptrRefR_purifyCol {ρ : Matrix (n × S) (n × S) ℂ} (hρ : ρ.PosSemidef) :
    ptrRefR (purifyCol ρ * (purifyCol ρ)ᴴ) = ρ := by
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (show (CFC.sqrt ρ).IsHermitian from (CFC.sqrt_nonneg ρ).isSelfAdjoint).eq
  have hC : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  conv_rhs => rw [← hC]
  ext ⟨a, s⟩ ⟨a', t⟩
  simp [ptrRefR_apply, Matrix.mul_apply, purifyCol]

end Purification

/-! ### Pure states -/

section PureState

variable {n S : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S]

omit [DecidableEq n] in
/-- `ψᴴ (M ⊗ 1) ψ = tr(M · tr_S(ψψᴴ))`. -/
theorem col_conj_kron_one_mul (ψ : Matrix (n × S) Unit ℂ) (M : Matrix n n ℂ) :
    ψᴴ * (M ⊗ₖ (1 : Matrix S S ℂ)) * ψ =
      (M * ptrR (ψ * ψᴴ)).trace • (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, ptrR, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, Finset.univ_unique, Finset.sum_singleton]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sum_reverse_three]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- **The two marginals of a pure state have the same entropy.** -/
theorem traceEntropy_ptrL_col (ψ : Matrix (n × S) Unit ℂ) :
    traceEntropy (ptrL (ψ * ψᴴ)) = traceEntropy (ptrR (ψ * ψᴴ)) := by
  set D : Matrix n S ℂ := Matrix.of fun a s ↦ ψ (a, s) ()
  have h1 : ptrR (ψ * ψᴴ) = D * Dᴴ := by
    ext a a'
    simp [ptrR, Matrix.mul_apply, D]
  have h2 : ptrL (ψ * ψᴴ) = (Dᴴ * D)ᵀ := by
    ext s s'
    simp only [ptrL, Matrix.mul_apply, conjTranspose_apply, transpose_apply, D, of_apply,
      Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [h1, h2, ConditionalMovement.QuantumSSA.traceEntropy_transpose
    (isHermitian_conjTranspose_mul_self D), ← ConditionalMovement.QuantumSSA.traceEntropy_gram]

end PureState

/-! ### The Pauli channel on a pure state with a maximally mixed marginal -/

section PauliPure

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n) {S : Type} [Fintype S] [DecidableEq S]

/-- `E_p ⊗ id_S` is the mixture of the conjugations by `σ_v ⊗ 1`. -/
theorem blockExt_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (X : Matrix (n × S) (n × S) ℂ) :
    blockExt (F.pauliMixture p).map S X =
      ∑ v, (p v : ℂ) • ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * X * (F.op v ⊗ₖ (1 : Matrix S S ℂ))ᴴ) := by
  ext ⟨b, s⟩ ⟨b', t⟩
  rw [IndependentNoise.blockExt_apply, F.map_pauliMixture hp]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  rw [← blk_apply' ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * X * (F.op v ⊗ₖ (1 : Matrix S S ℂ))ᴴ) s t b b',
    blk_kron_conj, F.conjTranspose_op]
  simp [Matrix.one_apply, apply_ite (fun M : Matrix n n ℂ ↦ M b b')]

variable [Nonempty n]

/-- The `σ_v`-images of a pure state whose system marginal is maximally mixed are orthonormal:
`⟨ψ| σ_v σ_w ⊗ 1 |ψ⟩ = tr(σ_v σ_w) / d = δ_{vw}`. -/
theorem col_orthonormal {ψ : Matrix (n × S) Unit ℂ}
    (hψ : ptrR (ψ * ψᴴ) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) (v w : V) :
    ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * ψ)ᴴ * ((F.op w ⊗ₖ (1 : Matrix S S ℂ)) * ψ) =
      if v = w then 1 else 0 := by
  have h : ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * ψ)ᴴ * ((F.op w ⊗ₖ (1 : Matrix S S ℂ)) * ψ) =
      ψᴴ * ((F.op v * F.op w) ⊗ₖ (1 : Matrix S S ℂ)) * ψ := by
    rw [conjTranspose_mul, conjTranspose_kronecker, F.conjTranspose_op, conjTranspose_one,
      ← Matrix.mul_one (1 : Matrix S S ℂ), mul_kronecker_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h, col_conj_kron_one_mul, hψ, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    F.trace_op_mul_op]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
  · simp

/-- **The output entropy of a Pauli channel on a pure state with maximally mixed marginal** is
the Shannon entropy of the error distribution: the images `(σ_v ⊗ 1)|ψ⟩` are orthonormal. -/
theorem traceEntropy_blockExt_pauliMixture_col {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    {ψ : Matrix (n × S) Unit ℂ}
    (hψ : ptrR (ψ * ψᴴ) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) :
    traceEntropy (blockExt (F.pauliMixture p).map S (ψ * ψᴴ)) = ∑ v, Real.negMulLog (p v) := by
  rw [blockExt_pauliMixture F hp]
  have h : ∀ v, (p v : ℂ) • ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * (ψ * ψᴴ) *
      (F.op v ⊗ₖ (1 : Matrix S S ℂ))ᴴ) = p v • (((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * ψ) *
        (1 : Matrix Unit Unit ℂ) * ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * ψ)ᴴ) := by
    intro v
    rw [Matrix.mul_one, conjTranspose_mul, ← Complex.coe_smul]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [traceEntropy_sum_isometry_conj (fun v ↦ (F.op v ⊗ₖ (1 : Matrix S S ℂ)) * ψ)
    (fun v ↦ by rw [col_orthonormal F hψ]; simp)
    (fun v w hvw ↦ by rw [col_orthonormal F hψ]; simp [hvw]) hp (fun _ ↦ PosSemidef.one)
    (fun _ ↦ by simp)]
  have h1 : traceEntropy (1 : Matrix Unit Unit ℂ) = 0 := by
    have := traceEntropy_smul_one (k := Unit) 1
    rw [one_smul] at this
    rw [this]
    simp
  simp [h1]

omit [DecidableEq S] [Nonempty n] in
/-- The system marginal of the output of a unital Pauli channel. -/
theorem ptrR_blockExt_pauliMixture {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    {X : Matrix (n × S) (n × S) ℂ}
    (hX : ptrR X = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) :
    ptrR (blockExt (F.pauliMixture p).map S X) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ) := by
  classical
  rw [blockExt_pauliMixture F hp, ptrR_sum']
  have hJ : (1 : Matrix S S ℂ)ᴴ * 1 = 1 := by simp
  have hterm : ∀ v, ptrR ((p v : ℂ) • ((F.op v ⊗ₖ (1 : Matrix S S ℂ)) * X *
      (F.op v ⊗ₖ (1 : Matrix S S ℂ))ᴴ)) =
        (p v * ((Fintype.card n : ℝ))⁻¹) • (1 : Matrix n n ℂ) := by
    intro v
    rw [ptrR_csmul, ptrR_kron_conj _ hJ, hX, F.conjTranspose_op, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, F.op_mul_self, ← Complex.coe_smul, smul_smul,
      ← Complex.ofReal_mul, Complex.coe_smul]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Finset.sum_mul, hp1, one_mul]

/-- **The mutual information of a Pauli channel on a pure state with maximally mixed marginal**:
`I(S; B) = 2 log d - H(p)`. -/
theorem refMutualInfo_blockExt_pauliMixture_col {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) {ψ : Matrix (n × S) Unit ℂ}
    (hψ : ptrR (ψ * ψᴴ) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) :
    refMutualInfo (blockExt (F.pauliMixture p).map S (ψ * ψᴴ)) =
      2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v) := by
  have hd : traceEntropy (((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) =
      Real.log (Fintype.card n) := by
    rw [traceEntropy_smul_one, Real.negMulLog, Real.log_inv]
    have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  rw [refMutualInfo, ptrR_blockExt_pauliMixture F hp hp1 hψ,
    ptrL_blockExt_of_isTP (F.isTP_pauliMixture hp hp1), traceEntropy_ptrL_col, hψ,
    traceEntropy_blockExt_pauliMixture_col F hp hψ, hd]
  ring

/-- **The upper bound for inputs with a maximally mixed system marginal**: purify, enlarge the
reference (strong subadditivity), and use the pure-state formula. -/
theorem refMutualInfo_blockExt_pauliMixture_le_of_ptrR {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) {ρ : Matrix (n × S) (n × S) ℂ} (hρ : ρ.PosSemidef)
    (hρA : ptrR ρ = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) :
    refMutualInfo (blockExt (F.pauliMixture p).map S ρ) ≤
      2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v) := by
  set ψ := purifyCol ρ
  have hΩ : ptrRefR (ψ * ψᴴ) = ρ := ptrRefR_purifyCol hρ
  have hψ : ptrR (ψ * ψᴴ) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ) := by
    rw [← ptrR_ptrRefR, hΩ, hρA]
  have hΩp : (ψ * ψᴴ).PosSemidef := posSemidef_self_mul_conjTranspose ψ
  have hΩ1 : (ψ * ψᴴ).trace = 1 := by
    rw [← trace_ptrR, hψ, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hN := F.isTP_pauliMixture hp hp1
  obtain ⟨hσ, hσ1⟩ := blockExt_state hN hΩp hΩ1
  calc refMutualInfo (blockExt (F.pauliMixture p).map S ρ)
      = refMutualInfo (ptrRefR (blockExt (F.pauliMixture p).map (S × (n × S)) (ψ * ψᴴ))) := by
        rw [ptrRefR_blockExt, hΩ]
    _ ≤ refMutualInfo (blockExt (F.pauliMixture p).map (S × (n × S)) (ψ * ψᴴ)) :=
        refMutualInfo_ptrRefR_le hσ hσ1
    _ = 2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v) :=
        refMutualInfo_blockExt_pauliMixture_col F hp hp1 hψ

/-- The maximally entangled input attains `2 log d - H(p)`. -/
theorem refMutualInfo_blockExt_pauliMixture_maxEntState {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) :
    refMutualInfo (blockExt (F.pauliMixture p).map n (maxEntState n)) =
      2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v) :=
  refMutualInfo_blockExt_pauliMixture_col F hp hp1 (ψ := maxEntCol n) ptrR_maxEntState

end PauliPure

/-! ### The twirl with a classical label -/

section Twirl

/-- **Entropy of a uniform mixture of orthogonal isometric copies**:
`S(|V|⁻¹ ∑_u W_u X W_uᴴ) = S(X) + log |V|`. -/
theorem traceEntropy_uniform_isometry_mix {V B C : Type} [Fintype V] [Nonempty V] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (W : V → Matrix B C ℂ)
    (hW : ∀ u, (W u)ᴴ * W u = 1) (hWW : ∀ u w, u ≠ w → (W u)ᴴ * W w = 0)
    {X : Matrix C C ℂ} (hX : X.PosSemidef) (hX1 : X.trace = 1) :
    traceEntropy (∑ u, ((Fintype.card V : ℝ))⁻¹ • (W u * X * (W u)ᴴ)) =
      traceEntropy X + Real.log (Fintype.card V) := by
  rw [traceEntropy_sum_isometry_conj (c := fun _ ↦ C) W hW hWW (fun _ ↦ by positivity)
    (fun _ ↦ hX) (fun _ ↦ hX1)]
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv]
  field_simp

/-- The isometry `|s⟩ ↦ |s⟩|u⟩` that tags the reference with the classical label `u`. -/
def tagIso (S : Type) [DecidableEq S] {V : Type} [DecidableEq V] (u : V) : Matrix (S × V) S ℂ :=
  Matrix.of fun x s ↦ if x.1 = s ∧ x.2 = u then 1 else 0

theorem tagIso_conj_mul {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (u w : V) : (tagIso S u)ᴴ * tagIso S w = if u = w then 1 else 0 := by
  ext s s'
  simp only [tagIso, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  split_ifs with h
  · subst h
    simp [Matrix.one_apply, ite_and, eq_comm]
  · simp only [ite_and]
    simp [Ne.symm h]

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n) {S : Type} [Fintype S] [DecidableEq S]

/-- The operator `σ_u ⊗ |·, u⟩` of the twirl. -/
noncomputable def twirlOp (u : V) : Matrix (n × (S × V)) (n × S) ℂ :=
  F.op u ⊗ₖ tagIso S u

theorem twirlOp_conj_mul (u w : V) :
    (twirlOp F (S := S) u)ᴴ * twirlOp F (S := S) w = if u = w then 1 else 0 := by
  rw [twirlOp, twirlOp, conjTranspose_kronecker, ← mul_kronecker_mul, tagIso_conj_mul,
    F.conjTranspose_op]
  split_ifs with h
  · subst h
    rw [F.op_mul_self, one_kronecker_one]
  · rw [kronecker_zero]

/-- The **twirled input**: `σ_u` applied to the system with probability `1/|V|`, with the label `u`
recorded in the reference. -/
noncomputable def twirlState (ρ : Matrix (n × S) (n × S) ℂ) :
    Matrix (n × (S × V)) (n × (S × V)) ℂ :=
  ∑ u, ((Fintype.card V : ℝ))⁻¹ • (twirlOp F u * ρ * (twirlOp F u)ᴴ)

theorem twirlState_posSemidef {ρ : Matrix (n × S) (n × S) ℂ} (hρ : ρ.PosSemidef) :
    (twirlState F ρ).PosSemidef :=
  posSemidef_sum _ fun u _ ↦ (hρ.mul_mul_conjTranspose_same _).smul (by positivity)

theorem nonempty_index (F : HermitianErrorBasis V n) [Nonempty n] : Nonempty V := by
  have h := F.card_eq
  have : 0 < Fintype.card V := by
    rw [h]
    exact pow_pos Fintype.card_pos 2
  exact Fintype.card_pos_iff.mp this

variable [Nonempty n]

theorem trace_twirlState {ρ : Matrix (n × S) (n × S) ℂ} (hρ1 : ρ.trace = 1) :
    (twirlState F ρ).trace = 1 := by
  have := nonempty_index F
  have hV : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [twirlState, Matrix.trace_sum, Matrix.trace_smul]
  simp only [Matrix.trace_mul_cycle (twirlOp F _), twirlOp_conj_mul, ite_true, Matrix.one_mul,
    hρ1]
  simp [Complex.real_smul, hV]

/-- The twirled input has a maximally mixed system marginal (when the basis contains `1`). -/
theorem ptrR_twirlState {v₀ : V} (h₀ : F.op v₀ = 1) {ρ : Matrix (n × S) (n × S) ℂ}
    (hρ1 : ρ.trace = 1) :
    ptrR (twirlState F ρ) = ((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ) := by
  have hiso : ∀ u : V, (tagIso S u)ᴴ * tagIso S u = 1 := fun u ↦ by
    rw [tagIso_conj_mul]; simp
  simp only [twirlState, ptrR_sum', ConditionalMovement.QuantumSSA.ptrR_smul, twirlOp,
    ptrR_kron_conj _ (hiso _), F.conjTranspose_op]
  rw [← Finset.smul_sum, F.sum_op_mul_mul_op h₀, trace_ptrR, hρ1, mul_one, F.card_eq,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  push_cast
  field_simp

/-- The Pauli channel commutes with the twirl. -/
theorem blockExt_twirlState {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (ρ : Matrix (n × S) (n × S) ℂ) :
    blockExt (F.pauliMixture p).map (S × V) (twirlState F ρ) =
      ∑ u, ((Fintype.card V : ℝ))⁻¹ •
        (twirlOp F u * blockExt (F.pauliMixture p).map S ρ * (twirlOp F u)ᴴ) := by
  rw [twirlState, ← IndependentNoise.blockExtLin_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Complex.coe_smul, map_smul, IndependentNoise.blockExtLin_apply, twirlOp,
    blockExt_kron_conj _ (F.map_pauliMixture_conj hp u), Complex.coe_smul]

/-- **The twirl does not decrease the mutual information**: `I(S; B)` of the output on `ρ` is at
most `I(SV; B)` of the output on the twirled input. -/
theorem refMutualInfo_le_twirlState {v₀ : V} (h₀ : F.op v₀ = 1) {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) {ρ : Matrix (n × S) (n × S) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    refMutualInfo (blockExt (F.pauliMixture p).map S ρ) ≤
      refMutualInfo (blockExt (F.pauliMixture p).map (S × V) (twirlState F ρ)) := by
  have := nonempty_index F
  have hN := F.isTP_pauliMixture hp hp1
  obtain ⟨hσ, hσ1⟩ := blockExt_state hN hρ hρ1
  set σ := blockExt (F.pauliMixture p).map S ρ
  have hW : ∀ u, (twirlOp F (S := S) u)ᴴ * twirlOp F (S := S) u = 1 := fun u ↦
    (twirlOp_conj_mul F u u).trans (by simp)
  have hWW : ∀ u w, u ≠ w → (twirlOp F (S := S) u)ᴴ * twirlOp F (S := S) w = 0 := fun u w h ↦
    (twirlOp_conj_mul F u w).trans (by simp [h])
  have hT : ∀ u w : V, u ≠ w → (tagIso S u)ᴴ * tagIso S w = 0 := fun u w h ↦ by
    rw [tagIso_conj_mul]; simp [h]
  have hT1 : ∀ u : V, (tagIso S u)ᴴ * tagIso S u = 1 := fun u ↦ by
    rw [tagIso_conj_mul]; simp
  have hS := traceEntropy_uniform_isometry_mix (twirlOp F) hW hWW hσ hσ1
  have hL : ptrL (∑ u, ((Fintype.card V : ℝ))⁻¹ • (twirlOp F u * σ * (twirlOp F u)ᴴ)) =
      ∑ u, ((Fintype.card V : ℝ))⁻¹ • (tagIso S u * ptrL σ * (tagIso S u)ᴴ) := by
    simp only [ptrL_sum', ConditionalMovement.QuantumSSA.ptrL_smul, twirlOp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ptrL_kron_conj (by rw [F.conjTranspose_op, F.op_mul_self])]
  have hLS := traceEntropy_uniform_isometry_mix (tagIso S) hT1 hT
    (ConditionalMovement.QuantumSSA.ptrL_posSemidef hσ)
    (by rw [ConditionalMovement.QuantumSSA.trace_ptrL, hσ1])
  have hR := ptrR_blockExt_pauliMixture F hp hp1 (ptrR_twirlState F h₀ hρ1)
  have hRσ := traceEntropy_le_log_card (ConditionalMovement.QuantumSSA.ptrR_posSemidef hσ)
    (by rw [trace_ptrR, hσ1])
  have hd : traceEntropy (((Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)) =
      Real.log (Fintype.card n) := by
    rw [traceEntropy_smul_one, Real.negMulLog, Real.log_inv]
    have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  rw [refMutualInfo, refMutualInfo, hR, blockExt_twirlState F hp, hL, hS, hLS, hd]
  linarith

end Twirl

/-! ### The channel mutual information and the entanglement-assisted capacity -/

section Value

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  (F : HermitianErrorBasis V n)

theorem trace_maxEntState (k : Type) [Fintype k] [DecidableEq k] [Nonempty k] :
    (maxEntState k).trace = 1 := by
  rw [maxEntState, Matrix.trace_mul_comm, maxEntCol_isometry]
  simp

/-- **The channel mutual information of a Pauli channel** (of any error basis containing the
identity, on a `d`-dimensional system): `I_max(E_p) = 2 log d - H(p)`, attained by the maximally
entangled input. -/
theorem chanMutualInfo_pauliMixture {v₀ : V} (h₀ : F.op v₀ = 1) {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    chanMutualInfo (F.pauliMixture p) =
      2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v) := by
  have hN := F.isTP_pauliMixture hp hp1
  refine le_antisymm (csSup_le ⟨0, zero_mem_mutualInfoValues hN⟩ ?_) ?_
  · rintro _ ⟨M, ρ, hρ, hρ1, rfl⟩
    exact (refMutualInfo_le_twirlState F h₀ hp hp1 hρ hρ1).trans
      (refMutualInfo_blockExt_pauliMixture_le_of_ptrR F hp hp1 (twirlState_posSemidef F hρ)
        (ptrR_twirlState F h₀ hρ1))
  · rw [← refMutualInfo_blockExt_pauliMixture_maxEntState F hp hp1]
    exact refMutualInfo_le_chanMutualInfo hN (maxEntState_posSemidef n) (trace_maxEntState n)

/-- **The entanglement-assisted capacity of a Pauli channel is at most
`(2 log d - H(p)) / (2 log 2)`** (the converse of Bennett–Shor–Smolin–Thapliyal). -/
theorem eaCapacity_pauliMixture_le {v₀ : V} (h₀ : F.op v₀ = 1) {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    eaCapacity (F.pauliMixture p) ≤
      (2 * Real.log (Fintype.card n) - ∑ v, Real.negMulLog (p v)) / (2 * Real.log 2) :=
  chanMutualInfo_pauliMixture F h₀ hp hp1 ▸
    eaCapacity_le_chanMutualInfo (F.isTP_pauliMixture hp hp1)

end Value

/-! ### Qubit Pauli channels and the depolarizing channel -/

section Qubit

theorem qubitBasis_op_zero : qubitBasis.op 0 = 1 :=
  rfl

/-- **`I_max` of a qubit Pauli channel**: `2 log 2 - H(p)`. -/
theorem chanMutualInfo_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    chanMutualInfo (pauliChannel p) = 2 * Real.log 2 - ∑ v, Real.negMulLog (p v) := by
  rw [pauliChannel_eq, chanMutualInfo_pauliMixture qubitBasis qubitBasis_op_zero hp hp1,
    ZMod.card]
  norm_num

/-- **The EA capacity of a qubit Pauli channel is at most `1 - H(p)/2` qubits per use** (entropy
in bits). `EAQECC.ea_hashing_bound_maximal` achieves every rate `R < 1 - H₂(p)/2` with EA
stabilizer codes, so this is the entanglement-assisted quantum capacity of the channel. -/
theorem eaCapacity_pauliChannel_le {p : Fin 4 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    eaCapacity (pauliChannel p) ≤ 1 - (∑ v, Real.negMulLog (p v)) / (2 * Real.log 2) := by
  have h := eaCapacity_le_chanMutualInfo (isTP_pauliChannel hp hp1)
  rw [chanMutualInfo_pauliChannel hp hp1] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine h.trans_eq ?_
  field_simp

/-- The Shannon entropy of the depolarizing distribution is `h(p) + p log 3`. -/
theorem sum_negMulLog_depolarizing (p : ℝ) :
    ∑ v, Real.negMulLog ((![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) v) =
      Real.binEntropy p + p * Real.log 3 := by
  rw [Fin.sum_univ_four, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp only [Real.negMulLog, Real.log_div hp (by norm_num : (3 : ℝ) ≠ 0)]
    ring

/-- **`I_max` of the depolarizing channel**: `2 log 2 - h(p) - p log 3`. -/
theorem chanMutualInfo_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    chanMutualInfo (depolarizingChannel p) =
      2 * Real.log 2 - (Real.binEntropy p + p * Real.log 3) := by
  have hw : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hs : ∑ i, (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i = 1 := by
    simp only [Fin.sum_univ_four]
    simp
    ring
  rw [depolarizingChannel, chanMutualInfo_pauliChannel hw hs, sum_negMulLog_depolarizing]

/-- **The EA capacity of the depolarizing channel** is at most `1 - (h(p) + p log₂ 3)/2`, the
rate that `EAQECC.ea_hashing_bound_depolarizing` achieves with maximal assistance. -/
theorem eaCapacity_depolarizingChannel_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eaCapacity (depolarizingChannel p) ≤
      1 - (Real.binEntropy p + p * Real.log 3) / (2 * Real.log 2) := by
  have h := eaCapacity_le_chanMutualInfo (isTP_depolarizingChannel hp0 hp1)
  rw [chanMutualInfo_depolarizingChannel hp0 hp1] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine h.trans_eq ?_
  field_simp

end Qubit

end Capacity
