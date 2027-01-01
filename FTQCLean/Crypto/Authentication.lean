/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Twirling
import FTQCLean.Stabilizer.Bounds.CodeCounting
import FTQCLean.Pauli.Matrix.Qudit

/-!
# Quantum encryption and quantum authentication

**The quantum one-time pad.** A *unitary error basis* of the operators on `ℂ^n` is a family of
`|n|²` unitaries `U_v`, orthogonal for the Hilbert-Schmidt pairing: `tr (U_vᴴ U_w) = 0` for
`v ≠ w` (Knill's nice error bases; the Pauli operators on qubits or qudits are the examples).
Encrypting a state `ρ` with a uniformly random key `v`, `ρ ↦ U_v ρ U_vᴴ`, sends every state to
the maximally mixed state: `|n|⁻² ∑_v U_v ρ U_vᴴ = (tr ρ / |n|) 1`. The ciphertext therefore
carries no information about the plaintext (perfect secrecy), while the holder of the key decrypts
with `U_vᴴ`. For `n` qubits this uses `2 n` bits of key, and `2 n` bits are necessary: any
channel sending every state to the maximally mixed state has at least `|n|²` Kraus operators, so
any private quantum channel built from a mixture of keyed unitaries needs at least `4^n` keys
(Ambainis-Mosca-Tapp-de Wolf 2000, Boykin-Roychowdhury 2003). The proof here is a rank
argument: the Kraus operators, read as the columns of an `|n|² × |K|` matrix `M`, satisfy
`M Mᴴ = |n|⁻¹ 1`.

**Purity testing and authentication.** In the authentication scheme of Barnum, Crépeau,
Gottesman, Smith and Tapp (2002) the sender encodes the message in a secret stabilizer code
`S_κ` chosen by the key `κ` from a family, and encrypts with the Pauli one-time pad. Averaging
over the pad turns any attack `A` of the adversary into the Pauli channel with probabilities
`p_v = χ_{v v}(A)`, the diagonal of the process matrix (Pauli twirling,
`HermitianErrorBasis.map_twirl`). The receiver undoes the pad and accepts exactly when the
syndrome is trivial, that is, when the Pauli error `v` is in the normalizer `N(S_κ)`; the message
is damaged when `v ∉ S_κ`. A family is a *stabilizer purity testing code with error `ε`* when every
nonidentity Pauli error is an undetected logical error (in `N(S_κ) \ S_κ`) for at most a
fraction `ε` of the keys. Then for every attack the probability, averaged over the keys, that
the receiver accepts a damaged message is at most `ε (1 - p_I)`, where `p_I` is the probability
that the twirled attack does nothing.

The family of all `[[n, k]]` stabilizer codes is a purity test: by the transitivity of the
Clifford group on nonidentity Paulis (Gottesman, eq. (7.3)), every nonidentity Pauli is an
undetected logical error for the same fraction `(2^(n+k) - 2^(n-k)) / (4^n - 1)` of the codes,
and this is at most `2^-(n - k)`. This is the soundness of Clifford-code authentication with
`s = n - k` check qubits (Aharonov, Ben-Or, Eban 2008).

Sources:
* A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private quantum channels*, FOCS 2000: the quantum
  one-time pad and the `2 n`-bit lower bound.
* H. Barnum, C. Crépeau, D. Gottesman, A. Smith, A. Tapp, *Authentication of quantum messages*,
  FOCS 2002: purity testing codes and the authentication scheme.
* D. Aharonov, M. Ben-Or, E. Eban, *Interactive proofs for quantum computations*, 2008: the
  Clifford authentication scheme.
* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 21.2 (title only);
  Sections 1.2.3 and 3.1 (Pauli bases), eq. (7.3) (the counting of codes).

## Main definitions

* `IsUnitaryErrorBasis U`: a unitary error basis.
* `IsUnitaryErrorBasis.entryMatrix U`: the matrix of the entries of the basis.
* `oneTimePad U`: the encryption channel `ρ ↦ |V|⁻¹ ∑_v U_v ρ U_vᴴ` with a uniformly random key.
* `StabCode.IsUndetectedLogical S v`: `v ∈ N(S) \ S`.
* `StabCode.IsPurityTest S ε`: stabilizer purity testing codes.

## Main statements

* `IsUnitaryErrorBasis.sum_mul_mul_conjTranspose`: `∑_v U_v ρ U_vᴴ = |n| tr ρ 1`.
* `IsUnitaryErrorBasis.map_oneTimePad`, `IsUnitaryErrorBasis.isTP_oneTimePad`,
  `IsUnitaryErrorBasis.map_oneTimePad_eq_of_trace_eq`, `IsUnitaryErrorBasis.decrypt`:
  **the quantum one-time pad is perfectly secret** and decrypts correctly.
* `HermitianErrorBasis.isUnitaryErrorBasis`, `QuditPauli.isUnitaryErrorBasis`: the Pauli bases
  of qubits and of qudits; `Pauli.map_oneTimePad`: the `n`-qubit Pauli one-time pad.
* `KrausFamily.card_mul_card_le_card_index`, `KrausFamily.card_sq_le_card_index_of_private`,
  `KrausFamily.four_pow_le_card_index_of_private`: **`2 n` bits of key are necessary**.
* `StabCode.IsPurityTest.sum_le`, `StabCode.IsPurityTest.average_chiDiag_le`: **soundness of
  authentication** with a purity testing code.
* `StabCode.card_undetectedLogical_eq`, `StabCode.isPurityTest_numLogical`,
  `StabCode.average_chiDiag_le_numLogical`: the `[[n, k]]` stabilizer codes form a purity test
  with error at most `2^-(n-k)`.
-/

open Matrix

/-! ### Unitary error bases and the quantum one-time pad -/

/-- A **unitary error basis** of the operators on `ℂ^n` (Knill 1996): `|n|²` unitaries, orthogonal
for the Hilbert-Schmidt pairing `⟨A, B⟩ = tr (Aᴴ B)`. -/
structure IsUnitaryErrorBasis {V n : Type} [Fintype V] [Fintype n] [DecidableEq n]
    (U : V → Matrix n n ℂ) : Prop where
  /-- Each operator of the basis is unitary. -/
  conjTranspose_mul_self : ∀ v, (U v)ᴴ * U v = 1
  /-- Distinct operators of the basis are orthogonal for the Hilbert-Schmidt pairing. -/
  trace_conjTranspose_mul : ∀ v w, v ≠ w → ((U v)ᴴ * U w).trace = 0
  /-- There are `|n|²` operators. -/
  card_eq : Fintype.card V = Fintype.card n ^ 2

namespace IsUnitaryErrorBasis

variable {V n : Type} [Fintype V] [Fintype n] [DecidableEq n] {U : V → Matrix n n ℂ}

/-- The `|n|² × |V|` matrix whose column `v` lists the entries of `U v`. -/
def entryMatrix (U : V → Matrix n n ℂ) : Matrix (n × n) V ℂ :=
  of fun p v ↦ U v p.1 p.2

/-- The Hilbert-Schmidt pairings of the basis: `tr (U_vᴴ U_w) = |n|` if `v = w` and `0`
otherwise. -/
theorem trace_conjTranspose_mul_eq [DecidableEq V] (h : IsUnitaryErrorBasis U) (v w : V) :
    ((U v)ᴴ * U w).trace = if v = w then (Fintype.card n : ℂ) else 0 := by
  split_ifs with hvw
  · rw [hvw, h.conjTranspose_mul_self, trace_one]
  · exact h.trace_conjTranspose_mul v w hvw

omit [DecidableEq n] in
/-- The Hilbert-Schmidt pairing as the dot product of the columns of the entry matrix. -/
theorem trace_conjTranspose_mul_eq_sum (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace = ∑ p : n × n, star (A p.1 p.2) * B p.1 p.2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The columns of the entry matrix are orthogonal, each of squared norm `|n|`. -/
theorem conjTranspose_entryMatrix_mul [DecidableEq V] (h : IsUnitaryErrorBasis U) :
    (entryMatrix U)ᴴ * entryMatrix U = (Fintype.card n : ℂ) • 1 := by
  ext v w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ← h.trace_conjTranspose_mul_eq v w, trace_conjTranspose_mul_eq_sum]
  rfl

/-- **Completeness of a unitary error basis**: the entry matrix is square, so its rows are
orthogonal as well, `M Mᴴ = |n| 1`, that is, `∑_v U_v(a, x) conj (U_v(b, y)) = |n| δ_{a b} δ_{x y}`.
-/
theorem entryMatrix_mul_conjTranspose (h : IsUnitaryErrorBasis U) :
    entryMatrix U * (entryMatrix U)ᴴ = (Fintype.card n : ℂ) • 1 := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : V ≃ n × n :=
    Fintype.equivOfCardEq (by rw [h.card_eq, Fintype.card_prod, sq])
  have h1 : ((Fintype.card n : ℂ)⁻¹ • (entryMatrix U)ᴴ) * entryMatrix U = 1 := by
    rw [Matrix.smul_mul, h.conjTranspose_entryMatrix_mul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have h2 := (mul_eq_one_comm_of_equiv e).mp h1
  calc entryMatrix U * (entryMatrix U)ᴴ
      = (Fintype.card n : ℂ) • (entryMatrix U * ((Fintype.card n : ℂ)⁻¹ • (entryMatrix U)ᴴ)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = (Fintype.card n : ℂ) • 1 := by rw [h2]

/-- The completeness relation entrywise. -/
theorem sum_mul_star (h : IsUnitaryErrorBasis U) (a x b y : n) :
    ∑ v, U v a x * star (U v b y) = if a = b ∧ x = y then (Fintype.card n : ℂ) else 0 := by
  have := congrFun (congrFun h.entryMatrix_mul_conjTranspose (a, x)) (b, y)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, entryMatrix,
    conjTranspose_apply, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  exact this

/-- **Twirling over a unitary error basis**: `∑_v U_v ρ U_vᴴ = |n| tr ρ 1` for every operator
`ρ`. -/
theorem sum_mul_mul_conjTranspose (h : IsUnitaryErrorBasis U) (ρ : Matrix n n ℂ) :
    ∑ v, U v * ρ * (U v)ᴴ = ((Fintype.card n : ℂ) * ρ.trace) • 1 := by
  ext a b
  have hterm : ∀ v, (U v * ρ * (U v)ᴴ) a b =
      ∑ x, ∑ y, ρ x y * (U v a x * star (U v b y)) := by
    intro v
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := V), ← Finset.mul_sum, h.sum_mul_star]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, trace]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      diag_apply, Finset.mul_sum, mul_one]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  · simp [hab]

end IsUnitaryErrorBasis

/-- The **quantum one-time pad** with key set `V`: the encryption channel
`ρ ↦ |V|⁻¹ ∑_v U_v ρ U_vᴴ` seen by anyone who does not know the uniformly random key `v`, with the
Kraus operators `|V|^(-1/2) U_v`. -/
noncomputable def oneTimePad {V n : Type} [Fintype V] (U : V → Matrix n n ℂ) : KrausFamily n n :=
  ⟨V, fun v ↦ ((√((Fintype.card V : ℝ)⁻¹) : ℝ) : ℂ) • U v⟩

namespace IsUnitaryErrorBasis

variable {V n : Type} [Fintype V] [Fintype n] [DecidableEq n] {U : V → Matrix n n ℂ}

/-- **Perfect secrecy of the quantum one-time pad** (Ambainis-Mosca-Tapp-de Wolf 2000): without
the key, every state is encrypted to the maximally mixed state `(tr ρ / |n|) 1`. -/
theorem map_oneTimePad (h : IsUnitaryErrorBasis U) (ρ : Matrix n n ℂ) :
    (oneTimePad U).map ρ = (ρ.trace / Fintype.card n) • 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [KrausFamily.map_apply]
  change ∑ v : V, (_ • U v) * ρ * (_ • U v)ᴴ = _
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, HermitianErrorBasis.sqrt_inv_card_mul_self V]
  rw [← Finset.smul_sum, h.sum_mul_mul_conjTranspose, smul_smul, h.card_eq]
  congr 1
  push_cast
  field_simp

/-- The one-time pad is a quantum channel. -/
theorem isTP_oneTimePad (h : IsUnitaryErrorBasis U) : (oneTimePad U).IsTP := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hV : (Fintype.card V : ℂ) ≠ 0 := by
    rw [h.card_eq]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero 2 Fintype.card_ne_zero)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ v : V, (_ • U v)ᴴ * (_ • U v) = 1
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, HermitianErrorBasis.sqrt_inv_card_mul_self V, h.conjTranspose_mul_self]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ hV, one_smul]

/-- **The ciphertext is independent of the plaintext**: two states of the same trace have the same
encryption. -/
theorem map_oneTimePad_eq_of_trace_eq (h : IsUnitaryErrorBasis U) {ρ σ : Matrix n n ℂ}
    (hρσ : ρ.trace = σ.trace) : (oneTimePad U).map ρ = (oneTimePad U).map σ := by
  rw [h.map_oneTimePad, h.map_oneTimePad, hρσ]

/-- **Decryption**: the holder of the key `v` recovers the plaintext by undoing `U_v`. -/
theorem decrypt (h : IsUnitaryErrorBasis U) (v : V) (ρ : Matrix n n ℂ) :
    (U v)ᴴ * (U v * ρ * (U v)ᴴ) * U v = ρ := by
  simp only [← Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.mul_one]

end IsUnitaryErrorBasis

/-- Every Hermitian error basis, in particular the Pauli basis of `n` qubits, is a unitary error
basis. -/
theorem HermitianErrorBasis.isUnitaryErrorBasis {V n : Type} [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] (F : HermitianErrorBasis V n) : IsUnitaryErrorBasis F.op where
  conjTranspose_mul_self v := by rw [F.conjTranspose_op, F.op_mul_self]
  trace_conjTranspose_mul v w hvw := by simp [F.conjTranspose_op, F.trace_op_mul_op, hvw]
  card_eq := F.card_eq

/-- **The `n`-qubit Pauli one-time pad** (Ambainis-Mosca-Tapp-de Wolf 2000): encrypting with a
uniformly random Hermitian Pauli operator, `2 n` bits of key, sends every state of `n` qubits to
`(tr ρ / 2^n) 1`. -/
theorem Pauli.map_oneTimePad {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (oneTimePad (Pauli.hermBasis ι).op).map ρ = (ρ.trace / 2 ^ Fintype.card ι) • 1 := by
  rw [(Pauli.hermBasis ι).isUnitaryErrorBasis.map_oneTimePad]
  simp [ZMod.card]

/-- **The qudit Pauli basis** `X^x Z^z`, `(x, z) ∈ ℤ_d^n × ℤ_d^n`, is a unitary error basis, so it
gives a quantum one-time pad for `n` qudits with `d^(2 n)` keys. -/
theorem QuditPauli.isUnitaryErrorBasis {d : ℕ} [NeZero d] {ι : Type} [Fintype ι]
    [DecidableEq ι] :
    IsUnitaryErrorBasis fun v : Symp ι (ZMod d) ↦
      QuditPauli.toMatrix (GenPauli.ofSymp v : QuditPauli d ι) where
  conjTranspose_mul_self v := by
    rw [QuditPauli.conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  trace_conjTranspose_mul v w hvw := by
    simp [GenPauli.trace_conjTranspose_mul_toMatrix_ofSymp _
      (QuditPauli.isPrimitive_phaseChar_id d), hvw]
  card_eq := by
    simp only [Symp, Fintype.card_fun, Fintype.card_sum, ZMod.card]
    ring

/-! ### Two bits of key per qubit are necessary -/

namespace KrausFamily

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Lower bound on the number of Kraus operators of a completely depolarizing map**: if a Kraus
family sends every operator `ρ` to `c tr ρ 1` with `c ≠ 0`, it has at least `|n| |m|` operators.
The `|n| |m| × |K|` matrix `M` of the entries of the Kraus operators satisfies `M Mᴴ = c 1`, so
its rank is `|n| |m|`. -/
theorem card_mul_card_le_card_index (K : KrausFamily n m) {c : ℂ} (hc : c ≠ 0)
    (hK : ∀ ρ, K.map ρ = (c * ρ.trace) • 1) :
    Fintype.card n * Fintype.card m ≤ Fintype.card K.Index := by
  classical
  let M : Matrix (m × n) K.Index ℂ := of fun p k ↦ K.op k p.1 p.2
  have hM : M * Mᴴ = c • 1 := by
    ext ⟨a, x⟩ ⟨b, y⟩
    have h := congrFun (congrFun (hK (Matrix.single x y 1)) a) b
    rw [map_matrixUnit_apply] at h
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, M,
      conjTranspose_apply, of_apply]
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp [trace_single_eq_same, and_comm]
    · simp [trace_single_eq_of_ne _ _ _ hxy, hxy]
  have hunit : IsUnit (c • (1 : Matrix (m × n) (m × n) ℂ)) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (IsUnit.mk0 c hc).pow _
  have h1 : (c • (1 : Matrix (m × n) (m × n) ℂ)).rank = Fintype.card (m × n) :=
    rank_of_isUnit _ hunit
  have h2 := rank_mul_le_left M Mᴴ
  have h3 := rank_le_card_width M
  rw [hM, h1, Fintype.card_prod] at h2
  rw [mul_comm]
  exact h2.trans h3

/-- **`2 log |n|` bits of key are necessary** (Ambainis-Mosca-Tapp-de Wolf 2000): a private
quantum channel, that is, a channel sending every state to the maximally mixed state, has at least
`|n|²` Kraus operators. In particular encrypting with a random unitary `U_k` chosen with
probability `p_k` (Kraus operators `√p_k U_k`) needs at least `|n|²` keys. -/
theorem card_sq_le_card_index_of_private [DecidableEq n] [Nonempty n] (K : KrausFamily n n)
    (hK : ∀ ρ, K.map ρ = (ρ.trace / Fintype.card n) • 1) :
    Fintype.card n ^ 2 ≤ Fintype.card K.Index := by
  have hc : ((Fintype.card n : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [sq]
  exact card_mul_card_le_card_index K hc fun ρ ↦ by rw [hK, div_eq_inv_mul]

/-- **`2 n` bits of key are necessary to encrypt `n` qubits**: a private quantum channel on `n`
qubits has at least `4^n` Kraus operators. -/
theorem four_pow_le_card_index_of_private {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : KrausFamily (ι → F2) (ι → F2))
    (hK : ∀ ρ, K.map ρ = (ρ.trace / 2 ^ Fintype.card ι) • 1) :
    4 ^ Fintype.card ι ≤ Fintype.card K.Index := by
  have h := card_sq_le_card_index_of_private K fun ρ ↦ by
    rw [hK]
    simp [ZMod.card]
  rwa [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm, pow_mul,
    show (2 : ℕ) ^ 2 = 4 by norm_num] at h

end KrausFamily

/-! ### Purity testing codes and the soundness of authentication -/

namespace StabCode

variable {ι : Type} [Fintype ι]

/-- The Pauli error with symplectic vector `v` is an **undetected logical error** of the
stabilizer code `S`: it has trivial syndrome (it lies in the normalizer `N(S)`) but acts
nontrivially on the code (it is not in `S` up to phase). -/
def IsUndetectedLogical (S : StabCode ι) (v : Symp ι F2) : Prop :=
  v ∈ Symp.dual S.hat ∧ v ∉ S.hat

theorem not_isUndetectedLogical_zero (S : StabCode ι) : ¬ S.IsUndetectedLogical 0 :=
  fun h ↦ h.2 (zero_mem _)

/-- A **stabilizer purity testing code with error `ε`** (Barnum-Crépeau-Gottesman-Smith-Tapp
2002): a family of stabilizer codes, indexed by the keys `κ`, such that every nonidentity Pauli
error is an undetected logical error for at most a fraction `ε` of the keys. -/
def IsPurityTest {K : Type} (S : K → StabCode ι) (ε : ℝ) : Prop :=
  ∀ v : Symp ι F2, v ≠ 0 →
    (Nat.card {κ : K // (S κ).IsUndetectedLogical v} : ℝ) ≤ ε * Nat.card K

open scoped Classical in
/-- **Soundness of purity testing** (Barnum-Crépeau-Gottesman-Smith-Tapp 2002): for a purity
testing family with error `ε` and Pauli errors occurring with probabilities `p_v`, the
probability of an undetected logical error, summed over the keys, is at most `ε |K|` times the
probability `∑_v p_v - p_0` of a nonidentity error. -/
theorem IsPurityTest.sum_le {K : Type} [Fintype K] {S : K → StabCode ι} {ε : ℝ}
    (h : IsPurityTest S ε) (p : Symp ι F2 → ℝ) (hp : ∀ v, 0 ≤ p v) :
    ∑ κ, ∑ v, (if (S κ).IsUndetectedLogical v then p v else 0) ≤
      ε * Fintype.card K * (∑ v, p v - p 0) := by
  have hswap : ∑ κ, ∑ v, (if (S κ).IsUndetectedLogical v then p v else 0) =
      ∑ v, (Nat.card {κ : K // (S κ).IsUndetectedLogical v} : ℝ) * p v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.add_sum_erase _ _
    (Finset.mem_univ 0), add_sub_cancel_left, Finset.mul_sum]
  have h0 : (Nat.card {κ : K // (S κ).IsUndetectedLogical 0} : ℝ) = 0 := by
    rw [Nat.cast_eq_zero, Nat.card_eq_zero]
    exact Or.inl ⟨fun κ ↦ not_isUndetectedLogical_zero _ κ.property⟩
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have := h v (Finset.ne_of_mem_erase hv)
  rw [Nat.card_eq_fintype_card (α := K)] at this
  exact mul_le_mul_of_nonneg_right this (hp v)

open scoped Classical in
/-- **Soundness of quantum authentication against every attack**
(Barnum-Crépeau-Gottesman-Smith-Tapp 2002): after the Pauli one-time pad, an attack `A` on the
`n` transmitted qubits acts as the Pauli channel with probabilities `χ_{v v}(A)`
(`HermitianErrorBasis.map_twirl`). With a purity testing family of codes with error `ε`, the
probability, averaged over the keys, that the receiver accepts a damaged message is at most
`ε (1 - χ_{I I}(A))`. -/
theorem IsPurityTest.average_chiDiag_le {K : Type} [Fintype K] [Nonempty K]
    {S : K → StabCode ι} {ε : ℝ} (h : IsPurityTest S ε)
    (A : KrausFamily (ι → F2) (ι → F2)) (hA : A.IsTP) :
    (Fintype.card K : ℝ)⁻¹ * ∑ κ, ∑ v,
        (if (S κ).IsUndetectedLogical v then (Pauli.hermBasis ι).chiDiag A v else 0) ≤
      ε * (1 - (Pauli.hermBasis ι).chiDiag A 0) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := h.sum_le _ ((Pauli.hermBasis ι).chiDiag_nonneg A)
  rw [(Pauli.hermBasis ι).sum_chiDiag_of_isTP hA] at h1
  rw [inv_mul_le_iff₀ hK]
  linarith

/-- **Every nontrivial Pauli error is an undetected logical error of the same number of
`[[n, k]]` codes** (Gottesman, eq. (7.3)): with `N` the number of `[[n, k]]` stabilizer codes, the
number `C` of those for which `v ≠ 0` is an undetected logical error satisfies
`(4^n - 1) C = N (2^(n+k) - 2^(n-k))`. -/
theorem card_undetectedLogical_eq {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2}
    (hv : v ≠ 0) :
    (4 ^ Fintype.card ι - 1) *
        Nat.card {S : {S : StabCode ι // S.numLogical = k} // S.val.IsUndetectedLogical v} =
      Nat.card {S : StabCode ι // S.numLogical = k} *
        (2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k)) := by
  rw [← card_sub_one_mul_card_logical hk hv]
  congr 1
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun S : StabCode ι ↦ S.numLogical = k) (fun S ↦ S.IsUndetectedLogical v))

/-- The fraction of `[[n, k]]` codes for which a given nontrivial error is undetected is at most
`2^-(n - k)`. -/
theorem undetectedFraction_le {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ((2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k) : ℕ) : ℝ) /
        ((4 ^ Fintype.card ι - 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (Fintype.card ι - k))⁻¹ := by
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hpos : (0 : ℝ) < ((4 ^ n - 1 : ℕ) : ℝ) := by
    have : 4 ≤ 4 ^ n := Nat.le_self_pow (by omega) 4
    exact_mod_cast (by omega : 0 < 4 ^ n - 1)
  rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have key : (2 ^ (n + k) - 2 ^ (n - k)) * 2 ^ (n - k) ≤ 4 ^ n - 1 := by
    rw [two_pow_add_sub_two_pow_sub hk, mul_comm, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_sub, mul_one, ← pow_add,
      Nat.sub_add_cancel hk]
    have : 1 ≤ 4 ^ (n - k) := Nat.one_le_pow _ _ (by norm_num)
    omega
  exact_mod_cast key

/-- **The `[[n, k]]` stabilizer codes form a purity testing family** with error
`(2^(n+k) - 2^(n-k)) / (4^n - 1)`: averaging over the Clifford group, a nonidentity Pauli is an
undetected logical error of exactly this fraction of the codes. -/
theorem isPurityTest_numLogical {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsPurityTest (fun S : {S : StabCode ι // S.numLogical = k} ↦ S.val)
      (((2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k) : ℕ) : ℝ) /
        ((4 ^ Fintype.card ι - 1 : ℕ) : ℝ)) := by
  intro v hv
  have hn : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact hv (Subsingleton.elim _ _)
  have hpos : (0 : ℝ) < ((4 ^ Fintype.card ι - 1 : ℕ) : ℝ) := by
    have : 4 ≤ 4 ^ Fintype.card ι := Nat.le_self_pow (by omega) 4
    exact_mod_cast (by omega : 0 < 4 ^ Fintype.card ι - 1)
  have h := card_undetectedLogical_eq hk hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  rw [mul_comm (((2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k) : ℕ) : ℝ))]
  exact_mod_cast h.le

open scoped Classical in
/-- **Soundness of authentication with a random stabilizer code** (Clifford authentication,
Aharonov-Ben-Or-Eban 2008; Barnum-Crépeau-Gottesman-Smith-Tapp 2002): when the key selects a
uniformly random `[[n, k]]` stabilizer code, with `s = n - k` check qubits, every attack `A` makes
the receiver accept a damaged message with probability, averaged over the keys, at most
`2^-s (1 - χ_{I I}(A))`. -/
theorem average_chiDiag_le_numLogical {k : ℕ} (hk : k ≤ Fintype.card ι)
    [Fintype {S : StabCode ι // S.numLogical = k}] [Nonempty {S : StabCode ι // S.numLogical = k}]
    (A : KrausFamily (ι → F2) (ι → F2)) (hA : A.IsTP) :
    (Fintype.card {S : StabCode ι // S.numLogical = k} : ℝ)⁻¹ *
        ∑ S : {S : StabCode ι // S.numLogical = k}, ∑ v,
          (if S.val.IsUndetectedLogical v then (Pauli.hermBasis ι).chiDiag A v else 0) ≤
      ((2 : ℝ) ^ (Fintype.card ι - k))⁻¹ * (1 - (Pauli.hermBasis ι).chiDiag A 0) := by
  refine ((isPurityTest_numLogical hk).average_chiDiag_le A hA).trans ?_
  refine mul_le_mul_of_nonneg_right (undetectedFraction_le hk) ?_
  have := (Pauli.hermBasis ι).sum_chiDiag_of_isTP hA
  have hle : (Pauli.hermBasis ι).chiDiag A 0 ≤ 1 := by
    rw [← this]
    exact Finset.single_le_sum (fun v _ ↦ (Pauli.hermBasis ι).chiDiag_nonneg A v)
      (Finset.mem_univ 0)
  linarith

end StabCode
