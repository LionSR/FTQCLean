/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AuthenticationKeyLength
import FTQCLean.Crypto.BB84Security

/-!
# Composable quantum authentication: privacy with a reference, and `2 n` bits of key

`FTQCLean.Crypto.AuthenticationKeyLength` proves that an encryption which decouples a reference
system entangled with the message needs `(1 - δ) d²` keys, and that authentication in the sense
of Barnum-Crépeau-Gottesman-Smith-Tapp (2002) hides unentangled messages. This file supplies the
missing link for the composable (simulation-based) definition of authentication used by Portmann
(2017), Garg-Yuen-Zhandry (2017) and Dupuis-Nielsen-Salvail (2012): **authentication implies
privacy against a distinguisher holding a reference entangled with the message**, and hence the
`2 n`-bit key bound for approximate authentication schemes of `n`-qubit messages.

**The model.** The key `k` has probability `q k` and selects an isometric encoding `V k` of the
message (system `m`) together with a private ancilla (system `A`) in the maximally mixed state,
into the ciphertext (system `c`). Eve attacks with an arbitrary quantum channel
`Att : c → c ⊗ E` and keeps `E`. Bob applies a decoding channel of the key `k`, with Kraus
operators `D k j : c → Option m`, the outcome `none` meaning *reject*. The input is any pure state
`ψ` of a reference `R` and the message (`QAuth.realOut`). In the **ideal** functionality the
message reaches Bob untouched or is replaced by `none`, and Eve's system is produced by a
simulator that never sees the message: `|ψ⟩⟨ψ| ⊗ σ_acc + tr_m |ψ⟩⟨ψ| ⊗ |none⟩⟨none| ⊗ σ_rej`
(`QAuth.idealOut`). The scheme is `ε`-secure (`QAuth.IsComposableAuth`) if for every attack there
is one simulator (the pair `σ_acc`, `σ_rej`, chosen before the input) making the real and the
ideal outputs `ε`-close in trace distance for every input. Bob's decoding is arbitrary: the
results below hold for every scheme with trace-preserving decodings.

**Privacy with a reference** (`QAuth.traceDistance_refState_le_of_composable`). For the attack in
which Eve keeps the whole ciphertext and sends Bob a fixed state (`QAuth.keepAttack`), tracing
out Bob's register maps the real output to the encrypted state `τ_ψ` of the reference and the
ciphertext (`QAuth.traceOutBob_realOut_keepAttack`) and the ideal output to `tr_m |ψ⟩⟨ψ| ⊗ σ'`
(`QAuth.traceOutBob_idealOut`). Since the partial trace contracts the trace distance, every
`ε`-secure scheme satisfies `δ(τ_ψ, ψ_R ⊗ σ') ≤ ε` for one state `σ'` independent of `ψ`: the
joint state of the reference and the ciphertext is close to a product. This is the statement
that fails for approximate encryption of unentangled messages (Hayden-Leung-Shor-Winter 2004).

**`2 n` bits of key** (`QAuth.one_sub_two_mul_card_sq_le_card_key_of_composable`,
`QAuth.one_sub_two_mul_four_pow_le_card_key_of_composable`). For `ψ = |Φ⁺⟩` the state `τ_ψ` is
`QAuth.refCipher`; comparing `σ'` with the actual average ciphertext (both are the marginals of
`ε`-close states) gives `δ(refCipher, decoupled) ≤ 2 ε`, and the rank bound of
`QAuth.one_sub_mul_card_sq_le_card_key` yields at least `(1 - 2 ε) d²` keys of positive
probability, `(1 - 2 ε) 4^n` for `n` qubits, independently of the private randomness of mixed
encodings. Every scheme is `1`-secure (`QAuth.isComposableAuth_one`), so the hypothesis is
satisfiable; the content is in the regime of small `ε`.

Left out: the implication from the weaker definition of Barnum et al. (the probability of
accepting a damaged message, here `QAuth.unitaryAcceptDamaged` and
`QAuth.channelAcceptDamaged`), extended to inputs entangled with a reference, to the decoupling
of the reference; whether that definition forces `2 n` bits without a dimension-dependent loss
is not settled here. That the purity-testing protocol of
`FTQCLean.Crypto.AuthenticationProtocol` is composably secure is not formalized either.

Sources:
* H. Barnum, C. Crépeau, D. Gottesman, A. Smith, A. Tapp, *Authentication of quantum messages*,
  FOCS 2002 (arXiv:quant-ph/0205128), Section 5.
* C. Portmann, *Quantum authentication with key recycling*, EUROCRYPT 2017
  (arXiv:1610.03422): the composable definition and authentication implies encryption.
* F. Dupuis, J. B. Nielsen, L. Salvail, *Actively secure two-party evaluation of any quantum
  operation*, CRYPTO 2012.
* P. Hayden, D. Leung, P. W. Shor, A. Winter, *Randomizing quantum states*, Commun. Math. Phys.
  250 (2004) 371.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.2
  (title only).

## Main definitions

* `QAuth.encVec`, `QAuth.attVec`, `QAuth.bobVec`: the encryption, the attack and the decoding on
  vectors of the reference and the transmitted systems.
* `QAuth.realOut`, `QAuth.idealOut`, `QAuth.IsComposableAuth`: composable authentication.
* `QAuth.refState`: the encrypted state of the reference and the ciphertext.
* `QAuth.keepAttack`, `QAuth.traceOutBob`, `QAuth.prependMixed`.

## Main statements

* `QAuth.traceOutBob_realOut_keepAttack`, `QAuth.traceOutBob_idealOut`.
* `QAuth.traceDistance_refState_le_of_composable`: privacy with a reference.
* `QAuth.traceDistance_refCipher_decoupled_le_of_composable`,
  `QAuth.one_sub_two_mul_card_sq_le_card_key_of_composable`,
  `QAuth.one_sub_two_mul_four_pow_le_card_key_of_composable`: the key bound.
* `QAuth.isComposableAuth_one`: the definition is satisfiable.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace QAuth

section Model

variable {R m c A : Type} [Fintype R] [Fintype m] [Fintype c] [Fintype A]

/-- The encryption of the message half of `ψ` with the isometry `V` and the private ancilla in the
basis state `α`: the vector `(1_R ⊗ V) (ψ ⊗ |α⟩)` of the reference and the ciphertext. -/
def encVec (V : Matrix c (m × A) ℂ) (α : A) (ψ : R × m → ℂ) : R × c → ℂ :=
  fun p => ∑ x, V p.2 (x, α) * ψ (p.1, x)

/-- Eve's attack with the Kraus operator `W : c → c ⊗ E` on the ciphertext: the vector
`(1_R ⊗ W) φ`. -/
def attVec {E : Type} (W : Matrix (c × E) c ℂ) (φ : R × c → ℂ) : R × (c × E) → ℂ :=
  fun p => ∑ y, W p.2 y * φ (p.1, y)

/-- Bob's decoding with the Kraus operator `D : c → Option m` on the received ciphertext, Eve's
system being left alone: the vector `(1_R ⊗ D ⊗ 1_E) φ`. -/
def bobVec {E : Type} (D : Matrix (Option m) c ℂ) (φ : R × (c × E) → ℂ) :
    (R × Option m) × E → ℂ :=
  fun p => ∑ y, D p.1.2 y * φ (p.1.1, (y, p.2))

variable {K J : Type} [Fintype K] [Fintype J]

/-- **The real output of the authentication protocol** on the input `ψ` of the reference and the
message, for the attack `Att`: the key `k` (probability `q k`) selects the encoding `V k` (with a
uniformly random private ancilla) and Bob's decoding channel with Kraus operators `D k j`; the
output is the joint state of the reference, Bob's register (`none` for reject) and Eve's system. -/
noncomputable def realOut (q : K → ℝ) (V : K → Matrix c (m × A) ℂ)
    (D : K → J → Matrix (Option m) c ℂ) {E : Type} (Att : KrausFamily c (c × E))
    (ψ : R × m → ℂ) : Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ :=
  ∑ x : K × A × Att.Index × J, ((q x.1 / Fintype.card A : ℝ) : ℂ) •
    vecMulVec (bobVec (D x.1 x.2.2.2) (attVec (Att.op x.2.2.1) (encVec (V x.1) x.2.1 ψ)))
      (star (bobVec (D x.1 x.2.2.2) (attVec (Att.op x.2.2.1) (encVec (V x.1) x.2.1 ψ))))

/-- The input `ψ` delivered to Bob: the vector of the reference and Bob's register with the
message in the `some` branch. -/
def someVec (ψ : R × m → ℂ) : R × Option m → ℂ :=
  fun p => Option.elim p.2 0 fun x => ψ (p.1, x)

/-- The reject state `|none⟩` of Bob's register. -/
def noneVec : Option m → ℂ := fun o => Option.elim o 1 fun _ => 0

/-- A state of the reference with Bob's register in the reject state `none`. -/
noncomputable def noneMat (ρ : Matrix R R ℂ) : Matrix (R × Option m) (R × Option m) ℂ :=
  ρ ⊗ₖ vecMulVec (noneVec (m := m)) (star (noneVec (m := m)))

/-- **The ideal output** with the simulator `(σ_acc, σ_rej)`: with Eve's state `σ_acc` the message
reaches Bob intact (and stays entangled with the reference), with Eve's state `σ_rej` Bob
receives the reject symbol `none`. The simulator never sees the message. -/
noncomputable def idealOut [DecidableEq m] (ψ : R × m → ℂ) {E : Type} (σa σr : Matrix E E ℂ) :
    Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ :=
  vecMulVec (someVec ψ) (star (someVec ψ)) ⊗ₖ σa +
    noneMat (m := m) (partialTraceRight (vecMulVec ψ (star ψ))) ⊗ₖ σr

variable (R) in
/-- **Composable `ε`-security of quantum authentication** (Portmann 2017, Dupuis-Nielsen-Salvail
2012). For every attack, a quantum channel `Att : c → c ⊗ E`, there is a simulator, the pair of
Eve's states `σ_acc`, `σ_rej` (subnormalized, of total trace one), such that for every pure input
`ψ` of the reference `R` and the message the real and the ideal outputs are within trace
distance `ε`. -/
def IsComposableAuth [DecidableEq c] [DecidableEq m] [DecidableEq R] (q : K → ℝ)
    (V : K → Matrix c (m × A) ℂ) (D : K → J → Matrix (Option m) c ℂ) (ε : ℝ) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (Att : KrausFamily c (c × E)), Att.IsTP →
    ∃ σa σr : Matrix E E ℂ, σa.PosSemidef ∧ σr.PosSemidef ∧ (σa + σr).trace = 1 ∧
      ∀ ψ : R × m → ℂ, star ψ ⬝ᵥ ψ = 1 →
        traceDistance (realOut q V D Att ψ) (idealOut ψ σa σr) ≤ ε

/-- **The encrypted state of the reference and the ciphertext**: what a distinguisher holding the
reference sees, `∑_k q_k V_k (ψ ⊗ 1/a) V_kᴴ` on `R ⊗ c`. -/
noncomputable def refState (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) (ψ : R × m → ℂ) :
    Matrix (R × c) (R × c) ℂ :=
  ∑ j : K × A, ((q j.1 / Fintype.card A : ℝ) : ℂ) •
    vecMulVec (encVec (V j.1) j.2 ψ) (star (encVec (V j.1) j.2 ψ))

end Model

/-! ### Tracing out Bob -/

section TraceOut

variable {R m E : Type} [Fintype R] [DecidableEq R] [Fintype m] [DecidableEq m] [Fintype E]
  [DecidableEq E]

/-- Reordering the reference, Bob's register and Eve's system. -/
def bobEquiv : (R × E) × Option m ≃ (R × Option m) × E where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Discarding Bob's register: the joint state of the reference and Eve's system. -/
noncomputable def traceOutBob (X : Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ) :
    Matrix (R × E) (R × E) ℂ :=
  partialTraceRight (X.submatrix bobEquiv bobEquiv)

omit [Fintype R] [DecidableEq R] [DecidableEq m] [Fintype E] [DecidableEq E] in
theorem traceOutBob_apply (X : Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ)
    (p p' : R × E) :
    traceOutBob X p p' = ∑ o : Option m, X ((p.1, o), p.2) ((p'.1, o), p'.2) := rfl

omit [DecidableEq R] [DecidableEq m] [DecidableEq E] in
theorem trace_traceOutBob (X : Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ) :
    (traceOutBob X).trace = X.trace := by
  rw [traceOutBob, trace_partialTraceRight, Matrix.trace_submatrix_equiv]

/-- **Discarding Bob's register contracts the trace distance.** -/
theorem traceDistance_traceOutBob_le {X Y : Matrix ((R × Option m) × E) ((R × Option m) × E) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (ht : X.trace = Y.trace) :
    traceDistance (traceOutBob X) (traceOutBob Y) ≤ traceDistance X Y := by
  rw [← traceDistance_submatrix_equiv bobEquiv hX hY]
  refine traceDistance_partialTraceRight_le ((isHermitian_submatrix_equiv _).2 hX)
    ((isHermitian_submatrix_equiv _).2 hY) ?_
  rw [Matrix.trace_submatrix_equiv, Matrix.trace_submatrix_equiv, ht]

/-- Reordering the two factors. -/
def swapEquiv : E × R ≃ R × E := Equiv.prodComm E R

/-- **Discarding the reference contracts the trace distance.** -/
theorem traceDistance_partialTraceLeft_le {X Y : Matrix (R × E) (R × E) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (ht : X.trace = Y.trace) :
    traceDistance (partialTraceLeft X) (partialTraceLeft Y) ≤ traceDistance X Y := by
  have hL : ∀ Z : Matrix (R × E) (R × E) ℂ,
      partialTraceLeft Z = partialTraceRight (Z.submatrix (swapEquiv (E := E) (R := R))
        (swapEquiv (E := E) (R := R))) := by
    intro Z
    ext e e'
    rfl
  rw [hL, hL, ← traceDistance_submatrix_equiv (swapEquiv (E := E) (R := R)) hX hY]
  refine traceDistance_partialTraceRight_le ((isHermitian_submatrix_equiv _).2 hX)
    ((isHermitian_submatrix_equiv _).2 hY) ?_
  rw [Matrix.trace_submatrix_equiv, Matrix.trace_submatrix_equiv, ht]

end TraceOut

/-! ### Preparing a maximally mixed reference -/

section Prepend

variable {R E : Type} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]

/-- The isometry `|e⟩ ↦ |r, e⟩`. -/
def insertAt (r : R) : Matrix (R × E) E ℂ :=
  Matrix.of fun p e => if p.1 = r ∧ p.2 = e then (1 : ℂ) else 0

omit [Fintype R] in
theorem insertAt_mul_mul_conjTranspose (r : R) (X : Matrix E E ℂ) :
    insertAt r * X * (insertAt r)ᴴ =
      Matrix.of fun p p' => if p.1 = r ∧ p'.1 = r then X p.2 p'.2 else 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases h1 : a1 = r <;> by_cases h2 : a2 = r <;>
    simp [insertAt, Matrix.mul_apply, h1, h2, apply_ite star]

theorem conjTranspose_insertAt_mul (r : R) :
    (insertAt (R := R) (E := E) r)ᴴ * insertAt (R := R) (E := E) r = (1 : Matrix E E ℂ) := by
  ext e e'
  by_cases he : e = e'
  · simp [insertAt, Matrix.mul_apply, he, apply_ite star, Fintype.sum_prod_type, Matrix.one_apply,
      ite_and]
  · simp [insertAt, Matrix.mul_apply, he, Ne.symm he, apply_ite star, Fintype.sum_prod_type,
      ite_and]

variable (R E) in
/-- The channel `X ↦ 1/d ⊗ X` that adjoins a maximally mixed reference of dimension `d`. -/
noncomputable def prependMixed : KrausFamily E (R × E) :=
  ⟨R, fun r => BellPair.amp R • insertAt r⟩

theorem prependMixed_map (X : Matrix E E ℂ) :
    (prependMixed R E).map X = ((Fintype.card R : ℂ)⁻¹ • (1 : Matrix R R ℂ)) ⊗ₖ X := by
  rw [KrausFamily.map_apply]
  change ∑ r : R, (BellPair.amp R • insertAt r) * X * (BellPair.amp R • insertAt r)ᴴ = _
  simp only [conjTranspose_smul, BellPair.star_amp, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    BellPair.amp_mul_amp, insertAt_mul_mul_conjTranspose]
  ext ⟨r, e⟩ ⟨r', e'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hr : r = r'
  · subst hr
    simp
  · simp only [hr, ↓reduceIte, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff.2 fun h => absurd h ?_, mul_zero]
    rintro ⟨h1, h2⟩
    exact hr (h1.trans h2.symm)

theorem isTP_prependMixed [Nonempty R] : (prependMixed R E).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ r : R, (BellPair.amp R • insertAt (E := E) r)ᴴ * (BellPair.amp R • insertAt r) = 1
  simp only [conjTranspose_smul, BellPair.star_amp, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    BellPair.amp_mul_amp, conjTranspose_insertAt_mul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end Prepend

/-! ### Norms -/

section Norms

/-- A trace-preserving family of Kraus operators preserves the norm on average:
`∑_i ‖K_i v‖² = ‖v‖²`. -/
theorem sum_star_mulVec_dotProduct_mulVec {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] (K : ι → Matrix β α ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (v : α → ℂ) :
    ∑ i, star (K i *ᵥ v) ⬝ᵥ (K i *ᵥ v) = star v ⬝ᵥ v := by
  have h : ∀ i, star (K i *ᵥ v) ⬝ᵥ (K i *ᵥ v) = star v ⬝ᵥ (((K i)ᴴ * K i) *ᵥ v) := by
    intro i
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec]
  simp only [h, ← dotProduct_sum, ← Matrix.sum_mulVec, hK, one_mulVec]

/-- The encryption of a slice of `ψ`: `encVec V α ψ (r, ·) = V (ψ (r, ·) ⊗ |α⟩)`. -/
theorem encVec_apply_eq_mulVec {R m c A : Type} [Fintype m] [Fintype A] [DecidableEq A]
    (V : Matrix c (m × A) ℂ) (α : A) (ψ : R × m → ℂ) (r : R) (y : c) :
    encVec V α ψ (r, y) = (V *ᵥ fun p => if p.2 = α then ψ (r, p.1) else 0) y := by
  simp only [encVec, mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The encryption is isometric**: `‖encVec V α ψ‖ = ‖ψ‖`. -/
theorem star_encVec_dotProduct_self {R m c A : Type} [Fintype R] [Fintype m] [DecidableEq m]
    [Fintype c] [Finite A] [DecidableEq A] {V : Matrix c (m × A) ℂ}
    (hV : Vᴴ * V = 1) (α : A) (ψ : R × m → ℂ) :
    star (encVec V α ψ) ⬝ᵥ encVec V α ψ = star ψ ⬝ᵥ ψ := by
  have := Fintype.ofFinite A
  have h : ∀ r : R, ∑ y : c, star (encVec V α ψ (r, y)) * encVec V α ψ (r, y) =
      ∑ x : m, star (ψ (r, x)) * ψ (r, x) := by
    intro r
    simp only [encVec_apply_eq_mulVec]
    have := star_mulVec_dotProduct_mulVec_of_isometry hV
      (fun p : m × A => if p.2 = α then ψ (r, p.1) else 0)
      (fun p : m × A => if p.2 = α then ψ (r, p.1) else 0)
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, apply_ite star, star_zero,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at this
    exact this
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, h]

end Norms

/-! ### Eve keeps the ciphertext -/

section Keep

/-- **The attack in which Eve keeps the ciphertext** and sends Bob the fixed state `|c₀⟩`: the
isometry `|y⟩ ↦ |c₀⟩ ⊗ |y⟩`, Eve's system being a copy of the ciphertext space. -/
def keepAttack {c : Type} [DecidableEq c] (c₀ : c) : KrausFamily c (c × c) :=
  KrausFamily.single (insertAt c₀)

theorem isTP_keepAttack {c : Type} [Fintype c] [DecidableEq c] (c₀ : c) :
    (keepAttack c₀).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, keepAttack, KrausFamily.effect_single]
  exact conjTranspose_insertAt_mul c₀

/-- After the attack `keepAttack c₀`, Bob's Kraus operator `D` sees the fixed state `|c₀⟩`. -/
theorem bobVec_attVec_insertAt {R m c : Type} [Fintype c] [DecidableEq c]
    (D : Matrix (Option m) c ℂ) (c₀ : c) (φ : R × c → ℂ) :
    bobVec D (attVec (insertAt c₀) φ) = fun p => D p.1.2 c₀ * φ (p.1.1, p.2) := by
  funext p
  simp [bobVec, attVec, insertAt, ite_and]

/-- **Discarding Bob's register after the keep attack leaves the encrypted state**: the real
output of the attack in which Eve keeps the ciphertext, traced over Bob's register, is the joint
state `τ_ψ` of the reference and the ciphertext (Bob's decoding is trace preserving). -/
theorem traceOutBob_realOut_keepAttack {R m c A K J : Type} [Fintype m] [Fintype c]
    [DecidableEq c] [Fintype A] [Fintype K] [Fintype J] (q : K → ℝ)
    (V : K → Matrix c (m × A) ℂ) {D : K → J → Matrix (Option m) c ℂ}
    (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) (c₀ : c) (ψ : R × m → ℂ) :
    traceOutBob (realOut q V D (keepAttack c₀) ψ) = refState q V ψ := by
  have hDc : ∀ k, ∑ j, ∑ o, star (D k j o c₀) * D k j o c₀ = 1 := by
    intro k
    have := congrFun (congrFun (hD k) c₀) c₀
    simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] using this
  ext p p'
  rw [traceOutBob_apply]
  simp only [realOut, refState, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  change ∑ o, ∑ x : K × A × Unit × J, _ = _
  simp only [keepAttack, KrausFamily.single_op, bobVec_attVec_insertAt, star_mul']
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
  have h2 := hDc k
  calc ∑ j, ∑ o, ((q k / Fintype.card A : ℝ) : ℂ) *
        (D k j o c₀ * encVec (V k) α ψ (p.1, p.2) *
          (star (D k j o c₀) * star (encVec (V k) α ψ (p'.1, p'.2))))
      = ((q k / Fintype.card A : ℝ) : ℂ) * (encVec (V k) α ψ (p.1, p.2) *
          star (encVec (V k) α ψ (p'.1, p'.2))) *
          ∑ j, ∑ o, star (D k j o c₀) * D k j o c₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
    _ = _ := by rw [h2, mul_one]

end Keep

/-! ### The ideal output -/

section Ideal

/-- **Discarding Bob's register in the ideal world**: the reference in its reduced state, and
Eve's simulated state `σ_acc + σ_rej`, independent of each other. -/
theorem traceOutBob_idealOut {R m E : Type} [Fintype m] [DecidableEq m] (ψ : R × m → ℂ)
    (σa σr : Matrix E E ℂ) :
    traceOutBob (idealOut ψ σa σr) =
      partialTraceRight (vecMulVec ψ (star ψ)) ⊗ₖ (σa + σr) := by
  ext p p'
  rw [traceOutBob_apply, Fintype.sum_option]
  simp only [idealOut, noneMat, noneVec, Matrix.add_apply, kroneckerMap_apply, vecMulVec_apply,
    Pi.star_apply, someVec, Option.elim_none, Option.elim_some, star_zero, zero_mul, mul_zero,
    zero_add, star_one, mul_one, add_zero, partialTraceRight_apply]
  rw [← Finset.sum_mul]
  ring

theorem posSemidef_idealOut {R m E : Type} [Finite R] [Fintype m] [DecidableEq m] [Finite E]
    (ψ : R × m → ℂ) {σa σr : Matrix E E ℂ} (ha : σa.PosSemidef) (hr : σr.PosSemidef) :
    (idealOut ψ σa σr).PosSemidef := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite E
  exact ((posSemidef_vecMulVec_self_star _).kronecker ha).add
    ((((posSemidef_vecMulVec_self_star ψ).partialTraceRight).kronecker
      (posSemidef_vecMulVec_self_star _)).kronecker hr)

end Ideal

/-! ### Privacy with a reference -/

section Privacy

variable {R m c A K J : Type} [Fintype R] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
  [Fintype A] [DecidableEq A] [Fintype K] [Fintype J]

omit [Fintype R] [DecidableEq m] [Fintype c] [DecidableEq c] [DecidableEq A] in
theorem isHermitian_refState [Finite R] [Finite c] (q : K → ℝ) (V : K → Matrix c (m × A) ℂ)
    (ψ : R × m → ℂ) :
    (refState q V ψ).IsHermitian :=
  isHermitian_sum_ofReal_smul _ fun _ => (posSemidef_vecMulVec_self_star _).isHermitian

omit [DecidableEq c] in
/-- The encrypted state of a unit vector has trace one. -/
theorem trace_refState [Nonempty A] {q : K → ℝ} (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1) {ψ : R × m → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (refState q V ψ).trace = 1 := by
  rw [refState, trace_sum]
  simp only [trace_smul, trace_vecMulVec, dotProduct_comm _ (star _),
    star_encVec_dotProduct_self (hV _), hψ, smul_eq_mul, mul_one, Fintype.sum_prod_type]
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∀ k, ∑ _α : A, ((q k / Fintype.card A : ℝ) : ℂ) = (q k : ℂ) := by
    intro k
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [this]
  rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]

omit [Fintype R] [DecidableEq m] [DecidableEq c] [DecidableEq A] in
theorem isHermitian_realOut [Finite R] (q : K → ℝ) (V : K → Matrix c (m × A) ℂ)
    (D : K → J → Matrix (Option m) c ℂ) {E : Type} [Finite E] (Att : KrausFamily c (c × E))
    (ψ : R × m → ℂ) : (realOut q V D Att ψ).IsHermitian :=
  isHermitian_sum_ofReal_smul _ fun _ => (posSemidef_vecMulVec_self_star _).isHermitian

/-- **Authentication implies privacy against a distinguisher holding a reference** (Portmann
2017). For a composably `ε`-secure scheme with trace-preserving decodings there is one state `σ`
of the ciphertext such that for every pure input `ψ` of the reference and the message, the joint
state of the reference and the ciphertext is within trace distance `ε` of `ψ_R ⊗ σ`: the
ciphertext is nearly independent of the reference, whatever the entanglement of the message with
it. The witness is the attack in which Eve keeps the ciphertext. -/
theorem traceDistance_refState_le_of_composable [DecidableEq R] [Nonempty A] [Nonempty c]
    {q : K → ℝ} (hq1 : ∑ k, q k = 1) {V : K → Matrix c (m × A) ℂ}
    (hV : ∀ k, (V k)ᴴ * V k = 1) {D : K → J → Matrix (Option m) c ℂ}
    (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) {ε : ℝ} (hsec : IsComposableAuth R q V D ε) :
    ∃ σ : Matrix c c ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ ∀ ψ : R × m → ℂ, star ψ ⬝ᵥ ψ = 1 →
      traceDistance (refState q V ψ) (partialTraceRight (vecMulVec ψ (star ψ)) ⊗ₖ σ) ≤ ε := by
  obtain ⟨σa, σr, ha, hr, htr, hδ⟩ :=
    hsec c (keepAttack (Classical.arbitrary c)) (isTP_keepAttack _)
  refine ⟨σa + σr, ha.add hr, htr, fun ψ hψ => ?_⟩
  have ht : (realOut q V D (keepAttack (Classical.arbitrary c)) ψ).trace =
      (idealOut ψ σa σr).trace := by
    rw [← trace_traceOutBob, ← trace_traceOutBob (idealOut ψ σa σr),
      traceOutBob_realOut_keepAttack _ _ hD, traceOutBob_idealOut, trace_refState hq1 hV hψ,
      trace_kronecker, trace_partialTraceRight, trace_vecMulVec, dotProduct_comm, hψ, htr,
      mul_one]
  have h := traceDistance_traceOutBob_le (isHermitian_realOut q V D _ ψ)
    (posSemidef_idealOut ψ ha hr).isHermitian ht
  rw [traceOutBob_realOut_keepAttack _ _ hD, traceOutBob_idealOut] at h
  exact h.trans (hδ ψ hψ)

end Privacy

/-! ### `2 n` bits of key -/

section KeyBound

variable {m c A K J : Type} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
  [Fintype A] [DecidableEq A] [Fintype K] [Fintype J]

omit [Fintype c] [DecidableEq c] [Fintype A] [DecidableEq A] in
/-- The encryption of half of `|Φ⁺⟩` is `refVec`. -/
theorem encVec_phiPlus (V : Matrix c (m × A) ℂ) (α : A) :
    encVec V α (BellPair.phiPlus m) = refVec V α := by
  funext p
  simp only [encVec, refVec, BellPair.phiPlus, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

omit [Fintype c] [DecidableEq c] [DecidableEq A] in
theorem refState_phiPlus (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    refState q V (BellPair.phiPlus m) = refCipher q V := by
  simp only [refState, refCipher, encVec_phiPlus]

/-- The reference of `|Φ⁺⟩` is maximally mixed. -/
theorem partialTraceRight_phiPlus :
    partialTraceRight (vecMulVec (BellPair.phiPlus m) (star (BellPair.phiPlus m))) =
      (Fintype.card m : ℂ)⁻¹ • (1 : Matrix m m ℂ) := by
  ext r r'
  simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, BellPair.phiPlus,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : r = r'
  · subst h
    simp only [apply_ite star, star_zero, BellPair.star_amp, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, BellPair.amp_mul_amp, mul_one]
  · simp [h, apply_ite star]

omit [DecidableEq m] [Fintype c] [DecidableEq c] [DecidableEq A] in
theorem isHermitian_refCipher [Finite c] (q : K → ℝ) (V : K → Matrix c (m × A) ℂ) :
    (refCipher q V).IsHermitian :=
  isHermitian_sum_ofReal_smul _ fun _ => (posSemidef_vecMulVec_self_star _).isHermitian

/-- **Authentication implies decoupling**: for a composably `ε`-secure scheme, the encrypted half
of a maximally entangled state is within `2 ε` of the decoupled state
`1/d ⊗ (average ciphertext)`. -/
theorem traceDistance_refCipher_decoupled_le_of_composable [Nonempty m] [Nonempty A]
    [Nonempty c] {q : K → ℝ} (hq1 : ∑ k, q k = 1) {V : K → Matrix c (m × A) ℂ}
    (hV : ∀ k, (V k)ᴴ * V k = 1) {D : K → J → Matrix (Option m) c ℂ}
    (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) {ε : ℝ} (hsec : IsComposableAuth m q V D ε) :
    traceDistance (refCipher q V) (decoupled q V) ≤ 2 * ε := by
  obtain ⟨σ, hσ, hσ1, h⟩ := traceDistance_refState_le_of_composable hq1 hV hD hsec
  have hΦ := h (BellPair.phiPlus m) BB84.star_phiPlus_dotProduct_self
  rw [refState_phiPlus, partialTraceRight_phiPlus, ← prependMixed_map] at hΦ
  have hdec : decoupled q V = (prependMixed m c).map (cipherAvg q V) := by
    rw [prependMixed_map, decoupled]
  have htr1 : (refCipher q V).trace = 1 := by
    rw [← refState_phiPlus, trace_refState hq1 hV BB84.star_phiPlus_dotProduct_self]
  have hcH : (cipherAvg q V).IsHermitian := by
    rw [← partialTraceLeft_refCipher]
    exact partialTraceLeft_isHermitian (isHermitian_refCipher q V)
  have hc1 : (cipherAvg q V).trace = 1 := by
    rw [← partialTraceLeft_refCipher, trace_partialTraceLeft, htr1]
  have hX : ((prependMixed m c).map σ).IsHermitian :=
    KrausFamily.isHermitian_map _ hσ.isHermitian
  have hXtr : ((prependMixed m c).map σ).trace = 1 := by
    rw [KrausFamily.trace_map isTP_prependMixed, hσ1]
  have hdH : (decoupled q V).IsHermitian := isHermitian_decoupled q V
  have hdtr : (decoupled q V).trace = 1 := by
    rw [hdec, KrausFamily.trace_map isTP_prependMixed, hc1]
  have hptL : partialTraceLeft ((prependMixed m c).map σ) = σ := by
    rw [prependMixed_map, partialTraceLeft_kronecker, trace_smul, trace_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  have h2 : traceDistance ((prependMixed m c).map σ) (decoupled q V) ≤ ε := by
    rw [hdec]
    refine (KrausFamily.traceDistance_map_le _ isTP_prependMixed hσ.isHermitian hcH
      (hσ1.trans hc1.symm)).trans ?_
    have := traceDistance_partialTraceLeft_le hX (isHermitian_refCipher q V)
      (hXtr.trans htr1.symm)
    rw [hptL, partialTraceLeft_refCipher] at this
    rw [traceDistance_comm] at hΦ
    exact this.trans hΦ
  calc traceDistance (refCipher q V) (decoupled q V)
      ≤ traceDistance (refCipher q V) ((prependMixed m c).map σ) +
          traceDistance ((prependMixed m c).map σ) (decoupled q V) :=
        traceDistance_le_add (isHermitian_refCipher q V) hdH hX (htr1.trans hdtr.symm)
          (hXtr.trans hdtr.symm)
    _ ≤ ε + ε := add_le_add hΦ h2
    _ = 2 * ε := by ring

/-- **Authentication needs `2 log d` bits of key** (Barnum-Crépeau-Gottesman-Smith-Tapp 2002,
for the composable definition of Portmann 2017). A composably `ε`-secure authentication scheme
of `d`-dimensional messages, with arbitrary key distribution, mixed encodings and
trace-preserving decodings, has at least `(1 - 2 ε) d²` keys of positive probability. -/
theorem one_sub_two_mul_card_sq_le_card_key_of_composable [Nonempty m] [Nonempty A]
    [Nonempty c] {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1)
    {D : K → J → Matrix (Option m) c ℂ} (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) {ε : ℝ}
    (hsec : IsComposableAuth m q V D ε) :
    (1 - 2 * ε) * (Fintype.card m : ℝ) ^ 2 ≤ #{k | q k ≠ 0} :=
  one_sub_mul_card_sq_le_card_key hq hq1 hV
    (traceDistance_refCipher_decoupled_le_of_composable hq1 hV hD hsec)

/-- **For `n`-qubit messages, `2 n` bits of key**: `(1 - 2 ε) 4^n` keys. -/
theorem one_sub_two_mul_four_pow_le_card_key_of_composable {ι : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty A] [Nonempty c] {q : K → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hq1 : ∑ k, q k = 1) {V : K → Matrix c ((ι → F2) × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1)
    {D : K → J → Matrix (Option (ι → F2)) c ℂ} (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) {ε : ℝ}
    (hsec : IsComposableAuth (ι → F2) q V D ε) :
    (1 - 2 * ε) * (4 : ℝ) ^ Fintype.card ι ≤ #{k | q k ≠ 0} :=
  one_sub_mul_four_pow_le_card_key hq hq1 hV
    (traceDistance_refCipher_decoupled_le_of_composable hq1 hV hD hsec)

end KeyBound

/-! ### The definition is satisfiable -/

section Satisfiable

/-- Eve's attack preserves the norm on average. -/
theorem sum_star_attVec_dotProduct {R c E : Type} [Fintype R] [Fintype c] [DecidableEq c]
    [Fintype E] (Att : KrausFamily c (c × E)) (hAtt : Att.IsTP) (φ : R × c → ℂ) :
    ∑ i, star (attVec (Att.op i) φ) ⬝ᵥ attVec (Att.op i) φ = star φ ⬝ᵥ φ := by
  have hslice : ∀ i r, (fun q => attVec (Att.op i) φ (r, q)) =
      Att.op i *ᵥ fun y => φ (r, y) := fun i r => rfl
  have h : ∀ i, star (attVec (Att.op i) φ) ⬝ᵥ attVec (Att.op i) φ =
      ∑ r, star (Att.op i *ᵥ fun y => φ (r, y)) ⬝ᵥ (Att.op i *ᵥ fun y => φ (r, y)) := by
    intro i
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hslice]
    rfl
  simp only [h]
  rw [Finset.sum_comm]
  simp only [sum_star_mulVec_dotProduct_mulVec _ hAtt]
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

/-- Bob's decoding preserves the norm on average. -/
theorem sum_star_bobVec_dotProduct {R m c E J : Type} [Fintype R] [Fintype m] [Fintype c]
    [DecidableEq c] [Fintype E] [Fintype J] {D : J → Matrix (Option m) c ℂ}
    (hD : ∑ j, (D j)ᴴ * D j = 1) (φ : R × (c × E) → ℂ) :
    ∑ j, star (bobVec (D j) φ) ⬝ᵥ bobVec (D j) φ = star φ ⬝ᵥ φ := by
  have h : ∀ j, star (bobVec (D j) φ) ⬝ᵥ bobVec (D j) φ =
      ∑ r, ∑ e, star (D j *ᵥ fun y => φ (r, (y, e))) ⬝ᵥ (D j *ᵥ fun y => φ (r, (y, e))) := by
    intro j
    rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    rfl
  simp only [h]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ r, ∑ e, star (fun y => φ (r, (y, e))) ⬝ᵥ fun y => φ (r, (y, e)))
    (Finset.sum_congr rfl fun r _ => ?_) ?_
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => sum_star_mulVec_dotProduct_mulVec _ hD _
  · rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl

variable {R m c A K J : Type} [Fintype R] [DecidableEq R] [Fintype m] [DecidableEq m]
  [Fintype c] [DecidableEq c] [Fintype A] [DecidableEq A] [Fintype K] [Fintype J]

omit [DecidableEq R] in
/-- The real output is a state. -/
theorem trace_realOut [Nonempty A] {q : K → ℝ} (hq1 : ∑ k, q k = 1)
    {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1)
    {D : K → J → Matrix (Option m) c ℂ} (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) {E : Type}
    [Fintype E] (Att : KrausFamily c (c × E)) (hAtt : Att.IsTP) {ψ : R × m → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (realOut q V D Att ψ).trace = 1 := by
  have hn : ∀ k α, ∑ i, ∑ j, star (bobVec (D k j) (attVec (Att.op i) (encVec (V k) α ψ))) ⬝ᵥ
      bobVec (D k j) (attVec (Att.op i) (encVec (V k) α ψ)) =
      star (encVec (V k) α ψ) ⬝ᵥ encVec (V k) α ψ := fun k α => by
    simp only [sum_star_bobVec_dotProduct (hD k)]
    exact sum_star_attVec_dotProduct Att hAtt _
  rw [← trace_refState hq1 hV hψ, realOut, refState, trace_sum, trace_sum]
  simp only [trace_smul, trace_vecMulVec, dotProduct_comm _ (star _), smul_eq_mul,
    Fintype.sum_prod_type, ← Finset.mul_sum, hn]

omit [Fintype R] [DecidableEq R] [DecidableEq m] [DecidableEq c] [DecidableEq A] in
theorem posSemidef_realOut [Finite R] {q : K → ℝ} (hq : ∀ k, 0 ≤ q k) (V : K → Matrix c (m × A) ℂ)
    (D : K → J → Matrix (Option m) c ℂ) {E : Type} [Finite E] (Att : KrausFamily c (c × E))
    (ψ : R × m → ℂ) : (realOut q V D Att ψ).PosSemidef := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite E
  exact posSemidef_sum _ fun x _ => (posSemidef_vecMulVec_self_star _).smul
    (Complex.zero_le_real.2 (div_nonneg (hq x.1) (Nat.cast_nonneg _)))

/-- A trace-preserving attack on a nonempty ciphertext space has a nonempty output. -/
theorem nonempty_of_isTP [Nonempty c] {E : Type} [Fintype E] (Att : KrausFamily c (c × E))
    (hAtt : Att.IsTP) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have h := congrFun (congrFun hAtt (Classical.arbitrary c)) (Classical.arbitrary c)
  simp [Matrix.sum_apply, Matrix.mul_apply] at h

/-- **Every scheme is `1`-secure**, so the hypothesis `IsComposableAuth` is satisfiable; the
bounds above carry content for small `ε`. -/
theorem isComposableAuth_one [Nonempty A] [Nonempty c] {q : K → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hq1 : ∑ k, q k = 1) {V : K → Matrix c (m × A) ℂ} (hV : ∀ k, (V k)ᴴ * V k = 1)
    {D : K → J → Matrix (Option m) c ℂ} (hD : ∀ k, ∑ j, (D k j)ᴴ * D k j = 1) :
    IsComposableAuth R q V D 1 := by
  intro E _ _ Att hAtt
  obtain ⟨e₀⟩ := nonempty_of_isTP Att hAtt
  set σ : Matrix E E ℂ := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  have hσ : σ.PosSemidef := posSemidef_vecMulVec_self_star _
  have hσ1 : σ.trace = 1 := by
    simp [σ, trace_vecMulVec, dotProduct, Pi.single_apply]
  refine ⟨σ, 0, hσ, PosSemidef.zero, by rw [add_zero, hσ1], fun ψ hψ => ?_⟩
  refine traceDistance_le_one (posSemidef_realOut hq V D Att ψ)
    (posSemidef_idealOut ψ hσ PosSemidef.zero) (trace_realOut hq1 hV hD Att hAtt hψ) ?_
  rw [← trace_traceOutBob, traceOutBob_idealOut, trace_kronecker, trace_partialTraceRight,
    trace_vecMulVec, dotProduct_comm, hψ, add_zero, hσ1, mul_one]

end Satisfiable

end QAuth
