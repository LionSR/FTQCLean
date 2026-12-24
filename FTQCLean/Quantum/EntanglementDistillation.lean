/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Quantum.Channel.Twirling
import FTQCLean.Stabilizer.HashingBound

/-!
# Entanglement distillation and quantum repeaters

Gottesman's Section 18.2 ("Entanglement distillation and quantum repeaters") and Chapter 19
treat noisy entanglement as a resource: Alice and Bob share many noisy copies of a Bell pair and
want fewer, nearly perfect ones, using local operations and classical communication. This file
formalizes the standard theory, following Bennett-DiVincenzo-Smolin-Wootters (BDSW, 1996),
Bennett-Brassard-Popescu-Schumacher-Smolin-Wootters (BBPSSW, 1996), Deutsch et al. (DEJMPS, 1996)
and Briegel-Dür-Cirac-Zoller (1998).

**Bell states.** For a Hermitian error basis `σ_v` of a `d`-level system (for instance the Pauli
operators of `n` qubits) the Bell states are `|Φ_v⟩ = (1 ⊗ σ_v) |Φ⁺⟩`. The transpose trick
`(M ⊗ N) |Φ⁺⟩ = (1 ⊗ N Mᵀ) |Φ⁺⟩` drives everything: the Bell states are orthonormal and
complete, they are the common eigenvectors of the bilateral operators `σ̄_u ⊗ σ_u` with
eigenvalues the commutation signs `s(u, v)`, sending half of `|Φ⁺⟩` through a Pauli channel
gives the Bell-diagonal state with the same probabilities, and the bilateral twirl turns every
state into the Bell-diagonal state with the same Bell fidelities.

**Distillation and error correction.** On `n` qubit pairs, measuring the bilateral stabilizer
generators reveals exactly the syndrome of the Bell label, and Bob's Pauli correction shifts
the label. So the one-way hashing protocol built from a stabilizer code and a decoding table
turns a Bell-diagonal state with label distribution `p` into the Bell-diagonal state of the
residual errors, and its fidelity (weight on labels in `Ŝ`) is the success probability of the
code on the Pauli channel `p` (BDSW, the equivalence of one-way purification protocols and
quantum error-correcting codes). With the hashing bound of `FTQCLean.Stabilizer.HashingBound`
this gives the **hashing protocol**: one-way distillation at every rate `R < 1 - H(q)` from
Bell-diagonal pairs with independent labels of distribution `q`.

**The recurrence protocol.** The bilateral CNOT acts on Bell labels as the symplectic map of the
CNOT (the bit-flip bit of the source is added to the target, the phase bit of the target to the
source), and comparing the standard-basis measurements of the target keeps the labels with no
bit flip on it. On two independent pairs this gives the DEJMPS map on Bell weights; on Werner
pairs of fidelity `F` the output fidelity is the BBPSSW map
`F' = (F² + ((1-F)/3)²) / (F² + 2F(1-F)/3 + 5((1-F)/3)²)`, which increases the fidelity for
`1/2 < F < 1`, has the fixed points `1/4`, `1/2`, `1`, and whose iterates converge to `1` from
every `F > 1/2`.

**Entanglement swapping and repeaters.** A Bell measurement on the middle systems of two Bell
pairs leaves the outer systems in the Bell state whose label is the sum of the three labels,
each outcome with probability `4^{-n}`. For Werner pairs the swapped fidelity is
`F₁ F₂ + (1 - F₁)(1 - F₂)/3`, so the Werner parameters `(4F - 1)/3` multiply and the fidelity
of a chain of `L + 1` segments decays as `1/4 + (3/4) ((4F - 1)/3)^{L+1}`; this is why repeaters
interleave swapping with purification.

Sources: C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters, *Mixed-state
entanglement and quantum error correction*, Phys. Rev. A 54 (1996) 3824; C. H. Bennett,
G. Brassard, S. Popescu, B. Schumacher, J. A. Smolin, W. K. Wootters, *Purification of noisy
entanglement and faithful teleportation via noisy channels*, Phys. Rev. Lett. 76 (1996) 722;
D. Deutsch, A. Ekert, R. Jozsa, C. Macchiavello, S. Popescu, A. Sanpera, *Quantum privacy
amplification and the security of quantum cryptography over noisy channels*, Phys. Rev. Lett. 77
(1996) 2818; H.-J. Briegel, W. Dür, J. I. Cirac, P. Zoller, *Quantum repeaters: the role of
imperfect local operations in quantum communication*, Phys. Rev. Lett. 81 (1998) 5932;
M. Żukowski, A. Zeilinger, M. A. Horne, A. K. Ekert, *"Event-ready-detectors" Bell experiment
via entanglement swapping*, Phys. Rev. Lett. 71 (1993) 4287; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), Section 18.2, Chapter 19, and
Proposition 3.13 for the decoding probabilities.

## Main definitions

* `BellPair.phiPlus`, `BellPair.bellOf K`: `|Φ⁺⟩` and `(1 ⊗ K) |Φ⁺⟩`.
* `HermitianErrorBasis.bellVec`, `HermitianErrorBasis.bilateralOp`,
  `HermitianErrorBasis.bellDiag`, `HermitianErrorBasis.bilateralTwirl`.
* `BellPair.pauliBell v`, `BellPair.bitProj`, `BellPair.syndromeProj`: Bell states of qubit
  pairs and the projectors of bilateral Pauli measurements.
* `BellPair.hashingOutput M Q ρ`: the one-way hashing protocol with generators `M` and decoding
  table `Q`.
* `BellPair.recurrenceOp c t`: bilateral CNOT followed by the parity check of pair `t`.
* `Recurrence.recurrenceOut`, `Recurrence.werner`, `Recurrence.bbpsswMap`.
* `BellPair.swapContract`, `Repeater.swapConv`, `Repeater.swapFidelity`,
  `Repeater.chainFidelity`.

## Main statements

* `BellPair.kronecker_mulVec_phiPlus`: the transpose trick.
* `HermitianErrorBasis.star_bellVec_dotProduct`, `HermitianErrorBasis.sum_vecMulVec_bellVec`:
  the Bell basis is orthonormal and complete.
* `HermitianErrorBasis.bilateralOp_mulVec_bellVec`: `(σ̄_u ⊗ σ_u) |Φ_v⟩ = s(u, v) |Φ_v⟩`.
* `HermitianErrorBasis.sum_kronecker_phiPlus_eq_bellDiag`,
  `HermitianErrorBasis.star_bellVec_dotProduct_bellDiag_mulVec`: Pauli channels on half of
  `|Φ⁺⟩` give Bell-diagonal states with the same probabilities.
* `HermitianErrorBasis.bilateralTwirl_eq_bellDiag`: bilateral twirling makes a state
  Bell-diagonal.
* `BellPair.syndromeProj_mulVec_pauliBell`, `BellPair.trace_syndromeProj_mul_bellDiag_mul`:
  bilateral generator measurements reveal the syndrome, with the syndrome probabilities of the
  Pauli channel.
* `BellPair.hashingOutput_bellDiag`, `BellPair.sum_mem_hat_hashingOutput`: **one-way
  distillation from a stabilizer code**, with fidelity equal to the decoding success
  probability.
* `BellPair.hashing_distillation`: **the hashing protocol** distils at every rate
  `R < 1 - H(q)`.
* `BellPair.exists_cnot_kronecker_mulVec_pauliBell`, `BellPair.recurrenceOp_mul_bellDiag_mul`,
  `BellPair.recurrence_marginal`: the bilateral CNOT on Bell labels and one round of the
  recurrence protocol.
* `Recurrence.recurrenceOut_self`: the DEJMPS map; `Recurrence.bbpsswMap_eq`: the BBPSSW map.
* `Recurrence.lt_bbpsswMap`, `Recurrence.bbpsswMap_eq_self_iff`,
  `Recurrence.tendsto_iterate_bbpsswMap`: purification above fidelity `1/2`, fixed points and
  convergence to a perfect pair.
* `BellPair.swapContract_bellOf`, `BellPair.exists_swapContract_pauliBell`: entanglement
  swapping adds Bell labels.
* `Repeater.swapConv_werner`, `Repeater.chainFidelity_eq`: the swapped fidelity of Werner pairs
  and the exponential decay of an unpurified repeater chain.
-/

open Matrix Finset
open scoped Kronecker

namespace BellPair

/-! ### The maximally entangled state and the transpose trick -/

section MaxEnt

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The amplitude `d^{-1/2}` of the maximally entangled state of two `d`-level systems. -/
noncomputable def amp (n : Type) [Fintype n] : ℂ :=
  ((√((Fintype.card n : ℝ)⁻¹) : ℝ) : ℂ)

omit [DecidableEq n] in
theorem amp_mul_amp : amp n * amp n = (Fintype.card n : ℂ)⁻¹ :=
  HermitianErrorBasis.sqrt_inv_card_mul_self n

omit [DecidableEq n] in
theorem star_amp : star (amp n) = amp n := Complex.conj_ofReal _

/-- The maximally entangled state `|Φ⁺⟩ = d^{-1/2} ∑_a |a⟩|a⟩` of Alice's system (first factor)
and Bob's system (second factor). -/
noncomputable def phiPlus (n : Type) [Fintype n] [DecidableEq n] : n × n → ℂ :=
  fun x => if x.1 = x.2 then amp n else 0

/-- The vector `(1 ⊗ K) |Φ⁺⟩`: Bob applies `K` to his half of `|Φ⁺⟩`. For `K` a Pauli operator
these are the Bell states (Bennett-DiVincenzo-Smolin-Wootters 1996). -/
noncomputable def bellOf (K : Matrix n n ℂ) : n × n → ℂ :=
  (1 ⊗ₖ K) *ᵥ phiPlus n

theorem bellOf_apply (K : Matrix n n ℂ) (x : n × n) : bellOf K x = K x.2 x.1 * amp n := by
  obtain ⟨a, b⟩ := x
  simp [bellOf, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    phiPlus]

theorem bellOf_one : bellOf (1 : Matrix n n ℂ) = phiPlus n := by
  funext x
  obtain ⟨a, b⟩ := x
  rw [bellOf_apply, Matrix.one_apply, phiPlus]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem bellOf_smul (c : ℂ) (K : Matrix n n ℂ) : bellOf (c • K) = c • bellOf K := by
  funext x
  simp [bellOf_apply, mul_assoc]

/-- **The transpose trick**: `(M ⊗ N) |Φ⁺⟩ = (1 ⊗ N Mᵀ) |Φ⁺⟩`. An operation of Alice on her half
of a maximally entangled pair is the transposed operation of Bob on his half. -/
theorem kronecker_mulVec_phiPlus (M N : Matrix n n ℂ) :
    (M ⊗ₖ N) *ᵥ phiPlus n = bellOf (N * Mᵀ) := by
  funext x
  obtain ⟨a, b⟩ := x
  rw [bellOf_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, phiPlus, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- A bilateral operation `A ⊗ B` maps the pair `(1 ⊗ K) |Φ⁺⟩` to `(1 ⊗ B K Aᵀ) |Φ⁺⟩`. -/
theorem kronecker_mulVec_bellOf (A B K : Matrix n n ℂ) :
    (A ⊗ₖ B) *ᵥ bellOf K = bellOf (B * K * Aᵀ) := by
  rw [bellOf, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, kronecker_mulVec_phiPlus]

/-- The overlap of two such pairs is the normalized trace pairing:
`⟨Φ⁺| (1 ⊗ Aᴴ B) |Φ⁺⟩ = tr(Aᴴ B) / d`. -/
theorem star_bellOf_dotProduct (A B : Matrix n n ℂ) :
    star (bellOf A) ⬝ᵥ bellOf B = (Fintype.card n : ℂ)⁻¹ * (Aᴴ * B).trace := by
  rw [← amp_mul_amp]
  simp only [dotProduct, Pi.star_apply, bellOf_apply, Fintype.sum_prod_type, star_mul', star_amp,
    trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Conjugating a rank-one operator: `A |x⟩⟨y| Aᴴ = |A x⟩⟨A y|`. -/
theorem mul_vecMulVec_star_mul {m : Type*} [Fintype m] (A : Matrix m m ℂ) (x y : m → ℂ) :
    A * vecMulVec x (star y) * Aᴴ = vecMulVec (A *ᵥ x) (star (A *ᵥ y)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

end MaxEnt

end BellPair

/-! ### The Bell basis of a Hermitian error basis -/

namespace HermitianErrorBasis

open BellPair

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

/-- The Bell state `|Φ_v⟩ = (1 ⊗ σ_v) |Φ⁺⟩` labelled by the element `v` of the error basis; for
the Pauli basis of one qubit these are `|Φ⁺⟩`, `|Ψ⁺⟩`, `|Ψ⁻⟩`, `|Φ⁻⟩` up to phases
(Bennett-DiVincenzo-Smolin-Wootters 1996). -/
noncomputable def bellVec (v : V) : n × n → ℂ :=
  bellOf (F.op v)

/-- **The Bell states are orthonormal.** -/
theorem star_bellVec_dotProduct [Nonempty n] (u v : V) :
    star (F.bellVec u) ⬝ᵥ F.bellVec v = if u = v then 1 else 0 := by
  rw [bellVec, bellVec, star_bellOf_dotProduct, F.conjTranspose_op, F.trace_op_mul_op]
  split_ifs
  · exact inv_mul_cancel₀ (HermitianErrorBasis.cardC_ne_zero n)
  · exact mul_zero _

/-- The bilateral operator `σ_uᵀ ⊗ σ_u`: Alice applies the complex conjugate `σ̄_u = σ_uᵀ` of the
basis operator, Bob applies `σ_u`. -/
noncomputable def bilateralOp (u : V) : Matrix (n × n) (n × n) ℂ :=
  (F.op u)ᵀ ⊗ₖ F.op u

theorem conjTranspose_bilateralOp (u : V) : (F.bilateralOp u)ᴴ = F.bilateralOp u := by
  rw [bilateralOp, conjTranspose_kronecker, conjTranspose_transpose_eq_transpose_conjTranspose,
    F.conjTranspose_op]

/-- **The Bell states are the common eigenvectors of the bilateral operators**:
`(σ̄_u ⊗ σ_u) |Φ_v⟩ = s(u, v) |Φ_v⟩`, the eigenvalue being the sign of the commutation of `σ_u`
and `σ_v`. Measuring `σ̄_u ⊗ σ_u` on a Bell pair therefore reveals one syndrome bit of its label
without disturbing it (Bennett-DiVincenzo-Smolin-Wootters 1996, the hashing protocol). -/
theorem bilateralOp_mulVec_bellVec (u v : V) :
    F.bilateralOp u *ᵥ F.bellVec v = F.sign u v • F.bellVec v := by
  rw [bilateralOp, bellVec, kronecker_mulVec_bellOf, transpose_transpose, F.op_mul_op_mul_op,
    bellOf_smul]

/-- A Bell-diagonal operator `∑_v c_v |Φ_v⟩⟨Φ_v|`. -/
noncomputable def bellDiag (c : V → ℂ) : Matrix (n × n) (n × n) ℂ :=
  ∑ v, c v • vecMulVec (F.bellVec v) (star (F.bellVec v))

theorem bellDiag_mulVec_bellVec [Nonempty n] (c : V → ℂ) (w : V) :
    F.bellDiag c *ᵥ F.bellVec w = c w • F.bellVec w := by
  rw [bellDiag, Matrix.sum_mulVec]
  simp only [smul_mulVec, vecMulVec_mulVec, F.star_bellVec_dotProduct, op_smul_eq_smul, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The matrix of a Bell-diagonal operator in the Bell basis is diagonal, with the weights `c` on
the diagonal; in particular the fidelity `⟨Φ_v| ρ |Φ_v⟩` of a Bell-diagonal state with `|Φ_v⟩`
is its weight `c v`. -/
theorem star_bellVec_dotProduct_bellDiag_mulVec [Nonempty n] (c : V → ℂ) (u w : V) :
    star (F.bellVec u) ⬝ᵥ (F.bellDiag c *ᵥ F.bellVec w) = if u = w then c u else 0 := by
  rw [bellDiag_mulVec_bellVec, dotProduct_smul, F.star_bellVec_dotProduct, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

theorem trace_bellDiag [Nonempty n] (c : V → ℂ) : (F.bellDiag c).trace = ∑ v, c v := by
  simp only [bellDiag, trace_sum, trace_smul, trace_vecMulVec, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dotProduct_comm, F.star_bellVec_dotProduct, ite_eq_left rfl, mul_one]

/-- **Pauli channels and Bell-diagonal states (the Choi correspondence).** Sending half of
`|Φ⁺⟩` through the Pauli channel `ρ ↦ ∑_v p_v σ_v ρ σ_v` gives the Bell-diagonal state with the
same probabilities, `∑_v p_v |Φ_v⟩⟨Φ_v|` (Bennett-DiVincenzo-Smolin-Wootters
1996). -/
theorem sum_kronecker_phiPlus_eq_bellDiag (p : V → ℂ) :
    ∑ v, p v • ((1 ⊗ₖ F.op v) * vecMulVec (phiPlus n) (star (phiPlus n)) * (1 ⊗ₖ F.op v)ᴴ) =
      F.bellDiag p := by
  simp only [mul_vecMulVec_star_mul, bellDiag, bellVec, bellOf]

/-- **Completeness of the Bell basis**: `∑_v |Φ_v⟩⟨Φ_v| = 1`. -/
theorem sum_vecMulVec_bellVec [Nonempty n] :
    ∑ v, vecMulVec (F.bellVec v) (star (F.bellVec v)) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  -- expand the matrix unit `|b'⟩⟨a'|` in the basis
  have h := congrFun (congrFun (F.eq_sum_coeff (Matrix.single b' a' (1 : ℂ))) b) a
  have hc : ∀ v, F.coeff (Matrix.single b' a' (1 : ℂ)) v =
      (Fintype.card n : ℂ)⁻¹ * F.op v a' b' := fun v => by
    rw [HermitianErrorBasis.coeff]
    congr 1
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single b']
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hc] at h
  simp only [Matrix.sum_apply, vecMulVec_apply, bellVec, bellOf_apply, Pi.star_apply, star_mul',
    star_amp]
  have hstar : ∀ v, star (F.op v b' a') = F.op v a' b' := fun v => by
    rw [← conjTranspose_apply, F.conjTranspose_op]
  simp only [hstar, Matrix.one_apply, Prod.mk.injEq]
  calc ∑ v, F.op v b a * amp n * (F.op v a' b' * amp n)
      = ∑ v, (Fintype.card n : ℂ)⁻¹ * F.op v a' b' * F.op v b a := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← amp_mul_amp]
        ring
    _ = Matrix.single b' a' (1 : ℂ) b a := h.symm
    _ = if a = a' ∧ b = b' then 1 else 0 := by
        rw [Matrix.single_apply]
        by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, eq_comm]

/-- Every operator on a pair is determined by its matrix in the Bell basis:
`ρ = ∑_{v, w} ⟨Φ_v|ρ|Φ_w⟩ |Φ_v⟩⟨Φ_w|`. -/
theorem eq_sum_bell [Nonempty n] (ρ : Matrix (n × n) (n × n) ℂ) :
    ρ = ∑ v, ∑ w, (star (F.bellVec v) ⬝ᵥ (ρ *ᵥ F.bellVec w)) •
      vecMulVec (F.bellVec v) (star (F.bellVec w)) := by
  have h1 : ρ = (∑ v, vecMulVec (F.bellVec v) (star (F.bellVec v))) * ρ *
      ∑ w, vecMulVec (F.bellVec w) (star (F.bellVec w)) := by
    rw [F.sum_vecMulVec_bellVec, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [h1]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [vecMulVec_mul, vecMulVec_mul, vecMul_vecMulVec, ← dotProduct_mulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- The bilateral twirl `ρ ↦ |V|⁻¹ ∑_u (σ̄_u ⊗ σ_u) ρ (σ̄_u ⊗ σ_u)`: Alice and Bob apply the same
random basis operator (Alice its complex conjugate) (Bennett-DiVincenzo-Smolin-Wootters
1996). -/
noncomputable def bilateralTwirl (ρ : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  (Fintype.card V : ℂ)⁻¹ • ∑ u, F.bilateralOp u * ρ * F.bilateralOp u

/-- The bilateral twirl kills the off-diagonal Bell matrix elements and keeps the diagonal ones. -/
theorem star_bellVec_dotProduct_bilateralTwirl (ρ : Matrix (n × n) (n × n) ℂ) (v w : V) :
    star (F.bellVec v) ⬝ᵥ (F.bilateralTwirl ρ *ᵥ F.bellVec w) =
      if v = w then star (F.bellVec v) ⬝ᵥ (ρ *ᵥ F.bellVec v) else 0 := by
  have hterm : ∀ u, star (F.bellVec v) ⬝ᵥ ((F.bilateralOp u * ρ * F.bilateralOp u) *ᵥ
      F.bellVec w) = F.sign u w * star (F.sign u v) *
        (star (F.bellVec v) ⬝ᵥ (ρ *ᵥ F.bellVec w)) := fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, bilateralOp_mulVec_bellVec, mulVec_smul, mulVec_smul,
      dotProduct_smul, dotProduct_mulVec, ← conjTranspose_bilateralOp, ← star_mulVec,
      bilateralOp_mulVec_bellVec, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [bilateralTwirl, smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum]
  simp only [hterm, ← Finset.sum_mul, F.sum_sign_mul_star, smul_eq_mul]
  have : Nonempty V := ⟨v⟩
  have hV : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := V))
  split_ifs with h1 h2 h2
  · subst h2
    field_simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **Bilateral twirling makes every state Bell-diagonal**, with the same Bell-basis fidelities
(Bennett-DiVincenzo-Smolin-Wootters 1996): this is how an arbitrary noisy pair is
brought to the form assumed by the distillation protocols. -/
theorem bilateralTwirl_eq_bellDiag [Nonempty n] (ρ : Matrix (n × n) (n × n) ℂ) :
    F.bilateralTwirl ρ = F.bellDiag fun v => star (F.bellVec v) ⬝ᵥ (ρ *ᵥ F.bellVec v) := by
  rw [F.eq_sum_bell (F.bilateralTwirl ρ)]
  simp only [star_bellVec_dotProduct_bilateralTwirl, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, bellDiag]

end HermitianErrorBasis

/-! ### Bell pairs of qubits: syndrome measurement and Pauli correction -/

namespace BellPair

open HermitianErrorBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Bell state of `n` qubit pairs with label `v`: `(1 ⊗ σ_v) |Φ⁺⟩`, where `σ_v` is the
Hermitian Pauli operator of class `v` (on `n` pairs, `|Φ⁺⟩` is the product of the `n`
single-pair states `|Φ⁺⟩`, the qubits of Alice coming first). -/
noncomputable abbrev pauliBell (v : Symp ι F2) : (ι → F2) × (ι → F2) → ℂ :=
  (Pauli.hermBasis ι).bellVec v

omit [Fintype ι] [DecidableEq ι] in
/-- In characteristic two subtraction of Pauli classes is addition. -/
theorem symp_sub_eq_add (v w : Symp ι F2) : v - w = v + w := by
  funext i
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

omit [DecidableEq ι] in
/-- Every Pauli operator is a phase times the Hermitian Pauli operator of its class. -/
theorem eq_scalar_mul_herm (P : Pauli ι) :
    P = GenPauli.scalar (P.phase - (Pauli.numY P.toSymp : ZMod 4)) * Pauli.herm P.toSymp := by
  rw [GenPauli.scalar_mul_eq]
  refine GenPauli.ext ?_ ?_ ?_
  · simp [GenPauli.toSymp]
  · simp [GenPauli.toSymp]
  · simp

/-- The product of two Hermitian Pauli matrices is a phase `i^k` times the Hermitian Pauli matrix
of the sum of the classes. -/
theorem exists_toMatrix_herm_mul_herm (w v : Symp ι F2) : ∃ k : ZMod 4,
    Pauli.toMatrix (Pauli.herm w) * Pauli.toMatrix (Pauli.herm v) =
      Complex.I ^ k.val • Pauli.toMatrix (Pauli.herm (w + v)) := by
  set P := Pauli.herm w * Pauli.herm v with hPdef
  refine ⟨P.phase - (Pauli.numY P.toSymp : ZMod 4), ?_⟩
  have hP : P.toSymp = w + v := by
    rw [hPdef, GenPauli.toSymp_mul, Pauli.toSymp_herm, Pauli.toSymp_herm]
  calc Pauli.toMatrix (Pauli.herm w) * Pauli.toMatrix (Pauli.herm v) = Pauli.toMatrix P :=
        (map_mul _ _ _).symm
    _ = Pauli.toMatrix (GenPauli.scalar (P.phase - (Pauli.numY P.toSymp : ZMod 4)) *
          Pauli.herm P.toSymp) := congrArg Pauli.toMatrix (eq_scalar_mul_herm P)
    _ = _ := by
        rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, hP]

theorem star_I_pow_mul_self (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]

/-- **Pauli correction of a Bell pair.** If Bob applies `σ_w` to the Bell state of label `v`, he
obtains, up to a phase, the Bell state of label `w + v`. -/
theorem exists_one_kronecker_mulVec_pauliBell (w v : Symp ι F2) : ∃ k : ℕ,
    (1 ⊗ₖ Pauli.toMatrix (Pauli.herm w)) *ᵥ pauliBell v =
      Complex.I ^ k • pauliBell (w + v) := by
  obtain ⟨k, hk⟩ := exists_toMatrix_herm_mul_herm w v
  refine ⟨k.val, ?_⟩
  rw [pauliBell, bellVec, bellOf, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    Pauli.hermBasis_op, hk, ← bellOf, bellOf_smul, pauliBell, bellVec, Pauli.hermBasis_op]

/-- A Pauli correction relabels a Bell-diagonal state:
`(1 ⊗ σ_w) (∑_v c_v |Φ_v⟩⟨Φ_v|) (1 ⊗ σ_w)ᴴ = ∑_x c_{x + w} |Φ_x⟩⟨Φ_x|`. -/
theorem one_kronecker_mul_bellDiag_mul (w : Symp ι F2) (c : Symp ι F2 → ℂ) :
    (1 ⊗ₖ Pauli.toMatrix (Pauli.herm w)) * (Pauli.hermBasis ι).bellDiag c *
        (1 ⊗ₖ Pauli.toMatrix (Pauli.herm w))ᴴ =
      (Pauli.hermBasis ι).bellDiag fun x => c (x + w) := by
  simp only [bellDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec_star_mul]
  have h : ∀ v, vecMulVec ((1 ⊗ₖ Pauli.toMatrix (Pauli.herm w)) *ᵥ pauliBell v)
      (star ((1 ⊗ₖ Pauli.toMatrix (Pauli.herm w)) *ᵥ pauliBell v)) =
        vecMulVec (pauliBell (w + v)) (star (pauliBell (w + v))) := fun v => by
    obtain ⟨k, hk⟩ := exists_one_kronecker_mulVec_pauliBell w v
    rw [hk, star_smul]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have := star_I_pow_mul_self k
    linear_combination (pauliBell (w + v) i * star (pauliBell (w + v) j)) * this
  simp only [pauliBell] at h
  simp only [h]
  refine Fintype.sum_equiv (Equiv.addLeft w) _ _ fun v => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_comm w v, add_assoc, Pauli.symp_add_eq_zero_iff.2 rfl, add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- In characteristic two, `v + w = x` exactly when `v = x + w`. -/
theorem symp_add_eq_iff {v w x : Symp ι F2} : v + w = x ↔ v = x + w := by
  constructor
  · rintro rfl
    rw [add_assoc, Pauli.symp_add_eq_zero_iff.2 rfl, add_zero]
  · rintro rfl
    rw [add_assoc, Pauli.symp_add_eq_zero_iff.2 rfl, add_zero]

theorem hermBasis_sign (u v : Symp ι F2) :
    (Pauli.hermBasis ι).sign u v = (-1 : ℂ) ^ (Symp.form u v).val :=
  rfl

/-- The projector `(1 + (-1)^b σ̄_u ⊗ σ_u) / 2` onto the outcome `(-1)^b` of the bilateral
measurement of `σ̄_u ⊗ σ_u`: Alice and Bob each measure their half of the Pauli operator `σ_u`
(Alice its complex conjugate) and keep the product of the two outcomes. -/
noncomputable def bitProj (u : Symp ι F2) (b : F2) :
    Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • (Pauli.hermBasis ι).bilateralOp u)

/-- The bilateral measurement of `σ̄_u ⊗ σ_u` on the Bell state `|Φ_v⟩` gives the outcome
`(-1)^{⟨u, v⟩}` with certainty and leaves the state unchanged. -/
theorem bitProj_mulVec_pauliBell (u v : Symp ι F2) (b : F2) :
    bitProj u b *ᵥ pauliBell v = if Symp.form u v = b then pauliBell v else 0 := by
  rw [bitProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, pauliBell,
    bilateralOp_mulVec_bellVec, hermBasis_sign]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one (Symp.form u v) with h | h <;> rw [h] <;> ext i <;>
    simp [h1] <;> ring

omit [DecidableEq ι] in
/-- The syndrome of a class with respect to a family of Pauli operators is given by the
symplectic form. -/
theorem sympSyndrome_apply {κ : Type*} (M : κ → Pauli ι) (v : Symp ι F2) (j : κ) :
    StabCode.sympSyndrome M v j = Symp.form (M j).toSymp v := by
  rw [StabCode.sympSyndrome, Pauli.syndrome_apply, GenPauli.toSymp_ofSymp]

/-- The projector onto the joint outcome `s` of the bilateral measurements of the operators
`M j` (the stabilizer generators of the hashing protocol). -/
noncomputable def syndromeProj {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2) :
    Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  (List.ofFn fun j => bitProj (M j).toSymp (s j)).prod

/-- **Bilateral syndrome measurement = syndrome measurement of the code.** Measuring the
bilateral generators `M̄_j ⊗ M_j` on the Bell state `|Φ_v⟩` yields, with certainty, the syndrome
of the error `v` with respect to the generators `M_j` (Bennett-DiVincenzo-Smolin-Wootters 1996:
the equivalence of one-way entanglement purification and quantum error
correction). -/
theorem syndromeProj_mulVec_pauliBell {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2)
    (v : Symp ι F2) :
    syndromeProj M s *ᵥ pauliBell v =
      if StabCode.sympSyndrome M v = s then pauliBell v else 0 := by
  induction r with
  | zero =>
    have : StabCode.sympSyndrome M v = s := funext fun j => j.elim0
    simp [syndromeProj, this]
  | succ r ih =>
    rw [syndromeProj, List.ofFn_succ, List.prod_cons, ← mulVec_mulVec]
    have h := ih (fun j : Fin r => M j.succ) (fun j : Fin r => s j.succ)
    rw [syndromeProj] at h
    rw [h]
    have hiff : StabCode.sympSyndrome M v = s ↔ Symp.form (M 0).toSymp v = s 0 ∧
        StabCode.sympSyndrome (fun j : Fin r => M j.succ) v = fun j => s j.succ := by
      simp only [funext_iff, sympSyndrome_apply, Fin.forall_fin_succ]
    by_cases hA : StabCode.sympSyndrome (fun j : Fin r => M j.succ) v = fun j => s j.succ
    · rw [ite_eq_left hA, bitProj_mulVec_pauliBell]
      by_cases h0 : Symp.form (M 0).toSymp v = s 0
      · rw [ite_eq_left h0, ite_eq_left (hiff.2 ⟨h0, hA⟩)]
      · rw [ite_eq_right h0, ite_eq_right fun h => h0 (hiff.1 h).1]
    · rw [ite_eq_right hA, mulVec_zero, ite_eq_right fun h => hA (hiff.1 h).2]

/-- After the bilateral syndrome measurement with outcome `s`, a Bell-diagonal state keeps exactly
its components whose label has syndrome `s`. -/
theorem syndromeProj_mul_bellDiag_mul {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2)
    (c : Symp ι F2 → ℂ) :
    syndromeProj M s * (Pauli.hermBasis ι).bellDiag c * (syndromeProj M s)ᴴ =
      (Pauli.hermBasis ι).bellDiag fun v => if StabCode.sympSyndrome M v = s then c v else 0 := by
  simp only [bellDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec_star_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := syndromeProj_mulVec_pauliBell M s v
  simp only [pauliBell] at h
  rw [h]
  split_ifs <;> simp

/-- The probability of the outcome `s` of the bilateral syndrome measurement on a Bell-diagonal
state with label distribution `p` is the probability `p_s` of the syndrome `s` for the Pauli
channel `p` (Gottesman, Proposition 3.13 (a), eq. (3.22)). -/
theorem trace_syndromeProj_mul_bellDiag_mul {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2)
    (p : Symp ι F2 → ℝ) :
    (syndromeProj M s * (Pauli.hermBasis ι).bellDiag (fun v => (p v : ℂ)) *
      (syndromeProj M s)ᴴ).trace = (CosetDecoding.synProb (StabCode.sympSyndrome M) p s : ℂ) := by
  rw [syndromeProj_mul_bellDiag_mul, trace_bellDiag, CosetDecoding.synProb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- A sum of Bell-diagonal operators is Bell-diagonal. -/
theorem sum_bellDiag {α : Type*} (t : Finset α) (c : α → Symp ι F2 → ℂ) :
    ∑ a ∈ t, (Pauli.hermBasis ι).bellDiag (c a) =
      (Pauli.hermBasis ι).bellDiag fun v => ∑ a ∈ t, c a v := by
  simp only [bellDiag, Finset.sum_smul]
  exact Finset.sum_comm

/-- The output of the **one-way hashing protocol** with generators `M` and decoding table `Q`:
Alice and Bob measure the bilateral generators, Alice sends her outcomes to Bob, and Bob applies
the correction `σ_{Q s}` for the joint syndrome `s` (Bennett-DiVincenzo-Smolin-Wootters 1996;
Gottesman's decoding table, Proposition 3.13). -/
noncomputable def hashingOutput {r : ℕ} (M : Fin r → Pauli ι) (Q : (Fin r → F2) → Symp ι F2)
    (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) :
    Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  ∑ s, (1 ⊗ₖ Pauli.toMatrix (Pauli.herm (Q s))) * (syndromeProj M s * ρ * (syndromeProj M s)ᴴ) *
    (1 ⊗ₖ Pauli.toMatrix (Pauli.herm (Q s)))ᴴ

/-- The hashing protocol maps the Bell-diagonal state with label distribution `c` to the
Bell-diagonal state in which the label `v` has become `v + Q(syndrome of v)`: exactly the
residual error of syndrome decoding with the table `Q`. -/
theorem hashingOutput_bellDiag {r : ℕ} (M : Fin r → Pauli ι) (Q : (Fin r → F2) → Symp ι F2)
    (c : Symp ι F2 → ℂ) :
    hashingOutput M Q ((Pauli.hermBasis ι).bellDiag c) =
      (Pauli.hermBasis ι).bellDiag fun x =>
        ∑ v, if v + Q (StabCode.sympSyndrome M v) = x then c v else 0 := by
  simp only [hashingOutput, syndromeProj_mul_bellDiag_mul, one_kronecker_mul_bellDiag_mul,
    sum_bellDiag]
  congr 1
  funext x
  have hL : ∀ s : Fin r → F2,
      (if StabCode.sympSyndrome M (x + Q s) = s then c (x + Q s) else 0) =
        ∑ v, if v = x + Q s ∧ StabCode.sympSyndrome M v = s then c v else 0 := fun s => by
    rw [Finset.sum_eq_single (x + Q s)]
    · simp
    · intro v _ hv
      rw [ite_eq_right fun h => hv h.1]
    · simp
  have hR : ∀ v : Symp ι F2,
      (if v + Q (StabCode.sympSyndrome M v) = x then c v else 0) =
        ∑ s, if s = StabCode.sympSyndrome M v ∧ v + Q s = x then c v else 0 := fun v => by
    rw [Finset.sum_eq_single (StabCode.sympSyndrome M v)]
    · simp
    · intro s _ hs
      rw [ite_eq_right fun h => hs h.1]
    · simp
  simp only [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
  have : (v = x + Q s ∧ StabCode.sympSyndrome M v = s) ↔
      (s = StabCode.sympSyndrome M v ∧ v + Q s = x) := by
    rw [symp_add_eq_iff]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  simp only [this]

open Classical in
/-- **One-way entanglement distillation from quantum error correction.** For a Bell-diagonal
input with label distribution `p`, the weight of the output of the hashing protocol on the Bell
states with labels in the stabilizer `Ŝ` (those which, after both parties undo the encoding,
are `|Φ⁺⟩` on the `k` logical pairs) is the probability `p_OK` of successful decoding of the
stabilizer code with the table `Q` on the Pauli channel `p` (Bennett-DiVincenzo-Smolin-Wootters
1996; Gottesman, Proposition 3.13 (c)). -/
theorem sum_mem_hat_hashingOutput {r : ℕ} (S : StabCode ι) (M : Fin r → Pauli ι)
    (Q : (Fin r → F2) → Symp ι F2) (p : Symp ι F2 → ℝ) :
    (∑ x, if x ∈ S.hat then star (pauliBell x) ⬝ᵥ
        (hashingOutput M Q ((Pauli.hermBasis ι).bellDiag fun v => (p v : ℂ)) *ᵥ pauliBell x)
      else 0) =
      (CosetDecoding.succProb S.hat.toAddSubgroup (StabCode.sympSyndrome M) p Q : ℂ) := by
  rw [hashingOutput_bellDiag, CosetDecoding.succProb, Complex.ofReal_sum]
  have hx : ∀ x : Symp ι F2, (if x ∈ S.hat then star (pauliBell x) ⬝ᵥ
      ((Pauli.hermBasis ι).bellDiag (fun x => ∑ v, if v + Q (StabCode.sympSyndrome M v) = x
        then (p v : ℂ) else 0) *ᵥ pauliBell x) else 0) =
      ∑ v, if v + Q (StabCode.sympSyndrome M v) = x ∧ x ∈ S.hat then (p v : ℂ) else 0 := by
    intro x
    rw [pauliBell, star_bellVec_dotProduct_bellDiag_mulVec, ite_eq_left rfl]
    split_ifs with hS
    · exact Finset.sum_congr rfl fun v _ => by simp [hS]
    · exact (Finset.sum_eq_zero fun v _ => by simp [hS]).symm
  simp only [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (v + Q (StabCode.sympSyndrome M v))]
  · rw [symp_sub_eq_add]
    split_ifs <;> simp_all
  · intro x _ hx
    rw [ite_eq_right fun h => hx h.1.symm]
  · simp

end BellPair

/-- Every stabilizer has a generating family indexed by some `Fin r` (for instance all of its
elements). -/
theorem StabCode.exists_isGeneratedBy_fin {ι : Type} [Fintype ι] (S : StabCode ι) :
    ∃ (r : ℕ) (M : Fin r → Pauli ι), S.IsGeneratedBy M := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin S.toSubgroup
  refine ⟨r, fun j => (e.symm j : Pauli ι), ?_⟩
  have hrange : Set.range (fun j => (e.symm j : Pauli ι)) = S.toSubgroup := by
    ext P
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).property
    · intro hP
      exact ⟨e ⟨P, hP⟩, by simp⟩
  rw [StabCode.IsGeneratedBy, hrange, Subgroup.closure_eq]

namespace BellPair

open Classical in
/-- **The hashing protocol** (Bennett-DiVincenzo-Smolin-Wootters 1996; Wilde, *Quantum
Information Theory*, chapter on entanglement distillation): from `n` Bell-diagonal pairs whose
labels are independent with distribution `q`, one-way hashing with a stabilizer code distils
`k ≥ R n` pairs of fidelity at least `1 - ε` for large `n`, for every rate `R < 1 - H(q)`
(entropy in bits). That is, the one-way distillable entanglement of a Bell-diagonal state is at
least `1 - S(ρ)`.

The protocol is that of `BellPair.hashingOutput`: bilateral measurement of the generators of a
random stabilizer code, one-way communication of Alice's outcomes and Bob's Pauli correction from
a maximum-likelihood decoding table; the fidelity is the weight of the output on the Bell states
whose labels lie in `Ŝ`. -/
theorem hashing_distillation {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R * Real.log 2 + IIDProb.entropy q < Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
      ∃ (r : ℕ) (M : Fin r → Pauli (Fin n)) (Q : (Fin r → F2) → Symp (Fin n) F2),
        S.IsGeneratedBy M ∧
        1 - ε ≤ (∑ x, if x ∈ S.hat then star (pauliBell x) ⬝ᵥ
          (hashingOutput M Q ((Pauli.hermBasis (Fin n)).bellDiag
            fun v => (StabCode.iidPauli q v : ℂ)) *ᵥ pauliBell x) else 0).re := by
  obtain ⟨N, hN⟩ := StabCode.hashing_bound hq hq1 hR0 hR hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hSk, hS⟩ := hN n hn
  obtain ⟨r, M, hM⟩ := S.exists_isGeneratedBy_fin
  obtain ⟨Q, hQ⟩ := CosetDecoding.exists_isMaxLikelihood S.hat.toAddSubgroup
    (StabCode.sympSyndrome M) (StabCode.iidPauli q)
  refine ⟨S, hSk, r, M, Q, hM, ?_⟩
  rw [sum_mem_hat_hashingOutput, Complex.ofReal_re]
  exact hS (StabCode.sympSyndrome M) hM.sympSyndrome_eq_iff Q hQ

/-! ### The recurrence protocol: bilateral CNOT and parity check -/

section Recurrence

open HermitianErrorBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The action of the controlled-NOT with control `c` and target `t` on Pauli classes: `x_c` is
added to `x_t` and `z_t` to `z_c` (Gottesman, eq. (6.12)). -/
def cnotSymp (c t : ι) (v : Symp ι F2) : Symp ι F2 :=
  Symp.mk (Function.update (Symp.x v) t (Symp.x v t + Symp.x v c))
    (Function.update (Symp.z v) c (Symp.z v c + Symp.z v t))

omit [Fintype ι] in
theorem toSymp_cnotFun (c t : ι) (P : Pauli ι) :
    (Pauli.cnotFun c t P).toSymp = cnotSymp c t P.toSymp := by
  simp [Pauli.cnotFun, GenPauli.toSymp, cnotSymp]

omit [Fintype ι] in
theorem cnotSymp_cnotSymp {c t : ι} (h : c ≠ t) (v : Symp ι F2) :
    cnotSymp c t (cnotSymp c t v) = v := by
  refine Symp.ext_xz ?_ ?_ <;> funext i <;> by_cases hi : i = t <;> by_cases hc : i = c <;>
    simp [cnotSymp, hi, hc, h, Ne.symm h, add_assoc, F2.add_self]

/-- The controlled-NOT matrix is symmetric. -/
theorem transpose_cnot {c t : ι} (h : c ≠ t) : (Clifford.cnot c t)ᵀ = Clifford.cnot c t := by
  ext s' s
  simp only [transpose_apply, Clifford.cnot, of_apply]
  have hiff : s = Function.update s' t (s' t + s' c) ↔ s' = Function.update s t (s t + s c) := by
    constructor <;> rintro rfl <;> funext i <;> by_cases hi : i = t <;>
      simp [hi, h, add_assoc, F2.add_self]
  simp only [hiff]

/-- The controlled-NOT is an involution. -/
theorem cnot_mul_cnot {c t : ι} (h : c ≠ t) : Clifford.cnot c t * Clifford.cnot c t = 1 := by
  have hu := Clifford.cnot_mem_unitaryGroup h
  rw [Matrix.mem_unitaryGroup_iff] at hu
  have hstar : star (Clifford.cnot c t) = Clifford.cnot c t := by
    rw [star_eq_conjTranspose, conjTranspose, transpose_cnot h]
    ext s' s
    simp only [map_apply, Clifford.cnot, of_apply]
    split_ifs <;> simp
  rwa [hstar] at hu

/-- **The bilateral CNOT on Bell pairs** (Bennett-Brassard-Popescu-Schumacher-Smolin-Wootters
1996; Deutsch et al. 1996): applying the controlled-NOT from pair `c` to pair `t` on both sides
maps the Bell state of label `v` to the Bell state of label `cnotSymp c t v` (up to a phase): the
bit-flip bit of the source is added to the target, the phase bit of the target to the source. -/
theorem exists_cnot_kronecker_mulVec_pauliBell {c t : ι} (h : c ≠ t) (v : Symp ι F2) :
    ∃ k : ℕ, (Clifford.cnot c t ⊗ₖ Clifford.cnot c t) *ᵥ pauliBell v =
      Complex.I ^ k • pauliBell (cnotSymp c t v) := by
  set P := Pauli.cnotFun c t (Pauli.herm v)
  refine ⟨(P.phase - (Pauli.numY P.toSymp : ZMod 4)).val, ?_⟩
  have hP : Pauli.toMatrix P = Complex.I ^ (P.phase - (Pauli.numY P.toSymp : ZMod 4)).val •
      Pauli.toMatrix (Pauli.herm (cnotSymp c t v)) := by
    conv_lhs => rw [eq_scalar_mul_herm P]
    rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, toSymp_cnotFun,
      Pauli.toSymp_herm]
  rw [pauliBell, bellVec, kronecker_mulVec_bellOf, transpose_cnot h, Pauli.hermBasis_op,
    Clifford.cnot_mul_toMatrix c t h, PauliAut.cnot_apply, Matrix.mul_assoc, cnot_mul_cnot h,
    Matrix.mul_one, hP, bellOf_smul, pauliBell, bellVec, Pauli.hermBasis_op]

/-- The class of `Z` on qubit `t`. -/
def zClass (t : ι) : Symp ι F2 :=
  Symp.mk 0 (Pi.single t 1)

/-- The symplectic product with `Z_t` reads off the bit-flip bit at `t`. -/
theorem form_zClass (t : ι) (v : Symp ι F2) : Symp.form (zClass t) v = Symp.x v t := by
  simp [zClass, Symp.form, LinearMap.mk₂_apply]

/-- **The parity check of the recurrence protocol.** Alice and Bob measure pair `t` in the
standard basis and keep the pair when their outcomes agree: on Bell states, this keeps exactly
the labels with no bit flip on pair `t`. -/
theorem bitProj_zClass_mulVec_pauliBell (t : ι) (v : Symp ι F2) :
    bitProj (zClass t) 0 *ᵥ pauliBell v = if Symp.x v t = 0 then pauliBell v else 0 := by
  rw [bitProj_mulVec_pauliBell, form_zClass]

/-- One step of the recurrence protocol on the pairs `c` (kept) and `t` (measured): the bilateral
CNOT followed by the parity check of pair `t`. -/
noncomputable def recurrenceOp (c t : ι) :
    Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  bitProj (zClass t) 0 * (Clifford.cnot c t ⊗ₖ Clifford.cnot c t)

/-- **The recurrence step on Bell-diagonal states**: the (unnormalized) post-selected state is
Bell-diagonal, the label `w` carrying the weight of `cnotSymp c t w` when `w` has no bit flip on
pair `t`, and nothing otherwise. -/
theorem recurrenceOp_mul_bellDiag_mul {c t : ι} (h : c ≠ t) (p : Symp ι F2 → ℂ) :
    recurrenceOp c t * (Pauli.hermBasis ι).bellDiag p * (recurrenceOp c t)ᴴ =
      (Pauli.hermBasis ι).bellDiag fun w =>
        if Symp.x w t = 0 then p (cnotSymp c t w) else 0 := by
  simp only [bellDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec_star_mul]
  have hv : ∀ v, vecMulVec (recurrenceOp c t *ᵥ pauliBell v)
      (star (recurrenceOp c t *ᵥ pauliBell v)) =
        if Symp.x (cnotSymp c t v) t = 0 then
          vecMulVec (pauliBell (cnotSymp c t v)) (star (pauliBell (cnotSymp c t v))) else 0 := by
    intro v
    obtain ⟨k, hk⟩ := exists_cnot_kronecker_mulVec_pauliBell h v
    rw [recurrenceOp, ← mulVec_mulVec, hk, mulVec_smul, bitProj_zClass_mulVec_pauliBell]
    split_ifs
    · rw [star_smul]
      ext i j
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have := star_I_pow_mul_self k
      linear_combination (pauliBell (cnotSymp c t v) i *
        star (pauliBell (cnotSymp c t v) j)) * this
    · simp
  simp only [pauliBell] at hv
  simp only [hv, smul_ite, smul_zero]
  let e : Symp ι F2 ≃ Symp ι F2 :=
    ⟨cnotSymp c t, cnotSymp c t, cnotSymp_cnotSymp h, cnotSymp_cnotSymp h⟩
  refine Fintype.sum_equiv e _ _ fun v => ?_
  simp only [e, Equiv.coe_fn_mk, cnotSymp_cnotSymp h, ite_smul, zero_smul]

end Recurrence

end BellPair

/-! ### The recurrence protocol on Bell labels and the BBPSSW fidelity map -/

namespace Recurrence

open StabCode

/-- The bilateral CNOT on the labels `(x, z)` of a source pair and a target pair: the source
becomes `(x₁, z₁ + z₂)`, the target `(x₁ + x₂, z₂)`. -/
def cnotLabel (l₁ l₂ : F2 × F2) : (F2 × F2) × (F2 × F2) :=
  ((l₁.1, l₁.2 + l₂.2), (l₁.1 + l₂.1, l₂.2))

/-- On two pairs, `cnotSymp 0 1` acts on the labels of the individual pairs by `cnotLabel`. -/
theorem sympEquivPi_cnotSymp (v : Symp (Fin 2) F2) :
    sympEquivPi (BellPair.cnotSymp 0 1 v) 0 =
        (cnotLabel (sympEquivPi v 0) (sympEquivPi v 1)).1 ∧
      sympEquivPi (BellPair.cnotSymp 0 1 v) 1 =
        (cnotLabel (sympEquivPi v 0) (sympEquivPi v 1)).2 := by
  refine ⟨?_, ?_⟩ <;> simp [BellPair.cnotSymp, cnotLabel, add_comm]

/-- The unnormalized label distribution of the kept pair after one round of the recurrence
protocol on two independent Bell-diagonal pairs with label distributions `p₁` (source) and `p₂`
(target): the round succeeds when the target has no bit flip after the bilateral CNOT, that is,
when the two bit-flip bits agree, and then the phase bits add up. -/
def recurrenceOut (p₁ p₂ : F2 × F2 → ℝ) (a : F2 × F2) : ℝ :=
  ∑ b : F2, p₁ (a.1, a.2 + b) * p₂ (a.1, b)

/-- **The recurrence step on labels**: summing over the post-selected outcomes of the bilateral
CNOT recovers `recurrenceOut`. -/
theorem sum_cnotLabel_eq_recurrenceOut (p₁ p₂ : F2 × F2 → ℝ) (a : F2 × F2) :
    ∑ l₁ : F2 × F2, ∑ l₂ : F2 × F2,
        (if (cnotLabel l₁ l₂).2.1 = 0 ∧ (cnotLabel l₁ l₂).1 = a then p₁ l₁ * p₂ l₂ else 0) =
      recurrenceOut p₁ p₂ a := by
  obtain ⟨a₁, a₂⟩ := a
  have h1 : (1 : F2) + 1 = 0 := rfl
  rcases F2.eq_zero_or_eq_one a₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a₂ with rfl | rfl <;>
    simp [recurrenceOut, cnotLabel, Fintype.sum_prod_type, F2.sum_univ, h1] <;> ring

/-- The probability that a round of the recurrence protocol succeeds:
`∑_x (∑_z p₁(x, z)) (∑_z p₂(x, z))`. -/
theorem sum_recurrenceOut (p₁ p₂ : F2 × F2 → ℝ) :
    ∑ a, recurrenceOut p₁ p₂ a = ∑ x : F2, (∑ z : F2, p₁ (x, z)) * (∑ z : F2, p₂ (x, z)) := by
  have h1 : (1 : F2) + 1 = 0 := rfl
  simp [recurrenceOut, Fintype.sum_prod_type, F2.sum_univ, h1]
  ring

/-- The Werner (isotropic) label distribution of fidelity `F`: the pair is `|Φ⁺⟩` with probability
`F` and each of the other three Bell states with probability `(1 - F) / 3`; this is the state
obtained by twirling with random bilateral rotations (Bennett et al. 1996). -/
noncomputable def werner (F : ℝ) : F2 × F2 → ℝ :=
  depolarizingDist (1 - F)

/-- The fidelity of the kept pair after one round of the recurrence protocol of
Bennett-Brassard-Popescu-Schumacher-Smolin-Wootters (1996) on two Werner pairs of fidelity `F`
(followed by a twirl back to a Werner pair):
`F' = (F² + ((1-F)/3)²) / (F² + 2F(1-F)/3 + 5((1-F)/3)²)`. -/
noncomputable def bbpsswMap (F : ℝ) : ℝ :=
  (F ^ 2 + ((1 - F) / 3) ^ 2) / (F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2)

theorem recurrenceOut_werner_zero (F : ℝ) :
    recurrenceOut (werner F) (werner F) 0 = F ^ 2 + ((1 - F) / 3) ^ 2 := by
  have h1 : (1 : F2) + 1 = 0 := rfl
  simp [recurrenceOut, werner, depolarizingDist, F2.sum_univ, Prod.ext_iff]
  ring

theorem sum_recurrenceOut_werner (F : ℝ) :
    ∑ a, recurrenceOut (werner F) (werner F) a =
      F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2 := by
  rw [sum_recurrenceOut]
  simp [werner, depolarizingDist, F2.sum_univ, Prod.ext_iff]
  ring

/-- **The BBPSSW fidelity map** is the fidelity of the kept pair conditioned on success. -/
theorem bbpsswMap_eq (F : ℝ) :
    bbpsswMap F = recurrenceOut (werner F) (werner F) 0 /
      ∑ a, recurrenceOut (werner F) (werner F) a := by
  rw [bbpsswMap, recurrenceOut_werner_zero, sum_recurrenceOut_werner]

/-- The success probability of a round is positive for `0 ≤ F ≤ 1`. -/
theorem bbpssw_den_pos {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    0 < F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2 := by
  rcases eq_or_lt_of_le h0 with rfl | hF
  · norm_num
  · have : 0 ≤ 2 * F * (1 - F) / 3 := by nlinarith
    nlinarith

/-- `F' - F = (1 - F)(2F - 1)(4F - 1) / (9 D)`, where `D` is the success probability. -/
theorem bbpsswMap_sub {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    bbpsswMap F - F = (1 - F) * (2 * F - 1) * (4 * F - 1) /
      (9 * (F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2)) := by
  have hD := bbpssw_den_pos h0 h1
  rw [bbpsswMap, div_sub' hD.ne', div_eq_div_iff hD.ne' (by positivity)]
  ring

/-- **Purification above one half** (BBPSSW 1996): for `1/2 < F < 1`, one round of the
recurrence protocol strictly increases the fidelity. -/
theorem lt_bbpsswMap {F : ℝ} (h0 : 1 / 2 < F) (h1 : F < 1) : F < bbpsswMap F := by
  have h := bbpsswMap_sub (by linarith) h1.le
  have hD := bbpssw_den_pos (F := F) (by linarith) h1.le
  have : 0 < (1 - F) * (2 * F - 1) * (4 * F - 1) /
      (9 * (F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2)) := by
    apply div_pos _ (by positivity)
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

/-- Between `1/4` and `1/2` a round of the recurrence protocol decreases the fidelity. -/
theorem bbpsswMap_lt {F : ℝ} (h0 : 1 / 4 < F) (h1 : F < 1 / 2) : bbpsswMap F < F := by
  have h := bbpsswMap_sub (by linarith) (by linarith)
  have hD := bbpssw_den_pos (F := F) (by linarith) (by linarith)
  have : (1 - F) * (2 * F - 1) * (4 * F - 1) /
      (9 * (F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2)) < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
      (by linarith)
  linarith

/-- The fixed points of the BBPSSW map in `[0, 1]` are `1/4` (the maximally mixed state),
`1/2` (the threshold) and `1` (the perfect Bell pair). -/
theorem bbpsswMap_eq_self_iff {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    bbpsswMap F = F ↔ F = 1 / 4 ∨ F = 1 / 2 ∨ F = 1 := by
  have h := bbpsswMap_sub h0 h1
  have hD := bbpssw_den_pos h0 h1
  rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · right; right; linarith
    · right; left; linarith
    · left; linarith
  · rintro (h | h | h)
    · right; linarith
    · left; right; linarith
    · left; left; linarith

theorem bbpsswMap_le_one {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) : bbpsswMap F ≤ 1 := by
  have hD := bbpssw_den_pos h0 h1
  rw [bbpsswMap, div_le_one hD]
  nlinarith

/-- **Iterated recurrence converges to a perfect Bell pair** (BBPSSW 1996): starting from any
Werner fidelity `F₀ > 1/2`, the iterates of the BBPSSW map converge to `1`. -/
theorem tendsto_iterate_bbpsswMap {F₀ : ℝ} (h0 : 1 / 2 < F₀) (h1 : F₀ ≤ 1) :
    Filter.Tendsto (fun k => bbpsswMap^[k] F₀) Filter.atTop (nhds 1) := by
  set a : ℕ → ℝ := fun k => bbpsswMap^[k] F₀ with ha
  have hbound : ∀ k, 1 / 2 < a k ∧ a k ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      simp only [ha, Function.iterate_succ_apply']
      refine ⟨?_, bbpsswMap_le_one (by linarith [ih.1]) ih.2⟩
      rcases eq_or_lt_of_le ih.2 with h | h
      · simp only [ha] at h
        rw [h, (bbpsswMap_eq_self_iff (by norm_num) le_rfl).2 (Or.inr (Or.inr rfl))]
        norm_num
      · exact lt_trans ih.1 (lt_bbpsswMap ih.1 h)
  have hstep : ∀ k, a k ≤ a (k + 1) := by
    intro k
    simp only [ha, Function.iterate_succ_apply']
    rcases eq_or_lt_of_le (hbound k).2 with h | h
    · simp only [ha] at h
      rw [h, (bbpsswMap_eq_self_iff (by norm_num) le_rfl).2 (Or.inr (Or.inr rfl))]
    · exact (lt_bbpsswMap (hbound k).1 h).le
  have hmono : Monotone a := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range a) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hbound k).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ k, a k
  have hL1 : L ≤ 1 := ciSup_le fun k => (hbound k).2
  have hL0 : 1 / 2 < L := lt_of_lt_of_le (hbound 0).1 (le_ciSup hbdd 0)
  have hcont : ContinuousAt bbpsswMap L := by
    have hD := bbpssw_den_pos (F := L) (by linarith) hL1
    have hN : ContinuousAt (fun F : ℝ => F ^ 2 + ((1 - F) / 3) ^ 2) L := by fun_prop
    have hD' : ContinuousAt (fun F : ℝ => F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2)
        L := by fun_prop
    rw [show bbpsswMap = fun F : ℝ =>
        (F ^ 2 + ((1 - F) / 3) ^ 2) / (F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2) from
      funext fun F => rfl]
    exact hN.div hD' hD.ne'
  have h2 : Filter.Tendsto (fun k => a (k + 1)) Filter.atTop (nhds (bbpsswMap L)) := by
    have : (fun k => a (k + 1)) = bbpsswMap ∘ a := by
      funext k
      simp only [ha, Function.comp_apply, Function.iterate_succ_apply']
    rw [this]
    exact hcont.tendsto.comp hlim
  have h3 : Filter.Tendsto (fun k => a (k + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hlim
  have hfix : bbpsswMap L = L := tendsto_nhds_unique h2 h3
  rcases (bbpsswMap_eq_self_iff (by linarith) hL1).1 hfix with h | h | h
  · linarith
  · linarith
  · rw [← h]
    exact hlim

/-- **The DEJMPS map** (Deutsch-Ekert-Jozsa-Macchiavello-Popescu-Sanpera 1996): on two copies of
a Bell-diagonal pair with weights `A, B, C, D` on `Φ⁺ = (0,0)`, `Φ⁻ = (0,1)`, `Ψ⁺ = (1,0)`,
`Ψ⁻ = (1,1)`, the unnormalized output weights are `A² + B²`, `2AB`, `C² + D²`, `2CD`, and the
round succeeds with probability `(A + B)² + (C + D)²`. (The protocol of DEJMPS precedes this step
by local rotations that permute the labels `Φ⁻`, `Ψ⁺`, `Ψ⁻`.) -/
theorem recurrenceOut_self (p : F2 × F2 → ℝ) :
    recurrenceOut p p (0, 0) = p (0, 0) ^ 2 + p (0, 1) ^ 2 ∧
      recurrenceOut p p (0, 1) = 2 * p (0, 0) * p (0, 1) ∧
      recurrenceOut p p (1, 0) = p (1, 0) ^ 2 + p (1, 1) ^ 2 ∧
      recurrenceOut p p (1, 1) = 2 * p (1, 0) * p (1, 1) ∧
      ∑ a, recurrenceOut p p a = (p (0, 0) + p (0, 1)) ^ 2 + (p (1, 0) + p (1, 1)) ^ 2 := by
  have h1 : (1 : F2) + 1 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [recurrenceOut, F2.sum_univ]
    ring
  · simp [recurrenceOut, F2.sum_univ, h1]
    ring
  · simp [recurrenceOut, F2.sum_univ]
    ring
  · simp [recurrenceOut, F2.sum_univ, h1]
    ring
  · rw [sum_recurrenceOut]
    simp [F2.sum_univ]
    ring

/-- The label marginal behind the recurrence step on two pairs: reindexing by the involution
`cnotSymp 0 1` and splitting a two-pair label into the labels of the pairs turns the post-selected
two-pair weights into `recurrenceOut`. -/
theorem sum_marginal_cnotSymp (p₁ p₂ : F2 × F2 → ℝ) (a : F2 × F2) :
    ∑ w : Symp (Fin 2) F2, (if Symp.x w 1 = 0 ∧ sympEquivPi w 0 = a then
        p₁ (sympEquivPi (BellPair.cnotSymp 0 1 w) 0) *
          p₂ (sympEquivPi (BellPair.cnotSymp 0 1 w) 1) else 0) =
      recurrenceOut p₁ p₂ a := by
  let e : Symp (Fin 2) F2 ≃ Symp (Fin 2) F2 :=
    ⟨BellPair.cnotSymp 0 1, BellPair.cnotSymp 0 1, BellPair.cnotSymp_cnotSymp (by decide),
      BellPair.cnotSymp_cnotSymp (by decide)⟩
  rw [← Equiv.sum_comp e]
  have he : ∀ v, e v = BellPair.cnotSymp 0 1 v := fun v => rfl
  simp only [he]
  have hx : ∀ v : Symp (Fin 2) F2, Symp.x (BellPair.cnotSymp 0 1 v) 1 =
      (sympEquivPi (BellPair.cnotSymp 0 1 v) 1).1 := fun v => rfl
  simp only [hx, (sympEquivPi_cnotSymp _).1, (sympEquivPi_cnotSymp _).2]
  rw [← sum_cnotLabel_eq_recurrenceOut, ← Equiv.sum_comp sympEquivPi.symm,
    ← Equiv.sum_comp (piFinTwoEquiv fun _ => F2 × F2).symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rfl

end Recurrence

namespace BellPair

open HermitianErrorBasis Recurrence StabCode

/-- **One round of the recurrence protocol, quantum mechanically**: on two independent
Bell-diagonal pairs with label distributions `p₁` (pair `0`, kept) and `p₂` (pair `1`,
measured), the bilateral CNOT and the parity check of pair `1` leave a Bell-diagonal state whose
total weight on the two-pair Bell states in which pair `0` has label `a` is `recurrenceOut p₁ p₂ a`
(Bennett-Brassard-Popescu-Schumacher-Smolin-Wootters 1996; Deutsch et al. 1996). -/
theorem recurrence_marginal (p₁ p₂ : F2 × F2 → ℝ) (a : F2 × F2) :
    (∑ w : Symp (Fin 2) F2, if sympEquivPi w 0 = a then
      star (pauliBell w) ⬝ᵥ ((recurrenceOp 0 1 * (Pauli.hermBasis (Fin 2)).bellDiag
        (fun v => ((p₁ (sympEquivPi v 0) * p₂ (sympEquivPi v 1) : ℝ) : ℂ)) *
          (recurrenceOp 0 1)ᴴ) *ᵥ pauliBell w) else 0) =
      (recurrenceOut p₁ p₂ a : ℂ) := by
  rw [recurrenceOp_mul_bellDiag_mul (by decide), ← sum_marginal_cnotSymp, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pauliBell, star_bellVec_dotProduct_bellDiag_mulVec, ite_eq_left rfl]
  split_ifs <;> simp_all

end BellPair

/-! ### Entanglement swapping -/

namespace BellPair

open HermitianErrorBasis

section Swapping

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Entanglement swapping: given a pair `ψ` of systems `A, B` and a pair `φ` of systems `C, D`,
the middle station projects `B, C` onto `χ`; the result is the (unnormalized) state
`(⟨χ|_{BC} ⊗ 1_{AD}) |ψ⟩_{AB} |φ⟩_{CD}` of `A, D`. -/
noncomputable def swapContract (χ ψ φ : n × n → ℂ) : n × n → ℂ :=
  fun x => ∑ b, ∑ c, star (χ (b, c)) * ψ (x.1, b) * φ (c, x.2)

/-- **The swapping identity**: projecting the middle systems of `(1 ⊗ U)|Φ⁺⟩ ⊗ (1 ⊗ V)|Φ⁺⟩`
onto `(1 ⊗ W)|Φ⁺⟩` leaves `d⁻¹ (1 ⊗ V W̄ U)|Φ⁺⟩` on the outer systems, where `W̄` is the complex
conjugate (Żukowski-Zeilinger-Horne-Ekert 1993; Bennett et al. 1993 for teleportation). -/
theorem swapContract_bellOf (W U V : Matrix n n ℂ) :
    swapContract (bellOf W) (bellOf U) (bellOf V) =
      (Fintype.card n : ℂ)⁻¹ • bellOf (V * W.map star * U) := by
  funext x
  obtain ⟨a, d⟩ := x
  simp only [swapContract, bellOf_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, map_apply,
    star_mul', star_amp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← amp_mul_amp (n := n)]
  ring

end Swapping

section PauliSwapping

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The transpose of a Pauli matrix is `±` the matrix itself: `(X^x Z^z)ᵀ = (-1)^{z·x} X^x Z^z`. -/
theorem transpose_toMatrix (P : Pauli ι) :
    (Pauli.toMatrix P)ᵀ = (-1 : ℂ) ^ (P.z ⬝ᵥ P.x).val • Pauli.toMatrix P := by
  ext t s
  rw [transpose_apply, Matrix.smul_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply,
    smul_eq_mul]
  have hiff : s = t + P.x ↔ t = s + P.x := by
    constructor <;> rintro rfl <;> rw [add_assoc, ← two_nsmul, two_nsmul] <;>
      funext i <;> simp [F2.add_self]
  by_cases h : t = s + P.x
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, h, dotProduct_add, F2.neg_one_pow_val_add]
    ring
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h, mul_zero]

/-- The complex conjugate of a Hermitian Pauli matrix is `±` the matrix itself. -/
theorem exists_map_star_toMatrix_herm (w : Symp ι F2) : ∃ e : ℂ, star e * e = 1 ∧
    (Pauli.toMatrix (Pauli.herm w)).map star = e • Pauli.toMatrix (Pauli.herm w) := by
  refine ⟨(-1 : ℂ) ^ ((Pauli.herm w).z ⬝ᵥ (Pauli.herm w).x).val, ?_, ?_⟩
  · rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · have h : (Pauli.toMatrix (Pauli.herm w)).map star = (Pauli.toMatrix (Pauli.herm w))ᴴᵀ := by
      ext i j
      rfl
    rw [h, (Pauli.isHermitian_toMatrix_herm w).eq, transpose_toMatrix]

/-- **Entanglement swapping of Bell pairs of qubits.** A Bell measurement with outcome `w` on the
middle systems of two Bell pairs with labels `u` (on `A, B`) and `v` (on `C, D`) leaves `A, D`
in the Bell state of label `u + v + w`, up to a phase; the outcome has probability `4^{-n}` (the
squared norm of the projected vector), whatever the labels. After Bob's Pauli correction
`σ_w`, the label is `u + v`: the labels of swapped pairs add. -/
theorem exists_swapContract_pauliBell (u v w : Symp ι F2) : ∃ e : ℂ, star e * e = 1 ∧
    swapContract (pauliBell w) (pauliBell u) (pauliBell v) =
      (Fintype.card (ι → F2) : ℂ)⁻¹ • e • pauliBell (u + v + w) := by
  obtain ⟨e₁, he₁, hW⟩ := exists_map_star_toMatrix_herm w
  obtain ⟨k₁, hk₁⟩ := exists_toMatrix_herm_mul_herm v w
  obtain ⟨k₂, hk₂⟩ := exists_toMatrix_herm_mul_herm (v + w) u
  refine ⟨e₁ * Complex.I ^ k₁.val * Complex.I ^ k₂.val, ?_, ?_⟩
  · have h1 := star_I_pow_mul_self k₁.val
    have h2 := star_I_pow_mul_self k₂.val
    simp only [star_mul']
    linear_combination (star (Complex.I ^ k₁.val) * Complex.I ^ k₁.val) *
      (star (Complex.I ^ k₂.val) * Complex.I ^ k₂.val) * he₁ +
      (star (Complex.I ^ k₂.val) * Complex.I ^ k₂.val) * h1 + h2
  · have hM : Pauli.toMatrix (Pauli.herm v) * (Pauli.toMatrix (Pauli.herm w)).map star *
        Pauli.toMatrix (Pauli.herm u) = (e₁ * Complex.I ^ k₁.val * Complex.I ^ k₂.val) •
          Pauli.toMatrix (Pauli.herm (u + v + w)) := by
      rw [hW, Matrix.mul_smul, Matrix.smul_mul, hk₁, Matrix.smul_mul, hk₂, smul_smul, smul_smul,
        show v + w + u = u + v + w by abel]
    simp only [pauliBell, bellVec, Pauli.hermBasis_op]
    rw [swapContract_bellOf, hM, bellOf_smul]

end PauliSwapping

end BellPair

/-! ### Swapping noisy pairs: the fidelity of a repeater chain -/

namespace Repeater

open StabCode Recurrence

/-- The label distribution of a swapped pair: with independent labels of distributions `p` and
`q` on the two segments, the swapped and corrected pair carries the label `u + v`
(`BellPair.exists_swapContract_pauliBell`), whose distribution is the convolution. -/
noncomputable def swapConv (p q : F2 × F2 → ℝ) (x : F2 × F2) : ℝ :=
  ∑ u, p u * q (x + u)

/-- The fidelity of a pair obtained by swapping two Werner pairs of fidelities `F₁` and `F₂`. -/
noncomputable def swapFidelity (F₁ F₂ : ℝ) : ℝ :=
  F₁ * F₂ + (1 - F₁) * (1 - F₂) / 3

/-- **Swapping Werner pairs gives a Werner pair**, of fidelity
`F₁ F₂ + (1 - F₁)(1 - F₂) / 3` (Briegel-Dür-Cirac-Zoller 1998; Dür-Briegel-Cirac-Zoller 1999). -/
theorem swapConv_werner (F₁ F₂ : ℝ) :
    swapConv (werner F₁) (werner F₂) = werner (swapFidelity F₁ F₂) := by
  funext x
  obtain ⟨a, b⟩ := x
  have h1 : (1 : F2) + 1 = 0 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [swapConv, werner, depolarizingDist, swapFidelity, Fintype.sum_prod_type, F2.sum_univ, h1,
      Prod.ext_iff] <;> ring

/-- In terms of the Werner parameter `(4F - 1)/3`, swapping multiplies the parameters. -/
theorem swapFidelity_werner_param (F₁ F₂ : ℝ) :
    (4 * swapFidelity F₁ F₂ - 1) / 3 = ((4 * F₁ - 1) / 3) * ((4 * F₂ - 1) / 3) := by
  unfold swapFidelity
  ring

/-- The fidelity of a chain of `L + 1` Werner segments of fidelity `F` connected by `L`
swappings. -/
noncomputable def chainFidelity (F : ℝ) : ℕ → ℝ
  | 0 => F
  | L + 1 => swapFidelity (chainFidelity F L) F

/-- **Without purification the fidelity of a repeater chain decays exponentially** in the number
of segments: `F_L = 1/4 + (3/4) ((4F - 1)/3)^{L+1}` (Briegel-Dür-Cirac-Zoller 1998). This
is what the nested purification of quantum repeaters overcomes. -/
theorem chainFidelity_eq (F : ℝ) (L : ℕ) :
    chainFidelity F L = 1 / 4 + 3 / 4 * ((4 * F - 1) / 3) ^ (L + 1) := by
  induction L with
  | zero =>
    simp only [chainFidelity]
    ring
  | succ L ih =>
    rw [chainFidelity, swapFidelity, ih]
    ring

end Repeater
