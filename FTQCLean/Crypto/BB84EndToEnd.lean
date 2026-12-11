/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84Security
import Mathlib.Algebra.Order.Chebyshev

/-!
# BB84 end to end: from the state of the `3 N` pairs to the key distance

`FTQCLean.Crypto.BB84Security` proves the security of BB84 (Shor-Preskill) under one
hypothesis: the Bell weights of the post-test state of the key pairs are the passing marginals of
a law `P` of the Bell label of the `3 N` transmitted pairs. This file derives that hypothesis
from an **arbitrary state `ρ` of the `3 N` pairs** (Eve's attack), and composes the result with
the decoding of the random CSS code and with `BB84.traceDistance_keyMeasurement_le` into a
single statement about the distance of the final key from an ideal key independent of Eve.

**Bell states of many pairs are product states** (`BB84.pauliBell_apply_eq_prod`,
`BB84.pauliBell_splitPair_symm`). The Bell state `|Φ_v⟩ = (1 ⊗ σ_v) |Φ⁺⟩` of `|ι|` pairs is the
tensor product of the one-pair Bell states of the components of `v`; for a split `ι ≃ κ ⊕ τ`
of the pairs, `|Φ_e⟩ = |Φ_{e_κ}⟩ ⊗ |Φ_{e_τ}⟩`. Hence the weight of a partial trace over the
pairs of `τ` on `|Φ_v⟩` is the total weight of all the Bell states whose label has `κ`-part `v`
(`BB84.star_pauliBell_partialTrace_splitPair`).

**The test is diagonal in the Bell basis** (`BB84.sympSyndrome_testOps`). For the roles `ω`,
Alice and Bob measure the bilateral operators `Z ⊗ Z` at the bit-error test position
`(g, ω g 1)` and `X ⊗ X` at the phase-error test position `(g, ω g 2)` of every triple (they
measure `Z`, respectively `X`, on their halves and compare; only the products of their outcomes
are used and the test pairs are discarded). The projectors `Π_s` onto the outcomes are those of
`BellPair.syndromeProj`, and on `|Φ_e⟩` the outcome is the error pattern of `e` at the test
positions. The unnormalized post-test state of the key pairs is
`keyState s ω ρ = tr_test (∑_{s passing} Π_s ρ Π_s)`, and its Bell weights are the passing
marginals of the Bell-label law `P(e) = ⟨Φ_e| ρ |Φ_e⟩` (`BB84.bellWeight_keyState`): this is the
hypothesis of `BB84.bb84_security`, now a theorem. The off-diagonal Bell coherences of `ρ`
created by Eve never enter.

**Security from the state** (`BB84.average_trace_sub_fidelity_keyState_le`,
`BB84.bb84_security_of_state`): for every state `ρ` of the `3 N` pairs, the probability of
passing times the infidelity of the distilled pairs, averaged over the roles and the codes, is
at most `2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`, and at every rate
below `1 - 2 H(δ)` it can be made smaller than any `ε`.

**Decoding the random CSS code** (`BB84.decodePair`, `BB84.decodeLabel_apply_of_mem_hat`). Alice
and Bob each apply the CNOT circuit `|a⟩ ↦ |M a⟩`. It maps Bell states to Bell states up to a
phase, `(x | z) ↦ (M x | z M⁻¹)`, and it moves the `X` checks (the rows of `(M⁻¹)ᵀ` in `R_X`)
and the `Z` checks (the rows of `M` in `R_Z`) to single-qubit checks on `R_X ∪ R_Z`, so that the
positions outside `R_X ∪ R_Z` carry the logical qubits: the key. Every stabilizer label decodes to
a label trivial on the key positions, hence the fidelity of the decoded key pairs with `|Φ⁺⟩` is
at least the weight of the distilled pairs on the stabilizer Bell states
(`BB84.fidelity_le_keyPairs`).

**The key distance** (`BB84.bb84_keyDistance`). For every state `ρ` of the `3 N` pairs and every
purification `Ψ ω M`, by a system of Eve, of the normalized final state of the key pairs, after
Alice and Bob measure their key registers the trace distance to an ideal key (uniform, identical
for Alice and Bob) **independent of Eve's state**, weighted by the probability of passing the
test and averaged over the roles and the codes, is at most
`√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))`. The per-run bound
`p δ ≤ √(p - F)` (`BB84.mul_traceDistance_keyMeasurement_le`) is averaged with the
Cauchy-Schwarz inequality.

Left out: the reduction from the entanglement-based protocol to prepare-and-measure BB84 (Alice
measuring her halves before sending, and the classical CSS-coset key extraction of Shor-Preskill)
is not formalized; the protocol analysed is the entanglement-based one, whose key is the logical
`Z` measurement of the decoded pairs.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* H.-K. Lo, H. F. Chau, *Unconditional security of quantum key distribution over arbitrarily long
  distances*, Science 283, 2050 (1999).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.1
  (title only).

## Main definitions

* `BB84.splitPair`, `BB84.splitSymp`: splitting the pairs and the Bell labels along `κ ⊕ τ ≃ ι`.
* `BB84.roleSplit ω`, `BB84.testOps ω`, `BB84.TestOK`: the roles, the test measurements and the
  passing outcomes.
* `BB84.postTest`, `BB84.keyState`, `BB84.bellLaw`: the post-test states and the Bell-label law.
* `BB84.decodePair`, `BB84.decodeLabel`, `BB84.keyPairs`, `BB84.finalKeyState`: the decoding of
  the random CSS code and the final key pairs.

## Main statements

* `BB84.pauliBell_apply_eq_prod`, `BB84.pauliBell_splitPair_symm`,
  `BB84.star_dotProduct_partialTraceRight_mulVec`, `BB84.star_pauliBell_partialTrace_splitPair`.
* `BB84.sympSyndrome_testOps`, `BB84.star_pauliBell_keyState`, `BB84.bellWeight_keyState`:
  the Bell-weight hypothesis of `BB84.bb84_security` holds.
* `BB84.average_trace_sub_fidelity_keyState_le`, `BB84.bb84_security_of_state`.
* `BB84.pauliBell_comp_decodePair`, `BB84.decodeLabel_apply_of_mem_hat`,
  `BB84.fidelity_le_keyPairs`, `BB84.trace_hashingOutput`.
* `BB84.mul_traceDistance_keyMeasurement_le`, `BB84.bb84_keyDistance`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace BB84

open BellPair HermitianErrorBasis

/-! ### Bell states of many pairs are product states -/

section BellProduct

/-- The real number `1/√2`. -/
noncomputable def invSqrtTwo : ℝ := √(2⁻¹)

/-- The amplitude of the one-pair Bell state with bit-flip label `x` and phase-flip label `z` on
the basis state `|a⟩|b⟩`: `(1 / √2) i^{x z} (-1)^{z a}` if `b = a + x`, and `0` otherwise. -/
noncomputable def bellAmp (x z a b : F2) : ℂ :=
  if b = a + x then
    (invSqrtTwo : ℂ) * (Complex.I ^ (if x = 1 ∧ z = 1 then 1 else 0) * (-1) ^ (z * a).val)
  else 0

theorem I_pow_natCast_val (n : ℕ) : Complex.I ^ (n : ZMod 4).val = Complex.I ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem neg_one_pow_val_add (u w : F2) :
    (-1 : ℂ) ^ (u + w).val = (-1) ^ u.val * (-1) ^ w.val := by
  rcases F2.eq_zero_or_eq_one u with rfl | rfl <;> rcases F2.eq_zero_or_eq_one w with rfl | rfl
  · simp
  · simp
  · simp
  · simp [show (1 + 1 : F2) = 0 from rfl, ZMod.val_one]

theorem neg_one_pow_val_sum {ι : Type} (s : Finset ι) (f : ι → F2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, neg_one_pow_val_add, ih]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem amp_fun_eq : amp (ι → F2) = (invSqrtTwo : ℂ) ^ Fintype.card ι := by
  rw [amp, invSqrtTwo, ← Complex.ofReal_pow]
  congr 1
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [show ((2 : ℝ) ^ Fintype.card ι)⁻¹ = (√(2⁻¹) ^ Fintype.card ι) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num), inv_pow]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

omit [DecidableEq ι] in
theorem numY_eq_sum (v : Symp ι F2) :
    Pauli.numY v = ∑ i, if v (Sum.inl i) = 1 ∧ v (Sum.inr i) = 1 then 1 else 0 := by
  rw [Pauli.numY, Finset.card_filter]

/-- **The Bell state of many pairs is the product of the one-pair Bell states**:
`⟨a, b|Φ_v⟩ = ∏_i ⟨a_i, b_i|Φ_{v_i}⟩`. -/
theorem pauliBell_apply_eq_prod (v : Symp ι F2) (a b : ι → F2) :
    pauliBell v (a, b) = ∏ i, bellAmp (v (Sum.inl i)) (v (Sum.inr i)) (a i) (b i) := by
  rw [pauliBell, bellVec, bellOf_apply, Pauli.hermBasis_op, Pauli.toMatrix_apply]
  simp only [bellAmp, Fintype.prod_ite_zero, Pauli.herm_x, Pauli.herm_z, Pauli.herm_phase,
    I_pow_natCast_val]
  have hiff : b = a + Symp.x v ↔ ∀ i, b i = a i + v (Sum.inl i) := by
    rw [funext_iff]
    rfl
  by_cases h : b = a + Symp.x v
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), prod_mul_distrib, prod_mul_distrib, prod_const,
      card_univ, Finset.prod_pow_eq_pow_sum, ← numY_eq_sum, dotProduct, ← neg_one_pow_val_sum,
      amp_fun_eq]
    simp only [Symp.z_apply]
    ring_nf
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h'), zero_mul]

end BellProduct

/-! ### Splitting the pairs into two groups -/

section Split

variable {κ τ ι : Type} [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ]
  [DecidableEq ι]

/-- Splitting a bit string on `ι ≃ κ ⊕ τ` into its parts on `κ` and on `τ`. -/
def splitFun (σ : κ ⊕ τ ≃ ι) : (ι → F2) ≃ (κ → F2) × (τ → F2) :=
  (σ.arrowCongr (Equiv.refl F2)).symm.trans (Equiv.sumArrowEquivProdArrow κ τ F2)

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitFun_apply_fst (σ : κ ⊕ τ ≃ ι) (a : ι → F2) (k : κ) :
    (splitFun σ a).1 k = a (σ (Sum.inl k)) := rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitFun_apply_snd (σ : κ ⊕ τ ≃ ι) (a : ι → F2) (t : τ) :
    (splitFun σ a).2 t = a (σ (Sum.inr t)) := rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitFun_symm_apply_inl (σ : κ ⊕ τ ≃ ι) (p : (κ → F2) × (τ → F2)) (k : κ) :
    (splitFun σ).symm p (σ (Sum.inl k)) = p.1 k := by
  conv_rhs => rw [← (splitFun σ).apply_symm_apply p]
  rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitFun_symm_apply_inr (σ : κ ⊕ τ ≃ ι) (p : (κ → F2) × (τ → F2)) (t : τ) :
    (splitFun σ).symm p (σ (Sum.inr t)) = p.2 t := by
  conv_rhs => rw [← (splitFun σ).apply_symm_apply p]
  rfl

/-- Splitting the pairs on `ι ≃ κ ⊕ τ` into the pairs on `κ` and the pairs on `τ`: the state
space of `|ι|` pairs (Alice's qubits, then Bob's) is the tensor product of the state spaces of
`|κ|` pairs and of `|τ|` pairs. -/
def splitPair (σ : κ ⊕ τ ≃ ι) :
    (ι → F2) × (ι → F2) ≃ ((κ → F2) × (κ → F2)) × ((τ → F2) × (τ → F2)) :=
  (Equiv.prodCongr (splitFun σ) (splitFun σ)).trans (Equiv.prodProdProdComm _ _ _ _)

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
theorem splitPair_symm_apply (σ : κ ⊕ τ ≃ ι) (a b : κ → F2) (c d : τ → F2) :
    (splitPair σ).symm ((a, b), (c, d)) = ((splitFun σ).symm (a, c), (splitFun σ).symm (b, d)) :=
  rfl

/-- Splitting a Pauli class (a Bell label) on `ι ≃ κ ⊕ τ` into its parts on `κ` and on `τ`. -/
def splitSymp (σ : κ ⊕ τ ≃ ι) : Symp ι F2 ≃ Symp κ F2 × Symp τ F2 :=
  (Equiv.sumArrowEquivProdArrow ι ι F2).trans ((Equiv.prodCongr (splitFun σ) (splitFun σ)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr
      (Equiv.sumArrowEquivProdArrow κ κ F2).symm (Equiv.sumArrowEquivProdArrow τ τ F2).symm)))

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitSymp_apply_fst_inl (σ : κ ⊕ τ ≃ ι) (e : Symp ι F2) (k : κ) :
    (splitSymp σ e).1 (Sum.inl k) = e (Sum.inl (σ (Sum.inl k))) := rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitSymp_apply_fst_inr (σ : κ ⊕ τ ≃ ι) (e : Symp ι F2) (k : κ) :
    (splitSymp σ e).1 (Sum.inr k) = e (Sum.inr (σ (Sum.inl k))) := rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitSymp_apply_snd_inl (σ : κ ⊕ τ ≃ ι) (e : Symp ι F2) (t : τ) :
    (splitSymp σ e).2 (Sum.inl t) = e (Sum.inl (σ (Sum.inr t))) := rfl

omit [Fintype κ] [Fintype τ] [Fintype ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq ι] in
@[simp] theorem splitSymp_apply_snd_inr (σ : κ ⊕ τ ≃ ι) (e : Symp ι F2) (t : τ) :
    (splitSymp σ e).2 (Sum.inr t) = e (Sum.inr (σ (Sum.inr t))) := rfl

/-- **The Bell basis of a split system is the product basis**: `|Φ_e⟩ = |Φ_{e_κ}⟩ ⊗ |Φ_{e_τ}⟩`
for the parts `e_κ`, `e_τ` of the Bell label `e`. -/
theorem pauliBell_splitPair_symm (σ : κ ⊕ τ ≃ ι) (e : Symp ι F2)
    (p : (κ → F2) × (κ → F2)) (q : (τ → F2) × (τ → F2)) :
    pauliBell e ((splitPair σ).symm (p, q)) =
      pauliBell (splitSymp σ e).1 p * pauliBell (splitSymp σ e).2 q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [splitPair_symm_apply, pauliBell_apply_eq_prod, pauliBell_apply_eq_prod,
    pauliBell_apply_eq_prod, ← Equiv.prod_comp σ, Fintype.prod_sum_type]
  simp

/-- The product vector `φ ⊗ χ`. -/
def prodVec {P Q : Type} (φ : P → ℂ) (χ : Q → ℂ) : P × Q → ℂ :=
  fun x => φ x.1 * χ x.2

/-- The tensor product of two Bell states is the Bell state of the joint label. -/
theorem prodVec_pauliBell (σ : κ ⊕ τ ≃ ι) (v : Symp κ F2) (w : Symp τ F2) :
    prodVec (pauliBell v) (pauliBell w) =
      pauliBell ((splitSymp σ).symm (v, w)) ∘ (splitPair σ).symm := by
  funext x
  obtain ⟨p, q⟩ := x
  rw [Function.comp_apply, pauliBell_splitPair_symm, Equiv.apply_symm_apply]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **The weight of a partial trace on a vector, in the Bell basis of the traced pairs**:
`⟨φ| tr_τ Y |φ⟩ = ∑_w ⟨φ ⊗ Φ_w| Y |φ ⊗ Φ_w⟩`. -/
theorem star_dotProduct_partialTraceRight_mulVec {P : Type} [Fintype P]
    (Y : Matrix (P × ((τ → F2) × (τ → F2))) (P × ((τ → F2) × (τ → F2))) ℂ) (φ : P → ℂ) :
    star φ ⬝ᵥ (partialTraceRight Y *ᵥ φ) =
      ∑ w : Symp τ F2, star (prodVec φ (pauliBell w)) ⬝ᵥ (Y *ᵥ prodVec φ (pauliBell w)) := by
  have hc : ∀ t t' : (τ → F2) × (τ → F2),
      ∑ w : Symp τ F2, star (pauliBell w t) * pauliBell w t' = if t = t' then 1 else 0 := by
    intro t t'
    have h := congrFun (congrFun (Pauli.hermBasis τ).sum_vecMulVec_bellVec t') t
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    simp only [vecMulVec_apply, Pi.star_apply] at h
    rw [show (if t = t' then (1 : ℂ) else 0) = if t' = t then 1 else 0 from by
      by_cases htt : t = t' <;> simp [htt, eq_comm]]
    rw [← h]
    exact sum_congr rfl fun w _ => mul_comm _ _
  symm
  calc ∑ w : Symp τ F2, star (prodVec φ (pauliBell w)) ⬝ᵥ (Y *ᵥ prodVec φ (pauliBell w))
      = ∑ x, ∑ y, star (φ x.1) * Y x y * φ y.1 *
          ∑ w : Symp τ F2, star (pauliBell w x.2) * pauliBell w y.2 := by
        simp only [dotProduct, mulVec, prodVec, Pi.star_apply, star_mul', Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => ?_
        refine sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ x : P × ((τ → F2) × (τ → F2)), ∑ p', star (φ x.1) * Y x (p', x.2) * φ p' := by
        simp only [hc, mul_ite, mul_one, mul_zero]
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun p' _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = star φ ⬝ᵥ (partialTraceRight Y *ᵥ φ) := by
        simp only [dotProduct, mulVec, partialTraceRight_apply, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun p' _ => ?_
        ring

/-- Reindexing a quadratic form along an equivalence. -/
theorem star_comp_dotProduct_submatrix_mulVec {S T : Type} [Fintype S] [Fintype T]
    (J : S ≃ T) (X : Matrix T T ℂ) (f : T → ℂ) :
    star (f ∘ J) ⬝ᵥ (X.submatrix J J *ᵥ (f ∘ J)) = star f ⬝ᵥ (X *ᵥ f) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply, Pi.star_apply]
  rw [Equiv.sum_comp J fun t => star (f t) * ∑ s, X t (J s) * f (J s)]
  refine sum_congr rfl fun t _ => ?_
  rw [Equiv.sum_comp J fun t' => X t t' * f t']

omit [DecidableEq κ] in
/-- Summing over the second part of a split label is summing over all labels with a given first
part. -/
theorem sum_splitSymp_symm (σ : κ ⊕ τ ≃ ι) (v : Symp κ F2) (f : Symp ι F2 → ℂ) :
    ∑ w : Symp τ F2, f ((splitSymp σ).symm (v, w)) =
      ∑ e, if (splitSymp σ e).1 = v then f e else 0 := by
  classical
  rw [← Equiv.sum_comp (splitSymp σ).symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- **Bell weights of a reduced state.** The weight of the partial trace over the pairs of `τ` on
the Bell state `|Φ_v⟩` of the pairs of `κ` is the total weight of the Bell states of all the
pairs whose label has `κ`-part `v`. -/
theorem star_pauliBell_partialTrace_splitPair (σ : κ ⊕ τ ≃ ι)
    (X : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) (v : Symp κ F2) :
    star (pauliBell v) ⬝ᵥ (partialTraceRight (X.submatrix (splitPair σ).symm
        (splitPair σ).symm) *ᵥ pauliBell v) =
      ∑ e, if (splitSymp σ e).1 = v then star (pauliBell e) ⬝ᵥ (X *ᵥ pauliBell e) else 0 := by
  rw [star_dotProduct_partialTraceRight_mulVec]
  simp only [prodVec_pauliBell σ, star_comp_dotProduct_submatrix_mulVec]
  exact sum_splitSymp_symm σ v fun e => star (pauliBell e) ⬝ᵥ (X *ᵥ pauliBell e)

end Split

/-! ### The test measurements of BB84 -/

section Test

variable {G : Type} [Fintype G] [DecidableEq G]

variable (G) in
/-- The positions of a triple before the roles are applied: the key position `0` and the two test
positions `1` and `2`. -/
def tripleSplit : G ⊕ G × Fin 2 ≃ G × Fin 3 where
  toFun := Sum.elim (fun g => (g, 0)) fun p => (p.1, p.2.succ)
  invFun p := if h : p.2 = 0 then Sum.inl p.1 else Sum.inr (p.1, p.2.pred h)
  left_inv := by
    rintro (g | ⟨g, j⟩)
    · simp
    · simp [Fin.succ_ne_zero]
  right_inv := by
    rintro ⟨g, k⟩
    by_cases h : k = 0
    · simp [h]
    · simp [h]

/-- The split of the `3 N` positions by the roles `ω` into the key positions `(g, ω g 0)` and the
test positions: `(g, 0)` stands for the bit-error test position `(g, ω g 1)` and `(g, 1)` for
the phase-error test position `(g, ω g 2)`. -/
def roleSplit (ω : Roles G) : G ⊕ G × Fin 2 ≃ G × Fin 3 :=
  (tripleSplit G).trans (Equiv.prodCongrRight fun g => ω g)

omit [Fintype G] [DecidableEq G] in
@[simp] theorem roleSplit_inl (ω : Roles G) (g : G) : roleSplit ω (Sum.inl g) = (g, ω g 0) :=
  rfl

omit [Fintype G] [DecidableEq G] in
@[simp] theorem roleSplit_inr (ω : Roles G) (g : G) (j : Fin 2) :
    roleSplit ω (Sum.inr (g, j)) = (g, ω g j.succ) :=
  rfl

omit [Fintype G] [DecidableEq G] in
/-- The Bell label of the key pairs is the key part of the split label. -/
theorem keyLabel_eq_splitSymp (ω : Roles G) (e : Symp (G × Fin 3) F2) :
    keyLabel ω e = (splitSymp (roleSplit ω) e).1 := by
  funext s
  rcases s with g | g <;> rfl

/-- The bilateral Pauli operators measured by the test: `Z ⊗ Z` at the bit-error test position
`(g, ω g 1)` and `X ⊗ X` at the phase-error test position `(g, ω g 2)`. Alice and Bob measure
`Z` (respectively `X`) on their halves and compare: only the product of their outcomes is used,
and the test pairs are then discarded. -/
def testVec (ω : Roles G) : G ⊕ G → Symp (G × Fin 3) F2
  | Sum.inl g => Symp.mk 0 (Pi.single (g, ω g 1) 1)
  | Sum.inr g => Symp.mk (Pi.single (g, ω g 2) 1) 0

/-- The test operators as one family indexed by `Fin r`, for `BellPair.syndromeProj`. -/
noncomputable def testOps (ω : Roles G) : Fin (Fintype.card (G ⊕ G)) → Pauli (G × Fin 3) :=
  fun j => GenPauli.ofSymp (testVec ω ((Fintype.equivFin (G ⊕ G)).symm j))

/-- The outcome of the test on the Bell state with label `e`: the bit flip at each bit-error test
position and the phase flip at each phase-error test position. -/
def testOutcome (ω : Roles G) (e : Symp (G × Fin 3) F2) : G ⊕ G → F2
  | Sum.inl g => Symp.x e (g, ω g 1)
  | Sum.inr g => Symp.z e (g, ω g 2)

/-- **The test measurement is diagonal in the Bell basis**: on the Bell state `|Φ_e⟩` the
bilateral test measurement yields the bit flips and phase flips of `e` at the test positions. -/
theorem sympSyndrome_testOps (ω : Roles G) (e : Symp (G × Fin 3) F2) :
    StabCode.sympSyndrome (testOps ω) e =
      fun j => testOutcome ω e ((Fintype.equivFin (G ⊕ G)).symm j) := by
  funext j
  rw [sympSyndrome_apply, testOps, GenPauli.toSymp_ofSymp]
  generalize (Fintype.equivFin (G ⊕ G)).symm j = u
  rcases u with g | g
  · simp [testVec, testOutcome, Symp.form_apply, single_dotProduct]
  · simp [testVec, testOutcome, Symp.form_apply, single_dotProduct, ZMod.neg_eq_self_mod_two]

variable (G) in
/-- The test with threshold `thr` **passes** on the outcome `s`: at most `thr` bit errors and at
most `thr` phase errors are seen. -/
noncomputable def TestOK (thr : ℕ) (s : Fin (Fintype.card (G ⊕ G)) → F2) : Prop :=
  #{g | s (Fintype.equivFin (G ⊕ G) (Sum.inl g)) ≠ 0} ≤ thr ∧
    #{g | s (Fintype.equivFin (G ⊕ G) (Sum.inr g)) ≠ 0} ≤ thr

noncomputable instance (thr : ℕ) (s : Fin (Fintype.card (G ⊕ G)) → F2) :
    Decidable (TestOK G thr s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- On a Bell state the measured test passes exactly when the Bell label passes the test. -/
theorem testOK_sympSyndrome_iff (thr : ℕ) (ω : Roles G) (e : Symp (G × Fin 3) F2) :
    TestOK G thr (StabCode.sympSyndrome (testOps ω) e) ↔ Passes thr ω e := by
  simp only [TestOK, sympSyndrome_testOps, Equiv.symm_apply_apply, testOutcome, Passes,
    testBitCount, testPhaseCount]

/-- **The unnormalized state of the `3 N` pairs after a passing test** with the roles `ω`: the
sum over the passing outcomes `s` of `Π_s ρ Π_s`, `Π_s` the projector onto the outcome `s` of the
bilateral test measurements. -/
noncomputable def postTest (thr : ℕ) (ω : Roles G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ :=
  ∑ s ∈ univ.filter (TestOK G thr),
    syndromeProj (testOps ω) s * ρ * (syndromeProj (testOps ω) s)ᴴ

/-- **The unnormalized state of the key pairs after a passing test**: the test pairs are
discarded (partial trace over the test positions of the roles `ω`). Its trace is the probability
that the test passes. -/
noncomputable def keyState (thr : ℕ) (ω : Roles G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ :=
  partialTraceRight ((postTest thr ω ρ).submatrix (splitPair (roleSplit ω)).symm
    (splitPair (roleSplit ω)).symm)

/-- `⟨Φ| A ρ Aᴴ |Φ⟩ = ⟨Aᴴ Φ| ρ |Aᴴ Φ⟩`. -/
theorem star_dotProduct_conj_mulVec {n : Type} [Fintype n] (A ρ : Matrix n n ℂ) (w : n → ℂ) :
    star w ⬝ᵥ ((A * ρ * Aᴴ) *ᵥ w) = star (Aᴴ *ᵥ w) ⬝ᵥ (ρ *ᵥ (Aᴴ *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- The Bell weights of the post-test state are the Bell weights of the passing labels. -/
theorem star_pauliBell_postTest (thr : ℕ) (ω : Roles G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (e : Symp (G × Fin 3) F2) :
    star (pauliBell e) ⬝ᵥ (postTest thr ω ρ *ᵥ pauliBell e) =
      if Passes thr ω e then star (pauliBell e) ⬝ᵥ (ρ *ᵥ pauliBell e) else 0 := by
  have h : ∀ s, star (pauliBell e) ⬝ᵥ ((syndromeProj (testOps ω) s * ρ *
      (syndromeProj (testOps ω) s)ᴴ) *ᵥ pauliBell e) =
      if StabCode.sympSyndrome (testOps ω) e = s then
        star (pauliBell e) ⬝ᵥ (ρ *ᵥ pauliBell e) else 0 := by
    intro s
    rw [star_dotProduct_conj_mulVec, conjTranspose_syndromeProj_mulVec_pauliBell]
    split_ifs <;> simp
  rw [postTest, Matrix.sum_mulVec, dotProduct_sum, sum_congr rfl fun s _ => h s,
    Finset.sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and, testOK_sympSyndrome_iff]

/-- **The Bell weights of the post-test key pairs** (the tensor-structure lemma behind
Shor-Preskill): for every state `ρ` of the `3 N` pairs, not necessarily Bell-diagonal, the weight
of the post-test state of the key pairs on the Bell state `|Φ_v⟩` is the total Bell weight
`⟨Φ_e| ρ |Φ_e⟩` of the labels `e` of the `3 N` pairs that pass the test and have key part `v`.
The test measurements are diagonal in the Bell basis, and the Bell basis of the `3 N` pairs is
the product of the Bell bases of the key pairs and of the test pairs. -/
theorem star_pauliBell_keyState (thr : ℕ) (ω : Roles G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (v : Symp G F2) :
    star (pauliBell v) ⬝ᵥ (keyState thr ω ρ *ᵥ pauliBell v) =
      ∑ e, if Passes thr ω e ∧ keyLabel ω e = v then
        star (pauliBell e) ⬝ᵥ (ρ *ᵥ pauliBell e) else 0 := by
  rw [keyState, star_pauliBell_partialTrace_splitPair]
  refine sum_congr rfl fun e _ => ?_
  rw [star_pauliBell_postTest]
  rw [keyLabel_eq_splitSymp]
  by_cases h1 : Passes thr ω e <;> by_cases h2 : (splitSymp (roleSplit ω) e).1 = v <;>
    simp [h1, h2]

/-- The post-test state of the key pairs is positive semidefinite. -/
theorem posSemidef_keyState (thr : ℕ) (ω : Roles G)
    {ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ}
    (hρ : ρ.PosSemidef) : (keyState thr ω ρ).PosSemidef := by
  refine Matrix.PosSemidef.partialTraceRight (PosSemidef.submatrix ?_ _)
  exact posSemidef_sum _ fun s _ => hρ.mul_mul_conjTranspose_same _

/-- The **Bell-label law** of a state of pairs: `P(e) = ⟨Φ_e| ρ |Φ_e⟩`. For a state of the
`3 N` transmitted pairs this is the law of the bit-flip and phase-flip pattern created by Eve. -/
noncomputable def bellLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) (e : Symp ι F2) : ℝ :=
  (star (pauliBell e) ⬝ᵥ (ρ *ᵥ pauliBell e)).re

theorem bellLaw_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ} (hρ : ρ.PosSemidef)
    (e : Symp ι F2) : 0 ≤ bellLaw ρ e :=
  (Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg (pauliBell e))).1

theorem sum_bellLaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) :
    ∑ e, bellLaw ρ e = ρ.trace.re := by
  rw [trace_eq_sum_pauliBell, Complex.re_sum]
  rfl

/-- **The Bell-weight hypothesis of `BB84.bb84_security` holds**: the post-test states of the key
pairs have as Bell weights the passing marginals of the Bell-label law of the `3 N` pairs. -/
theorem bellWeight_keyState (thr : ℕ) (ω : Roles G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (v : Symp G F2) :
    (star (pauliBell v) ⬝ᵥ (keyState thr ω ρ *ᵥ pauliBell v)).re =
      ∑ e, if Passes thr ω e ∧ keyLabel ω e = v then bellLaw ρ e else 0 := by
  rw [star_pauliBell_keyState, Complex.re_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [bellLaw]

/-- The probability that the test passes is at most one. -/
theorem trace_keyState_re_le (thr : ℕ) (ω : Roles G)
    {ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : (keyState thr ω ρ).trace.re ≤ 1 := by
  classical
  rw [trace_eq_sum_pauliBell, Complex.re_sum]
  simp only [bellWeight_keyState]
  rw [Finset.sum_comm]
  calc ∑ e, ∑ v : Symp G F2, (if Passes thr ω e ∧ keyLabel ω e = v then bellLaw ρ e else 0)
      ≤ ∑ e, bellLaw ρ e := by
        refine sum_le_sum fun e _ => ?_
        rw [Finset.sum_eq_single (keyLabel ω e)]
        · split_ifs with h
          · exact le_rfl
          · exact bellLaw_nonneg hρ e
        · intro v _ hv
          rw [ite_eq_right fun h => hv h.2.symm]
        · simp
    _ = 1 := by rw [sum_bellLaw, htr, Complex.one_re]

end Test

/-! ### Security from the state of the `3 N` pairs -/

section Security

variable {G : Type} [Fintype G] [DecidableEq G]

open Classical in
/-- **Security of BB84 against every attack, with explicit finite-size bounds** (Shor-Preskill
2000), for an **arbitrary state `ρ` of the `3 N` transmitted pairs**. Alice and Bob draw the
roles `ω`, measure the bilateral test operators, keep the key pairs when the test with threshold
`s` passes, and distill them with the random CSS code `M`. The probability that the test passes
times the infidelity of the distilled pairs, averaged over the roles and the codes, is at most
`2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`. The Bell-weight hypothesis
of `BB84.average_trace_sub_fidelity_le` is discharged by `BB84.bellWeight_keyState`. -/
theorem average_trace_sub_fidelity_keyState_le
    {ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {s t : ℕ} (hst : s ≤ t)
    (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ) :
    ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ((keyState s ω ρ).trace.re -
          (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
            star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t)
              (keyState s ω ρ) *ᵥ pauliBell x) else 0).re) ≤
      2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
        hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) :=
  average_trace_sub_fidelity_le (bellLaw ρ) (bellLaw_nonneg hρ)
    (by rw [sum_bellLaw, htr, Complex.one_re]) hst hN RX RZ h (fun ω => keyState s ω ρ)
    (fun ω => posSemidef_keyState s ω hρ) (fun ω v => bellWeight_keyState s ω ρ v)

open Classical in
/-- **Security of BB84 at the key rate `1 - 2 H(δ)`, for every state of the transmitted pairs**
(Shor-Preskill 2000). Let `δ < 1/2` be the tolerated error rate and `0 ≤ R < 1 - 2 H₂(δ)`. For
every `ε > 0` and all large `N` there are a decoding threshold and check sets such that every CSS
code of the random ensemble yields at least `R N` key bits and, for **every state `ρ` of the
`3 N` pairs** prepared by Eve, the probability of passing the test with threshold `⌊δ N⌋` times
the infidelity of the distilled pairs, averaged over the roles and the codes, is at most `ε`. -/
theorem bb84_security_of_state {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)) (h : Disjoint RX RZ),
      (∀ M : (Matrix (Fin N) (Fin N) F2)ˣ,
        R * N ≤ (cssCode M RX RZ h).toStabCode.numLogical) ∧
      ∀ ρ : Matrix ((Fin N × Fin 3 → F2) × (Fin N × Fin 3 → F2))
          ((Fin N × Fin 3 → F2) × (Fin N × Fin 3 → F2)) ℂ,
        ρ.PosSemidef → ρ.trace = 1 →
        ((6 : ℝ) ^ N * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
          ∑ ω : Roles (Fin N), ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
            ((keyState ⌊δ * N⌋₊ ω ρ).trace.re -
              (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
                star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t)
                  (keyState ⌊δ * N⌋₊ ω ρ) *ᵥ pauliBell x) else 0).re) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := bb84_security hδ0 hδ hR0 hR hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, h, hrate, hsec⟩ := hN₀ N hN
  refine ⟨t, RX, RZ, h, hrate, fun ρ hρ htr => ?_⟩
  exact hsec (bellLaw ρ) (bellLaw_nonneg hρ) (by rw [sum_bellLaw, htr, Complex.one_re])
    (fun ω => keyState ⌊δ * N⌋₊ ω ρ) (fun ω => posSemidef_keyState _ ω hρ)
    (fun ω v => bellWeight_keyState _ ω ρ v)

end Security

/-! ### Decoding the random CSS code -/

section Decoding

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The entries of a Bell state of many pairs: `⟨a, b|Φ_v⟩ = d^{-1/2} i^{numY v} (-1)^{z · a}` if
`b = a + x`, and `0` otherwise. -/
theorem pauliBell_apply (v : Symp G F2) (a b : G → F2) :
    pauliBell v (a, b) = (if b = a + Symp.x v then
      Complex.I ^ Pauli.numY v * (-1) ^ (Symp.z v ⬝ᵥ a).val else 0) * amp (G → F2) := by
  rw [pauliBell, bellVec, bellOf_apply, Pauli.hermBasis_op, Pauli.toMatrix_apply]
  simp only [Pauli.herm_x, Pauli.herm_z, Pauli.herm_phase, I_pow_natCast_val]

/-- The Bell state with label `0` is the maximally entangled state `|Φ⁺⟩`. -/
theorem pauliBell_zero : pauliBell (0 : Symp G F2) = phiPlus (G → F2) := by
  rw [pauliBell, bellVec, Pauli.hermBasis_op, Pauli.herm_zero, map_one, bellOf_one]

/-- **The decoding circuit of the random CSS code**: Alice and Bob each apply the CNOT circuit
`|a⟩ ↦ |M a⟩`. As a relabelling of the basis of the pairs, the decoded state at `(a, b)` is the
encoded state at `(M⁻¹ a, M⁻¹ b)`. -/
def decodePair (M : (Matrix G G F2)ˣ) : (G → F2) × (G → F2) ≃ (G → F2) × (G → F2) where
  toFun p := (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ p.1,
    ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ p.2)
  invFun p := ((M : Matrix G G F2) *ᵥ p.1, (M : Matrix G G F2) *ᵥ p.2)
  left_inv p := by simp [mulVec_mulVec]
  right_inv p := by simp [mulVec_mulVec]

/-- The decoding circuit acts on Bell labels by `(x | z) ↦ (M x | z M⁻¹)`. -/
def decodeLabel (M : (Matrix G G F2)ˣ) : Symp G F2 ≃ Symp G F2 where
  toFun v := Symp.mk ((M : Matrix G G F2) *ᵥ Symp.x v)
    (Symp.z v ᵥ* ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2))
  invFun v := Symp.mk (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ Symp.x v)
    (Symp.z v ᵥ* (M : Matrix G G F2))
  left_inv v := by apply Symp.ext_xz <;> simp [mulVec_mulVec, vecMul_vecMul]
  right_inv v := by apply Symp.ext_xz <;> simp [mulVec_mulVec, vecMul_vecMul]

/-- **The decoding circuit maps Bell states to Bell states**, up to a phase:
`(U_M ⊗ U_M)† |Φ_v⟩`, read on the decoded basis, is a phase times `|Φ_{T v}⟩`. -/
theorem pauliBell_comp_decodePair (M : (Matrix G G F2)ˣ) (v : Symp G F2) :
    pauliBell v ∘ decodePair M = (Complex.I ^ Pauli.numY v *
      star (Complex.I ^ Pauli.numY (decodeLabel M v))) • pauliBell (decodeLabel M v) := by
  funext x
  obtain ⟨a, b⟩ := x
  set Mi : Matrix G G F2 := ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2)
  have hdec : decodePair M (a, b) = (Mi *ᵥ a, Mi *ᵥ b) := rfl
  have hiff : Mi *ᵥ b = Mi *ᵥ a + Symp.x v ↔ b = a + (M : Matrix G G F2) *ᵥ Symp.x v := by
    constructor
    · intro hb
      have := congrArg ((M : Matrix G G F2) *ᵥ ·) hb
      simpa [mulVec_add, mulVec_mulVec, Mi] using this
    · rintro rfl
      simp [mulVec_add, mulVec_mulVec, Mi]
  have hdot : Symp.z v ⬝ᵥ (Mi *ᵥ a) = (Symp.z v ᵥ* Mi) ⬝ᵥ a := dotProduct_mulVec _ _ _
  rw [Function.comp_apply, hdec, Pi.smul_apply, smul_eq_mul, pauliBell_apply, pauliBell_apply]
  change _ = _ * ((if b = a + (M : Matrix G G F2) *ᵥ Symp.x v then Complex.I ^ Pauli.numY
    (decodeLabel M v) * (-1) ^ ((Symp.z v ᵥ* Mi) ⬝ᵥ a).val else 0) * amp (G → F2))
  by_cases hb : b = a + (M : Matrix G G F2) *ᵥ Symp.x v
  · rw [ite_eq_left (hiff.2 hb), ite_eq_left hb, hdot]
    have h := star_I_pow_mul_self (Pauli.numY (decodeLabel M v))
    linear_combination (-(Complex.I ^ Pauli.numY v * (-1) ^ ((Symp.z v ᵥ* Mi) ⬝ᵥ a).val *
      amp (G → F2))) * h
  · rw [ite_eq_right fun h => hb (hiff.1 h), ite_eq_right hb]
    ring

/-- The phase of `BB84.pauliBell_comp_decodePair` has modulus one. -/
theorem star_phase_mul_phase (m k : ℕ) :
    star (Complex.I ^ m * star (Complex.I ^ k)) * (Complex.I ^ m * star (Complex.I ^ k)) = 1 := by
  have h1 := star_I_pow_mul_self m
  have h2 := star_I_pow_mul_self k
  rw [star_mul', star_star]
  linear_combination (star (Complex.I ^ k) * Complex.I ^ k) * h1 + h2

/-- **Bell weights of the decoded state**: the weight of the decoded state on `|Φ_{T v}⟩` is the
weight of the encoded state on `|Φ_v⟩`. -/
theorem star_pauliBell_decodeLabel (M : (Matrix G G F2)ˣ)
    (σ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) (v : Symp G F2) :
    star (pauliBell (decodeLabel M v)) ⬝ᵥ (σ.submatrix (decodePair M) (decodePair M) *ᵥ
      pauliBell (decodeLabel M v)) = star (pauliBell v) ⬝ᵥ (σ *ᵥ pauliBell v) := by
  have h := star_comp_dotProduct_submatrix_mulVec (decodePair M) σ (pauliBell v)
  rw [pauliBell_comp_decodePair] at h
  rw [← h, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, star_phase_mul_phase, one_mul]

/-- **Decoding moves the stabilizer to the check positions**: after the decoding circuit, the
label of an element of the stabilizer of the random CSS code is trivial off `R_X ∪ R_Z`. -/
theorem decodeLabel_apply_of_mem_hat {M : (Matrix G G F2)ˣ} {RX RZ : Finset G}
    {h : Disjoint RX RZ} {v : Symp G F2} (hv : v ∈ (cssCode M RX RZ h).toStabCode.hat) {g : G}
    (hg : g ∉ RX ∪ RZ) :
    decodeLabel M v (Sum.inl g) = 0 ∧ decodeLabel M v (Sum.inr g) = 0 := by
  rw [CSSCode.mem_hat_toStabCode, cssCode, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z,
    LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator] at hv
  obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hv
  have hgX : g ∉ RX := fun h' => hg (Finset.mem_union_left _ h')
  have hgZ : g ∉ RZ := fun h' => hg (Finset.mem_union_right _ h')
  have hMM := M.mul_inv
  constructor
  · change ((M : Matrix G G F2) *ᵥ Symp.x v) g = 0
    rw [← hc]
    calc ((M : Matrix G G F2) *ᵥ (c ᵥ* xChecks M RX)) g
        = ∑ a : RX, c a * ((M : Matrix G G F2) * ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2))
            g a := by
          simp only [mulVec, vecMul, dotProduct, xChecks, Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      _ = 0 := by
          rw [hMM]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hga : g ≠ (a : G) := fun h' => hgX (h' ▸ a.property)
          rw [one_apply_ne hga, mul_zero]
  · change (Symp.z v ᵥ* ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2)) g = 0
    rw [← hc']
    calc ((c' ᵥ* zChecks M RZ) ᵥ* ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2)) g
        = ∑ b : RZ, c' b * ((M : Matrix G G F2) * ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2))
            b g := by
          simp only [vecMul, dotProduct, zChecks, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
      _ = 0 := by
          rw [hMM]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hbg : (b : G) ≠ g := fun h' => hgZ (h' ▸ b.property)
          rw [one_apply_ne hbg, mul_zero]

/-- The key positions of the random CSS code after decoding: the positions outside
`R_X ∪ R_Z`, which carry the logical qubits. -/
abbrev KeySite (RX RZ : Finset G) : Type := {g : G // g ∉ RX ∪ RZ}

/-- The split of the positions into the key positions and the check positions. -/
def keySplit (RX RZ : Finset G) : KeySite RX RZ ⊕ {g : G // ¬ g ∉ RX ∪ RZ} ≃ G :=
  Equiv.sumCompl _

/-- **The key pairs**: the state of the logical pairs after the decoding circuit, the check pairs
being discarded. Alice's and Bob's key registers carry `|R_X ∪ R_Zᶜ|` bits each. -/
noncomputable def keyPairs (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (σ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    Matrix ((KeySite RX RZ → F2) × (KeySite RX RZ → F2))
      ((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ℂ :=
  partialTraceRight ((σ.submatrix (decodePair M) (decodePair M)).submatrix
    (splitPair (keySplit RX RZ)).symm (splitPair (keySplit RX RZ)).symm)

/-- Reindexing a matrix along an equivalence preserves the trace. -/
theorem trace_submatrix_equiv {S T : Type} [Fintype S] [Fintype T] (J : S ≃ T)
    (X : Matrix T T ℂ) : (X.submatrix J J).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp J fun t => X t t

/-- The decoding and the discarding of the check pairs preserve the trace. -/
theorem trace_keyPairs (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (σ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    (keyPairs M RX RZ σ).trace = σ.trace := by
  rw [keyPairs, trace_partialTraceRight, trace_submatrix_equiv, trace_submatrix_equiv]

open Classical in
/-- **The fidelity of the key pairs with `|Φ⁺⟩` is at least the weight of the distilled pairs on
the stabilizer Bell states**: every stabilizer label decodes to a label that is trivial on the
key positions. -/
theorem fidelity_le_keyPairs (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ)
    {σ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ} (hσ : σ.PosSemidef) :
    (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
        star (pauliBell x) ⬝ᵥ (σ *ᵥ pauliBell x) else 0).re ≤
      (star (phiPlus (KeySite RX RZ → F2)) ⬝ᵥ
        (keyPairs M RX RZ σ *ᵥ phiPlus (KeySite RX RZ → F2))).re := by
  classical
  rw [keyPairs, ← pauliBell_zero, star_pauliBell_partialTrace_splitPair, Complex.re_sum,
    Complex.re_sum]
  set σ' := σ.submatrix (decodePair M) (decodePair M)
  have hσ' : σ'.PosSemidef := hσ.submatrix _
  have hw : ∀ e, 0 ≤ (star (pauliBell e) ⬝ᵥ (σ' *ᵥ pauliBell e)).re := fun e =>
    (Complex.nonneg_iff.1 (hσ'.dotProduct_mulVec_nonneg (pauliBell e))).1
  calc ∑ x, (if x ∈ (cssCode M RX RZ h).toStabCode.hat then
        star (pauliBell x) ⬝ᵥ (σ *ᵥ pauliBell x) else 0).re
      ≤ ∑ x, (if (splitSymp (keySplit RX RZ) (decodeLabel M x)).1 = 0 then
          star (pauliBell (decodeLabel M x)) ⬝ᵥ (σ' *ᵥ pauliBell (decodeLabel M x))
          else 0).re := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ (cssCode M RX RZ h).toStabCode.hat
        · have h0 : (splitSymp (keySplit RX RZ) (decodeLabel M x)).1 = 0 := by
            funext q
            rcases q with k | k
            · exact (decodeLabel_apply_of_mem_hat hx k.property).1
            · exact (decodeLabel_apply_of_mem_hat hx k.property).2
          rw [ite_eq_left hx, ite_eq_left h0, star_pauliBell_decodeLabel]
        · rw [ite_eq_right hx, Complex.zero_re]
          split_ifs
          · exact hw _
          · exact le_rfl
    _ = ∑ e, (if (splitSymp (keySplit RX RZ) e).1 = 0 then
          star (pauliBell e) ⬝ᵥ (σ' *ᵥ pauliBell e) else 0).re :=
        Equiv.sum_comp (decodeLabel M) fun e => (if (splitSymp (keySplit RX RZ) e).1 = 0 then
          star (pauliBell e) ⬝ᵥ (σ' *ᵥ pauliBell e) else 0).re

/-- The one-way distillation protocol preserves the trace. -/
theorem trace_hashingOutput {r : ℕ} (M : Fin r → Pauli G) (Q : (Fin r → F2) → Symp G F2)
    (ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    (hashingOutput M Q ρ).trace = ρ.trace := by
  rw [trace_eq_sum_pauliBell, trace_eq_sum_pauliBell ρ]
  simp only [star_pauliBell_dotProduct_hashingOutput_mulVec]
  rw [Finset.sum_comm]
  have hs : ∀ s : Fin r → F2, (∑ x, if StabCode.sympSyndrome M (Q s + x) = s then
      star (pauliBell (Q s + x)) ⬝ᵥ (ρ *ᵥ pauliBell (Q s + x)) else 0) =
      ∑ v, if StabCode.sympSyndrome M v = s then
        star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v) else 0 := fun s =>
    Equiv.sum_comp (Equiv.addLeft (Q s)) fun v => if StabCode.sympSyndrome M v = s then
      star (pauliBell v) ⬝ᵥ (ρ *ᵥ pauliBell v) else 0
  simp only [hs]
  rw [Finset.sum_comm]
  simp

/-- The one-way distillation protocol maps states to states. -/
theorem posSemidef_hashingOutput {r : ℕ} (M : Fin r → Pauli G) (Q : (Fin r → F2) → Symp G F2)
    {ρ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ} (hρ : ρ.PosSemidef) :
    (hashingOutput M Q ρ).PosSemidef :=
  posSemidef_sum _ fun _ _ =>
    (hρ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _

open Classical in
/-- The weight of a state on the stabilizer Bell states is at most its trace. -/
theorem fidelity_le_trace (S : StabCode G)
    {σ : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ} (hσ : σ.PosSemidef) :
    (∑ x, if x ∈ S.hat then star (pauliBell x) ⬝ᵥ (σ *ᵥ pauliBell x) else 0).re ≤
      σ.trace.re := by
  classical
  rw [trace_eq_sum_pauliBell, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact (Complex.nonneg_iff.1 (hσ.dotProduct_mulVec_nonneg (pauliBell x))).1

end Decoding

/-! ### The key distance -/

section KeyDistance

/-- **Pass probability times key distance, for one run.** Let `ξ` be the unnormalized state of
the key pairs after a passing test (trace `p ≤ 1`), with fidelity at least `F` with `|Φ⁺⟩`, and
let `Ψ` be a purification of `ξ / p` held jointly by Alice, Bob and Eve. After Alice and Bob
measure their keys, `p` times the trace distance to an ideal key independent of Eve is at most
`√(p - F)`. -/
theorem mul_traceDistance_keyMeasurement_le {κ E : Type} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype E] [DecidableEq E] {ξ : Matrix (κ × κ) (κ × κ) ℂ} {p F : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : F ≤ (star (phiPlus κ) ⬝ᵥ (ξ *ᵥ phiPlus κ)).re)
    (Ψ : (κ × κ) × E → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (hpur : (p : ℂ) • partialTraceRight (vecMulVec Ψ (star Ψ)) = ξ) :
    ∃ e : E → ℂ, star e ⬝ᵥ e = 1 ∧
      p * traceDistance ((keyMeasurement κ E).map (vecMulVec Ψ (star Ψ)))
          (idealKey κ ⊗ₖ vecMulVec e (star e)) ≤ √(p - F) := by
  obtain ⟨e, he, hδ⟩ := traceDistance_keyMeasurement_le Ψ hΨ
  refine ⟨e, he, ?_⟩
  set Fψ := (star (phiPlus κ) ⬝ᵥ (partialTraceRight (vecMulVec Ψ (star Ψ)) *ᵥ phiPlus κ)).re
  have hFξ : (star (phiPlus κ) ⬝ᵥ (ξ *ᵥ phiPlus κ)).re = p * Fψ := by
    rw [← hpur, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hFξ] at hF
  calc p * traceDistance ((keyMeasurement κ E).map (vecMulVec Ψ (star Ψ)))
        (idealKey κ ⊗ₖ vecMulVec e (star e))
      ≤ p * √(1 - Fψ) := mul_le_mul_of_nonneg_left hδ hp0
    _ = √(p * p * (1 - Fψ)) := by
        rw [Real.sqrt_mul (mul_self_nonneg p), Real.sqrt_mul_self hp0]
    _ ≤ √(p - F) := by
        by_cases hc : 0 ≤ p * p * (1 - Fψ)
        · refine Real.sqrt_le_sqrt ?_
          rcases hp0.eq_or_lt with hp | hp
          · rw [← hp] at hF ⊢
            linarith
          · have h1 : 0 ≤ p * (1 - Fψ) := by
              by_contra hneg
              have hneg' := lt_of_not_ge hneg
              nlinarith
            nlinarith
        · rw [Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 hc))]
          exact Real.sqrt_nonneg _

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The state of the key pairs at the end of the protocol: the post-test key pairs with the roles
`ω` and test threshold `s`, distilled with the random CSS code `M` and decoding threshold `t`,
decoded, with the check pairs discarded. -/
noncomputable def finalKeyState (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G)
    (ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    Matrix ((KeySite RX RZ → F2) × (KeySite RX RZ → F2))
      ((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ℂ :=
  keyPairs M RX RZ (hashingOutput (checks M RX RZ) (decTable M RX RZ t) (keyState s ω ρ))

open Classical in
/-- **End-to-end security of BB84: the key is close to an ideal key independent of Eve**
(Shor-Preskill 2000, in the trace-distance form of composable security). Let `ρ` be **any state
of the `3 N` transmitted pairs**. For the roles `ω` and the random CSS code `M`, let
`p_ω = tr (keyState s ω ρ)` be the probability that the test passes, and let `Ψ ω M` be any
purification, by a system `E` of Eve, of the normalized final state of the key pairs
(`BB84.finalKeyState`: test, CSS distillation, decoding circuit, check pairs discarded). After
Alice and Bob measure their key registers, the trace distance between the joint state of the
keys and Eve's system and an ideal key (uniform, identical for Alice and Bob) **independent of
Eve's state**, weighted by the passing probability and averaged over the roles and the codes, is
at most `√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))`. -/
theorem bb84_keyDistance
    {ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {s t : ℕ} (hst : s ≤ t)
    (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ)
    (E : Type) [Fintype E] [DecidableEq E]
    (Ψ : Roles G → (Matrix G G F2)ˣ → ((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × E → ℂ)
    (hΨ : ∀ ω M, star (Ψ ω M) ⬝ᵥ Ψ ω M = 1)
    (hpur : ∀ ω M, ((keyState s ω ρ).trace.re : ℂ) •
      partialTraceRight (vecMulVec (Ψ ω M) (star (Ψ ω M))) = finalKeyState s t ω M RX RZ ρ) :
    ∃ e : Roles G → (Matrix G G F2)ˣ → E → ℂ, (∀ ω M, star (e ω M) ⬝ᵥ e ω M = 1) ∧
      ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, (keyState s ω ρ).trace.re *
          traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
              (vecMulVec (Ψ ω M) (star (Ψ ω M))))
            (idealKey (KeySite RX RZ → F2) ⊗ₖ vecMulVec (e ω M) (star (e ω M))) ≤
        √(2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
          hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)) := by
  set p : Roles G → ℝ := fun ω => (keyState s ω ρ).trace.re
  set D : Roles G → (Matrix G G F2)ˣ → ℝ := fun ω M => p ω -
    (∑ x, if x ∈ (cssCode M RX RZ h).toStabCode.hat then
      star (pauliBell x) ⬝ᵥ (hashingOutput (checks M RX RZ) (decTable M RX RZ t)
        (keyState s ω ρ) *ᵥ pauliBell x) else 0).re
  have hpos : ∀ ω, (keyState s ω ρ).PosSemidef := fun ω => posSemidef_keyState s ω hρ
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => by
    have := (hpos ω).trace_nonneg
    exact (Complex.nonneg_iff.1 this).1
  have hp1 : ∀ ω, p ω ≤ 1 := fun ω => trace_keyState_re_le s ω hρ htr
  have hD0 : ∀ ω M, 0 ≤ D ω M := fun ω M => by
    have h1 := fidelity_le_trace (cssCode M RX RZ h).toStabCode
      (posSemidef_hashingOutput (checks M RX RZ) (decTable M RX RZ t) (hpos ω))
    rw [trace_hashingOutput] at h1
    simp only [D, p]
    linarith
  have hone : ∀ ω M, ∃ e : E → ℂ, star e ⬝ᵥ e = 1 ∧
      p ω * traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
          (vecMulVec (Ψ ω M) (star (Ψ ω M))))
        (idealKey (KeySite RX RZ → F2) ⊗ₖ vecMulVec e (star e)) ≤ √(D ω M) := by
    intro ω M
    refine mul_traceDistance_keyMeasurement_le (hp0 ω) (hp1 ω) ?_ (Ψ ω M) (hΨ ω M) (hpur ω M)
    exact fidelity_le_keyPairs M h
      (posSemidef_hashingOutput (checks M RX RZ) (decTable M RX RZ t) (hpos ω))
  choose e he hle using hone
  refine ⟨e, he, ?_⟩
  set B := 2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
    hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)
  set n : ℝ := (6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ
  have hn : n = (Fintype.card (Roles G × (Matrix G G F2)ˣ) : ℝ) := by
    simp only [n, Fintype.card_prod, Fintype.card_fun, card_perm_fin_three, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have hnpos : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have havg : n⁻¹ * ∑ ω, ∑ M, D ω M ≤ B :=
    average_trace_sub_fidelity_keyState_le hρ htr hst hN RX RZ h
  -- Cauchy-Schwarz: the average of `√D` is at most the square root of the average of `D`
  have hcs : (∑ ω, ∑ M, √(D ω M)) ^ 2 ≤ n * ∑ ω, ∑ M, D ω M := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Roles G × (Matrix G G F2)ˣ)))
      (f := fun x => √(D x.1 x.2))
    rw [card_univ, ← hn] at this
    simp only [Real.sq_sqrt (hD0 _ _)] at this
    rw [Fintype.sum_prod_type' (f := fun a b => √(D a b)),
      Fintype.sum_prod_type' (f := fun a b => D a b)] at this
    exact this
  calc n⁻¹ * ∑ ω, ∑ M, p ω * traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
          (vecMulVec (Ψ ω M) (star (Ψ ω M))))
        (idealKey (KeySite RX RZ → F2) ⊗ₖ vecMulVec (e ω M) (star (e ω M)))
      ≤ n⁻¹ * ∑ ω, ∑ M, √(D ω M) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => sum_le_sum fun M _ => hle ω M)
          (inv_nonneg.2 hnpos.le)
    _ ≤ √(n⁻¹ * ∑ ω, ∑ M, D ω M) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow]
        calc (n⁻¹) ^ 2 * (∑ ω, ∑ M, √(D ω M)) ^ 2 ≤ (n⁻¹) ^ 2 * (n * ∑ ω, ∑ M, D ω M) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = n⁻¹ * ∑ ω, ∑ M, D ω M := by
              field_simp
    _ ≤ √B := Real.sqrt_le_sqrt havg

end KeyDistance

end BB84
