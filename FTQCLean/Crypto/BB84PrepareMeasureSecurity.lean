/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84PrepareMeasure
import FTQCLean.Quantum.Code.CoherentInfo
import FTQCLean.Quantum.Code.OperatorQEC
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Security of prepare-and-measure BB84 against Eve's real system

`FTQCLean.Crypto.BB84EndToEnd` bounds the distance of the final key of **entanglement-based**
BB84 from an ideal key, for Eve holding a *purification* of the final key state
(`BB84.bb84_keyDistance`), and `FTQCLean.Crypto.BB84PrepareMeasure` proves the two reductions of
Shor and Preskill (source replacement and the commutation of the CSS hashing with the key
measurement) for the key-generation part. This file assembles them into **one security theorem
for prepare-and-measure BB84 in which Eve keeps her real system**, and proves the remaining
reduction: the test by local measurements.

**Eve's real system** (`BB84.extendEve`, `BB84.IsCPMap`, `BB84.isCPMap_finalKeyState`). The
processing of the pairs by Alice and Bob (bilateral test, CSS hashing with Pauli corrections,
decoding circuit, discarding of the check pairs) is a completely positive map `Φ`; Eve's system
`E` is carried along by `Φ ⊗ id_E`, defined blockwise. Discarding `E` afterwards is applying `Φ`
to the reduced state (`BB84.IsCPMap.partialTraceRight_extendEve`).

**Every extension** (`BB84.bb84_keyDistance_of_extension`). For **any** positive operator `ξ` on
the key pairs and a system `E` whose marginal is the final key state (Eve's real system, possibly
together with copies of all public messages), the bound of `BB84.bb84_keyDistance` holds for
`ξ`: purify `ξ / p` by a system `R` (`BB84.exists_purification_of_extension`), apply
`BB84.bb84_keyDistance` with Eve holding `E × R`, and discard `R`: the key measurement commutes
with the partial trace over `R` (`BB84.partialTraceRight_keyMeasurement`) and the partial trace
contracts the trace distance (`BB84.traceDistance_keyMeasurement_partialTrace_le`). In
particular the entanglement-based protocol is secure against Eve's real system
(`BB84.bb84_keyDistance_eve`).

**The test by local measurements** (`BB84.keyState_apply_self_eq_local`). In prepare-and-measure
BB84 Alice and Bob do not measure the bilateral operators `Z ⊗ Z` and `X ⊗ X` of
`BB84.postTest`: each measures the test positions in the announced bases (`BB84.testBases ω`:
the Hadamard basis at the phase-error test positions, the computational basis elsewhere) and
they compare (`BB84.LocalPasses`). The product BB84 states `|a_β⟩ ⊗ |b_β⟩` (`BB84.bbPair`) are
common eigenvectors of the bilateral test operators, with eigenvalue the parity of the local
outcomes (`BB84.bilateralOp_testOps_mulVec_bbPair`, `BB84.syndromeProj_testOps_mulVec_bbPair`),
and of the projectors onto the key strings (`BB84.keyDiag_mulVec_bbPair`); computing the trace
in this orthonormal basis (`BB84.trace_eq_sum_of_complete`) shows that for **every** operator `Y`
of the pairs the diagonal of the post-test key state equals the local-test statistics.

**Assembly** (`BB84.keyMeasurement_extendEve_sourceState`, `BB84.bb84_prepareMeasure_security`).
For **any** attack `Att` of Eve on the transmitted qubits (a Kraus map whose output is Bob's
qubits and Eve's system), the joint state of the measured keys and Eve's system produced by the
entanglement-based protocol on the source state `BB84.sourceState Att` equals the state
`BB84.pmKeyState` of the prepare-and-measure protocol (Alice sends uniformly random BB84 states,
Bob measures in the same bases, local test, classical error correction `BB84.bobCorrect` and
privacy amplification `BB84.keyBits`): the Shor-Preskill commutation
(`BB84.keyPairs_hashingOutput_apply_self`), the local test, and source replacement
(`BB84.aliceMeasure_map_onSecond_map_phiPlus`, entrywise:
`BB84.star_bbPair_eveBlock_sourceState`), each blockwise in Eve's system. Hence the
prepare-and-measure key, jointly with Eve's real system, is within
`√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))` (weighted by the passing
probability and averaged over the roles and the codes) of an ideal key independent of Eve.

Restrictions. The roles `ω` fix the bases: the key and bit-error test positions are measured in
the computational basis and the phase-error test positions in the Hadamard basis (the
"efficient" variant; sifting of randomly chosen bases is not modelled). The bound is averaged
over the public roles and codes, which is the distance of the cq-states with these registers;
the announced syndrome and test outcomes are not given to Eve explicitly in
`BB84.bb84_prepareMeasure_security`, but `BB84.bb84_keyDistance_of_extension` covers any
extension, so adding them is a matter of exhibiting the extension. The attack is a single
collective channel on all transmitted qubits (the most general attack on the quantum channel).
The rates and parameter choices are those of `BB84.bb84_security_of_state`.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85 (2000), arXiv:quant-ph/0003004.
* C. H. Bennett, G. Brassard, N. D. Mermin, *Quantum cryptography without Bell's theorem*,
  Phys. Rev. Lett. 68 (1992) (source replacement).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.1
  (title only).

## Main definitions

* `BB84.eveBlock`, `BB84.extendEve`, `BB84.IsCPMap`: maps of the pairs with Eve's system kept.
* `BB84.testBases`, `BB84.keyPart`, `BB84.LocalPasses`, `BB84.bbPair`, `BB84.localOutcome`,
  `BB84.keyDiag`: the local test.
* `BB84.bobBlock`, `BB84.classicalKeys`, `BB84.pmKeyState`, `BB84.sourceState`: the
  prepare-and-measure protocol.

## Main statements

* `BB84.isCPMap_finalKeyState`, `BB84.IsCPMap.partialTraceRight_extendEve`.
* `BB84.bb84_keyDistance_of_extension`, `BB84.bb84_keyDistance_eve`.
* `BB84.keyState_apply_self_eq_local`: the local test has the statistics of the bilateral one.
* `BB84.star_bbPair_eveBlock_sourceState`, `BB84.keyMeasurement_extendEve_sourceState`.
* `BB84.bb84_prepareMeasure_security`: prepare-and-measure BB84 with Eve's real system.
-/

open Matrix Finset BellPair
open scoped Kronecker ComplexOrder
open OperatorQEC (tensorVec)

namespace BB84

/-! ### Extending a map of the pairs by Eve's system -/

section Extension

variable {P Q R E : Type}

/-- The block `⟨e| ρ |e'⟩` of an operator of a system and Eve's system `E`. -/
def eveBlock (ρ : Matrix (P × E) (P × E) ℂ) (e e' : E) : Matrix P P ℂ :=
  fun p p' => ρ (p, e) (p', e')

/-- **The map `Φ ⊗ id_E`**: the map `Φ` of Alice's and Bob's systems, applied while Eve's system
`E` is left alone, acting on the blocks `⟨e| ρ |e'⟩`. -/
def extendEve (Φ : Matrix P P ℂ → Matrix Q Q ℂ) (ρ : Matrix (P × E) (P × E) ℂ) :
    Matrix (Q × E) (Q × E) ℂ :=
  fun q q' => Φ (eveBlock ρ q.2 q'.2) q.1 q'.1

/-- A **completely positive additive map**: `Φ ⊗ id_E` maps positive operators to positive
operators for every system `E`. -/
structure IsCPMap (Φ : Matrix P P ℂ → Matrix Q Q ℂ) : Prop where
  map_add : ∀ X Y, Φ (X + Y) = Φ X + Φ Y
  posSemidef : ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : Matrix (P × E) (P × E) ℂ),
    ρ.PosSemidef → (extendEve Φ ρ).PosSemidef

namespace IsCPMap

variable {Φ : Matrix P P ℂ → Matrix Q Q ℂ}

/-- The additive map underlying a completely positive map. -/
def toAddMonoidHom (hΦ : IsCPMap Φ) : Matrix P P ℂ →+ Matrix Q Q ℂ :=
  AddMonoidHom.mk' Φ hΦ.map_add

theorem map_sum (hΦ : IsCPMap Φ) {ι : Type} (s : Finset ι) (X : ι → Matrix P P ℂ) :
    Φ (∑ i ∈ s, X i) = ∑ i ∈ s, Φ (X i) :=
  _root_.map_sum hΦ.toAddMonoidHom X s

/-- **Discarding Eve's system after `Φ ⊗ id_E` is `Φ` after discarding it.** -/
theorem partialTraceRight_extendEve [Fintype E] (hΦ : IsCPMap Φ) (ρ : Matrix (P × E) (P × E) ℂ) :
    partialTraceRight (extendEve Φ ρ) = Φ (partialTraceRight ρ) := by
  have h : partialTraceRight ρ = ∑ e, eveBlock ρ e e := by
    ext p p'
    simp [partialTraceRight_apply, Matrix.sum_apply, eveBlock]
  rw [h, hΦ.map_sum]
  ext q q'
  simp [partialTraceRight_apply, Matrix.sum_apply, extendEve]

theorem comp {S : Type} {Ψ : Matrix S S ℂ → Matrix P P ℂ} (hΦ : IsCPMap Φ)
    (hΨ : IsCPMap Ψ) : IsCPMap (fun X => Φ (Ψ X)) where
  map_add X Y := by rw [hΨ.map_add, hΦ.map_add]
  posSemidef E _ _ ρ hρ := hΦ.posSemidef E (extendEve Ψ ρ) (hΨ.posSemidef E ρ hρ)

end IsCPMap

variable [DecidableEq E]

theorem extendEve_conj [Fintype P] [Fintype E] (A : Matrix Q P ℂ) (ρ : Matrix (P × E) (P × E) ℂ) :
    extendEve (fun X => A * X * Aᴴ) ρ =
      (A ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (A ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
  ext ⟨q, e⟩ ⟨q', e'⟩
  simp only [extendEve, eveBlock, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_zero, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]

/-- Conjugation is completely positive. -/
theorem isCPMap_conj [Fintype P] [Finite Q] (A : Matrix Q P ℂ) : IsCPMap (fun X => A * X * Aᴴ) where
  map_add X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  posSemidef E _ _ ρ hρ := by
    have := Fintype.ofFinite Q
    rw [extendEve_conj]
    exact hρ.mul_mul_conjTranspose_same _

/-- Sums of completely positive maps are completely positive. -/
theorem isCPMap_sum {ι : Type} (s : Finset ι) {Φ : ι → Matrix P P ℂ → Matrix Q Q ℂ}
    (hΦ : ∀ i ∈ s, IsCPMap (Φ i)) : IsCPMap (fun X => ∑ i ∈ s, Φ i X) where
  map_add X Y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (hΦ i hi).map_add X Y
  posSemidef E _ _ ρ hρ := by
    have h : extendEve (fun X => ∑ i ∈ s, Φ i X) ρ = ∑ i ∈ s, extendEve (Φ i) ρ := by
      ext q q'
      simp [extendEve, Matrix.sum_apply]
    rw [h]
    exact posSemidef_sum _ fun i hi => (hΦ i hi).posSemidef E ρ hρ

/-- Reindexing along any map is completely positive. -/
theorem isCPMap_submatrix [Finite Q] (f : Q → P) :
    IsCPMap (fun X : Matrix P P ℂ => X.submatrix f f) where
  map_add _ _ := rfl
  posSemidef E _ _ ρ hρ := by
    have := Fintype.ofFinite Q
    have h : extendEve (fun X : Matrix P P ℂ => X.submatrix f f) ρ =
        ρ.submatrix (Prod.map f id) (Prod.map f id) := rfl
    rw [h]
    exact hρ.submatrix _

/-- The partial trace is completely positive. -/
theorem isCPMap_partialTraceRight [Finite P] [Fintype R] :
    IsCPMap (partialTraceRight : Matrix (P × R) (P × R) ℂ → Matrix P P ℂ) where
  map_add X Y := by
    ext p p'
    simp [partialTraceRight_apply, Finset.sum_add_distrib]
  posSemidef E _ _ ρ hρ := by
    have := Fintype.ofFinite P
    have h : extendEve (partialTraceRight : Matrix (P × R) (P × R) ℂ → Matrix P P ℂ) ρ =
        partialTraceRight (ρ.submatrix (fun x : (P × E) × R => ((x.1.1, x.2), x.1.2))
          (fun x : (P × E) × R => ((x.1.1, x.2), x.1.2))) := rfl
    rw [h]
    exact (hρ.submatrix _).partialTraceRight

end Extension

/-! ### The BB84 processing is completely positive -/

section ProcessingCP

variable {G : Type} [Fintype G] [DecidableEq G]

theorem isCPMap_postTest (thr : ℕ) (ω : Roles G) :
    IsCPMap (postTest (G := G) thr ω) :=
  isCPMap_sum _ fun s _ => by
    have h := isCPMap_conj (syndromeProj (testOps ω) s)
    exact h

theorem isCPMap_keyState (thr : ℕ) (ω : Roles G) :
    IsCPMap (keyState (G := G) thr ω) :=
  (isCPMap_partialTraceRight.comp (isCPMap_submatrix _)).comp (isCPMap_postTest thr ω)

theorem isCPMap_hashingOutput {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (M : Fin r → Pauli ι) (Q : (Fin r → F2) → Symp ι F2) :
    IsCPMap (hashingOutput M Q) :=
  isCPMap_sum _ fun _ _ => (isCPMap_conj _).comp (isCPMap_conj _)

theorem isCPMap_keyPairs (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) :
    IsCPMap (keyPairs M RX RZ) :=
  (isCPMap_partialTraceRight.comp (isCPMap_submatrix _)).comp (isCPMap_submatrix _)

/-- **The whole BB84 processing of the pairs is a completely positive map**: test, CSS
distillation, decoding, discarding of the check pairs. -/
theorem isCPMap_finalKeyState (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) : IsCPMap (finalKeyState s t ω M RX RZ) :=
  ((isCPMap_keyPairs M RX RZ).comp (isCPMap_hashingOutput _ _)).comp (isCPMap_keyState s ω)

end ProcessingCP

/-! ### Security against every extension of the final key state -/

section Extensions

variable {κ E R : Type}

/-- Discarding `E × R` at once is discarding `R`, then `E`. -/
theorem partialTraceRight_prod [Fintype E] [Fintype R]
    (X : Matrix ((κ × κ) × (E × R)) ((κ × κ) × (E × R)) ℂ) :
    partialTraceRight X = partialTraceRight (partialTraceRight
      (X.submatrix (Equiv.prodAssoc (κ × κ) E R) (Equiv.prodAssoc (κ × κ) E R))) := by
  ext k k'
  simp [partialTraceRight_apply, Fintype.sum_prod_type]

/-- The key measurement commutes with discarding a part `R` of Eve's system. -/
theorem partialTraceRight_keyMeasurement [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq (E × R)]
    (X : Matrix ((κ × κ) × (E × R)) ((κ × κ) × (E × R)) ℂ) :
    partialTraceRight (((keyMeasurement κ (E × R)).map X).submatrix
        (Equiv.prodAssoc (κ × κ) E R) (Equiv.prodAssoc (κ × κ) E R)) =
      (keyMeasurement κ E).map (partialTraceRight
        (X.submatrix (Equiv.prodAssoc (κ × κ) E R) (Equiv.prodAssoc (κ × κ) E R))) := by
  ext p q
  simp only [partialTraceRight_apply, submatrix_apply, keyMeasurement_map_apply,
    Equiv.prodAssoc_apply]
  split_ifs <;> simp

/-- Discarding a part `R` of Eve's system from `ideal ⊗ |e⟩⟨e|`. -/
theorem partialTraceRight_idealKey_kronecker [Fintype κ] [DecidableEq κ] [Fintype R]
    (e : E × R → ℂ) :
    partialTraceRight ((idealKey κ ⊗ₖ vecMulVec e (star e)).submatrix
        (Equiv.prodAssoc (κ × κ) E R) (Equiv.prodAssoc (κ × κ) E R)) =
      idealKey κ ⊗ₖ partialTraceRight (vecMulVec e (star e)) := by
  ext p q
  simp [partialTraceRight_apply, kroneckerMap_apply, Finset.mul_sum]

theorem trace_idealKey [Fintype κ] [DecidableEq κ] [Nonempty κ] : (idealKey κ).trace = 1 := by
  simp only [idealKey, trace_diagonal]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem posSemidef_idealKey [Fintype κ] [DecidableEq κ] : (idealKey κ).PosSemidef := by
  refine PosSemidef.diagonal fun ab => ?_
  split_ifs
  · rw [show ((Fintype.card κ : ℂ))⁻¹ = (((Fintype.card κ : ℝ))⁻¹ : ℝ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  · exact le_rfl

/-- The trace of a positive semidefinite matrix is real. -/
theorem trace_eq_re_of_posSemidef {n : Type} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : A.trace = (A.trace.re : ℂ) := by
  have h := (Complex.nonneg_iff.1 hA.trace_nonneg).2
  exact Complex.ext rfl (by simp [← h])

/-- **A unit-trace extension of the key pairs is the reduced state of a pure state of the key
pairs and the system `E × ((κ × κ) × E)`.** -/
theorem exists_unit_purification_extension [Fintype κ] [Fintype E]
    {ξ : Matrix ((κ × κ) × E) ((κ × κ) × E) ℂ}
    (hξ : ξ.PosSemidef) (htr : ξ.trace = 1) :
    ∃ Ψ : (κ × κ) × (E × ((κ × κ) × E)) → ℂ, star Ψ ⬝ᵥ Ψ = 1 ∧
      partialTraceRight ((vecMulVec Ψ (star Ψ)).submatrix
        (Equiv.prodAssoc (κ × κ) E ((κ × κ) × E))
        (Equiv.prodAssoc (κ × κ) E ((κ × κ) × E))) = ξ := by
  obtain ⟨ψ, hψ⟩ := exists_purification hξ
  set J := Equiv.prodAssoc (κ × κ) E ((κ × κ) × E)
  refine ⟨fun x => ψ (J.symm x), ?_, ?_⟩
  · rw [← htr, ← hψ, trace_partialTraceRight]
    simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag, vecMulVec_apply]
    rw [← J.symm.sum_comp]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · rw [← hψ]
    ext a b
    simp [J, partialTraceRight_apply, vecMulVec_apply]

/-- A unit vector spans a state of trace one. -/
theorem trace_vecMulVec_star_of_unit {n : Type} [Fintype n] {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (vecMulVec v (star v)).trace = 1 := by
  rw [← hv]
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem partialTraceRight_smul {α β : Type} [Fintype β] (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    partialTraceRight (c • X) = c • partialTraceRight X := by
  ext a a'
  simp [partialTraceRight_apply, Finset.mul_sum]

/-- **Purifying an extension.** If `ξ ≥ 0` on the key pairs and `E` has trace `p`, there is a
unit vector `Ψ` of the key pairs and `E × ((κ × κ) × E)` with `p tr_{E R} |Ψ⟩⟨Ψ| = tr_E ξ`, and, if
`p ≠ 0`, with `tr_R |Ψ⟩⟨Ψ| = ξ / p`. -/
theorem exists_purification_of_extension [Fintype κ] [Nonempty κ] [Fintype E] [Nonempty E]
    {ξ : Matrix ((κ × κ) × E) ((κ × κ) × E) ℂ} (hξ : ξ.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p)
    (htr : ξ.trace = p) :
    ∃ Ψ : (κ × κ) × (E × ((κ × κ) × E)) → ℂ, star Ψ ⬝ᵥ Ψ = 1 ∧
      (p : ℂ) • partialTraceRight (vecMulVec Ψ (star Ψ)) = partialTraceRight ξ ∧
      (p ≠ 0 → partialTraceRight ((vecMulVec Ψ (star Ψ)).submatrix
        (Equiv.prodAssoc (κ × κ) E ((κ × κ) × E))
        (Equiv.prodAssoc (κ × κ) E ((κ × κ) × E))) = ((p⁻¹ : ℝ) : ℂ) • ξ) := by
  classical
  by_cases hp : p = 0
  · refine ⟨Pi.single (Classical.arbitrary _) 1, ?_, ?_, fun h => absurd hp h⟩
    · simp [dotProduct, Pi.single_apply]
    · have h0 : ξ = 0 := hξ.trace_eq_zero_iff.1 (by rw [htr, hp, Complex.ofReal_zero])
      rw [hp, Complex.ofReal_zero, zero_smul, h0]
      ext a b
      simp [partialTraceRight_apply]
  · have hξ' : (((p⁻¹ : ℝ) : ℂ) • ξ).PosSemidef :=
      hξ.smul (Complex.zero_le_real.2 (inv_nonneg.2 hp0))
    have htr' : (((p⁻¹ : ℝ) : ℂ) • ξ).trace = 1 := by
      rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp,
        Complex.ofReal_one]
    obtain ⟨Ψ, hΨ, hΨξ⟩ := exists_unit_purification_extension hξ' htr'
    refine ⟨Ψ, hΨ, ?_, fun _ => hΨξ⟩
    rw [partialTraceRight_prod, hΨξ, partialTraceRight_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hp, Complex.ofReal_one, one_smul]

/-- **Discarding part of Eve's system.** For unit vectors `Ψ` (the keys and `E × R`) and `e`
(of `E × R`), the distance of the measured keys from an ideal key does not increase when `R` is
discarded from both states. -/
theorem traceDistance_keyMeasurement_partialTrace_le [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq (E × R)]
    {Ψ : (κ × κ) × (E × R) → ℂ} (hΨ : star Ψ ⬝ᵥ Ψ = 1) {e : E × R → ℂ}
    (he : star e ⬝ᵥ e = 1) :
    traceDistance ((keyMeasurement κ E).map (partialTraceRight ((vecMulVec Ψ (star Ψ)).submatrix
        (Equiv.prodAssoc (κ × κ) E R) (Equiv.prodAssoc (κ × κ) E R))))
        (idealKey κ ⊗ₖ partialTraceRight (vecMulVec e (star e))) ≤
      traceDistance ((keyMeasurement κ (E × R)).map (vecMulVec Ψ (star Ψ)))
        (idealKey κ ⊗ₖ vecMulVec e (star e)) := by
  classical
  set J := Equiv.prodAssoc (κ × κ) E R
  rw [← partialTraceRight_keyMeasurement, ← partialTraceRight_idealKey_kronecker]
  have hX : ((keyMeasurement κ (E × R)).map (vecMulVec Ψ (star Ψ))).IsHermitian :=
    KrausFamily.isHermitian_map _ (posSemidef_vecMulVec_self_star _).isHermitian
  have hY : (idealKey κ ⊗ₖ vecMulVec e (star e)).IsHermitian :=
    (posSemidef_idealKey.kronecker (posSemidef_vecMulVec_self_star _)).isHermitian
  have htrXY : ((keyMeasurement κ (E × R)).map (vecMulVec Ψ (star Ψ))).trace =
      (idealKey κ ⊗ₖ vecMulVec e (star e)).trace := by
    rw [KrausFamily.trace_map isTP_keyMeasurement, trace_vecMulVec_star_of_unit hΨ,
      trace_kronecker, trace_idealKey, trace_vecMulVec_star_of_unit he, mul_one]
  refine le_trans (traceDistance_partialTraceRight_le (hX.submatrix J) (hY.submatrix J)
    (by rw [trace_submatrix_equiv, trace_submatrix_equiv, htrXY])) (le_of_eq ?_)
  exact traceDistance_submatrix_equiv J hX hY

end Extensions

section KeyDistanceExtension

variable {G : Type} [Fintype G] [DecidableEq G]

open Classical in
/-- **BB84 is secure against every extension of the final key state** (Shor-Preskill 2000, with
Eve holding any system). Let `ρ` be any state of the `3 N` transmitted pairs and, for the roles
`ω` and the random CSS code `M`, let `ξ ω M` be **any** positive operator on the key pairs and a
system `E` whose marginal on the key pairs is the final key state `BB84.finalKeyState` (for
instance Eve's real system together with any public information: `BB84.extendEve`). Let
`p_ω = tr (keyState s ω ρ)` be the probability that the test passes. Then there are states
`τ ω M` of `E` such that, after Alice and Bob measure their keys, the trace distance between the
normalized joint state of the keys and `E` and an ideal key **independent** of `E` in the state
`τ ω M`, weighted by `p_ω` and averaged over the roles and the codes, is at most
`√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))`.

The proof purifies `ξ ω M / p_ω` by a system `R`, applies `BB84.bb84_keyDistance` to the
purification held by Eve as `E × R`, and discards `R`: the key measurement commutes with the
partial trace over `R`, which contracts the trace distance. -/
theorem bb84_keyDistance_of_extension
    {ρ : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {s t : ℕ} (hst : s ≤ t)
    (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (ξ : Roles G → (Matrix G G F2)ˣ →
      Matrix (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × E)
        (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × E) ℂ)
    (hξ : ∀ ω M, (ξ ω M).PosSemidef)
    (hext : ∀ ω M, partialTraceRight (ξ ω M) = finalKeyState s t ω M RX RZ ρ) :
    ∃ τ : Roles G → (Matrix G G F2)ˣ → Matrix E E ℂ,
      (∀ ω M, (τ ω M).PosSemidef ∧ (τ ω M).trace = 1) ∧
      ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, (keyState s ω ρ).trace.re *
          traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
              (((((keyState s ω ρ).trace.re)⁻¹ : ℝ) : ℂ) • ξ ω M))
            (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ω M) ≤
        √(2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
          hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)) := by
  set p : Roles G → ℝ := fun ω => (keyState s ω ρ).trace.re with hp_def
  have hpos : ∀ ω, (keyState s ω ρ).PosSemidef := fun ω => posSemidef_keyState s ω hρ
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => (Complex.nonneg_iff.1 (hpos ω).trace_nonneg).1
  have htrξ : ∀ ω M, (ξ ω M).trace = (p ω : ℂ) := by
    intro ω M
    rw [← trace_partialTraceRight, hext, finalKeyState, trace_keyPairs, trace_hashingOutput]
    exact trace_eq_re_of_posSemidef (hpos ω)
  choose Ψ hΨ hΨpur hΨrel using fun ω M =>
    exists_purification_of_extension (hξ ω M) (hp0 ω) (htrξ ω M)
  simp only [hext] at hΨpur
  obtain ⟨e, he, hbound⟩ := bb84_keyDistance hρ htr hst hN RX RZ h _ Ψ hΨ hΨpur
  refine ⟨fun ω M => partialTraceRight (vecMulVec (e ω M) (star (e ω M))), fun ω M =>
    ⟨(posSemidef_vecMulVec_self_star _).partialTraceRight, by
      rw [trace_partialTraceRight, trace_vecMulVec_star_of_unit (he ω M)]⟩, ?_⟩
  have hterm : ∀ ω M, p ω * traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
      ((((p ω)⁻¹ : ℝ) : ℂ) • ξ ω M))
      (idealKey (KeySite RX RZ → F2) ⊗ₖ partialTraceRight (vecMulVec (e ω M) (star (e ω M)))) ≤
      p ω * traceDistance ((keyMeasurement (KeySite RX RZ → F2) _).map
        (vecMulVec (Ψ ω M) (star (Ψ ω M))))
        (idealKey (KeySite RX RZ → F2) ⊗ₖ vecMulVec (e ω M) (star (e ω M))) := by
    intro ω M
    by_cases hp : p ω = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_left ?_ (hp0 ω)
    rw [← hΨrel ω M hp]
    exact traceDistance_keyMeasurement_partialTrace_le (hΨ ω M) (he ω M)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
    Finset.sum_le_sum fun M _ => hterm ω M) (by positivity)) ?_
  exact hbound

open Classical in
/-- **Entanglement-based BB84 is secure against Eve's real system.** Let `ρ` be any state of the
`3 N` transmitted pairs **and Eve's system `E`**. Alice and Bob run the protocol of
`BB84.finalKeyState` while Eve keeps `E` (`BB84.extendEve`). Then the bound of
`BB84.bb84_keyDistance` holds for the actual joint state of the measured keys and Eve's system,
with `p_ω` the passing probability of the reduced state of the pairs. -/
theorem bb84_keyDistance_eve {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ρ : Matrix (((G × Fin 3 → F2) × (G × Fin 3 → F2)) × E)
      (((G × Fin 3 → F2) × (G × Fin 3 → F2)) × E) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {s t : ℕ} (hst : s ≤ t)
    (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ) :
    ∃ τ : Roles G → (Matrix G G F2)ˣ → Matrix E E ℂ,
      (∀ ω M, (τ ω M).PosSemidef ∧ (τ ω M).trace = 1) ∧
      ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, (keyState s ω (partialTraceRight ρ)).trace.re *
          traceDistance ((keyMeasurement (KeySite RX RZ → F2) E).map
              (((((keyState s ω (partialTraceRight ρ)).trace.re)⁻¹ : ℝ) : ℂ) •
                extendEve (finalKeyState s t ω M RX RZ) ρ))
            (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ω M) ≤
        √(2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
          hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)) :=
  bb84_keyDistance_of_extension hρ.partialTraceRight (by rw [trace_partialTraceRight, htr]) hst
    hN RX RZ h (fun ω M => extendEve (finalKeyState s t ω M RX RZ) ρ)
    (fun ω M => (isCPMap_finalKeyState s t ω M RX RZ).posSemidef E ρ hρ)
    (fun ω M => (isCPMap_finalKeyState s t ω M RX RZ).partialTraceRight_extendEve ρ)

end KeyDistanceExtension

/-! ### The test by local measurements -/

section LocalTest

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A BB84 state vanishes off its bits at the computational-basis positions. -/
theorem bbState_eq_zero_of_ne {β : ι → Bool} {u w : ι → F2} {i : ι} (hβ : β i = false)
    (h : w i ≠ u i) : bbState β u w = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [siteAmp, hβ, Ne.symm h])

theorem siteAmp_true_add_one (u v : F2) :
    siteAmp true u (v + 1) = (-1) ^ u.val * siteAmp true u v := by
  simp only [siteAmp, ↓reduceIte, mul_add, mul_one, F2.neg_one_pow_val_add]
  ring

/-- Flipping the bit `i` of the argument of a BB84 state with a Hadamard basis at `i` multiplies
it by `(-1)^{u_i}`: the BB84 states of the Hadamard basis are the eigenvectors of `X`. -/
theorem bbState_add_single {β : ι → Bool} {u : ι → F2} (t : ι → F2) {i : ι} (hβ : β i = true) :
    bbState β u (t + Pi.single i 1) = (-1) ^ (u i).val * bbState β u t := by
  unfold bbState
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, siteAmp (β j) (u j) ((t + Pi.single i 1 : ι → F2) j) =
      ∏ j ∈ univ.erase i, siteAmp (β j) (u j) (t j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [hrest, ← mul_assoc, Pi.add_apply, Pi.single_eq_same, hβ, siteAmp_true_add_one]

/-- The matrix of the Hermitian Pauli `Z_i`. -/
theorem toMatrix_herm_z_apply (i : ι) (t s : ι → F2) :
    Pauli.toMatrix (Pauli.herm (Symp.mk 0 (Pi.single i 1))) t s =
      if t = s then (-1) ^ (s i).val else 0 := by
  have h0 : Pauli.numY (Symp.mk (0 : ι → F2) (Pi.single i 1)) = 0 := by
    simp [Pauli.numY]
  rw [Pauli.toMatrix_apply]
  simp [h0, single_dotProduct]

/-- The matrix of the Hermitian Pauli `X_i`. -/
theorem toMatrix_herm_x_apply (i : ι) (t s : ι → F2) :
    Pauli.toMatrix (Pauli.herm (Symp.mk (Pi.single i 1) 0)) t s =
      if t = s + Pi.single i 1 then 1 else 0 := by
  have h0 : Pauli.numY (Symp.mk (Pi.single i 1) (0 : ι → F2)) = 0 := by
    simp [Pauli.numY]
  rw [Pauli.toMatrix_apply]
  simp [h0]

omit [Fintype ι] in
theorem add_single_eq_iff {t s : ι → F2} (i : ι) :
    t = s + Pi.single i 1 ↔ s = t + Pi.single i 1 := by
  constructor <;> rintro rfl <;> exact (F2.module_add_add_cancel _ _).symm

/-- `Z_i` (and its transpose) on a BB84 state with a computational basis at `i`. -/
theorem toMatrix_herm_z_mulVec_bbState {β : ι → Bool} {i : ι} (hβ : β i = false) (u : ι → F2) :
    Pauli.toMatrix (Pauli.herm (Symp.mk 0 (Pi.single i 1))) *ᵥ bbState β u =
        (-1 : ℂ) ^ (u i).val • bbState β u ∧
      (Pauli.toMatrix (Pauli.herm (Symp.mk 0 (Pi.single i 1))))ᵀ *ᵥ bbState β u =
        (-1 : ℂ) ^ (u i).val • bbState β u := by
  have key : ∀ t, (-1 : ℂ) ^ (t i).val * bbState β u t = (-1) ^ (u i).val * bbState β u t := by
    intro t
    by_cases h : t i = u i
    · rw [h]
    · rw [bbState_eq_zero_of_ne hβ h, mul_zero, mul_zero]
  constructor <;> funext t <;>
    simp [mulVec, dotProduct, transpose_apply, toMatrix_herm_z_apply, key]

/-- `X_i` (and its transpose) on a BB84 state with a Hadamard basis at `i`. -/
theorem toMatrix_herm_x_mulVec_bbState {β : ι → Bool} {i : ι} (hβ : β i = true) (u : ι → F2) :
    Pauli.toMatrix (Pauli.herm (Symp.mk (Pi.single i 1) 0)) *ᵥ bbState β u =
        (-1 : ℂ) ^ (u i).val • bbState β u ∧
      (Pauli.toMatrix (Pauli.herm (Symp.mk (Pi.single i 1) 0)))ᵀ *ᵥ bbState β u =
        (-1 : ℂ) ^ (u i).val • bbState β u := by
  constructor <;> funext t
  · simp only [mulVec, dotProduct, toMatrix_herm_x_apply, add_single_eq_iff i, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    exact bbState_add_single t hβ
  · simp only [mulVec, dotProduct, transpose_apply, toMatrix_herm_x_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    exact bbState_add_single t hβ

/-- A Kronecker product acts factorwise on a product vector. -/
theorem kronecker_mulVec_prodVec {P Q : Type} [Fintype P] [Fintype Q] (A : Matrix P P ℂ)
    (B : Matrix Q Q ℂ) (x : P → ℂ) (y : Q → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec x y = tensorVec (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨p, q⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, tensorVec, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A bilateral measurement on a common eigenvector. -/
theorem bitProj_mulVec_of_eigen {u : Symp ι F2} {Φ : (ι → F2) × (ι → F2) → ℂ} {c : F2}
    (h : (Pauli.hermBasis ι).bilateralOp u *ᵥ Φ = (-1 : ℂ) ^ c.val • Φ) (b : F2) :
    bitProj u b *ᵥ Φ = if c = b then Φ else 0 := by
  rw [bitProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, h]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> ext i <;> simp [h1] <;> ring

/-- **A common eigenvector of the bilateral checks** is an eigenvector of the syndrome
projectors: `Π_s Φ = [c = s] Φ` when the check `j` has eigenvalue `(-1)^{c_j}`. -/
theorem syndromeProj_mulVec_of_eigen {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2)
    {Φ : (ι → F2) × (ι → F2) → ℂ} {c : Fin r → F2}
    (h : ∀ j, (Pauli.hermBasis ι).bilateralOp (M j).toSymp *ᵥ Φ = (-1 : ℂ) ^ (c j).val • Φ) :
    syndromeProj M s *ᵥ Φ = if c = s then Φ else 0 := by
  induction r with
  | zero =>
    have : c = s := funext fun j => j.elim0
    simp [syndromeProj, this]
  | succ r ih =>
    rw [syndromeProj, List.ofFn_succ, List.prod_cons, ← mulVec_mulVec]
    have h' := ih (fun j : Fin r => M j.succ) (fun j : Fin r => s j.succ)
      (c := fun j => c j.succ) fun j => h j.succ
    rw [syndromeProj] at h'
    rw [h']
    have hiff : c = s ↔ c 0 = s 0 ∧ (fun j : Fin r => c j.succ) = fun j => s j.succ := by
      simp only [funext_iff, Fin.forall_fin_succ]
    by_cases hA : (fun j : Fin r => c j.succ) = fun j => s j.succ
    · rw [ite_eq_left hA, bitProj_mulVec_of_eigen (h 0)]
      by_cases h0 : c 0 = s 0
      · rw [ite_eq_left h0, ite_eq_left (hiff.2 ⟨h0, hA⟩)]
      · rw [ite_eq_right h0, ite_eq_right fun h => h0 (hiff.1 h).1]
    · rw [ite_eq_right hA, mulVec_zero, ite_eq_right fun h => hA (hiff.1 h).2]

/-- **The trace in a real orthonormal basis.** -/
theorem trace_eq_sum_of_complete {n C : Type} [Fintype n] [DecidableEq n] [Fintype C]
    (v : C → n → ℂ)
    (hv : ∀ w w', ∑ c, v c w * star (v c w') = if w = w' then 1 else 0)
    (Y : Matrix n n ℂ) : Y.trace = ∑ c, star (v c) ⬝ᵥ (Y *ᵥ v c) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  have : ∀ w', ∑ c, star (v c w) * (Y w w' * v c w') = if w' = w then Y w w' else 0 := by
    intro w'
    have := hv w' w
    calc ∑ c, star (v c w) * (Y w w' * v c w') = Y w w' * ∑ c, v c w' * star (v c w) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [this]; split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `⟨w| A Y B |w⟩ = ⟨Aᴴ w| Y |B w⟩`. -/
theorem star_dotProduct_mul_mul_mulVec {n : Type} [Fintype n] (A Y B : Matrix n n ℂ)
    (w : n → ℂ) : star w ⬝ᵥ ((A * Y * B) *ᵥ w) = star (Aᴴ *ᵥ w) ⬝ᵥ (Y *ᵥ (B *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

end LocalTest

/-! ### The local test equals the bilateral test -/

section LocalBB84Test

variable {G : Type}

/-- **The BB84 bases of the roles `ω`**: the Hadamard basis exactly at the phase-error test
positions `(g, ω g 2)`, the computational basis at the key positions and at the bit-error test
positions. -/
def testBases (ω : Roles G) : G × Fin 3 → Bool := fun i => decide (i.2 = ω i.1 2)

theorem testBases_key (ω : Roles G) (g : G) : testBases ω (g, ω g 0) = false := by
  simp [testBases, (ω g).injective.ne (by decide : (0 : Fin 3) ≠ 2)]

theorem testBases_bit (ω : Roles G) (g : G) : testBases ω (g, ω g 1) = false := by
  simp [testBases, (ω g).injective.ne (by decide : (1 : Fin 3) ≠ 2)]

theorem testBases_phase (ω : Roles G) (g : G) : testBases ω (g, ω g 2) = true := by
  simp [testBases]

variable [Fintype G]

/-- The key part of a raw string: its bits at the key positions `(g, ω g 0)`. -/
def keyPart (ω : Roles G) (a : G × Fin 3 → F2) : G → F2 := fun g => a (g, ω g 0)

/-- **The local test** of prepare-and-measure BB84: Alice's bits `a` and Bob's outcomes `b`
(both in the bases `BB84.testBases ω`) differ at most `thr` times on the bit-error test
positions and at most `thr` times on the phase-error test positions. -/
def LocalPasses (thr : ℕ) (ω : Roles G) (a b : G × Fin 3 → F2) : Prop :=
  #{g | a (g, ω g 1) ≠ b (g, ω g 1)} ≤ thr ∧ #{g | a (g, ω g 2) ≠ b (g, ω g 2)} ≤ thr

instance (thr : ℕ) (ω : Roles G) (a b : G × Fin 3 → F2) : Decidable (LocalPasses thr ω a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [DecidableEq G]

/-- The product BB84 state `|a_β⟩ ⊗ |b_β⟩` of the pairs, `β = BB84.testBases ω`. -/
noncomputable def bbPair (ω : Roles G) (a b : G × Fin 3 → F2) :
    (G × Fin 3 → F2) × (G × Fin 3 → F2) → ℂ :=
  tensorVec (bbState (testBases ω) a) (bbState (testBases ω) b)

omit [DecidableEq G] in
theorem star_bbPair (ω : Roles G) (a b : G × Fin 3 → F2) : star (bbPair ω a b) = bbPair ω a b := by
  funext w
  have h1 := congrFun (star_bbState (testBases ω) a) w.1
  have h2 := congrFun (star_bbState (testBases ω) b) w.2
  simp only [Pi.star_apply] at h1 h2
  simp only [bbPair, tensorVec, Pi.star_apply, star_mul', h1, h2]

/-- The product BB84 states are complete. -/
theorem sum_bbPair_mul_star (ω : Roles G) (w w' : (G × Fin 3 → F2) × (G × Fin 3 → F2)) :
    ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2), bbPair ω c.1 c.2 w * star (bbPair ω c.1 c.2 w') =
      if w = w' then 1 else 0 := by
  have h : ∀ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
      star (bbPair ω c.1 c.2 w') = bbPair ω c.1 c.2 w' := fun c => by
    rw [← Pi.star_apply, star_bbPair]
  simp only [h]
  simp only [bbPair, tensorVec, Fintype.sum_prod_type]
  have h2 : ∀ a : G × Fin 3 → F2, ∑ b : G × Fin 3 → F2,
      bbState (testBases ω) a w.1 * bbState (testBases ω) b w.2 *
        (bbState (testBases ω) a w'.1 * bbState (testBases ω) b w'.2) =
      bbState (testBases ω) a w.1 * bbState (testBases ω) a w'.1 *
        ∑ b : G × Fin 3 → F2, bbState (testBases ω) b w.2 * bbState (testBases ω) b w'.2 := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [h2, sum_mul_bbState, ← Finset.sum_mul, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The outcomes of the local measurements compared at the test positions. -/
def localOutcome (ω : Roles G) (a b : G × Fin 3 → F2) : G ⊕ G → F2
  | Sum.inl g => a (g, ω g 1) + b (g, ω g 1)
  | Sum.inr g => a (g, ω g 2) + b (g, ω g 2)

/-- **The product BB84 states are eigenvectors of the bilateral test operators**: `Z ⊗ Z` at the
bit-error test position and `X ⊗ X` at the phase-error test position, with eigenvalue the sign of
the sum of Alice's and Bob's local outcomes. -/
theorem bilateralOp_testOps_mulVec_bbPair (ω : Roles G) (a b : G × Fin 3 → F2)
    (j : Fin (Fintype.card (G ⊕ G))) :
    (Pauli.hermBasis (G × Fin 3)).bilateralOp (testOps ω j).toSymp *ᵥ bbPair ω a b =
      (-1 : ℂ) ^ (localOutcome ω a b ((Fintype.equivFin (G ⊕ G)).symm j)).val • bbPair ω a b := by
  rw [testOps, GenPauli.toSymp_ofSymp, HermitianErrorBasis.bilateralOp, Pauli.hermBasis_op,
    bbPair, kronecker_mulVec_prodVec]
  generalize (Fintype.equivFin (G ⊕ G)).symm j = u
  rcases u with g | g
  · simp only [testVec, localOutcome]
    rw [(toMatrix_herm_z_mulVec_bbState (testBases_bit ω g) a).2,
      (toMatrix_herm_z_mulVec_bbState (testBases_bit ω g) b).1]
    funext w
    simp only [tensorVec, Pi.smul_apply, smul_eq_mul, F2.neg_one_pow_val_add]
    ring
  · simp only [testVec, localOutcome]
    rw [(toMatrix_herm_x_mulVec_bbState (testBases_phase ω g) a).2,
      (toMatrix_herm_x_mulVec_bbState (testBases_phase ω g) b).1]
    funext w
    simp only [tensorVec, Pi.smul_apply, smul_eq_mul, F2.neg_one_pow_val_add]
    ring

theorem syndromeProj_testOps_mulVec_bbPair (ω : Roles G) (a b : G × Fin 3 → F2)
    (s : Fin (Fintype.card (G ⊕ G)) → F2) :
    syndromeProj (testOps ω) s *ᵥ bbPair ω a b =
      if (fun j => localOutcome ω a b ((Fintype.equivFin (G ⊕ G)).symm j)) = s then
        bbPair ω a b else 0 :=
  syndromeProj_mulVec_of_eigen _ s fun j => bilateralOp_testOps_mulVec_bbPair ω a b j

theorem F2_add_ne_zero_iff (x y : F2) : x + y ≠ 0 ↔ x ≠ y := by
  revert x y
  decide

omit [DecidableEq G] in
theorem testOK_localOutcome_iff (thr : ℕ) (ω : Roles G) (a b : G × Fin 3 → F2) :
    TestOK G thr (fun j => localOutcome ω a b ((Fintype.equivFin (G ⊕ G)).symm j)) ↔
      LocalPasses thr ω a b := by
  simp only [TestOK, Equiv.symm_apply_apply, localOutcome, F2_add_ne_zero_iff, LocalPasses]

/-- The projector onto the key strings `x` of Alice and Bob. -/
noncomputable def keyDiag (ω : Roles G) (x : (G → F2) × (G → F2)) :
    Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ :=
  diagonal fun w => if (keyPart ω w.1, keyPart ω w.2) = x then 1 else 0

omit [DecidableEq G] in
theorem conjTranspose_keyDiag (ω : Roles G) (x : (G → F2) × (G → F2)) :
    (keyDiag ω x)ᴴ = keyDiag ω x := by
  rw [keyDiag, diagonal_conjTranspose]
  congr 1
  funext w
  simp only [Pi.star_apply, apply_ite star, star_one, star_zero]

theorem keyDiag_mulVec_bbPair (ω : Roles G) (x : (G → F2) × (G → F2)) (a b : G × Fin 3 → F2) :
    keyDiag ω x *ᵥ bbPair ω a b =
      if (keyPart ω a, keyPart ω b) = x then bbPair ω a b else 0 := by
  funext w
  rw [keyDiag, mulVec_diagonal]
  have hsupp : bbPair ω a b w ≠ 0 → keyPart ω w.1 = keyPart ω a ∧ keyPart ω w.2 = keyPart ω b := by
    intro hw
    constructor <;> funext g <;> by_contra hne <;> apply hw <;> simp only [bbPair, tensorVec]
    · rw [bbState_eq_zero_of_ne (testBases_key ω g) hne, zero_mul]
    · rw [bbState_eq_zero_of_ne (testBases_key ω g) hne, mul_zero]
  by_cases hw : bbPair ω a b w = 0
  · rw [hw, mul_zero]
    split_ifs <;> simp [hw]
  obtain ⟨h1, h2⟩ := hsupp hw
  rw [h1, h2]
  split_ifs <;> simp

/-- **The test by local measurements has the statistics of the bilateral test.** For every
operator `Y` of the `3 N` pairs (for instance every block `⟨e| ρ |e'⟩` of a state of the pairs
and Eve's system), the diagonal entry of the post-test key state `BB84.keyState thr ω Y` at the
key strings `x` (the bilateral `Z ⊗ Z` and `X ⊗ X` test of `BB84.postTest`, the test pairs
discarded) is the weight of `Y` on the product BB84 states `|a_β⟩ ⊗ |b_β⟩` whose local outcomes
`a`, `b` pass the local test (`BB84.LocalPasses`: Alice and Bob measure the test positions in the
announced bases and compare) and whose key parts are `x`. -/
theorem keyState_apply_self_eq_local (thr : ℕ) (ω : Roles G)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (x : (G → F2) × (G → F2)) :
    keyState thr ω Y x x = ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
      if LocalPasses thr ω c.1 c.2 ∧ (keyPart ω c.1, keyPart ω c.2) = x then
        star (bbPair ω c.1 c.2) ⬝ᵥ (Y *ᵥ bbPair ω c.1 c.2) else 0 := by
  set σ := splitPair (roleSplit ω)
  have hσ : ∀ w, (σ w).1 = (keyPart ω w.1, keyPart ω w.2) := fun w => rfl
  have hre : ∀ f : (G × Fin 3 → F2) × (G × Fin 3 → F2) → ℂ,
      ∑ w, (if (σ w).1 = x then f w else 0) = ∑ k, f (σ.symm (x, k)) := by
    intro f
    rw [← σ.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine (Fintype.sum_prod_type'
      (fun z1 z2 => if z1 = x then f (σ.symm (z1, z2)) else 0)).trans ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h1 : keyState thr ω Y x x = ∑ w, if (σ w).1 = x then postTest thr ω Y w w else 0 := by
    rw [hre]
    rfl
  have h2 : keyState thr ω Y x x = (keyDiag ω x * postTest thr ω Y).trace := by
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, keyDiag, diagonal_mul, ite_mul, one_mul, zero_mul, hσ]
  have hc := sum_bbPair_mul_star ω
  have htr := trace_eq_sum_of_complete
    (fun c : (G × Fin 3 → F2) × (G × Fin 3 → F2) => bbPair ω c.1 c.2) hc
    (keyDiag ω x * postTest thr ω Y)
  rw [h2, htr]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [postTest, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ s, star (bbPair ω c.1 c.2) ⬝ᵥ ((keyDiag ω x *
      (syndromeProj (testOps ω) s * Y * (syndromeProj (testOps ω) s)ᴴ)) *ᵥ bbPair ω c.1 c.2) =
      if s = (fun j => localOutcome ω c.1 c.2 ((Fintype.equivFin (G ⊕ G)).symm j)) then
        (if (keyPart ω c.1, keyPart ω c.2) = x then
          star (bbPair ω c.1 c.2) ⬝ᵥ (Y *ᵥ bbPair ω c.1 c.2) else 0) else 0 := by
    intro s
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, star_dotProduct_mul_mul_mulVec,
      conjTranspose_mul, conjTranspose_keyDiag, conjTranspose_syndromeProj, ← mulVec_mulVec,
      keyDiag_mulVec_bbPair]
    by_cases hk : (keyPart ω c.1, keyPart ω c.2) = x
    · by_cases hs : s = fun j => localOutcome ω c.1 c.2 ((Fintype.equivFin (G ⊕ G)).symm j)
      · subst hs
        simp [hk, syndromeProj_testOps_mulVec_bbPair]
      · simp [hk, hs, syndromeProj_testOps_mulVec_bbPair, Ne.symm hs]
    · simp [hk]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    testOK_localOutcome_iff, ite_and]

end LocalBB84Test

/-! ### Prepare-and-measure BB84 -/

section PrepareMeasure

/-- Eve's attack on Bob's half is a channel when the attack is. -/
theorem isTP_onSecond {A B C : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    [Fintype C] {K : KrausFamily B C} (hK : K.IsTP) : (onSecond (A := A) K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one] at hK ⊢
  have h : (onSecond (A := A) K).effect = (1 : Matrix A A ℂ) ⊗ₖ K.effect := by
    simp only [KrausFamily.effect, onSecond, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
    ext p q
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    rfl
  rw [h, hK, one_kronecker_one]

/-- The entries of Alice's measurement in the BB84 bases on her outcome `u`:
`⟨u, c| A(X) |u, c'⟩ = ⟨u_β, c| X |u_β, c'⟩`. -/
theorem aliceMeasure_map_apply_self {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q]
    [DecidableEq Q] (β : ι → Bool) (X : Matrix ((ι → F2) × Q) ((ι → F2) × Q) ℂ)
    (u : ι → F2) (c c' : Q) :
    (aliceMeasure β Q).map X (u, c) (u, c') =
      ∑ w, ∑ w', bbState β u w * X (w, c) (w', c') * bbState β u w' := by
  have hs : ∀ w, star (bbState β u w) = bbState β u w := fun w => by
    rw [← Pi.star_apply, star_bbState]
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change ∑ a : ι → F2, ((vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix Q Q ℂ)) * X *
    (vecMulVec (Pi.single a 1) (bbState β a) ⊗ₖ (1 : Matrix Q Q ℂ))ᴴ) (u, c) (u, c') = _
  rw [Finset.sum_eq_single u]
  · simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, vecMulVec_apply,
      Pi.single_eq_same, one_mul, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero, hs, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro a _ ha
    simp [Matrix.mul_apply, kroneckerMap_apply, vecMulVec_apply, Ne.symm ha]
  · simp

variable {G : Type} [Fintype G] [DecidableEq G] {E : Type}

/-- **Bob's outcome `φ` and Eve's conditional state**: the operator `⟨φ| X |φ⟩` on Eve's system
`E` of an operator `X` of Bob's qubits and `E`. -/
noncomputable def bobBlock {B : Type} [Fintype B] (X : Matrix (B × E) (B × E) ℂ) (φ : B → ℂ) :
    Matrix E E ℂ :=
  fun e e' => ∑ v, ∑ v', star (φ v) * X (v, e) (v', e') * φ v'

/-- **The classical key extraction** of prepare-and-measure BB84 from Alice's raw key `a` and
Bob's raw key `b`: Bob corrects `b` with Alice's syndrome (`BB84.bobCorrect`), and both hash
(`BB84.keyBits`). -/
noncomputable def classicalKeys (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (t : ℕ) (a b : G → F2) :
    (KeySite RX RZ → F2) × (KeySite RX RZ → F2) :=
  (keyBits M RX RZ a, keyBits M RX RZ (bobCorrect M RZ t a b))

/-- **The joint state of the keys and Eve's system in prepare-and-measure BB84** (unnormalized,
on the event that the test passes). Alice draws a uniformly random string `a` of `3 N` bits and
sends the BB84 state `|a_β⟩` in the bases `β = BB84.testBases ω`; Eve applies her attack `Att`,
which outputs Bob's qubits and her system `E`; Bob measures in the bases `β` with outcome `b`, the
operator `⟨b_β| Att(|a_β⟩⟨a_β|) |b_β⟩` being Eve's conditional state; the test compares `a` and
`b` at the test positions (`BB84.LocalPasses`); the keys are `BB84.classicalKeys` of the key
parts. -/
noncomputable def pmKeyState (thr t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    Matrix (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × E)
      (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × E) ℂ :=
  fun q q' => if q.1 = q'.1 then
    ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
      if LocalPasses thr ω c.1 c.2 ∧
          classicalKeys M RX RZ t (keyPart ω c.1) (keyPart ω c.2) = q.1 then
        (Fintype.card (G × Fin 3 → F2) : ℂ)⁻¹ *
          bobBlock (Att.map (vecMulVec (bbState (testBases ω) c.1)
            (star (bbState (testBases ω) c.1)))) (bbState (testBases ω) c.2) q.2 q'.2
      else 0
    else 0

/-- **The entanglement-based source**: Alice prepares `|Φ⁺⟩` on `3 N` pairs and sends Bob's
halves through Eve's attack `Att`; the state of Alice's qubits, Bob's qubits and Eve's system. -/
noncomputable def sourceState (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    Matrix (((G × Fin 3 → F2) × (G × Fin 3 → F2)) × E)
      (((G × Fin 3 → F2) × (G × Fin 3 → F2)) × E) ℂ :=
  ((onSecond Att).map (vecMulVec (phiPlus (G × Fin 3 → F2)) (star (phiPlus _)))).submatrix
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

theorem posSemidef_sourceState [Finite E]
    (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    (sourceState Att).PosSemidef :=
  have := Fintype.ofFinite E
  ((onSecond Att).map_posSemidef (posSemidef_vecMulVec_self_star _)).submatrix _

theorem trace_sourceState [Fintype E] {Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)}
    (hAtt : Att.IsTP) : (sourceState Att).trace = 1 := by
  rw [sourceState, trace_submatrix_equiv, KrausFamily.trace_map (isTP_onSecond hAtt),
    trace_vecMulVec_star_of_unit star_phiPlus_dotProduct_self]

/-- **Source replacement, entrywise**: the weight of the source state on `|a_β⟩ ⊗ |b_β⟩`, as an
operator on Eve's system, is `2^{-3N}` times Eve's conditional state when Alice sends `|a_β⟩`
and Bob obtains `b` (`BB84.aliceMeasure_map_onSecond_map_phiPlus`). -/
theorem star_bbPair_eveBlock_sourceState [Finite E] (ω : Roles G)
    (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) (a b : G × Fin 3 → F2)
    (e e' : E) :
    star (bbPair ω a b) ⬝ᵥ (eveBlock (sourceState Att) e e' *ᵥ bbPair ω a b) =
      (Fintype.card (G × Fin 3 → F2) : ℂ)⁻¹ *
        bobBlock (Att.map (vecMulVec (bbState (testBases ω) a) (star (bbState (testBases ω) a))))
          (bbState (testBases ω) b) e e' := by
  classical
  have := Fintype.ofFinite E
  set X := (onSecond Att).map (vecMulVec (phiPlus (G × Fin 3 → F2)) (star (phiPlus _)))
  have hblk : ∀ v v', ∑ w, ∑ w', bbState (testBases ω) a w * X (w, (v, e)) (w', (v', e')) *
      bbState (testBases ω) a w' = (Fintype.card (G × Fin 3 → F2) : ℂ)⁻¹ *
        Att.map (vecMulVec (bbState (testBases ω) a) (star (bbState (testBases ω) a)))
          (v, e) (v', e') := by
    intro v v'
    have h := congrFun (congrFun (aliceMeasure_map_onSecond_map_phiPlus (testBases ω) Att)
      (a, (v, e))) (a, (v', e'))
    rw [aliceMeasure_map_apply_self] at h
    rw [h]
    simp [Matrix.sum_apply, kroneckerMap_apply, vecMulVec_apply, Pi.single_apply]
  have hs : ∀ (x : G × Fin 3 → F2) w,
      star (bbState (testBases ω) x w) = bbState (testBases ω) x w :=
    fun x w => by rw [← Pi.star_apply, star_bbState]
  rw [star_bbPair]
  calc bbPair ω a b ⬝ᵥ (eveBlock (sourceState Att) e e' *ᵥ bbPair ω a b)
      = ∑ w, ∑ v, ∑ w', ∑ v', bbState (testBases ω) a w * bbState (testBases ω) b v *
          (X (w, (v, e)) (w', (v', e')) *
            (bbState (testBases ω) a w' * bbState (testBases ω) b v')) := by
        simp only [dotProduct, mulVec, eveBlock, sourceState, submatrix_apply,
          Equiv.prodAssoc_apply, bbPair, tensorVec, Fintype.sum_prod_type, Finset.mul_sum]
        rfl
    _ = ∑ v, ∑ v', ∑ w, ∑ w', bbState (testBases ω) a w * bbState (testBases ω) b v *
          (X (w, (v, e)) (w', (v', e')) *
            (bbState (testBases ω) a w' * bbState (testBases ω) b v')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc _ = ∑ w, ∑ v', ∑ w', bbState (testBases ω) a w * bbState (testBases ω) b v *
              (X (w, (v, e)) (w', (v', e')) *
                (bbState (testBases ω) a w' * bbState (testBases ω) b v')) :=
              Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = _ := by
        simp only [bobBlock, hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        calc _ = bbState (testBases ω) b v * (∑ w, ∑ w', bbState (testBases ω) a w *
              X (w, (v, e)) (w', (v', e')) * bbState (testBases ω) a w') *
              bbState (testBases ω) b v' := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w' _ => ?_
              ring
          _ = _ := by
              rw [hblk v v']
              ring

open Classical in
/-- **Prepare-and-measure BB84 is entanglement-based BB84, for Eve's real system** (the
Shor-Preskill reduction). Let Alice prepare `|Φ⁺⟩` on `3 N` pairs and send Bob's halves through
Eve's attack `Att` (`BB84.sourceState`), and let Alice and Bob run the entanglement-based
protocol of `BB84.finalKeyState` (bilateral test, CSS hashing with Pauli corrections, decoding,
discarding of the check pairs) while Eve keeps her system: `BB84.extendEve`. After Alice and Bob
measure their keys, the joint state of the keys and Eve's system is **exactly** the state
`BB84.pmKeyState` of the prepare-and-measure protocol: Alice sends random BB84 states in the bases
`BB84.testBases ω`, Bob measures in the same bases, they compare the test positions and extract
the key classically.

The proof chains three identities, each blockwise in Eve's system: the Shor-Preskill commutation
(`BB84.keyPairs_hashingOutput_apply_self`), the local test (`BB84.keyState_apply_self_eq_local`)
and source replacement (`BB84.star_bbPair_eveBlock_sourceState`). -/
theorem keyMeasurement_extendEve_sourceState [Fintype E] [DecidableEq E] (thr t : ℕ)
    (ω : Roles G) (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ)
    (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    (keyMeasurement (KeySite RX RZ → F2) E).map
        (extendEve (finalKeyState thr t ω M RX RZ) (sourceState Att)) =
      pmKeyState thr t ω M RX RZ Att := by
  ext ⟨k, e⟩ ⟨k', e'⟩
  rw [keyMeasurement_map_apply]
  simp only [pmKeyState]
  split_ifs with hk
  · subst hk
    change keyPairs M RX RZ (hashingOutput (checks M RX RZ) (decTable M RX RZ t)
      (keyState thr ω (eveBlock (sourceState Att) e e'))) k k = _
    rw [keyPairs_hashingOutput_apply_self M h t]
    simp only [keyState_apply_self_eq_local]
    have hsw : ∀ p : (G → F2) × (G → F2),
        (if (keyBits M RX RZ p.1, keyBits M RX RZ (bobCorrect M RZ t p.1 p.2)) = k then
          ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
            (if LocalPasses thr ω c.1 c.2 ∧ (keyPart ω c.1, keyPart ω c.2) = p then
              star (bbPair ω c.1 c.2) ⬝ᵥ (eveBlock (sourceState Att) e e' *ᵥ bbPair ω c.1 c.2)
            else 0) else 0) =
        ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
          if (keyBits M RX RZ p.1, keyBits M RX RZ (bobCorrect M RZ t p.1 p.2)) = k then
            (if LocalPasses thr ω c.1 c.2 ∧ (keyPart ω c.1, keyPart ω c.2) = p then
              star (bbPair ω c.1 c.2) ⬝ᵥ (eveBlock (sourceState Att) e e' *ᵥ bbPair ω c.1 c.2)
            else 0) else 0 := fun p => by
      split_ifs <;> simp
    simp only [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (keyPart ω c.1, keyPart ω c.2)]
    · simp only [classicalKeys, star_bbPair_eveBlock_sourceState, and_true]
      by_cases h1 : LocalPasses thr ω c.1 c.2 <;>
        by_cases h2 : (keyBits M RX RZ (keyPart ω c.1),
          keyBits M RX RZ (bobCorrect M RZ t (keyPart ω c.1) (keyPart ω c.2))) = k <;>
        simp [h1, h2]
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  · rfl

open Classical in
/-- **Security of prepare-and-measure BB84 against Eve's real system** (Shor-Preskill 2000,
composable trace-distance form). Let Eve attack the transmitted BB84 states with **any** channel
`Att` (trace preserving) whose output is Bob's qubits and her system `E`. For the roles `ω` and
the random CSS code `M`, let `pmKeyState s t ω M RX RZ Att` be the joint state of Alice's and
Bob's final keys and Eve's system on passing the test (`BB84.pmKeyState`: random BB84 states in the
bases `BB84.testBases ω`, Bob's measurement in the same bases, local test with threshold `s`,
classical error correction with typical-set decoding of threshold `t` and privacy amplification
by the hash of `M`), and let `p` be its trace, the probability of passing. Then there are states
`τ ω M` of Eve's system such that the trace distance between the normalized state and an
**ideal key independent of Eve**, `idealKey ⊗ τ ω M`, weighted by `p` and averaged over the roles
and the codes, is at most
`√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))`.

Assembly: `BB84.keyMeasurement_extendEve_sourceState` identifies the state with the key
measurement of the entanglement-based protocol run on the source state with Eve's system
attached, and `BB84.bb84_keyDistance_of_extension` bounds the latter. -/
theorem bb84_prepareMeasure_security [Fintype E] [DecidableEq E] [Nonempty E]
    {Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)} (hAtt : Att.IsTP)
    {s t : ℕ} (hst : s ≤ t) (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ) :
    ∃ τ : Roles G → (Matrix G G F2)ˣ → Matrix E E ℂ,
      (∀ ω M, (τ ω M).PosSemidef ∧ (τ ω M).trace = 1) ∧
      ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, (pmKeyState s t ω M RX RZ Att).trace.re *
          traceDistance (((((pmKeyState s t ω M RX RZ Att).trace.re)⁻¹ : ℝ) : ℂ) •
              pmKeyState s t ω M RX RZ Att)
            (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ω M) ≤
        √(2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
          hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)) := by
  have hρ := posSemidef_sourceState Att
  have htr := trace_sourceState hAtt
  obtain ⟨τ, hτ, hb⟩ := bb84_keyDistance_of_extension (ρ := partialTraceRight (sourceState Att))
    hρ.partialTraceRight (by rw [trace_partialTraceRight, htr]) hst hN RX RZ h
    (fun ω M => extendEve (finalKeyState s t ω M RX RZ) (sourceState Att))
    (fun ω M => (isCPMap_finalKeyState s t ω M RX RZ).posSemidef E _ hρ)
    (fun ω M => (isCPMap_finalKeyState s t ω M RX RZ).partialTraceRight_extendEve _)
  refine ⟨τ, hτ, le_of_eq_of_le ?_ hb⟩
  have hp : ∀ ω M, (pmKeyState s t ω M RX RZ Att).trace.re =
      (keyState s ω (partialTraceRight (sourceState Att))).trace.re := by
    intro ω M
    rw [← keyMeasurement_extendEve_sourceState s t ω M h Att,
      KrausFamily.trace_map isTP_keyMeasurement, ← trace_partialTraceRight,
      (isCPMap_finalKeyState s t ω M RX RZ).partialTraceRight_extendEve, finalKeyState,
      trace_keyPairs, trace_hashingOutput]
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun M _ => ?_)
  rw [hp, ← keyMeasurement_extendEve_sourceState s t ω M h Att, ← map_smul]

/-- **The hypotheses are satisfiable**: the attack that leaves the qubits alone (Eve's system is
a point) is a channel. -/
theorem isTP_trivialAttack {B : Type} [Fintype B] [DecidableEq B] :
    (KrausFamily.single (Matrix.of fun (p : B × Unit) (b : B) =>
      if p.1 = b then (1 : ℂ) else 0)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext b b'
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type,
    Fintype.univ_unit, Finset.sum_singleton, apply_ite star, star_one, star_zero, mul_ite,
    mul_one, mul_zero]
  by_cases h : b = b'
  · simp [h]
  · simp [h, Ne.symm h]

end PrepareMeasure

end BB84
