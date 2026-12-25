/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.BB84PrepareMeasureSecurity
import FTQCLean.Quantum.Code.OperatorQEC

/-!
# BB84 with Eve holding the public transcript

In `BB84.bb84_prepareMeasure_security` Eve's register is her quantum system `E` only; the
roles (which positions are test, check and key positions, and the bases) and the hashing code
`M` are averaging variables on which the reference state `τ ω M` may depend. The **public
transcript** of the protocol also contains the **test bits** of Alice and Bob (announced to
estimate the error rate) and **Alice's syndrome** `H_Z a` of her raw key (sent to Bob for error
correction). This file gives all of it to Eve and combines the result with the choice of the
parameters at the key rate `1 - 2 H₂(δ)`.

## Main results

* `BB84.condRight`, `BB84.sum_condRight`: the conditional block `⟨v|_R Z |v⟩_R` is a CP map,
  and the blocks of an orthonormal basis of `R` sum to the partial trace over `R`.
* `BB84.keyStateT`, `BB84.sum_keyStateT`: the test with the traced test pairs measured in the
  announced product BB84 basis; summing over the test bits gives `BB84.keyState`.
* `BB84.keyPairsSyn`, `BB84.sum_keyPairsSyn`, `BB84.keyPairsSyn_apply_self`: the decoded check
  pairs measured by Alice before they are discarded; the key diagonal on the syndrome `σ` is
  the weight of the raw keys with `H_Z a = σ`.
* `BB84.finalKeyStateT`, `BB84.sum_finalKeyStateT`, `BB84.finalKeyStateT_apply_self`: the
  entanglement-based protocol with the transcript recorded; its diagonal is the prepare-and-
  measure key distribution on the transcript (via `BB84.sum_hashingOutput_apply_self_eq`, the
  syndrome-refined Shor-Preskill commutation).
* `BB84.transcriptExt`, `BB84.posSemidef_transcriptExt`, `BB84.partialTraceRight_transcriptExt`:
  the block-diagonal extension `∑_T (Φ_T ⊗ id_E)(ρ) ⊗ |T⟩⟨T|` of `∑_T Φ_T (tr_E ρ)`.
* `BB84.pmTranscriptState`, `BB84.sum_pmTranscriptState_apply`,
  `BB84.keyMeasurement_transcriptExt_sourceState`: the joint state of the keys, `E` and the
  transcript in prepare-and-measure BB84; forgetting the transcript gives `BB84.pmKeyState`.
* `BB84.bb84_prepareMeasure_security_transcript`: the Shor-Preskill trace-distance bound with
  Eve holding `E` and the transcript.
* `BB84.exists_bb84_params`, `BB84.bb84_prepareMeasure_keyRate_security`: **the final
  statement**: for `δ < 1/2`, `R < 1 - 2 H₂(δ)` and `ε > 0`, for all large `N` there are
  parameters with at least `R N` key bits such that for every attack the averaged trace
  distance to an ideal key independent of Eve's system and the transcript is at most `ε`.

## Model and restrictions

* The roles and the code are public and averaged over (the reference state depends on them),
  which is equivalent to giving them to Eve; the test bits and the syndrome are in Eve's
  register explicitly.
* **No sifting**: Alice's bases are the announced ones (`BB84.testBases ω`), as in the
  `3 N`-position protocol of `BB84PrepareMeasureSecurity`. In the sifted protocol Alice and Bob
  choose bases independently and discard mismatches; the discarded positions could be absorbed
  into Eve's attack, but this reduction is not formalized.
* Bob's error correction uses Alice's syndrome; privacy amplification is the `X`-check
  hashing of the CSS code, whose syndrome is not announced (in the entanglement-based picture
  it is Bob's phase correction).
* The bound is averaged over the roles and the codes (the security of a random code, not of a
  fixed one).

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 21 (titles only).
* P. W. Shor and J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
-/

open Matrix Finset BellPair
open scoped Kronecker ComplexOrder
open OperatorQEC (tensorVec)

namespace BB84

/-! ### Conditional blocks -/

section CondBlock

variable {P R : Type}

/-- **The conditional block** `⟨v|_R Z |v⟩_R` of an operator `Z` of a system and a register
`R`: the unnormalized state of the system when `R` is found in the state `v`. -/
noncomputable def condRight [Fintype R] (v : R → ℂ) (Z : Matrix (P × R) (P × R) ℂ) :
    Matrix P P ℂ :=
  Matrix.of fun p p' => ∑ r, ∑ r', star (v r) * Z (p, r) (p', r') * v r'

theorem condRight_apply [Fintype R] (v : R → ℂ) (Z : Matrix (P × R) (P × R) ℂ) (p p' : P) :
    condRight v Z p p' = ∑ r, ∑ r', star (v r) * Z (p, r) (p', r') * v r' :=
  rfl

/-- The operator `1 ⊗ ⟨v|` from a system and `R` to the system. -/
def condOp [DecidableEq P] (v : R → ℂ) : Matrix P (P × R) ℂ :=
  fun p x => if p = x.1 then star (v x.2) else 0

theorem condRight_eq_conj [Fintype P] [DecidableEq P] [Fintype R] (v : R → ℂ)
    (Z : Matrix (P × R) (P × R) ℂ) :
    condRight v Z = condOp v * Z * (condOp v)ᴴ := by
  ext p p'
  have h1 : ∀ y : P × R, ((condOp v : Matrix P (P × R) ℂ) * Z) p y =
      ∑ r, star (v r) * Z (p, r) y := by
    intro y
    simp [Matrix.mul_apply, condOp, Fintype.sum_prod_type]
  rw [Matrix.mul_apply, condRight_apply, Fintype.sum_prod_type]
  simp only [h1, conjTranspose_apply, condOp, apply_ite star, star_star, star_zero, mul_ite,
    mul_zero, Finset.sum_mul]
  simp only [RCLike.star_def, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  exact Finset.sum_comm

/-- Conditioning on a state of `R` is completely positive. -/
theorem isCPMap_condRight [Finite P] [Fintype R] (v : R → ℂ) :
    IsCPMap (condRight (P := P) v) := by
  classical
  have := Fintype.ofFinite P
  have h : condRight (P := P) v = fun Z => condOp v * Z * (condOp v)ᴴ :=
    funext fun Z => condRight_eq_conj v Z
  rw [h]
  exact isCPMap_conj _

/-- **Conditioning on all outcomes of a complete measurement of `R` and summing is discarding
`R`**: for an orthonormal basis `v c` of `R`, `∑_c ⟨v_c| Z |v_c⟩ = tr_R Z`. -/
theorem sum_condRight [Fintype R] [DecidableEq R] {C : Type} [Fintype C] (v : C → R → ℂ)
    (hv : ∀ r r', ∑ c, v c r' * star (v c r) = if r = r' then 1 else 0)
    (Z : Matrix (P × R) (P × R) ℂ) :
    ∑ c, condRight (v c) Z = partialTraceRight Z := by
  ext p p'
  simp only [condRight_apply, Matrix.sum_apply, partialTraceRight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ r', ∑ c, star (v c r) * Z (p, r) (p', r') * v c r' =
      Z (p, r) (p', r') * if r = r' then 1 else 0 := fun r' => by
    rw [← hv r r', Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The diagonal of a conditional block is a quadratic form. -/
theorem condRight_apply_self [Fintype P] [DecidableEq P] [Fintype R] (v : R → ℂ)
    (Z : Matrix (P × R) (P × R) ℂ) (p : P) :
    condRight v Z p p =
      star (tensorVec (Pi.single p 1) v) ⬝ᵥ (Z *ᵥ tensorVec (Pi.single p 1) v) := by
  have hw : ∀ q r, tensorVec (Pi.single p 1) v (q, r) = if q = p then v r else 0 := by
    intro q r
    by_cases hq : q = p
    · subst hq
      simp [tensorVec]
    · simp [tensorVec, hq]
  rw [condRight_apply]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, hw, apply_ite star,
    star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

/-- Conditioning on a computational basis state of `R` picks a block. -/
theorem condRight_single_apply [Fintype R] [DecidableEq R] (r : R)
    (Z : Matrix (P × R) (P × R) ℂ) (p p' : P) :
    condRight (Pi.single r 1) Z p p' = Z (p, r) (p', r) := by
  simp [condRight_apply, Pi.single_apply]

end CondBlock

/-! ### The announced test bits -/

section TestTranscript

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **The test part of a raw string**: its bits at the test positions, `(g, 0)` standing for the
bit-error test position `(g, ω g 1)` and `(g, 1)` for the phase-error test position
`(g, ω g 2)`. In prepare-and-measure BB84 Alice and Bob announce the test parts of their
strings. -/
def testPart (ω : Roles G) (a : G × Fin 3 → F2) : G × Fin 2 → F2 :=
  (splitFun (roleSplit ω) a).2

omit [Fintype G] [DecidableEq G] in
theorem keyPart_eq_splitFun (ω : Roles G) (a : G × Fin 3 → F2) :
    keyPart ω a = (splitFun (roleSplit ω) a).1 :=
  rfl

omit [Fintype G] [DecidableEq G] in
@[simp] theorem keyPart_splitFun_symm (ω : Roles G) (u : G → F2) (v : G × Fin 2 → F2) :
    keyPart ω ((splitFun (roleSplit ω)).symm (u, v)) = u := by
  rw [keyPart_eq_splitFun, Equiv.apply_symm_apply]

omit [Fintype G] [DecidableEq G] in
@[simp] theorem testPart_splitFun_symm (ω : Roles G) (u : G → F2) (v : G × Fin 2 → F2) :
    testPart ω ((splitFun (roleSplit ω)).symm (u, v)) = v := by
  rw [testPart, Equiv.apply_symm_apply]

/-- The bases of the test positions: computational at the bit-error test positions, Hadamard at
the phase-error test positions. -/
def testTB (ω : Roles G) : G × Fin 2 → Bool := fun p => testBases ω (roleSplit ω (Sum.inr p))

/-- The product BB84 state `|α_β⟩ ⊗ |β'_β⟩` of the test pairs, for announced test bits `τ`. -/
noncomputable def bbTest (ω : Roles G) (τ : (G × Fin 2 → F2) × (G × Fin 2 → F2)) :
    (G × Fin 2 → F2) × (G × Fin 2 → F2) → ℂ :=
  tensorVec (bbState (testTB ω) τ.1) (bbState (testTB ω) τ.2)

omit [DecidableEq G] in
/-- **A BB84 state of the `3 N` positions is a computational basis state of the key positions
times a BB84 state of the test positions.** -/
theorem bbState_splitFun_symm (ω : Roles G) (a : G × Fin 3 → F2) (u : G → F2)
    (v : G × Fin 2 → F2) :
    bbState (testBases ω) a ((splitFun (roleSplit ω)).symm (u, v)) =
      (if keyPart ω a = u then 1 else 0) * bbState (testTB ω) (testPart ω a) v := by
  simp only [bbState]
  rw [← Equiv.prod_comp (roleSplit ω), Fintype.prod_sum_type]
  simp only [splitFun_symm_apply_inl, splitFun_symm_apply_inr]
  congr 1
  have h : ∀ g, siteAmp (testBases ω (roleSplit ω (Sum.inl g))) (a (roleSplit ω (Sum.inl g)))
      (u g) = if keyPart ω a g = u g then 1 else 0 := fun g => by
    simp only [siteAmp, roleSplit_inl, testBases_key, Bool.false_eq_true, ite_false, keyPart]
    exact if_congr Iff.rfl rfl rfl
  simp only [h]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

omit [DecidableEq G] in
/-- **A product BB84 state of the pairs splits** into a computational basis state of the key
pairs and the product BB84 state of the test pairs. -/
theorem bbPair_splitPair_symm (ω : Roles G) (a b : G × Fin 3 → F2)
    (p : (G → F2) × (G → F2)) (r : (G × Fin 2 → F2) × (G × Fin 2 → F2)) :
    bbPair ω a b ((splitPair (roleSplit ω)).symm (p, r)) =
      (if (keyPart ω a, keyPart ω b) = p then 1 else 0) *
        bbTest ω (testPart ω a, testPart ω b) r := by
  obtain ⟨u, u'⟩ := p
  obtain ⟨v, v'⟩ := r
  rw [splitPair_symm_apply]
  simp only [bbPair, tensorVec, bbTest, bbState_splitFun_symm, Prod.mk.injEq]
  by_cases h1 : keyPart ω a = u <;> by_cases h2 : keyPart ω b = u' <;> simp [h1, h2]

omit [DecidableEq G] in
/-- The computational basis state `|p⟩` of the key pairs times the test state `bbTest ω τ` is the
product BB84 state of the merged strings. -/
theorem prodVec_single_bbTest (ω : Roles G) (p : (G → F2) × (G → F2))
    (τ : (G × Fin 2 → F2) × (G × Fin 2 → F2)) :
    tensorVec (Pi.single p 1) (bbTest ω τ) =
      bbPair ω ((splitPair (roleSplit ω)).symm (p, τ)).1
        ((splitPair (roleSplit ω)).symm (p, τ)).2 ∘ (splitPair (roleSplit ω)).symm := by
  funext x
  obtain ⟨q, r⟩ := x
  obtain ⟨u, u'⟩ := p
  obtain ⟨t, t'⟩ := τ
  rw [Function.comp_apply, bbPair_splitPair_symm, splitPair_symm_apply]
  simp only [keyPart_splitFun_symm, testPart_splitFun_symm, tensorVec, Pi.single_apply]
  by_cases h : q = (u, u')
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The product BB84 states of the test pairs form an orthonormal basis. -/
theorem sum_bbTest_mul_star (ω : Roles G) (r r' : (G × Fin 2 → F2) × (G × Fin 2 → F2)) :
    ∑ τ, bbTest ω τ r' * star (bbTest ω τ r) = if r = r' then 1 else 0 := by
  have hs : ∀ (β : G × Fin 2 → Bool) (a w : G × Fin 2 → F2),
      star (bbState β a w) = bbState β a w := fun β a w => by
    rw [← Pi.star_apply, star_bbState]
  simp only [bbTest, tensorVec, star_mul', hs, Fintype.sum_prod_type]
  have h2 : ∀ t : G × Fin 2 → F2, ∑ t' : G × Fin 2 → F2,
      bbState (testTB ω) t r'.1 * bbState (testTB ω) t' r'.2 *
        (bbState (testTB ω) t r.1 * bbState (testTB ω) t' r.2) =
      bbState (testTB ω) t r'.1 * bbState (testTB ω) t r.1 *
        ∑ t' : G × Fin 2 → F2, bbState (testTB ω) t' r'.2 * bbState (testTB ω) t' r.2 := by
    intro t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => by ring
  simp only [h2, sum_mul_bbState, ← Finset.sum_mul]
  obtain ⟨r1, r2⟩ := r
  obtain ⟨s1, s2⟩ := r'
  by_cases h1 : r1 = s1
  · subst h1
    by_cases h2 : r2 = s2
    · subst h2
      simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- **The test with the test bits kept**: the bilateral test of `BB84.postTest`, the test pairs
then found in the product BB84 state of the announced test bits `τ` (Alice's bits `τ.1`, Bob's
outcomes `τ.2`). The unnormalized state of the key pairs. -/
noncomputable def keyStateT (thr : ℕ) (ω : Roles G) (τ : (G × Fin 2 → F2) × (G × Fin 2 → F2))
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ :=
  condRight (bbTest ω τ) ((postTest thr ω Y).submatrix (splitPair (roleSplit ω)).symm
    (splitPair (roleSplit ω)).symm)

theorem isCPMap_keyStateT (thr : ℕ) (ω : Roles G) (τ : (G × Fin 2 → F2) × (G × Fin 2 → F2)) :
    IsCPMap (keyStateT thr ω τ) :=
  ((isCPMap_condRight _).comp (isCPMap_submatrix _)).comp (isCPMap_postTest thr ω)

/-- Summed over the test bits, the conditional states are the post-test state of the key pairs:
the test pairs are discarded. -/
theorem sum_keyStateT (thr : ℕ) (ω : Roles G)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    ∑ τ, keyStateT thr ω τ Y = keyState thr ω Y :=
  sum_condRight (bbTest ω) (sum_bbTest_mul_star ω) _

/-- The bilateral test is diagonal on the product BB84 states: they pass exactly when the local
outcomes pass. -/
theorem star_bbPair_postTest (thr : ℕ) (ω : Roles G)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (a b : G × Fin 3 → F2) :
    star (bbPair ω a b) ⬝ᵥ (postTest thr ω Y *ᵥ bbPair ω a b) =
      if LocalPasses thr ω a b then star (bbPair ω a b) ⬝ᵥ (Y *ᵥ bbPair ω a b) else 0 := by
  rw [postTest, Matrix.sum_mulVec, dotProduct_sum]
  have h : ∀ s, star (bbPair ω a b) ⬝ᵥ ((syndromeProj (testOps ω) s * Y *
      (syndromeProj (testOps ω) s)ᴴ) *ᵥ bbPair ω a b) =
      if (fun j => localOutcome ω a b ((Fintype.equivFin (G ⊕ G)).symm j)) = s then
        star (bbPair ω a b) ⬝ᵥ (Y *ᵥ bbPair ω a b) else 0 := by
    intro s
    rw [star_dotProduct_conj_mulVec, conjTranspose_syndromeProj,
      syndromeProj_testOps_mulVec_bbPair]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, testOK_localOutcome_iff]

/-- **The diagonal of the conditional post-test state**: the weight of the key strings `p` with
test bits `τ` is the weight of the product BB84 state of the merged strings, if their local test
passes. -/
theorem keyStateT_apply_self (thr : ℕ) (ω : Roles G)
    (τ : (G × Fin 2 → F2) × (G × Fin 2 → F2))
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (p : (G → F2) × (G → F2)) :
    keyStateT thr ω τ Y p p =
      if LocalPasses thr ω ((splitPair (roleSplit ω)).symm (p, τ)).1
          ((splitPair (roleSplit ω)).symm (p, τ)).2 then
        star (bbPair ω ((splitPair (roleSplit ω)).symm (p, τ)).1
            ((splitPair (roleSplit ω)).symm (p, τ)).2) ⬝ᵥ
          (Y *ᵥ bbPair ω ((splitPair (roleSplit ω)).symm (p, τ)).1
            ((splitPair (roleSplit ω)).symm (p, τ)).2)
      else 0 := by
  rw [keyStateT, condRight_apply_self, prodVec_single_bbTest,
    star_comp_dotProduct_submatrix_mulVec, star_bbPair_postTest]

end TestTranscript

/-! ### Alice's announced syndrome -/

section SyndromeTranscript

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The check positions of the random CSS code: the positions of `R_X ∪ R_Z`. -/
abbrev CheckSite (RX RZ : Finset G) : Type := {g : G // ¬ g ∉ RX ∪ RZ}

/-- **Alice's syndrome on her decoded check positions**: the bits at `R_Z` of her decoded
string `M a`, that is `H_Z a`. -/
def aliceSyn (RX RZ : Finset G) (c : CheckSite RX RZ → F2) : RZ → F2 :=
  fun b => c ⟨b.val, not_not.2 (Finset.mem_union_right _ b.property)⟩

/-- The pairs after the decoding circuit, split into the key pairs and the check pairs. -/
noncomputable def decodedPairs (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (Y : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    Matrix (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ×
        ((CheckSite RX RZ → F2) × (CheckSite RX RZ → F2)))
      (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ×
        ((CheckSite RX RZ → F2) × (CheckSite RX RZ → F2))) ℂ :=
  (Y.submatrix (decodePair M) (decodePair M)).submatrix (splitPair (keySplit RX RZ)).symm
    (splitPair (keySplit RX RZ)).symm

/-- **The key pairs with Alice's syndrome `σ` kept**: after the decoding circuit, Alice's check
qubits are measured in the computational basis and her `R_Z` outcomes are `σ`; the check pairs
are discarded. -/
noncomputable def keyPairsSyn (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (σ : RZ → F2)
    (Y : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    Matrix ((KeySite RX RZ → F2) × (KeySite RX RZ → F2))
      ((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ℂ :=
  ∑ r ∈ univ.filter (fun r : (CheckSite RX RZ → F2) × (CheckSite RX RZ → F2) =>
      aliceSyn RX RZ r.1 = σ),
    condRight (Pi.single r 1) (decodedPairs M RX RZ Y)

theorem isCPMap_keyPairsSyn (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (σ : RZ → F2) :
    IsCPMap (keyPairsSyn M RX RZ σ) :=
  isCPMap_sum _ fun _ _ =>
    ((isCPMap_condRight _).comp (isCPMap_submatrix _)).comp (isCPMap_submatrix _)

/-- Summed over Alice's syndromes, the conditional key pairs are the key pairs. -/
theorem sum_keyPairsSyn (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (Y : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ) :
    ∑ σ, keyPairsSyn M RX RZ σ Y = keyPairs M RX RZ Y := by
  simp only [keyPairsSyn]
  rw [Finset.sum_fiberwise univ (fun r : (CheckSite RX RZ → F2) × (CheckSite RX RZ → F2) =>
    aliceSyn RX RZ r.1) (fun r => condRight (Pi.single r 1) (decodedPairs M RX RZ Y))]
  refine sum_condRight (fun r => Pi.single r 1) (fun r r' => ?_) _
  by_cases h : r = r'
  · subst h
    simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

/-- The `R_Z` part of a decoded string is Alice's syndrome. -/
theorem zChecks_mulVec_decode (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (u : KeySite RX RZ → F2)
    (c : CheckSite RX RZ → F2) :
    zChecks M RZ *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
      (splitFun (keySplit RX RZ)).symm (u, c)) = aliceSyn RX RZ c := by
  funext b
  change ((M : Matrix G G F2) *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
    (splitFun (keySplit RX RZ)).symm (u, c))) b.val = _
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  exact splitFun_symm_apply_inr (keySplit RX RZ) (u, c)
    ⟨b.val, not_not.2 (Finset.mem_union_right _ b.property)⟩

/-- **The diagonal of the key pairs with Alice's syndrome**: the weight of the key pair `k` and
the syndrome `σ` is the weight of the raw strings whose key bits are `k` and whose `H_Z`
syndrome (on Alice's side) is `σ`. -/
theorem keyPairsSyn_apply_self (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (σ : RZ → F2)
    (Y : Matrix ((G → F2) × (G → F2)) ((G → F2) × (G → F2)) ℂ)
    (k : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) :
    keyPairsSyn M RX RZ σ Y k k = ∑ p : (G → F2) × (G → F2),
      if (keyBits M RX RZ p.1, keyBits M RX RZ p.2) = k ∧ zChecks M RZ *ᵥ p.1 = σ then Y p p
      else 0 := by
  set e := (splitPair (keySplit RX RZ)).symm.trans (decodePair M)
  have hMM : ∀ w : G → F2, (M : Matrix G G F2) *ᵥ
      (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hkey : ∀ x, (keyBits M RX RZ (e x).1, keyBits M RX RZ (e x).2) = x.1 := by
    rintro ⟨⟨u, v⟩, ⟨c, d⟩⟩
    ext g
    · change ((M : Matrix G G F2) *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
        (splitFun (keySplit RX RZ)).symm (u, c))) g = u g
      rw [hMM]
      exact splitFun_symm_apply_inl (keySplit RX RZ) (u, c) g
    · change ((M : Matrix G G F2) *ᵥ (((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ
        (splitFun (keySplit RX RZ)).symm (v, d))) g = v g
      rw [hMM]
      exact splitFun_symm_apply_inl (keySplit RX RZ) (v, d) g
  have hsyn : ∀ x, zChecks M RZ *ᵥ (e x).1 = aliceSyn RX RZ x.2.1 := by
    rintro ⟨⟨u, v⟩, ⟨c, d⟩⟩
    exact zChecks_mulVec_decode M RX RZ u c
  have hR : ∑ x, (if (keyBits M RX RZ (e x).1, keyBits M RX RZ (e x).2) = k ∧
      zChecks M RZ *ᵥ (e x).1 = σ then Y (e x) (e x) else 0) =
      ∑ r, if aliceSyn RX RZ r.1 = σ then Y (e (k, r)) (e (k, r)) else 0 := by
    simp only [hkey, hsyn]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun r _ => by simp [hb]
    · simp
  rw [← e.sum_comp, hR, keyPairsSyn, Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [condRight_single_apply]
  rfl

end SyndromeTranscript

/-! ### The protocol with the transcript kept -/

section TranscriptProtocol

variable {G : Type} [Fintype G] [DecidableEq G]

variable (G) in
/-- **The public transcript of prepare-and-measure BB84** besides the roles and the code: Alice's
test bits, Bob's test outcomes (both in the announced bases) and Alice's syndrome `H_Z a` of her
raw key, sent to Bob for error correction. -/
abbrev Transcript (RZ : Finset G) : Type :=
  ((G × Fin 2 → F2) × (G × Fin 2 → F2)) × (RZ → F2)

instance (RZ : Finset G) : DecidableEq (Transcript G RZ) :=
  inferInstanceAs (DecidableEq (((G × Fin 2 → F2) × (G × Fin 2 → F2)) × (RZ → F2)))

/-- The transcript of the raw strings `c = (a, b)` of Alice and Bob. -/
def transcript (ω : Roles G) (M : (Matrix G G F2)ˣ) (RZ : Finset G)
    (c : (G × Fin 3 → F2) × (G × Fin 3 → F2)) : Transcript G RZ :=
  ((testPart ω c.1, testPart ω c.2), zChecks M RZ *ᵥ keyPart ω c.1)

/-- **The entanglement-based protocol on the transcript `T`**: the test with the test bits
`T.1` kept, the CSS hashing with Pauli corrections, the decoding circuit, Alice's syndrome `T.2`
kept, the check pairs discarded. -/
noncomputable def finalKeyStateT (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) (T : Transcript G RZ)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    Matrix ((KeySite RX RZ → F2) × (KeySite RX RZ → F2))
      ((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) ℂ :=
  keyPairsSyn M RX RZ T.2 (hashingOutput (checks M RX RZ) (decTable M RX RZ t)
    (keyStateT s ω T.1 Y))

theorem isCPMap_finalKeyStateT (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) (T : Transcript G RZ) : IsCPMap (finalKeyStateT s t ω M RX RZ T) :=
  ((isCPMap_keyPairsSyn M RX RZ T.2).comp (isCPMap_hashingOutput _ _)).comp
    (isCPMap_keyStateT s ω T.1)

/-- **Summed over the transcripts, the conditional protocol is the protocol**
`BB84.finalKeyState`: recording the transcript is a refinement of measurements whose outcomes
are discarded. -/
theorem sum_finalKeyStateT (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ) (RX RZ : Finset G)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ) :
    ∑ T, finalKeyStateT s t ω M RX RZ T Y = finalKeyState s t ω M RX RZ Y := by
  rw [Fintype.sum_prod_type]
  simp only [finalKeyStateT, sum_keyPairsSyn]
  rw [← ((isCPMap_keyPairs M RX RZ).comp (isCPMap_hashingOutput (checks M RX RZ)
    (decTable M RX RZ t))).map_sum, sum_keyStateT]
  rfl

/-- **The key statistics of the conditional protocol are those of the classical protocol** on
the raw strings with the same transcript: the Shor-Preskill commutation with Alice's syndrome
(`BB84.sum_hashingOutput_apply_self_eq`) and the local test with the test bits kept. -/
theorem finalKeyStateT_apply_self (s t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    {RX RZ : Finset G} (h : Disjoint RX RZ) (T : Transcript G RZ)
    (Y : Matrix ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ((G × Fin 3 → F2) × (G × Fin 3 → F2)) ℂ)
    (k : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) :
    finalKeyStateT s t ω M RX RZ T Y k k = ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
      if LocalPasses s ω c.1 c.2 ∧ classicalKeys M RX RZ t (keyPart ω c.1) (keyPart ω c.2) = k ∧
          transcript ω M RZ c = T then
        star (bbPair ω c.1 c.2) ⬝ᵥ (Y *ᵥ bbPair ω c.1 c.2) else 0 := by
  obtain ⟨τ, σ⟩ := T
  rw [finalKeyStateT, keyPairsSyn_apply_self, sum_hashingOutput_apply_self_eq M h t _ k σ]
  conv_rhs => rw [← (splitPair (roleSplit ω)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single τ]
  · obtain ⟨u, u'⟩ := p
    obtain ⟨v, v'⟩ := τ
    simp only [keyStateT_apply_self, splitPair_symm_apply, transcript, classicalKeys,
      keyPart_splitFun_symm, testPart_splitFun_symm]
    by_cases h1 : (keyBits M RX RZ u, keyBits M RX RZ (bobCorrect M RZ t u u')) = k <;>
      by_cases h2 : zChecks M RZ *ᵥ u = σ <;>
      simp only [h1, h2, Prod.mk.injEq, and_true, and_false, and_self,
        ite_true, ite_false]
    exact if_congr Iff.rfl rfl rfl
  · intro τ' _ hτ'
    obtain ⟨u, u'⟩ := p
    obtain ⟨v, v'⟩ := τ'
    simp only [splitPair_symm_apply, transcript, keyPart_splitFun_symm, testPart_splitFun_symm]
    refine ite_eq_right_iff.2 fun hc => absurd ?_ hτ'
    exact (Prod.mk.inj hc.2.2).1
  · simp

end TranscriptProtocol

/-! ### Eve's system with a classical register -/

section BlockExtension

variable {P Q E T : Type} [DecidableEq T]

/-- **Eve's system together with a classical register `T`** (the public transcript): the
operator `∑_T (Φ_T ⊗ id_E)(ρ) ⊗ |T⟩⟨T|` of the system, `E` and `T`, block diagonal in `T`. -/
def transcriptExt (Φ : T → Matrix P P ℂ → Matrix Q Q ℂ) (ρ : Matrix (P × E) (P × E) ℂ) :
    Matrix (Q × (E × T)) (Q × (E × T)) ℂ :=
  Matrix.of fun x y => if x.2.2 = y.2.2 then
    extendEve (Φ x.2.2) ρ (x.1, x.2.1) (y.1, y.2.1) else 0

/-- The embedding of the block `T₀` into the operators with the register `T`. -/
def blockEmbed [DecidableEq Q] [DecidableEq E] (T₀ : T) : Matrix (Q × (E × T)) (Q × E) ℂ :=
  Matrix.of fun x b => if x.2.2 = T₀ then (if b = (x.1, x.2.1) then 1 else 0) else 0

theorem blockEmbed_mul_mul_conjTranspose_apply [Fintype Q] [DecidableEq Q] [Fintype E]
    [DecidableEq E] (T₀ : T) (X : Matrix (Q × E) (Q × E) ℂ) (x y : Q × (E × T)) :
    ((blockEmbed T₀ * X * (blockEmbed T₀)ᴴ : Matrix (Q × (E × T)) (Q × (E × T)) ℂ)) x y =
      if x.2.2 = T₀ ∧ y.2.2 = T₀ then X (x.1, x.2.1) (y.1, y.2.1) else 0 := by
  have h1 : ∀ a, ((blockEmbed T₀ * X : Matrix (Q × (E × T)) (Q × E) ℂ)) x a =
      if x.2.2 = T₀ then X (x.1, x.2.1) a else 0 := by
    intro a
    rw [Matrix.mul_apply]
    simp only [blockEmbed, of_apply, ite_mul, one_mul, zero_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [h1]
  simp only [conjTranspose_apply, blockEmbed, of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero]
  by_cases hx : x.2.2 = T₀ <;> by_cases hy : y.2.2 = T₀ <;> simp [hx, hy]

theorem transcriptExt_eq_sum [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype T]
    (Φ : T → Matrix P P ℂ → Matrix Q Q ℂ) (ρ : Matrix (P × E) (P × E) ℂ) :
    transcriptExt Φ ρ =
      ∑ T₀, (blockEmbed T₀ : Matrix (Q × (E × T)) (Q × E) ℂ) * extendEve (Φ T₀) ρ *
        (blockEmbed T₀)ᴴ := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [blockEmbed_mul_mul_conjTranspose_apply, transcriptExt, of_apply]
  by_cases h : x.2.2 = y.2.2
  · rw [ite_eq_left h, Finset.sum_eq_single x.2.2]
    · rw [ite_eq_left (show x.2.2 = x.2.2 ∧ y.2.2 = x.2.2 from ⟨rfl, h.symm⟩)]
    · intro b _ hb
      exact ite_eq_right_iff.2 fun h' => absurd h'.1.symm hb
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    exact ite_eq_right_iff.2 fun h' => absurd (h'.1.trans h'.2.symm) h

/-- **The transcript extension is a state**: each block is `(Φ_T ⊗ id_E)(ρ) ≥ 0`. -/
theorem posSemidef_transcriptExt [Finite Q] [Finite E] [Finite T]
    {Φ : T → Matrix P P ℂ → Matrix Q Q ℂ}
    (hΦ : ∀ T₀, IsCPMap (Φ T₀)) {ρ : Matrix (P × E) (P × E) ℂ} (hρ : ρ.PosSemidef) :
    (transcriptExt Φ ρ).PosSemidef := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite E
  have := Fintype.ofFinite T
  rw [transcriptExt_eq_sum]
  exact posSemidef_sum _ fun T₀ _ =>
    ((hΦ T₀).posSemidef E ρ hρ).mul_mul_conjTranspose_same _

/-- **Discarding Eve's system and the transcript** leaves `∑_T Φ_T` applied to the state of the
system. -/
theorem partialTraceRight_transcriptExt [Fintype E] [Fintype T]
    {Φ : T → Matrix P P ℂ → Matrix Q Q ℂ} (hΦ : ∀ T₀, IsCPMap (Φ T₀))
    (ρ : Matrix (P × E) (P × E) ℂ) :
    partialTraceRight (transcriptExt Φ ρ) = ∑ T₀, Φ T₀ (partialTraceRight ρ) := by
  ext q q'
  simp only [Matrix.sum_apply, ← fun T₀ => (hΦ T₀).partialTraceRight_extendEve ρ,
    partialTraceRight_apply, transcriptExt, of_apply, Fintype.sum_prod_type, ite_true]
  exact Finset.sum_comm

end BlockExtension

/-! ### Prepare-and-measure BB84 with the transcript given to Eve -/

section PrepareMeasureTranscript

variable {G : Type} [Fintype G] [DecidableEq G] {E : Type}

/-- **The joint state of the keys, Eve's system and the public transcript** in
prepare-and-measure BB84 (unnormalized, on passing the test): as `BB84.pmKeyState`, with the
transcript `BB84.transcript ω M RZ (a, b)` of Alice's string `a` and Bob's outcomes `b` (the test
bits of both and Alice's syndrome `H_Z a`) recorded in a classical register held by Eve. -/
noncomputable def pmTranscriptState (thr t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    Matrix (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × (E × Transcript G RZ))
      (((KeySite RX RZ → F2) × (KeySite RX RZ → F2)) × (E × Transcript G RZ)) ℂ :=
  Matrix.of fun q q' => if q.1 = q'.1 ∧ q.2.2 = q'.2.2 then
    ∑ c : (G × Fin 3 → F2) × (G × Fin 3 → F2),
      if LocalPasses thr ω c.1 c.2 ∧
          classicalKeys M RX RZ t (keyPart ω c.1) (keyPart ω c.2) = q.1 ∧
          transcript ω M RZ c = q.2.2 then
        (Fintype.card (G × Fin 3 → F2) : ℂ)⁻¹ *
          bobBlock (Att.map (vecMulVec (bbState (testBases ω) c.1)
            (star (bbState (testBases ω) c.1)))) (bbState (testBases ω) c.2) q.2.1 q'.2.1
      else 0
    else 0

/-- **Forgetting the transcript gives the prepare-and-measure state** `BB84.pmKeyState`: the
register is an extension of Eve's view. -/
theorem sum_pmTranscriptState_apply (thr t : ℕ) (ω : Roles G) (M : (Matrix G G F2)ˣ)
    (RX RZ : Finset G) (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E))
    (q q' : (KeySite RX RZ → F2) × (KeySite RX RZ → F2)) (e e' : E) :
    ∑ T, pmTranscriptState thr t ω M RX RZ Att (q, (e, T)) (q', (e', T)) =
      pmKeyState thr t ω M RX RZ Att (q, e) (q', e') := by
  simp only [pmTranscriptState, pmKeyState, of_apply, and_true]
  by_cases hq : q = q'
  · simp only [hq, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (transcript ω M RZ c)]
    · simp only [and_true]
    · intro T _ hT
      exact ite_eq_right_iff.2 fun h => absurd h.2.2.symm hT
    · simp
  · simp [hq]

/-- **The prepare-and-measure state with the transcript is the key measurement of the
entanglement-based protocol with the transcript recorded**: blockwise in Eve's system and the
transcript, by `BB84.finalKeyStateT_apply_self` and source replacement. -/
theorem keyMeasurement_transcriptExt_sourceState [Fintype E] [DecidableEq E] (thr t : ℕ)
    (ω : Roles G) (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ)
    (Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)) :
    (keyMeasurement (KeySite RX RZ → F2) (E × Transcript G RZ)).map
        (transcriptExt (fun T => finalKeyStateT thr t ω M RX RZ T) (sourceState Att)) =
      pmTranscriptState thr t ω M RX RZ Att := by
  ext ⟨k, e, T⟩ ⟨k', e', T'⟩
  rw [keyMeasurement_map_apply]
  simp only [pmTranscriptState, transcriptExt, of_apply]
  by_cases hk : k = k'
  · subst hk
    by_cases hT : T = T'
    · subst hT
      simp only [and_self, ite_true]
      change finalKeyStateT thr t ω M RX RZ T (eveBlock (sourceState Att) e e') k k = _
      rw [finalKeyStateT_apply_self thr t ω M h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [star_bbPair_eveBlock_sourceState]
    · simp [hT]
  · simp [hk]

open Classical in
/-- **Security of prepare-and-measure BB84 with the public transcript given to Eve**
(Shor-Preskill 2000, composable trace-distance form). Let Eve attack the transmitted BB84
states with **any** channel `Att` whose output is Bob's qubits and her system `E`, and let her
also keep the **public transcript**: Alice's test bits, Bob's test outcomes and Alice's
syndrome `H_Z a` (`BB84.pmTranscriptState`); the roles and the code, also public, are the
averaging variables. Then there are states `τ ω M` of Eve's system **and the transcript** such
that the trace distance between the normalized joint state of the keys, Eve's system and the
transcript and an **ideal key independent of both**, weighted by the passing probability and
averaged over the roles and the codes, is at most
`√(2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}))`.

The proof exhibits the extension: the entanglement-based protocol with the transcript recorded
(`BB84.finalKeyStateT`: the test pairs measured in the announced bases, Alice's decoded check
qubits measured), summed over the transcript, is the protocol `BB84.finalKeyState`
(`BB84.sum_finalKeyStateT`), so the block-diagonal state with Eve's system and the transcript
(`BB84.transcriptExt`) is an extension of the final key state, and
`BB84.bb84_keyDistance_of_extension` applies. -/
theorem bb84_prepareMeasure_security_transcript [Fintype E] [Nonempty E]
    {Att : KrausFamily (G × Fin 3 → F2) ((G × Fin 3 → F2) × E)} (hAtt : Att.IsTP)
    {s t : ℕ} (hst : s ≤ t) (hN : 0 < Fintype.card G) (RX RZ : Finset G) (h : Disjoint RX RZ) :
    ∃ τ : Roles G → (Matrix G G F2)ˣ →
        Matrix (E × Transcript G RZ) (E × Transcript G RZ) ℂ,
      (∀ ω M, (τ ω M).PosSemidef ∧ (τ ω M).trace = 1) ∧
      ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ,
          (pmTranscriptState s t ω M RX RZ Att).trace.re *
          traceDistance (((((pmTranscriptState s t ω M RX RZ Att).trace.re)⁻¹ : ℝ) : ℂ) •
              pmTranscriptState s t ω M RX RZ Att)
            (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ω M) ≤
        √(2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
          hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹)) := by
  have hρ := posSemidef_sourceState Att
  have htr := trace_sourceState hAtt
  have hCP : ∀ ω M, ∀ T : Transcript G RZ, IsCPMap (finalKeyStateT s t ω M RX RZ T) :=
    fun ω M T => isCPMap_finalKeyStateT s t ω M RX RZ T
  have hmarg : ∀ ω M, partialTraceRight (transcriptExt (fun T => finalKeyStateT s t ω M RX RZ T)
      (sourceState Att)) = finalKeyState s t ω M RX RZ (partialTraceRight (sourceState Att)) :=
    fun ω M => by rw [partialTraceRight_transcriptExt (hCP ω M), sum_finalKeyStateT]
  obtain ⟨τ, hτ, hb⟩ := bb84_keyDistance_of_extension (ρ := partialTraceRight (sourceState Att))
    hρ.partialTraceRight (by rw [trace_partialTraceRight, htr]) hst hN RX RZ h
    (fun ω M => transcriptExt (fun T => finalKeyStateT s t ω M RX RZ T) (sourceState Att))
    (fun ω M => posSemidef_transcriptExt (hCP ω M) hρ) hmarg
  refine ⟨τ, hτ, le_of_eq_of_le ?_ hb⟩
  have hp : ∀ ω M, (pmTranscriptState s t ω M RX RZ Att).trace.re =
      (keyState s ω (partialTraceRight (sourceState Att))).trace.re := by
    intro ω M
    rw [← keyMeasurement_transcriptExt_sourceState s t ω M h Att,
      KrausFamily.trace_map isTP_keyMeasurement, ← trace_partialTraceRight, hmarg,
      finalKeyState, trace_keyPairs, trace_hashingOutput]
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun M _ => ?_)
  rw [hp, ← keyMeasurement_transcriptExt_sourceState s t ω M h Att, ← map_smul]

end PrepareMeasureTranscript

/-! ### The key rate and the final statement -/

section Rate

/-- The number of key bits: the positions outside the check sets. -/
theorem card_keySite {N : ℕ} {RX RZ : Finset (Fin N)} (h : Disjoint RX RZ) :
    Fintype.card (KeySite RX RZ) = N - (#RX + #RZ) := by
  change Fintype.card {g : Fin N // ¬ g ∈ RX ∪ RZ} = _
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
    Finset.card_union_of_disjoint h]

/-- **The parameters of BB84 at the key rate `1 - 2 H(δ)`** (Shor-Preskill 2000), in the form
used by the trace-distance bound: for `δ < 1/2`, `R < 1 - 2 H₂(δ)` and `ε > 0`, for all large `N`
there are a decoding threshold `t ≥ ⌊δ N⌋` and disjoint check sets leaving at least `R N` key
bits such that `2 exp (-(t + 1 - ⌊δ N⌋)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}) ≤ ε`. The
choice is that of `BB84.keyRate`. -/
theorem exists_bb84_params {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)), Disjoint RX RZ ∧
      ⌊δ * N⌋₊ ≤ t ∧ 0 < N ∧ R * N ≤ Fintype.card (KeySite RX RZ) ∧
      2 * Real.exp (-(((t + 1 - ⌊δ * N⌋₊ : ℕ) : ℝ) ^ 2 / (2 * N))) +
        hammingBallCard 2 N t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ x in nhds δ, R * Real.log 2 + 2 * Real.binEntropy x < Real.log 2 :=
    ((Real.binEntropy_continuous.const_smul (2 : ℝ)).const_add (R * Real.log 2)
      |>.tendsto δ).eventually (gt_mem_nhds (by simpa using hR))
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.1 hev
  set γ : ℝ := min (ρ / 2) (1 / 2 - δ) with hγdef
  have hγ0 : 0 < γ := lt_min (by linarith) (by linarith)
  have hγ1 : δ + γ ≤ 1 / 2 := by linarith [min_le_right (ρ / 2) (1 / 2 - δ)]
  have hγR : R * Real.log 2 + 2 * Real.binEntropy (δ + γ) < Real.log 2 := by
    refine hρev ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ0]
    linarith [min_le_left (ρ / 2) (1 / 2 - δ)]
  set D : ℝ := Real.log 2 - R * Real.log 2 - 2 * Real.binEntropy (δ + γ) with hDdef
  have hD : 0 < D := by linarith
  have hR1 : R < 1 := by
    have := Real.binEntropy_nonneg hδ0 (by linarith : δ ≤ 1)
    nlinarith
  have hlim : Filter.Tendsto (fun N : ℕ => 2 * Real.exp (-(γ ^ 2 / 2 * N)) +
      4 * Real.exp (-(D / 2 * N))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_exp_neg_mul (c := γ ^ 2 / 2) (by positivity)).const_mul 2
    have h2 := (tendsto_exp_neg_mul (c := D / 2) (by positivity)).const_mul 4
    simpa using h1.add h2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set s := ⌊δ * N⌋₊
  set t := ⌊(δ + γ) * N⌋₊
  set r := ⌊(1 - R) * N / 2⌋₊
  have hr : (r : ℝ) ≤ (1 - R) * N / 2 := Nat.floor_le (by nlinarith)
  have hr' : (1 - R) * N / 2 < r + 1 := Nat.lt_floor_add_one _
  have h2r : 2 * r ≤ N := by
    have : (2 * r : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  obtain ⟨RX, RZ, hdisj, hRX, hRZ⟩ := exists_disjoint_card h2r
  have hs : (s : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have ht : (t : ℝ) ≤ (δ + γ) * N := Nat.floor_le (by positivity)
  have ht' : (δ + γ) * N < t + 1 := Nat.lt_floor_add_one _
  have hst : s ≤ t := Nat.floor_le_floor (by nlinarith)
  have h2t : 2 * t ≤ N := by
    have : (2 * t : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  refine ⟨t, RX, RZ, hdisj, hst, by omega, ?_, ?_⟩
  · rw [card_keySite hdisj, hRX, hRZ, Nat.cast_sub (by omega)]
    push_cast
    nlinarith
  refine le_trans ?_ (hN₁ N (le_of_max_le_left hN)).le
  rw [hRX, hRZ]
  have hgap : γ * N ≤ ((t + 1 - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    nlinarith
  have hterm1 : Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * N))) ≤
      Real.exp (-(γ ^ 2 / 2 * N)) := by
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ γ * N := by positivity
    nlinarith [mul_self_le_mul_self h0 hgap]
  have hV : (hammingBallCard 2 N t : ℝ) ≤ Real.exp (N * Real.binEntropy (δ + γ)) := by
    refine (hammingBallCard_two_le h2t).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    have htN : (t : ℝ) / N ≤ δ + γ := by rw [div_le_iff₀ hNr]; exact ht
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by positivity, htN.trans (by linarith)⟩
      ⟨by linarith, by linarith⟩ htN
  have h2pow : ((2 : ℝ) ^ r)⁻¹ = Real.exp (-(r * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hterm2 : (hammingBallCard 2 N t : ℝ) * (((2 : ℝ) ^ r)⁻¹ + ((2 : ℝ) ^ r)⁻¹) ≤
      4 * Real.exp (-(D / 2 * N)) := by
    rw [← two_mul, h2pow]
    calc (hammingBallCard 2 N t : ℝ) * (2 * Real.exp (-(r * Real.log 2)))
        ≤ Real.exp (N * Real.binEntropy (δ + γ)) * (2 * Real.exp (-(r * Real.log 2))) :=
          mul_le_mul_of_nonneg_right hV (by positivity)
      _ = 2 * Real.exp (N * Real.binEntropy (δ + γ) - r * Real.log 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ 2 * Real.exp (Real.log 2 - D / 2 * N) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hDdef]
          nlinarith
      _ = 4 * Real.exp (-(D / 2 * N)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
          ring
  linarith

open Classical in
/-- **Prepare-and-measure BB84 is secure at the key rate `1 - 2 H(δ)`, with the public
transcript given to Eve** (Shor-Preskill 2000; one statement combining
`BB84.bb84_prepareMeasure_security_transcript` with the parameter choice of `BB84.keyRate`).
Let `δ < 1/2` be the tolerated error rate, `0 ≤ R < 1 - 2 H₂(δ)` the key rate and `ε > 0`. For
all large `N` there are a decoding threshold `t` and disjoint check sets `R_X`, `R_Z` such that
the key has **at least `R N` bits** and, for **every attack** `Att` of Eve on the `3 N`
transmitted BB84 states (a channel to Bob's qubits and any finite system `E`), with the test
threshold `⌊δ N⌋` there are states `τ ω M` of Eve's system and the public transcript such that
the trace distance between the joint state of the keys, `E` and the transcript and an ideal key
independent of Eve, weighted by the passing probability and averaged over the public roles and
codes, is **at most `ε`**. -/
theorem bb84_prepareMeasure_keyRate_security {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hR0 : 0 ≤ R) (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)), Disjoint RX RZ ∧
      R * N ≤ Fintype.card (KeySite RX RZ) ∧
      ∀ (E : Type) [Fintype E] [Nonempty E]
        (Att : KrausFamily (Fin N × Fin 3 → F2) ((Fin N × Fin 3 → F2) × E)), Att.IsTP →
        ∃ τ : Roles (Fin N) → (Matrix (Fin N) (Fin N) F2)ˣ →
            Matrix (E × Transcript (Fin N) RZ) (E × Transcript (Fin N) RZ) ℂ,
          (∀ ω M, (τ ω M).PosSemidef ∧ (τ ω M).trace = 1) ∧
          ((6 : ℝ) ^ N * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
            ∑ ω : Roles (Fin N), ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ,
              (pmTranscriptState ⌊δ * N⌋₊ t ω M RX RZ Att).trace.re *
              traceDistance
                (((((pmTranscriptState ⌊δ * N⌋₊ t ω M RX RZ Att).trace.re)⁻¹ : ℝ) : ℂ) •
                  pmTranscriptState ⌊δ * N⌋₊ t ω M RX RZ Att)
                (idealKey (KeySite RX RZ → F2) ⊗ₖ τ ω M) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_bb84_params hδ0 hδ hR0 hR (pow_pos hε 2)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, hdisj, hst, hNpos, hkey, hB⟩ := hN₀ N hN
  refine ⟨t, RX, RZ, hdisj, hkey, fun E _ _ Att hAtt => ?_⟩
  obtain ⟨τ, hτ, hb⟩ := bb84_prepareMeasure_security_transcript hAtt hst
    (by rw [Fintype.card_fin]; exact hNpos) RX RZ hdisj
  refine ⟨τ, hτ, ?_⟩
  rw [Fintype.card_fin] at hb
  refine hb.trans ?_
  calc _ ≤ √(ε ^ 2) := Real.sqrt_le_sqrt hB
    _ = ε := Real.sqrt_sq hε.le

/-- The hypotheses of `BB84.bb84_prepareMeasure_keyRate_security` are satisfiable: no tolerated
errors (`δ = 0`) and the key rate `R = 1/2`. -/
theorem keyRate_hyp_half : (1 / 2 : ℝ) * Real.log 2 + 2 * Real.binEntropy 0 < Real.log 2 := by
  have := Real.log_pos one_lt_two
  rw [Real.binEntropy_zero]
  linarith

end Rate

end BB84
