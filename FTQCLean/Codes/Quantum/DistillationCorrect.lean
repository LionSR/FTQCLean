/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationHilbert
import FTQCLean.ForMathlib.Combinatorics.BinomialTail

/-!
# Deterministic 15-to-1 distillation by correction

This file proves that the 15-to-1 distillation of Protocol 13.2, run **with correction instead
of post-selection**, is a deterministic gadget that outputs a perfect magic state whenever at
most one of its 15 input magic states is bad, with an arbitrary bad state. It also shows that
the teleportation-free form (Protocol 13.3 with a correction in place of the post-selection)
admits no such correction.

## Model

The protocol `kraus b s` acts on 15 input magic states (Hilbert space `(Q15 → F2) → ℂ`, one
qubit per point of `𝔽₂⁴ \ 0`) and outputs one qubit:
1. prepare the logical `|+̄⟩` of the `[[15, 1, 3]]` quantum Reed-Muller code (`encoder`);
2. teleport the transversal `T = R_{π/8}` into it with the 15 magic states (transversal CNOT,
   measurement of the magic-state qubits with outcome `b`, and the feed-forward correction
   `diagCorr T b`, the phase gates `S` chosen by `b`);
3. apply the transversal `S†`;
4. measure the four `X`-stabilizer generators (outcome `s`, projector `synProj s`) and correct
   with the phase error `corr s` of weight at most one;
5. decode.

The outcomes are not post-selected: each pair `(b, s)` gives a Kraus operator `kraus b s`.

## Main results

* `sum_star_kraus_mulVec`: the Kraus operators form a channel (`Σ_{b,s} K†K = 1`).
* `kraus_mulVec_magicState`: perfect inputs give `|T⟩` for `s = 0` and nothing otherwise.
* `outVec_of_local`: a diagonal error on at most one code qubit is corrected for every syndrome.
* `kraus_mulVec_of_local` (**the key lemma**), `kraus_mulVec_of_local_env`: if the inputs are
  `T^{⊗15} ξ` with `ξ` depending on at most one coordinate (one arbitrary bad magic state,
  possibly entangled with an environment), then **every** outcome gives a multiple of `|T⟩`.
* `sum_ketBra_kraus_of_local`: the whole channel then outputs exactly `‖·‖² |T⟩⟨T|`.
* `krausFlip_mulVec_of_local`: the same holds when the teleportation record of the bad qubit
  is flipped, so that the wrong phase gate `S^{±1}` is applied (a non-Pauli error).
* `output`, `failProb_le`: on independently twirled inputs with phase-error rate `ε`, the output
  is `(1 - q)|T⟩⟨T| + q Z|T⟩⟨T|Z` with `q ≤ 105 ε²` (two or more faults are needed).
* `vErr_ne_smul_vPerf`, `noGo_decode` (**erratum to the teleportation-free design**): if one
  instead decodes the 15 magic states directly and measures all 14 syndrome qubits (Protocol
  13.3, keeping every syndrome), the perfect inputs already produce random `Z`-syndromes. For
  the `Z`-syndrome of `X_p X_q` with no `X`-syndrome, the perfect inputs and the inputs with
  one phase error on `p + q` leave the non-proportional states `T†|+⟩` and `Z T†|+⟩` on the
  logical qubit. So no injective correction depending on the outcome makes this deterministic,
  even against a single bad input. The proof computes the amplitudes `c₀ ω^{|x|}` of
  `|T⟩^{⊗15}` with weights and signs tabulated by kernel `decide`.

## Restrictions

This is a statement about Hilbert-space Kraus operators of the 15-qubit gadget at level one.
It is not yet connected to the circuit semantics of `FTQCLean.FT.Tower` (no `Op`-level
circuit, no exRec at a level `k ≥ 1`, and no level reduction for a "prepare `|A⟩`" location).

## References

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5.1 (Protocols
13.2 and 13.3, equations (13.20)-(13.26), and the remark that the `Z`-generator results may be
kept "with some additional Clifford group gates") and Section 13.5.2 (Protocol 13.4).

-/

open Finset Matrix

namespace DistillCorrect

open MagicTwirl GateTeleportation DistillationHilbert QRM15

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### The `X`-syndrome of a phase error -/

/-- **The `X`-syndrome of the phase error `Z^e`**: `H e`, with `H` the `4 × 15` Hamming matrix
whose column at the point `p ∈ 𝔽₂⁴ \ 0` is `p`. The `X`-stabilizer generators of the
`[[15, 1, 3]]` code are the rows of `H`, so `syn e` lists the commutation signs of `Z^e` with
them. -/
def syn (e : Q15 → F2) : Fin 4 → F2 := binaryHammingMatrix (Fin 4) *ᵥ e

theorem syn_add (e f : Q15 → F2) : syn (e + f) = syn e + syn f :=
  Matrix.mulVec_add _ _ _

theorem syn_eq_zero_iff {e : Q15 → F2} : syn e = 0 ↔ e ∈ QRM15.C_X.dual := by
  rw [dual_C_X_eq_binaryHammingCode, binaryHammingCode, LinearCode.mem_ofCheck]
  rfl

/-- The syndrome of a phase error on the qubit `p` is the point `p` itself. -/
theorem syn_single (p : Q15) : syn (Pi.single p 1) = p.val := by
  funext i
  simp [syn, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The `X`-stabilizer** `X^{stab a}` of `a ∈ 𝔽₂⁴`: the row combination `a H`, the indicator
of `{p : a · p = 1}`. -/
def stab (a : Fin 4 → F2) : Q15 → F2 := a ᵥ* binaryHammingMatrix (Fin 4)

theorem stab_mem (a : Fin 4 → F2) : stab a ∈ QRM15.C_X := by
  rw [C_X_eq_dual_binaryHammingCode, binaryHammingCode, LinearCode.dual_ofCheck]
  exact LinearCode.vecMul_mem_ofGenerator _ a

theorem stab_dotProduct (a : Fin 4 → F2) (e : Q15 → F2) : stab a ⬝ᵥ e = a ⬝ᵥ syn e :=
  (Matrix.dotProduct_mulVec a _ e).symm

/-- **The correction** for the syndrome `s`: no correction for `s = 0`, and `Z` on the unique
qubit `p = s` with this syndrome otherwise (the Hamming code corrects one error). -/
def corr (s : Fin 4 → F2) : Q15 → F2 := if h : s = 0 then 0 else Pi.single ⟨s, h⟩ 1

theorem syn_corr (s : Fin 4 → F2) : syn (corr s) = s := by
  unfold corr
  split_ifs with h
  · rw [h]
    exact Matrix.mulVec_zero _
  · exact syn_single _

/-- **A single phase error is corrected**: a phase error supported on at most one qubit is the
correction of its syndrome. -/
theorem eq_corr_syn {f : Q15 → F2} {E : Finset Q15} (hE : E.card ≤ 1)
    (hf : ∀ j ∉ E, f j = 0) : f = corr (syn f) := by
  classical
  have : Nonempty Q15 := ⟨⟨fun _ => 1, by decide⟩⟩
  rcases Finset.card_le_one_iff_subset_singleton.1 hE with ⟨j, hj⟩
  have hf' : ∀ i, i ≠ j → f i = 0 := fun i hi => hf i fun h => hi (by simpa using hj h)
  rcases F2.eq_zero_or_eq_one (f j) with h0 | h1
  · have : f = 0 := funext fun i => by
      by_cases hi : i = j
      · rw [hi, h0]; rfl
      · exact hf' i hi
    subst this
    simp [corr, syn]
  · have hfs : f = Pi.single j 1 := funext fun i => by
      by_cases hi : i = j
      · rw [hi, h1, Pi.single_eq_same]
      · rw [hf' i hi, Pi.single_eq_of_ne hi]
    subst hfs
    rw [syn_single]
    simp [corr, j.property]

/-- Over `𝔽₂`, `u + v = 0` exactly when `u = v`. -/
theorem vadd_eq_zero_iff {ι : Type*} (u v : ι → F2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [add_assoc, F2.vec_add_self] using this
  · rintro rfl
    exact F2.vec_add_self _

theorem stab_add (a a' : Fin 4 → F2) : stab (a + a') = stab a + stab a' :=
  Matrix.add_vecMul _ _ _

theorem stab_zero : stab 0 = 0 :=
  Matrix.zero_vecMul _

/-- The characters of `𝔽₂⁴`: `∑_a (-1)^{a · t} = 16 [t = 0]`. -/
theorem sum_sign (t : Fin 4 → F2) :
    ∑ a : Fin 4 → F2, (-1 : ℂ) ^ (a ⬝ᵥ t).val = if t = 0 then 16 else 0 := by
  rw [HierarchyTeleportation.sum_neg_one_pow_dotProduct]
  norm_num

theorem sum_sign' (a : Fin 4 → F2) :
    ∑ t : Fin 4 → F2, (-1 : ℂ) ^ (a ⬝ᵥ t).val = if a = 0 then 16 else 0 := by
  simp_rw [dotProduct_comm a]
  exact sum_sign a

/-! ### The syndrome measurement -/

/-- **The projector onto the `X`-syndrome `s`**: `P_s = 2⁻⁴ ∑_a (-1)^{a · s} X^{stab a}`, the
projector onto the joint eigenspace of the four `X`-stabilizer generators (the rows of `H`) with
the signs `(-1)^{s_i}`. The sixteen projectors `P_s` are the measurement of the `X`-syndrome
(`synProj_conjTranspose`, `synProj_mul_synProj`, `sum_synProj`). -/
noncomputable def synProj (s : Fin 4 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Matrix.of fun y y' => (16 : ℂ)⁻¹ * ∑ a : Fin 4 → F2,
    if y' = y + stab a then (-1 : ℂ) ^ (a ⬝ᵥ s).val else 0

theorem synProj_mulVec_apply (s : Fin 4 → F2) (v : (Q15 → F2) → ℂ) (y : Q15 → F2) :
    (synProj s *ᵥ v) y = (16 : ℂ)⁻¹ * ∑ a, (-1 : ℂ) ^ (a ⬝ᵥ s).val * v (y + stab a) := by
  simp only [synProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- The sign `(-1)^{x · v}` of a phase error on a basis state is real: its square is `1`. -/
theorem sign_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **The syndrome measurement on a phase error of a codeword**: `P_s Z^f w = [H f = s] Z^f w`
for every `w` in the code space. -/
theorem synProj_mulVec_ofZ {w : (Q15 → F2) → ℂ} (hw : w ∈ QRM15.toStabCode.codeSpace)
    (f : Q15 → F2) (s : Fin 4 → F2) :
    synProj s *ᵥ (Pauli.toMatrix (Pauli.ofZ f) *ᵥ w) =
      if syn f = s then Pauli.toMatrix (Pauli.ofZ f) *ᵥ w else 0 := by
  funext y
  rw [synProj_mulVec_apply]
  have hterm : ∀ a : Fin 4 → F2, (-1 : ℂ) ^ (a ⬝ᵥ s).val *
      (Pauli.toMatrix (Pauli.ofZ f) *ᵥ w) (y + stab a) =
        (-1 : ℂ) ^ (a ⬝ᵥ (s + syn f)).val * (Pauli.toMatrix (Pauli.ofZ f) *ᵥ w) y := by
    intro a
    rw [CSSCode.toMatrix_ofZ_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply,
      QRM15.apply_add_of_mem_codeSpace hw (stab_mem a), dotProduct_add, dotProduct_comm f (stab a),
      stab_dotProduct, dotProduct_add, F2.neg_one_pow_val_add,
      F2.neg_one_pow_val_add]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_sign]
  have hiff : s + syn f = 0 ↔ syn f = s := (vadd_eq_zero_iff _ _).trans eq_comm
  by_cases h : syn f = s
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    ring
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
    simp

/-- The syndrome projectors are Hermitian. -/
theorem synProj_conjTranspose (s : Fin 4 → F2) : (synProj s)ᴴ = synProj s := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, synProj, Matrix.of_apply, star_mul', star_sum,
    star_inv₀, star_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hiff : y = y' + stab a ↔ y' = y + stab a := by
    constructor <;> rintro rfl <;> simp [add_assoc, F2.vec_add_self]
  by_cases h : y' = y + stab a
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, star_pow, star_neg, star_one]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h, star_zero]

/-- The range of `P_t` is the eigenspace of `X^{stab a}` with the eigenvalue `(-1)^{a · t}`. -/
theorem synProj_mulVec_apply_add (t : Fin 4 → F2) (v : (Q15 → F2) → ℂ) (y : Q15 → F2)
    (a : Fin 4 → F2) :
    (synProj t *ᵥ v) (y + stab a) = (-1 : ℂ) ^ (a ⬝ᵥ t).val * (synProj t *ᵥ v) y := by
  have key : ∑ a' : Fin 4 → F2, (-1 : ℂ) ^ (a' ⬝ᵥ t).val * v (y + stab a + stab a') =
      ∑ a'' : Fin 4 → F2, (-1 : ℂ) ^ (a ⬝ᵥ t).val * ((-1 : ℂ) ^ (a'' ⬝ᵥ t).val *
        v (y + stab a'')) := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun a' => ?_
    simp only [Equiv.coe_addLeft, stab_add, add_dotProduct, F2.neg_one_pow_val_add,
      ← add_assoc]
    have := sign_mul_self (a ⬝ᵥ t).val
    linear_combination (-(-1 : ℂ) ^ (a' ⬝ᵥ t).val * v (y + stab a + stab a')) * this
  rw [synProj_mulVec_apply, synProj_mulVec_apply, key, ← Finset.mul_sum]
  ring

/-- `P_s P_t = [s = t] P_s`: the syndrome projectors are orthogonal projectors. -/
theorem synProj_mulVec_synProj (s t : Fin 4 → F2) (v : (Q15 → F2) → ℂ) :
    synProj s *ᵥ (synProj t *ᵥ v) = if s = t then synProj s *ᵥ v else 0 := by
  funext y
  rw [synProj_mulVec_apply]
  simp_rw [synProj_mulVec_apply_add, ← mul_assoc, ← F2.neg_one_pow_val_add,
    ← dotProduct_add]
  rw [← Finset.sum_mul, sum_sign]
  by_cases hst : s = t
  · subst hst
    rw [F2.vec_add_self, ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc,
      inv_mul_cancel₀ (by norm_num), one_mul]
  · rw [ite_eq_right fun h => hst ((vadd_eq_zero_iff _ _).1 h), ite_eq_right hst]
    simp

/-- `∑_s P_s = 1`: the syndrome measurement is complete. -/
theorem sum_synProj_mulVec (v : (Q15 → F2) → ℂ) : ∑ s, synProj s *ᵥ v = v := by
  funext y
  rw [Finset.sum_apply]
  simp_rw [synProj_mulVec_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign']
  rw [Finset.sum_eq_single (0 : Fin 4 → F2)]
  · rw [ite_eq_left rfl, stab_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ (by norm_num),
      one_mul]
  · intro a _ ha
    rw [ite_eq_right ha, zero_mul]
  · simp

/-- The squared norm `⟨v|v⟩`. -/
theorem star_synProj_dotProduct (s : Fin 4 → F2) (v : (Q15 → F2) → ℂ) :
    star (synProj s *ᵥ v) ⬝ᵥ (synProj s *ᵥ v) = star v ⬝ᵥ (synProj s *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, synProj_conjTranspose,
    synProj_mulVec_synProj, ite_eq_left rfl]

/-- **The syndrome measurement preserves the norm**: `∑_s ‖P_s v‖² = ‖v‖²`. -/
theorem sum_star_synProj_dotProduct (v : (Q15 → F2) → ℂ) :
    ∑ s, star (synProj s *ᵥ v) ⬝ᵥ (synProj s *ᵥ v) = star v ⬝ᵥ v := by
  simp_rw [star_synProj_dotProduct, ← dotProduct_sum, sum_synProj_mulVec]

/-! ### Phase errors -/

/-- Phase errors compose additively: `Z^c Z^f = Z^{f + c}`. -/
theorem toMatrix_ofZ_mulVec_ofZ (c f : Q15 → F2) (w : (Q15 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ c) *ᵥ (Pauli.toMatrix (Pauli.ofZ f) *ᵥ w) =
      Pauli.toMatrix (Pauli.ofZ (f + c)) *ᵥ w := by
  funext y
  simp only [CSSCode.toMatrix_ofZ_mulVec_apply, add_dotProduct, F2.neg_one_pow_val_add]
  ring

/-- A phase error preserves the norm. -/
theorem star_toMatrix_ofZ_dotProduct (c : Q15 → F2) (w : (Q15 → F2) → ℂ) :
    star (Pauli.toMatrix (Pauli.ofZ c) *ᵥ w) ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ c) *ᵥ w) =
      star w ⬝ᵥ w := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.star_apply, Pi.star_apply, CSSCode.toMatrix_ofZ_mulVec_apply, star_mul', star_pow,
    star_neg, star_one]
  have := sign_mul_self (c ⬝ᵥ y).val
  linear_combination (star (w y) * w y) * this

/-! ### The protocol -/

/-- **Deterministic 15-to-1 distillation by correction**, the Kraus operator of the outcomes
`b` (the `Z` measurements of the 15 magic states in the teleportation) and `s` (the
`X`-syndrome), as a linear map from the register of the 15 magic states to the output qubit:

* the encoded `|+̄⟩ = E |+⟩` of the `[[15, 1, 3]]` code (`attachData`);
* compressed gate teleportation of `R_{π/8}^{⊗ 15}`: transversal `CNOT` from the code block into
  the magic states, `Z` measurement of the magic states with outcome `b`, and the Clifford
  correction `T X^b T† X^b` (a phase gate on the qubits with `b_j = 1`) (`blockCNOT`, `ancProj`,
  `onData (diagCorr _ b)`, `extractData`);
* transversal `R_{-π/4}`, which makes the logical `T̄` out of the logical `T̄†`
  (`transversalSdg`);
* the measurement of the four `X`-stabilizer generators with outcome `s` (`synProj`);
* the **Pauli correction** `Z_{corr s}`: `Z` on the qubit `p = s` when `s ≠ 0` (`corr`);
* decoding (`QRM15.decoder`).

Unlike Protocol 13.2 (`DistillationHilbert.protocol132Kraus`), nothing is post-selected: every
pair of outcomes `(b, s)` is kept, and the Kraus operators form a complete measurement
(`sum_star_kraus_mulVec`). -/
noncomputable def kraus (b : Q15 → F2) (s : Fin 4 → F2) : Matrix F2 (Q15 → F2) ℂ :=
  decoder * Pauli.toMatrix (Pauli.ofZ (corr s)) * synProj s * transversalSdg Q15 *
    extractData b * onData (diagCorr (Clifford.transversalT Q15) b) * ancProj b *
      blockCNOT Q15 * attachData (encoder *ᵥ ketPlus)

theorem kraus_mulVec (b : Q15 → F2) (s : Fin 4 → F2) (φ : (Q15 → F2) → ℂ) :
    kraus b s *ᵥ φ =
      decoder *ᵥ (Pauli.toMatrix (Pauli.ofZ (corr s)) *ᵥ (synProj s *ᵥ
        (transversalSdg Q15 *ᵥ (extractData b *ᵥ
          (onData (diagCorr (Clifford.transversalT Q15) b) *ᵥ (ancProj b *ᵥ
            (blockCNOT Q15 *ᵥ tensorBlock (encoder *ᵥ ketPlus) φ))))))) := by
  simp only [kraus, ← Matrix.mulVec_mulVec, attachData_mulVec]

/-- **The code block after the teleportation and the transversal `R_{-π/4}`**: for the magic
states `T^{⊗ 15} ξ` and the outcome `b`, it is `diag(x ↦ ξ(x + b)) E |T⟩`: the encoded magic state
hit by the diagonal error `ξ(· + b)`, which acts only where `ξ` is not `|+⟩`. -/
theorem sdg_data (b : Q15 → F2) (ξ : (Q15 → F2) → ℂ) :
    transversalSdg Q15 *ᵥ (extractData b *ᵥ
        (onData (diagCorr (Clifford.transversalT Q15) b) *ᵥ (ancProj b *ᵥ
          (blockCNOT Q15 *ᵥ tensorBlock (encoder *ᵥ ketPlus)
            (Clifford.transversalT Q15 *ᵥ ξ))))) =
      Matrix.diagonal (fun x => ξ (x + b)) *ᵥ (encoder *ᵥ magicStateT) := by
  obtain ⟨u, hTu, _⟩ := exists_diagonal_transversalT Q15
  obtain ⟨dS, hSd⟩ := transversalSdg_eq_diagonal Q15
  rw [protocol132_data]
  have h1 : (fun x => ξ (x + b) * (encoder *ᵥ ketPlus) x) =
      Matrix.diagonal (fun x => ξ (x + b)) *ᵥ (encoder *ᵥ ketPlus) := by
    funext x
    rw [Matrix.mulVec_diagonal]
  rw [h1, hTu, diagonal_mulVec_comm u, hSd, diagonal_mulVec_comm dS, ← hSd, ← hTu,
    transversalSdg_mulVec_transversalT_mulVec_plusBar]

/-- The encoded magic state `E |T⟩` is a codeword. -/
theorem encT_mem : encoder *ᵥ magicStateT ∈ QRM15.toStabCode.codeSpace :=
  encoder_mulVec_mem_codeSpace _

/-- **The syndrome measurement and the correction on a phase error of the encoded magic
state**: `Z_{corr s} P_s Z^f E |T⟩ = [H f = s] E Z^{(f + corr s) · 1} |T⟩`. A phase error with the
syndrome `s` is mapped by the correction to a phase error without syndrome, which is the logical
`Z̄^{(f + corr s) · 1}`. -/
theorem corrected_ofZ (f : Q15 → F2) (s : Fin 4 → F2) :
    Pauli.toMatrix (Pauli.ofZ (corr s)) *ᵥ (synProj s *ᵥ
        (Pauli.toMatrix (Pauli.ofZ f) *ᵥ (encoder *ᵥ magicStateT))) =
      if syn f = s then encoder *ᵥ (xzMat 0 ((f + corr s) ⬝ᵥ 1) *ᵥ magicStateT) else 0 := by
  rw [synProj_mulVec_ofZ encT_mem]
  split_ifs with h
  · have hd : f + corr s ∈ QRM15.C_X.dual := by
      rw [← syn_eq_zero_iff, syn_add, syn_corr, h, F2.vec_add_self]
    rw [toMatrix_ofZ_mulVec_ofZ, toMatrix_ofZ_mulVec_encoder_mulVec hd]
  · exact Matrix.mulVec_zero _

/-- The logical vector of the output for a diagonal error `diag(d)` on `E |T⟩`: the phase errors
`Z^f` of the expansion of `diag(d)` with the syndrome `s`, each corrected to
`Z̄^{(f + corr s) · 1}`. -/
noncomputable def outVec (d : (Q15 → F2) → ℂ) (s : Fin 4 → F2) : F2 → ℂ :=
  ∑ f : Q15 → F2, (if syn f = s then zCoeff d f else 0) •
    (xzMat 0 ((f + corr s) ⬝ᵥ 1) *ᵥ magicStateT)

/-- After the correction the code block is the encoded `outVec d s`: it is in the code space. -/
theorem corrected_diagonal (d : (Q15 → F2) → ℂ) (s : Fin 4 → F2) :
    Pauli.toMatrix (Pauli.ofZ (corr s)) *ᵥ (synProj s *ᵥ
        (Matrix.diagonal d *ᵥ (encoder *ᵥ magicStateT))) = encoder *ᵥ outVec d s := by
  rw [diagonal_eq_sum_zCoeff d, Matrix.sum_mulVec, Matrix.mulVec_sum, Matrix.mulVec_sum,
    outVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, corrected_ofZ,
    Matrix.mulVec_smul]
  split_ifs <;> simp

/-- **The output of the protocol on the magic states `T^{⊗ 15} ξ`**: for the outcomes `(b, s)`
it is `outVec (ξ(· + b)) s`. -/
theorem kraus_mulVec_transversalT (b : Q15 → F2) (s : Fin 4 → F2) (ξ : (Q15 → F2) → ℂ) :
    kraus b s *ᵥ (Clifford.transversalT Q15 *ᵥ ξ) = outVec (fun x => ξ (x + b)) s := by
  rw [kraus_mulVec, sdg_data, corrected_diagonal, decoder_mulVec_encoder_mulVec]

/-- The amplitudes of an encoded state: the coset of the logical bit `a` carries `¼ v_a`. -/
theorem encoder_mulVec_apply (v : F2 → ℂ) (a : F2) (y : Fin 4 → F2) :
    (encoder *ᵥ v) (a • 1 + stab y) = (4 : ℂ)⁻¹ * v a := by
  have h : ∀ a', logicalKet a' (a • 1 + stab y) = if a' = a then (4 : ℂ)⁻¹ else 0 := by
    intro a'
    have hsub : (a • 1 + stab y - a' • 1 : Q15 → F2) ∈ QRM15.C_X ↔ a' = a := by
      rw [add_sub_right_comm, Submodule.add_mem_iff_left _ (stab_mem y), ← sub_smul]
      refine ⟨fun h => ?_, fun h => by rw [h, sub_self, zero_smul]; exact zero_mem _⟩
      by_contra hne
      rcases F2.eq_zero_or_eq_one (a - a') with h0 | h1
      · exact hne (sub_eq_zero.1 h0).symm
      · rw [h1, one_smul] at h
        exact one_notMem_C_X h
    rw [logicalKet, Pi.smul_apply, CSSCode.cosetState, smul_eq_mul]
    simp only [hsub, mul_ite, mul_one, mul_zero]
  rw [encoder_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, h, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [mul_comm]

/-- **The output of the protocol in coordinates**: for the magic states `T^{⊗ 15} ξ` and the
outcomes `(b, s)`, the amplitude of the output bit `a` sums `ξ(· + b)` over the coset
`a 1 + C_X` of the logical bit `a`, with the signs of the syndrome `s`. -/
theorem kraus_mulVec_transversalT_apply (b : Q15 → F2) (s : Fin 4 → F2) (ξ : (Q15 → F2) → ℂ)
    (a : F2) :
    (kraus b s *ᵥ (Clifford.transversalT Q15 *ᵥ ξ)) a =
      (-1 : ℂ) ^ (corr s ⬝ᵥ (a • 1)).val * ((16 : ℂ)⁻¹ *
        ∑ y, (-1 : ℂ) ^ (y ⬝ᵥ s).val * ξ (a • 1 + stab y + b)) * magicStateT a := by
  have h := congrFun (corrected_diagonal (fun x => ξ (x + b)) s) (a • 1 + stab 0)
  rw [encoder_mulVec_apply, stab_zero, add_zero, CSSCode.toMatrix_ofZ_mulVec_apply,
    synProj_mulVec_apply] at h
  simp only [Matrix.mulVec_diagonal, encoder_mulVec_apply] at h
  have hsum : ∑ y, (-1 : ℂ) ^ (y ⬝ᵥ s).val *
      (ξ (a • 1 + stab y + b) * ((4 : ℂ)⁻¹ * magicStateT a)) =
      (4 : ℂ)⁻¹ * (∑ y, (-1 : ℂ) ^ (y ⬝ᵥ s).val * ξ (a • 1 + stab y + b)) * magicStateT a := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsum] at h
  rw [kraus_mulVec_transversalT]
  linear_combination (-4 : ℂ) * h

/-- **A diagonal error on at most one qubit of the code block is corrected, for every
syndrome.** If `d` depends only on the coordinates in a set `E` of at most one qubit, the
corrected output `outVec d s` is a multiple of `|T⟩` for every syndrome `s`: `diag(d)` is a
combination of `1` and `Z_j` (`DistillationHilbert.zCoeff_eq_zero`), the syndrome measurement
selects one of them, and the correction undoes `Z_j`. -/
theorem outVec_of_local (s : Fin 4 → F2) {E : Finset Q15} (hE : E.card ≤ 1)
    {d : (Q15 → F2) → ℂ} (hd : ∀ x x' : Q15 → F2, (∀ j ∈ E, x j = x' j) → d x = d x') :
    ∃ c : ℂ, outVec d s = c • magicStateT := by
  classical
  refine ⟨∑ f : Q15 → F2, if syn f = s then zCoeff d f else 0, ?_⟩
  rw [outVec, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : syn f = s
  · rw [ite_eq_left hf]
    by_cases hsupp : ∀ j ∉ E, f j = 0
    · have hfc : f + corr s = 0 := by
        rw [← hf, ← eq_corr_syn hE hsupp, F2.vec_add_self]
      rw [hfc, zero_dotProduct, xzMat_zero_zero, Matrix.one_mulVec]
    · push Not at hsupp
      obtain ⟨j, hj, hfj⟩ := hsupp
      rw [zCoeff_eq_zero hd hj hfj, zero_smul, zero_smul]
  · rw [ite_eq_right hf, zero_smul, zero_smul]

/-- **The key lemma: one arbitrary bad magic state is corrected, for every outcome.** If the
magic states are `T^{⊗ 15} ξ` with `ξ` depending only on the coordinates in a set `E` of at most
one qubit (the 14 other magic states are perfect, the one in `E` is an arbitrary state, not
necessarily a Pauli image of `|T⟩`), then for every teleportation outcome `b` and every
syndrome `s` the corrected output is a multiple of the perfect magic state `|T⟩`. The bad state
teleports to a diagonal error on one qubit (`DistillationHilbert.teleport_error_local`), which
`outVec_of_local` corrects. -/
theorem kraus_mulVec_of_local (b : Q15 → F2) (s : Fin 4 → F2) {E : Finset Q15}
    (hE : E.card ≤ 1) {ξ : (Q15 → F2) → ℂ}
    (hξ : ∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') :
    ∃ c : ℂ, kraus b s *ᵥ (Clifford.transversalT Q15 *ᵥ ξ) = c • magicStateT := by
  rw [kraus_mulVec_transversalT]
  exact outVec_of_local s hE fun x x' h => hξ _ _ fun j hj => by simp [h j hj]

/-- **The key lemma with an environment.** If the 15 magic states are entangled with an
environment `R` (the state `∑_r |r⟩ ⊗ T^{⊗ 15} Φ_r`), and in every branch `r` only the magic
state in `E`, `|E| ≤ 1`, deviates from `|T⟩`, then for every outcome the corrected output is
`|T⟩ ⊗ ∑_r c_r |r⟩`: exactly the perfect magic state, in a product with the environment. -/
theorem kraus_mulVec_of_local_env {R : Type*} (b : Q15 → F2) (s : Fin 4 → F2) {E : Finset Q15}
    (hE : E.card ≤ 1) {Φ : R → (Q15 → F2) → ℂ}
    (hΦ : ∀ r, ∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → Φ r y = Φ r y') :
    ∃ c : R → ℂ, ∀ r, kraus b s *ᵥ (Clifford.transversalT Q15 *ᵥ Φ r) = c r • magicStateT :=
  ⟨fun r => (kraus_mulVec_of_local b s hE (hΦ r)).choose,
    fun r => (kraus_mulVec_of_local b s hE (hΦ r)).choose_spec⟩

/-! ### A flipped teleportation record is corrected -/

/-- The phases of `R_{π/8} = diag(gT 0, gT 1)`. -/
noncomputable def gT (a : F2) : ℂ := Qubit.rot (Real.pi / 8) a a

theorem star_gT_mul (a : F2) : star (gT a) * gT a = 1 := by
  have h := congrFun (congrFun (rot_mul_rot_neg (Real.pi / 8)) a) a
  rw [← rot_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single a] at h
  · rw [Matrix.one_apply_eq, Matrix.conjTranspose_apply] at h
    rw [gT, mul_comm]
    exact h
  · intro c _ hc
    rw [Qubit.rot, Matrix.diagonal_apply_ne _ (Ne.symm hc), zero_mul]
  · simp

/-- `R_{π/8}^{⊗ 15}` is the diagonal matrix of the products of the single-qubit phases. -/
theorem transversalT_eq_prod :
    Clifford.transversalT Q15 = Matrix.diagonal fun x => ∏ p, gT (x p) := by
  ext t s
  rw [Clifford.transversalT, Matrix.piKron_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, t p ≠ s p := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ p)
      (by rw [Qubit.rot, Matrix.diagonal_apply_ne _ hp])

/-- **Deterministic distillation with a flipped teleportation record**: the Kraus operator of
`kraus b s`, except that the teleportation correction of the qubit `j` is chosen on the wrong
outcome `b_j + 1` (a fault flipping the record that controls the phase-gate correction, which is
a non-Pauli error). -/
noncomputable def krausFlip (b : Q15 → F2) (j : Q15) (s : Fin 4 → F2) :
    Matrix F2 (Q15 → F2) ℂ :=
  decoder * Pauli.toMatrix (Pauli.ofZ (corr s)) * synProj s * transversalSdg Q15 *
    extractData b * onData (diagCorr (Clifford.transversalT Q15) (b + Pi.single j 1)) *
      ancProj b * blockCNOT Q15 * attachData (encoder *ᵥ ketPlus)

theorem onData_diagonal_mulVec_tensorBlock (r : (Q15 → F2) → ℂ) (χ φ : (Q15 → F2) → ℂ) :
    onData (Matrix.diagonal r) *ᵥ tensorBlock χ φ = tensorBlock (Matrix.diagonal r *ᵥ χ) φ := by
  funext t
  rw [onData_diagonal, Matrix.mulVec_diagonal, tensorBlock, tensorBlock, Matrix.mulVec_diagonal]
  ring

/-- **A flipped teleportation record is corrected.** If the magic states are `T^{⊗ 15} ξ` with
`ξ` depending only on the coordinate `j` (all magic states perfect except possibly the one of
`j`), and the correction of the qubit `j` is chosen on the flipped record, the output is still a
multiple of `|T⟩` for every outcome. The wrong correction is the phase gate `S^{±1}` on the
qubit `j` of the code block: a diagonal, non-Pauli error on one qubit, which the distillation
corrects (`outVec_of_local`). -/
theorem krausFlip_mulVec_of_local (b : Q15 → F2) (j : Q15) (s : Fin 4 → F2)
    {ξ : (Q15 → F2) → ℂ} (hξ : ∀ y y' : Q15 → F2, y j = y' j → ξ y = ξ y') :
    ∃ c : ℂ, krausFlip b j s *ᵥ (Clifford.transversalT Q15 *ᵥ ξ) = c • magicStateT := by
  classical
  set u : (Q15 → F2) → ℂ := fun x => ∏ p, gT (x p)
  have hTu : Clifford.transversalT Q15 = Matrix.diagonal u := transversalT_eq_prod
  have hu : ∀ x, star (u x) * u x = 1 := fun x => by
    simp only [u, star_prod, ← Finset.prod_mul_distrib, star_gT_mul, Finset.prod_const_one]
  set r : (Q15 → F2) → ℂ := fun x => star (u (x + (b + Pi.single j 1))) * u (x + b)
  have hr : ∀ x, r x = star (gT ((x + b) j + 1)) * gT ((x + b) j) := by
    intro x
    simp only [r, u, star_prod, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single j]
    · simp [← add_assoc]
    · intro p _ hp
      rw [← add_assoc, Pi.add_apply (x + b), Pi.single_eq_of_ne hp, add_zero, star_gT_mul]
    · simp
  have hcorr : diagCorr (Matrix.diagonal u) (b + Pi.single j 1) =
      Matrix.diagonal r * diagCorr (Matrix.diagonal u) b := by
    rw [diagCorr_eq_diagonal, diagCorr_eq_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg _ ?_
    funext x
    have := hu (x + b)
    simp only [r]
    linear_combination (-(u x * star (u (x + (b + Pi.single j 1))))) * this
  obtain ⟨dS, hSd⟩ := transversalSdg_eq_diagonal Q15
  have hdata : extractData b *ᵥ (onData (diagCorr (Clifford.transversalT Q15)
      (b + Pi.single j 1)) *ᵥ (ancProj b *ᵥ (blockCNOT Q15 *ᵥ
        tensorBlock (encoder *ᵥ ketPlus) (Clifford.transversalT Q15 *ᵥ ξ)))) =
      Matrix.diagonal r *ᵥ (Clifford.transversalT Q15 *ᵥ
        (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ (encoder *ᵥ ketPlus))) := by
    rw [hTu, hcorr, onData_mul, ← Matrix.mulVec_mulVec, teleport_diagonal_mulVec hu,
      onData_diagonal_mulVec_tensorBlock, extractData_tensorBlock]
    refine congrArg _ (congrArg _ ?_)
    funext x
    rw [Matrix.mulVec_diagonal]
  have hmid : transversalSdg Q15 *ᵥ (Matrix.diagonal r *ᵥ (Clifford.transversalT Q15 *ᵥ
      (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ (encoder *ᵥ ketPlus)))) =
        Matrix.diagonal (fun x => r x * ξ (x + b)) *ᵥ (encoder *ᵥ magicStateT) := by
    rw [hTu, diagonal_mulVec_comm u (fun x => ξ (x + b)), hSd, diagonal_mulVec_comm dS r,
      diagonal_mulVec_comm dS (fun x => ξ (x + b)), ← hSd, ← hTu,
      transversalSdg_mulVec_transversalT_mulVec_plusBar, Matrix.mulVec_mulVec,
      Matrix.diagonal_mul_diagonal]
  simp only [krausFlip, ← Matrix.mulVec_mulVec, attachData_mulVec]
  rw [hdata, hmid, corrected_diagonal, decoder_mulVec_encoder_mulVec]
  refine outVec_of_local s (E := {j}) (by simp) fun x x' h => ?_
  have hj : x j = x' j := h j (Finset.mem_singleton_self j)
  rw [hr, hr, Pi.add_apply, Pi.add_apply, hj, hξ (x + b) (x' + b) (by simp [hj])]

/-- **The protocol on phase errors**: for the magic states `Z^e |T⟩^{⊗ 15}` the output of the
outcomes `(b, s)` is `0` unless `s` is the syndrome of `e`, and then
`(-1)^{e · b} 2^{-15/2} Z^{(e + corr s) · 1} |T⟩`: the perfect magic state when the correction of
the syndrome of `e` completes `e` to a `Z`-stabilizer, and `Z|T⟩` when it completes it to the
logical `Z̄`. -/
theorem kraus_mulVec_ofZ (b e : Q15 → F2) (s : Fin 4 → F2) :
    kraus b s *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      if syn e = s then
        ((-1 : ℂ) ^ (e ⬝ᵥ b).val * telNorm Q15) • (xzMat 0 ((e + corr s) ⬝ᵥ 1) *ᵥ magicStateT)
      else 0 := by
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT Q15
  obtain ⟨dS, hSd⟩ := transversalSdg_eq_diagonal Q15
  have hmid : transversalSdg Q15 *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
      (Clifford.transversalT Q15 *ᵥ (encoder *ᵥ ketPlus))) =
        Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ magicStateT) := by
    rw [hSd, diagonal_mulVec_ofZ_comm, ← hSd, transversalSdg_mulVec_transversalT_mulVec_plusBar]
  rw [kraus_mulVec, hTu, teleport_ofZ hu, ← hTu, Matrix.mulVec_smul, extractData_tensorBlock,
    Matrix.mulVec_smul, hmid, Matrix.mulVec_smul, Matrix.mulVec_smul, corrected_ofZ]
  split_ifs
  · rw [Matrix.mulVec_smul, decoder_mulVec_encoder_mulVec]
  · rw [smul_zero, Matrix.mulVec_zero]

/-- **Perfect magic states give the trivial syndrome and the perfect output**: on
`|T⟩^{⊗ 15}` every outcome with `s ≠ 0` has amplitude `0`, and the outcome `(b, 0)` gives
`2^{-15/2} |T⟩`. -/
theorem kraus_mulVec_magicState (b : Q15 → F2) (s : Fin 4 → F2) :
    kraus b s *ᵥ magicState (Clifford.transversalT Q15) =
      if s = 0 then telNorm Q15 • magicStateT else 0 := by
  have h := kraus_mulVec_ofZ b 0 s
  have hZ : Pauli.toMatrix (Pauli.ofZ (0 : Q15 → F2)) = 1 := by
    rw [CSSCode.toMatrix_ofZ_eq_diagonal]
    simp
  have hsyn : syn 0 = 0 := Matrix.mulVec_zero _
  rw [hZ, Matrix.one_mulVec, hsyn] at h
  rw [h]
  by_cases hs : s = 0
  · subst hs
    have hc : corr 0 = 0 := by simp [corr]
    rw [ite_eq_left rfl, ite_eq_left rfl, hc, zero_add, zero_dotProduct, zero_dotProduct,
      xzMat_zero_zero, Matrix.one_mulVec]
    simp
  · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs]

/-! ### The protocol is deterministic -/

/-- The encoder is an isometry. -/
theorem star_encoder_dotProduct (v : F2 → ℂ) :
    star (encoder *ᵥ v) ⬝ᵥ (encoder *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  change star v ⬝ᵥ ((decoder * encoder) *ᵥ v) = _
  rw [decoder_mul_encoder, Matrix.one_mulVec]

/-- **The protocol is deterministic** (trace preserving): for every state `φ` of the 15 magic
states, `∑_{b, s} ‖K_{b, s} φ‖² = ‖φ‖²`. The outcome probabilities of every input sum to `1`;
nothing is post-selected. -/
theorem sum_star_kraus_mulVec (φ : (Q15 → F2) → ℂ) :
    ∑ b, ∑ s, star (kraus b s *ᵥ φ) ⬝ᵥ (kraus b s *ᵥ φ) = star φ ⬝ᵥ φ := by
  have hU := Clifford.transversalT_mem_unitaryGroup (ι := Q15)
  set T := Clifford.transversalT Q15
  set ξ := Tᴴ *ᵥ φ
  have hφ : φ = T *ᵥ ξ := by
    rw [Matrix.mulVec_mulVec]
    change φ = (T * star T) *ᵥ φ
    rw [Unitary.mul_star_self_of_mem hU, Matrix.one_mulVec]
  set w := encoder *ᵥ magicStateT
  have hw : star w ⬝ᵥ w = 1 := by
    rw [star_encoder_dotProduct, star_magicStateT_dotProduct]
  have hb : ∀ b, ∑ s, star (kraus b s *ᵥ φ) ⬝ᵥ (kraus b s *ᵥ φ) =
      star (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ w) ⬝ᵥ
        (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ w) := by
    intro b
    rw [← sum_star_synProj_dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφ, kraus_mulVec_transversalT, ← star_encoder_dotProduct, ← corrected_diagonal,
      star_toMatrix_ofZ_dotProduct]
  simp_rw [hb]
  have hsum : ∀ b, star (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ w) ⬝ᵥ
      (Matrix.diagonal (fun x => ξ (x + b)) *ᵥ w) =
        ∑ x, star (w x) * w x * (star (ξ (x + b)) * ξ (x + b)) := by
    intro b
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_mul']
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hsum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Q15 → F2, ∑ b : Q15 → F2, star (w x) * w x *
      (star (ξ (x + b)) * ξ (x + b)) = star (w x) * w x * (star ξ ⬝ᵥ ξ) := by
    intro x
    rw [← Finset.mul_sum, dotProduct]
    exact congrArg _ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b => rfl)
  simp_rw [hinner]
  have hξφ : star φ ⬝ᵥ φ = star ξ ⬝ᵥ ξ := by
    conv_lhs => rw [hφ]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.one_mulVec]
  rw [← Finset.sum_mul]
  change (star w ⬝ᵥ w) * _ = _
  rw [hw, one_mul, hξφ]

/-- **The distillation channel outputs exactly `|T⟩⟨T|` on every input with at most one bad
magic state.** For the magic states `T^{⊗ 15} ξ`, `ξ` depending only on the coordinates in a set
of at most one qubit, the output of the protocol summed over all outcomes is
`‖T^{⊗ 15} ξ‖² |T⟩⟨T|`: the perfect magic state with probability one (`kraus_mulVec_of_local`
for every outcome, `sum_star_kraus_mulVec` for the total weight). -/
theorem sum_ketBra_kraus_of_local {E : Finset Q15} (hE : E.card ≤ 1) {ξ : (Q15 → F2) → ℂ}
    (hξ : ∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') :
    ∑ b, ∑ s, ketBra (kraus b s *ᵥ (Clifford.transversalT Q15 *ᵥ ξ)) =
      (star (Clifford.transversalT Q15 *ᵥ ξ) ⬝ᵥ (Clifford.transversalT Q15 *ᵥ ξ)) •
        ketBra magicStateT := by
  choose c hc using fun b s => kraus_mulVec_of_local b s hE hξ
  rw [← sum_star_kraus_mulVec]
  simp_rw [hc, ketBra_smul, star_smul, smul_dotProduct, dotProduct_smul,
    star_magicStateT_dotProduct, smul_eq_mul, mul_one, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]

/-! ### Twirled noisy inputs -/

/-- The output of the protocol for the magic states `Z^e |T⟩^{⊗ 15}`, summed over all
outcomes: `|T⟩⟨T|` when `e` plus the correction of its syndrome is a `Z`-stabilizer, `Z|T⟩⟨T|Z`
when it is the logical `Z̄`. -/
theorem sum_kraus_ketBra_ofZ (e : Q15 → F2) :
    ∑ b, ∑ s, ketBra (kraus b s *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) =
      if (e + corr (syn e)) ⬝ᵥ 1 = 0 then ketBra magicStateT else ketBra magicStateTPerp := by
  simp_rw [kraus_mulVec_ofZ]
  simp only [apply_ite ketBra, ketBra_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ketBra_smul, neg_one_pow_mul_star]
  rw [← Finset.sum_smul, sum_telNorm_mul_star, one_smul, ketBra_xzMat_magicStateT]

/-- **The failure probability of the protocol** under independent phase errors of rate `ε`:
the weight of the patterns `e` that the correction of their syndrome completes to the logical
`Z̄`. -/
noncomputable def failProb (ε : ℝ) : ℝ :=
  ∑ Φ : Finset Q15, if (QRM15.faultVec Φ + corr (syn (QRM15.faultVec Φ))) ⬝ᵥ 1 = 0 then 0
    else faultWeight (fun _ => ε) Φ

/-- **The output on twirled noisy magic states.** If each of the 15 input magic states is a
copy of a state `ρ` (trace `1`) of fidelity `⟨T|ρ|T⟩ = 1 - ε`, twirled by `{1, X R_{π/4}†}`, the
output of the protocol summed over all outcomes is `(1 - q) |T⟩⟨T| + q Z|T⟩⟨T|Z` with
`q = failProb ε`: a state of trace `1` (nothing is discarded) whose error is `failProb ε`. -/
theorem output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    ∑ b, ∑ s, kraus b s * Matrix.piKron (fun _ : Q15 => twirlT ρ) * (kraus b s)ᴴ =
      ((1 - failProb ε : ℝ) : ℂ) • ketBra magicStateT +
        (failProb ε : ℂ) • ketBra magicStateTPerp := by
  classical
  have hK : ∀ b s, kraus b s * Matrix.piKron (fun _ : Q15 => twirlT ρ) * (kraus b s)ᴴ =
      ∑ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) •
        ketBra (kraus b s *ᵥ (Pauli.toMatrix (Pauli.ofZ (QRM15.faultVec Φ)) *ᵥ
          magicState (Clifford.transversalT Q15))) := fun b s => by
    rw [piKron_twirlT_eq_sum_ketBra hρ hε, mul_sum_ketBra_mul]
  simp_rw [hK]
  have hswap : ∀ b : Q15 → F2, ∑ s : Fin 4 → F2, ∑ Φ : Finset Q15,
      (faultWeight (fun _ => ε) Φ : ℂ) • ketBra (kraus b s *ᵥ
        (Pauli.toMatrix (Pauli.ofZ (QRM15.faultVec Φ)) *ᵥ
          magicState (Clifford.transversalT Q15))) =
      ∑ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) • ∑ s, ketBra (kraus b s *ᵥ
        (Pauli.toMatrix (Pauli.ofZ (QRM15.faultVec Φ)) *ᵥ
          magicState (Clifford.transversalT Q15))) := fun b => by
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_kraus_ketBra_ofZ]
  have hsplit : ∀ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) •
      (if (QRM15.faultVec Φ + corr (syn (QRM15.faultVec Φ))) ⬝ᵥ 1 = 0 then
        ketBra magicStateT else ketBra magicStateTPerp) =
      ((faultWeight (fun _ => ε) Φ -
          (if (QRM15.faultVec Φ + corr (syn (QRM15.faultVec Φ))) ⬝ᵥ 1 = 0 then 0
            else faultWeight (fun _ => ε) Φ) : ℝ) : ℂ) • ketBra magicStateT +
        ((if (QRM15.faultVec Φ + corr (syn (QRM15.faultVec Φ))) ⬝ᵥ 1 = 0 then 0
            else faultWeight (fun _ => ε) Φ : ℝ) : ℂ) • ketBra magicStateTPerp := by
    intro Φ
    split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, failProb]
  push_cast
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ Φ, ((faultWeight (fun _ : Q15 => ε) Φ : ℝ) : ℂ) = 1 := by
    exact_mod_cast sum_faultWeight (fun _ : Q15 => ε)
  rw [h1]

/-- **One error is always corrected**: a pattern of at most one phase error never fails. -/
theorem good_of_card_le_one {Φ : Finset Q15} (hΦ : Φ.card ≤ 1) :
    (QRM15.faultVec Φ + corr (syn (QRM15.faultVec Φ))) ⬝ᵥ 1 = 0 := by
  have h : QRM15.faultVec Φ = corr (syn (QRM15.faultVec Φ)) :=
    eq_corr_syn hΦ fun j hj => by simp [QRM15.faultVec, hj]
  rw [← h, F2.vec_add_self, zero_dotProduct]

/-- The probability of more than one error among the 15 magic states. -/
theorem sum_faultWeight_one_lt (ε : ℝ) :
    ∑ Φ : Finset Q15 with 1 < Φ.card, faultWeight (fun _ => ε) Φ =
      ∑ j ∈ Icc (1 + 1) 15, (Nat.choose 15 j : ℝ) * ε ^ j * (1 - ε) ^ (15 - j) := by
  have hw : ∀ Φ : Finset Q15, faultWeight (fun _ => ε) Φ = ε ^ Φ.card * (1 - ε) ^ (15 - Φ.card) :=
    fun Φ => by rw [faultWeight, prod_const, prod_const, card_compl, QRM15.card]
  rw [sum_filter, ← powerset_univ]
  simp_rw [hw]
  rw [sum_powerset_apply_card (f := fun j => if 1 < j then ε ^ j * (1 - ε) ^ (15 - j) else 0),
    card_univ, QRM15.card]
  simp only [smul_ite, smul_zero, nsmul_eq_mul]
  rw [← sum_filter]
  have hI : (range (15 + 1)).filter (fun j => 1 < j) = Icc (1 + 1) 15 := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hI]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

/-- **The failure probability is at most `105 ε²`**: one round of deterministic distillation by
correction turns magic states of error `ε` into a magic state of error at most
`C(15, 2) ε² = 105 ε²`, with no post-selection (Protocol 13.2 with post-selection reaches
`35 ε³` at acceptance probability `< 1`). -/
theorem failProb_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : failProb ε ≤ 105 * ε ^ 2 := by
  classical
  calc failProb ε ≤ ∑ Φ : Finset Q15 with 1 < Φ.card, faultWeight (fun _ => ε) Φ := by
        rw [failProb, sum_filter]
        refine Finset.sum_le_sum fun Φ _ => ?_
        by_cases hΦ : 1 < Φ.card
        · rw [ite_eq_left hΦ]
          split_ifs
          · exact faultWeight_nonneg (fun _ => h0) (fun _ => h1) Φ
          · exact le_rfl
        · rw [ite_eq_left (good_of_card_le_one (not_lt.1 hΦ)), ite_eq_right hΦ]
    _ = ∑ j ∈ Icc (1 + 1) 15, (Nat.choose 15 j : ℝ) * ε ^ j * (1 - ε) ^ (15 - j) :=
        sum_faultWeight_one_lt ε
    _ ≤ (Nat.choose 15 (1 + 1) : ℝ) * ε ^ (1 + 1) := binomial_tail_le 15 1 h0 h1
    _ = 105 * ε ^ 2 := by norm_num [Nat.choose]

theorem failProb_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ failProb ε :=
  Finset.sum_nonneg fun Φ _ => by
    split_ifs
    · exact le_rfl
    · exact faultWeight_nonneg (fun _ => h0) (fun _ => h1) Φ

/-! ### Without teleportation, no correction works -/

section NoGo

/-- The binary digits of `n < 16`. -/
def bits (n : Fin 16) : Fin 4 → F2 := fun i => ((n.val / 2 ^ i.val : ℕ) : F2)

theorem bits_injective : Function.Injective bits := by
  unfold Function.Injective
  decide +kernel

theorem bits_bijective : Function.Bijective bits :=
  (Fintype.bijective_iff_injective_and_card bits).2 ⟨bits_injective, by simp⟩

theorem bits_succ_ne : ∀ k : Fin 15, bits k.succ ≠ 0 := by decide +kernel

/-- An enumeration of the 15 qubits. -/
def pt (k : Fin 15) : Q15 := ⟨bits k.succ, bits_succ_ne k⟩

theorem pt_bijective : Function.Bijective pt :=
  (Fintype.bijective_iff_injective_and_card pt).2
    ⟨fun k k' h => Fin.succ_injective _ (bits_injective (congrArg Subtype.val h)),
      by rw [QRM15.card, Fintype.card_fin]⟩

theorem hammingNorm_eq_card (v : Q15 → F2) :
    hammingNorm v = (univ.filter fun k : Fin 15 => v (pt k) ≠ 0).card := by
  rw [hammingNorm]
  symm
  refine Finset.card_bij (fun k _ => pt k) (fun k hk => by simpa using hk)
    (fun k _ k' _ h => pt_bijective.1 h) fun p hp => ?_
  obtain ⟨k, rfl⟩ := pt_bijective.2 p
  exact ⟨k, by simpa using hp, rfl⟩

/-- The pattern `X_p X_q` of the two qubits `p = (0, 0, 0, 1)`, `q = (0, 0, 1, 0)`. -/
def y0 : Q15 → F2 := fun p => if p.val = ![0, 0, 0, 1] ∨ p.val = ![0, 0, 1, 0] then 1 else 0

/-- The third qubit `p + q = (0, 0, 1, 1)` of the line through `p` and `q`. -/
def j0 : Q15 := ⟨![0, 0, 1, 1], by decide⟩

/-- The weights `|y0 + stab a|`. -/
def wA : Fin 16 → ℕ := ![2, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6]

/-- The weights `|y0 + 1 + stab a|`. -/
def wB : Fin 16 → ℕ := ![13, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9]

theorem hammingNorm_wA (n : Fin 16) : hammingNorm (y0 + stab (bits n)) = wA n := by
  rw [hammingNorm_eq_card]
  revert n
  decide +kernel

theorem hammingNorm_wB (n : Fin 16) : hammingNorm (y0 + 1 + stab (bits n)) = wB n := by
  rw [hammingNorm_eq_card]
  revert n
  decide +kernel

/-- The bits of `y0 + stab a` at `j0`. -/
def sA : Fin 16 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

/-- The bits of `y0 + 1 + stab a` at `j0`. -/
def sB : Fin 16 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

theorem val_sA (n : Fin 16) : ((y0 + stab (bits n)) j0).val = sA n := by
  revert n
  decide +kernel

theorem val_sB (n : Fin 16) : ((y0 + 1 + stab (bits n)) j0).val = sB n := by
  revert n
  decide +kernel

open Classical in
/-- **The projector onto the `Z`-syndrome of `X^y`**: the diagonal projector onto the basis
states `x` with `x + y ∈ C_Z⊥`, the joint eigenspace of the ten `Z`-stabilizer generators with
the signs of `X^y`. -/
noncomputable def zSynProj (y : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Matrix.diagonal fun x => if x + y ∈ QRM15.C_Z.dual then 1 else 0

/-- `ω = e^{iπ/4}`. -/
noncomputable def ω : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

theorem ω_pow_four : ω ^ 4 = -1 := by
  rw [ω, ← Complex.exp_natCast_mul]
  push_cast
  rw [show 4 * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

theorem ω_ne_zero : ω ≠ 0 := Complex.exp_ne_zero _

/-- The amplitudes of `|T⟩^{⊗ 15}`: `c₀ ω^{|x|}`. -/
noncomputable def c0 : ℂ :=
  Complex.exp (-(15 : ℂ) * (Real.pi / 8) * Complex.I) * telNorm Q15

theorem c0_ne_zero : c0 ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero ?_)
  have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card Q15) := Real.sqrt_pos.2 (by positivity)
  exact_mod_cast this.ne'

theorem magicState_apply (x : Q15 → F2) :
    magicState (Clifford.transversalT Q15) x = c0 * ω ^ hammingNorm x := by
  rw [magicState, Clifford.transversalT_eq_diagonal, Matrix.mulVec_diagonal, plusState_apply,
    QRM15.card, c0, ω, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem mem_dual_C_Z_of_mem_C_X {x : Q15 → F2} (hx : x ∈ QRM15.C_X) : x ∈ QRM15.C_Z.dual :=
  LinearCode.mem_dual.2 fun z hz => by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 (QRM15.C_Z_le_C_X_dual hz) x hx

/-- The state after the measurement of the syndrome `(X^{y0}, 0)` (no `X`-syndrome), on the
perfect magic states. -/
noncomputable def vPerf : (Q15 → F2) → ℂ :=
  synProj 0 *ᵥ (zSynProj y0 *ᵥ magicState (Clifford.transversalT Q15))

/-- The same on the magic states with a phase error on `j0`. -/
noncomputable def vErr : (Q15 → F2) → ℂ :=
  synProj 0 *ᵥ (zSynProj y0 *ᵥ
    (Pauli.toMatrix (Pauli.ofZ (Pi.single j0 1)) *ᵥ magicState (Clifford.transversalT Q15)))

theorem zSyn_one (x : Q15 → F2) (hx : x + y0 ∈ QRM15.C_Z.dual) (v : (Q15 → F2) → ℂ) :
    (zSynProj y0 *ᵥ v) x = v x := by
  classical
  rw [zSynProj, Matrix.mulVec_diagonal]
  simp [hx]

theorem y0_add_stab_add_mem (a : Fin 4 → F2) : y0 + stab a + y0 ∈ QRM15.C_Z.dual := by
  rw [add_comm y0, add_assoc, F2.vec_add_self, add_zero]
  exact mem_dual_C_Z_of_mem_C_X (stab_mem a)

theorem y0_one_add_stab_add_mem (a : Fin 4 → F2) : y0 + 1 + stab a + y0 ∈ QRM15.C_Z.dual := by
  rw [show y0 + 1 + stab a + y0 = 1 + stab a + (y0 + y0) by abel, F2.vec_add_self, add_zero]
  exact QRM15.C_Z.dual.add_mem QRM15.one_mem_dual_C_Z (mem_dual_C_Z_of_mem_C_X (stab_mem a))

theorem sum_bits (F : (Fin 4 → F2) → ℂ) : ∑ a, F a = ∑ n : Fin 16, F (bits n) :=
  (Fintype.sum_bijective bits bits_bijective _ _ fun _ => rfl).symm

theorem ω_pows : ω ^ 5 = -ω ∧ ω ^ 6 = -ω ^ 2 ∧ ω ^ 7 = -ω ^ 3 ∧ ω ^ 8 = 1 ∧ ω ^ 9 = ω ∧
    ω ^ 10 = ω ^ 2 ∧ ω ^ 13 = -ω := by
  have h := ω_pow_four
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [linear_combination ω * h; linear_combination ω ^ 2 * h; linear_combination ω ^ 3 * h;
      linear_combination (ω ^ 4 - 1) * h; linear_combination (ω ^ 5 - ω) * h;
      linear_combination (ω ^ 6 - ω ^ 2) * h; linear_combination (ω ^ 9 - ω ^ 5 + ω) * h]

theorem vPerf_y0 : vPerf y0 = c0 / 2 := by
  rw [vPerf, synProj_mulVec_apply]
  simp_rw [dotProduct_zero, show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
  simp_rw [fun a => zSyn_one _ (y0_add_stab_add_mem a), magicState_apply]
  rw [sum_bits]
  simp_rw [hammingNorm_wA]
  obtain ⟨h5, h6, h7, h8, h9, h10, h13⟩ := ω_pows
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wA, Matrix.cons_val_zero,
    Matrix.cons_val_succ, h6, h8, h10]
  ring

theorem vPerf_y0_one : vPerf (y0 + 1) = -(c0 * ω ^ 3) / 2 := by
  rw [vPerf, synProj_mulVec_apply]
  simp_rw [dotProduct_zero, show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
  simp_rw [fun a => zSyn_one _ (y0_one_add_stab_add_mem a), magicState_apply]
  rw [sum_bits]
  simp_rw [hammingNorm_wB]
  obtain ⟨h5, h6, h7, h8, h9, h10, h13⟩ := ω_pows
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wB, Matrix.cons_val_zero,
    Matrix.cons_val_succ, h5, h7, h9, h13]
  ring

theorem toMatrix_ofZ_single_apply (v : (Q15 → F2) → ℂ) (x : Q15 → F2) :
    (Pauli.toMatrix (Pauli.ofZ (Pi.single j0 1)) *ᵥ v) x = (-1 : ℂ) ^ (x j0).val * v x := by
  rw [CSSCode.toMatrix_ofZ_mulVec_apply, single_dotProduct, one_mul]

theorem vErr_y0 : vErr y0 = -(c0 / 2) := by
  rw [vErr, synProj_mulVec_apply]
  simp_rw [dotProduct_zero, show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
  simp_rw [fun a => zSyn_one _ (y0_add_stab_add_mem a), toMatrix_ofZ_single_apply, magicState_apply]
  rw [sum_bits]
  simp_rw [hammingNorm_wA, val_sA]
  obtain ⟨h5, h6, h7, h8, h9, h10, h13⟩ := ω_pows
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wA, sA, Matrix.cons_val_zero,
    Matrix.cons_val_succ, h6, h8, h10]
  ring

theorem vErr_y0_one : vErr (y0 + 1) = -(c0 * ω ^ 3) / 2 := by
  rw [vErr, synProj_mulVec_apply]
  simp_rw [dotProduct_zero, show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
  simp_rw [fun a => zSyn_one _ (y0_one_add_stab_add_mem a), toMatrix_ofZ_single_apply,
    magicState_apply]
  rw [sum_bits]
  simp_rw [hammingNorm_wB, val_sB]
  obtain ⟨h5, h6, h7, h8, h9, h10, h13⟩ := ω_pows
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wB, sB, Matrix.cons_val_zero,
    Matrix.cons_val_succ, h5, h7, h9, h13]
  ring

/-- The outcome `(X^{y0}, 0)` has nonzero probability on the perfect magic states. -/
theorem vPerf_ne_zero : vPerf ≠ 0 := fun h => by
  have := vPerf_y0
  rw [h, Pi.zero_apply] at this
  exact c0_ne_zero (by linear_combination -2 * this)

/-- The outcome `(X^{y0}, 0)` has nonzero probability with the phase error on `j0`. -/
theorem vErr_ne_zero : vErr ≠ 0 := fun h => by
  have := vErr_y0
  rw [h, Pi.zero_apply] at this
  exact c0_ne_zero (by linear_combination 2 * this)

/-- **The two post-measurement states are not proportional.** For the syndrome outcome
`(X^{y0}, 0)` (the `Z`-syndrome of `X_p X_q` and no `X`-syndrome), the perfect magic states
and the magic states with one phase error on `j0 = p + q` leave states that are not
multiples of each other: on the logical basis states `y0` and `y0 + 1` of the syndrome space
their amplitudes are `c₀ (1, -ω³) / 2` and `c₀ (-1, -ω³) / 2`, that is, `T†|+⟩` and `Z T†|+⟩`. -/
theorem vErr_ne_smul_vPerf (c : ℂ) : vErr ≠ c • vPerf := fun h => by
  have h1 := congrFun h y0
  have h2 := congrFun h (y0 + 1)
  rw [Pi.smul_apply, smul_eq_mul, vErr_y0, vPerf_y0] at h1
  rw [Pi.smul_apply, smul_eq_mul, vErr_y0_one, vPerf_y0_one] at h2
  have hc : c = -1 := by
    have h1' : (c + 1) * c0 = 0 := by linear_combination -2 * h1
    rcases mul_eq_zero.1 h1' with h | h
    · linear_combination h
    · exact absurd h c0_ne_zero
  have hc' : c = 1 := by
    have h2' : (c - 1) * (c0 * ω ^ 3) = 0 := by linear_combination 2 * h2
    rcases mul_eq_zero.1 h2' with h | h
    · linear_combination h
    · exact absurd h (mul_ne_zero c0_ne_zero (pow_ne_zero 3 ω_ne_zero))
  rw [hc] at hc'
  norm_num at hc'

/-- **No correction makes Protocol 13.3 deterministic** (the design "decode the 15 magic
states with the decoding Clifford of the `[[15, 1, 3]]` code, measure the 14 syndrome qubits,
and correct by a function of the outcome", without the teleportation into `|+̄⟩`). The decoding
Clifford followed by the measurement of the syndrome qubits realizes the projection onto a
joint eigenspace of the 14 stabilizer generators, followed by an injective map (the decoding
unitary, then any correction on the output qubit chosen on the outcome); call it `L`. For the
outcome `(X^{y0}, 0)`, which has nonzero probability both for the perfect magic states and for
the magic states with one phase error on `j0`, `L` cannot map both post-measurement states to
multiples of one fixed state `φ` (for instance `|T⟩` times the record of the outcome). By
linearity, for the input with one `X` error on `j0`, `X|T⟩ = α |T⟩ + β Z|T⟩` with `α β ≠ 0`, the
output of this outcome is a superposition of two different states, whatever the correction:
the perfect inputs already carry random `Z`-syndromes, each of which defines its own
correction, and these disagree with the corrections of the phase errors. -/
theorem noGo_decode {n : Type*} (L : Matrix n (Q15 → F2) ℂ) (hL : Function.Injective L.mulVec)
    (φ : n → ℂ) (c1 c2 : ℂ) (h1 : L *ᵥ vPerf = c1 • φ) (h2 : L *ᵥ vErr = c2 • φ) : False := by
  have hc1 : c1 ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← Matrix.mulVec_zero L] at h1
    exact vPerf_ne_zero (hL h1)
  apply vErr_ne_smul_vPerf (c2 / c1)
  apply hL
  rw [h2, Matrix.mulVec_smul, h1, smul_smul, div_mul_cancel₀ _ hc1]

end NoGo

end DistillCorrect
