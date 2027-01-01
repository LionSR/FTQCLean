/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.Decoding
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import FTQCLean.Stabilizer.Decoding.MLDecoding

/-!
# Small stabilizer examples: GHZ and Bell states, maximum-likelihood decoding

* **Stabilizer states** (Gottesman, Definition 3.6 and the examples after it): the code space of
  `⟨XXX, ZZI, IZZ⟩` is the line through the GHZ state `|000⟩ + |111⟩`, and the code space of
  `⟨(-1)^a XX, (-1)^b ZZ⟩` is the line through the Bell state `|0 b⟩ + (-1)^a |1 (b+1)⟩`, which
  runs through `|00⟩ ± |11⟩` and `|01⟩ ± |10⟩`.
* **Maximum-likelihood versus minimum-weight decoding** (Section 3.4.3: the two decoders
  "frequently, but not always, give the same answer"; a coset with one low-weight error and many
  high-weight errors may be less likely than a coset with many medium-weight errors). For the
  five-qubit stabilizer `⟨X₂X₃, X₁X₄, Z₀Z₁Z₄, Z₀Z₂Z₃⟩` and independent bit flips of probability
  `1/3`, the coset of `X₀` has probability `25/243` and the coset of `X₁X₂`, which has the same
  syndrome, has probability `32/243`. Hence every minimum-weight decoder succeeds with strictly
  smaller probability than every maximum-likelihood decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 3.3 (Definition 3.6) and Section 3.4.3 (Proposition 3.13 and the discussion after it).

## Main definitions

* `SmallExamples.ghzCode`, `SmallExamples.ghzVec`, `SmallExamples.bellCode`,
  `SmallExamples.bellVec`.
* `SmallExamples.mlCode`, `SmallExamples.indepChannel`, `SmallExamples.bitFlipMu`,
  `SmallExamples.mlChannel`.

## Main statements

* `SmallExamples.codeSpace_ghzCode`, `SmallExamples.codeSpace_bellCode`.
* `SmallExamples.cosetProb_vA`, `SmallExamples.cosetProb_vB`,
  `SmallExamples.succProb_lt_of_isMinWeightDecoder`, `SmallExamples.exists_succProb_lt`.
-/

open Matrix Pauli

namespace SmallExamples

open CSSCode

/-! ### The GHZ state as a stabilizer state -/

/-- The stabilizer generators `XXX`, `ZZI`, `IZZ` of the GHZ state (Gottesman, Section 3.3,
after Definition 3.6). -/
def ghzGens : Fin 3 → Pauli (Fin 3)
  | 0 => Pauli.X 0 * Pauli.X 1 * Pauli.X 2
  | 1 => Pauli.Z 0 * Pauli.Z 1
  | 2 => Pauli.Z 1 * Pauli.Z 2

theorem ghzGens_isHermitian : ∀ i, (ghzGens i).IsHermitian := by decide

theorem ghzGens_commute : ∀ i j, Commute (ghzGens i) (ghzGens j) := by decide

theorem ghzGens_isIndependent : GenPauli.IsIndependent ghzGens := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  decide

/-- The stabilizer `⟨XXX, ZZI, IZZ⟩`. -/
def ghzCode : StabCode (Fin 3) :=
  StabCode.ofGenerators ghzGens ghzGens_isHermitian ghzGens_commute ghzGens_isIndependent

theorem ghzCode_isBasis : ghzCode.IsBasis ghzGens :=
  StabCode.ofGenerators_isBasis ghzGens ghzGens_isHermitian ghzGens_commute ghzGens_isIndependent

/-- `⟨XXX, ZZI, IZZ⟩` has `n = 3` generators on `3` qubits: it encodes no qubit. -/
theorem numLogical_ghzCode : ghzCode.numLogical = 0 := by
  have h := ghzCode_isBasis.card_add_numLogical
  simp only [Fintype.card_fin] at h
  omega

/-- The (unnormalized) GHZ state `|000⟩ + |111⟩`. -/
noncomputable def ghzVec : (Fin 3 → F2) → ℂ := basisVec 0 + basisVec 1

private theorem ghzVec_eq_cast :
    ghzVec = fun t => (((if t = 0 then 1 else 0) + (if t = 1 then 1 else 0) : ℤ) : ℂ) := by
  ext t
  by_cases h0 : t = 0
  · subst h0
    simp [ghzVec, basisVec]
  · by_cases h1 : t = 1
    · subst h1
      simp [ghzVec, basisVec]
    · simp [ghzVec, basisVec, h0, h1]

/-- A code space of dimension one containing the nonzero vector `v` is the line through `v`. -/
theorem codeSpace_eq_span_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
    (hS : S.numLogical = 0) {v : (ι → F2) → ℂ} (hv : v ∈ S.codeSpace) (h0 : v ≠ 0) :
    S.codeSpace = Submodule.span ℂ {v} := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hv
  · rw [finrank_span_singleton h0, (S.finrank_codeSpace_eq_one_iff).2 hS]

/-- **The GHZ state is a stabilizer state** (Gottesman, Definition 3.6 and the example after
it): the code space of `⟨XXX, ZZI, IZZ⟩` is the line through `|000⟩ + |111⟩`. -/
theorem codeSpace_ghzCode : ghzCode.codeSpace = Submodule.span ℂ {ghzVec} := by
  refine codeSpace_eq_span_singleton numLogical_ghzCode ?_ ?_
  · rw [ghzCode_isBasis.isGeneratedBy.mem_codeSpace_iff]
    intro i
    have hph : (ghzGens i).phase = 0 := by revert i; decide
    have hact : ∀ i, AncillaMeas.intAct (ghzGens i)
        (fun t => ((if t = 0 then 1 else 0) + (if t = 1 then 1 else 0) : ℤ)) =
        fun t => ((if t = 0 then 1 else 0) + (if t = 1 then 1 else 0) : ℤ) := by decide
    rw [ghzVec_eq_cast, AncillaMeas.toMatrix_mulVec_intCast hph, hact]
  · intro h
    have := congrFun h 0
    simp [ghzVec, basisVec] at this

/-! ### The Bell states as stabilizer states -/

/-- The stabilizer generators `(-1)^a XX` and `(-1)^b ZZ` of the Bell state
`|0 b⟩ + (-1)^a |1 (b+1)⟩`. -/
def bellGens (a b : F2) : Fin 2 → Pauli (Fin 2)
  | 0 => signed a (Pauli.X 0 * Pauli.X 1)
  | 1 => signed b (Pauli.Z 0 * Pauli.Z 1)

theorem bellGens_isHermitian (a b : F2) : ∀ i, (bellGens a b i).IsHermitian := by
  revert a b
  decide

theorem bellGens_commute (a b : F2) : ∀ i j, Commute (bellGens a b i) (bellGens a b j) := by
  revert a b
  decide

theorem bellGens_isIndependent (a b : F2) : GenPauli.IsIndependent (bellGens a b) := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  revert a b
  decide

/-- The stabilizer `⟨(-1)^a XX, (-1)^b ZZ⟩`. -/
def bellCode (a b : F2) : StabCode (Fin 2) :=
  StabCode.ofGenerators (bellGens a b) (bellGens_isHermitian a b) (bellGens_commute a b)
    (bellGens_isIndependent a b)

theorem bellCode_isBasis (a b : F2) : (bellCode a b).IsBasis (bellGens a b) :=
  StabCode.ofGenerators_isBasis (bellGens a b) (bellGens_isHermitian a b)
    (bellGens_commute a b) (bellGens_isIndependent a b)

theorem numLogical_bellCode (a b : F2) : (bellCode a b).numLogical = 0 := by
  have h := (bellCode_isBasis a b).card_add_numLogical
  simp only [Fintype.card_fin] at h
  omega

private def bellInt (a b : F2) : (Fin 2 → F2) → ℤ :=
  fun t => (if t = ![0, b] then 1 else 0) + (-1) ^ a.val * (if t = ![1, b + 1] then 1 else 0)

/-- The (unnormalized) Bell state `|0 b⟩ + (-1)^a |1 (b+1)⟩`: `|00⟩ ± |11⟩` for `b = 0` and
`|01⟩ ± |10⟩` for `b = 1`. -/
noncomputable def bellVec (a b : F2) : (Fin 2 → F2) → ℂ :=
  basisVec ![0, b] + (-1 : ℂ) ^ a.val • basisVec ![1, b + 1]

private theorem bellVec_eq_cast (a b : F2) : bellVec a b = fun t => (bellInt a b t : ℂ) := by
  ext t
  by_cases h0 : t = ![0, b]
  · subst h0
    have hne : (![0, b] : Fin 2 → F2) ≠ ![1, b + 1] := fun h => by
      simpa using congrFun h 0
    simp [bellVec, bellInt, basisVec, hne]
  · by_cases h1 : t = ![1, b + 1]
    · subst h1
      simp [bellVec, bellInt, basisVec, h0]
    · simp [bellVec, bellInt, basisVec, h0, h1]

private theorem toMatrix_signed (c : F2) (P : Pauli (Fin 2)) :
    toMatrix (signed c P) = (-1 : ℂ) ^ c.val • toMatrix P := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · simp [toMatrix_neg, show (1 : F2).val = 1 from rfl]

/-- **The Bell states are stabilizer states** (Gottesman, Definition 3.6 and the example after
it): the code space of `⟨(-1)^a XX, (-1)^b ZZ⟩` is the line through `|0 b⟩ + (-1)^a |1 (b+1)⟩`,
which is `|00⟩ + |11⟩`, `|00⟩ - |11⟩`, `|01⟩ + |10⟩`, `|01⟩ - |10⟩` for the four signs. -/
theorem codeSpace_bellCode (a b : F2) :
    (bellCode a b).codeSpace = Submodule.span ℂ {bellVec a b} := by
  refine codeSpace_eq_span_singleton (numLogical_bellCode a b) ?_ ?_
  · rw [(bellCode_isBasis a b).isGeneratedBy.mem_codeSpace_iff]
    have hx : ∀ a b : F2, (-1 : ℤ) ^ a.val • AncillaMeas.intAct (Pauli.X 0 * Pauli.X 1)
        (bellInt a b) = bellInt a b := by decide
    have hz : ∀ a b : F2, (-1 : ℤ) ^ b.val • AncillaMeas.intAct (Pauli.Z 0 * Pauli.Z 1)
        (bellInt a b) = bellInt a b := by decide
    intro i
    rw [bellVec_eq_cast]
    fin_cases i
    · change toMatrix (signed a (Pauli.X 0 * Pauli.X 1)) *ᵥ _ = _
      rw [toMatrix_signed, Matrix.smul_mulVec, AncillaMeas.toMatrix_mulVec_intCast (by decide)]
      conv_rhs => rw [← hx a b]
      ext t
      simp
    · change toMatrix (signed b (Pauli.Z 0 * Pauli.Z 1)) *ᵥ _ = _
      rw [toMatrix_signed, Matrix.smul_mulVec, AncillaMeas.toMatrix_mulVec_intCast (by decide)]
      conv_rhs => rw [← hz a b]
      ext t
      simp
  · intro h
    have := congrFun h ![0, b]
    simp [bellVec, basisVec] at this

/-! ### Maximum-likelihood decoding can beat minimum-weight decoding (Section 3.4.3) -/

section MLExample

open CosetDecoding StabCode

/-- The generators `X₂X₃`, `X₁X₄`, `Z₀Z₁Z₄`, `Z₀Z₂Z₃` of a five-qubit stabilizer code with a
degenerate coset structure: the bit-flip error `X₀` is alone in its coset at low weight, while
the coset of `X₁X₂ = X₀ · (X₀X₁X₂)` (a logical operator apart) contains four errors of weight
two. -/
def mlGens : Fin 4 → Pauli (Fin 5)
  | 0 => Pauli.X 2 * Pauli.X 3
  | 1 => Pauli.X 1 * Pauli.X 4
  | 2 => Pauli.Z 0 * Pauli.Z 1 * Pauli.Z 4
  | 3 => Pauli.Z 0 * Pauli.Z 2 * Pauli.Z 3

theorem mlGens_isHermitian : ∀ i, (mlGens i).IsHermitian := by decide

theorem mlGens_commute : ∀ i j, Commute (mlGens i) (mlGens j) := by decide

theorem mlGens_isIndependent : GenPauli.IsIndependent mlGens := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  decide

/-- The stabilizer `⟨X₂X₃, X₁X₄, Z₀Z₁Z₄, Z₀Z₂Z₃⟩` (one encoded qubit). -/
def mlCode : StabCode (Fin 5) :=
  StabCode.ofGenerators mlGens mlGens_isHermitian mlGens_commute mlGens_isIndependent

theorem mlCode_isBasis : mlCode.IsBasis mlGens :=
  StabCode.ofGenerators_isBasis mlGens mlGens_isHermitian mlGens_commute mlGens_isIndependent

/-- An independent Pauli channel: each qubit independently suffers the Pauli `X^a Z^b` with
probability `μ a b` (Gottesman, Section 3.4.3). -/
noncomputable def indepChannel {ι : Type*} [Fintype ι] (μ : F2 → F2 → ℝ) (v : Symp ι F2) : ℝ :=
  ∏ i, μ (Symp.x v i) (Symp.z v i)

/-- The bit-flip channel: `X` with probability `q`, `I` with probability `1 - q`. -/
noncomputable def bitFlipMu (q : ℝ) (a b : F2) : ℝ :=
  if b = 1 then 0 else if a = 1 then q else 1 - q

/-- The channel of the example: independent bit flips with probability `1/3`. -/
noncomputable abbrev mlChannel : Symp (Fin 5) F2 → ℝ := indepChannel (bitFlipMu (1 / 3))

theorem mlChannel_nonneg (v : Symp (Fin 5) F2) : 0 ≤ mlChannel v := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold bitFlipMu
  split_ifs <;> norm_num

/-- Membership in the stabilizer space, as a decidable statement. -/
private def InHat (e : Symp (Fin 5) F2) : Prop :=
  ∃ c : Fin 4 → F2, ∑ i, c i • (mlGens i).toSymp = e

private instance : DecidablePred InHat := fun e => by
  unfold InHat
  infer_instance

private theorem mem_hat_iff (e : Symp (Fin 5) F2) :
    e ∈ mlCode.hat.toAddSubgroup ↔ InHat e := by
  rw [Submodule.mem_toAddSubgroup, mlCode_isBasis.isGeneratedBy.hat_eq,
    Submodule.mem_span_range_iff_exists_fun]
  rfl

/-- The weight of the bit string `x` under independent bit flips with probability `1/3`. -/
private noncomputable def xWeight (x : Fin 5 → F2) : ℝ :=
  ∏ i, if x i = 1 then (1 / 3 : ℝ) else 2 / 3

private theorem mlChannel_mk (x z : Fin 5 → F2) :
    mlChannel (Symp.mk x z) = if z = 0 then xWeight x else 0 := by
  simp only [mlChannel, indepChannel, bitFlipMu, xWeight, Symp.x_mk, Symp.z_mk]
  split_ifs with hz
  · subst hz
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, zero_ne_one, ↓reduceIte]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have hi1 : z i = 1 := (F2.eq_zero_or_eq_one _).resolve_left hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi1])

/-- The probability of a coset is the sum of the bit-flip weights of its `X`-type elements. -/
private theorem cosetProb_eq (v : Symp (Fin 5) F2) :
    cosetProb mlCode.hat.toAddSubgroup mlChannel v =
      ∑ x : Fin 5 → F2, if InHat (Symp.mk x 0 - v) then xWeight x else 0 := by
  classical
  unfold cosetProb
  simp only [mem_hat_iff]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 5) (Fin 5) F2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single 0]
  · change (if InHat (Symp.mk x 0 - v) then mlChannel (Symp.mk x 0) else 0) = _
    simp only [mlChannel_mk, ↓reduceIte]
  · intro z hz
    change (if InHat (Symp.mk x z - v) then mlChannel (Symp.mk x z) else 0) = 0
    simp [mlChannel_mk, hz]

/-- The class of `X₀`. -/
def vA : Symp (Fin 5) F2 := (Pauli.X 0 : Pauli (Fin 5)).toSymp

/-- The class of `Y₀`, the other single-qubit error with the syndrome of `X₀`. -/
def vY : Symp (Fin 5) F2 := (Pauli.Y 0 : Pauli (Fin 5)).toSymp

/-- The class of `X₁X₂`. -/
def vB : Symp (Fin 5) F2 := (Pauli.X 1 * Pauli.X 2 : Pauli (Fin 5)).toSymp

/-- `X₀` and `Y₀` are the only errors of weight at most one with the syndrome of `X₀`. -/
theorem eq_vA_or_eq_vY {v : Symp (Fin 5) F2} (hw : Symp.weight v ≤ 1)
    (hs : sympSyndrome mlGens v = sympSyndrome mlGens vA) : v = vA ∨ v = vY := by
  revert v
  decide +kernel

theorem sympSyndrome_vB : sympSyndrome mlGens vB = sympSyndrome mlGens vA := by
  decide

/-- The coset of `X₀` has probability `25/243`: `X₀` (weight one) and three errors of weight
three and five. -/
theorem cosetProb_vA : cosetProb mlCode.hat.toAddSubgroup mlChannel vA = 25 / 243 := by
  rw [cosetProb_eq]
  have h : ∀ x : Fin 5 → F2, InHat (Symp.mk x 0 - vA) ↔
      x ∈ ({![1, 0, 0, 0, 0], ![1, 0, 1, 1, 0], ![1, 1, 0, 0, 1], ![1, 1, 1, 1, 1]} :
        Finset (Fin 5 → F2)) := by decide +kernel
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [xWeight, Fin.prod_univ_five]
  norm_num

/-- The coset of `Y₀` has probability `0`: it contains no pure bit flip. -/
theorem cosetProb_vY : cosetProb mlCode.hat.toAddSubgroup mlChannel vY = 0 := by
  rw [cosetProb_eq]
  have h : ∀ x : Fin 5 → F2, ¬ InHat (Symp.mk x 0 - vY) := by decide +kernel
  simp [h]

/-- The coset of `X₁X₂` has probability `32/243`: four errors of weight two. -/
theorem cosetProb_vB : cosetProb mlCode.hat.toAddSubgroup mlChannel vB = 32 / 243 := by
  rw [cosetProb_eq]
  have h : ∀ x : Fin 5 → F2, InHat (Symp.mk x 0 - vB) ↔
      x ∈ ({![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 1]} :
        Finset (Fin 5 → F2)) := by decide +kernel
  simp only [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [xWeight, Fin.prod_univ_five]
  norm_num

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition, so checking a strict
inequality between real numbers that are sums over the `1024` Pauli operators can make Lean
evaluate those sums. Keep `<` on `ℝ` opaque in the proofs below. -/
attribute [local irreducible] Real.instLT

/-- **Maximum-likelihood decoding is strictly better than minimum-weight decoding** (Gottesman,
Section 3.4.3: the two decoders "frequently, but not always, give the same answer"). For the
code `mlCode` and independent bit flips with probability `1/3`, every minimum-weight decoder
succeeds with strictly smaller probability than every maximum-likelihood decoder: for the
syndrome of `X₀`, the coset of `X₀` (one error of weight one, the others of weight at least
three) has probability `25/243`, less than the probability `32/243` of the coset of `X₁X₂`
(four errors of weight two). -/
theorem succProb_lt_of_isMinWeightDecoder {Q Q' : (Fin 4 → F2) → Symp (Fin 5) F2}
    (hQ : IsMinWeightDecoder (sympSyndrome mlGens) Symp.weight Q)
    (hQ' : IsMaxLikelihood mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q') :
    succProb mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q <
      succProb mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q' := by
  classical
  have hσ := mlCode_isBasis.isGeneratedBy.sympSyndrome_eq_iff
  have hSN := mlCode.hat_toAddSubgroup_le
  set s₀ := sympSyndrome mlGens vA with hs₀
  obtain ⟨hQs, hQw⟩ := hQ vA
  have hwA : Symp.weight vA = 1 := by decide
  have hQA : cosetProb mlCode.hat.toAddSubgroup mlChannel (Q s₀) ≤ 25 / 243 := by
    rcases eq_vA_or_eq_vY (hwA ▸ hQw) hQs with h | h
    · rw [h, cosetProb_vA]
    · rw [h, cosetProb_vY]
      norm_num
  let Q'' := Function.update Q s₀ vB
  have hQ''s : sympSyndrome mlGens (Q'' s₀) = s₀ := by
    simp [Q'', sympSyndrome_vB, hs₀]
  have hdiff := succProb_sub_succProb (S := mlCode.hat.toAddSubgroup)
    (σ := sympSyndrome mlGens) (p := mlChannel) (Q := Q) (Q' := Q'') (s := s₀)
    (fun s' hs' => Function.update_of_ne hs' _ _)
  rw [synSuccProb_eq_cosetProb hσ hSN hQ''s, synSuccProb_eq_cosetProb hσ hSN hQs] at hdiff
  have hB : cosetProb mlCode.hat.toAddSubgroup mlChannel (Q'' s₀) = 32 / 243 := by
    simp [Q'', cosetProb_vB]
  have hle := succProb_le_of_isMaxLikelihood hσ hSN mlChannel_nonneg hQ' Q''
  linarith

/-- The strict inequality is not vacuous: minimum-weight and maximum-likelihood decoders
exist. -/
theorem exists_succProb_lt :
    ∃ Q Q' : (Fin 4 → F2) → Symp (Fin 5) F2,
      IsMinWeightDecoder (sympSyndrome mlGens) Symp.weight Q ∧
      IsMaxLikelihood mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q' ∧
      succProb mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q <
        succProb mlCode.hat.toAddSubgroup (sympSyndrome mlGens) mlChannel Q' := by
  obtain ⟨Q, hQ⟩ := exists_isMinWeightDecoder (sympSyndrome mlGens) Symp.weight
  obtain ⟨Q', hQ'⟩ := exists_isMaxLikelihood mlCode.hat.toAddSubgroup (sympSyndrome mlGens)
    mlChannel
  exact ⟨Q, Q', hQ, hQ', succProb_lt_of_isMinWeightDecoder hQ hQ'⟩

end MLExample

end SmallExamples
