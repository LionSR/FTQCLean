/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.FrameGadgets
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# The five-qubit code: symmetry, codewords, encoder and fault-tolerance examples

Facts about the five-qubit code `FiveQubit513.cyclic` (generators `XZZXI, IXZZX, XIXZZ, ZXIXZ`
of Table 3.2) used as examples throughout Gottesman's book.

* **Cyclic symmetry** (Section 3.3.1): permuting the qubits cyclically maps the stabilizer onto
  itself; the fifth shift `ZZXIX` is the product of the four generators (with sign `+1`); any
  four of the five cyclic shifts generate the stabilizer.
* **Explicit codewords** (eqs. (3.11)–(3.12)): `Π|00000⟩` and `Π|11111⟩` are `1/16` times the
  two sixteen-term signed sums printed in the book; they are orthogonal and span the code space;
  the support of `|0̄⟩` is the set of even strings and that of `|1̄⟩` the set of odd strings.
* **Eq. (6.102)**: `ZIIZX = -(XIXZZ)(ZXIXZ)(XXXXX)`, and the encoder of Figure 6.4 preceded by
  `Z₅` realizes `X̄ = XXXXX` with sign `+1`.
* **Transversal measurement is not fault tolerant** (Section 11.4): a perfect codeword is read
  correctly by the parity, but for every classical decoding the gadget fails the MCP for `t = 1`.
* **Section 12.1.4**: `X_i` anticommutes with `ZZZZZ` (but commutes with another representative
  of `Z̄`), so measuring `ZZZZZ` on `X_i|ψ̄⟩` gives the wrong answer with certainty, on every
  repetition.
* **Section 12.2.1, Figures 12.6–12.7**: the syndromes `1110` of `Y₃`, `0110` of `X₄`, `0001` of
  `X₁`; bit-by-bit repetition observes `0110` for `Y₃` and the hybrid `0001` for `Z₂`, while
  full-syndrome repetition is correct after the error; the resulting residual errors of weight
  two are not within one error of the encoded state.
* **Figure 12.1b** for the generator `XZZXI`: one ancilla fault leaves `Z₃X₄` on the data.
* **Eqs. (2.23)–(2.24)** for the five-qubit code: every `Z_i` is detected, so a coherent rotation
  becomes no error with probability `cos² θ` and `Z_i` with probability `sin² θ`.

Qubits are numbered from `0`; the book numbers them from `1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 3.3.1 (Table 3.2), Section 3.3.2 (eqs. (3.11)–(3.12)), Section 6.4.2 (eqs.
(6.100)–(6.102)), Section 11.4, Sections 12.1.1, 12.1.4 and 12.2.1 (Figures 12.1, 12.6, 12.7).

## Main definitions

* `FiveQubit513.cyclicShifts`: the five cyclic shifts of `XZZXI`.
* `FiveQubit513.zeroTable`, `FiveQubit513.oneTable`, `FiveQubit513.zeroBar`,
  `FiveQubit513.oneBar`: the codewords of eqs. (3.11)–(3.12).
* `FiveQubit513.correctedEncoder`: the encoder of Figure 6.4 preceded by `Z₅`.
* `FiveQubit513.transversalMeas`, `FiveQubit513.transversalMeasIdeal`: transversal measurement
  with classical decoding, in the Pauli-frame model.
* `FiveQubit513.bitByBitSyndrome`, `FiveQubit513.fullRoundSyndrome`: the observed syndromes of
  Figures 12.6 and 12.7.

## Main statements

* `FiveQubit513.reindex_finRotate_mem_cyclic_iff`, `FiveQubit513.cyclicShifts_four_eq`,
  `FiveQubit513.isGeneratedBy_cyclicShifts_succAbove`.
* `FiveQubit513.projector_mulVec_basisVec_zero`, `FiveQubit513.projector_mulVec_basisVec_one`,
  `FiveQubit513.star_zeroBar_dotProduct_oneBar`, `FiveQubit513.span_zeroBar_oneBar`,
  `FiveQubit513.zeroBar_ne_zero_iff`, `FiveQubit513.oneBar_ne_zero_iff`.
* `FiveQubit513.cyclicLogicalX_eq_neg`, `FiveQubit513.correctedEncoder_apply`,
  `FiveQubit513.toMatrix_encoder_logicalX_mulVec`.
* `FiveQubit513.transversalMeas_parity_isMCP_zero`, `FiveQubit513.not_transversalMeas_isMCP_one`.
* `FiveQubit513.X_mul_cyclicLogicalZ`, `FiveQubit513.exists_mem_commute_X_logicalZ_mul`,
  `FiveQubit513.pauliMeasCircuit_logicalZ_X`.
* `FiveQubit513.syndrome_examples`, `FiveQubit513.single_syndrome_0110`,
  `FiveQubit513.bitByBitSyndrome_Y`, `FiveQubit513.bitByBitSyndrome_Z`,
  `FiveQubit513.fullRoundSyndrome_of_le`, `FiveQubit513.not_decodes_residuals`.
* `FiveQubit513.faultyPauliMeasCircuit_cyclicGenerators_zero`,
  `FiveQubit513.syndrome_measurement_rot`.
-/

open Matrix Pauli

namespace FiveQubit513

/-! ### Cyclic symmetry (Section 3.3.1) -/

/-- The five cyclic shifts `XZZXI, IXZZX, XIXZZ, ZXIXZ, ZZXIX` of the first stabilizer generator of
the five-qubit code (Gottesman, Section 3.3.1, Table 3.2). The first four are
`cyclicGenerators`. -/
def cyclicShifts : Fin 5 → Pauli (Fin 5)
  | 0 => Pauli.X 0 * Pauli.Z 1 * Pauli.Z 2 * Pauli.X 3
  | 1 => Pauli.X 1 * Pauli.Z 2 * Pauli.Z 3 * Pauli.X 4
  | 2 => Pauli.X 0 * Pauli.X 2 * Pauli.Z 3 * Pauli.Z 4
  | 3 => Pauli.Z 0 * Pauli.X 1 * Pauli.X 3 * Pauli.Z 4
  | 4 => Pauli.Z 0 * Pauli.Z 1 * Pauli.X 2 * Pauli.X 4

theorem cyclicShifts_castSucc (i : Fin 4) : cyclicShifts i.castSucc = cyclicGenerators i := by
  revert i
  decide

/-- Shifting the qubits cyclically (`i ↦ i + 1`) maps each shift to the next one. -/
theorem reindex_finRotate_cyclicShifts (k : Fin 5) :
    GenPauli.reindex (finRotate 5) (cyclicShifts k) = cyclicShifts (k + 1) := by
  revert k
  decide

theorem reindex_finRotate_symm_cyclicShifts (k : Fin 5) :
    GenPauli.reindex (finRotate 5).symm (cyclicShifts k) = cyclicShifts (k - 1) := by
  revert k
  decide

/-- **`ZZXIX ∈ S`** (Gottesman, Section 3.3.1): the fifth cyclic shift is the product of the four
generators of Table 3.2, with sign `+1`. -/
theorem cyclicShifts_four_eq : cyclicShifts 4 =
    cyclicGenerators 0 * cyclicGenerators 1 * cyclicGenerators 2 * cyclicGenerators 3 := by
  decide

/-- The product of the five cyclic shifts is the identity. -/
theorem prod_cyclicShifts :
    cyclicShifts 0 * cyclicShifts 1 * cyclicShifts 2 * cyclicShifts 3 * cyclicShifts 4 = 1 := by
  decide

/-- All five cyclic shifts lie in the stabilizer. -/
theorem cyclicShifts_mem (k : Fin 5) : cyclicShifts k ∈ cyclic := by
  have hg := cyclic_isBasis.isGeneratedBy.mem
  refine Fin.lastCases ?_ (fun i => ?_) k
  · change cyclicShifts 4 ∈ cyclic
    rw [cyclicShifts_four_eq]
    exact mul_mem (mul_mem (mul_mem (hg 0) (hg 1)) (hg 2)) (hg 3)
  · rw [cyclicShifts_castSucc]
    exact hg i

private theorem reindex_mem_of_forall {e : Fin 5 ≃ Fin 5}
    (h : ∀ i, GenPauli.reindex e (cyclicGenerators i) ∈ cyclic) {P : Pauli (Fin 5)}
    (hP : P ∈ cyclic) : GenPauli.reindex e P ∈ cyclic := by
  rw [← StabCode.mem_toSubgroup, ← cyclic_isBasis.isGeneratedBy] at hP
  induction hP using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  | inv _ _ h1 => rw [map_inv]; exact inv_mem h1

/-- **The five-qubit code is cyclic** (Gottesman, Section 3.3.1): permuting the qubits cyclically
maps the stabilizer onto itself. -/
theorem reindex_finRotate_mem_cyclic_iff {P : Pauli (Fin 5)} :
    GenPauli.reindex (finRotate 5) P ∈ cyclic ↔ P ∈ cyclic := by
  constructor
  · intro h
    have h' := reindex_mem_of_forall (e := (finRotate 5).symm) (fun i => by
      rw [← cyclicShifts_castSucc, reindex_finRotate_symm_cyclicShifts]
      exact cyclicShifts_mem _) h
    have hPP : GenPauli.reindex (finRotate 5).symm (GenPauli.reindex (finRotate 5) P) = P := by
      ext <;> simp [GenPauli.reindex]
    rwa [hPP] at h'
  · exact reindex_mem_of_forall fun i => by
      rw [← cyclicShifts_castSucc, reindex_finRotate_cyclicShifts]
      exact cyclicShifts_mem _

/-- **Any four of the five cyclic shifts generate the stabilizer** (Gottesman, Section 3.3.1). -/
theorem isGeneratedBy_cyclicShifts_succAbove (j : Fin 5) :
    cyclic.IsGeneratedBy fun i : Fin 4 => cyclicShifts (j.succAbove i) := by
  have hall : ∀ k, cyclicShifts k ∈ Subgroup.closure
      (Set.range fun i : Fin 4 => cyclicShifts (j.succAbove i)) := by
    intro k
    by_cases hk : k = j
    · subst hk
      -- the omitted shift is the product of the other four
      have hprod : ∀ j : Fin 5, cyclicShifts j =
          cyclicShifts (j.succAbove 0) * cyclicShifts (j.succAbove 1) *
            cyclicShifts (j.succAbove 2) * cyclicShifts (j.succAbove 3) := by
        decide
      rw [hprod k]
      have hm : ∀ i : Fin 4, cyclicShifts (k.succAbove i) ∈ Subgroup.closure
          (Set.range fun i : Fin 4 => cyclicShifts (k.succAbove i)) :=
        fun i => Subgroup.subset_closure ⟨i, rfl⟩
      exact mul_mem (mul_mem (mul_mem (hm 0) (hm 1)) (hm 2)) (hm 3)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      exact Subgroup.subset_closure ⟨i, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact cyclicShifts_mem _
  · rw [← cyclic_isBasis.isGeneratedBy, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [← cyclicShifts_castSucc]
    exact hall _

/-! ### The explicit codewords (eqs. (3.11)–(3.12)) -/

/-- The integer-valued state `∑ c |x⟩` of a list of signed basis strings `(c, x)`. -/
def signedSum (l : List (ℤ × (Fin 5 → F2))) : (Fin 5 → F2) → ℤ :=
  fun t => (l.map fun p => if p.2 = t then p.1 else 0).sum

/-- The sixteen signed basis strings of `|0̄⟩`, as printed in Gottesman's eq. (3.11) (the leftmost
bit is qubit `0`). -/
def zeroTable : List (ℤ × (Fin 5 → F2)) :=
  [(1, ![0, 0, 0, 0, 0]), (1, ![1, 0, 0, 1, 0]), (1, ![0, 1, 0, 0, 1]), (-1, ![1, 1, 0, 1, 1]),
   (1, ![1, 0, 1, 0, 0]), (-1, ![0, 0, 1, 1, 0]), (-1, ![1, 1, 1, 0, 1]), (-1, ![0, 1, 1, 1, 1]),
   (1, ![0, 1, 0, 1, 0]), (-1, ![1, 1, 0, 0, 0]), (-1, ![0, 0, 0, 1, 1]), (-1, ![1, 0, 0, 0, 1]),
   (-1, ![1, 1, 1, 1, 0]), (-1, ![0, 1, 1, 0, 0]), (-1, ![1, 0, 1, 1, 1]), (1, ![0, 0, 1, 0, 1])]

/-- The sixteen signed basis strings of `|1̄⟩`, as printed in Gottesman's eq. (3.12). -/
def oneTable : List (ℤ × (Fin 5 → F2)) :=
  [(1, ![1, 1, 1, 1, 1]), (1, ![0, 1, 1, 0, 1]), (1, ![1, 0, 1, 1, 0]), (-1, ![0, 0, 1, 0, 0]),
   (1, ![0, 1, 0, 1, 1]), (-1, ![1, 1, 0, 0, 1]), (-1, ![0, 0, 0, 1, 0]), (-1, ![1, 0, 0, 0, 0]),
   (1, ![1, 0, 1, 0, 1]), (-1, ![0, 0, 1, 1, 1]), (-1, ![1, 1, 1, 0, 0]), (-1, ![0, 1, 1, 1, 0]),
   (-1, ![0, 0, 0, 0, 1]), (-1, ![1, 0, 0, 1, 1]), (-1, ![0, 1, 0, 0, 0]), (1, ![1, 1, 0, 1, 0])]

/-- The (unnormalized) codeword `|0̄⟩` of eq. (3.11). -/
noncomputable def zeroBar : (Fin 5 → F2) → ℂ := fun t => (signedSum zeroTable t : ℂ)

/-- The (unnormalized) codeword `|1̄⟩` of eq. (3.12). -/
noncomputable def oneBar : (Fin 5 → F2) → ℂ := fun t => (signedSum oneTable t : ℂ)

private def plusAct (P : Pauli (Fin 5)) (v : (Fin 5 → F2) → ℤ) : (Fin 5 → F2) → ℤ :=
  v + AncillaMeas.intAct P v

private def basisInt (x : Fin 5 → F2) : (Fin 5 → F2) → ℤ := fun t => if t = x then 1 else 0

set_option maxRecDepth 10000 in
private theorem plusAct_chain_zero :
    plusAct (cyclicGenerators 0) (plusAct (cyclicGenerators 1) (plusAct (cyclicGenerators 2)
      (plusAct (cyclicGenerators 3) (basisInt 0)))) = signedSum zeroTable := by
  decide

set_option maxRecDepth 10000 in
private theorem plusAct_chain_one :
    plusAct (cyclicGenerators 0) (plusAct (cyclicGenerators 1) (plusAct (cyclicGenerators 2)
      (plusAct (cyclicGenerators 3) (basisInt 1)))) = signedSum oneTable := by
  decide

private theorem phase_cyclicGenerators (i : Fin 4) : (cyclicGenerators i).phase = 0 := by
  revert i
  decide

private theorem half_plus_mulVec {P : Pauli (Fin 5)} (hP : P.phase = 0) (c : ℂ)
    (v : (Fin 5 → F2) → ℤ) :
    ((2 : ℂ)⁻¹ • (1 + toMatrix P)) *ᵥ (c • fun t => (v t : ℂ)) =
      ((2 : ℂ)⁻¹ * c) • fun t => (plusAct P v t : ℂ) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec,
    AncillaMeas.toMatrix_mulVec_intCast hP]
  ext t
  simp only [plusAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  ring

private theorem projector_mulVec_basisInt (x : Fin 5 → F2) :
    cyclic.projector *ᵥ CSSCode.basisVec x = (1 / 16 : ℂ) • fun t =>
      (plusAct (cyclicGenerators 0) (plusAct (cyclicGenerators 1) (plusAct (cyclicGenerators 2)
        (plusAct (cyclicGenerators 3) (basisInt x)))) t : ℂ) := by
  have hb : CSSCode.basisVec x = (1 : ℂ) • fun t => (basisInt x t : ℂ) := by
    ext t
    simp [CSSCode.basisVec, basisInt, apply_ite]
  have hofFn : (List.ofFn fun i : Fin 4 => (2 : ℂ)⁻¹ • (1 + toMatrix (cyclicGenerators i))) =
      [(2 : ℂ)⁻¹ • (1 + toMatrix (cyclicGenerators 0)),
        (2 : ℂ)⁻¹ • (1 + toMatrix (cyclicGenerators 1)),
        (2 : ℂ)⁻¹ • (1 + toMatrix (cyclicGenerators 2)),
        (2 : ℂ)⁻¹ • (1 + toMatrix (cyclicGenerators 3))] := rfl
  rw [cyclic_isBasis.isGeneratedBy.projector_eq_prod, hofFn]
  simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hb, half_plus_mulVec (phase_cyclicGenerators 3), half_plus_mulVec (phase_cyclicGenerators 2),
    half_plus_mulVec (phase_cyclicGenerators 1), half_plus_mulVec (phase_cyclicGenerators 0)]
  norm_num

/-- **Eq. (3.11).** Projecting `|00000⟩` on the code space gives `|0̄⟩ / 16`, with the sixteen
signed terms printed in the book. -/
theorem projector_mulVec_basisVec_zero :
    cyclic.projector *ᵥ CSSCode.basisVec 0 = (1 / 16 : ℂ) • zeroBar := by
  rw [projector_mulVec_basisInt, plusAct_chain_zero]
  rfl

/-- **Eq. (3.12).** Projecting `|11111⟩` on the code space gives `|1̄⟩ / 16`. -/
theorem projector_mulVec_basisVec_one :
    cyclic.projector *ᵥ CSSCode.basisVec 1 = (1 / 16 : ℂ) • oneBar := by
  rw [projector_mulVec_basisInt, plusAct_chain_one]
  rfl

private theorem mem_codeSpace_of_projector {v : (Fin 5 → F2) → ℂ} {x : Fin 5 → F2}
    (h : cyclic.projector *ᵥ CSSCode.basisVec x = (1 / 16 : ℂ) • v) : v ∈ cyclic.codeSpace := by
  have hmem : cyclic.projector *ᵥ CSSCode.basisVec x ∈ cyclic.codeSpace := by
    rw [StabCode.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_mem _ _
  rw [h] at hmem
  have := Submodule.smul_mem _ (16 : ℂ) hmem
  rwa [smul_smul, show (16 : ℂ) * (1 / 16) = 1 by norm_num, one_smul] at this

theorem zeroBar_mem_codeSpace : zeroBar ∈ cyclic.codeSpace :=
  mem_codeSpace_of_projector projector_mulVec_basisVec_zero

theorem oneBar_mem_codeSpace : oneBar ∈ cyclic.codeSpace :=
  mem_codeSpace_of_projector projector_mulVec_basisVec_one

/-- **The measured strings of `|0̄⟩` have even parity** (Gottesman, Section 11.4, consulting
eq. (3.11)): the support of `|0̄⟩` is exactly the set of even-weight strings. -/
theorem zeroBar_ne_zero_iff (t : Fin 5 → F2) : zeroBar t ≠ 0 ↔ ∑ i, t i = 0 := by
  have h : ∀ t : Fin 5 → F2, signedSum zeroTable t ≠ 0 ↔ ∑ i, t i = 0 := by decide
  rw [zeroBar, Int.cast_ne_zero, h]

/-- **The measured strings of `|1̄⟩` have odd parity**: the support of `|1̄⟩` is exactly the set
of odd-weight strings. -/
theorem oneBar_ne_zero_iff (t : Fin 5 → F2) : oneBar t ≠ 0 ↔ ∑ i, t i = 1 := by
  have h : ∀ t : Fin 5 → F2, signedSum oneTable t ≠ 0 ↔ ∑ i, t i = 1 := by decide
  rw [oneBar, Int.cast_ne_zero, h]

/-- The two codewords are orthogonal. -/
theorem star_zeroBar_dotProduct_oneBar : star zeroBar ⬝ᵥ oneBar = 0 := by
  have h : ∀ t : Fin 5 → F2, signedSum zeroTable t * signedSum oneTable t = 0 := by decide
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Pi.star_apply, zeroBar, oneBar, Complex.star_def, map_intCast]
  exact_mod_cast h t

/-- **`|0̄⟩` and `|1̄⟩` form a basis of the code space** (Gottesman, Section 3.3.2). -/
theorem span_zeroBar_oneBar :
    Submodule.span ℂ (Set.range ![zeroBar, oneBar]) = cyclic.codeSpace := by
  have hli : LinearIndependent ℂ ![zeroBar, oneBar] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have hz0 : zeroBar 0 = 1 := by
      have h : signedSum zeroTable 0 = 1 := by decide
      simp [zeroBar, h]
    have ho0 : oneBar 0 = 0 := by
      have h : signedSum oneTable 0 = 0 := by decide
      simp [oneBar, h]
    have hz1 : zeroBar 1 = 0 := by
      have h : signedSum zeroTable 1 = 0 := by decide
      simp [zeroBar, h]
    have ho1 : oneBar 1 = 1 := by
      have h : signedSum oneTable 1 = 1 := by decide
      simp [oneBar, h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hz0, ho0, hz1, ho1] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact zeroBar_mem_codeSpace
    · exact oneBar_mem_codeSpace
  · rw [finrank_span_eq_card hli, Fintype.card_fin, StabCode.finrank_codeSpace, numLogical_cyclic]
    rfl

/-! ### Eq. (6.102) and the corrected encoder (Section 6.4.2) -/

/-- **Eq. (6.102).** The logical `X` produced by the encoder of Figure 6.4 is minus the standard
`X̄ = XXXXX` times the stabilizer element `M₃ M₄`: `ZIIZX = -(XIXZZ)(ZXIXZ)(XXXXX)`. -/
theorem cyclicLogicalX_eq_neg : cyclicLogicalX =
    -(cyclicGenerators 2 * cyclicGenerators 3 * cyclicTransversalX) := by
  decide

/-- The encoder of Figure 6.4 preceded by a `Z` gate on the input qubit (Gottesman,
Section 6.4.2). -/
def correctedEncoder : CliffordCircuit (Fin 5) :=
  CliffordGate.pauli (Pauli.Z 4) :: CliffordCircuit.fiveQubitEncoder

/-- **The `Z₅`-corrected encoder** (Gottesman, Section 6.4.2): it maps `X₅` to
`(XIXZZ)(ZXIXZ)(XXXXX)`, the standard `X̄ = XXXXX` times an element of the stabilizer with
sign `+1`, keeps `Z₅ ↦ ZZZZZ`, and maps the ancilla checks as before. -/
theorem correctedEncoder_apply :
    correctedEncoder.apply (Pauli.X 4) =
        cyclicGenerators 2 * cyclicGenerators 3 * cyclicTransversalX ∧
      correctedEncoder.apply (Pauli.Z 4) = cyclicLogicalZ ∧
      ∀ i : Fin 4, correctedEncoder.apply (Pauli.Z i.castSucc) =
        CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z i.castSucc) := by
  decide

/-- On the code space, the logical `X` of the corrected encoder acts as `XXXXX`, while that of
the uncorrected encoder acts as `-XXXXX`. -/
theorem toMatrix_encoder_logicalX_mulVec {ψ : (Fin 5 → F2) → ℂ} (hψ : ψ ∈ cyclic.codeSpace) :
    toMatrix (correctedEncoder.apply (Pauli.X 4)) *ᵥ ψ = toMatrix cyclicTransversalX *ᵥ ψ ∧
      toMatrix (CliffordCircuit.fiveQubitEncoder.apply (Pauli.X 4)) *ᵥ ψ =
        -(toMatrix cyclicTransversalX *ᵥ ψ) := by
  have hX : toMatrix cyclicTransversalX *ᵥ ψ ∈ cyclic.codeSpace :=
    StabCode.toMatrix_mulVec_mem_codeSpace cyclicTransversalX_mem_normalizer hψ
  have hM : toMatrix (cyclicGenerators 2 * cyclicGenerators 3) *ᵥ
      (toMatrix cyclicTransversalX *ᵥ ψ) = toMatrix cyclicTransversalX *ᵥ ψ :=
    hX _ (mul_mem (cyclic_isBasis.isGeneratedBy.mem 2) (cyclic_isBasis.isGeneratedBy.mem 3))
  have h1 : toMatrix (cyclicGenerators 2 * cyclicGenerators 3 * cyclicTransversalX) *ᵥ ψ =
      toMatrix cyclicTransversalX *ᵥ ψ := by
    rw [map_mul (f := toMatrix), ← Matrix.mulVec_mulVec, hM]
  refine ⟨by rw [correctedEncoder_apply.1, h1], ?_⟩
  rw [fiveQubitEncoder_logicalX, cyclicLogicalX_eq_neg, toMatrix_neg, Matrix.neg_mulVec, h1]

/-! ### Transversal measurement is not fault tolerant for the five-qubit code (Section 11.4) -/

open PauliFrame

/-- Transversal `Z` measurement of the five-qubit code followed by the classical decoding `D` of
the measured string, as a measurement gadget in the Pauli-frame model (Gottesman, Section 11.4).
The randomness `x₀` is the string measured on the ideal codeword (by `zeroBar_ne_zero_iff` and
`oneBar_ne_zero_iff` every string occurs, in `|0̄⟩` if it is even and in `|1̄⟩` if it is odd); the
input `X` errors and the outcome flips `μ` of faulty measurement locations flip the record. -/
def transversalMeas (D : (Fin 5 → F2) → F2) :
    MeasGadget (Fin 5) (Fin 5 → F2) (Fin 5 → F2) F2 where
  outcome x₀ e μ := D (x₀ + Symp.x e + μ)
  faults μ := hammingNorm μ

/-- The ideal logical `Z̄ = ZZZZZ` outcome: the logical value `∑ x₀` of the measured codeword,
flipped when the logical frame `l` anticommutes with `ZZZZZ`. -/
def transversalMeasIdeal (x₀ : Fin 5 → F2) (l : Symp (Fin 5) F2) : F2 :=
  ∑ i, x₀ i + ∑ i, Symp.x l i

/-- The `X` part of an element of the stabilizer has even weight, since `ZZZZZ` commutes with the
stabilizer. -/
theorem sum_x_eq_zero_of_mem_hat {v : Symp (Fin 5) F2} (hv : v ∈ cyclic.hat) :
    ∑ i, Symp.x v i = 0 := by
  have hZ := (StabCode.mem_normalizer_iff_toSymp.1
    (cyclicTransversalZ_eq_cyclicLogicalZ ▸ cyclicLogicalZ_mem_normalizer))
  have h := Symp.mem_dual.1 hZ v hv
  rw [Symp.form_apply] at h
  simp only [cyclicTransversalZ, GenPauli.toSymp, Symp.x_mk, Symp.z_mk] at h
  simpa [dotProduct] using h

/-- **A perfect codeword is read correctly** (Gottesman, Section 11.4): without faults and input
errors (up to the stabilizer), the parity of the measured string is the logical outcome. -/
theorem transversalMeas_parity_isMCP_zero :
    (transversalMeas fun x => ∑ i, x i).IsMCP cyclic.hat 0 transversalMeasIdeal := by
  intro x₀ r e l μ _ hdec hrs
  change r + hammingNorm μ ≤ 0 at hrs
  have hμ : μ = 0 := hammingNorm_eq_zero.1 (by omega)
  have hr : r = 0 := by omega
  subst hμ hr
  obtain ⟨f, hf, hm⟩ := hdec
  have hf0 : f = 0 := Symp.weight_eq_zero.1 (by omega)
  subst hf0
  rw [add_zero] at hm
  have hsum := sum_x_eq_zero_of_mem_hat hm
  change ∑ i, (x₀ + Symp.x e + 0) i = ∑ i, x₀ i + ∑ i, Symp.x l i
  simp only [map_add, Pi.add_apply, Finset.sum_add_distrib] at hsum
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Finset.sum_add_distrib]
  rw [CharTwo.add_eq_zero.1 hsum]

/-- **Transversal measurement is not fault tolerant for the five-qubit code** (Gottesman,
Section 11.4): for every classical decoding `D` of the measured string, the gadget fails the
MCP for `t = 1`. Indeed, every string is a possible ideal record, whose logical value is its
parity, so a single faulty measurement location (one flipped bit) changes the logical answer. -/
theorem not_transversalMeas_isMCP_one (D : (Fin 5 → F2) → F2) :
    ¬ (transversalMeas D).IsMCP cyclic.hat 1 transversalMeasIdeal := by
  intro h
  have hdec : Decodes cyclic.hat 0 0 0 := ⟨0, by simp, by simp⟩
  have hw : hammingNorm (Pi.single 0 1 : Fin 5 → F2) = 1 := by decide
  have h0 := h (Pi.single 0 1) 0 0 0 0 (Submodule.zero_mem _) hdec (by simp [transversalMeas])
  have h1 := h 0 0 0 0 (Pi.single 0 1) (Submodule.zero_mem _) hdec
    (by simp [transversalMeas, hw])
  simp only [transversalMeas, transversalMeasIdeal, map_zero, add_zero, zero_add,
    Pi.zero_apply, Finset.sum_const_zero] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-! ### Measuring a logical operator on a corrupted codeword (Section 12.1.4) -/

/-- Every bit flip `X_i` anticommutes with the representative `ZZZZZ` of `Z̄`. -/
theorem X_mul_cyclicLogicalZ (i : Fin 5) :
    Pauli.X i * cyclicLogicalZ = -(cyclicLogicalZ * Pauli.X i) := by
  revert i
  decide

/-- ... but commutes with another representative `ZZZZZ · M` of `Z̄`, `M ∈ S` (Gottesman,
Section 12.1.4). -/
theorem exists_mem_commute_X_logicalZ_mul (i : Fin 5) :
    ∃ M ∈ cyclic, Commute (Pauli.X i) (cyclicLogicalZ * M) := by
  let w : Fin 5 → Fin 4 := ![3, 0, 0, 1, 2]
  have h : ∀ i, Commute (Pauli.X i) (cyclicLogicalZ * cyclicGenerators (w i)) := by decide
  exact ⟨_, cyclic_isBasis.isGeneratedBy.mem (w i), h i⟩

/-- **Measuring `ZZZZZ` after a bit flip gives the wrong answer, every time** (Gottesman,
Section 12.1.4): if `ψ` has `Z̄`-eigenvalue `(-1)^b`, the measurement circuit of `ZZZZZ` applied
to `X_i ψ` returns `b + 1` with certainty and leaves `X_i ψ` unchanged, so every repetition
returns the same wrong outcome. -/
theorem pauliMeasCircuit_logicalZ_X {b : F2} {ψ : (Fin 5 → F2) → ℂ}
    (hψ : toMatrix (signed b cyclicLogicalZ) *ᵥ ψ = ψ) (i : Fin 5) :
    AncillaMeas.pauliMeasCircuit cyclicLogicalZ *ᵥ
        AncillaMeas.joint (toMatrix (Pauli.X i) *ᵥ ψ) (AncillaMeas.ancKet fun _ => 0) =
      AncillaMeas.joint (toMatrix (Pauli.X i) *ᵥ ψ) (AncillaMeas.ancKet fun _ => b + 1) := by
  refine AncillaMeas.pauliMeasCircuit_mulVec_of_mem (S := {signed (b + 1) cyclicLogicalZ})
    rfl ?_
  rintro _ rfl
  have hanti : signed b cyclicLogicalZ * Pauli.X i = -(Pauli.X i * signed b cyclicLogicalZ) :=
    (by decide : ∀ (c : F2) (j : Fin 5),
      signed c cyclicLogicalZ * Pauli.X j = -(Pauli.X j * signed c cyclicLogicalZ)) b i
  rw [signed_add_one, toMatrix_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, ← map_mul, hanti,
    toMatrix_neg, Matrix.neg_mulVec, neg_neg, map_mul, ← Matrix.mulVec_mulVec, hψ]

/-! ### Syndromes and the failure of naive repetition (Section 12.2.1, Figures 12.6–12.7) -/

/-- The syndromes of Section 12.2.1 (Table 3.2 generators, qubits numbered from `0`): `Y₃` has
syndrome `1110`, `X₄` has `0110`, `X₁` has `0001`, and `Z₂` has `0101`. -/
theorem syndrome_examples :
    syndrome cyclicGenerators (Pauli.Y 2) = ![1, 1, 1, 0] ∧
      syndrome cyclicGenerators (Pauli.X 3) = ![0, 1, 1, 0] ∧
      syndrome cyclicGenerators (Pauli.X 0) = ![0, 0, 0, 1] ∧
      syndrome cyclicGenerators (Pauli.Z 1) = ![0, 1, 0, 1] := by
  decide

/-- The only single-qubit error with syndrome `0110` is `X₄`, which a decoder therefore
applies. -/
theorem single_syndrome_0110 (i : Fin 5) (a b : F2) :
    syndrome cyclicGenerators (GenPauli.ofX (Pi.single i a) * GenPauli.ofZ (Pi.single i b)) =
      ![0, 1, 1, 0] → i = 3 ∧ a = 1 ∧ b = 0 := by
  revert i a b
  decide

/-- The only single-qubit error with syndrome `0001` is `X₁`. -/
theorem single_syndrome_0001 (i : Fin 5) (a b : F2) :
    syndrome cyclicGenerators (GenPauli.ofX (Pi.single i a) * GenPauli.ofZ (Pi.single i b)) =
      ![0, 0, 0, 1] → i = 0 ∧ a = 1 ∧ b = 0 := by
  revert i a b
  decide

/-- The syndrome observed by measuring the syndrome bits one by one (each with its repetitions,
Figure 12.6) when the error `E` occurs after the first `k` bits are complete. -/
def bitByBitSyndrome (E : Pauli (Fin 5)) (k : ℕ) : Fin 4 → F2 :=
  fun j => if k ≤ (j : ℕ) then syndrome cyclicGenerators E j else 0

/-- The syndrome observed in round `n` of the full-syndrome repetition of Figure 12.7, when the
error `E` occurs before round `k`. -/
def fullRoundSyndrome (E : Pauli (Fin 5)) (k n : ℕ) : Fin 4 → F2 :=
  if k ≤ n then syndrome cyclicGenerators E else 0

/-- **Figure 12.6.** If `Y₃` occurs after the repetitions of the first syndrome bit, bit-by-bit
repetition observes `0110`, the syndrome of `X₄`, instead of `1110`. -/
theorem bitByBitSyndrome_Y : bitByBitSyndrome (Pauli.Y 2) 1 = ![0, 1, 1, 0] ∧
    bitByBitSyndrome (Pauli.Y 2) 1 = syndrome cyclicGenerators (Pauli.X 3) ∧
    bitByBitSyndrome (Pauli.Y 2) 1 ≠ syndrome cyclicGenerators (Pauli.Y 2) := by
  decide

/-- **The hybrid syndrome** (Section 12.2.1): if `Z₂` occurs after the first two bits are measured,
the observed syndrome is `0001`, the syndrome of `X₁`. -/
theorem bitByBitSyndrome_Z : bitByBitSyndrome (Pauli.Z 1) 2 = ![0, 0, 0, 1] ∧
    bitByBitSyndrome (Pauli.Z 1) 2 = syndrome cyclicGenerators (Pauli.X 0) := by
  decide

/-- **Figure 12.7.** With full-syndrome repetition every round after the error gives the true
syndrome. -/
theorem fullRoundSyndrome_of_le (E : Pauli (Fin 5)) {k n : ℕ} (h : k ≤ n) :
    fullRoundSyndrome E k n = syndrome cyclicGenerators E := by
  simp [fullRoundSyndrome, h]

/-- Every nonzero element of the stabilizer space has weight `4`. -/
theorem weight_eq_four_of_mem_hat {v : Symp (Fin 5) F2} (hv : v ∈ cyclic.hat) (h0 : v ≠ 0) :
    Symp.weight v = 4 := by
  obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
  have hP1 : P ≠ 1 := by
    rintro rfl
    exact h0 GenPauli.toSymp_one
  rw [← GenPauli.weight_def]
  exact weight_eq_four_of_mem_cyclic hP hP1

/-- A weight-two frame is not within one error of the trivial logical frame: the ideal decoder
does not return the encoded state. -/
theorem not_decodes_zero_of_weight_eq_two {e : Symp (Fin 5) F2} (he : Symp.weight e = 2) :
    ¬ Decodes cyclic.hat 1 e 0 := by
  rintro ⟨f, hf, hm⟩
  rw [add_zero] at hm
  by_cases h0 : e + f = 0
  · have hef : e = f := by
      have : e = e + f + f := by
        rw [add_assoc]
        have : f + f = 0 := funext fun k => F2.add_self (f k)
        rw [this, add_zero]
      rw [this, h0, zero_add]
    rw [hef] at he
    omega
  · have h4 := weight_eq_four_of_mem_hat hm h0
    have := Symp.weight_add_le e f
    omega

/-- **One fault, two errors** (Section 12.2.1): after a fault that produces `Y₃` and flips the
first syndrome bit, the decoder applies `X₄` and leaves `Y₃X₄`; after the hybrid syndrome it
applies `X₁` and leaves `Z₂X₁`. Neither residual error is within one error of the encoded
state. -/
theorem not_decodes_residuals :
    ¬ Decodes cyclic.hat 1 (Pauli.Y 2 * Pauli.X 3 : Pauli (Fin 5)).toSymp 0 ∧
      ¬ Decodes cyclic.hat 1 (Pauli.Z 1 * Pauli.X 0 : Pauli (Fin 5)).toSymp 0 :=
  ⟨not_decodes_zero_of_weight_eq_two (by decide), not_decodes_zero_of_weight_eq_two (by decide)⟩

/-! ### Figure 12.1b on the five-qubit code -/

/-- **Figure 12.1b for the generator `XZZXI`.** Measured with one ancilla, a bit flip of the
ancilla after the controlled `X₁`, `Z₂` leaves the error `Z₃X₄` on the data, which is not within
one error of the encoded state: one fault defeats the distance-three code. -/
theorem faultyPauliMeasCircuit_cyclicGenerators_zero (ψ : (Fin 5 → F2) → ℂ) :
    AncillaMeas.faultyPauliMeasCircuit (Pauli.X 0 * Pauli.Z 1) (Pauli.Z 2 * Pauli.X 3) *ᵥ
        AncillaMeas.joint ψ (AncillaMeas.ancKet fun _ => 0) =
      toMatrix (Pauli.Z AncillaMeas.anc) *ᵥ
        (toMatrix (GenPauli.inl (Pauli.Z 2 * Pauli.X 3) : Pauli (Fin 5 ⊕ Unit)) *ᵥ
          (AncillaMeas.pauliMeasCircuit (cyclicGenerators 0) *ᵥ
            AncillaMeas.joint ψ (AncillaMeas.ancKet fun _ => 0))) ∧
    ¬ Decodes cyclic.hat 1 (Pauli.Z 2 * Pauli.X 3 : Pauli (Fin 5)).toSymp 0 := by
  have h : (Pauli.Z 2 * Pauli.X 3) * (Pauli.X 0 * Pauli.Z 1) = cyclicGenerators 0 := by decide
  refine ⟨?_, not_decodes_zero_of_weight_eq_two (by decide)⟩
  rw [← h]
  exact AncillaMeas.faultyPauliMeasCircuit_mulVec (by decide) ψ

/-! ### Discretization of a coherent rotation on the five-qubit code (eqs. (2.21)–(2.24)) -/

/-- Every phase flip `Z_i` has a nonzero syndrome. -/
theorem syndrome_Z_ne_zero (i : Fin 5) : syndrome cyclicGenerators (Pauli.Z i) ≠ 0 := by
  revert i
  decide

/-- **Eqs. (2.23)–(2.24) for the five-qubit code.** Measuring the syndrome of a codeword rotated
by `R_θ` on qubit `i` gives no error with probability `cos² θ` and the error `Z_i` with
probability `sin² θ`. -/
theorem syndrome_measurement_rot {ψ : (Fin 5 → F2) → ℂ} (hψ : ψ ∈ cyclic.codeSpace) (θ : ℝ)
    (i : Fin 5) :
    star (AncillaMeas.synProj cyclicGenerators 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (AncillaMeas.synProj cyclicGenerators 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.cos θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) ∧
    star (AncillaMeas.synProj cyclicGenerators (syndrome cyclicGenerators (Pauli.Z i)) *ᵥ
        (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (AncillaMeas.synProj cyclicGenerators (syndrome cyclicGenerators (Pauli.Z i)) *ᵥ
          (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
  obtain ⟨-, -, -, h0, h1⟩ := AncillaMeas.syndrome_measurement_rot
    cyclic_isBasis.isGeneratedBy hψ θ i (syndrome_Z_ne_zero i)
  exact ⟨h0, h1⟩

end FiveQubit513
