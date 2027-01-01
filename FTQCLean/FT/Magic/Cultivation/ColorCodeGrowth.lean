/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.Hilbert
import FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Growing the `[[7, 1, 3]]` color code into the `[[17, 1, 5]]` color code

Magic-state cultivation checks the magic state in a small color code and then grows the code to
a larger distance before checking again. This file grows `tri7` (`[[7, 1, 3]]`) into `tri17`
(`[[17, 1, 5]]`, `4.8.8` lattice) by measurements alone, with the logical qubit carried over up
to a Pauli frame.

## The protocol

The three faces of `tri7` are placed on the three squares `{0, 7, 8, 9}`, `{6, 7, 9, 10}`,
`{8, 9, 10, 11}` of `tri17` at a corner (qubit `i` of `tri7` on qubit `emb i`). The other ten
qubits are prepared in `|+⟩` (qubits `1`, `13`) and in `|0⟩` (the rest, `zPrep`). Then the
eight faces of `tri17` are measured as `X` operators, and then as `Z` operators.

The steps are certified with `FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation`: the old logical
operators (`X^{⊗7}` and `Z^{⊗7}` on the corner) are equivalent, modulo the old stabilizers and the
measured faces, to the weight-5 logical operators `X` on `{0, 1, 6, 7, 13}` and `Z` on
`{0, 2, 6, 7, 12}` of `tri17`, and these commute with the faces of the other type.

## Main results

* `CultivationGrowth.rounds_check`: kernel check of the two rounds.
* `CultivationGrowth.grownInput_inStage`: a code state of `tri7` on the corner, with the other
  qubits prepared, lies in the initial stage with all signs `+1`.
* `CultivationGrowth.op_corner_true`, `CultivationGrowth.op_corner_false`: the initial logical
  representatives act on the prepared state as the logical operators of `tri7`.
* `CultivationGrowth.final_gens`: the final stabilizer generators are the faces of `tri17`, and
  `CultivationGrowth.xBar_mem`, `CultivationGrowth.zBar_mem` show that the final
  representatives are logical operators of `tri17`.
* `CultivationGrowth.growth`: **the growth carries the logical qubit**: on every branch the
  output is a state of `tri17` (with signs fixed by the outcomes), and `X̄₁₇ ∘ B = ± B ∘ X̄₇`,
  `Z̄₁₇ ∘ B = ± B ∘ Z̄₇`.

## Left out

Faults during the growth. Cultivation (Gidney, Shutty and Jones) grows the `6.6.6` color code,
whose distance-5 member has 19 qubits; the library's distance-5 triangular code `tri17` is the
`4.8.8` one, and the protocol here is for it.

Source: C. Gidney, N. Shutty and C. Jones, *Magic state cultivation: growing T states as cheap
as CNOT gates*, arXiv:2409.17595 (2024), the growth stage.
-/

open Matrix CodeDeformation FTQCLean.Cert ColorCode2D

namespace CultivationGrowth

/-! ### The protocol on masks -/

/-- The faces of `tri17` as bit masks. -/
def faces : List ℕ := [255, 3840, 897, 12294, 49176, 20492, 1728, 98352]

/-- The corner occupied by `tri7`: qubits `{0, 6, 7, 8, 9, 10, 11}`. -/
def corner : ℕ := 4033

/-- The new representative of `X̄`: qubits `{0, 1, 6, 7, 13}`. -/
def xBar : ℕ := 8387

/-- The new representative of `Z̄`: qubits `{0, 2, 6, 7, 12}`. -/
def zBar : ℕ := 4293

/-- The initial stage: the faces of `tri7` on the corner of both types, `X` on the two qubits
prepared in `|+⟩`, `Z` on the eight qubits prepared in `|0⟩`; the logical representatives are
`X` and `Z` on the whole corner. -/
def stage0 : MStage :=
  ⟨fun t => if t then [897, 1728, 3840, 2, 8192]
    else [897, 1728, 3840, 4, 8, 16, 32, 4096, 16384, 32768, 65536], fun _ => corner⟩

/-- The two rounds: the faces of `tri17` measured as `X`, then as `Z`. -/
def rounds : List (MRound × MStage) :=
  [(⟨true, faces⟩, ⟨fun t => if t then faces else [897, 1728, 3840],
      fun t => if t then xBar else zBar⟩),
    (⟨false, faces⟩, ⟨fun _ => faces, fun t => if t then xBar else zBar⟩)]

theorem rounds_check : checkProtocol 17 stage0 rounds = true := by decide +kernel

/-! ### The final stage is `tri17` -/

theorem final_gens (τ : Bool) :
    ((mFinal stage0 rounds).toStage 17).gens τ = List.ofFn fun f => tri17.checkMatrix.row f := by
  cases τ <;> decide +kernel

theorem final_logical (τ : Bool) :
    ((mFinal stage0 rounds).toStage 17).logical τ = vecOfMask 17 (if τ then xBar else zBar) := by
  cases τ <;> rfl

theorem xBar_mem : vecOfMask 17 xBar ∈ tri17.toCSSCode.C_Z.dual ∧
    vecOfMask 17 xBar ∉ tri17.toCSSCode.C_X := by
  refine ⟨?_, fun hmem => ?_⟩
  · rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    decide +kernel
  · have heven := tri17.even_hammingNorm_C_X hmem
    have hw : hammingNorm (vecOfMask 17 xBar) = 5 := by decide +kernel
    rw [hw] at heven
    omega

theorem zBar_mem : vecOfMask 17 zBar ∈ tri17.toCSSCode.C_X.dual ∧
    vecOfMask 17 zBar ∉ tri17.toCSSCode.C_Z := by
  refine ⟨?_, fun hmem => ?_⟩
  · rw [ColorComplex2D.toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    decide +kernel
  · rw [← tri17.isSelfDual] at hmem
    have heven := tri17.even_hammingNorm_C_X hmem
    have hw : hammingNorm (vecOfMask 17 zBar) = 5 := by decide +kernel
    rw [hw] at heven
    omega

/-! ### The prepared input -/

/-- The placement of the qubits of `tri7`. -/
def emb : Fin 7 → Fin 17 := ![9, 7, 8, 0, 10, 6, 11]

theorem emb_injective : Function.Injective emb := by decide

/-- The qubits prepared in `|0⟩`. -/
def zPrep : Finset (Fin 17) := {2, 3, 4, 5, 12, 14, 15, 16}

/-- A state of `tri7` on the corner, `|0⟩` on `zPrep` and (unnormalized) `|+⟩` on the qubits
`1` and `13`. -/
noncomputable def grownInput (ψ : (Fin 7 → F2) → ℂ) : (Fin 17 → F2) → ℂ :=
  fun x => (∏ q ∈ zPrep, if x q = 0 then (1 : ℂ) else 0) * ψ (x ∘ emb)

theorem prod_zPrep_congr {x y : Fin 17 → F2} (h : ∀ q ∈ zPrep, x q = y q) :
    (∏ q ∈ zPrep, if x q = 0 then (1 : ℂ) else 0) = ∏ q ∈ zPrep, if y q = 0 then (1 : ℂ) else 0 :=
  Finset.prod_congr rfl fun q hq => by rw [h q hq]

theorem prod_zPrep_eq_zero {x : Fin 17 → F2} {q : Fin 17} (hq : q ∈ zPrep) (hx : x q ≠ 0) :
    (∏ q ∈ zPrep, if x q = 0 then (1 : ℂ) else 0) = 0 :=
  Finset.prod_eq_zero hq (ite_eq_right hx)

theorem dotProduct_eq_comp {v x : Fin 17 → F2}
    (h : ∀ q, (∀ i, emb i ≠ q) → v q * x q = 0) :
    v ⬝ᵥ x = (v ∘ emb) ⬝ᵥ (x ∘ emb) := by
  rw [dotProduct, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
    fun q _ hq => h q fun i hi => hq (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩),
    Finset.sum_image fun i _ j _ hij => emb_injective hij]
  rfl

variable {ψ : (Fin 7 → F2) → ℂ}

theorem op_true_grownInput {v : Fin 17 → F2} (hv0 : ∀ q ∈ zPrep, v q = 0)
    (hvC : v ∘ emb ∈ tri7.toCSSCode.C_X) (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    op true v *ᵥ grownInput ψ = grownInput ψ := by
  funext x
  change (Pauli.toMatrix (Pauli.ofX v) *ᵥ grownInput ψ) x = grownInput ψ x
  rw [Pauli.toMatrix_ofX_mulVec_apply, grownInput, grownInput,
    prod_zPrep_congr fun q hq => by rw [Pi.add_apply, hv0 q hq, add_zero]]
  congr 1
  exact CSSCode.apply_add_of_mem_codeSpace tri7.toCSSCode hψ hvC (x ∘ emb)

theorem op_false_grownInput {v : Fin 17 → F2}
    (hv0 : ∀ q, (∀ i, emb i ≠ q) → q ∉ zPrep → v q = 0)
    (hvC : v ∘ emb ∈ tri7.toCSSCode.C_Z) (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    op false v *ᵥ grownInput ψ = grownInput ψ := by
  funext x
  change (Pauli.toMatrix (Pauli.ofZ v) *ᵥ grownInput ψ) x = grownInput ψ x
  rw [Pauli.toMatrix_ofZ_mulVec_apply, grownInput]
  by_cases hx : ∀ q ∈ zPrep, x q = 0
  · by_cases hψx : ψ (x ∘ emb) = 0
    · rw [hψx, mul_zero, mul_zero]
    · have hd : x ∘ emb ∈ tri7.toCSSCode.C_Z.dual := by
        by_contra hd
        exact hψx (CSSCode.apply_eq_zero_of_mem_codeSpace tri7.toCSSCode hψ hd)
      have hvx : v ⬝ᵥ x = 0 := by
        rw [dotProduct_eq_comp fun q hq => ?_]
        · exact LinearCode.mem_dual.1 hd _ hvC
        · by_cases hqz : q ∈ zPrep
          · rw [hx q hqz, mul_zero]
          · rw [hv0 q hq hqz, zero_mul]
      rw [hvx, show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
  · push Not at hx
    obtain ⟨q, hq, hxq⟩ := hx
    rw [prod_zPrep_eq_zero hq hxq, zero_mul, mul_zero]

/-- A word on the corner that is zero or a face of `tri7`. -/
def IsFaceOrZero (w : Fin 7 → F2) : Prop :=
  w = 0 ∨ w = vecOfMask 7 15 ∨ w = vecOfMask 7 51 ∨ w = vecOfMask 7 85

instance : DecidablePred IsFaceOrZero := fun _ => by unfold IsFaceOrZero; infer_instance

theorem tri7_row (k : Fin 3) : tri7.checkMatrix.row k = vecOfMask 7 (![15, 51, 85] k) := by
  fin_cases k <;> decide +kernel

theorem stage0_gens_true : ∀ m ∈ stage0.gens true,
    (∀ q ∈ zPrep, vecOfMask 17 m q = 0) ∧ IsFaceOrZero (vecOfMask 17 m ∘ emb) := by
  decide +kernel

theorem stage0_gens_false : ∀ m ∈ stage0.gens false,
    (∀ q, (∀ i, emb i ≠ q) → q ∉ zPrep → vecOfMask 17 m q = 0) ∧
      IsFaceOrZero (vecOfMask 17 m ∘ emb) := by
  decide +kernel

theorem mem_of_isFaceOrZero {w : Fin 7 → F2} (h : IsFaceOrZero w) :
    w ∈ LinearCode.ofGenerator tri7.checkMatrix := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Submodule.zero_mem _
  · exact (tri7_row 0) ▸ LinearCode.row_mem_ofGenerator _ 0
  · exact (tri7_row 1) ▸ LinearCode.row_mem_ofGenerator _ 1
  · exact (tri7_row 2) ▸ LinearCode.row_mem_ofGenerator _ 2

/-- **The prepared input is in the initial stage**: a code state of `tri7` on the corner, with
the other qubits prepared in `|0⟩` and `|+⟩`, is stabilized by all initial generators. -/
theorem grownInput_inStage (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    InStage (stage0.toStage 17) (fun _ _ => 0) (grownInput ψ) := by
  intro τ j hj
  rw [F2.sign_zero, one_smul]
  obtain ⟨m, hm, hmv⟩ := List.mem_map.1 (List.getElem_mem hj)
  rw [← hmv]
  cases τ
  · obtain ⟨h1, h2⟩ := stage0_gens_false m hm
    exact op_false_grownInput h1 (mem_of_isFaceOrZero h2) hψ
  · obtain ⟨h1, h2⟩ := stage0_gens_true m hm
    exact op_true_grownInput h1 (mem_of_isFaceOrZero h2) hψ

theorem corner_zPrep : ∀ q ∈ zPrep, vecOfMask 17 corner q = 0 := by decide +kernel

theorem corner_comp : vecOfMask 17 corner ∘ emb = 1 := by decide +kernel

theorem corner_out : ∀ q, (∀ i, emb i ≠ q) → vecOfMask 17 corner q = 0 := by
  decide +kernel

/-- The initial `X̄` acts on the prepared input as the logical `X̄ = X^{⊗7}` of `tri7`. -/
theorem op_corner_true :
    op true (vecOfMask 17 corner) *ᵥ grownInput ψ =
      grownInput (Pauli.toMatrix (Pauli.ofX 1) *ᵥ ψ) := by
  funext x
  change (Pauli.toMatrix (Pauli.ofX _) *ᵥ grownInput ψ) x = _
  rw [Pauli.toMatrix_ofX_mulVec_apply, grownInput, grownInput,
    prod_zPrep_congr fun q hq => by rw [Pi.add_apply, corner_zPrep q hq, add_zero],
    Pauli.toMatrix_ofX_mulVec_apply, ← corner_comp]
  rfl

/-- The initial `Z̄` acts on the prepared input as the logical `Z̄ = Z^{⊗7}` of `tri7`. -/
theorem op_corner_false :
    op false (vecOfMask 17 corner) *ᵥ grownInput ψ =
      grownInput (Pauli.toMatrix (Pauli.ofZ 1) *ᵥ ψ) := by
  funext x
  change (Pauli.toMatrix (Pauli.ofZ _) *ᵥ grownInput ψ) x = _
  rw [Pauli.toMatrix_ofZ_mulVec_apply, grownInput, grownInput,
    Pauli.toMatrix_ofZ_mulVec_apply, dotProduct_eq_comp fun q hq => by
      rw [corner_out q hq, zero_mul], corner_comp]
  ring

/-! ### The growth -/

/-- The branch of the growth for the outcome words `o i` of its two rounds. -/
noncomputable def growBranch (o : ℕ → ℕ → F2) : Matrix (Fin 17 → F2) (Fin 17 → F2) ℂ :=
  protoBranch (toProtocol 17 stage0 rounds) o

/-- **The growth, for any state of the initial stage**: the output lies in the final stage,
whose generators are the faces of `tri17`, with signs fixed by the input signs and the
outcomes, and the final logical representatives act on the output as the initial ones on the
input, up to frame signs. -/
theorem growth_stage (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ Ψ : (Fin 17 → F2) → ℂ,
      InStage (stage0.toStage 17) σ Ψ →
        InStage ((mFinal stage0 rounds).toStage 17) σ' (growBranch o *ᵥ Ψ) ∧
        ∀ τ, op τ (vecOfMask 17 (if τ then xBar else zBar)) *ᵥ (growBranch o *ᵥ Ψ) =
          F2.sign ℂ (ε τ) • (growBranch o *ᵥ (op τ (vecOfMask 17 corner) *ᵥ Ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _ (checkProtocol_sound 17 stage0 rounds rounds_check)
    σ o
  rw [finalStage_toProtocol] at h
  exact ⟨σ', ε, fun Ψ hΨ => ⟨(h Ψ hΨ).1, fun τ => by
    rw [← final_logical τ]
    exact (h Ψ hΨ).2 τ⟩⟩

/-- **Growing `tri7` into `tri17`.** For every record of outcomes there are signs `σ'` of the
faces of `tri17` and two frame bits such that, for every code state `ψ` of `tri7`, the output
of the growth applied to `ψ` on the corner (other qubits prepared) is stabilized, up to the
signs `σ'`, by every face of `tri17` of both types, and the weight-5 logical operators of
`tri17` act on it as `X̄ = X^{⊗7}` and `Z̄ = Z^{⊗7}` of `tri7` act on `ψ`, up to the frame
signs. -/
theorem growth (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ ∈ tri7.toStabCode.codeSpace,
      InStage ((mFinal stage0 rounds).toStage 17) σ' (growBranch o *ᵥ grownInput ψ) ∧
      op true (vecOfMask 17 xBar) *ᵥ (growBranch o *ᵥ grownInput ψ) =
        F2.sign ℂ (ε true) • (growBranch o *ᵥ grownInput (Pauli.toMatrix (Pauli.ofX 1) *ᵥ ψ)) ∧
      op false (vecOfMask 17 zBar) *ᵥ (growBranch o *ᵥ grownInput ψ) =
        F2.sign ℂ (ε false) • (growBranch o *ᵥ grownInput (Pauli.toMatrix (Pauli.ofZ 1) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := growth_stage (fun _ _ => 0) o
  refine ⟨σ', ε, fun ψ hψ => ?_⟩
  obtain ⟨h1, h2⟩ := h _ (grownInput_inStage hψ)
  refine ⟨h1, ?_, ?_⟩
  · rw [← op_corner_true]
    exact h2 true
  · rw [← op_corner_false]
    exact h2 false

/-- Every nonzero input has a surviving branch of the growth. -/
theorem growth_nonvacuous {Ψ : (Fin 17 → F2) → ℂ} (hΨ : Ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, growBranch o *ᵥ Ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hΨ

end CultivationGrowth
