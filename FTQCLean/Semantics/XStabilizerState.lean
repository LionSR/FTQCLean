/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Semantics.CircuitBridge
import FTQCLean.Stabilizer.CSS

/-!
# Stabilizer states of CSS type as input states of circuits

A stabilizer state of CSS type is given by the space `D` of its `X`-type stabilizers. Its `Z`-type
stabilizers are all `Z`-type operators orthogonal to `D`. For `D = 0` it is `|0 … 0⟩`, and for the
full space it is `|+ … +⟩`. These are the input states of the memory experiments with the surface
code (`1206.0800v2`, p. 2) and of the experiments with neutral atoms (`2506.20661`).

A parity of measurement outcomes of a circuit is deterministic on such a state if it is not flipped
by the `X` errors that stabilize the state.

## Main definitions

* `FlatCircuit.xStateCode D`: the stabilizer state with the space `D` of `X`-type stabilizers.

## Main statements

* `FlatCircuit.finrank_codeSpace_xStateCode`: these stabilizers define a single state.
* `FlatCircuit.deterministicCheck_xStateCode`, `FlatCircuit.deterministicCheck_xStateCode_dual`: the
  criterion for a deterministic parity, for the space of the `X`-type and of the `Z`-type
  stabilizers.
-/

open Matrix

namespace FlatCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stabilizer state with the space `D` of `X`-type stabilizers: its `Z`-type stabilizers are
all vectors orthogonal to `D`. -/
def xStateCode (D : LinearCode F2 ι) : StabCode ι :=
  CSSCode.toStabCode { C_X := D, C_Z := D.dual, orth := by rw [LinearCode.dual_dual] }

/-- The stabilizers `xStateCode D` have maximal rank: they define a single state. -/
theorem finrank_codeSpace_xStateCode (D : LinearCode F2 ι) :
    Module.finrank ℂ (xStateCode D).codeSpace = 1 := by
  rw [StabCode.finrank_codeSpace_eq_one_iff]
  have h1 := (xStateCode D).rank_add_numLogical
  have h2 : (xStateCode D).rank = Fintype.card ι := by
    rw [xStateCode, CSSCode.rank_toStabCode, add_comm, LinearCode.finrank_dual_add_finrank]
  omega

/-- There is a normalized state with the stabilizers `xStateCode D`. -/
theorem exists_mem_codeSpace_xStateCode (D : LinearCode F2 ι) :
    ∃ ψ ∈ (xStateCode D).codeSpace, star ψ ⬝ᵥ ψ = 1 := by
  obtain ⟨V, hV, hrange⟩ := (xStateCode D).codeSpace.exists_isometry_range_eq
  let i₀ : Fin (Module.finrank ℂ (xStateCode D).codeSpace) :=
    ⟨0, by rw [finrank_codeSpace_xStateCode]; exact one_pos⟩
  have hmem : V *ᵥ Pi.single i₀ 1 ∈ (xStateCode D).codeSpace :=
    hrange.le ⟨Pi.single i₀ 1, V.mulVecLin_apply _⟩
  refine ⟨V *ᵥ Pi.single i₀ 1, hmem, ?_⟩
  rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry hV]
  simp

/-- **A parity of measurement outcomes is deterministic** on the stabilizer state with `X`-type
stabilizers `D` if no error whose `X` part lies in `D` flips it. -/
theorem deterministicCheck_xStateCode (c : FlatCircuit ι) (D : LinearCode F2 ι)
    (w : Fin c.numMeas → F2)
    (h : ∀ E : Pauli ι, E.x ∈ D → w ⬝ᵥ c.pauliFlipVec 0 E = 0) :
    DeterministicCheck c (xStateCode D) w := by
  rw [DeterministicCheck, xStateCode, CSSCode.mem_hat_toStabCode]
  constructor
  · have h1 : Symp.x (c.backPropSymp w) = 0 := by
      funext j
      have h2 := h (Pauli.ofZ (Pi.single j 1)) (by simp [Pauli.ofZ, GenPauli.ofZ, D.zero_mem])
      rw [dotProduct_pauliFlipVec_eq_form_backProp, Symp.form_comm] at h2
      simpa [GenPauli.toSymp_ofZ, Symp.form] using h2
    rw [h1]
    exact D.zero_mem
  · refine LinearCode.mem_dual.2 fun x hx => ?_
    have h2 := h (Pauli.ofX x) (by simpa [Pauli.ofX, GenPauli.ofX] using hx)
    rw [dotProduct_pauliFlipVec_eq_form_backProp] at h2
    simpa [GenPauli.toSymp_ofX, Symp.form] using h2

/-- **A parity of measurement outcomes is deterministic** on the stabilizer state whose `Z`-type
stabilizers are `D` if no error whose `Z` part lies in `D` flips it. -/
theorem deterministicCheck_xStateCode_dual (c : FlatCircuit ι) (D : LinearCode F2 ι)
    (w : Fin c.numMeas → F2)
    (h : ∀ E : Pauli ι, E.z ∈ D → w ⬝ᵥ c.pauliFlipVec 0 E = 0) :
    DeterministicCheck c (xStateCode D.dual) w := by
  rw [DeterministicCheck, xStateCode, CSSCode.mem_hat_toStabCode]
  constructor
  · refine LinearCode.mem_dual.2 fun z hz => ?_
    have h2 := h (Pauli.ofZ z) (by simpa [Pauli.ofZ, GenPauli.ofZ] using hz)
    rw [dotProduct_pauliFlipVec_eq_form_backProp, Symp.form_comm] at h2
    simpa [GenPauli.toSymp_ofZ, Symp.form, dotProduct_comm] using h2
  · have h1 : Symp.z (c.backPropSymp w) = 0 := by
      funext j
      have h2 := h (Pauli.ofX (Pi.single j 1)) (by simp [Pauli.ofX, GenPauli.ofX, D.zero_mem])
      rw [dotProduct_pauliFlipVec_eq_form_backProp] at h2
      simpa [GenPauli.toSymp_ofX, Symp.form] using h2
    rw [h1]
    exact Submodule.zero_mem _

end FlatCircuit
