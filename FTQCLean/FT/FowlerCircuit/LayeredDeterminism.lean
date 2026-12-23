/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredRecords
import FTQCLean.Semantics.CircuitBridge
import FTQCLean.Stabilizer.CSS

/-!
# Deterministic parities of the parallel syndrome extraction

Without errors, the detection events of a syndrome extraction circuit have fixed values, and so has
the final readout of a logical `Z` operator if the input is one of its eigenstates (Fowler
`1206.0800`, p. 2). This file reduces these facts, for the circuits of `LayeredCircuit.lean`, to a
statement on Pauli errors at the start of the circuit: a parity `w` of `Z`-type measurements is
deterministic if it is not flipped by the `X` errors that stabilize the input state.

The input state has the data qubits in the stabilizer state with the space `A` of `X`-type
stabilizers and all `Z`-type operators orthogonal to `A` as `Z`-type stabilizers, the ancillas of
the `X`-checks in `|+⟩` and the ancillas of the `Z`-checks in `|0⟩`.

## Main definitions

* `FlatCircuit.xStateCode D`: the stabilizer state with the space `D` of `X`-type stabilizers.
* `ParallelSched.inputX A`: the space of `X`-type stabilizers of the input state.

## Main results

* `FlatCircuit.finrank_codeSpace_xStateCode`: these stabilizers define a single state.
* `FlatCircuit.deterministicCheck_xStateCode`: the criterion for a deterministic parity.
* `ParallelSched.measHermitian_circ`: all measured operators are Hermitian.
* `ParallelSched.isCommutingCheck_of_zSupp`: a parity of `Z`-type measurements commutes with all
  other measurements of the circuit.
-/

open Matrix FlatCircuit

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

end FlatCircuit

namespace ParallelSched

variable {V A B : Type} {T : ℕ} [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable [Fintype V] [Fintype A] [Fintype B]
variable (S : ParallelSched V A B) (O : Serialization V A B T)

/-! ### The measured operators -/

/-- Every measurement is the measurement of the ancilla of an `X`-check or a `Z`-type
measurement. -/
theorem measPauli_cases (m : Fin (S.circ O).numMeas) :
    (∃ r a, ((S.circ O).measStep m).val = O.code (xMeas r a : Slot V A B T) ∧
        (S.circ O).measPauli m = Pauli.X (xa r a)) ∨
      ∃ ℓ : MLabel V B T, m = S.mIdx O ℓ := by
  have hget := getElem_measStep (S.circ O) m
  have hlt : ((S.circ O).measStep m).val < Fintype.card (Slot V A B T) :=
    ((S.circ O).measStep m).isLt.trans_eq (S.length_circ O)
  obtain ⟨σ, hσ⟩ := O.pos.surjective ⟨((S.circ O).measStep m).val, hlt⟩
  have hσ' : O.code σ = ((S.circ O).measStep m).val := congrArg Fin.val hσ
  have hinstr : S.slotInstr σ = .mpp ((S.circ O).measPauli m) := by
    rw [← hget]
    simp only [← hσ', getElem_circ_code]
  have hmIdx : ∀ ℓ : MLabel V B T, ℓ.slot A = σ → m = S.mIdx O ℓ := by
    intro ℓ hℓ
    refine measStep_injective _ (Fin.ext ?_)
    rw [measStep_mIdx, hℓ, hσ']
  rcases σ with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · exfalso
    simp only [slotInstr] at hinstr
    split at hinstr <;> cases hinstr
  · exfalso
    simp only [slotInstr] at hinstr
    split at hinstr <;> cases hinstr
  · left
    simp only [slotInstr, CircuitInstr.mpp.injEq] at hinstr
    exact ⟨r, a, hσ'.symm, hinstr.symm⟩
  · exact Or.inr ⟨Sum.inl (r, b), hmIdx _ rfl⟩
  · exact Or.inr ⟨Sum.inr q, hmIdx _ rfl⟩

/-- **All measured operators are Hermitian.** -/
theorem measHermitian_circ : MeasHermitian (S.circ O) := by
  rw [measHermitian_iff]
  intro m
  rcases S.measPauli_cases O m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
  · rw [hP]; exact Pauli.isHermitian_X _
  · rw [measPauli_mIdx]; exact Pauli.isHermitian_Z _

/-! ### Commuting checks -/

/-- A mask of measurements is `Z`-supported if it contains only `Z`-type measurements. -/
def ZSupp (w : Fin (S.circ O).numMeas → F2) : Prop :=
  ∀ m, (∀ ℓ : MLabel V B T, m ≠ S.mIdx O ℓ) → w m = 0

/-- A measured operator, applied as an error right after its measurement, flips no `Z`-type
measurement: the ancilla of an `X`-check has no gate after its measurement. -/
theorem pauliFlipVec_measPauli_mIdx (m : Fin (S.circ O).numMeas) (ℓ : MLabel V B T) :
    (S.circ O).pauliFlipVec ((S.circ O).measStep m).succ ((S.circ O).measPauli m) (S.mIdx O ℓ) =
      0 := by
  have hZ : (S.circ O).measPauli (S.mIdx O ℓ) =
      (Pauli.ofZ (Pi.single (ℓ.qubit A) 1) : Pauli (Qb V A B T)) := by
    rw [measPauli_mIdx]; rfl
  rw [pauliFlipVec_apply_of_ofZ _ (S.isZInstr_circ O) _ _ _ hZ, measStep_mIdx]
  split_ifs with hle
  · rcases S.measPauli_cases O m with ⟨r, a, hstep, hP⟩ | ⟨ℓ', rfl⟩
    · have hx : (Pauli.X (xa r a) : Pauli (Qb V A B T)).x = Pi.single (xa r a) 1 := rfl
      rw [hP, hx, single_dotProduct, one_mul]
      refine (S.zR_circ_xa O hle _ r a).trans ?_
      have h0 : (Pi.single (ℓ.qubit A) 1 : Qb V A B T → F2) (xa r a) = 0 := by
        rcases ℓ with ⟨r', b'⟩ | q <;> simp [MLabel.qubit]
      rw [h0, zero_add]
      refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
      rintro ⟨h1, -⟩
      have h2 : O.code (xSlot r a k : Slot V A B T) < O.code (xMeas r a) :=
        O.code_lt_code (by have := k.isLt; simp only [time]; omega)
      rw [Fin.val_succ, hstep] at h1
      omega
    · have hx : (Pauli.Z (ℓ'.qubit A) : Pauli (Qb V A B T)).x = 0 := rfl
      rw [measPauli_mIdx, hx, zero_dotProduct]
  · rfl

/-- **A parity of `Z`-type measurements is a commuting check.** -/
theorem isCommutingCheck_of_zSupp {w : Fin (S.circ O).numMeas → F2} (hw : S.ZSupp O w) :
    IsCommutingCheck (S.circ O) w := by
  rw [isCommutingCheck_iff_backPropSympAt]
  intro m
  rw [Symp.form_comm, ← dotProduct_pauliFlipVec_eq_form_backPropAt]
  refine Finset.sum_eq_zero fun m' _ => ?_
  by_cases h : ∃ ℓ : MLabel V B T, m' = S.mIdx O ℓ
  · obtain ⟨ℓ, rfl⟩ := h
    rw [pauliFlipVec_measPauli_mIdx, mul_zero]
  · push Not at h
    rw [hw m' h, zero_mul]

theorem zSupp_single (ℓ : MLabel V B T) : S.ZSupp O (Pi.single (S.mIdx O ℓ) 1) := fun m hm => by
  rw [Pi.single_apply, ite_eq_right (hm ℓ)]

theorem zSupp_readoutRow (z : V → F2) : S.ZSupp O (S.readoutRow O z) := fun m hm => by
  rw [readoutRow, Finset.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Pi.smul_apply, S.zSupp_single O (Sum.inr q) m hm, smul_zero]

theorem zSupp_eventRow (t : Fin (T + 1)) (b : B) : S.ZSupp O (S.eventRow O t b) := fun m hm => by
  rw [eventRow, Pi.add_apply]
  have h1 : (if h : t.val < T then Pi.single (S.mIdx O (Sum.inl (⟨t.val, h⟩, b))) 1
      else S.readoutRow O (S.hZ b) : Fin (S.circ O).numMeas → F2) m = 0 := by
    split_ifs
    · exact S.zSupp_single O _ m hm
    · exact S.zSupp_readoutRow O _ m hm
  have h2 : (if h : 0 < t.val then Pi.single (S.mIdx O (Sum.inl (⟨t.val - 1, by omega⟩, b))) 1
      else 0 : Fin (S.circ O).numMeas → F2) m = 0 := by
    split_ifs
    · exact S.zSupp_single O _ m hm
    · rfl
  rw [h1, h2, add_zero]

/-! ### The input state -/

/-- The `X`-type stabilizers of the input state: on the data qubits the space `D`, arbitrary on the
ancillas of the `X`-checks, which are in `|+⟩`, and trivial on the ancillas of the `Z`-checks, which
are in `|0⟩`. -/
def inputX (D : LinearCode F2 V) : LinearCode F2 (Qb V A B T) where
  carrier := {x | (fun q => x (dq q)) ∈ D ∧ ∀ r b, x (zb r b) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨D.add_mem hx hy, fun r b => by simp [hx' r b, hy' r b]⟩
  zero_mem' := ⟨D.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨D.smul_mem c hx, fun r b => by simp [hx' r b]⟩

theorem layerFin_zero : S.layerFin O 0 = 0 := by
  refine Fin.ext ?_
  change layerStep O 0 = 0
  simp [layerStep]

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [Fintype V] [Fintype A] [Fintype B] in
/-- At the start of the circuit an `X` on the ancilla of an `X`-check acts as it does just before
the first gate of the ancilla. -/
theorem spread_start (f : ℕ → V → F2) (r : ℕ) (a : A) :
    S.spread f 0 r a = S.spread f (5 * r) r a := by
  simp [spread]

end ParallelSched
