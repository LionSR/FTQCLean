/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.FT.AlgorithmicFT.Decoder.Circuit

/-!
# The affine record model derived from stabilizer-circuit semantics

Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit Initialization and Frame Variables" and
§"Interpreting Logical Measurement Results", describe the measurement record of a noisy
non-adaptive stabilizer circuit by frame variables (after Gidney's Pauli-frame sampling): a shot
is a reference record, plus the flips of uniformly random frame variables `g`, plus the flips of
the faults `e`. In `AFT.RecordModel` this description is a hypothesis. Here it is derived from the
stabilizer simulation `StabCircuit.sim` of the library, which computes the Born-rule probability
of every outcome sequence (`StabCircuit.sim_spec`, the Gottesman-Knill theorem against the matrix
semantics), for every non-adaptive circuit of Clifford gates, Pauli measurements and Pauli faults
started in a stabilizer state.

## The model

A circuit is a list of operations `AFT.FOp`: an elementary Clifford gate, the measurement of a
Hermitian Pauli operator, or a fault location `fault μ E` at which the Pauli operator `E` is
applied when the fault mechanism `μ` fires. A fault configuration `e : Mech → F₂` turns the list
into a `StabCircuit` (`FOp.toStab e`); one mechanism may act at several locations (correlated
faults). The outcomes are vectors `v : Fin (nMeas C) → F₂`, and `FOp.probR e C S v` is the
probability computed by the stabilizer simulation from the stabilizer state `S`.

## Main results

* `AFT.FOp.simP_mapAut_inner`: **Pauli-frame propagation.** Conjugating the input stabilizer by
  a Pauli operator `E` flips the outcome distribution by the vector `flipVec C E` of the
  measurements whose operators anticommute with `E` propagated through the gates.
* `AFT.FOp.simP_eq_simP_zero`: the outcome distribution with faults `e` is the fault-free one
  shifted by `faultLin C e`, linear in `e`.
* `AFT.FOp.exists_probR_zero_eq_frameLaw`: the fault-free outcome distribution of a circuit started
  in a stabilizer state is uniform on an affine subspace `r₀ + range R`; each random measurement
  contributes one frame variable, whose flips are those of a stabilizer element anticommuting
  with the measured operator.
* `AFT.FOp.exists_probR_eq_frameLaw`, `AFT.FOp.StabLaw`: **the affine record model**,
  `Pr[v | e] = Pr_g[r₀ + R g + A e = v]` with `g` uniform.
* `AFT.FOp.born_eq_probR`: the probability is the Born-rule probability
  `‖Π_v ψ‖²` of the outcome branch on any normalized state `ψ` of the stabilizer.
* `AFT.FOp.StabLaw.recordModel`, `AFT.FOp.StabLaw.born_eq_frameLaw_record`: the `RecordModel`
  of the circuit, for any detectors that vanish on every possible fault-free record, and the Born
  rule in record-model form. All theorems about record models (`RecordModel.frame_trivial`,
  `RecordModel.tvDist_le_zhou`, ...) apply to it.
* `AFT.FOp.StabLaw.bornDecodedDist_eq_noisyDist`, `AFT.FOp.StabLaw.bornIdealDist_eq_idealDist`,
  `AFT.FOp.StabLaw.tvDist_born_le_zhou`: the decoded and ideal output distributions computed from
  the Born rule are those of the record model, so SI Theorem 10 in total-variation form holds for
  the Born-rule distributions of the circuit.

The derivation runs at the level of the stabilizer simulation `StabCircuit.sim`, whose agreement
with the Born rule on the Hilbert space is the library's Gottesman-Knill theorem
`StabCircuit.sim_spec`; `born_eq_probR` transports every statement to the matrix semantics.

For the transversal CNOT circuits of `FTQCLean/FT/AlgorithmicFT/CNOT/Layer.lean` the derived record
model is compared with the sector models `CNOTCircuit.xSector.recordModel` and
`CNOTCircuit.zSector.recordModel` in `FTQCLean/FT/AlgorithmicFT/CNOT/Born.lean` and
`FTQCLean/FT/AlgorithmicFT/CNOT/Det.lean`; see `docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT


namespace StabRecord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of a subgroup of the Pauli group under a phase-fixing automorphism, as in the
gate step of `StabCircuit.sim`. -/
def mapAut (φ : PauliAut ι) (S : Subgroup (Pauli ι)) : Subgroup (Pauli ι) :=
  S.map ((PauliAut.toMulAut φ : Pauli ι ≃* Pauli ι) : Pauli ι →* Pauli ι)

theorem mem_mapAut {φ : PauliAut ι} {S : Subgroup (Pauli ι)} {x : Pauli ι} :
    x ∈ mapAut φ S ↔ φ⁻¹ x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change φ⁻¹ (φ y) ∈ S
    rw [← PauliAut.mul_apply, inv_mul_cancel, PauliAut.one_apply]
    exact hy
  · intro hx
    refine ⟨φ⁻¹ x, hx, ?_⟩
    change φ (φ⁻¹ x) = x
    rw [← PauliAut.mul_apply, mul_inv_cancel, PauliAut.one_apply]

theorem mapAut_mul (φ ψ : PauliAut ι) (S : Subgroup (Pauli ι)) :
    mapAut (φ * ψ) S = mapAut φ (mapAut ψ S) := by
  ext x
  rw [mem_mapAut, mem_mapAut, mem_mapAut, _root_.mul_inv_rev, PauliAut.mul_apply]

theorem mapAut_one (S : Subgroup (Pauli ι)) : mapAut 1 S = S := by
  ext x
  rw [mem_mapAut, inv_one, PauliAut.one_apply]

/-- The bit `σ(E, P)`: whether `E` anticommutes with `P`. -/
def anti (E P : Pauli ι) : F2 :=
  Symp.form E.toSymp P.toSymp

theorem anti_eq_zero_iff {E P : Pauli ι} : anti E P = 0 ↔ Commute E P :=
  Pauli.commute_iff.symm

theorem signed_signed (a b : F2) (P : Pauli ι) : signed a (signed b P) = signed (b + a) P := by
  ext1
  · rfl
  · rfl
  · simp [signed, add_assoc]

theorem inner_apply_eq_signed (E P : Pauli ι) :
    PauliAut.inner E P = signed (anti E P) P := by
  by_cases h : Commute E P
  · rw [PauliAut.inner_apply_of_commute h, (anti_eq_zero_iff).2 h, signed_zero]
  · have h1 : anti E P = 1 := F2.eq_one_of_ne_zero fun h0 => h ((anti_eq_zero_iff).1 h0)
    rw [PauliAut.inner_apply_of_not_commute h, h1, signed_one]

theorem inner_signed (E P : Pauli ι) (b : F2) :
    PauliAut.inner E (signed b P) = signed (b + anti E P) P := by
  rw [signed_eq_scalar_mul, map_mul, PauliAut.apply_scalar, inner_apply_eq_signed,
    ← signed_eq_scalar_mul, signed_signed, add_comm]

theorem toSymp_inner (E P : Pauli ι) : (PauliAut.inner E P).toSymp = P.toSymp := by
  rw [inner_apply_eq_signed, toSymp_signed]

theorem anti_inv (E P : Pauli ι) : anti E⁻¹ P = anti E P := by
  simp only [anti, GenPauli.toSymp_inv, map_neg, LinearMap.neg_apply]
  exact (F2.eq_zero_or_eq_one (Symp.form E.toSymp P.toSymp)).elim (fun h => by rw [h]; rfl)
    fun h => by rw [h]; rfl

theorem inner_inv (E : Pauli ι) : (PauliAut.inner E)⁻¹ = PauliAut.inner E⁻¹ :=
  (map_inv _ _).symm

theorem signed_mem_mapAut_inner {E P : Pauli ι} {S : Subgroup (Pauli ι)} (b : F2) :
    signed b P ∈ mapAut (PauliAut.inner E) S ↔ signed (b + anti E P) P ∈ S := by
  rw [mem_mapAut, inner_inv, inner_signed, anti_inv]

theorem exists_not_commute_mapAut_inner {E P : Pauli ι} {S : Subgroup (Pauli ι)} :
    (∃ M ∈ mapAut (PauliAut.inner E) S, ¬ Commute M P) ↔ ∃ M ∈ S, ¬ Commute M P := by
  constructor
  · rintro ⟨M, hM, hMP⟩
    refine ⟨_, mem_mapAut.1 hM, fun hc => hMP ?_⟩
    exact (GenPauli.commute_congr (by rw [inner_inv, toSymp_inner]) rfl).1 hc
  · rintro ⟨M, hM, hMP⟩
    refine ⟨PauliAut.inner E M, ⟨M, hM, rfl⟩, fun hc => hMP ?_⟩
    rwa [GenPauli.commute_congr (toSymp_inner E M) rfl] at hc

theorem measureSubgroup_mapAut_inner (E P : Pauli ι) (S : Subgroup (Pauli ι)) (b : F2) :
    measureSubgroup (mapAut (PauliAut.inner E) S) P b =
      mapAut (PauliAut.inner E) (measureSubgroup S P (b + anti E P)) := by
  unfold measureSubgroup mapAut
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred_eq, MonoidHom.coe_ofClass]
  constructor
  · rintro (rfl | ⟨hx, hxP⟩)
    · refine ⟨signed (b + anti E P) P, Or.inl rfl, ?_⟩
      change PauliAut.inner E _ = _
      rw [inner_signed, add_assoc, F2.add_self, add_zero]
    · obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨y, Or.inr ⟨hy, ?_⟩, rfl⟩
      exact (GenPauli.commute_congr (toSymp_inner E y) rfl).1 hxP
  · rintro ⟨y, (rfl | ⟨hy, hyP⟩), rfl⟩
    · left
      change PauliAut.inner E _ = _
      rw [inner_signed, add_assoc, F2.add_self, add_zero]
    · right
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      change Commute (PauliAut.inner E y) P
      exact (GenPauli.commute_congr (toSymp_inner E y) rfl).2 hyP

theorem aut_mul_inner (φ : PauliAut ι) (E : Pauli ι) :
    φ * PauliAut.inner E = PauliAut.inner (φ E) * φ := by
  refine PauliAut.ext fun P => ?_
  simp only [PauliAut.mul_apply, PauliAut.inner_apply, map_mul, map_inv]

theorem inner_mul_comm (E F : Pauli ι) :
    PauliAut.inner E * PauliAut.inner F = PauliAut.inner F * PauliAut.inner E := by
  rw [← map_mul, ← map_mul]
  rcases Pauli.commute_or_mul_eq_neg_mul E F with h | h
  · rw [h.eq]
  · rw [h, GenPauli.neg_eq_scalar_mul, map_mul, (PauliAut.inner_eq_one_iff).2 ⟨2, rfl⟩, one_mul]

/-- Elements of a subgroup without `-1` commute. -/
theorem commute_of_mem {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S) {M N : Pauli ι}
    (hM : M ∈ S) (hN : N ∈ S) : Commute M N :=
  (Pauli.commute_or_mul_eq_neg_mul M N).resolve_right fun h => hS <| by
    have hmem : M * N * (N * M)⁻¹ ∈ S :=
      S.mul_mem (S.mul_mem hM hN) (S.inv_mem (S.mul_mem hN hM))
    rwa [h, GenPauli.neg_eq_scalar_mul, mul_assoc, mul_inv_cancel, mul_one,
      ← GenPauli.neg_one_eq_scalar] at hmem

/-- In a subgroup without `-1`, conjugation by an element fixes the subgroup. -/
theorem mapAut_inner_of_mem {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S) {M : Pauli ι}
    (hM : M ∈ S) : mapAut (PauliAut.inner M) S = S := by
  have hcomm : ∀ N ∈ S, Commute M N := fun N hN =>
    (Pauli.commute_or_mul_eq_neg_mul M N).resolve_right fun h => hS <| by
      have hmem : M * N * (N * M)⁻¹ ∈ S :=
        S.mul_mem (S.mul_mem hM hN) (S.inv_mem (S.mul_mem hN hM))
      rwa [h, GenPauli.neg_eq_scalar_mul, mul_assoc, mul_inv_cancel, mul_one,
        ← GenPauli.neg_one_eq_scalar] at hmem
  ext x
  rw [mem_mapAut, inner_inv]
  constructor
  · intro hx
    have hx' : x = PauliAut.inner M (PauliAut.inner M⁻¹ x) := by
      rw [← PauliAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, PauliAut.one_apply]
    rw [hx', PauliAut.inner_apply_of_commute (hcomm _ hx)]
    exact hx
  · intro hx
    rw [PauliAut.inner_apply_of_commute (hcomm x hx).inv_left]
    exact hx

end StabRecord


/-- An operation of a non-adaptive stabilizer circuit with Pauli faults: an elementary Clifford
gate, the measurement of a Pauli operator, or a fault location at which `E` is applied when the
fault mechanism `μ` fires. -/
inductive FOp (ι Mech : Type*) where
  /-- An elementary Clifford gate. -/
  | gate (g : CliffordGate ι)
  /-- The measurement of a Pauli operator. -/
  | meas (P : Pauli ι)
  /-- The Pauli operator `E`, applied when the mechanism `μ` fires. -/
  | fault (μ : Mech) (E : Pauli ι)

namespace FOp

variable {ι Mech : Type*}

/-- The number of measurements of a circuit. -/
def nMeas : List (FOp ι Mech) → ℕ
  | [] => 0
  | gate _ :: C => nMeas C
  | meas _ :: C => nMeas C + 1
  | fault _ _ :: C => nMeas C

variable [Fintype ι] [DecidableEq ι]

/-- The stabilizer circuit with the faults of the configuration `e`: a location `fault μ E`
becomes the Pauli gate `E` when `e μ = 1` and is skipped otherwise. -/
def toStab (e : Mech → F2) : List (FOp ι Mech) → StabCircuit ι
  | [] => .done
  | gate g :: C => .gate g (toStab e C)
  | meas P :: C => .measure P fun _ => toStab e C
  | fault μ E :: C => if e μ = 1 then .gate (.pauli E) (toStab e C) else toStab e C

/-- The measurement flips of a Pauli operator `E` inserted before the circuit: the measurements
whose operators anticommute with `E` propagated through the gates before them. -/
def flipVec : (C : List (FOp ι Mech)) → Pauli ι → Fin (nMeas C) → F2
  | [], _ => 0
  | gate g :: C, E => flipVec C (g.toPauliAut E)
  | meas P :: C, E => Fin.cons (StabRecord.anti E P) (flipVec C E)
  | fault _ _ :: C, E => flipVec C E

/-- The probability of the outcome vector `v` computed by the stabilizer simulation (`none` when
the simulation meets a measurement it cannot decide). -/
noncomputable def simP (e : Mech → F2) (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι))
    (v : Fin (nMeas C) → F2) : Option ℚ :=
  ((toStab e C).sim S (List.ofFn v)).map Prod.fst


open Classical in
/-- The measurement step of the simulation (Gottesman, Procedure 6.4, steps (c)-(e)). -/
theorem simP_meas (e : Mech → F2) (P : Pauli ι) (C : List (FOp ι Mech))
    (S : Subgroup (Pauli ι))
    (v : Fin (nMeas C + 1) → F2) : simP e (meas P :: C) S v =
      if signed (v 0) P ∈ S then simP e C S (Fin.tail v)
      else if signed (v 0 + 1) P ∈ S then some 0
      else if ∃ M ∈ S, ¬ Commute M P then
        (simP e C (measureSubgroup S P (v 0)) (Fin.tail v)).map (· / 2)
      else none := by
  simp only [simP, toStab]
  have h : List.ofFn (n := nMeas (meas P :: C)) v = v 0 :: List.ofFn (Fin.tail v) :=
    List.ofFn_succ (f := v)
  rw [h]
  simp only [StabCircuit.sim]
  split_ifs <;> simp [Option.map_map, Function.comp_def]

open StabRecord

theorem simP_nil (e : Mech → F2) (S : Subgroup (Pauli ι))
    (v : Fin (nMeas ([] : List (FOp ι Mech))) → F2) :
    simP e [] S v = some 1 := by
  have h : List.ofFn (n := nMeas ([] : List (FOp ι Mech))) v = [] := List.ofFn_zero (f := v)
  simp only [simP, toStab, h, StabCircuit.sim, Option.map_some]

theorem simP_gate (e : Mech → F2) (g : CliffordGate ι) (C : List (FOp ι Mech))
    (S : Subgroup (Pauli ι)) (v : Fin (nMeas C) → F2) :
    simP e (gate g :: C) S v = simP e C (mapAut g.toPauliAut S) v := rfl

theorem simP_fault_of_eq_one {e : Mech → F2} {μ : Mech} (h : e μ = 1) (E : Pauli ι)
    (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι)) (v : Fin (nMeas C) → F2) :
    simP e (fault μ E :: C) S v = simP e C (mapAut (PauliAut.inner E) S) v := by
  simp only [simP, toStab, h, ↓reduceIte, StabCircuit.sim]
  rfl

theorem simP_fault_of_ne_one {e : Mech → F2} {μ : Mech} (h : e μ ≠ 1) (E : Pauli ι)
    (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι)) (v : Fin (nMeas C) → F2) :
    simP e (fault μ E :: C) S v = simP e C S v := by
  simp only [simP, toStab, h, ↓reduceIte]
  rfl

/-- **Pauli-frame propagation** (Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit
Initialization and Frame Variables", after Gidney's frame simulation). Conjugating the input
stabilizer by a Pauli operator `E` shifts the outcome distribution by `flipVec C E`. -/
theorem simP_mapAut_inner (e : Mech → F2) (C : List (FOp ι Mech)) :
    ∀ (S : Subgroup (Pauli ι)) (E : Pauli ι) (v : Fin (nMeas C) → F2),
      simP e C (mapAut (PauliAut.inner E) S) v = simP e C S (v + flipVec C E) := by
  induction C with
  | nil => intro S E v; rw [simP_nil, simP_nil]
  | cons op C ih =>
    cases op with
    | gate g =>
      intro S E
      change ∀ v : Fin (nMeas C) → F2, simP e (gate g :: C) (mapAut (PauliAut.inner E) S) v =
        simP e (gate g :: C) S (v + flipVec C (g.toPauliAut E))
      intro v
      rw [simP_gate, simP_gate, ← mapAut_mul, aut_mul_inner, mapAut_mul, ih]
    | meas P =>
      intro S E
      change ∀ v : Fin (nMeas C + 1) → F2, simP e (meas P :: C) (mapAut (PauliAut.inner E) S) v =
        simP e (meas P :: C) S (v + Fin.cons (anti E P) (flipVec C E) : Fin (nMeas C + 1) → F2)
      intro v
      rw [simP_meas, simP_meas]
      have h0 : (v + Fin.cons (anti E P) (flipVec C E) : Fin (nMeas C + 1) → F2) 0 =
          v 0 + anti E P := rfl
      have ht : Fin.tail (v + Fin.cons (anti E P) (flipVec C E) : Fin (nMeas C + 1) → F2) =
          Fin.tail v + flipVec C E := rfl
      have h1 : v 0 + 1 + anti E P = v 0 + anti E P + 1 := add_right_comm _ _ _
      rw [signed_mem_mapAut_inner (v 0), signed_mem_mapAut_inner (v 0 + 1), h1,
        measureSubgroup_mapAut_inner, ih, ih]
      rw [h0, ht]
      by_cases hx : ∃ M ∈ S, ¬ Commute M P
      · rw [ite_eq_left (exists_not_commute_mapAut_inner.2 hx), ite_eq_left hx]
      · rw [ite_eq_right (mt exists_not_commute_mapAut_inner.1 hx), ite_eq_right hx]
    | fault μ F =>
      intro S E
      change ∀ v : Fin (nMeas C) → F2, simP e (fault μ F :: C) (mapAut (PauliAut.inner E) S) v =
        simP e (fault μ F :: C) S (v + flipVec C E)
      intro v
      by_cases h : e μ = 1
      · rw [simP_fault_of_eq_one h, simP_fault_of_eq_one h, ← mapAut_mul, inner_mul_comm,
          mapAut_mul, ih]
      · rw [simP_fault_of_ne_one h, simP_fault_of_ne_one h, ih]

/-- The measurement flips of the faults of the configuration `e`. -/
def faultFlip (e : Mech → F2) : (C : List (FOp ι Mech)) → Fin (nMeas C) → F2
  | [] => 0
  | gate _ :: C => faultFlip e C
  | meas _ :: C => Fin.cons 0 (faultFlip e C)
  | fault μ E :: C => e μ • flipVec C E + faultFlip e C

theorem simP_eq_simP_zero (e : Mech → F2) (C : List (FOp ι Mech)) :
    ∀ (S : Subgroup (Pauli ι)) (v : Fin (nMeas C) → F2),
      simP e C S v = simP 0 C S (v + faultFlip e C) := by
  induction C with
  | nil => intro S v; rw [simP_nil, simP_nil]
  | cons op C ih =>
    cases op with
    | gate g =>
      intro S
      change ∀ v : Fin (nMeas C) → F2, simP e (gate g :: C) S v =
        simP 0 (gate g :: C) S (v + faultFlip e C)
      intro v
      rw [simP_gate, simP_gate, ih]
    | meas P =>
      intro S
      change ∀ v : Fin (nMeas C + 1) → F2, simP e (meas P :: C) S v =
        simP 0 (meas P :: C) S (v + Fin.cons 0 (faultFlip e C) : Fin (nMeas C + 1) → F2)
      intro v
      rw [simP_meas, simP_meas]
      have h0 : (v + Fin.cons 0 (faultFlip e C) : Fin (nMeas C + 1) → F2) 0 = v 0 := by
        simp
      have ht : Fin.tail (v + Fin.cons 0 (faultFlip e C) : Fin (nMeas C + 1) → F2) =
          Fin.tail v + faultFlip e C := rfl
      rw [h0, ht, ih, ih]
    | fault μ E =>
      intro S
      change ∀ v : Fin (nMeas C) → F2, simP e (fault μ E :: C) S v =
        simP 0 (fault μ E :: C) S (v + (e μ • flipVec C E + faultFlip e C))
      intro v
      rw [simP_fault_of_ne_one (show (0 : Mech → F2) μ ≠ 1 by simp)]
      by_cases h : e μ = 1
      · rw [simP_fault_of_eq_one h, simP_mapAut_inner, ih, h, one_smul, add_assoc]
      · have h0 : e μ = 0 := (F2.eq_zero_or_eq_one _).resolve_right h
        rw [simP_fault_of_ne_one h, ih, h0, zero_smul, zero_add]

theorem faultFlip_add (e e' : Mech → F2) (C : List (FOp ι Mech)) :
    faultFlip (e + e') C = faultFlip e C + faultFlip e' C := by
  induction C with
  | nil => exact (add_zero 0).symm
  | cons op C ih =>
    cases op with
    | gate g => exact ih
    | meas P =>
      change (Fin.cons 0 (faultFlip (e + e') C) : Fin (nMeas C + 1) → F2) =
        Fin.cons 0 (faultFlip e C) + Fin.cons 0 (faultFlip e' C)
      rw [ih]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    | fault μ E =>
      change (e + e') μ • flipVec C E + faultFlip (e + e') C =
        (e μ • flipVec C E + faultFlip e C) + (e' μ • flipVec C E + faultFlip e' C)
      rw [ih, Pi.add_apply, add_smul]
      abel

theorem faultFlip_smul (a : F2) (e : Mech → F2) (C : List (FOp ι Mech)) :
    faultFlip (a • e) C = a • faultFlip e C := by
  induction C with
  | nil => exact (smul_zero a).symm
  | cons op C ih =>
    cases op with
    | gate g => exact ih
    | meas P =>
      change (Fin.cons 0 (faultFlip (a • e) C) : Fin (nMeas C + 1) → F2) =
        a • (Fin.cons 0 (faultFlip e C) : Fin (nMeas C + 1) → F2)
      rw [ih]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    | fault μ E =>
      change (a • e) μ • flipVec C E + faultFlip (a • e) C =
        a • (e μ • flipVec C E + faultFlip e C)
      rw [ih, Pi.smul_apply, smul_add, smul_assoc]

/-- The record flips of the faults, as a linear map. -/
def faultLin (C : List (FOp ι Mech)) : (Mech → F2) →ₗ[F2] (Fin (nMeas C) → F2) where
  toFun e := faultFlip e C
  map_add' e e' := faultFlip_add e e' C
  map_smul' a e := faultFlip_smul a e C


/-! ### Frame laws of affine maps -/

section FrameLawCons

variable {k m : ℕ}

theorem frameLaw_fin_zero {α : Type*} [DecidableEq α] (X : (Fin 0 → F2) → α) (a : α) :
    frameLaw X a = if X 0 = a then 1 else 0 := by
  unfold frameLaw
  have hX : ∀ x : Fin 0 → F2, X x = X 0 := fun x => congrArg X (Subsingleton.elim _ _)
  rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one, hX]

theorem frameLaw_cons_const (c : F2) (X : (Fin k → F2) → (Fin m → F2)) (v : Fin (m + 1) → F2) :
    frameLaw (fun g => (Fin.cons c (X g) : Fin (m + 1) → F2)) v =
      if v 0 = c then frameLaw X (Fin.tail v) else 0 := by
  unfold frameLaw
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (Fin.cons c (X g) : Fin (m + 1) → F2) = v ↔ X g = Fin.tail v := by
      constructor
      · rintro rfl; rfl
      · intro hX; rw [hX, ← h]; exact Fin.cons_self_tail v
    simp only [this]
  · have : ∀ g, (Fin.cons c (X g) : Fin (m + 1) → F2) ≠ v := fun g hg => h (by rw [← hg]; rfl)
    simp [this]

theorem frameLaw_fin_succ {α : Type*} [DecidableEq α] (Y : (Fin (k + 1) → F2) → α) (a : α) :
    frameLaw Y a = (frameLaw (fun g => Y (Fin.cons 0 g)) a +
      frameLaw (fun g => Y (Fin.cons 1 g)) a) / 2 := by
  unfold frameLaw
  have hcard : (Fintype.card (Fin (k + 1) → F2) : ℝ) = 2 * Fintype.card (Fin k → F2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  have hsum : (∑ g : Fin (k + 1) → F2, if Y g = a then (1 : ℝ) else 0) =
      (∑ g : Fin k → F2, if Y (Fin.cons 0 g) = a then (1 : ℝ) else 0) +
        ∑ g : Fin k → F2, if Y (Fin.cons 1 g) = a then (1 : ℝ) else 0 := by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => F2).sum_comp, Fintype.sum_prod_type]
    exact Fin.sum_univ_two _
  rw [hsum, hcard]
  ring

end FrameLawCons

/-! ### The fault-free outcome law -/

/-- The probability of the outcome vector `v`, read off the stabilizer simulation. -/
noncomputable def probR (e : Mech → F2) (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι))
    (v : Fin (nMeas C) → F2) : ℝ :=
  ((simP e C S v).getD 0 : ℚ)

/-- Every measured operator is Hermitian. -/
def MeasHerm : List (FOp ι Mech) → Prop
  | [] => True
  | gate _ :: C => MeasHerm C
  | meas P :: C => P.IsHermitian ∧ MeasHerm C
  | fault _ _ :: C => MeasHerm C

/-- A stabilizer state: a stabilizer subgroup of maximal size, without `-1`. -/
def IsStabState (S : Subgroup (Pauli ι)) : Prop :=
  (-1 : Pauli ι) ∉ S ∧ Nat.card S = 2 ^ Fintype.card ι

theorem IsStabState.mapAut {S : Subgroup (Pauli ι)} (hS : IsStabState S) (φ : PauliAut ι) :
    IsStabState (StabRecord.mapAut φ S) := by
  refine ⟨fun h => hS.1 ?_, ?_⟩
  · rw [StabRecord.mem_mapAut, PauliAut.apply_neg, map_one] at h
    exact h
  · rw [StabRecord.mapAut, ← Nat.card_congr (S.equivMapOfInjective _ φ.injective).toEquiv, hS.2]

/-- The linear map `g ↦ (c g, T g)`. -/
def consLin {k m : ℕ} (c : (Fin k → F2) →ₗ[F2] F2) (T : (Fin k → F2) →ₗ[F2] (Fin m → F2)) :
    (Fin k → F2) →ₗ[F2] (Fin (m + 1) → F2) where
  toFun g := Fin.cons (c g) (T g)
  map_add' g g' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem consLin_apply {k m : ℕ} (c : (Fin k → F2) →ₗ[F2] F2)
    (T : (Fin k → F2) →ₗ[F2] (Fin m → F2)) (g : Fin k → F2) :
    consLin c T g = Fin.cons (c g) (T g) := rfl

/-- **The fault-free outcome law is uniform on an affine subspace.** -/
theorem exists_probR_zero_eq_frameLaw (C : List (FOp ι Mech)) (hC : MeasHerm C) :
    ∀ S : Subgroup (Pauli ι), IsStabState S →
      ∃ (k : ℕ) (r : Fin (nMeas C) → F2) (R : (Fin k → F2) →ₗ[F2] (Fin (nMeas C) → F2)),
        ∀ v, probR 0 C S v = frameLaw (fun g => r + R g) v := by
  induction C with
  | nil =>
    intro S _
    refine ⟨0, 0, 0, fun v => ?_⟩
    rw [probR, simP_nil, frameLaw_fin_zero]
    split_ifs with hv
    · simp
    · exact absurd (Subsingleton.elim (α := Fin 0 → F2) _ _) hv
  | cons op C ih =>
    cases op with
    | gate g =>
      intro S hS
      obtain ⟨k, r, R, h⟩ := ih hC _ (hS.mapAut g.toPauliAut)
      exact ⟨k, r, R, fun v => h v⟩
    | fault μ E =>
      intro S hS
      obtain ⟨k, r, R, h⟩ := ih hC S hS
      refine ⟨k, r, R, fun v => (?_ : probR 0 (fault μ E :: C) S v = probR 0 C S v).trans (h v)⟩
      unfold probR
      rw [simP_fault_of_ne_one (show (0 : Mech → F2) μ ≠ 1 by simp) E C S v]
    | meas P =>
      obtain ⟨hP, hC⟩ := hC
      intro S hS
      change ∃ (k : ℕ) (r : Fin (nMeas C + 1) → F2)
        (R : (Fin k → F2) →ₗ[F2] (Fin (nMeas C + 1) → F2)),
        ∀ v, probR 0 (meas P :: C) S v = frameLaw (fun g => r + R g) v
      by_cases hM : ∃ M ∈ S, ¬ Commute M P
      · obtain ⟨M, hMS, hMP⟩ := hM
        have hS0 : IsStabState (measureSubgroup S P 0) :=
          ⟨Pauli.neg_one_notMem_measureSubgroup hS.1 hP ⟨M, hMS, hMP⟩ 0,
            (Pauli.card_measureSubgroup hS.1 hP ⟨M, hMS, hMP⟩ 0).trans hS.2⟩
        obtain ⟨k, r, R, h⟩ := ih hC _ hS0
        set f := flipVec C M
        have hanti : anti M P = 1 :=
          F2.eq_one_of_ne_zero fun h0 => hMP (anti_eq_zero_iff.1 h0)
        have hfix : mapAut (PauliAut.inner M) S = S := mapAut_inner_of_mem hS.1 hMS
        have hS1 : measureSubgroup S P 1 =
            mapAut (PauliAut.inner M) (measureSubgroup S P 0) := by
          have := measureSubgroup_mapAut_inner M P S 1
          rwa [hfix, hanti, (by decide : (1 : F2) + 1 = 0)] at this
        have hnot : ∀ b, signed b P ∉ S := fun b hb =>
          hMP ((GenPauli.commute_congr rfl (toSymp_signed b P)).1 (commute_of_mem hS.1 hMS hb))
        have key : ∀ (b : F2) (w : Fin (nMeas C) → F2),
            simP 0 C (measureSubgroup S P b) w =
              simP 0 C (measureSubgroup S P 0) (w + b • f) := by
          intro b w
          rcases F2.eq_zero_or_eq_one b with rfl | rfl
          · rw [zero_smul, add_zero]
          · rw [hS1, simP_mapAut_inner, one_smul]
        refine ⟨k + 1, Fin.cons 0 r, consLin (LinearMap.proj 0)
          (R ∘ₗ LinearMap.funLeft F2 F2 Fin.succ + (LinearMap.proj 0).smulRight f),
          fun (v : Fin (nMeas C + 1) → F2) => ?_⟩
        have hsim : probR 0 (meas P :: C) S v =
            probR 0 C (measureSubgroup S P 0) (Fin.tail v + v 0 • f) / 2 := by
          unfold probR
          rw [simP_meas, ite_eq_right (hnot _), ite_eq_right (hnot _),
            ite_eq_left ⟨M, hMS, hMP⟩, key]
          cases simP 0 C (measureSubgroup S P 0) (Fin.tail v + v 0 • f) <;> simp
        have hfun : (fun g : Fin (k + 1) → F2 => (Fin.cons 0 r : Fin (nMeas C + 1) → F2) +
            consLin (LinearMap.proj 0)
              (R ∘ₗ LinearMap.funLeft F2 F2 Fin.succ + (LinearMap.proj 0).smulRight f) g) =
            fun g => (Fin.cons (g 0) (r + R (Fin.tail g) + g 0 • f) : Fin (nMeas C + 1) → F2) := by
          funext g i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [consLin_apply]
          · simp [consLin_apply, add_assoc]
            rfl
        rw [hsim, hfun, frameLaw_fin_succ]
        simp only [Fin.cons_zero, Fin.tail_cons, frameLaw_cons_const]
        rw [h, ← frameLaw_add_const]
        rcases F2.eq_zero_or_eq_one (v 0) with h0 | h0 <;> rw [h0] <;> simp
      · push Not at hM
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, signed b₀ P ∈ S := by
          rcases Pauli.mem_or_neg_mem_of_card_eq hS.1 hS.2 hP hM with h | h
          · exact ⟨0, by rwa [signed_zero]⟩
          · exact ⟨1, by rwa [signed_one]⟩
        obtain ⟨k, r, R, h⟩ := ih hC S hS
        refine ⟨k, Fin.cons b₀ r, consLin 0 R, fun (v : Fin (nMeas C + 1) → F2) => ?_⟩
        have hsim : probR 0 (meas P :: C) S v =
            if v 0 = b₀ then probR 0 C S (Fin.tail v) else 0 := by
          unfold probR
          rw [simP_meas]
          by_cases hv : v 0 = b₀
          · rw [ite_eq_left (hv ▸ hb₀ : signed (v 0) P ∈ S), ite_eq_left hv]
          · have hb : v 0 + 1 = b₀ := (by decide : ∀ a b : F2, a ≠ b → a + 1 = b) _ _ hv
            have hn : signed (v 0) P ∉ S := by
              intro hn
              have hb' : signed (v 0) P = -signed b₀ P := by
                rw [← hb, signed_add_one, neg_neg]
              have hmem : -signed b₀ P * (signed b₀ P)⁻¹ ∈ S :=
                S.mul_mem (hb' ▸ hn) (S.inv_mem hb₀)
              rw [GenPauli.neg_eq_scalar_mul, mul_assoc, mul_inv_cancel, mul_one,
                ← GenPauli.neg_one_eq_scalar] at hmem
              exact hS.1 hmem
            rw [ite_eq_right hn, ite_eq_left (hb ▸ hb₀ : signed (v 0 + 1) P ∈ S),
              ite_eq_right hv]
            simp
        have hfun : (fun g : Fin k → F2 => (Fin.cons b₀ r : Fin (nMeas C + 1) → F2) +
            consLin 0 R g) = fun g => (Fin.cons b₀ (r + R g) : Fin (nMeas C + 1) → F2) := by
          funext g i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [consLin_apply]
        rw [hsim, hfun, frameLaw_cons_const, h]


/-- **The affine record model of a stabilizer circuit** (Zhou et al., arXiv:2406.17653v2, SI
§"Logical Qubit Initialization and Frame Variables"). For a non-adaptive circuit of Clifford
gates, Hermitian Pauli measurements and Pauli faults started in a stabilizer state, the
probability of the outcomes `v` with faults `e` is `Pr_g[r₀ + R g + A e = v]` for `g` uniform,
with `A = faultLin C`. -/
theorem exists_probR_eq_frameLaw (C : List (FOp ι Mech)) (hC : MeasHerm C)
    {S : Subgroup (Pauli ι)} (hS : IsStabState S) :
    ∃ (k : ℕ) (r : Fin (nMeas C) → F2) (R : (Fin k → F2) →ₗ[F2] (Fin (nMeas C) → F2)),
      ∀ e v, probR e C S v = frameLaw (fun g => r + R g + faultLin C e) v := by
  obtain ⟨k, r, R, h⟩ := exists_probR_zero_eq_frameLaw C hC S hS
  refine ⟨k, r, R, fun e v => ?_⟩
  have h1 : probR e C S v = probR 0 C S (v + faultFlip e C) := by
    unfold probR
    rw [simP_eq_simP_zero]
  rw [h1, h, frameLaw_add_const]
  rfl

theorem measHermitian_toStab (e : Mech → F2) (C : List (FOp ι Mech)) (hC : MeasHerm C) :
    (toStab e C).MeasHermitian := by
  induction C with
  | nil => trivial
  | cons op C ih =>
    cases op with
    | gate g => exact ih hC
    | meas P => exact ⟨hC.1, fun _ => ih hC.2⟩
    | fault μ E =>
      by_cases h : e μ = 1
      · simp only [toStab, h, ↓reduceIte]
        exact ih hC
      · simp only [toStab, h, ↓reduceIte]
        exact ih hC

/-- **Born rule.** The probability `probR e C S v` is the squared norm of the outcome branch
`v` of the circuit applied to any normalized state `ψ` stabilized by `S` (Gottesman, Theorem 6.7,
via `StabCircuit.star_branchOp_mulVec`). -/
theorem born_eq_probR (e : Mech → F2) (C : List (FOp ι Mech)) (hC : MeasHerm C)
    {S : Subgroup (Pauli ι)} (hS : IsStabState S) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) (hn : star ψ ⬝ᵥ ψ = 1)
    (v : Fin (nMeas C) → F2) :
    star (StabCircuit.branchOp (toStab e C) (List.ofFn v) *ᵥ ψ) ⬝ᵥ
        (StabCircuit.branchOp (toStab e C) (List.ofFn v) *ᵥ ψ) = (probR e C S v : ℂ) := by
  have hsome := StabCircuit.isSome_sim (toStab e C) (measHermitian_toStab e C hC) hS.1 hS.2
    (List.ofFn v)
  obtain ⟨⟨w, S'⟩, hsim⟩ := Option.isSome_iff_exists.1 hsome
  rw [StabCircuit.star_branchOp_mulVec _ (measHermitian_toStab e C hC) S _ hsim hψ, hn, mul_one,
    probR, simP, hsim]
  simp

/-- The affine law of a non-adaptive stabilizer circuit with Pauli faults started in `S`: a
reference record `ref`, the frame flips `frame`, and the outcome law
`Pr[v | e] = Pr_g[ref + frame g + A e = v]`. -/
structure StabLaw [Fintype Mech] [DecidableEq Mech] (C : List (FOp ι Mech))
    (S : Subgroup (Pauli ι)) where
  /-- The number of frame variables. -/
  k : ℕ
  /-- The reference record. -/
  ref : Fin (nMeas C) → F2
  /-- The record flips of the frame variables. -/
  frame : Matrix (Fin (nMeas C)) (Fin k) F2
  /-- The outcome law. -/
  law : ∀ e v, probR e C S v =
    frameLaw (fun g => ref + frame *ᵥ g + LinearMap.toMatrix' (faultLin C) *ᵥ e) v

variable [Fintype Mech] [DecidableEq Mech]

theorem nonempty_stabLaw (C : List (FOp ι Mech)) (hC : MeasHerm C) {S : Subgroup (Pauli ι)}
    (hS : IsStabState S) : Nonempty (StabLaw C S) := by
  obtain ⟨k, r, R, h⟩ := exists_probR_eq_frameLaw C hC hS
  refine ⟨⟨k, r, LinearMap.toMatrix' R, fun e v => ?_⟩⟩
  rw [h]
  simp only [LinearMap.toMatrix'_mulVec]

theorem frameLaw_apply_pos {G α : Type*} [Fintype G] [DecidableEq G] [DecidableEq α]
    (X : (G → F2) → α) (g₀ : G → F2) : 0 < frameLaw X (X g₀) := by
  unfold frameLaw
  refine div_pos ?_ (Nat.cast_pos.2 Fintype.card_pos)
  have h := Finset.single_le_sum (f := fun g => if X g = X g₀ then (1 : ℝ) else 0)
    (fun g _ => by split_ifs <;> norm_num) (Finset.mem_univ g₀)
  simp only [ite_true] at h
  linarith

namespace StabLaw

variable {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : StabLaw C S)

theorem probR_zero_ne_zero (g : Fin L.k → F2) : probR 0 C S (L.ref + L.frame *ᵥ g) ≠ 0 := by
  rw [L.law, mulVec_zero]
  have := frameLaw_apply_pos (fun g => L.ref + L.frame *ᵥ g + 0) g
  rw [add_zero] at this
  exact this.ne'

/-- **The record model of a stabilizer circuit.** For detectors `det` that vanish on every
fault-free record of positive probability, and outputs `out`, the affine record model with the
reference record, frame flips and fault flips of the circuit. -/
def recordModel {Det Out : Type*} [Fintype Det] (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2) :
    RecordModel (Fin (nMeas C)) (Fin L.k) Det Out Mech where
  ref := L.ref
  frame := L.frame
  fault := LinearMap.toMatrix' (faultLin C)
  det := det
  out := out
  det_ref := by
    have := hdet _ (L.probR_zero_ne_zero 0)
    rwa [mulVec_zero, add_zero] at this
  det_frame g := by
    have h0 := hdet _ (L.probR_zero_ne_zero 0)
    have hg := hdet _ (L.probR_zero_ne_zero g)
    rw [mulVec_zero, add_zero] at h0
    rwa [mulVec_add, h0, zero_add] at hg

theorem probR_eq_frameLaw_record {Det Out : Type*} [Fintype Det]
    (det : Matrix Det (Fin (nMeas C)) F2) (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0)
    (out : Matrix Out (Fin (nMeas C)) F2) (e : Mech → F2) (v : Fin (nMeas C) → F2) :
    probR e C S v = frameLaw (fun g => (L.recordModel det hdet out).record g e) v :=
  L.law e v

/-- **The Born rule in record-model form.** The probability of the outcome branch `v` of the noisy
circuit with faults `e`, on any normalized state stabilized by `S`, is the probability that the
record `ref + frame g + fault e` of the record model equals `v`, for uniform frame variables. -/
theorem born_eq_frameLaw_record (hC : MeasHerm C) (hS : IsStabState S) {Det Out : Type*}
    [Fintype Det] (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) (hn : star ψ ⬝ᵥ ψ = 1)
    (e : Mech → F2) (v : Fin (nMeas C) → F2) :
    star (StabCircuit.branchOp (toStab e C) (List.ofFn v) *ᵥ ψ) ⬝ᵥ
        (StabCircuit.branchOp (toStab e C) (List.ofFn v) *ᵥ ψ) =
      (frameLaw (fun g => (L.recordModel det hdet out).record g e) v : ℂ) := by
  rw [born_eq_probR e C hC hS hψ hn v, L.probR_eq_frameLaw_record det hdet out e v]

/-- The detectors of a record model vanish on every fault-free record of positive
probability exactly when they vanish on the reference record and on every frame flip. -/
theorem forall_det_iff {Det : Type*} [Fintype Det] (det : Matrix Det (Fin (nMeas C)) F2) :
    (∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) ↔
      det *ᵥ L.ref = 0 ∧ ∀ g, det *ᵥ (L.frame *ᵥ g) = 0 := by
  constructor
  · intro hdet
    have h0 := hdet _ (L.probR_zero_ne_zero 0)
    rw [mulVec_zero, add_zero] at h0
    refine ⟨h0, fun g => ?_⟩
    have hg := hdet _ (L.probR_zero_ne_zero g)
    rwa [mulVec_add, h0, zero_add] at hg
  · rintro ⟨h0, hg⟩ v hv
    by_contra hne
    apply hv
    rw [L.law, mulVec_zero]
    unfold frameLaw
    refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun g _ => ite_eq_right ?_))
    intro hgv
    apply hne
    rw [← hgv]
    simp only [add_zero, mulVec_add, h0, hg]

/-- The law of a function of a random variable, by conditioning on its value. -/
theorem frameLaw_comp {G α β : Type*} [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α]
    [DecidableEq β] (X : (G → F2) → α) (F : α → β) (b : β) :
    frameLaw (fun g => F (X g)) b = ∑ a, frameLaw X a * if F a = b then 1 else 0 := by
  unfold frameLaw
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (X g)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The decoded output distribution of the circuit computed from the Born-rule probabilities:
the fault set `Φ` has weight `w Φ`, the record `v` has probability `probR Φ C S v`, and the
decoded outputs are `decodedOut dec v` of the record model. -/
noncomputable def bornDecodedDist {Det Out : Type*} [Fintype Det] [Fintype Out] [DecidableEq Out]
    (M : RecordModel (Fin (nMeas C)) (Fin L.k) Det Out Mech) (w : Finset Mech → ℝ)
    (dec : (Det → F2) → Mech → F2) (o : Out → F2) : ℝ :=
  ∑ Φ, w Φ * ∑ v, probR (F2.indicator Φ) C S v * if M.decodedOut dec v = o then 1 else 0

/-- The ideal output distribution computed from the Born-rule probabilities of the fault-free
circuit. -/
noncomputable def _root_.AFT.FOp.bornIdealDist (C' : List (FOp ι Mech))
    (S' : Subgroup (Pauli ι)) {Out : Type*} [Fintype Out] [DecidableEq Out]
    (out : Matrix Out (Fin (nMeas C')) F2) (o : Out → F2) : ℝ :=
  ∑ v, probR 0 C' S' v * if out *ᵥ v = o then 1 else 0

theorem bornDecodedDist_eq_noisyDist {Det Out : Type*} [Fintype Det] [Fintype Out]
    [DecidableEq Out] (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (w : Finset Mech → ℝ) (dec : (Det → F2) → Mech → F2) :
    L.bornDecodedDist (L.recordModel det hdet out) w dec =
      (L.recordModel det hdet out).noisyDist w dec := by
  funext o
  unfold bornDecodedDist RecordModel.noisyDist
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [frameLaw_comp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [L.probR_eq_frameLaw_record det hdet out]

theorem bornIdealDist_eq_idealDist {Det Out : Type*} [Fintype Det] [Fintype Out]
    [DecidableEq Out] (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2) :
    bornIdealDist C S out = (L.recordModel det hdet out).idealDist := by
  funext o
  unfold bornIdealDist RecordModel.idealDist
  change _ = frameLaw (fun g => (fun v => out *ᵥ v) (L.ref + L.frame *ᵥ g)) o
  rw [frameLaw_comp (fun g => L.ref + L.frame *ᵥ g) (fun v => out *ᵥ v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [L.law, mulVec_zero]
  simp only [add_zero]

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, total-variation form, for the Born-rule
distribution of a non-adaptive stabilizer circuit.** For a non-adaptive circuit of Clifford gates,
Hermitian Pauli measurements and Pauli faults started in a stabilizer state, with detectors that
vanish on every fault-free record, if the decoding problem of its record model has the transversal
distance property `d ≤ t·|f|` and adjacency degree at most `48 c r`, then under local stochastic
noise of rate `p < (121/144) p₀`, `p₀ = (96 e c r)^{-2}`, with a minimum-weight decoder, the
decoded output distribution computed from the Born rule is within
`|faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the ideal Born-rule output distribution.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`, a stronger bound. -/
theorem tvDist_born_le_zhou {Det Out : Type*} [Fintype Det] [Fintype Out] [DecidableEq Out]
    (det : Matrix Det (Fin (nMeas C)) F2) (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0)
    (out : Matrix Out (Fin (nMeas C)) F2) {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d)
    (ht : 0 < t)
    (hspread : ∀ f : Mech → F2, (L.recordModel det hdet out).problem.IsLogical f →
      d ≤ t * hammingNorm f)
    (hdeg : ∀ v : Mech,
      ((L.recordModel det hdet out).problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    {dec : Decoder (L.recordModel det hdet out).problem} (hdec : dec.IsMinWeight)
    {w : Finset Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist (L.bornDecodedDist (L.recordModel det hdet out) w dec.decode) (bornIdealDist C S out) ≤
      (Fintype.card Mech : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2) := by
  rw [L.bornDecodedDist_eq_noisyDist det hdet out, L.bornIdealDist_eq_idealDist det hdet out]
  exact (L.recordModel det hdet out).tvDist_le_zhou hc hr hd ht hspread hdeg hdec hw hp0 hp

end StabLaw

end FOp
end AFT
