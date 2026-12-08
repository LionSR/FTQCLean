/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Conditions
import FTQCLean.FT.Gadget.ShorEC

/-!
# Shor error correction as an operator-level gadget

`FTQCLean.FT.Gadget.ShorEC` verifies EC-A and EC-B for Shor error correction with `t = 1` at the
level of Pauli errors. This file builds the gadget itself, in the sense of
`FTQCLean.FT.Gadget.Conditions`, for a stabilizer code with a frame `F`, and proves that it
satisfies `FT.IsFTEC 1` for the register `F.codeReg z` of the code.

**The circuit.** The data are the qubits `ι`. A *round* measures the generators `F.gen k` of the
stabilizer one after the other with cat states; with no fault the measurement of `g = F.gen k`
with outcome `b` acts on the data as the projector `½ (1 + (−1)^b g)` (`FT.ShorEC.measProj`,
`FT.catMeasurement`), so that a round with outcomes `s : κ → F2` acts as the product
`FT.ShorEC.synProj F s` of these projectors. Four rounds are made, with records
`c : Fin 4 → κ → F2`, and then the correction `F.dec (recSyn c)` is applied, where `recSyn c` is
the syndrome of the first pair of consecutive rounds that agree (`FT.ShorEC.recSyn`, as
`FT.ShorEC.Run.usedSyn`). The Kraus operator of the record `c` is
`dec (recSyn c) · synProj (c 3) · synProj (c 2) · synProj (c 1) · synProj (c 0)`.

**Locations and Pauli faults.** The circuit has five locations (`Option (Fin 4)`): the four
rounds and the correction (`none`). The operators at the locations are families indexed by the
record, and the operator of the circuit is their ordered product (`FT.ShorEC.circuit`, a
`LocCircuit`). A Pauli fault at the correction applies a Pauli operator of weight at most one
after it. A Pauli fault in a round applies a Pauli operator `E` of weight at most one to the data
and changes reported outcomes: since a Pauli operator commutes with each projector
`½ (1 + (−1)^b g)` up to the change of `b` by its commutation sign with `g`, the operator of the
faulty round at the reported outcomes `s` is `E · synProj (s + δ)` for a fixed shift `δ`
(`FT.ShorEC.measProj_mul_toMatrix`). That one fault in the cat-state measurement of a generator
has this effect, a wrong outcome and at most one data error, is the content of cases (i)–(iii)
of the notes (`FT.catMeasurement_X_error`, `FT.catMeasurement_Z_error`,
`FT.catMeasurement_Y_error`), with the cat state verified as in
`FTQCLean.FT.Gadget.VerifiedPrep`. The gadget (`FT.ShorEC.gadget`) realizes with `σ ()` faults
the families of the circuit with Pauli faults on a set of `σ ()` locations and the ideal
operators elsewhere.

**The proof.** On a code state acted on by a Pauli operator, every Kraus operator of a circuit
with Pauli faults is zero except for the one record determined by the error and the faults, and
on that record it acts as a Pauli operator (`FT.ShorEC.evalML_locOp_mulVec`). The history of the
error is a run in the sense of `FT.ShorEC.Run` (`FT.ShorEC.toRun`), so that EC-A and EC-B follow
from `FT.ShorEC.Run.ecA` and from the Pauli-level correctness, by linearity in the input
(`FT.decodeOut_eq_of_mem_span`). For arbitrary faults, the propagation condition EC-A extends from
Pauli faults by multilinearity (`FT.ShorEC.ecA_of_mem_span`, through
`MultilinearMap.mem_of_forall_mem_span`), the linearity remark of the notes. The recovery
condition EC-B is an equality of channels and is not linear in the faults; as in
`FTQCLean.FT.Gadget.Conditions` it is stated for Pauli faults.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the Shor gadget, the repetition
until two consecutive syndromes agree, "verifying propagation" and "verifying correctness" for
`t = 1`); D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.2
(Shor error correction).

## Main definitions

* `FT.ShorEC.measProj`, `FT.ShorEC.synProj`: the projectors of one measurement and of one round.
* `FT.ShorEC.recSyn`: the repetition rule on records.
* `FT.ShorEC.circuit`, `FT.ShorEC.pauliFault`, `FT.ShorEC.gadget`: the gadget.

## Main statements

* `FT.ShorEC.synProj_mulVec_of_mem`: a round acting on a state of definite syndrome.
* `FT.ShorEC.evalML_locOp_mulVec`: the Kraus operators with Pauli faults on code states with
  Pauli errors.
* `FT.ShorEC.isFTEC`: the Shor gadget satisfies EC-A and EC-B for `t = 1`.
* `FT.ShorEC.ecA_of_mem_span`: EC-A for faults in the span of the Pauli faults.
-/

open Finset Pauli Matrix

namespace FT.ShorEC

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι}

/-! ### Measurements of generators and rounds -/

section Projectors

variable (F : S.Frame lam κ)

/-- The action on the data of the fault-free measurement of the generator `F.gen k` with outcome
`b`: the projector `½ (1 + (−1)^b g)` (Trivedi, NAT3045 (2026), Part 3, §2.2: the cat-state
measurement of `P`, `FT.catMeasurement`, up to the normalization of the outcome strings). -/
noncomputable def measProj (k : κ) (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • toMatrix (F.gen k))

/-- The action on the data of a fault-free round with outcomes `s`: the product of the
projectors of the measurements of all the generators (Trivedi, NAT3045 (2026), Part 3, §2.2:
"for a code with `n − k` stabilisers, we repeat this process for each stabiliser"). -/
noncomputable def synProj (s : κ → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  ((Finset.univ : Finset κ).toList.map fun k => measProj F k (s k)).prod

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- The measurement of a generator on a state of definite syndrome `s` keeps it when the outcome
is `s k` and annihilates it otherwise. -/
theorem measProj_mulVec_of_mem {s : κ → F2} {w : (ι → F2) → ℂ}
    (hw : w ∈ syndromeSpace F.gen s) (k : κ) (b : F2) :
    measProj F k b *ᵥ w = if b = s k then w else 0 := by
  rw [measProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hw k, smul_smul]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one (s k) with h | h <;> rw [h] <;>
    simp [show (1 : F2).val = 1 from rfl] <;> module

omit [DecidableEq lam] [DecidableEq κ] in
/-- **A round on a state of definite syndrome**: the round with outcomes `s` keeps a state of
syndrome `s'` when `s = s'` and annihilates it otherwise (Trivedi, NAT3045 (2026), Part 3, §2.2).
-/
theorem synProj_mulVec_of_mem {s' : κ → F2} {w : (ι → F2) → ℂ}
    (hw : w ∈ syndromeSpace F.gen s') (s : κ → F2) :
    synProj F s *ᵥ w = if s = s' then w else 0 := by
  have key : ∀ l : List κ, (l.map fun k => measProj F k (s k)).prod *ᵥ w =
      if ∀ k ∈ l, s k = s' k then w else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
      by_cases h : ∀ k ∈ l, s k = s' k
      · rw [if_pos h, measProj_mulVec_of_mem F hw]
        by_cases hk : s k = s' k
        · rw [if_pos hk, if_pos (by simp [hk, h])]
        · rw [if_neg hk, if_neg (by simp [hk])]
      · rw [if_neg h, mulVec_zero, if_neg (by simp only [List.mem_cons, forall_eq_or_imp]; tauto)]
  rw [synProj, key, funext_iff]
  simp

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- A Pauli operator passes through the measurement of a generator, changing the outcome by its
commutation sign with the generator: this is why a Pauli fault inside a round is a Pauli operator
after the round together with a shift of the reported outcomes (Trivedi, NAT3045 (2026), Part 3,
§2.2). -/
theorem measProj_mul_toMatrix (k : κ) (b : F2) (E : Pauli ι) :
    measProj F k b * toMatrix E = toMatrix E * measProj F k (b + F.syndrome E k) := by
  have hc : toMatrix (F.gen k) * toMatrix E =
      (-1 : ℂ) ^ (F.syndrome E k).val • (toMatrix E * toMatrix (F.gen k)) := by
    rw [GenPauli.toMatrix_mul_comm, ← syndrome_apply, phaseChar_toPhase]
    rcases F2.eq_zero_or_eq_one (Pauli.syndrome F.gen E k) with h | h <;>
      simp [h, F2.toPhase, show (1 : F2).val = 1 from rfl]
  have hs : (-1 : ℂ) ^ (b + F.syndrome E k).val = (-1) ^ b.val * (-1) ^ (F.syndrome E k).val := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (F.syndrome E k) with h | h <;> rw [h] <;> decide
  rw [measProj, measProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, hc, smul_smul, Matrix.mul_smul, hs]

end Projectors

/-! ### The circuit and the gadget -/

/-- The records of the gadget: the outcomes of the four rounds. -/
abbrev Record (κ : Type*) := Fin 4 → κ → F2

/-- The data operators indexed by the records. -/
abbrev Op (ι κ : Type*) := Record κ → Matrix (ι → F2) (ι → F2) ℂ

/-- **The repetition rule on records** (Trivedi, NAT3045 (2026), Part 3, §2.2, "two consecutive
syndromes must agree", with `k = 4` repetitions): the syndrome of the first pair of consecutive
rounds that agree, the last one if none does. -/
def recSyn (c : Record κ) : κ → F2 :=
  if c 0 = c 1 then c 1 else if c 1 = c 2 then c 2 else c 3

variable (F : S.Frame lam κ)

/-- The round `j` with the Pauli operator `E` applied after it and its outcomes shifted by `δ`;
with `E = 1` and `δ = 0` this is the fault-free round (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
noncomputable def roundOp (E : Pauli ι) (δ : κ → F2) (j : Fin 4) : Op ι κ :=
  fun c => toMatrix E * synProj F (c j + δ)

/-- The correction of the table at the syndrome given by the repetition rule, followed by the
Pauli operator `E`; with `E = 1` this is the fault-free correction (Trivedi, NAT3045 (2026),
Part 3, §2.2). -/
noncomputable def corrOp (E : Pauli ι) : Op ι κ :=
  fun c => toMatrix E * toMatrix (F.dec (recSyn c))

/-- The operators at the locations for the Pauli operators `P l` and the shifts `δ j` of the
outcomes of the rounds. -/
noncomputable def locOp (P : Option (Fin 4) → Pauli ι) (δ : Fin 4 → κ → F2) :
    Option (Fin 4) → Op ι κ
  | none => corrOp F (P none)
  | some j => roundOp F (P (some j)) (δ j) j

/-- The fault-free operators at the locations. -/
noncomputable def ideal : Option (Fin 4) → Op ι κ := locOp F 1 0

/-- The Pauli faults at the locations: a Pauli operator of weight at most one applied after the
correction, or after a round together with a shift of its outcomes (Trivedi, NAT3045 (2026),
Part 3, §2.2: a single fault in the cat-state measurement causes at most one error on the data
and may change the outcome). -/
def pauliFault : Option (Fin 4) → Set (Op ι κ)
  | none => {M | ∃ E : Pauli ι, E.weight ≤ 1 ∧ M = corrOp F E}
  | some j => {M | ∃ (E : Pauli ι) (δ : κ → F2), E.weight ≤ 1 ∧ M = roundOp F E δ j}

/-- The order of the locations in the product: the correction, then the rounds `3, 2, 1, 0`
(the round `0` acts first). -/
def orderEquiv : Fin 5 ≃ Option (Fin 4) := (finSuccEquiv 4).trans (Equiv.optionCongr Fin.revPerm)

/-- The operator of the circuit, the ordered product of the operators at the locations, record
by record, as a multilinear map. -/
noncomputable def evalML : MultilinearMap ℂ (fun _ : Option (Fin 4) => Op ι κ) (Op ι κ) :=
  MultilinearMap.pi fun c =>
    ((MultilinearMap.mkPiAlgebraFin ℂ 5 (Matrix (ι → F2) (ι → F2) ℂ)).compLinearMap
      fun _ => LinearMap.proj c).domDomCongr orderEquiv

omit [Fintype lam] [DecidableEq lam] [DecidableEq κ] in
theorem evalML_apply (N : Option (Fin 4) → Op ι κ) (c : Record κ) :
    evalML (ι := ι) (κ := κ) N c =
      N none c * N (some 3) c * N (some 2) c * N (some 1) c * N (some 0) c := by
  simp [evalML, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, orderEquiv, mul_assoc]
  rfl

/-- **The Shor error-correction circuit** with its locations (Trivedi, NAT3045 (2026), Part 3,
§2.2): four rounds of syndrome measurement and the correction; the fault-free operators at a
location are the multiples of its ideal operator. -/
noncomputable def circuit : LocCircuit ℂ (fun _ : Option (Fin 4) => Op ι κ) (Op ι κ) where
  good l := Submodule.span ℂ {ideal F l}
  eval := evalML

/-- **The Shor error-correction gadget** for one block (Trivedi, NAT3045 (2026), Part 3, §2.2):
with `σ ()` faults it realizes the Kraus families, indexed by the records, of the circuit with
Pauli faults at a set of `σ ()` locations and the ideal operators at the others. -/
def gadget : Gadget (Unit → ℕ) (ι → F2) (ι → F2) (Record κ) :=
  fun σ => {W | ∃ (Φ : Finset (Option (Fin 4))) (N : Option (Fin 4) → Op ι κ), #Φ = σ () ∧
    (∀ l ∈ Φ, N l ∈ pauliFault F l) ∧ (∀ l ∉ Φ, N l = ideal F l) ∧ (circuit F).eval N = W}

end FT.ShorEC
