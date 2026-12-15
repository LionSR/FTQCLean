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
      · rw [ite_eq_left h, measProj_mulVec_of_mem F hw]
        by_cases hk : s k = s' k
        · rw [ite_eq_left hk, ite_eq_left (by simpa [hk] using h)]
        · rw [ite_eq_right hk, ite_eq_right (by simp [hk])]
      · rw [ite_eq_right h, mulVec_zero,
          ite_eq_right fun h' => h fun x hx => h' x (List.mem_cons_of_mem k hx)]
  rw [synProj, key]
  simp [funext_iff]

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
  have hs : (-1 : ℂ) ^ (b + F.syndrome E k).val = (-1) ^ b.val * (-1) ^ (F.syndrome E k).val := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (F.syndrome E k) with h | h <;> rw [h] <;>
      simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]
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
noncomputable def evalML : MultilinearMap (RingHom.id ℂ) (fun _ : Option (Fin 4) => Op ι κ)
    (Op ι κ) :=
  MultilinearMap.pi fun c =>
    ((MultilinearMap.mkPiAlgebraFin ℂ 5 (Matrix (ι → F2) (ι → F2) ℂ)).compLinearMap
      fun _ => LinearMap.proj c).domDomCongr orderEquiv

omit [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- The operator of the circuit at the record `c`: the correction after the rounds `3, 2, 1, 0`.
-/
theorem evalML_apply (N : Option (Fin 4) → Op ι κ) (c : Record κ) :
    evalML (ι := ι) (κ := κ) N c =
      N none c * N (some 3) c * N (some 2) c * N (some 1) c * N (some 0) c := by
  simp [evalML, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, orderEquiv, mul_assoc]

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

/-! ### Kraus operators with Pauli faults on code states with Pauli errors -/

/-- The error on the data before the round `n`, for the input error `A` and the Pauli operators
`P` applied after the rounds. -/
def traj (P : Option (Fin 4) → Pauli ι) (A : Pauli ι) : ℕ → Pauli ι
  | 0 => A
  | n + 1 => (if h : n < 4 then P (some ⟨n, h⟩) else 1) * traj P A n

/-- The record produced from the input error `A`: the round `j` reports the syndrome of the error
before it, shifted by `δ j`. -/
def recOf (P : Option (Fin 4) → Pauli ι) (δ : Fin 4 → κ → F2) (A : Pauli ι) : Record κ :=
  fun j => F.syndrome (traj P A j) + δ j

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- A Pauli operator applied to a code state has the syndrome of the operator. -/
theorem toMatrix_mulVec_mem_syndromeSpace_syndrome (A : Pauli ι) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) : toMatrix A *ᵥ ψ ∈ syndromeSpace F.gen (F.syndrome A) := by
  rw [← F.isBasis.isGeneratedBy.syndromeSpace_zero] at hψ
  simpa using toMatrix_mulVec_mem_syndromeSpace A hψ

omit [DecidableEq lam] [DecidableEq κ] in
/-- One round with a Pauli fault, on a code state with the Pauli error `A'`. -/
theorem roundOp_mulVec (E A' : Pauli ι) (d : κ → F2) (j : Fin 4) (c : Record κ)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    roundOp F E d j c *ᵥ (toMatrix A' *ᵥ ψ) =
      if c j = F.syndrome A' + d then toMatrix (E * A') *ᵥ ψ else 0 := by
  rw [roundOp, ← mulVec_mulVec,
    synProj_mulVec_of_mem F (toMatrix_mulVec_mem_syndromeSpace_syndrome F A' hψ)]
  have hiff : c j + d = F.syndrome A' ↔ c j = F.syndrome A' + d := by
    constructor
    · intro h; rw [← h]; simp [add_assoc, F2.vec_add_self]
    · intro h; rw [h]; simp [add_assoc, F2.vec_add_self]
  by_cases h : c j = F.syndrome A' + d
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, mulVec_mulVec, map_mul]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mulVec_zero]

omit [DecidableEq lam] [DecidableEq κ] in
/-- **The Kraus operators with Pauli faults on code states with Pauli errors** (Trivedi,
NAT3045 (2026), Part 3, §2.2). For the Pauli operators `P` and the outcome shifts `δ` at the
locations, on the code state `ψ` with the Pauli error `A`, the Kraus operator of the record `c`
vanishes unless `c` is the record `recOf F P δ A` produced by the error, and then it applies the
Pauli operator `P none · dec (recSyn c) · traj P A 4`. -/
theorem evalML_locOp_mulVec (P : Option (Fin 4) → Pauli ι) (δ : Fin 4 → κ → F2) (A : Pauli ι)
    (c : Record κ) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    evalML (locOp F P δ) c *ᵥ (toMatrix A *ᵥ ψ) =
      if c = recOf F P δ A then toMatrix (P none * F.dec (recSyn c) * traj P A 4) *ᵥ ψ
      else 0 := by
  have h1 : traj P A 1 = P (some 0) * A := rfl
  have h2 : traj P A 2 = P (some 1) * traj P A 1 := rfl
  have h3 : traj P A 3 = P (some 2) * traj P A 2 := rfl
  have h4 : traj P A 4 = P (some 3) * traj P A 3 := rfl
  have hc : c = recOf F P δ A ↔ c 0 = recOf F P δ A 0 ∧ c 1 = recOf F P δ A 1 ∧
      c 2 = recOf F P δ A 2 ∧ c 3 = recOf F P δ A 3 := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    rfl
  rw [evalML_apply]
  simp only [← mulVec_mulVec, locOp]
  rw [roundOp_mulVec F _ _ _ _ _ hψ]
  by_cases e0 : c 0 = F.syndrome A + δ 0
  swap
  · rw [ite_eq_right e0, mulVec_zero, mulVec_zero, mulVec_zero, mulVec_zero,
      ite_eq_right fun h => e0 ((hc.1 h).1)]
  rw [ite_eq_left e0, roundOp_mulVec F _ _ _ _ _ hψ]
  by_cases e1 : c 1 = F.syndrome (P (some 0) * A) + δ 1
  swap
  · rw [ite_eq_right e1, mulVec_zero, mulVec_zero, mulVec_zero,
      ite_eq_right fun h => e1 (by rw [(hc.1 h).2.1]; rfl)]
  rw [ite_eq_left e1, roundOp_mulVec F _ _ _ _ _ hψ]
  by_cases e2 : c 2 = F.syndrome (P (some 1) * (P (some 0) * A)) + δ 2
  swap
  · rw [ite_eq_right e2, mulVec_zero, mulVec_zero,
      ite_eq_right fun h => e2 (by rw [(hc.1 h).2.2.1]; rfl)]
  rw [ite_eq_left e2, roundOp_mulVec F _ _ _ _ _ hψ]
  by_cases e3 : c 3 = F.syndrome (P (some 2) * (P (some 1) * (P (some 0) * A))) + δ 3
  swap
  · rw [ite_eq_right e3, mulVec_zero, ite_eq_right fun h => e3 (by rw [(hc.1 h).2.2.2]; rfl)]
  rw [ite_eq_left e3, ite_eq_left (hc.2 ⟨e0, e1, e2, e3⟩), corrOp, ← map_mul, mulVec_mulVec,
    ← map_mul, h4, h3, h2, h1]

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
include F in
/-- Every state is a combination of code states acted on by Pauli operators: the syndrome spaces
span the whole space, and the syndrome space of `s` is the image of the code space under the
coset representative `dec s` (Gottesman, Section 3.4.1, p. 52). -/
theorem span_toMatrix_mulVec_codeSpace [Finite κ] :
    Submodule.span ℂ {φ | ∃ A : Pauli ι, ∃ ψ ∈ S.codeSpace, φ = toMatrix A *ᵥ ψ} = ⊤ := by
  have hgen := F.isBasis.isGeneratedBy
  rw [eq_top_iff, ← iSup_syndromeSpace hgen.isHermitian hgen.commute, iSup_le_iff]
  intro s φ hφ
  refine Submodule.subset_span ⟨F.dec s, toMatrix (F.dec s)⁻¹ *ᵥ φ, ?_, ?_⟩
  · have h := toMatrix_mulVec_mem_syndromeSpace (F.dec s)⁻¹ hφ
    rwa [syndrome_inv, F.syndrome_dec, F2.vec_add_self, hgen.syndromeSpace_zero] at h
  · rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

/-! ### Runs of the gadget -/

/-- The run of syndrome measurements (`FT.ShorEC.Run`) made by the circuit with Pauli faults `P`
and outcome shifts `δ`, faulty at most on `Φ`, on the input error `A`: the errors are the
trajectory of `A`, the syndromes the record produced, and the faulty rounds those in `Φ`. -/
def toRun (Φ : Finset (Option (Fin 4))) (P : Option (Fin 4) → Pauli ι) (δ : Fin 4 → κ → F2)
    (A : Pauli ι) (hP : ∀ l, (P l).weight ≤ 1)
    (hΦ : ∀ j : Fin 4, some j ∉ Φ → P (some j) = 1 ∧ δ j = 0) : Run F 4 where
  err := traj P A
  syn n := if h : n < 4 then recOf F P δ A ⟨n, h⟩ else 0
  faulty := (univ.filter fun j : Fin 4 => some j ∈ Φ).image Fin.val
  faulty_lt i hi := by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact j.isLt
  good i hi hf := by
    have hj : some ⟨i, hi⟩ ∉ Φ := fun h => hf (mem_image.mpr ⟨⟨i, hi⟩, by simp [h], rfl⟩)
    obtain ⟨h1, h2⟩ := hΦ _ hj
    refine ⟨?_, ?_⟩
    · simp [traj, hi, h1]
    · simp [hi, recOf, h2]
  bad i hi := by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact ⟨P (some j), hP _, by simp [traj, j.isLt]⟩

section Run

variable {Φ : Finset (Option (Fin 4))} {P : Option (Fin 4) → Pauli ι} {δ : Fin 4 → κ → F2}
  {A : Pauli ι} (hP : ∀ l, (P l).weight ≤ 1)
  (hΦ : ∀ j : Fin 4, some j ∉ Φ → P (some j) = 1 ∧ δ j = 0)

omit [DecidableEq ι] [DecidableEq lam] [DecidableEq κ] in
/-- The output error of the run, with the operator of the correction location, is the operator
of the circuit on the record produced. -/
theorem mul_toRun_out :
    P none * (toRun F Φ P δ A hP hΦ).out =
      P none * F.dec (recSyn (recOf F P δ A)) * traj P A 4 := by
  rw [mul_assoc]
  rfl

omit [DecidableEq ι] [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- The weight of the fault at the correction and the number of faulty rounds add up to at most
the number of faults. -/
theorem weight_add_card_faulty_le (hnone : none ∉ Φ → P none = 1) :
    (P none).weight + #(toRun F Φ P δ A hP hΦ).faulty ≤ #Φ := by
  have h1 : #(toRun F Φ P δ A hP hΦ).faulty ≤ #(Φ.erase none) := by
    refine card_image_le.trans ?_
    rw [← card_map ⟨some, Option.some_injective _⟩]
    refine card_le_card fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hl
    simpa using hj
  by_cases hn : none ∈ Φ
  · have h2 := card_erase_of_mem hn
    have h3 := card_pos.mpr ⟨_, hn⟩
    have h4 := hP none
    omega
  · rw [hnone hn, GenPauli.weight_one, zero_add]
    rwa [erase_eq_of_notMem hn] at h1

end Run

omit [DecidableEq ι] [DecidableEq lam] [DecidableEq κ] in
/-- **EC-B for Shor error correction at the level of Pauli errors, with the count of faults**
(Trivedi, NAT3045 (2026), Part 3, §2.2, "verifying correctness"): as `FT.ShorEC.Run.ecB`, with
the error left after the element of the normalizer of weight at most the number of faults. -/
theorem Run.ecB_card {F : S.Frame lam κ} (R : Run F 4) (hmin : F.IsMinWeight)
    (hR : (R.err 0).weight + #R.faulty ≤ 1) :
    ∃ G N : Pauli ι, R.out = G * N ∧ G.weight ≤ #R.faulty ∧ N ∈ S.normalizer ∧ N.weight ≤ 2 := by
  obtain ⟨⟨G, hG, hGe⟩, -⟩ := R.exists_err (by omega)
  have hgen := F.isBasis.isGeneratedBy
  rcases R.usedSyn_eq (by omega) with h | h
  · refine ⟨G, G⁻¹ * R.out, by group, hG, hgen.syndrome_eq_zero_iff.mp ?_, ?_⟩
    · simp only [Run.out, h, hGe, syndrome_mul, syndrome_inv, StabCode.Frame.syndrome,
        F.syndrome_dec]
      funext k
      simp only [Pi.add_apply, Pi.zero_apply]
      abel_nf
      simp [CharTwo.two_eq_zero]
    · have h1 := GenPauli.weight_mul_le G⁻¹ R.out
      have h2 := GenPauli.weight_mul_le (F.dec (F.syndrome (R.err 0))) (G * R.err 0)
      have h3 := GenPauli.weight_mul_le G (R.err 0)
      have h4 := hmin (R.err 0)
      rw [GenPauli.weight_inv] at h1
      simp only [Run.out, h, hGe] at h1 ⊢
      omega
  · refine ⟨1, R.out, by simp, by simp, hgen.syndrome_eq_zero_iff.mp ?_, ?_⟩
    · simp only [Run.out, h, syndrome_mul, StabCode.Frame.syndrome, F.syndrome_dec]
      exact F2.vec_add_self _
    · have h2 := GenPauli.weight_mul_le (F.dec (F.syndrome (R.err 4))) (R.err 4)
      have h3 := GenPauli.weight_mul_le G (R.err 0)
      have h4 := hmin (R.err 4)
      simp only [Run.out, h]
      rw [hGe] at h2 h4 ⊢
      omega

/-! ### EC-A -/

omit [DecidableEq lam] [DecidableEq κ] in
/-- The Kraus families of the gadget are those of the circuit with Pauli operators of weight at
most one and outcome shifts at the faulty locations, and the ideal operators elsewhere. -/
theorem exists_locOp_of_mem {σ : Unit → ℕ} {W : Op ι κ} (hW : W ∈ gadget F σ) :
    ∃ (Φ : Finset (Option (Fin 4))) (P : Option (Fin 4) → Pauli ι) (δ : Fin 4 → κ → F2),
      #Φ = σ () ∧ (∀ l, (P l).weight ≤ 1) ∧ (∀ l ∉ Φ, P l = 1) ∧
        (∀ j, some j ∉ Φ → δ j = 0) ∧ W = evalML (locOp F P δ) := by
  obtain ⟨Φ, N, hcard, hf, hi, rfl⟩ := hW
  have h : ∀ l, ∃ (E : Pauli ι) (d : κ → F2), E.weight ≤ 1 ∧ (l ∉ Φ → E = 1 ∧ d = 0) ∧
      N l = locOp F (fun _ => E) (fun _ => d) l := by
    intro l
    by_cases hl : l ∈ Φ
    · cases l with
      | none =>
        obtain ⟨E, hE, he⟩ := hf none hl
        exact ⟨E, 0, hE, fun h => absurd hl h, he⟩
      | some j =>
        obtain ⟨E, d, hE, he⟩ := hf (some j) hl
        exact ⟨E, d, hE, fun h => absurd hl h, he⟩
    · refine ⟨1, 0, by simp, fun _ => ⟨rfl, rfl⟩, ?_⟩
      rw [hi l hl]
      cases l <;> rfl
  choose P d hP hΦ hN using h
  refine ⟨Φ, P, fun j => d (some j), hcard, hP, fun l hl => (hΦ l hl).1,
    fun j hj => (hΦ _ hj).2, ?_⟩
  change evalML N = _
  congr 1
  funext l
  rw [hN l]
  cases l <;> rfl

omit [DecidableEq lam] [DecidableEq κ] in
/-- **EC-A for the Shor gadget, `t = 1`** (Trivedi, NAT3045 (2026), Part 3, §2.2, "verifying
propagation"): with at most one fault, every Kraus operator maps every state into the code states
with at most as many errors as there are faults. -/
theorem ecA {σ : Unit → ℕ} (hσ : σ () ≤ 1) {W : Op ι κ} (hW : W ∈ gadget F σ) (c : Record κ)
    (v : (ι → F2) → ℂ) : W c *ᵥ v ∈ S.errorSpace (σ ()) := by
  obtain ⟨Φ, P, δ, hcard, hP, hΦ1, hΦ0, rfl⟩ := exists_locOp_of_mem F hW
  have hle : Submodule.span ℂ {φ | ∃ A : Pauli ι, ∃ ψ ∈ S.codeSpace, φ = toMatrix A *ᵥ ψ} ≤
      (S.errorSpace (σ ())).comap (evalML (locOp F P δ) c).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨A, ψ, hψ, rfl⟩
    change evalML (locOp F P δ) c *ᵥ (toMatrix A *ᵥ ψ) ∈ S.errorSpace (σ ())
    rw [evalML_locOp_mulVec F P δ A c hψ]
    split_ifs with hc
    · have hΦ : ∀ j : Fin 4, some j ∉ Φ → P (some j) = 1 ∧ δ j = 0 :=
        fun j hj => ⟨hΦ1 _ hj, hΦ0 j hj⟩
      have hw := weight_add_card_faulty_le F (A := A) hP hΦ (hΦ1 none)
      obtain ⟨G, N, hout, hG, hN⟩ := (toRun F Φ P δ A hP hΦ).ecA (by omega)
      rw [hc, ← mul_toRun_out F hP hΦ, hout, ← mul_assoc, map_mul, ← mulVec_mulVec]
      refine StabCode.toMatrix_mulVec_mem_errorSpace ?_
        (StabCode.toMatrix_mulVec_mem_codeSpace hN hψ)
      have := GenPauli.weight_mul_le (P none) G
      omega
    · exact zero_mem _
  exact hle (span_toMatrix_mulVec_codeSpace F ▸ Submodule.mem_top)

/-! ### EC-B -/

/-- A power of `i` has modulus one. -/
theorem I_pow_mul_star_I_pow (n : ℕ) : Complex.I ^ n * star (Complex.I ^ n) = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg,
    one_pow]

/-- A common phase of the two vectors does not change the decoded output. -/
theorem decodeOut_smul_smul {Λ K B : Type*} [Fintype K] [Fintype B] (D : K → Matrix Λ (ι → F2) ℂ)
    (W : B → Matrix (ι → F2) (ι → F2) ℂ) {a : ℂ} (ha : a * star a = 1) (u v : (ι → F2) → ℂ) :
    decodeOut D W (a • u) (a • v) = decodeOut D W u v := by
  rw [decodeOut_smul_left, decodeOut_smul_right, smul_smul, ha, one_smul]

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- An element of `S` up to phase acts on all code states by one phase. -/
theorem exists_forall_toMatrix_mulVec_eq {P : Pauli ι} (hP : P.toSymp ∈ S.hat) :
    ∃ k : ZMod 4, ∀ ψ ∈ S.codeSpace, toMatrix P *ᵥ ψ = Complex.I ^ k.val • ψ := by
  obtain ⟨a, ha⟩ := StabCode.toSymp_mem_hat_iff.1 hP
  refine ⟨-a, fun ψ hψ => ?_⟩
  have hPe : P = GenPauli.scalar (-a) * (GenPauli.scalar a * P) := by
    rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
  rw [hPe, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    StabCode.mem_codeSpace.1 hψ _ ha]

variable (z : F.toLogicalFrame.ZeroState)

omit [DecidableEq κ] in
/-- The Kraus operator of the ideal decoder at the syndrome `k` on an encoded state with the
Pauli error `E` (Gottesman, Section 3.4.3, p. 55). -/
theorem decodeKraus_mulVec (E : Pauli ι) (k : κ → F2) (φ : (lam → F2) → ℂ) :
    F.decodeKraus z k *ᵥ (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ φ)) =
      if k = F.syndrome E then toMatrix (F.logicalAction E 0) *ᵥ φ else 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, StabCode.Frame.decodeKraus_mul_toMatrix_mul_encoderMatrix]
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
/-- Encoded states are code states. -/
theorem encoderMatrix_mulVec_mem_codeSpace (φ : (lam → F2) → ℂ) :
    F.encoderMatrix z *ᵥ φ ∈ S.codeSpace := by
  rw [← F.toLogicalFrame.range_encoderMatrix z]
  exact LinearMap.mem_range_self _ φ

/-- **The ideal decoder corrects one error** (Trivedi, NAT3045 (2026), Part 3, §1.2, the decoder;
Gottesman, Theorem 3.5, p. 51): for a table of least weight and a code of distance at least
three, decoding an encoded state with an error of weight at most one returns the encoded state. -/
theorem decodeOut_toMatrix_encoder_of_weight_le_one (hmin : F.IsMinWeight) (hd : S.DistGE 3)
    {G : Pauli ι} (hG : G.weight ≤ 1) (φ φ' : (lam → F2) → ℂ) :
    decodeOut (F.decodeKraus z) (idK (ι → F2)) (toMatrix G *ᵥ (F.encoderMatrix z *ᵥ φ))
        (toMatrix G *ᵥ (F.encoderMatrix z *ᵥ φ')) = vecMulVec φ (star φ') := by
  rw [F.decodeOut_toMatrix_mulVec_encoderMatrix z G φ φ']
  have h0 := F.logicalAction_toSymp_eq_zero hmin (t := 1) hd hG
  rw [GenPauli.toSymp_eq_zero_iff] at h0
  rw [h0, toMatrix_scalar, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, star_smul,
    smul_vecMulVec, vecMulVec_smul, smul_smul, I_pow_mul_star_I_pow, one_smul]

omit [Fintype κ] [DecidableEq κ] in
/-- For a table of least weight and a code of distance at least three, the code states with at
most `r ≤ 1` errors are spanned by the encoded states acted on by the entries of the table of
weight at most `r`: an error of weight at most one is its table entry up to an element of the
stabilizer and a phase. -/
theorem errorSpace_le_span (hmin : F.IsMinWeight) (hd : S.DistGE 3) {r : ℕ} (hr : r ≤ 1) :
    S.errorSpace r ≤ Submodule.span ℂ {u | ∃ (s : κ → F2) (φ : (lam → F2) → ℂ),
      (F.dec s).weight ≤ r ∧ u = toMatrix (F.dec s) *ᵥ (F.encoderMatrix z *ᵥ φ)} := by
  rw [StabCode.errorSpace, Submodule.span_le]
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, F.encoderMatrix z *ᵥ φ = ψ := by
    rw [← F.toLogicalFrame.range_encoderMatrix z] at hψ
    exact hψ
  have hN : (F.dec (F.syndrome E))⁻¹ * E ∈ S.normalizer := by
    rw [← F.isBasis.isGeneratedBy.syndrome_eq_zero_iff, syndrome_mul, syndrome_inv,
      F.syndrome_dec, F2.vec_add_self]
  have hw : ((F.dec (F.syndrome E))⁻¹ * E).weight < 3 := by
    have h1 := GenPauli.weight_mul_le (F.dec (F.syndrome E))⁻¹ E
    rw [GenPauli.weight_inv] at h1
    have h2 := hmin E
    omega
  obtain ⟨k, hk⟩ := StabCode.exists_toMatrix_mulVec_eq_of_toSymp_mem_hat (hd _ hN hw)
    (encoderMatrix_mulVec_mem_codeSpace F z φ)
  have heq : toMatrix E *ᵥ (F.encoderMatrix z *ᵥ φ) =
      Complex.I ^ k.val • (toMatrix (F.dec (F.syndrome E)) *ᵥ (F.encoderMatrix z *ᵥ φ)) := by
    conv_lhs => rw [show E = F.dec (F.syndrome E) * ((F.dec (F.syndrome E))⁻¹ * E) by group]
    rw [map_mul, ← mulVec_mulVec, hk, mulVec_smul]
  rw [Set.mem_ofPred_eq, heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, φ, (hmin E).trans hE, rfl⟩)

/-- **EC-B for the Shor gadget, `t = 1`** (Trivedi, NAT3045 (2026), Part 3, §2.2, "verifying
correctness"): for a code of distance at least three with a table of least weight, if the input
has at most `r` errors and the gadget has `σ` faults with `r + σ ≤ 1`, decoding the output equals
decoding the input. -/
theorem ecB (hmin : F.IsMinWeight) (hd : S.DistGE 3) {σ r : Unit → ℕ} (hrσ : r () + σ () ≤ 1)
    {W : Op ι κ} (hW : W ∈ gadget F σ) {u v : (ι → F2) → ℂ} (hu : u ∈ S.errorSpace (r ()))
    (hv : v ∈ S.errorSpace (r ())) :
    decodeOut (F.decodeKraus z) W u v = decodeOut (F.decodeKraus z) (idK (ι → F2)) u v := by
  obtain ⟨Φ, P, δ, hcard, hP, hΦ1, hΦ0, rfl⟩ := exists_locOp_of_mem F hW
  have hΦ : ∀ j : Fin 4, some j ∉ Φ → P (some j) = 1 ∧ δ j = 0 :=
    fun j hj => ⟨hΦ1 _ hj, hΦ0 j hj⟩
  have hmem := encoderMatrix_mulVec_mem_codeSpace F z
  have hu' := errorSpace_le_span F z hmin hd (r := r ()) (by omega) hu
  have hv' := errorSpace_le_span F z hmin hd (r := r ()) (by omega) hv
  refine decodeOut_eq_of_mem_span ?_ hu' hv'
  rintro _ ⟨s, φ, hs, rfl⟩ _ ⟨s', φ', hs', rfl⟩
  rw [decodeOut_eq_sum_idK]
  by_cases hss : s = s'
  · subst hss
    rw [Finset.sum_eq_single (recOf F P δ (F.dec s)) (fun c _ hc => by
      rw [evalML_locOp_mulVec F P δ _ c (hmem φ), ite_eq_right hc, decodeOut_zero_left])
      (by simp), evalML_locOp_mulVec F P δ _ _ (hmem φ),
      evalML_locOp_mulVec F P δ _ _ (hmem φ'), ite_eq_left rfl, ite_eq_left rfl]
    have hw := weight_add_card_faulty_le F (A := F.dec s) hP hΦ (hΦ1 none)
    obtain ⟨G, N, hout, hG, hN, hNw⟩ := (toRun F Φ P δ (F.dec s) hP hΦ).ecB_card hmin (by
      change (F.dec s).weight + _ ≤ 1
      omega)
    obtain ⟨k, hk⟩ := exists_forall_toMatrix_mulVec_eq (hd N hN (by omega))
    rw [← mul_toRun_out F hP hΦ, hout, ← mul_assoc, map_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      hk _ (hmem φ), hk _ (hmem φ'), mulVec_smul, mulVec_smul,
      decodeOut_smul_smul _ _ (I_pow_mul_star_I_pow _),
      decodeOut_toMatrix_encoder_of_weight_le_one F z hmin hd (by
        have := GenPauli.weight_mul_le (P none) G
        omega),
      decodeOut_toMatrix_encoder_of_weight_le_one F z hmin hd (by omega)]
  · have hrec : recOf F P δ (F.dec s) ≠ recOf F P δ (F.dec s') := by
      intro h
      apply hss
      rcases Nat.lt_or_ge (r ()) 1 with hr | hr
      · have h0 : ∀ t : κ → F2, (F.dec t).weight ≤ r () → t = 0 := fun t ht => by
          have h1 : (F.dec t).weight = 0 := by omega
          rw [GenPauli.weight_eq_zero] at h1
          have h2 := F.syndrome_dec t
          rw [h1, syndrome_scalar] at h2
          exact h2.symm
        rw [h0 s hs, h0 s' hs']
      · have hΦe : Φ = ∅ := card_eq_zero.mp (by omega)
        have h0 := congrFun h 0
        simpa [recOf, traj, hΦ0 0 (by simp [hΦe]), F.syndrome_dec] using h0
    rw [Finset.sum_eq_zero fun c _ => ?_]
    · rw [decodeOut_idK]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [decodeKraus_mulVec, decodeKraus_mulVec]
      simp only [StabCode.Frame.syndrome, F.syndrome_dec]
      by_cases hk : k = s
      · rw [ite_eq_right (hk ▸ hss : k ≠ s'), star_zero, vecMulVec_zero]
      · rw [ite_eq_right hk, zero_vecMulVec]
    · rw [evalML_locOp_mulVec F P δ _ c (hmem φ), evalML_locOp_mulVec F P δ _ c (hmem φ')]
      by_cases hc : c = recOf F P δ (F.dec s)
      · rw [ite_eq_right (fun h => hrec (hc.symm.trans h)), decodeOut_zero_right]
      · rw [ite_eq_right hc, decodeOut_zero_left]

/-- **Shor error correction is fault tolerant for `t = 1`** (Trivedi, NAT3045 (2026), Part 3,
§2.2): for a stabilizer code of distance at least three with a correction table of least weight,
the Shor gadget satisfies (EC-A) and (EC-B) for one fault on the register of the code. -/
theorem isFTEC (hmin : F.IsMinWeight) (hd : S.DistGE 3) : IsFTEC 1 (F.codeReg z) (gadget F) where
  prop σ hσ W hW c v := by
    rw [StabCode.Frame.codeReg_err]
    exact ecA F (hσ ()) hW c v
  correct σ r hrσ W hW u hu v hv := by
    rw [StabCode.Frame.codeReg_dec]
    exact ecB F z hmin hd (hrσ ()) hW (by simpa using hu) (by simpa using hv)

/-! ### Arbitrary faults -/

omit [DecidableEq lam] [DecidableEq κ] in
/-- **EC-A for faults in the span of the Pauli faults** (Trivedi, NAT3045 (2026), Part 3, §1.2:
"by linearity, we can instead ensure that they are satisfied for only Pauli faults"; Gottesman,
Theorem 10.1). If the operators at the locations of a fault path `Φ` with at most one location
lie in the span of the Pauli faults there, and the operators elsewhere are fault-free, every
Kraus operator of the circuit maps every state into the code states with at most `#Φ` errors. -/
theorem ecA_of_mem_span {Φ : Finset (Option (Fin 4))} (hΦ : #Φ ≤ 1)
    {N : Option (Fin 4) → Op ι κ} (hN : ∀ l ∈ Φ, N l ∈ Submodule.span ℂ (pauliFault F l))
    (hgood : (circuit F).Supported Φ N) (c : Record κ) (v : (ι → F2) → ℂ) :
    (circuit F).eval N c *ᵥ v ∈ S.errorSpace #Φ := by
  classical
  let Pr : Submodule ℂ (Op ι κ) :=
    { carrier := {W | ∀ c v, W c *ᵥ v ∈ S.errorSpace #Φ}
      add_mem' := fun {W₁ W₂} h₁ h₂ c v => by
        simpa [add_mulVec] using add_mem (h₁ c v) (h₂ c v)
      zero_mem' := fun c v => by simp
      smul_mem' := fun a W h c v => by simpa [smul_mulVec] using Submodule.smul_mem _ a (h c v) }
  have key := (circuit F).eval.mem_of_forall_mem_span Pr
    (fun l => if l ∈ Φ then pauliFault F l else {ideal F l}) (fun N' hN' c v => ?_) N
    (fun l => ?_)
  · exact key c v
  · refine ecA F (σ := fun _ => #Φ) hΦ ⟨Φ, N', rfl, fun l hl => ?_, fun l hl => ?_, rfl⟩ c v
    · simpa [hl] using hN' l
    · simpa [hl] using hN' l
  · by_cases hl : l ∈ Φ
    · simpa [hl] using hN l hl
    · rw [ite_eq_right hl]
      exact hgood l hl

end FT.ShorEC
