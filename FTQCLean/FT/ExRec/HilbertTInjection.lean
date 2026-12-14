/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCorrect
import FTQCLean.FT.HilbertShorEC
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Clifford.Hierarchy

/-!
# The `T` gadget by magic-state injection in Hilbert space: Theorem 14.1 for the Steane code

`FTQCLean.FT.ExRec.Magic` proves Theorem 14.1 for a `T` exRec in the Pauli-frame model only, and
`FTQCLean.FT.ExRec.HilbertCorrect` proves it in Hilbert space for gadgets realizing frame gadgets
(Clifford gadgets). This file constructs the `T` gadget of the Steane code by magic-state
injection as a Hilbert-space circuit with locations and proves Theorem 14.1 for its exRec with
the Steane EC circuits of `FTQCLean.FT.HilbertECCircuits`, `t = 1`, under arbitrary CP faults.

## The gadget

* **Register** `Fin 2 × ι`: the data block `0` and the ancilla block `1`.
* **Magic ancilla**: a preparation circuit `PA` whose Pauli branches are multiples of the encoded
  magic state `A` with a Pauli error of weight at most the number of faults (`RealizesMagic`, the
  PPP and PCP of a magic-state preparation). For the Steane code `A = T̄ |+̄⟩` (`magicA`,
  `magicA_eq`), prepared ideally and followed by a fault location on each qubit (`magicPrep`).
* **Injection** (`tCircuit`, Gottesman, Section 13.2): transversal `CNOT` from the data to the
  ancilla, transversal `Z` measurement of the ancilla with the record `m`, and the transversal
  `S†` on the data when the decoded bit `bit m` is `1` (`corrMat`). For the Steane code `bit` is
  the parity of the nearest Hamming codeword (`decodeBit`) and `(S†)^⊗7` is the logical `S`
  (`sdag_tau`). Every gate, measurement and correction is a location carrying a fault operator
  (after it; before it for a measurement); the correction locations are there for both values of
  the bit. The value of the circuit is the Kraus operator of the noisy gadget for the record `m`.

## The argument

`tCircuit_chain` pushes the Pauli faults of a Pauli branch through the transversal `CNOT`, the
measurement and the correction: the branch maps `E ψ` to a multiple of `E' C (ψ · A(m + a + ·))`,
the ideal injection with the record shifted by the ancilla `X` error `a`, with the positions of
`E'` and `a` among the `wt E + #Ψ` positions of the input error and the faults. On the Steane
code, with `wt E + #Ψ ≤ 1`, the record is decoded correctly and the ideal injection with the
correction is `T̄` up to a scalar on codewords (`corrMat_dmul_eq`). This is the Pauli-branch
semantics of GPP and GCP (`RealizesGatePauli`), which gives the Hilbert GPP and GCP
(`RealizesGatePauli.isGa`) and, by Corollary 10.2, the same under arbitrary faults
(`isGa_of_realizesGatePauli`).

## Main statements

* `PauliFrame.TInjection.tCircuit_chain`: a Pauli branch of the injection circuit (any code).
* `PauliFrame.TInjection.RealizesGatePauli.isGa`, `PauliFrame.TInjection.isGa_of_realizesGatePauli`.
* `PauliFrame.TInjection.Ubar_mul_encoderMatrix`: the physical `Ubar` is the logical
  `T = R_{π/8}` (`Clifford.tGate`) for every frame with `Z̄ = Z^⊗7`.
* `PauliFrame.TInjection.steaneT_realizesGatePauli`, `PauliFrame.TInjection.steaneT_isGa`
  (**GPP and GCP of the Steane `T` gadget**, arbitrary faults, `t = 1`).
* `PauliFrame.TInjection.tExRec_rectCorrect`, `PauliFrame.TInjection.truncTExRec_rectCorrect`
  (**Theorem 14.1 for the `T` exRec of the Steane code**, untruncated and truncated, with Steane
  EC gadgets and arbitrary CP faults; `PauliFrame.TInjection.exists_frame_zbar` for the frames).
* `PauliFrame.TInjection.sum_steaneT_eval_one`: the fault-free gadget is trace preserving (up to
  the normalization `16` of the magic ancilla), `steaneT_eval_one` its Kraus operators.

## Explicit hypotheses and restrictions

* The magic ancilla is the ideal encoded `T̄ |+̄⟩` followed by a fault location on each qubit; a
  fault-tolerant preparation of it (distillation and verification) is not constructed. The
  generic statements only assume `RealizesMagic`.
* The persistent environment is not included here (arbitrary CP maps at the faulty locations).

## Remarks on the book

* `PauliFrame.RealizesGate` (a frame realization for *every* input Pauli error) fails for the
  `T` gadget: an input error of weight `≥ 2` can make the decoded record wrong, and the wrong
  correction `S̄` is not a Pauli frame on `T̄ χ`. Only inputs of weight at most `t - s` are needed
  for GPP and GCP (Definitions 10.10, 10.11), whence `RealizesGatePauli`.
* On the Steane code the transversal `S` is the logical `S†` (Section 11.3); the classically
  controlled correction of the injection is therefore the transversal `S†`. The gadget implements
  `T̄` up to a phase depending on the record (`1` or `e^{iπ/4}`), absorbed in the syndrome
  operator of Definition 14.8.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, 10.13, 10.14, Theorem 10.1, Corollary 10.2,
Sections 11.3, 12.3.1, 13.2 (Protocol 13.1), Definitions 14.5, 14.6, 14.8, Theorem 14.1.
-/

open Finset Matrix

namespace PauliFrame

namespace TInjection

open ECCircuit

/-! ### The gates of the injection circuit on two blocks -/

section Gates

variable {ι : Type*}

/-- The basis-state map of the transversal `CNOT` from the data block `0` (controls) to the
ancilla block `1` (targets) of the register `Fin 2 × ι`. -/
def cxMap (t : Fin 2 × ι → F2) : Fin 2 × ι → F2 :=
  fun q => t q + if q.1 = 1 then t (0, q.2) else 0

/-- The map of `Z` parts under the transversal `CNOT` from block `0` to block `1`: the `Z` parts of
the controls are increased by those of the targets. -/
def cxAdj (z : Fin 2 × ι → F2) : Fin 2 × ι → F2 :=
  fun q => z q + if q.1 = 0 then z (1, q.2) else 0

theorem cxMap_add (s t : Fin 2 × ι → F2) : cxMap (s + t) = cxMap s + cxMap t := by
  funext q
  simp only [cxMap, Pi.add_apply]
  split_ifs <;> ring

theorem cxMap_cxMap (t : Fin 2 × ι → F2) : cxMap (cxMap t) = t := by
  funext q
  by_cases hq : q.1 = 1 <;> simp [cxMap, hq, add_assoc, f2_add_self]

/-- Two-block dot products split over the blocks. -/
theorem dotProduct_two [Fintype ι] (z u : Fin 2 × ι → F2) :
    z ⬝ᵥ u = (fun i => z (0, i)) ⬝ᵥ (fun i => u (0, i)) +
      (fun i => z (1, i)) ⬝ᵥ (fun i => u (1, i)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cxAdj_dotProduct [Fintype ι] (z u : Fin 2 × ι → F2) :
    cxAdj z ⬝ᵥ u = z ⬝ᵥ cxMap u := by
  rw [dotProduct_two, dotProduct_two]
  simp only [cxAdj, cxMap, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]
  simp
  ring

variable [Fintype ι] [DecidableEq ι]

/-- **The transversal `CNOT`** from the data block `0` to the ancilla block `1`, a permutation
matrix. -/
noncomputable def cxMat : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (cxMap (ι := ι)))

theorem cxMat_mulVec (f : (Fin 2 × ι → F2) → ℂ) : cxMat *ᵥ f = f ∘ cxMap := by
  rw [cxMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The conjugate of a Pauli operator by the transversal `CNOT`: `X` propagates from the data to
the ancilla, `Z` from the ancilla to the data (Gottesman, Table 6.1). -/
def cxConj (P : Pauli (Fin 2 × ι)) : Pauli (Fin 2 × ι) :=
  ⟨cxMap P.x, cxAdj P.z, P.phase⟩

/-- **Pauli operators through the transversal `CNOT`.** -/
theorem cxMat_mulVec_toMatrix (P : Pauli (Fin 2 × ι)) (f : (Fin 2 × ι → F2) → ℂ) :
    cxMat *ᵥ (Pauli.toMatrix P *ᵥ f) = Pauli.toMatrix (cxConj P) *ᵥ (cxMat *ᵥ f) := by
  funext s
  rw [cxMat_mulVec, cxMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : cxMap (s + cxMap P.x) = cxMap s + P.x := by
    rw [cxMap_add, cxMap_cxMap]
  change _ = Pauli.phaseChar P.phase * sgn (cxAdj P.z ⬝ᵥ (s + cxMap P.x)) *
    f (cxMap (s + cxMap P.x))
  rw [h1, cxAdj_dotProduct, h1]

/-- The basis state of the register with the data block `d` and the ancilla block `m`. -/
def glueZ (d m : ι → F2) : Fin 2 × ι → F2 :=
  fun q => if q.1 = 0 then d q.2 else m q.2

/-- **The transversal `Z` measurement of the ancilla block** with the record `m`, as a linear map
from the states of the register to the states of the data block: `⟨m|` on the ancilla. -/
noncomputable def measZ (m : ι → F2) : Matrix (ι → F2) (Fin 2 × ι → F2) ℂ :=
  Matrix.of fun d t => if t = glueZ d m then 1 else 0

theorem measZ_mulVec (m : ι → F2) (Ψ : (Fin 2 × ι → F2) → ℂ) (d : ι → F2) :
    (measZ m *ᵥ Ψ) d = Ψ (glueZ d m) := by
  simp [measZ, mulVec, dotProduct]

/-- The `X` part of a two-block Pauli operator on the ancilla block. -/
def xAnc (P : Pauli (Fin 2 × ι)) : ι → F2 := fun i => P.x (1, i)

/-- The data block of a two-block Pauli operator, without phase. -/
def dataP (P : Pauli (Fin 2 × ι)) : Pauli ι := pullP0 (fun i => ((0 : Fin 2), i)) P

/-- **Pauli operators before the transversal `Z` measurement of the ancilla**: the `X` part on
the ancilla shifts the record, the `Z` part on the ancilla is a sign, and the data part acts on
the data. -/
theorem measZ_mulVec_toMatrix (m : ι → F2) (P : Pauli (Fin 2 × ι))
    (Ψ : (Fin 2 × ι → F2) → ℂ) :
    measZ m *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn ((fun i => P.z (1, i)) ⬝ᵥ (m + xAnc P))) •
        (Pauli.toMatrix (dataP P) *ᵥ (measZ (m + xAnc P) *ᵥ Ψ)) := by
  funext d
  rw [measZ_mulVec, toMatrix_mulVec_apply, Pi.smul_apply, toMatrix_mulVec_apply, measZ_mulVec]
  have hg : glueZ d m + P.x = glueZ (d + fun i => P.x (0, i)) (m + xAnc P) := by
    funext q
    obtain ⟨b, i⟩ := q
    fin_cases b <;> simp [glueZ, xAnc]
  rw [hg, dotProduct_two]
  simp only [dataP, pullP0, glueZ, Function.comp_def, sgn_add, smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, AddChar.map_zero_eq_one]
  ring

/-- The phase of the transversal `S†` on one qubit: `1` on `|0⟩`, `-i` on `|1⟩`. -/
noncomputable def sdagPhase (a : F2) : ℂ := if a = 0 then 1 else -Complex.I

/-- **The transversal `S†`** on the data block (`(S†)^⊗n`, diagonal). -/
noncomputable def sdagMat : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun d => ∏ i, sdagPhase (d i)

/-- The conjugate of a Pauli operator by the transversal `S†`, up to a phase: `X ↦ XZ`. -/
def sConj (P : Pauli ι) : Pauli ι := ⟨P.x, P.z + P.x, P.phase⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_sum (s : Finset ι) (f : ι → F2) : sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

theorem sdagPhase_shift (t x : F2) :
    sdagPhase t = sdagPhase x * sgn (x * (t + x)) * sdagPhase (t + x) := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    simp [sdagPhase, sgn_one, f2_add_self]

/-- **Pauli operators through the transversal `S†`**: up to a phase, `X^x Z^z ↦ X^x Z^{z + x}`. -/
theorem sdagMat_mulVec_toMatrix (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    sdagMat *ᵥ (Pauli.toMatrix P *ᵥ ψ) =
      (∏ i, sdagPhase (P.x i)) • (Pauli.toMatrix (sConj P) *ᵥ (sdagMat *ᵥ ψ)) := by
  funext t
  simp only [sdagMat, mulVec_diagonal, toMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, sConj]
  have hs : ∏ i, sdagPhase (t i) =
      (∏ i, sdagPhase (P.x i)) * sgn (P.x ⬝ᵥ (t + P.x)) * ∏ i, sdagPhase ((t + P.x) i) := by
    rw [dotProduct, sgn_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => sdagPhase_shift (t i) (P.x i)
  rw [hs, add_dotProduct, sgn_add]
  ring

omit [DecidableEq ι] in
theorem support_sConj (P : Pauli ι) : (sConj P).support = P.support := by
  ext i
  simp only [GenPauli.mem_support, sConj, Pi.add_apply]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_contra hc
      push Not at hc
      rw [hc.1, hc.2, add_zero] at h
      exact h rfl
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : P.x i = 0
      · exact Or.inr (by rw [hx, add_zero]; exact h)
      · exact Or.inl hx

/-- The classically controlled correction: the transversal `S†` when the decoded bit is `1`. -/
noncomputable def corrMat (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  if b = 0 then 1 else sdagMat

/-- The conjugate of a Pauli operator by the controlled correction, up to a phase. -/
def corrConj (b : F2) (P : Pauli ι) : Pauli ι :=
  if b = 0 then P else sConj P

theorem corrMat_mulVec_toMatrix (b : F2) (P : Pauli ι) :
    ∃ c : ℂ, ∀ ψ : (ι → F2) → ℂ, corrMat b *ᵥ (Pauli.toMatrix P *ᵥ ψ) =
      c • (Pauli.toMatrix (corrConj b P) *ᵥ (corrMat b *ᵥ ψ)) := by
  by_cases hb : b = 0
  · exact ⟨1, fun ψ => by simp [corrMat, corrConj, hb]⟩
  · refine ⟨∏ i, sdagPhase (P.x i), fun ψ => ?_⟩
    simp only [corrMat, corrConj, hb, ↓reduceIte]
    exact sdagMat_mulVec_toMatrix P ψ

omit [DecidableEq ι] in
theorem support_corrConj (b : F2) (P : Pauli ι) : (corrConj b P).support = P.support := by
  unfold corrConj
  split_ifs
  · rfl
  · exact support_sConj P

/-- The input of the injection circuit: the matrix of `ψ ↦ ψ ⊗ Γ`, the data on block `0` and the
ancilla state `Γ` on block `1`. It is linear in `Γ`. -/
noncomputable def embedA : ((ι → F2) → ℂ) →ₗ[ℂ] Matrix (Fin 2 × ι → F2) (ι → F2) ℂ where
  toFun Γ := Matrix.of fun t d =>
    if (fun i => t (0, i)) = d then Γ (fun i => t (1, i)) else 0
  map_add' Γ Γ' := by
    ext t d
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Γ := by
    ext t d
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem embedA_mulVec (Γ : (ι → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    embedA Γ *ᵥ ψ = tensor (pairEquiv ι) ψ Γ := by
  funext t
  simp only [Matrix.mulVec, dotProduct, embedA, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensor]
  simp [pairEquiv]
  ring

/-- **The ideal injection on a product state**: the transversal `CNOT` followed by the `Z`
measurement of the ancilla with the record `m` maps `ψ ⊗ Γ` to the pointwise product
`d ↦ ψ d Γ (m + d)`. -/
noncomputable def dmul (m : ι → F2) (Γ ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  fun d => ψ d * Γ (m + d)

theorem measZ_cxMat_tensor (m : ι → F2) (Γ ψ : (ι → F2) → ℂ) :
    measZ m *ᵥ (cxMat *ᵥ tensor (pairEquiv ι) ψ Γ) = dmul m Γ ψ := by
  funext d
  rw [measZ_mulVec, cxMat_mulVec, Function.comp_apply]
  simp only [tensor, dmul, cxMap, glueZ, pairEquiv]
  simp only [Fin.isValue, Equiv.coe_fn_mk, Sum.elim_inl, ↓reduceIte, zero_ne_one, add_zero,
    Sum.elim_inr, one_ne_zero]
  rfl

end Gates

/-! ### Position supports of two-block Pauli operators -/

section Positions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positions `i` of a two-block Pauli operator: the sites `i` such that it acts on `(0, i)`
or on `(1, i)`. Transversal gates keep the positions. -/
def posSupp (P : Pauli (Fin 2 × ι)) : Finset ι := P.support.image Prod.snd

theorem support_mul_subset {Q : Type*} [Fintype Q] [DecidableEq Q] (P R : Pauli Q) :
    (P * R).support ⊆ P.support ∪ R.support := by
  rw [GenPauli.support_def, GenPauli.toSymp_mul]
  exact Symp.support_add_subset _ _

theorem posSupp_mul (P R : Pauli (Fin 2 × ι)) : posSupp (P * R) ⊆ posSupp P ∪ posSupp R := by
  unfold posSupp
  rw [← Finset.image_union]
  exact Finset.image_subset_image (support_mul_subset P R)

theorem mem_posSupp_of {P : Pauli (Fin 2 × ι)} {b : Fin 2} {i : ι}
    (h : P.x (b, i) ≠ 0 ∨ P.z (b, i) ≠ 0) : i ∈ posSupp P :=
  Finset.mem_image.2 ⟨(b, i), GenPauli.mem_support.2 h, rfl⟩

theorem mem_posSupp {P : Pauli (Fin 2 × ι)} {i : ι} :
    i ∈ posSupp P ↔ ∃ b : Fin 2, P.x (b, i) ≠ 0 ∨ P.z (b, i) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨⟨b, j⟩, hq, rfl⟩ := Finset.mem_image.1 h
    exact ⟨b, GenPauli.mem_support.1 hq⟩
  · rintro ⟨b, h⟩
    exact mem_posSupp_of h

theorem posSupp_cxConj (P : Pauli (Fin 2 × ι)) : posSupp (cxConj P) ⊆ posSupp P := by
  intro i hi
  obtain ⟨b, hb⟩ := mem_posSupp.1 hi
  simp only [cxConj, cxMap, cxAdj] at hb
  by_contra hP
  have h0 : ∀ b' : Fin 2, P.x (b', i) = 0 ∧ P.z (b', i) = 0 := by
    intro b'
    by_contra hc
    exact hP (mem_posSupp_of (b := b') (by tauto))
  rcases hb with hb | hb
  · split_ifs at hb <;> simp [(h0 _).1] at hb
  · split_ifs at hb <;> simp [(h0 _).2] at hb

theorem posSupp_glueP (E P : Pauli ι) :
    posSupp (glueP (pairEquiv ι) E P) ⊆ E.support ∪ P.support := by
  intro i hi
  obtain ⟨b, hb⟩ := mem_posSupp.1 hi
  fin_cases b
  · refine Finset.mem_union_left _ (GenPauli.mem_support.2 ?_)
    simpa [glueP, pairEquiv] using hb
  · refine Finset.mem_union_right _ (GenPauli.mem_support.2 ?_)
    simpa [glueP, pairEquiv] using hb

theorem support_dataP (P : Pauli (Fin 2 × ι)) : (dataP P).support ⊆ posSupp P := by
  intro i hi
  exact mem_posSupp_of (b := 0) (by simpa [dataP, pullP0] using hi)

theorem mem_posSupp_of_xAnc {P : Pauli (Fin 2 × ι)} {i : ι} (h : xAnc P i ≠ 0) :
    i ∈ posSupp P :=
  mem_posSupp_of (b := 1) (Or.inl h)

/-- A layer of Pauli faults, one location per position `i` acting on qubits at position `i`, is
supported on the positions of the faulty locations. -/
theorem posSupp_lprod {P : ι → Pauli (Fin 2 × ι)} {Φ : Finset ι}
    {supp : ι → Finset (Fin 2 × ι)} (hs : ∀ i, ∀ q ∈ supp i, q.2 = i)
    (h1 : ∀ i ∈ Φ, (P i).support ⊆ supp i) (h2 : ∀ i ∉ Φ, P i = 1) :
    posSupp (lprod P) ⊆ Φ := by
  intro i hi
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨l, hl, hql⟩ := mem_support_lprod h1 h2 hq
  rw [hs l q hql]
  exact hl

end Positions

/-! ### The injection circuit with locations -/

section Circuit

variable {ι LA : Type*} [Fintype ι] [DecidableEq ι]

/-- The locations of the injection circuit: those of the preparation of the magic ancilla, then
one location on each position for the transversal `CNOT`, the `Z` measurement of the ancilla and
the classically controlled correction. -/
abbrev TLoc (ι LA : Type*) := LA ⊕ (ι ⊕ (ι ⊕ ι))

/-- The qubits of the locations of the injection circuit (data block `0`, ancilla block `1`). -/
def tSupp (PA : LocGadget ι LA ((ι → F2) → ℂ)) : TLoc ι LA → Finset (Fin 2 × ι)
  | Sum.inl l => (PA.supp l).image fun i => ((1 : Fin 2), i)
  | Sum.inr (Sum.inl i) => {(0, i), (1, i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {(1, i)}
  | Sum.inr (Sum.inr (Sum.inr i)) => {(0, i)}

/-- A layer of fault locations on the register, one on each position, followed (on the right) by
the matrix `F`: `N ↦ (∏ᵢ N i) F`. -/
noncomputable def layerT (F : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
      (Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) :=
  (LinearMap.mulRight ℂ F).compMultilinearMap (prodML ι _)

theorem layerT_pauli (F : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
    (P : ι → Pauli (Fin 2 × ι)) :
    layerT F (fun i => Pauli.toMatrix (P i)) = Pauli.toMatrix (lprod P) * F := by
  rw [layerT, LinearMap.compMultilinearMap_apply, prodML_toMatrix_lprod]
  rfl

/-- The layer of fault locations after the correction, on the data block: the fault operators
are restricted to the data block. -/
noncomputable def corrLayer :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  (prodML ι _).compLinearMap fun _ => restrictLin fun i : ι => ((0 : Fin 2), i)

/-- The magic ancilla as a multilinear function of the fault operators of its preparation,
restricted to the ancilla block. -/
noncomputable def ancPrep (PA : LocGadget ι LA ((ι → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : LA => Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
      ((ι → F2) → ℂ) :=
  PA.eval.compLinearMap fun _ => restrictLin fun i : ι => ((1 : Fin 2), i)

/-- `(M, R) ↦ R K M`: the measurement faults `M`, the readout and correction `K`, the correction
faults `R`. -/
noncomputable def measBil (K : Matrix (ι → F2) (Fin 2 × ι → F2) ℂ) :
    Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (Fin 2 × ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun M R => R * K * M)
    (fun M M' R => by rw [Matrix.mul_add])
    (fun c M R => by rw [Matrix.mul_smul])
    (fun M R R' => by rw [Matrix.add_mul, Matrix.add_mul])
    (fun c M R => by rw [Matrix.smul_mul, Matrix.smul_mul])

/-- `(C, V) ↦ V C`. -/
noncomputable def cnotBil :
    Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (Fin 2 × ι → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (Fin 2 × ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun C V => V * C)
    (fun C C' V => by rw [Matrix.mul_add])
    (fun c C V => by rw [Matrix.mul_smul])
    (fun C V V' => by rw [Matrix.add_mul])
    (fun c C V => by rw [Matrix.smul_mul])

/-- `(Γ, V) ↦ V (· ⊗ Γ)`. -/
noncomputable def ancBil :
    ((ι → F2) → ℂ) →ₗ[ℂ] Matrix (ι → F2) (Fin 2 × ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun Γ V => V * embedA Γ)
    (fun Γ Γ' V => by rw [map_add, Matrix.mul_add])
    (fun c Γ V => by rw [map_smul, Matrix.mul_smul])
    (fun Γ V V' => by rw [Matrix.add_mul])
    (fun c Γ V => by rw [Matrix.smul_mul])

/-- **The `T` gadget by magic-state injection, as a circuit with locations**, for the record `m`
of the ancilla measurement (Gottesman, Section 13.2, Figure 13.4 with the gate teleportation of
Protocol 13.1). The preparation circuit `PA` produces the magic ancilla on block `1`; a transversal
`CNOT` from the data (block `0`) to the ancilla; the transversal `Z` measurement of the ancilla with
the record `m`; the transversal `S†` on the data when the decoded bit `bit m` is `1` (for the
Steane code, transversal `S†` is the logical `S`). Every gate, measurement and correction is a
location whose fault operator follows it (precedes it for a measurement). The value is the Kraus
operator of the noisy gadget for the record `m`, from the data block to the data block. -/
noncomputable def tCircuit (PA : LocGadget ι LA ((ι → F2) → ℂ)) (bit : (ι → F2) → F2)
    (m : ι → F2) : LocGadget (Fin 2 × ι) (TLoc ι LA) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := tSupp PA
  eval := mlSumElim ancBil (ancPrep PA) (mlSumElim cnotBil (layerT cxMat)
    (mlSumElim (measBil (corrMat (bit m) * measZ m)) (layerT 1) corrLayer))

theorem tCircuit_pauliBranch (PA : LocGadget ι LA ((ι → F2) → ℂ)) (bit : (ι → F2) → F2)
    (m : ι → F2) (Pf : TLoc ι LA → Pauli (Fin 2 × ι)) :
    (tCircuit PA bit m).pauliBranch Pf =
      corrLayer (fun i => Pauli.toMatrix (Pf (Sum.inr (Sum.inr (Sum.inr i))))) *
        (corrMat (ι := ι) (bit m) * measZ m) *
        layerT (1 : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)
          (fun i => Pauli.toMatrix (Pf (Sum.inr (Sum.inr (Sum.inl i))))) *
        layerT cxMat (fun i => Pauli.toMatrix (Pf (Sum.inr (Sum.inl i)))) *
        embedA (ancPrep PA fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- **The preparation of the magic ancilla realizes it up to Pauli errors** (the preparation
properties PPP and PCP of a magic-state preparation, Gottesman, Definitions 10.13, 10.14 and
Section 13.2): every Pauli branch on the fault path `Ψ` is a multiple of the ideal state `A` with
a Pauli error of weight at most `#Ψ`. -/
def RealizesMagic (PA : LocGadget ι LA ((ι → F2) → ℂ)) (A : (ι → F2) → ℂ) : Prop :=
  ∀ (Ψ : Finset LA) (Pf : LA → Pauli ι), PA.IsPauliFault Ψ Pf →
    ∃ (P : Pauli ι) (c : ℂ), P.weight ≤ Ψ.card ∧ PA.pauliBranch Pf = c • (Pauli.toMatrix P *ᵥ A)

/-- The ideal preparation of `A` followed by a fault location on every qubit realizes `A`. -/
theorem idealPrep_realizesMagic (A : (ι → F2) → ℂ) : RealizesMagic (idealPrep A) A := by
  intro Ψ Pf hPf
  refine ⟨lprod Pf, 1, Finset.card_le_card (idealPrep_support hPf), ?_⟩
  change applyLin A (prodML ι _ fun l => Pauli.toMatrix (Pf l)) = _
  rw [prodML_toMatrix_lprod, one_smul]
  rfl

/-- The restriction of a Pauli operator supported on the block `b` to that block. -/
theorem restrictLin_toMatrix_block (b : Fin 2) {P : Pauli (Fin 2 × ι)}
    (h : ∀ q ∈ P.support, q.1 = b) :
    restrictLin (fun i : ι => (b, i)) (Pauli.toMatrix P) =
      Pauli.toMatrix (pullP (fun i : ι => (b, i)) P) := by
  refine restrictLin_toMatrix (fun _ _ h => (Prod.mk.inj h).2) fun q hq => ?_
  by_contra hne
  have hq' : q ∈ P.support := by
    rw [GenPauli.mem_support]
    tauto
  exact hq ⟨q.2, by rw [← h q hq']⟩

/-- **A Pauli branch of the injection circuit.** Let the preparation realize the magic state `A`.
For Pauli faults on the fault path `Ψ` and an input error `E`, the circuit maps `E ψ`, for every
state `ψ` of the data, to a multiple of `E' C (ψ · A(m + a + ·))`: the ideal injection with the
record shifted by the `X` error `a` on the ancilla, the correction `C` decided by the record `m`,
and a Pauli error `E'`. The positions of `E'` and of `a` lie in a set of at most `wt E + #Ψ`
positions. -/
theorem tCircuit_chain {PA : LocGadget ι LA ((ι → F2) → ℂ)} {A : (ι → F2) → ℂ}
    (hPA : RealizesMagic PA A) (bit : (ι → F2) → F2) (m : ι → F2) {Ψ : Finset (TLoc ι LA)}
    {Pf : TLoc ι LA → Pauli (Fin 2 × ι)} (hPf : (tCircuit PA bit m).IsPauliFault Ψ Pf)
    (E : Pauli ι) :
    ∃ (c : ℂ) (E' : Pauli ι) (a : ι → F2) (U : Finset ι), U.card ≤ E.weight + Ψ.card ∧
      E'.support ⊆ U ∧ (∀ i, a i ≠ 0 → i ∈ U) ∧ ∀ ψ : (ι → F2) → ℂ,
        (tCircuit PA bit m).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
          c • (Pauli.toMatrix E' *ᵥ (corrMat (bit m) *ᵥ dmul (m + a) A ψ)) := by
  obtain ⟨hP1, hP2⟩ := hPf
  -- the four families of locations
  set ΨA := Ψ.toLeft
  set ΨC := Ψ.toRight.toLeft
  set ΨM := Ψ.toRight.toRight.toLeft
  set ΨR := Ψ.toRight.toRight.toRight
  have hcard : ΨA.card + ΨC.card + ΨM.card + ΨR.card = Ψ.card := by
    have h1 : ΨA.card + Ψ.toRight.card = Ψ.card := Finset.card_toLeft_add_card_toRight
    have h2 : ΨC.card + Ψ.toRight.toRight.card = Ψ.toRight.card :=
      Finset.card_toLeft_add_card_toRight
    have h3 : ΨM.card + ΨR.card = Ψ.toRight.toRight.card := Finset.card_toLeft_add_card_toRight
    omega
  -- the magic ancilla
  have hA1 : ∀ l ∈ ΨA, (Pf (Sum.inl l)).support ⊆ (PA.supp l).image fun i => ((1 : Fin 2), i) :=
    fun l hl => hP1 _ (Finset.mem_toLeft.1 hl)
  have hA2 : ∀ l ∉ ΨA, Pf (Sum.inl l) = 1 :=
    fun l hl => hP2 _ fun h => hl (Finset.mem_toLeft.2 h)
  obtain ⟨hAf, hAeq⟩ := AncCircuit.restrict_pauli PA (e := fun i : ι => ((1 : Fin 2), i))
    (fun _ _ h => (Prod.mk.inj h).2) hA1 hA2
  obtain ⟨Pa, cA, hPa, hPaeq⟩ := hPA ΨA _ hAf
  have hanc : ancPrep PA (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
      cA • (Pauli.toMatrix Pa *ᵥ A) := by
    rw [ancPrep, MultilinearMap.compLinearMap_apply]
    have := congrFun hAeq
    simp only [this]
    exact hPaeq
  obtain ⟨cP, hcP⟩ := toMatrix_eq_smul_ofSymp Pa
  set Pa0 : Pauli ι := GenPauli.ofSymp Pa.toSymp
  have hPa0 : Pa0.support = Pa.support := by
    rw [GenPauli.support_def, GenPauli.support_def, GenPauli.toSymp_ofSymp]
  -- the layers of faults
  have hC : posSupp (lprod fun i => Pf (Sum.inr (Sum.inl i))) ⊆ ΨC :=
    posSupp_lprod (supp := fun i => {((0 : Fin 2), i), (1, i)})
      (fun i q hq => by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with
        rfl | rfl <;> rfl)
      (fun i hi => hP1 _ (by simpa [ΨC] using hi))
      (fun i hi => hP2 _ (by simpa [ΨC] using hi))
  have hM : posSupp (lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))) ⊆ ΨM :=
    posSupp_lprod (supp := fun i => {((1 : Fin 2), i)})
      (fun i q hq => by rw [Finset.mem_singleton.1 hq])
      (fun i hi => hP1 _ (by simpa [ΨM] using hi))
      (fun i hi => hP2 _ (by simpa [ΨM] using hi))
  -- the correction layer, on the data block
  set PR : ι → Pauli ι := fun i => pullP (fun j : ι => ((0 : Fin 2), j))
    (Pf (Sum.inr (Sum.inr (Sum.inr i))))
  have hRblock : ∀ i, ∀ q ∈ (Pf (Sum.inr (Sum.inr (Sum.inr i)))).support,
      q.1 = 0 ∧ q.2 = i := by
    intro i q hq
    by_cases hi : Sum.inr (Sum.inr (Sum.inr i)) ∈ Ψ
    · have := Finset.mem_singleton.1 (hP1 _ hi hq)
      subst this
      exact ⟨rfl, rfl⟩
    · rw [hP2 _ hi] at hq
      simp [GenPauli.mem_support] at hq
  have hcorr : corrLayer (fun i => Pauli.toMatrix (Pf (Sum.inr (Sum.inr (Sum.inr i))))) =
      Pauli.toMatrix (lprod PR) := by
    rw [corrLayer, MultilinearMap.compLinearMap_apply]
    have : (fun i => restrictLin (fun j : ι => ((0 : Fin 2), j))
        (Pauli.toMatrix (Pf (Sum.inr (Sum.inr (Sum.inr i)))))) =
        fun i => Pauli.toMatrix (PR i) :=
      funext fun i => restrictLin_toMatrix_block 0 fun q hq => (hRblock i q hq).1
    rw [this, prodML_toMatrix_lprod]
  have hR : (lprod PR).support ⊆ ΨR := by
    intro i hi
    obtain ⟨l, hl, hil⟩ := mem_support_lprod (supp := fun i => {i}) (Φ := ΨR)
      (fun l _ j hj => by
        rw [Finset.mem_singleton]
        have hj' : ((0 : Fin 2), j) ∈ (Pf (Sum.inr (Sum.inr (Sum.inr l)))).support := by
          simpa [PR, pullP, GenPauli.mem_support] using hj
        exact (hRblock l _ hj').2)
      (fun l hl => by
        have : Pf (Sum.inr (Sum.inr (Sum.inr l))) = 1 := hP2 _ (by simpa [ΨR] using hl)
        simp only [PR, this]
        rfl) hi
    rw [Finset.mem_singleton.1 hil]
    exact hl
  -- the total Pauli operator before the measurement
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set M := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set Ptot := M * (G * cxConj (glueP (pairEquiv ι) E Pa0))
  set a := xAnc Ptot
  have hpos : posSupp Ptot ⊆ ΨM ∪ ΨC ∪ (E.support ∪ Pa.support) := by
    intro i hi
    rcases Finset.mem_union.1 (posSupp_mul _ _ hi) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hM h))
    rcases Finset.mem_union.1 (posSupp_mul _ _ h) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hC h))
    · have := posSupp_glueP E Pa0 (posSupp_cxConj _ h)
      rw [hPa0] at this
      exact Finset.mem_union_right _ this
  obtain ⟨c2, hc2⟩ := corrMat_mulVec_toMatrix (bit m) (dataP Ptot)
  refine ⟨cA * cP * (Pauli.phaseChar Ptot.phase * sgn ((fun i => Ptot.z (1, i)) ⬝ᵥ (m + a))) *
    c2, lprod PR * corrConj (bit m) (dataP Ptot), a,
    ΨR ∪ (ΨM ∪ ΨC ∪ (E.support ∪ Pa.support)), ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ΨR.card + (ΨM ∪ ΨC ∪ (E.support ∪ Pa.support)).card := Finset.card_union_le _ _
      _ ≤ ΨR.card + ((ΨM.card + ΨC.card) + (E.support.card + Pa.support.card)) := by
          gcongr
          exact (Finset.card_union_le _ _).trans
            (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
      _ ≤ E.weight + Ψ.card := by
          rw [← GenPauli.weight_eq_card_support, ← GenPauli.weight_eq_card_support]
          omega
  · intro i hi
    rcases Finset.mem_union.1 (support_mul_subset _ _ hi) with h | h
    · exact Finset.mem_union_left _ (hR h)
    · rw [support_corrConj] at h
      exact Finset.mem_union_right _ (hpos (support_dataP _ h))
  · intro i hi
    exact Finset.mem_union_right _ (hpos (mem_posSupp_of_xAnc hi))
  · intro ψ
    have h1 : embedA (cA • (Pauli.toMatrix Pa *ᵥ A)) *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
        (cA * cP) • (Pauli.toMatrix (glueP (pairEquiv ι) E Pa0) *ᵥ tensor (pairEquiv ι) ψ A) := by
      rw [map_smul, Matrix.smul_mulVec, embedA_mulVec, hcP, Matrix.smul_mulVec,
        tensor_smul_right, toMatrix_glueP_mulVec_tensor (pairEquiv ι) E (rfl : Pa0.phase = 0),
        smul_smul]
    have h2 : ∀ v, Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ
        (Pauli.toMatrix (cxConj (glueP (pairEquiv ι) E Pa0)) *ᵥ v)) =
        Pauli.toMatrix Ptot *ᵥ v := by
      intro v
      simp only [Ptot, map_mul, Matrix.mulVec_mulVec]
    have h3 : ∀ w : (ι → F2) → ℂ, Pauli.toMatrix (lprod PR) *ᵥ
        (Pauli.toMatrix (corrConj (bit m) (dataP Ptot)) *ᵥ w) =
        Pauli.toMatrix (lprod PR * corrConj (bit m) (dataP Ptot)) *ᵥ w := by
      intro w
      rw [Matrix.mulVec_mulVec, ← map_mul]
    rw [tCircuit_pauliBranch, hcorr, hanc, layerT_pauli, layerT_pauli]
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    rw [h1]
    simp only [Matrix.mulVec_smul]
    rw [cxMat_mulVec_toMatrix, h2, measZ_mulVec_toMatrix, measZ_cxMat_tensor]
    simp only [Matrix.mulVec_smul]
    rw [hc2]
    simp only [Matrix.mulVec_smul]
    rw [h3, smul_smul, smul_smul, mul_assoc]

end Circuit

/-! ### The fault-free gadget is trace preserving -/

section TP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The basis states of the register are the pairs (data, ancilla). -/
def glueEquiv : (ι → F2) × (ι → F2) ≃ (Fin 2 × ι → F2) where
  toFun p := glueZ p.1 p.2
  invFun t := (fun i => t (0, i), fun i => t (1, i))
  left_inv p := by
    ext i <;> simp [glueZ]
  right_inv t := by
    funext q
    obtain ⟨b, i⟩ := q
    fin_cases b <;> simp [glueZ]

omit [Fintype ι] [DecidableEq ι] in
theorem glueZ_injective {d m d' m' : ι → F2} (h : glueZ d m = glueZ d' m') :
    d = d' ∧ m = m' :=
  Prod.ext_iff.1 (glueEquiv.injective (a₁ := (d, m)) (a₂ := (d', m')) h)

/-- **The transversal `Z` measurement is complete**: the sum over the records of `K† K` is the
identity. -/
theorem sum_measZ : ∑ m : ι → F2, (measZ m)ᴴ * measZ m = 1 := by
  ext t t'
  obtain ⟨⟨d₀, m₀⟩, rfl⟩ := glueEquiv.surjective t
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, measZ, Matrix.of_apply]
  rw [Finset.sum_eq_single m₀]
  · rw [Finset.sum_eq_single d₀]
    · change star (if glueZ d₀ m₀ = glueZ d₀ m₀ then (1 : ℂ) else 0) *
        (if t' = glueZ d₀ m₀ then 1 else 0) = (1 : Matrix _ _ ℂ) (glueZ d₀ m₀) t'
      rw [Matrix.one_apply]
      by_cases h : t' = glueZ d₀ m₀
      · simp [h]
      · simp [h, Ne.symm h]
    · intro d _ hd
      have : ¬ glueEquiv (d₀, m₀) = glueZ d m₀ := fun h => hd (glueZ_injective h.symm).1
      simp [this]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun d _ => ?_
    have : ¬ glueEquiv (d₀, m₀) = glueZ d m := fun h => hm (glueZ_injective h.symm).2
    simp [this]
  · simp

theorem cxMat_apply (s t : Fin 2 × ι → F2) :
    (cxMat : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) s t = if cxMap s = t then 1 else 0 := by
  rw [cxMat, LinearMap.toMatrix'_apply]
  change (Pi.single t (1 : ℂ) : (Fin 2 × ι → F2) → ℂ) (cxMap s) = _
  rw [Pi.single_apply]

/-- The transversal `CNOT` is unitary. -/
theorem cxMat_unitary :
    (cxMat : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)ᴴ * cxMat = 1 := by
  have hsymm : (cxMat : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ)ᴴ = cxMat := by
    ext s t
    rw [conjTranspose_apply, cxMat_apply, cxMat_apply]
    have : cxMap t = s ↔ cxMap s = t :=
      ⟨fun h => by rw [← h, cxMap_cxMap], fun h => by rw [← h, cxMap_cxMap]⟩
    by_cases h : cxMap s = t
    · simp [h, this.2 h]
    · simp [h, show ¬ cxMap t = s from fun h' => h (this.1 h')]
  rw [hsymm]
  refine matrix_eq_of_forall_mulVec fun f => ?_
  rw [← Matrix.mulVec_mulVec, cxMat_mulVec, cxMat_mulVec, Matrix.one_mulVec]
  funext t
  simp [cxMap_cxMap]

theorem sdagPhase_norm (a : F2) : star (sdagPhase a) * sdagPhase a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [sdagPhase]

/-- The controlled correction is unitary. -/
theorem corrMat_unitary (b : F2) : (corrMat (ι := ι) b)ᴴ * corrMat b = 1 := by
  unfold corrMat
  split_ifs
  · simp
  · rw [sdagMat, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext d
    rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sdagPhase_norm (d i)

/-- `(· ⊗ Γ)† (· ⊗ Γ) = ‖Γ‖²`. -/
theorem embedA_conjTranspose_mul (Γ : (ι → F2) → ℂ) :
    (embedA Γ)ᴴ * embedA Γ = (∑ y, star (Γ y) * Γ y) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  ext d d'
  rw [Matrix.mul_apply, ← glueEquiv.sum_comp, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.one_apply]
  simp only [conjTranspose_apply, embedA, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single d]
  · have h1 : ∀ m : ι → F2, (fun i => glueEquiv (d, m) (0, i)) = d := fun m => rfl
    have h2 : ∀ m : ι → F2, (fun i => glueEquiv (d, m) (1, i)) = m := fun m => rfl
    simp only [h1, h2, ↓reduceIte]
    by_cases h : d = d'
    · subst h
      simp
    · simp [h]
  · intro d₁ _ hd
    refine Finset.sum_eq_zero fun m _ => ?_
    have h1 : (fun i => glueEquiv (d₁, m) (0, i)) = d₁ := rfl
    simp [h1, hd]
  · simp

end TP

/-! ### Realizing a gate up to Pauli errors on low-weight inputs -/

section Realizes

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **An operator realizes the encoded gate `Ubar` up to Pauli errors, on inputs of low weight**:
for every Pauli error `E` with `wt E + s ≤ t` on the input there are a Pauli error `E'` of weight
at most `wt E + s` and a scalar `c` such that the operator maps `E χ` to `c E' Ubar χ` for every
codeword `χ`. This is the Pauli-branch semantics of a gate gadget with `s` faults satisfying GPP
and GCP (Definitions 10.10, 10.11) for the logical gate implemented by `Ubar`, stated only for the
inputs where the gadget properties are required. Unlike `PauliFrame.RealizesGate`, nothing is
asked for inputs of high weight: for a gadget with a classically controlled correction (the
injection of a non-Clifford gate) a misdecoded record applies a wrong Clifford correction, and the
output is then not a Pauli frame on `Ubar χ`. -/
def RealizesGatePauli (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ) (t s : ℕ)
    (op : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ E : Pauli ι, E.weight + s ≤ t → ∃ E' : Pauli ι, E'.weight ≤ E.weight + s ∧ ∃ c : ℂ,
    ∀ χ ∈ S.codeSpace, op *ᵥ (Pauli.toMatrix E *ᵥ χ) = c • (Pauli.toMatrix E' *ᵥ (Ubar *ᵥ χ))

/-- **Realization up to Pauli errors gives the Hilbert GPP and GCP** (Gottesman, Definitions
10.10, 10.11): for a code of distance at least `2 t + 1`, a frame of least weight and `Ubar`
implementing the logical gate `U_L` on the code space. -/
theorem RealizesGatePauli.isGa [Fintype κ] [DecidableEq κ] {S : StabCode ι} {t s : ℕ}
    {Ubar U_L : Matrix _ _ ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (h : RealizesGatePauli S Ubar t s op) : Gadget.IsGa F z t U_L op s := by
  have hcode : ∀ v, Ubar *ᵥ (F.encoderMatrix z *ᵥ v) = F.encoderMatrix z *ᵥ (U_L *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, hU, ← Matrix.mulVec_mulVec]
  have hcode' : ∀ v, Ubar *ᵥ (F.encoderMatrix z *ᵥ v) ∈ S.codeSpace := fun v => by
    rw [hcode]
    exact encoderMatrix_mulVec_mem_codeSpace F z _
  refine ⟨fun r hrs ψ hψ => ?_, fun r hrs => ?_⟩
  · rw [Gadget.eq_sum_dec_mulVec F z ψ, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun t' _ => ?_
    by_cases ht' : (F.dec t').weight ≤ r
    · obtain ⟨E', hE', c, hc⟩ := h (F.dec t') (by omega)
      rw [hc _ (encoderMatrix_mulVec_mem_codeSpace F z _)]
      exact Submodule.smul_mem _ c
        (StabCode.toMatrix_mulVec_mem_errorSpace (by omega) (hcode' _))
    · rw [Gadget.decodeKraus_mulVec_eq_zero_of_mem F z hMin hψ ht', Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  · have key : ∀ (t' s_out : κ → F2), ∃ b : ℂ, (F.dec t').weight ≤ r →
        F.decodeKraus z s_out * op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
          b • U_L := by
      intro t' s_out
      by_cases ht' : (F.dec t').weight ≤ r
      · obtain ⟨E', hE', c, hc⟩ := h (F.dec t') (by omega)
        obtain ⟨c'', hc''⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
          (Pauli.toMatrix_mem_siteErrors (show E'.weight ≤ t by omega)) s_out
        have hop : op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
            c • (Pauli.toMatrix E' * F.encoderMatrix z * U_L) := by
          refine matrix_eq_of_forall_mulVec fun v => ?_
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hc _ (encoderMatrix_mulVec_mem_codeSpace F z v), hcode, Matrix.smul_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine ⟨c * c'', fun _ => ?_⟩
        rw [Matrix.mul_assoc, hop, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc'',
          Matrix.smul_mul, Matrix.one_mul, smul_smul]
      · exact ⟨0, fun h' => absurd h' ht'⟩
    choose b hb using key
    exact Gadget.idealDecodeCorrect_of_blocks F z hMin (fun s_out t' => b t' s_out)
      fun t' ht' s_out => hb t' s_out ht'

/-- **Hilbert GPP and GCP under arbitrary faults** (Corollary 10.2): if the Pauli branches of a
gate gadget circuit on the fault path `Ψ` realize `Ubar` up to Pauli errors with `#Ψ` faults, every
family of fault operators faulty at most on `Ψ` gives a branch with the Hilbert GPP and GCP. -/
theorem isGa_of_realizesGatePauli {Q Loc : Type*} [Fintype Q] [DecidableEq Q] [Finite Loc]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    (C : LocGadget Q Loc (Matrix (ι → F2) (ι → F2) ℂ)) {t : ℕ} {Ubar U_L : Matrix _ _ ℂ}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    {Ψ : Finset Loc}
    (hreal : ∀ P, C.IsPauliFault Ψ P → RealizesGatePauli S Ubar t Ψ.card (C.pauliBranch P))
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : C.IsFaultFamily Ψ N) :
    Gadget.IsGa F z t U_L (C.eval N) Ψ.card :=
  Gadget.mem_gaSpace.1 (C.mem_of_forall_pauli (fun P hP =>
    Gadget.mem_gaSpace.2 ((hreal P hP).isGa F z hMin hd hU)) hN)

end Realizes

/-! ### The Steane code: the logical bit of a record, the code space, the encoded `T` -/

section Steane

open Steane713 Hamming743

/-- The parity `∑ᵢ xᵢ` of a word of seven bits. -/
def parity (x : Fin 7 → F2) : F2 := ∑ i, x i

/-- **The decoded logical bit of a transversal `Z` measurement record** of the Steane code: the
parity of the nearest word of the `[7, 4, 3]` Hamming code. A nonzero syndrome means one flipped
bit (the Hamming code is perfect), which flips the parity. -/
def decodeBit (m : Fin 7 → F2) : F2 :=
  parity m + if checkMatrix *ᵥ m = 0 then 0 else 1

set_option maxRecDepth 100000 in
theorem parity_eq_of_hammingNorm_le_one : ∀ a : Fin 7 → F2, hammingNorm a ≤ 1 →
    parity a = if checkMatrix *ᵥ a = 0 then 0 else 1 := by
  decide

/-- **The decoded bit is the logical value** of a Hamming codeword with at most one flipped
bit. -/
theorem decodeBit_add {m a : Fin 7 → F2} (hm : checkMatrix *ᵥ m = 0) (ha : hammingNorm a ≤ 1) :
    decodeBit (m + a) = parity m := by
  have hp : parity (m + a) = parity m + parity a := by
    simp only [parity, Pi.add_apply, Finset.sum_add_distrib]
  rw [decodeBit, Matrix.mulVec_add, hm, zero_add, hp, parity_eq_of_hammingNorm_le_one a ha,
    add_assoc, f2_add_self, add_zero]

/-- **Codewords of the Steane code are supported on the Hamming code**: the `Z` stabilizers given
by the rows of the check matrix vanish the other amplitudes. -/
theorem codeword_eq_zero {χ : (Fin 7 → F2) → ℂ} (hχ : χ ∈ Steane713.code.codeSpace) {d : Fin 7 → F2}
    (hd : checkMatrix *ᵥ d ≠ 0) : χ d = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, (checkMatrix *ᵥ d) r ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd (funext hc)
  have hrow : (fun j => checkMatrix r j) ∈ css.C_Z := by
    rw [css, CSSCode.ofWeaklySelfDual_C_Z, dual_code]
    exact LinearCode.row_mem_ofGenerator checkMatrix r
  have hmem := CSSCode.ofZ_mem_toStabCode hrow
  have h := congrFun (StabCode.mem_codeSpace.1 hχ _ hmem) d
  rw [toMatrix_mulVec_apply] at h
  have hdot : (Pauli.ofZ (fun j => checkMatrix r j) : Pauli (Fin 7)).z ⬝ᵥ
      (d + (Pauli.ofZ (fun j => checkMatrix r j) : Pauli (Fin 7)).x) = 1 := by
    simp only [GenPauli.ofZ, add_zero]
    exact F2.eq_one_of_ne_zero hr
  rw [hdot, sgn_one] at h
  simp only [GenPauli.ofZ, add_zero, AddChar.map_zero_eq_one, one_mul] at h
  linear_combination -h / 2

/-- The phases of `T = R_{π/8}` (Gottesman, eq. (6.7)): `e^{-iπ/8}` on `|0⟩`, `e^{iπ/8}` on
`|1⟩`. -/
noncomputable def tau (b : F2) : ℂ := Qubit.rot (Real.pi / 8) b b

/-- `e^{iπ/4}`, the relative phase of `T`. -/
noncomputable def omega8 : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

theorem tau_zero : tau 0 = Complex.exp (-(Real.pi / 8 * Complex.I)) := by
  simp [tau, Qubit.rot]

theorem tau_one : tau 1 = Complex.exp (Real.pi / 8 * Complex.I) := by
  simp [tau, Qubit.rot, show (1 : F2).val = 1 from rfl]

theorem tau_one_eq : tau 1 = omega8 * tau 0 := by
  rw [tau_one, tau_zero, omega8, ← Complex.exp_add]
  congr 1
  ring

theorem I_mul_tau_zero : Complex.I * tau 0 = omega8 * tau 1 := by
  rw [tau_one, tau_zero, omega8]
  calc Complex.I * Complex.exp (-(Real.pi / 8 * Complex.I)) =
      Complex.exp (Real.pi / 2 * Complex.I) * Complex.exp (-(Real.pi / 8 * Complex.I)) := by
        rw [Complex.exp_pi_div_two_mul_I]
    _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring

/-- **The encoded `T` gate on the Steane code** (physical form): the diagonal operator with the
phase `e^{∓iπ/8}` on the words of even and odd parity. On the code space it is the logical
`T = R_{π/8}` for the logical frame `X̄ = X^⊗7`, `Z̄ = Z^⊗7` (`Ubar_mul_encoderMatrix`). -/
noncomputable def Ubar : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.diagonal fun t => tau (parity t)

/-- **The encoded magic state `T̄ |+̄⟩`** of the Steane code (unnormalized): the phase
`e^{∓iπ/8}` on the even and odd words of the Hamming code (`magicA_eq`). -/
noncomputable def magicA : (Fin 7 → F2) → ℂ :=
  fun y => if checkMatrix *ᵥ y = 0 then tau (parity y) else 0

/-- The magic ancilla is `T̄` applied to the encoded `|+̄⟩` (the superposition of the Hamming
code, `ECCircuit.plusState`). -/
theorem magicA_eq : magicA = Ubar *ᵥ plusState css := by
  funext y
  simp only [magicA, Ubar, mulVec_diagonal, plusState]
  have hmem : y ∈ css.C_Z.dual ↔ checkMatrix *ᵥ y = 0 := by
    rw [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual, Hamming743.code,
      LinearCode.mem_ofCheck]
  by_cases hy : checkMatrix *ᵥ y = 0
  · simp [hy, hmem.2 hy]
  · simp [hy, show y ∉ css.C_Z.dual from fun h => hy (hmem.1 h)]

theorem prod_sdagPhase (d : Fin 7 → F2) :
    ∏ i, sdagPhase (d i) = (-Complex.I) ^ hammingNorm d := by
  simp only [sdagPhase, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul,
    hammingNorm]

set_option maxRecDepth 100000 in
/-- The weights of the Hamming codewords: `0, 4` for the even ones, `3, 7` for the odd ones. -/
theorem hamming_weight_mod_four : ∀ d : Fin 7 → F2, checkMatrix *ᵥ d = 0 →
    (parity d = 0 ∧ hammingNorm d % 4 = 0) ∨ (parity d = 1 ∧ hammingNorm d % 4 = 3) := by
  decide

/-- **Transversal `S†` is the logical `S` on the Steane code**, in the form used by the
injection: on a Hamming codeword `d`, `(S†)^⊗7` times the phase of `T` at the flipped logical
value is `e^{iπ/4}` times the phase of `T` at its logical value. -/
theorem sdag_tau {d : Fin 7 → F2} (hd : checkMatrix *ᵥ d = 0) :
    (∏ i, sdagPhase (d i)) * tau (1 + parity d) = omega8 * tau (parity d) := by
  rw [prod_sdagPhase]
  have hI4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simp
  rcases hamming_weight_mod_four d hd with ⟨hp, hw⟩ | ⟨hp, hw⟩
  · rw [hp, add_zero, ← Nat.div_add_mod (hammingNorm d) 4, hw, add_zero, pow_mul, hI4, one_pow,
      one_mul, tau_one_eq]
  · rw [hp, f2_add_self, ← Nat.div_add_mod (hammingNorm d) 4, hw, pow_add, pow_mul, hI4,
      one_pow, one_mul, ← I_mul_tau_zero]
    congr 1
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]
    ring

end Steane

/-! ### The injection gadget on the Steane code realizes `T̄` -/

section SteaneT

open Steane713 Hamming743

theorem Ubar_mulVec_apply (χ : (Fin 7 → F2) → ℂ) (d : Fin 7 → F2) :
    (Ubar *ᵥ χ) d = tau (parity d) * χ d := by
  simp [Ubar, mulVec_diagonal]

/-- **The ideal injection on the Steane code.** For a record `m` whose ancilla `X` error `a` has
weight at most one, the ideal injection with the shifted record `m + a`, followed by the
correction decided by `m`, is `T̄` up to a scalar on the code space: the scalar is `0` when
`m + a` is not a Hamming codeword (no such outcome occurs on a codeword), `1` when it is even and
`e^{iπ/4}` when it is odd (then the transversal `S†`, the logical `S`, turns `T̄†` into `T̄`). -/
theorem corrMat_dmul_eq (m a : Fin 7 → F2) (ha : hammingNorm a ≤ 1) :
    ∃ κ : ℂ, ∀ χ ∈ Steane713.code.codeSpace,
      corrMat (decodeBit m) *ᵥ dmul (m + a) magicA χ = κ • (Ubar *ᵥ χ) := by
  by_cases hm : checkMatrix *ᵥ (m + a) = 0
  · have hbit : decodeBit m = parity (m + a) := by
      have : m = (m + a) + a := by rw [add_assoc, f2_add_self, add_zero]
      conv_lhs => rw [this]
      exact decodeBit_add hm ha
    -- on a Hamming word `d`, the ancilla phase is that of `parity (m + a) + parity d`
    have hA : ∀ χ ∈ Steane713.code.codeSpace, ∀ d,
        dmul (m + a) magicA χ d = tau (parity (m + a) + parity d) * χ d := by
      intro χ hχ d
      by_cases hd : checkMatrix *ᵥ d = 0
      · have h1 : checkMatrix *ᵥ (m + a + d) = 0 := by rw [Matrix.mulVec_add, hm, hd, add_zero]
        have h2 : parity (m + a + d) = parity (m + a) + parity d := by
          simp only [parity, Pi.add_apply, Finset.sum_add_distrib]
        simp only [dmul, magicA, h1, ↓reduceIte, h2]
        ring
      · simp [dmul, codeword_eq_zero hχ hd]
    rcases F2.eq_zero_or_eq_one (parity (m + a)) with hp | hp
    · refine ⟨1, fun χ hχ => ?_⟩
      funext d
      simp only [hbit, hp, corrMat, ↓reduceIte, Matrix.one_mulVec, hA χ hχ, zero_add, one_smul,
        Ubar_mulVec_apply]
    · refine ⟨omega8, fun χ hχ => ?_⟩
      funext d
      simp only [hbit, hp, corrMat, one_ne_zero, ↓reduceIte, sdagMat, mulVec_diagonal,
        hA χ hχ, Pi.smul_apply, Ubar_mulVec_apply, smul_eq_mul]
      by_cases hd : checkMatrix *ᵥ d = 0
      · rw [← mul_assoc, sdag_tau hd]
        ring
      · rw [codeword_eq_zero hχ hd]
        ring
  · refine ⟨0, fun χ hχ => ?_⟩
    have h0 : dmul (m + a) magicA χ = 0 := by
      funext d
      by_cases hd : checkMatrix *ᵥ d = 0
      · have h1 : checkMatrix *ᵥ (m + a + d) ≠ 0 := by rwa [Matrix.mulVec_add, hd, add_zero]
        simp [dmul, magicA, h1]
      · simp [dmul, codeword_eq_zero hχ hd]
    rw [h0, Matrix.mulVec_zero, zero_smul]

/-- **The magic-state preparation of the Steane `T` gadget**: the ideal encoded magic state
`T̄ |+̄⟩` followed by a fault location on each of its seven qubits. -/
noncomputable abbrev magicPrep : LocGadget (Fin 7) (Fin 7) ((Fin 7 → F2) → ℂ) :=
  idealPrep magicA

/-- **The `T` gadget of the Steane code**: injection of `T̄ |+̄⟩` by a transversal `CNOT`, the
transversal `Z` measurement of the ancilla with the record `m`, and the transversal `S†` (the
logical `S`) when the decoded logical bit of the record is `1`. -/
noncomputable abbrev steaneT (m : Fin 7 → F2) :
    LocGadget (Fin 2 × Fin 7) (TLoc (Fin 7) (Fin 7)) (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :=
  tCircuit magicPrep decodeBit m

/-- **The Pauli branches of the Steane `T` gadget realize `T̄` up to Pauli errors** for `t = 1`:
an input error of weight `r` and `s` faults with `r + s ≤ 1` leave an output error of weight at
most `r + s` on `T̄ χ`, for every record. -/
theorem steaneT_realizesGatePauli (m : Fin 7 → F2) {Ψ : Finset (TLoc (Fin 7) (Fin 7))}
    {Pf : TLoc (Fin 7) (Fin 7) → Pauli (Fin 2 × Fin 7)} (hPf : (steaneT m).IsPauliFault Ψ Pf) :
    RealizesGatePauli Steane713.code Ubar 1 Ψ.card ((steaneT m).pauliBranch Pf) := by
  intro E hE
  obtain ⟨c, E', a, U, hU, hE'U, haU, heq⟩ :=
    tCircuit_chain (idealPrep_realizesMagic magicA) decodeBit m hPf E
  have ha : hammingNorm a ≤ 1 :=
    (Finset.card_le_card fun i hi => haU i (Finset.mem_filter.1 hi).2).trans (by omega)
  obtain ⟨κ, hκ⟩ := corrMat_dmul_eq m a ha
  refine ⟨E', (Finset.card_le_card hE'U).trans hU, c * κ, fun χ hχ => ?_⟩
  rw [heq, hκ χ hχ, Matrix.mulVec_smul, smul_smul]

/-- `T = R_{π/8}` on one qubit, through the logical `Z`. -/
theorem tGate_eq : Clifford.tGate (0 : Fin 1) =
    (tau 0 / 2) • (1 + Pauli.toMatrix (Pauli.Z (0 : Fin 1))) +
      (tau 1 / 2) • (1 - Pauli.toMatrix (Pauli.Z (0 : Fin 1))) := by
  refine matrix_eq_of_forall_mulVec fun v => ?_
  funext t
  have ht : ∀ s : Fin 1 → F2, s = t ↔ s 0 = t 0 := fun s =>
    ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hT : (Clifford.tGate (0 : Fin 1) *ᵥ v) t = tau (t 0) * v t := by
    simp only [Clifford.tGate, Clifford.rot, Qubit.onSite_eq_piKronecker, Matrix.mulVec, dotProduct,
      Matrix.piKronecker_apply, Fin.prod_univ_one, Function.update_self, Qubit.rot,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single t]
    · simp [tau, Qubit.rot]
    · intro s _ hs
      have hne : ¬ t 0 = s 0 := fun h => hs ((ht s).2 h.symm)
      simp [hne]
    · simp
  rw [hT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, toMatrix_mulVec_apply]
  rcases F2.eq_zero_or_eq_one (t 0) with h | h <;>
    simp [Pauli.Z, GenPauli.Z, GenPauli.ofZ, dotProduct, h, sgn_one] <;> ring

/-- The encoded `T` through the logical `Z̄ = Z^⊗7`. -/
theorem Ubar_eq : Ubar = (tau 0 / 2) • (1 + Pauli.toMatrix logicalZ) +
    (tau 1 / 2) • (1 - Pauli.toMatrix logicalZ) := by
  refine matrix_eq_of_forall_mulVec fun v => ?_
  funext t
  rw [Ubar_mulVec_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, toMatrix_mulVec_apply]
  have hz : (logicalZ.z ⬝ᵥ (t + logicalZ.x)) = parity t := by
    simp [logicalZ, GenPauli.ofZ, parity, dotProduct]
  rw [hz]
  rcases F2.eq_zero_or_eq_one (parity t) with h | h <;>
    simp [logicalZ, GenPauli.ofZ, h, sgn_one] <;> ring

/-- **`Ubar` is the logical `T`** for every frame of the Steane code whose logical `Z` is
`Z^⊗7` (for instance every frame extending `Steane713.logicalFrame`). -/
theorem Ubar_mul_encoderMatrix {κ : Type*} (F : Steane713.code.Frame (Fin 1) κ)
    (hF : F.zbar 0 = logicalZ) (z : F.toLogicalFrame.ZeroState) :
    Ubar * F.encoderMatrix z = F.encoderMatrix z * Clifford.tGate (0 : Fin 1) := by
  have hZ : Pauli.toMatrix logicalZ * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) := by
    rw [← hF]
    have := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z 0)
    rwa [StabCode.LogicalFrame.toHom_Z] at this
  rw [Ubar_eq, tGate_eq]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hZ]

end SteaneT

/-! ### Theorem 14.1 for the `T` exRec of the Steane code -/

section TExRec

open Steane713 Hamming743

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Hilbert GPP and GCP of the Steane `T` gadget under arbitrary faults** (Gottesman,
Definitions 10.10, 10.11 with Corollary 10.2): for every record `m` and every family of fault
operators faulty at most on `Ψ` (arbitrary operators on the qubits of the faulty locations of
the magic-state preparation, the `CNOT`s, the measurements and the correction), the Kraus
operator of the gadget satisfies the Hilbert GPP and GCP for the logical `T = R_{π/8}` with `#Ψ`
faults, `t = 1`, for every frame of least weight with `Z̄ = Z^⊗7`. -/
theorem steaneT_isGa (F : Steane713.code.Frame (Fin 1) κ) (hF : F.zbar 0 = logicalZ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (m : Fin 7 → F2)
    {Ψ : Finset (TLoc (Fin 7) (Fin 7))} {N : TLoc (Fin 7) (Fin 7) → Matrix _ _ ℂ}
    (hN : (steaneT m).IsFaultFamily Ψ N) :
    Gadget.IsGa F z 1 (Clifford.tGate (0 : Fin 1)) ((steaneT m).eval N) Ψ.card :=
  isGa_of_realizesGatePauli (steaneT m) F z hMin distGE_code (Ubar_mul_encoderMatrix F hF z)
    (fun _ hP => steaneT_realizesGatePauli m hP) hN

theorem ofCheck_checkMatrix_eq_C_X : LinearCode.ofCheck checkMatrix = css.C_X.dual := by
  rw [css, CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual]
  rfl

theorem ofCheck_checkMatrix_eq_C_Z : LinearCode.ofCheck checkMatrix = css.C_Z.dual := by
  rw [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual]
  rfl

/-- **The Steane EC gadget of the Steane code** (Gottesman, Section 12.3.1) for the records `mA`,
`mB`, as the circuit `ECCircuit.steaneCircuit` with the Hamming check matrix for both syndromes,
minimum-weight decoders, and ancillas `|0̄⟩`, `|+̄⟩` from the ideal preparation followed by a fault
location on each qubit. -/
noncomputable abbrev steaneEC (mA mB : Fin 7 → F2) :
    LocGadget (Fin 3 × Fin 7) (SteaneLoc (Fin 7) (Fin 7) (Fin 7))
      (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :=
  steaneCircuit checkMatrix checkMatrix (LinearCode.minWeightDecoder checkMatrix)
    (LinearCode.minWeightDecoder checkMatrix) (idealPrep (zeroState css))
    (idealPrep (plusState css)) mA mB

/-- **Theorem 12.5 for the Steane EC gadget of the Steane code, `t = 1`**, under arbitrary CP faults
(`ECCircuit.steaneCircuit_hilbert_isFTECH`). -/
theorem steaneEC_isFTECH (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (mA mB : Fin 7 → F2) {Φ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))}
    {A : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    (hK : (steaneEC mA mB).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((steaneEC mA mB).krausOp K a) Φ.card :=
  steaneCircuit_hilbert_isFTECH (t := 1) css ofCheck_checkMatrix_eq_C_X
    ofCheck_checkMatrix_eq_C_Z distGE_code (isWordDecoder_minWeightDecoder _ 1)
    (isWordDecoder_minWeightDecoder _ 1)
    (PrepGadget.idealWithError_isPPP 1) (PrepGadget.idealWithError_isPCP _ 1)
    (PrepGadget.idealWithError_isPPP 1) (PrepGadget.idealWithError_isPCP _ 1)
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    F z hMin mA mB hK a

/-- **Theorem 14.1 in Hilbert space for the `T` exRec of the Steane code, `t = 1`** (Gottesman,
Theorem 14.1 and Corollary 14.4, with the `T` gadget of Section 13.2). The exRec is a leading
Steane EC gadget (records `mA`, `mB`), the injection `T` gadget (record `mT`) and a trailing Steane
EC gadget (records `mA'`, `mB'`); every location of the three gadgets carries an arbitrary CP map
on its qubits when it lies on the fault paths `Φ₁`, `Ψ`, `Φ₃` (Kraus operators `K₁`, `K₂`, `K₃`)
and is ideal otherwise. If the exRec is good, `#Φ₁ + #Ψ + #Φ₃ ≤ 1`, then for every choice of
Kraus operators the rectangle is correct after the leading EC gadget: after the \*-decoder it acts
as the logical `T = R_{π/8}` times an operator on the syndrome (Definition 14.5, operator form).
This holds for every frame of least weight with `Z̄ = Z^⊗7`. -/
theorem tExRec_rectCorrect (F : Steane713.code.Frame (Fin 1) κ) (hF : F.zbar 0 = logicalZ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mA mB mT mA' mB' : Fin 7 → F2)
    {Φ₁ Φ₃ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))} {Ψ : Finset (TLoc (Fin 7) (Fin 7))}
    (hgood : Φ₁.card + Ψ.card + Φ₃.card ≤ 1)
    {A₁ A₃ : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type*} {A₂ : TLoc (Fin 7) (Fin 7) → Type*}
    {K₁ : ∀ l, A₁ l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    {K₂ : ∀ l, A₂ l → Matrix (Fin 2 × Fin 7 → F2) (Fin 2 × Fin 7 → F2) ℂ}
    {K₃ : ∀ l, A₃ l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    (hK₁ : (steaneEC mA mB).IsKrausFault Φ₁ K₁) (hK₂ : (steaneT mT).IsKrausFault Ψ K₂)
    (hK₃ : (steaneEC mA' mB').IsKrausFault Φ₃ K₃) (a₁ : ∀ l, A₁ l) (a₂ : ∀ l, A₂ l)
    (a₃ : ∀ l, A₃ l) :
    (steaneEC mA' mB').krausOp K₃ a₃ * (steaneT mT).krausOp K₂ a₂ ∈
      Gadget.RectCorrect F z (Clifford.tGate (0 : Fin 1)) ((steaneEC mA mB).krausOp K₁ a₁) :=
  Gadget.exRec_rectCorrect_of_good F z (steaneEC_isFTECH F z hMin mA mB hK₁ a₁)
    (steaneT_isGa F hF z hMin mT (hK₂ a₂)) (steaneEC_isFTECH F z hMin mA' mB' hK₃ a₃).isEC
    hgood

/-- **Theorem 14.1 for the truncated `T` exRec** (Definition 14.6, eq. (14.5)): a leading Steane
EC gadget and the `T` gadget with `#Φ₁ + #Ψ ≤ 1`. -/
theorem truncTExRec_rectCorrect (F : Steane713.code.Frame (Fin 1) κ) (hF : F.zbar 0 = logicalZ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mA mB mT : Fin 7 → F2)
    {Φ₁ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))} {Ψ : Finset (TLoc (Fin 7) (Fin 7))}
    (hgood : Φ₁.card + Ψ.card ≤ 1)
    {A₁ : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type*} {A₂ : TLoc (Fin 7) (Fin 7) → Type*}
    {K₁ : ∀ l, A₁ l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    {K₂ : ∀ l, A₂ l → Matrix (Fin 2 × Fin 7 → F2) (Fin 2 × Fin 7 → F2) ℂ}
    (hK₁ : (steaneEC mA mB).IsKrausFault Φ₁ K₁) (hK₂ : (steaneT mT).IsKrausFault Ψ K₂)
    (a₁ : ∀ l, A₁ l) (a₂ : ∀ l, A₂ l) :
    (steaneT mT).krausOp K₂ a₂ ∈
      Gadget.RectCorrect F z (Clifford.tGate (0 : Fin 1)) ((steaneEC mA mB).krausOp K₁ a₁) :=
  Gadget.truncExRec_rectCorrect_of_good F z (steaneEC_isFTECH F z hMin mA mB hK₁ a₁)
    (steaneT_isGa F hF z hMin mT (hK₂ a₂)) hgood

/-- Frames of least weight extending the transversal logical frame `(X^⊗7, Z^⊗7)` of the Steane
code exist, so the hypotheses on the frame in `tExRec_rectCorrect` can be met. -/
theorem exists_frame_zbar :
    ∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank),
      F.zbar 0 = logicalZ ∧ F.IsMinWeight := by
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis Steane713.code
  obtain ⟨F, hF, -, hmin⟩ := StabCode.exists_frame hM Steane713.logicalFrame
  refine ⟨F, ?_, hmin⟩
  rw [hF]
  rfl

end TExRec

/-! ### The fault-free Steane `T` gadget -/

section SteaneTIdeal

open Steane713 Hamming743

theorem pullP_one {Q Q₁ : Type*} (e : Q₁ → Q) : pullP e (1 : Pauli Q) = 1 := by
  ext <;> rfl

theorem prodML_one {Q L : Type*} [Fintype Q] [DecidableEq Q] [Fintype L] :
    prodML L (Matrix (Q → F2) (Q → F2) ℂ) (fun _ => 1) = 1 := by
  rw [prodML_apply]
  simp

theorem restrictLin_one_block (b : Fin 2) :
    restrictLin (fun i : Fin 7 => (b, i)) (1 : Matrix (Fin 2 × Fin 7 → F2) (Fin 2 × Fin 7 → F2) ℂ) =
      1 := by
  have h := restrictLin_toMatrix_block (ι := Fin 7) b (P := 1)
    (fun q hq => by simp [GenPauli.mem_support] at hq)
  rw [pullP_one] at h
  simpa using h

theorem magicPrep_eval_one : magicPrep.eval (fun _ => 1) = magicA := by
  change applyLin magicA (prodML (Fin 7) _ fun _ => 1) = _
  rw [prodML_one, applyLin, LinearMap.coe_mk, AddHom.coe_mk]
  exact Matrix.one_mulVec _

/-- **The fault-free Steane `T` gadget** for the record `m`: the correction decided by `m`, the `Z`
measurement of the ancilla with the record `m`, the transversal `CNOT`, on the data and the magic
ancilla. -/
theorem steaneT_eval_one (m : Fin 7 → F2) :
    (steaneT m).eval (fun _ => 1) = corrMat (decodeBit m) * measZ m * cxMat * embedA magicA := by
  have h1 : (fun _ : TLoc (Fin 7) (Fin 7) => (1 : Matrix (Fin 2 × Fin 7 → F2) _ ℂ)) =
      fun _ => Pauli.toMatrix (1 : Pauli (Fin 2 × Fin 7)) := by
    funext _
    rw [map_one]
  change (steaneT m).eval _ = _
  rw [h1]
  change (steaneT m).pauliBranch (fun _ => 1) = _
  rw [tCircuit_pauliBranch]
  simp only [map_one, corrLayer, ancPrep, MultilinearMap.compLinearMap_apply,
    restrictLin_one_block, prodML_one, layerT, LinearMap.compMultilinearMap_apply,
    LinearMap.mulRight_apply, Matrix.one_mul, Matrix.mul_one]
  rw [magicPrep_eval_one]

set_option maxRecDepth 100000 in
theorem card_hamming : (univ.filter fun y : Fin 7 → F2 => checkMatrix *ᵥ y = 0).card = 16 := by
  decide

theorem tau_norm (b : F2) : star (tau b) * tau b = 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [tau_zero, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, map_ofNat]
  · rw [tau_one, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, map_ofNat]

theorem magicA_norm : ∑ y, star (magicA y) * magicA y = 16 := by
  have h : ∀ y, star (magicA y) * magicA y = if checkMatrix *ᵥ y = 0 then 1 else 0 := by
    intro y
    simp only [magicA]
    split_ifs
    · exact tau_norm _
    · simp
  simp only [h]
  rw [Finset.sum_boole, card_hamming]
  norm_num

/-- **The fault-free Steane `T` gadget is trace preserving up to normalization**: the sum over the
records of `W_m† W_m` is `16`, the squared norm of the (unnormalized) magic ancilla. -/
theorem sum_steaneT_eval_one :
    ∑ m : Fin 7 → F2, ((steaneT m).eval fun _ => 1)ᴴ * (steaneT m).eval (fun _ => 1) =
      (16 : ℂ) • (1 : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) := by
  have hW : ∀ m : Fin 7 → F2, ((steaneT m).eval fun _ => 1)ᴴ * (steaneT m).eval (fun _ => 1) =
      (embedA magicA)ᴴ * (cxMat (ι := Fin 7))ᴴ * ((measZ m)ᴴ * measZ m) * cxMat (ι := Fin 7) *
        embedA magicA := by
    intro m
    rw [steaneT_eval_one]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (corrMat (decodeBit m))ᴴ, corrMat_unitary, Matrix.one_mul]
  simp only [hW]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_measZ, Matrix.mul_one,
    Matrix.mul_assoc (embedA magicA)ᴴ, cxMat_unitary, Matrix.mul_one,
    embedA_conjTranspose_mul, magicA_norm]

end SteaneTIdeal

end TInjection

end PauliFrame
