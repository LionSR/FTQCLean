/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertMeasGadgets

/-!
# Cat-state measurement as a Hilbert-space circuit

This file builds the non-destructive cat-state measurement of a Pauli operator (Gottesman,
Section 12.1.2, Figure 12.2) as a concrete Hilbert-space circuit with locations, proves that its
Pauli branches realize the frame measurement step `CatCircuit.gadget` of
`FTQCLean.FT.FTMeasurement`, and derives in Hilbert space, under arbitrary faults at every
location (including the cat preparation): eq. (12.8) (the fault-free gadget is the ideal
measurement), eq. (12.7) and Lemma 12.2 (eqs. (12.10) and (12.13): after the ideal decoder the
noisy measurement only decoheres the logical state in the eigenbasis of the measured operator),
and Theorem 12.1 (`2 t + 1` repetitions interleaved with fault-tolerant EC circuits and a majority
vote satisfy the MCP), unconditionally for every stabilizer code with Knill EC.

## The model

* **Clifford gates up to a phase** (`CatMeasCircuit.Pushes`): `U X^v = c X^{v + h v} U`. A
  controlled gate with commuting Hermitian Pauli control observable `A` and target `B` is
  `(1 + A + B - A B) / 2` (`CatMeasCircuit.ctrlMat`), and conjugates `v` to
  `v + form v b • a + form v a • b` (`CatMeasCircuit.ctrlMat_pushes`, the four cases of
  Gottesman, Table 6.1); products of commuting such gates compose
  (`CatMeasCircuit.pushes_list_prod`).
* **Register.** The data qubits `ι` and the cat qubits `κ`, `ι ⊕ κ`; the cat qubit `k` controls
  the Hermitian single-qubit Pauli `ctrl k` on the data qubit `pos k` (`CatMeasCircuit.catU`),
  and the measured operator is their product `CatMeasCircuit.measOp`, Hermitian, with vector the
  frame model's `C.pauli` (`CatMeasCircuit.toSymp_measOp`). The cat state `|0…0⟩ + |1…1⟩`
  (`CatMeasCircuit.catVec`) comes from a preparation circuit on any register `Qc` containing the
  cat qubits (`e : κ → Qc`), whose Pauli branches realize a frame preparation gadget.
* **The circuit** (`CatMeasCircuit.catMeasCircuit`): cat preparation, the layer of controlled
  Paulis followed by one fault location per gate, one fault location before each `X` measurement
  of a cat qubit, and the `X` measurement with record `m` (`CatMeasCircuit.measX`); the reported
  bit is the parity `∑ m`. The value is the Kraus operator for `m` on the data.
* **Realization of a measurement step** (`CatMeasCircuit.RealizesStep`): on `E χ` a Pauli branch
  returns an amplitude times the frame state `G.out E ψ` of the projection of `χ` onto the
  eigenvalue `(-1)^{o + bit}` of the measured operator.
* **Decoherence** (`CatMeasCircuit.DecoheresCorrect`): after the ideal decoder, each syndrome
  branch of the Kraus operator on `r`-filtered inputs is a combination of `Π̄_b · decodeKraus s`,
  `Π̄_b` the logical projectors of the measured operator.
* **Repetition** (`CatMeasCircuit.repProd`): `K_{2t} B_{2t-1} K_{2t-1} ⋯ B_0 K_0` for measurement
  branches `K_i` and EC branches `B_j` (any EC circuits whose Pauli branches realize a frame FTEC
  gadget). The frame gadget is `repeatedMeas` with the ideal outcome as randomness
  (`CatMeasCircuit.repeatedMeasB`). The lift to arbitrary faults uses the multilinearity of the
  product in the factors (`CatMeasCircuit.repProd_mem_span`, Corollary 10.2 factor by factor).

## Main statements

* `PauliFrame.CatMeasCircuit.measX_catU_catVec`,
  `PauliFrame.CatMeasCircuit.catMeasCircuit_ideal_eval` (**eq. (12.8) as an operator
  identity**): with the ideal cat state and no faults the Kraus
  operator for the record `m` is `2^{1 - w/2} Π_{∑ m}`, the projector of the ideal measurement.
* `PauliFrame.CatMeasCircuit.catMeasCircuit_realizesStep`: the Pauli branches of the circuit
  realize `C.gadget Gc`.
* `PauliFrame.CatMeasCircuit.catMeasCircuit_hilbert` (**eq. (12.7) and Lemma 12.2 in Hilbert
  space**, arbitrary faults, `r + s ≤ t`).
* `PauliFrame.CatMeasCircuit.catRepeatedMeas_hilbert_isMCPH` (**Theorem 12.1 in Hilbert space**,
  arbitrary faults in the cat measurements and in the EC circuits) and
  `PauliFrame.CatMeasCircuit.catRepeatedMeas_knill_hilbert_isMCPH` (unconditional: every
  stabilizer code of distance `2 t + 1`, ideal cat preparation with faults, Knill EC with the
  ideal Bell pair with faults).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.1, Corollary 10.2, Definitions 10.15–10.18, Section 12.1.2
(Figure 12.2, eqs. (12.1)–(12.5)), Section 12.1.4 (Figure 12.5), Section 12.1.5 (Theorem 12.1,
eqs. (12.7)–(12.27), Lemma 12.2).
-/

open Finset Matrix

namespace PauliFrame

namespace CatMeasCircuit

open ECCircuit MeasCircuit

/-! ### Clifford gates up to a phase -/

section Push

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrix of the Pauli operator without phase above a symplectic vector. -/
noncomputable abbrev sympMat (v : Symp Q F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q)

/-- **A Clifford gate up to a phase.** The matrix `U` conjugates every Pauli operator `v` to
`v + h v`, up to a phase: `U X^v = c X^{v + h v} U`. -/
def Pushes (U : Matrix (Q → F2) (Q → F2) ℂ) (h : Symp Q F2 →ₗ[F2] Symp Q F2) : Prop :=
  ∀ v : Symp Q F2, ∃ c : ℂ, U * sympMat v = c • (sympMat (v + h v) * U)

/-- Two Pauli matrices commute up to the sign of the symplectic form of their vectors. -/
theorem toMatrix_mul_toMatrix_comm (P R : Pauli Q) :
    Pauli.toMatrix P * Pauli.toMatrix R =
      sgn (Symp.form P.toSymp R.toSymp) • (Pauli.toMatrix R * Pauli.toMatrix P) := by
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp R.toSymp) with h0 | h1
  · rw [h0, sgn_zero, one_smul]
    exact Pauli.toMatrix_mul_eq_iff.2 h0
  · rw [h1, sgn_one, neg_one_smul]
    exact Pauli.toMatrix_mul_eq_neg_iff.2 h1

/-- **A product of commuting Clifford gates up to a phase.** If the gates `U j` push `v` to
`v + h j v` and the corrections `h j` annihilate each other's ranges, the product (in the order of
`List.ofFn`) pushes `v` to `v + ∑ j, h j v`. -/
theorem pushes_list_prod {n : ℕ} (U : Fin n → Matrix (Q → F2) (Q → F2) ℂ)
    (h : Fin n → Symp Q F2 →ₗ[F2] Symp Q F2) (hU : ∀ j, Pushes (U j) (h j))
    (hh : ∀ j k v, h j (h k v) = 0) : Pushes (List.ofFn U).prod (∑ j, h j) := by
  induction n with
  | zero =>
    intro v
    refine ⟨1, ?_⟩
    simp
  | succ n ih =>
    intro v
    obtain ⟨c₁, hc₁⟩ := ih (fun j => U j.succ) (fun j => h j.succ) (fun j => hU j.succ)
      (fun j k v => hh j.succ k.succ v) v
    set w := v + (∑ j : Fin n, h j.succ) v
    obtain ⟨c₀, hc₀⟩ := hU 0 w
    refine ⟨c₁ * c₀, ?_⟩
    have hw : w + h 0 w = v + (∑ j : Fin (n + 1), h j) v := by
      have h0 : h 0 ((∑ j : Fin n, h j.succ) v) = 0 := by
        rw [LinearMap.sum_apply, map_sum]
        exact Finset.sum_eq_zero fun j _ => hh 0 j.succ v
      rw [Fin.sum_univ_succ, LinearMap.add_apply, map_add, h0, add_zero]
      simp only [w]
      abel
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, hc₁, Matrix.mul_smul,
      ← Matrix.mul_assoc, hc₀, Matrix.smul_mul, smul_smul, hw, Matrix.mul_assoc]

/-- **A controlled gate** with control observable `A` and target operator `B` (two commuting
Hermitian Pauli matrices): `(1 + A + B - A B) / 2`, that is `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ B` when `A` is
the `Z` operator of the control qubit. -/
noncomputable def ctrlMat (A B : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + A + B - A * B)

/-- The symplectic correction of a controlled gate with control vector `a` and target vector `b`:
`v ↦ form v b • a + form v a • b` (Gottesman, Table 6.1 for the controlled Paulis). -/
noncomputable def ctrlH (a b : Symp Q F2) : Symp Q F2 →ₗ[F2] Symp Q F2 :=
  (Symp.form.flip b).smulRight a + (Symp.form.flip a).smulRight b

omit [DecidableEq Q] in
theorem ctrlH_apply (a b v : Symp Q F2) :
    ctrlH a b v = Symp.form v b • a + Symp.form v a • b := rfl

/-- Conjugation of a controlled gate by an operator that commutes or anticommutes with the control
observable and with the target operator (the four cases of Gottesman, Table 6.1): the gate picks
up the control observable when the operator anticommutes with the target, and the target when it
anticommutes with the control. -/
theorem ctrlMat_mul_aux (A B R : Matrix (Q → F2) (Q → F2) ℂ) (α β : F2) (hA2 : A * A = 1)
    (hB2 : B * B = 1) (hAB : B * A = A * B) (hRA : A * R = sgn α • (R * A))
    (hRB : B * R = sgn β • (R * B)) :
    ∃ c : ℂ, ctrlMat A B * R =
      c • (R * ((if β = 1 then A else 1) * (if α = 1 then B else 1)) * ctrlMat A B) := by
  have hW : ctrlMat A B * R = R * ((1 / 2 : ℂ) • (1 + sgn α • A + sgn β • B -
      (sgn α * sgn β) • (A * B))) := by
    have h3 : A * B * R = (sgn α * sgn β) • (R * (A * B)) := by
      rw [Matrix.mul_assoc, hRB, Matrix.mul_smul, ← Matrix.mul_assoc, hRA, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc, mul_comm]
    rw [ctrlMat, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.one_mul, hRA, hRB, h3, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  rw [hW]
  rcases F2.eq_zero_or_eq_one α with rfl | rfl <;> rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · refine ⟨1, ?_⟩
    simp only [sgn_zero, one_smul, one_mul, zero_ne_one, ↓reduceIte, Matrix.mul_one, ctrlMat]
  · refine ⟨1, ?_⟩
    simp only [sgn_zero, sgn_one, one_smul, one_mul, zero_ne_one, ↓reduceIte, Matrix.mul_one,
      ctrlMat, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, hA2, Matrix.one_mul]
    congr 1
    simp only [neg_smul, one_smul, sub_neg_eq_add]
    abel
  · refine ⟨1, ?_⟩
    simp only [sgn_zero, sgn_one, one_smul, mul_one, zero_ne_one, ↓reduceIte, Matrix.one_mul,
      ctrlMat, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, hAB, Matrix.mul_assoc, hB2, Matrix.mul_one]
    congr 1
    simp only [neg_smul, one_smul, sub_neg_eq_add]
    abel
  · refine ⟨-1, ?_⟩
    simp only [sgn_one, ↓reduceIte, ctrlMat, Matrix.mul_assoc]
    have e1 : B * (A * B) = A := by
      rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc, hB2, Matrix.mul_one]
    have e2 : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
    have key : A * (B * ((1 / 2 : ℂ) • (1 + A + B - A * B))) =
        (1 / 2 : ℂ) • (A * B + B + A - 1) := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_one, e1, hAB, hB2, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_one, e2, hA2]
    rw [key]
    calc R * ((1 / 2 : ℂ) • (1 + (-1 : ℂ) • A + (-1 : ℂ) • B - ((-1 : ℂ) * -1) • (A * B)))
        = R * ((1 / 2 : ℂ) • ((-1 : ℂ) • (A * B + B + A - 1))) := by
          congr 2
          simp only [neg_smul, one_smul, neg_mul_neg, mul_one, neg_sub]
          abel
      _ = (-1 : ℂ) • (R * ((1 / 2 : ℂ) • (A * B + B + A - 1))) := by
          rw [smul_comm, Matrix.mul_smul]

/-- **The controlled gate is a Clifford gate up to a phase**: it conjugates `v` to
`v + form v b • a + form v a • b`. -/
theorem ctrlMat_pushes {gA gB : Pauli Q} (hA : gA.IsHermitian) (hB : gB.IsHermitian)
    (hAB : Symp.form gA.toSymp gB.toSymp = 0) :
    Pushes (ctrlMat (Pauli.toMatrix gA) (Pauli.toMatrix gB)) (ctrlH gA.toSymp gB.toSymp) := by
  intro v
  have hAB' : Pauli.toMatrix gB * Pauli.toMatrix gA = Pauli.toMatrix gA * Pauli.toMatrix gB := by
    rw [toMatrix_mul_toMatrix_comm gB gA, Symp.form_comm, hAB, sgn_zero, one_smul]
  have hRA := toMatrix_mul_toMatrix_comm gA (GenPauli.ofSymp v)
  have hRB := toMatrix_mul_toMatrix_comm gB (GenPauli.ofSymp v)
  rw [GenPauli.toSymp_ofSymp] at hRA hRB
  obtain ⟨c, hc⟩ := ctrlMat_mul_aux _ _ (sympMat v) _ _
    (Pauli.toMatrix_mul_self_of_isHermitian hA) (Pauli.toMatrix_mul_self_of_isHermitian hB)
    hAB' hRA hRB
  -- the product `R A^β B^α` is a phase times the operator of `v + β a + α b`
  have hX : ∀ (g : Pauli Q) (b : F2) (u : Symp Q F2), ∃ d : ℂ,
      sympMat u * (if b = 1 then Pauli.toMatrix g else 1) = d • sympMat (u + b • g.toSymp) := by
    intro g b u
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · exact ⟨1, by simp⟩
    · obtain ⟨c₁, hc₁⟩ := toMatrix_eq_smul_ofSymp g
      obtain ⟨d₁, hd₁⟩ := toMatrix_ofSymp_mul u g.toSymp
      refine ⟨c₁ * d₁, ?_⟩
      simp only [↓reduceIte, one_smul]
      rw [hc₁, Matrix.mul_smul, hd₁, smul_smul]
  obtain ⟨d₁, hd₁⟩ := hX gA (Symp.form gB.toSymp v) v
  obtain ⟨d₂, hd₂⟩ := hX gB (Symp.form gA.toSymp v) (v + Symp.form gB.toSymp v • gA.toSymp)
  refine ⟨c * d₁ * d₂, ?_⟩
  rw [hc, ← Matrix.mul_assoc, hd₁, Matrix.smul_mul, hd₂, smul_smul, Matrix.smul_mul, smul_smul,
    ctrlH_apply, Symp.form_comm v, Symp.form_comm v, add_assoc, mul_assoc]

end Push

/-! ### The cat state -/

/-- **The cat state** `|0…0⟩ + |1…1⟩` (unnormalized; Gottesman, Section 12.1.2). -/
noncomputable def catVec (κ : Type*) [Fintype κ] [DecidableEq κ] : (κ → F2) → ℂ :=
  Pi.single 0 1 + Pi.single 1 1

/-! ### The controlled-Pauli layer of a cat-state measurement -/

section Gates

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : CatCircuit ι κ)

/-- The `Z` operator of the cat qubit `k` on the register `ι ⊕ κ` (data `inl`, cat `inr`), as a
symplectic vector: the control observable of the controlled gate of cat qubit `k`. -/
def ctlVec (k : κ) : Symp (ι ⊕ κ) F2 := Symp.mk 0 (Pi.single (Sum.inr k) 1)

/-- The single-qubit Pauli `ctrl k` on the data qubit `pos k`, as a symplectic vector: the target
operator of the controlled gate of cat qubit `k`. -/
def tgtVec (k : κ) : Symp (ι ⊕ κ) F2 :=
  Symp.mk (Pi.single (Sum.inl (C.pos k)) (Symp.x C.ctrl k))
    (Pi.single (Sum.inl (C.pos k)) (Symp.z C.ctrl k))

/-- **The controlled-Pauli gate of the cat qubit `k`** (Gottesman, Figure 12.2): controlled on
the cat qubit `k`, it applies the Hermitian single-qubit Pauli `ctrl k` to the data qubit
`pos k`. -/
noncomputable def catGate (k : κ) : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ :=
  ctrlMat (Pauli.toMatrix (Pauli.herm (ctlVec k))) (Pauli.toMatrix (Pauli.herm (tgtVec C k)))

/-- **The layer of controlled-Pauli gates** of a cat-state measurement, one for each cat qubit (they
act on disjoint pairs of qubits). -/
noncomputable def catU : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ :=
  (List.ofFn fun j : Fin (Fintype.card κ) => catGate C ((Fintype.equivFin κ).symm j)).prod

/-- The symplectic action of the layer of controlled-Pauli gates: `X` on a cat qubit spreads to
the controlled Pauli on the data, and a data error anticommuting with a controlled Pauli puts a
`Z` on its cat qubit. -/
noncomputable def catH : Symp (ι ⊕ κ) F2 →ₗ[F2] Symp (ι ⊕ κ) F2 :=
  ∑ k, ctrlH (ctlVec k) (tgtVec C k)

theorem form_ctlVec (v : Symp (ι ⊕ κ) F2) (k : κ) :
    Symp.form v (ctlVec k) = v (Sum.inl (Sum.inr k)) := by
  classical
  rw [Symp.form_eq_add]
  simp [ctlVec, dotProduct_single]

theorem form_tgtVec (v : Symp (ι ⊕ κ) F2) (k : κ) :
    Symp.form v (tgtVec C k) = v (Sum.inl (Sum.inl (C.pos k))) * Symp.z C.ctrl k +
      Symp.x C.ctrl k * v (Sum.inr (Sum.inl (C.pos k))) := by
  rw [Symp.form_eq_add]
  simp [tgtVec, dotProduct_single, single_dotProduct]

theorem form_ctlVec_ctlVec (j k : κ) :
    Symp.form (ctlVec j : Symp (ι ⊕ κ) F2) (ctlVec k) = 0 := by
  rw [form_ctlVec]
  rfl

theorem form_tgtVec_ctlVec (j k : κ) : Symp.form (tgtVec C j) (ctlVec k) = 0 := by
  rw [form_ctlVec]
  simp [tgtVec]

theorem form_tgtVec_tgtVec (j k : κ) : Symp.form (tgtVec C j) (tgtVec C k) = 0 := by
  rw [form_tgtVec]
  by_cases h : j = k
  · subst h
    simp only [tgtVec, Symp.mk_inl, Symp.mk_inr, Pi.single_eq_same]
    rw [mul_comm, f2_add_self]
  · have hp : C.pos k ≠ C.pos j := fun h' => h (C.pos_injective h').symm
    simp [tgtVec, hp]

theorem catH_apply (v : Symp (ι ⊕ κ) F2) :
    catH C v =
      ∑ k, (Symp.form v (tgtVec C k) • ctlVec k + v (Sum.inl (Sum.inr k)) • tgtVec C k) := by
  simp only [catH, LinearMap.sum_apply, ctrlH_apply, form_ctlVec]

theorem catH_catH (v : Symp (ι ⊕ κ) F2) (j k : κ) :
    ctrlH (ctlVec j) (tgtVec C j) (ctrlH (ctlVec k) (tgtVec C k) v) = 0 := by
  have h1 : Symp.form (ctrlH (ctlVec k) (tgtVec C k) v) (tgtVec C j) = 0 := by
    rw [ctrlH_apply, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Symp.form_comm (ctlVec k), form_tgtVec_ctlVec, form_tgtVec_tgtVec]
    simp
  have h2 : Symp.form (ctrlH (ctlVec k) (tgtVec C k) v) (ctlVec j) = 0 := by
    rw [ctrlH_apply, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, form_ctlVec_ctlVec, form_tgtVec_ctlVec]
    simp
  rw [ctrlH_apply, h1, h2, zero_smul, zero_smul, add_zero]

/-- **The layer of controlled-Pauli gates is a Clifford gate up to a phase** with symplectic
action `v ↦ v + catH v`. -/
theorem catU_pushes : Pushes (catU C) (catH C) := by
  set e := (Fintype.equivFin κ).symm
  have h := pushes_list_prod (fun j : Fin (Fintype.card κ) => catGate C (e j))
    (fun j => ctrlH (ctlVec (e j)) (tgtVec C (e j)))
    (fun j => by
      have := ctrlMat_pushes (Q := ι ⊕ κ) (Pauli.isHermitian_herm (ctlVec (e j)))
        (Pauli.isHermitian_herm (tgtVec C (e j)))
        (by
          rw [Pauli.toSymp_herm, Pauli.toSymp_herm, Symp.form_comm]
          exact form_tgtVec_ctlVec C _ _)
      rwa [Pauli.toSymp_herm, Pauli.toSymp_herm] at this)
    (fun j k v => catH_catH C v _ _)
  have hsum : (∑ j : Fin (Fintype.card κ), ctrlH (ctlVec (e j)) (tgtVec C (e j))) = catH C :=
    Equiv.sum_comp e (fun k => ctrlH (ctlVec k) (tgtVec C k))
  rw [hsum] at h
  exact h

end Gates

/-! ### The ideal cat-state measurement -/

section Ideal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : CatCircuit ι κ)

/-- The controlled Pauli of the cat qubit `k`, on the data block: the Hermitian single-qubit Pauli
`ctrl k` on the data qubit `pos k`. -/
def tgtD (k : κ) : Pauli ι := pullP Sum.inl (Pauli.herm (tgtVec C k))

/-- **The measured operator** of a cat-state measurement: the product of the controlled Paulis
on the data, `P = ⊗ₖ (ctrl k)_{pos k}` (Gottesman, Figure 12.2). -/
noncomputable def measOp : Pauli ι :=
  (List.ofFn fun j : Fin (Fintype.card κ) => tgtD C ((Fintype.equivFin κ).symm j)).prod

theorem toSymp_tgtD (k : κ) :
    (tgtD C k).toSymp = Symp.mk (Pi.single (C.pos k) (Symp.x C.ctrl k))
      (Pi.single (C.pos k) (Symp.z C.ctrl k)) := by
  apply Symp.ext_xz <;> funext i <;>
    simp [tgtD, pullP, tgtVec, Pi.single_apply, GenPauli.toSymp]

theorem tgtD_isHermitian (k : κ) : (tgtD C k).IsHermitian := by
  have h := Pauli.isHermitian_iff_phase.1 (Pauli.isHermitian_herm (tgtVec C k))
  rw [Pauli.isHermitian_iff_phase]
  have hdot : (tgtD C k).z ⬝ᵥ (tgtD C k).x = (Pauli.herm (tgtVec C k)).z ⬝ᵥ
      (Pauli.herm (tgtVec C k)).x := by
    simp only [tgtD, pullP_x, pullP_z, Pauli.herm_x, Pauli.herm_z, dotProduct,
      Fintype.sum_sum_type, Function.comp_apply]
    simp [tgtVec]
  rw [hdot]
  exact h

theorem tgtD_commute (j k : κ) : Commute (tgtD C j) (tgtD C k) := by
  rw [Pauli.commute_iff, toSymp_tgtD, toSymp_tgtD, Symp.form_eq_add]
  simp only [Symp.x_mk, Symp.z_mk, single_dotProduct, Pi.single_apply]
  by_cases h : j = k
  · subst h
    simp only [↓reduceIte]
    rw [mul_comm, f2_add_self]
  · have hp : C.pos k ≠ C.pos j := fun h' => h (C.pos_injective h').symm
    simp [hp, hp.symm]

omit [DecidableEq ι] in
/-- A product of pairwise commuting Hermitian Pauli operators is Hermitian. -/
theorem isHermitian_list_prod {n : ℕ} (f : Fin n → Pauli ι) (hf : ∀ j, (f j).IsHermitian)
    (hc : ∀ j k, Commute (f j) (f k)) : (List.ofFn f).prod.IsHermitian := by
  induction n with
  | zero => simpa using GenPauli.isHermitian_one
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine (hf 0).mul (ih _ (fun j => hf j.succ) (fun j k => hc j.succ k.succ)) ?_
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact hc 0 j.succ

omit [DecidableEq ι] in
/-- The symplectic vector of a product of Pauli operators is the sum of their vectors. -/
theorem toSymp_list_prod {n : ℕ} (f : Fin n → Pauli ι) :
    (List.ofFn f).prod.toSymp = ∑ j, (f j).toSymp := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, GenPauli.toSymp_mul, ih, Fin.sum_univ_succ]

/-- The measured operator is Hermitian, so it has eigenvalues `±1`. -/
theorem measOp_isHermitian : (measOp C).IsHermitian :=
  isHermitian_list_prod _ (fun _ => tgtD_isHermitian C _) (fun _ _ => tgtD_commute C _ _)

/-- **The measured operator is the Pauli `C.pauli` of the frame model**, `push pos ctrl`. -/
theorem toSymp_measOp : (measOp C).toSymp = C.pauli := by
  rw [measOp, toSymp_list_prod,
    Equiv.sum_comp (Fintype.equivFin κ).symm (fun k => (tgtD C k).toSymp)]
  simp only [toSymp_tgtD]
  apply Symp.ext_xz <;> funext i <;>
    simp only [map_sum, Symp.x_mk, Symp.z_mk, Finset.sum_apply, Pi.single_apply, CatCircuit.pauli,
      x_push, z_push, Finset.sum_filter] <;>
    exact Finset.sum_congr rfl fun k _ => by simp only [@eq_comm _ i]

/-- The projector of the ideal measurement of the measured operator onto the outcome `b`. -/
noncomputable def catProj (b : F2) : Matrix (ι → F2) (ι → F2) ℂ := pauliProj (measOp C) b

theorem numY_ctlVec (k : κ) : Pauli.numY (ctlVec k : Symp (ι ⊕ κ) F2) = 0 := by
  rw [Pauli.numY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ h
  simp [ctlVec] at h

omit [Fintype ι] [DecidableEq ι] in
theorem toMatrix_Z_mulVec_single (k : κ) (c : κ → F2) :
    Pauli.toMatrix (Pauli.Z k : Pauli κ) *ᵥ (Pi.single c 1 : (κ → F2) → ℂ) =
      sgn (c k) • Pi.single c 1 := by
  funext t
  rw [toMatrix_mulVec_apply]
  simp only [GenPauli.Z_phase, GenPauli.Z_x, GenPauli.Z_z, add_zero, AddChar.map_zero_eq_one,
    one_mul, single_dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases ht : t = c
  · subst ht
    rfl
  · simp [ht]

theorem toMatrix_herm_ctlVec_mulVec (k : κ) (φ : (ι → F2) → ℂ) (c : κ → F2) :
    Pauli.toMatrix (Pauli.herm (ctlVec k)) *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single c 1) =
      sgn (c k) • tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single c 1) := by
  rw [toMatrix_mulVec_tensor]
  have h1 : pullP (⇑(Equiv.refl (ι ⊕ κ)) ∘ Sum.inl) (Pauli.herm (ctlVec k)) = 1 := by
    ext i
    · simp [pullP, ctlVec]
    · simp [pullP, ctlVec]
    · change ((Pauli.numY (ctlVec k : Symp (ι ⊕ κ) F2) : ℕ) : ZMod 4) = 0
      rw [numY_ctlVec]
      rfl
  have h2 : pullP0 (⇑(Equiv.refl (ι ⊕ κ)) ∘ Sum.inr) (Pauli.herm (ctlVec k)) = Pauli.Z k := by
    ext i
    · simp [pullP0, ctlVec]
    · simp [pullP0, ctlVec, Pi.single_apply]
    · rfl
  rw [h1, h2, map_one, Matrix.one_mulVec, toMatrix_Z_mulVec_single, tensor_smul_right]

theorem toMatrix_herm_tgtVec_mulVec (k : κ) (φ : (ι → F2) → ℂ) (γ : (κ → F2) → ℂ) :
    Pauli.toMatrix (Pauli.herm (tgtVec C k)) *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ γ =
      tensor (Equiv.refl (ι ⊕ κ)) (Pauli.toMatrix (tgtD C k) *ᵥ φ) γ := by
  rw [toMatrix_mulVec_tensor]
  have h1 : pullP0 (⇑(Equiv.refl (ι ⊕ κ)) ∘ Sum.inr) (Pauli.herm (tgtVec C k)) = 1 := by
    ext i
    · simp [pullP0, tgtVec]
    · simp [pullP0, tgtVec]
    · rfl
  rw [h1, map_one, Matrix.one_mulVec]
  rfl

/-- **The controlled gate of cat qubit `k` on a cat basis state** `|c⟩`: it applies the
controlled Pauli to the data when `c k = 1`. -/
theorem catGate_mulVec_single (k : κ) (φ : (ι → F2) → ℂ) (c : κ → F2) :
    catGate C k *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single c 1) =
      tensor (Equiv.refl (ι ⊕ κ)) (if c k = 1 then Pauli.toMatrix (tgtD C k) *ᵥ φ else φ)
        (Pi.single c 1) := by
  rw [catGate, ctrlMat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, toMatrix_herm_ctlVec_mulVec,
    toMatrix_herm_tgtVec_mulVec, toMatrix_herm_ctlVec_mulVec]
  funext t
  rcases F2.eq_zero_or_eq_one (c k) with h | h <;>
    simp only [h, sgn_zero, sgn_one, one_smul, neg_one_smul, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, zero_ne_one, ↓reduceIte] <;> ring

/-- A product of gates each acting on the data alone, for a fixed state `γ` of the cat qubits. -/
theorem list_prod_mulVec_pairT {n : ℕ} (U : Fin n → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ)
    (D : Fin n → Matrix (ι → F2) (ι → F2) ℂ) (γ : (κ → F2) → ℂ)
    (h : ∀ j φ, U j *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ γ = tensor (Equiv.refl (ι ⊕ κ)) (D j *ᵥ φ) γ)
    (φ : (ι → F2) → ℂ) :
    (List.ofFn U).prod *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ γ =
      tensor (Equiv.refl (ι ⊕ κ)) ((List.ofFn D).prod *ᵥ φ) γ := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec,
      ih (fun j => U j.succ) (fun j => D j.succ) (fun j φ => h j.succ φ), h,
      Matrix.mulVec_mulVec]

/-- **The layer of controlled-Pauli gates on a cat basis state** `|c⟩`: the data picks up the
controlled Paulis of the cat qubits with `c k = 1`. -/
theorem catU_mulVec_single (c : κ → F2) (φ : (ι → F2) → ℂ) :
    catU C *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single c 1) =
      tensor (Equiv.refl (ι ⊕ κ)) ((List.ofFn fun j : Fin (Fintype.card κ) =>
        if c ((Fintype.equivFin κ).symm j) = 1 then
          Pauli.toMatrix (tgtD C ((Fintype.equivFin κ).symm j)) else 1).prod *ᵥ φ)
        (Pi.single c 1) := by
  refine list_prod_mulVec_pairT _ _ _ (fun j ψ => ?_) φ
  rw [catGate_mulVec_single]
  split_ifs <;> simp

/-- The layer of controlled-Pauli gates leaves `|0…0⟩` alone. -/
theorem catU_mulVec_zero (φ : (ι → F2) → ℂ) :
    catU C *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single 0 1) =
      tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single 0 1) := by
  rw [catU_mulVec_single]
  simp

/-- The layer of controlled-Pauli gates applies the measured operator to the data on
`|1…1⟩`. -/
theorem catU_mulVec_one (φ : (ι → F2) → ℂ) :
    catU C *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single 1 1) =
      tensor (Equiv.refl (ι ⊕ κ)) (Pauli.toMatrix (measOp C) *ᵥ φ) (Pi.single 1 1) := by
  rw [catU_mulVec_single, measOp, map_list_prod, List.map_ofFn]
  simp only [Pi.one_apply, ↓reduceIte]
  rfl

/-- The `X`-basis measurement of the cat qubits with the record `m`, keeping the data:
`Ψ ↦ (I ⊗ ⟨m| H^{⊗w}) Ψ`, as a linear map. -/
noncomputable def measXLin (m : κ → F2) : ((ι ⊕ κ → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun Ψ d := ∑ a, hadRow m a * Ψ (Sum.elim d a)
  map_add' Ψ Ψ' := by
    funext d
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    funext d
    simp [Finset.mul_sum, mul_left_comm]

/-- The Kraus operator of the `X`-basis measurement of the cat qubits with the record `m`. -/
noncomputable def measX (m : κ → F2) : Matrix (ι → F2) (ι ⊕ κ → F2) ℂ :=
  LinearMap.toMatrix' (measXLin m)

theorem measX_mulVec (m : κ → F2) (Ψ : (ι ⊕ κ → F2) → ℂ) (d : ι → F2) :
    (measX m *ᵥ Ψ) d = ∑ a, hadRow m a * Ψ (Sum.elim d a) := by
  rw [measX, LinearMap.toMatrix'_mulVec]
  rfl

theorem measX_pairT_single (m c : κ → F2) (φ : (ι → F2) → ℂ) :
    measX m *ᵥ tensor (Equiv.refl (ι ⊕ κ)) φ (Pi.single c 1) = hadRow m c • φ := by
  funext d
  rw [measX_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [tensor, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single c]
  · simp [mul_comm]
  · intro a _ ha
    simp [ha]
  · simp

/-- **A Pauli operator before the `X` measurement of the cat qubits** shifts the record by its `Z`
part there, multiplies by a sign independent of the state and acts on the data by its part
there. -/
theorem measX_mulVec_toMatrix (m : κ → F2) (P : Pauli (ι ⊕ κ)) (Ψ : (ι ⊕ κ → F2) → ℂ) :
    measX m *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn (m ⬝ᵥ fun k => P.x (Sum.inr k))) •
        (Pauli.toMatrix (pullP0 Sum.inl P) *ᵥ (measX (m + fun k => P.z (Sum.inr k)) *ᵥ Ψ)) := by
  funext d
  rw [measX_mulVec, Pi.smul_apply, toMatrix_mulVec_apply, measX_mulVec, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight fun k => P.x (Sum.inr k))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, toMatrix_mulVec_apply, elim_add, dotProduct_elim, sgn_add,
    pullP0_phase, pullP0_x, pullP0_z, AddChar.map_zero_eq_one, one_mul, Function.comp_def,
    hadRow_add_right, hadRow_add_left, add_assoc, f2_add_self, add_zero]
  ring

/-- **Equation (12.8) as an operator identity.** With an ideal cat state and no faults, the Kraus
operator of the cat-state measurement for the record `m` is a multiple of the projector of the
ideal measurement of the measured operator onto the parity `∑ m` of the record:
`(I ⊗ ⟨m| H^{⊗w}) U (· ⊗ (|0…0⟩ + |1…1⟩)) = 2^{1 - w/2} Π_{∑ m}`. -/
theorem measX_catU_catVec (m : κ → F2) :
    measX m * catU C * embed2 (catVec κ) =
      (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ) • catProj C (∑ k, m k) := by
  refine matrix_eq_of_forall_mulVec fun χ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, embed2_mulVec, catVec]
  have hlin : tensor (Equiv.refl (ι ⊕ κ)) χ
      (Pi.single (0 : κ → F2) (1 : ℂ) + Pi.single (1 : κ → F2) (1 : ℂ)) =
      tensor (Equiv.refl (ι ⊕ κ)) χ (Pi.single (0 : κ → F2) 1) +
        tensor (Equiv.refl (ι ⊕ κ)) χ (Pi.single (1 : κ → F2) 1) := by
    funext t
    simp [tensor, mul_add]
  rw [hlin, Matrix.mulVec_add, catU_mulVec_zero, catU_mulVec_one, Matrix.mulVec_add,
    measX_pairT_single, measX_pairT_single, catProj, pauliProj, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have h0 : hadRow m 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ := by
    simp [hadRow]
  have h1 : hadRow m 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ * sgn (∑ k, m k) := by
    have hd : m ⬝ᵥ (1 : κ → F2) = ∑ k, m k := by simp [dotProduct]
    rw [hadRow, hd]
  rw [h0, h1]
  funext d
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Ideal

/-! ### Restriction of Pauli faults to a sub-register -/

section Restrict

variable {Q Q₁ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]

/-- The restriction of a Pauli operator supported on the image of `T` under an injective `e` is
the Pauli operator read on the sub-register. -/
theorem restrictLin_toMatrix_of_subset {e : Q₁ → Q} (he : Function.Injective e) {P : Pauli Q}
    {T : Finset Q₁} (h : P.support ⊆ T.image e) :
    restrictLin e (Pauli.toMatrix P) = Pauli.toMatrix (pullP e P) := by
  refine restrictLin_toMatrix he fun q hq => ?_
  by_contra hne
  have hq' : q ∈ P.support := by
    rw [GenPauli.mem_support]
    tauto
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h hq')
  exact hq ⟨j, rfl⟩

omit [DecidableEq Q] [DecidableEq Q₁] in
/-- The restriction of the identity to a sub-register is the identity. -/
theorem restrictLin_one {e : Q₁ → Q} (he : Function.Injective e) :
    restrictLin e (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  classical
  have := restrictLin_toMatrix_of_subset (P := (1 : Pauli Q)) he (T := ∅)
    (fun q hq => by simp [GenPauli.mem_support] at hq)
  rw [map_one] at this
  rw [this, show (pullP e (1 : Pauli Q)) = 1 from rfl, map_one]

omit [DecidableEq Q₁] in
/-- The pull-back of a Pauli operator supported on the image of `T` is supported on `T`. -/
theorem support_pullP_subset {e : Q₁ → Q} (he : Function.Injective e) {P : Pauli Q}
    {T : Finset Q₁} (h : P.support ⊆ T.image e) : (pullP e P).support ⊆ T := by
  intro j hj
  have hq : e j ∈ P.support := by simpa [GenPauli.mem_support] using hj
  obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 (h hq)
  rwa [he hjj] at hj'

end Restrict

/-- The product of identities at all locations is the identity. -/
theorem prodML_one {L A : Type*} [Fintype L] [Ring A] [Algebra ℂ A] :
    prodML L A (fun _ => 1) = 1 := by
  rw [prodML_apply]
  simp

/-- **A cat-state measurement gadget realizes a frame measurement step** `G` with `s` faults
(for the projectors `Pm` of the ideal measurement of the measured operator): for every Pauli
error `E` on the data there is a branch `ψ` of `G` with at most `s` faults such that the Kraus
branch `K`, reporting the outcome `o`, maps `E χ` to an amplitude (independent of `χ`) times the
frame state `G.out E ψ` of the projection of `χ` onto the eigenvalue `(-1)^{o + bit}`, where `bit`
is the flip of the reported bit in the branch. -/
def RealizesStep {ι Ψ : Type*} [Fintype ι] [DecidableEq ι] (G : StepGadget ι Ψ)
    (Pm : F2 → Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) (o : F2)
    (K : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ E : Pauli ι, ∃ ψ : Ψ, G.faults ψ ≤ s ∧ ∃ c : ℂ, ∀ χ : (ι → F2) → ℂ,
    K *ᵥ (Pauli.toMatrix E *ᵥ χ) =
      c • frameState (G.out E.toSymp ψ) (Pm (o + G.bit E.toSymp ψ) *ᵥ χ)

/-! ### The cat-state measurement circuit -/

section Circuit

variable {ι κ Qc Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Qc] [DecidableEq Qc] (C : CatCircuit ι κ)

/-- The locations of the cat-state measurement circuit: those of the cat preparation, then one
location for the controlled gate of each cat qubit and one for its `X` measurement. -/
abbrev CatLoc (κ Lc : Type*) := Lc ⊕ (κ ⊕ κ)

/-- The qubits of the locations of the cat-state measurement circuit, on the register `ι ⊕ Qc`
(data `inl`; the cat preparation acts on `Qc`, whose qubits `e k` carry the cat state). -/
def catSupp (Pc : LocGadget Qc Lc ((κ → F2) → ℂ)) (e : κ → Qc) : CatLoc κ Lc → Finset (ι ⊕ Qc)
  | Sum.inl l => (Pc.supp l).image Sum.inr
  | Sum.inr (Sum.inl k) => {Sum.inl (C.pos k), Sum.inr (e k)}
  | Sum.inr (Sum.inr k) => {Sum.inr (e k)}

/-- The cat state of the circuit: the output of the cat preparation circuit, its fault operators
restricted to its register `Qc`. -/
noncomputable def catPrepML (Pc : LocGadget Qc Lc ((κ → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Lc => Matrix (ι ⊕ Qc → F2) (ι ⊕ Qc → F2) ℂ)
      ((κ → F2) → ℂ) :=
  Pc.eval.compLinearMap fun _ => restrictLin (Sum.inr : Qc → ι ⊕ Qc)

/-- The operator of the cat-state measurement circuit between the cat preparation and the final
measurements, on the data and the cat qubits: the layer of controlled Paulis and its faults, then
the faults of the `X` measurements: `N ↦ M G U`. The fault operators are restricted to the data
and the cat qubits. -/
noncomputable def catBody (e : κ → Qc) :
    MultilinearMap (RingHom.id ℂ) (fun _ : κ ⊕ κ => Matrix (ι ⊕ Qc → F2) (ι ⊕ Qc → F2) ℂ)
      (Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ) :=
  (mlSumElim seqBilQ (layerQ (L := κ) (catU C)) (layerQ (L := κ) 1)).compLinearMap
    fun _ => restrictLin (Sum.map id e)

/-- The bilinear map `(γ, M) ↦ (I ⊗ ⟨m| H^{⊗w}) M (· ⊗ γ)`. -/
noncomputable def catBil (m : κ → F2) :
    ((κ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun γ M => measX m * M * embed2 γ)
    (fun γ γ' M => by rw [map_add, Matrix.mul_add])
    (fun c γ M => by rw [map_smul, Matrix.mul_smul])
    (fun γ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c γ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **The non-destructive cat-state measurement circuit in Hilbert space** for the record `m`
(Gottesman, Section 12.1.2, Figure 12.2): the cat preparation circuit `Pc` prepares the cat state
on the qubits `e k` of its register, the cat qubit `k` controls the single-qubit Pauli `ctrl k` on
the data qubit `pos k`, and every cat qubit is measured in the `X` basis (Hadamard then `Z`
measurement) with the record `m`; the reported bit is the parity `∑ m`. Every gate and
measurement is a location with an arbitrary fault operator. The value is the Kraus operator for
the record `m`, from the data block to the data block. -/
noncomputable def catMeasCircuit (Pc : LocGadget Qc Lc ((κ → F2) → ℂ)) (e : κ → Qc)
    (m : κ → F2) : LocGadget (ι ⊕ Qc) (CatLoc κ Lc) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := catSupp C Pc e
  eval := mlSumElim (catBil m) (catPrepML Pc) (catBody C e)

/-- The total Pauli operator of a Pauli branch of the cat-state measurement circuit, pushed through
the controlled gates to the final measurements: the data error `E`, the cat frame `f`, the gate
faults `G` and the measurement faults `M`. -/
noncomputable def catTotal (M G : Pauli (ι ⊕ κ)) (E : Pauli ι) (f : Symp κ F2) :
    Pauli (ι ⊕ κ) :=
  M * G * GenPauli.ofSymp ((glueP (Equiv.refl (ι ⊕ κ)) E (GenPauli.ofSymp f)).toSymp +
    catH C (glueP (Equiv.refl (ι ⊕ κ)) E (GenPauli.ofSymp f)).toSymp)

/-- **The cat-state measurement circuit on a Pauli branch, in Hilbert space**: an amplitude
independent of the data times the data part of the total Pauli operator applied to the projection
of the data onto the eigenvalue of the measured operator given by the shifted record. -/
theorem cat_chain (m : κ → F2) (M G : Pauli (ι ⊕ κ)) (E : Pauli ι) (f : Symp κ F2) :
    ∃ c : ℂ, ∀ χ : (ι → F2) → ℂ,
      measX m *ᵥ (Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ (catU C *ᵥ
        tensor (Equiv.refl (ι ⊕ κ)) (Pauli.toMatrix E *ᵥ χ) (frameState f (catVec κ))))) =
        c • (Pauli.toMatrix (pullP0 Sum.inl (catTotal C M G E f)) *ᵥ
          (catProj C (∑ k, (m + fun k => (catTotal C M G E f).z (Sum.inr k)) k) *ᵥ χ)) := by
  set w := (glueP (Equiv.refl (ι ⊕ κ)) E (GenPauli.ofSymp f)).toSymp
  obtain ⟨c₀, hc₀⟩ := toMatrix_eq_smul_ofSymp (glueP (Equiv.refl (ι ⊕ κ)) E (GenPauli.ofSymp f))
  obtain ⟨c₁, hc₁⟩ := catU_pushes C w
  set T := catTotal C M G E f
  refine ⟨c₀ * c₁ * (Pauli.phaseChar T.phase * sgn (m ⬝ᵥ fun k => T.x (Sum.inr k))) *
    (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ), fun χ => ?_⟩
  have hT : Pauli.toMatrix M * (Pauli.toMatrix G * sympMat (w + catH C w)) = Pauli.toMatrix T := by
    rw [← map_mul, ← map_mul, ← mul_assoc]
    rfl
  have hid := measX_catU_catVec C (m + fun k => T.z (Sum.inr k))
  have e1 : tensor (Equiv.refl (ι ⊕ κ)) (Pauli.toMatrix E *ᵥ χ)
      (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ catVec κ) =
      c₀ • (sympMat w *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ (catVec κ)) := by
    rw [toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ κ)) _ (GenPauli.ofSymp_phase f), hc₀,
      Matrix.smul_mulVec]
  have e2 : catU C *ᵥ (sympMat w *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ (catVec κ)) =
      c₁ • (sympMat (w + catH C w) *ᵥ (catU C *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ (catVec κ))) := by
    rw [Matrix.mulVec_mulVec, hc₁, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have e3 : ∀ Y, Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ (sympMat (w + catH C w) *ᵥ Y)) =
      Pauli.toMatrix T *ᵥ Y := by
    intro Y
    rw [Matrix.mulVec_mulVec (M := Pauli.toMatrix G), Matrix.mulVec_mulVec, hT]
  have e4 : measX (m + fun k => T.z (Sum.inr k)) *ᵥ
      (catU C *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ (catVec κ)) =
      (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ) •
        (catProj C (∑ k, (m + fun k => T.z (Sum.inr k)) k) *ᵥ χ) := by
    rw [← embed2_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hid, Matrix.smul_mulVec]
  rw [frameState, e1, Matrix.mulVec_smul, e2]
  simp only [Matrix.mulVec_smul]
  rw [e3, measX_mulVec_toMatrix, e4]
  simp only [Matrix.mulVec_smul, smul_smul]
  congr 1
  ring

omit [Fintype Qc] [DecidableEq Qc] in
theorem catH_inl_inl (v : Symp (ι ⊕ κ) F2) (i : ι) :
    catH C v (Sum.inl (Sum.inl i)) =
      ∑ k ∈ Finset.univ.filter (fun k => C.pos k = i),
        v (Sum.inl (Sum.inr k)) * Symp.x C.ctrl k := by
  rw [catH_apply, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ctlVec, tgtVec, Symp.mk_inl, Pi.zero_apply,
    mul_zero, zero_add, Pi.single_apply, Sum.inl.injEq]
  split_ifs with h1 h2 h2 <;> first | rfl | simp_all

omit [Fintype Qc] [DecidableEq Qc] in
theorem catH_inr_inl (v : Symp (ι ⊕ κ) F2) (i : ι) :
    catH C v (Sum.inr (Sum.inl i)) =
      ∑ k ∈ Finset.univ.filter (fun k => C.pos k = i),
        v (Sum.inl (Sum.inr k)) * Symp.z C.ctrl k := by
  rw [catH_apply, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ctlVec, tgtVec, Symp.mk_inr,
    Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add, Sum.inl.injEq]
  split_ifs with h1 h2 h2 <;> first | rfl | simp_all

omit [Fintype Qc] [DecidableEq Qc] in
theorem catH_inr_inr (v : Symp (ι ⊕ κ) F2) (k : κ) :
    catH C v (Sum.inr (Sum.inr k)) = Symp.form v (tgtVec C k) := by
  rw [catH_apply, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [ctlVec, tgtVec]
  · intro j _ hj
    simp [ctlVec, tgtVec, hj.symm]
  · simp

omit [DecidableEq κ] [Fintype Qc] [DecidableEq Qc] in
/-- A function on the data vanishing off the controlled qubits is recovered by transporting its
values at the controlled qubits. -/
theorem sum_filter_pos {w : ι → F2} (hw : ∀ i, (∀ k, C.pos k ≠ i) → w i = 0) (i : ι) :
    ∑ k ∈ Finset.univ.filter (fun k => C.pos k = i), w (C.pos k) = w i := by
  by_cases h : ∃ k, C.pos k = i
  · obtain ⟨k₀, rfl⟩ := h
    rw [Finset.sum_eq_single k₀]
    · intro k hk hne
      exact absurd (C.pos_injective (Finset.mem_filter.1 hk).2) hne
    · simp
  · push Not at h
    rw [hw i h, Finset.sum_eq_zero]
    intro k hk
    exact absurd (Finset.mem_filter.1 hk).2 (h k)

omit [Fintype Qc] [DecidableEq Qc] in
/-- **The data frame of a Pauli branch of the cat-state measurement is the frame `dataOut` of the
frame model**: the input error, the `X` errors of the cat copied through the controlled gates and
the data part of the gate faults. -/
theorem pullP0_catTotal (M G : Pauli (ι ⊕ κ)) (E : Pauli ι) (f : Symp κ F2) (fl : κ → F2)
    (hM : ∀ i, M.x (Sum.inl i) = 0 ∧ M.z (Sum.inl i) = 0)
    (hG : ∀ i, (∀ k, C.pos k ≠ i) → G.x (Sum.inl i) = 0 ∧ G.z (Sum.inl i) = 0) :
    pullP0 Sum.inl (catTotal C M G E f) = GenPauli.ofSymp (C.dataOut E.toSymp f
      ⟨siteSymp Sum.inr G, siteSymp (fun k => Sum.inl (C.pos k)) G, fl⟩) := by
  ext i
  · have hsum : ∑ k ∈ Finset.univ.filter (fun k => C.pos k = i),
        Symp.x (siteSymp (fun k => Sum.inl (C.pos k)) G) k = G.x (Sum.inl i) :=
      sum_filter_pos C (w := fun i => G.x (Sum.inl i)) (fun i h => (hG i h).1) i
    rw [pullP0_x, Function.comp_apply, GenPauli.ofSymp_x, CatCircuit.dataOut, map_add, map_add,
      Pi.add_apply, Pi.add_apply, x_push, x_push]
    dsimp only
    rw [hsum]
    simp only [catTotal, GenPauli.mul_x, Pi.add_apply, GenPauli.ofSymp_x, map_add, Symp.x_apply,
      catH_inl_inl, (hM i).1, zero_add, mask, Symp.x_mk, Pi.mul_apply,
      GenPauli.toSymp, glueP, Equiv.refl_symm, Equiv.refl_apply, Symp.mk_inl, Sum.elim_inl,
      Sum.elim_inr]
    ring
  · have hsum : ∑ k ∈ Finset.univ.filter (fun k => C.pos k = i),
        Symp.z (siteSymp (fun k => Sum.inl (C.pos k)) G) k = G.z (Sum.inl i) :=
      sum_filter_pos C (w := fun i => G.z (Sum.inl i)) (fun i h => (hG i h).2) i
    rw [pullP0_z, Function.comp_apply, GenPauli.ofSymp_z, CatCircuit.dataOut, map_add, map_add,
      Pi.add_apply, Pi.add_apply, z_push, z_push]
    dsimp only
    rw [hsum]
    simp only [catTotal, GenPauli.mul_z, Pi.add_apply, GenPauli.ofSymp_z, map_add, Symp.z_apply,
      Symp.x_apply, catH_inr_inl, (hM i).2, zero_add, mask, Symp.z_mk, Pi.mul_apply,
      GenPauli.toSymp, glueP, Equiv.refl_symm, Equiv.refl_apply, Symp.mk_inl, Symp.mk_inr,
      Sum.elim_inl, Sum.elim_inr, GenPauli.ofSymp_x]
    ring
  · rfl

omit [Fintype Qc] [DecidableEq Qc] in
/-- **The parity of the shifted record of a Pauli branch** is the reported parity plus the bit flip
`CatCircuit.bit` of the frame model. -/
theorem sum_catTotal_record (m : κ → F2) (M G : Pauli (ι ⊕ κ)) (E : Pauli ι) (f : Symp κ F2) :
    ∑ k, (m + fun k => (catTotal C M G E f).z (Sum.inr k)) k =
      ∑ k, m k + C.bit E.toSymp f ⟨siteSymp Sum.inr G, siteSymp (fun k => Sum.inl (C.pos k)) G,
        fun k => M.z (Sum.inr k)⟩ := by
  rw [CatCircuit.bit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, catTotal, GenPauli.mul_z, GenPauli.ofSymp_z, map_add, Symp.z_apply,
    catH_inr_inr, form_tgtVec, CatCircuit.catZ]
  simp only [GenPauli.toSymp, glueP, Equiv.refl_symm, Equiv.refl_apply, Symp.mk_inl, Symp.mk_inr,
    Sum.elim_inl, Sum.elim_inr, GenPauli.ofSymp_x, GenPauli.ofSymp_z, siteSymp, Symp.x_apply,
    Symp.z_apply]
  ring

omit [Fintype κ] [DecidableEq κ] [Fintype Qc] [DecidableEq Qc] in
theorem card_catLoc (Φ : Finset (CatLoc κ Lc)) :
    Φ.card = Φ.toLeft.card + Φ.toRight.toLeft.card + Φ.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toRight.card_toLeft_add_card_toRight
  omega

/-- **The Pauli branches of the cat-state measurement circuit realize the frame measurement step
`C.gadget Gc`** (Gottesman, eqs. (12.7)–(12.8), Lemma 12.2, Claim 12.4 in the frame model). Let the
Pauli branches of the cat preparation circuit `Pc` realize a frame preparation gadget `Gc` of the
cat state. For every record `m`, every Pauli branch of the cat-state measurement circuit on a
fault path `Φ` realizes `C.gadget Gc` with `#Φ` faults, for the projectors of the ideal measurement
of the measured operator and the reported parity `∑ m`. -/
theorem catMeasCircuit_realizesStep {Φc : Type*} {Gc : PrepGadget κ Φc}
    {Pc : LocGadget Qc Lc ((κ → F2) → ℂ)} {e : κ → Qc} (he : Function.Injective e)
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli Qc), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (catVec κ) (Pc.pauliBranch Pf))
    (m : κ → F2) {Φ : Finset (CatLoc κ Lc)} {Pf : CatLoc κ Lc → Pauli (ι ⊕ Qc)}
    (hPf : (catMeasCircuit C Pc e m).IsPauliFault Φ Pf) :
    RealizesStep (C.gadget Gc) (catProj C) Φ.card (∑ k, m k)
      ((catMeasCircuit C Pc e m).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  have hinr : Function.Injective (Sum.inr : Qc → ι ⊕ Qc) := Sum.inr_injective
  have hemb : Function.Injective (Sum.map id e : ι ⊕ κ → ι ⊕ Qc) :=
    Function.Injective.sumMap Function.injective_id he
  -- the cat preparation
  have hprep : ∀ l, restrictLin (Sum.inr : Qc → ι ⊕ Qc) (Pauli.toMatrix (Pf (Sum.inl l))) =
      Pauli.toMatrix (pullP Sum.inr (Pf (Sum.inl l))) := by
    intro l
    by_cases hl : Sum.inl l ∈ Φ
    · exact restrictLin_toMatrix_of_subset hinr (hPf1 _ hl)
    · rw [hPf2 _ hl]
      exact restrictLin_toMatrix_of_subset hinr (T := ∅)
        (fun q hq => by simp [GenPauli.mem_support] at hq)
  have hPF : Pc.IsPauliFault Φ.toLeft (fun l => pullP Sum.inr (Pf (Sum.inl l))) :=
    ⟨fun l hl => support_pullP_subset hinr (hPf1 _ (by simpa using hl)),
      fun l hl => by
        change pullP Sum.inr (Pf (Sum.inl l)) = 1
        rw [hPf2 _ (by simpa using hl)]
        rfl⟩
  obtain ⟨φc, hφc, cγ, hγ⟩ := hPc _ _ hPF
  have hγ' : catPrepML (ι := ι) Pc (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
      cγ • frameState (Gc.out φc) (catVec κ) := by
    rw [← hγ]
    change Pc.eval _ = Pc.eval _
    congr 1
    funext l
    exact hprep l
  -- the controlled gates and the measurements, read on the data and the cat qubits
  set P' : κ ⊕ κ → Pauli (ι ⊕ κ) := fun l => pullP (Sum.map id e) (Pf (Sum.inr l))
  have himg1 : ∀ k : κ, (({Sum.inl (C.pos k), Sum.inr k} : Finset (ι ⊕ κ)).image
      (Sum.map id e)) = {Sum.inl (C.pos k), Sum.inr (e k)} := by
    intro k
    simp [Finset.image_insert]
  have himg2 : ∀ k : κ, (({Sum.inr k} : Finset (ι ⊕ κ)).image (Sum.map id e)) =
      {Sum.inr (e k)} := by
    intro k
    simp
  have hsupp : ∀ l, ∃ T : Finset (ι ⊕ κ), (Pf (Sum.inr l)).support ⊆ T.image (Sum.map id e) ∧
      (Sum.inr l ∈ Φ → T = match l with
        | Sum.inl k => {Sum.inl (C.pos k), Sum.inr k}
        | Sum.inr k => {Sum.inr k}) := by
    intro l
    by_cases hl : Sum.inr l ∈ Φ
    · rcases l with k | k
      · exact ⟨_, by rw [himg1]; exact hPf1 _ hl, fun _ => rfl⟩
      · exact ⟨_, by rw [himg2]; exact hPf1 _ hl, fun _ => rfl⟩
    · exact ⟨∅, by rw [hPf2 _ hl]; exact fun q hq => by simp [GenPauli.mem_support] at hq,
        fun h => absurd h hl⟩
  have hbodyR : ∀ l, restrictLin (Sum.map id e) (Pauli.toMatrix (Pf (Sum.inr l))) =
      Pauli.toMatrix (P' l) := by
    intro l
    obtain ⟨T, hT, -⟩ := hsupp l
    exact restrictLin_toMatrix_of_subset hemb hT
  set G := lprod fun k => P' (Sum.inl k)
  set M := lprod fun k => P' (Sum.inr k)
  have hG1 : ∀ k ∈ Φ.toRight.toLeft, (P' (Sum.inl k)).support ⊆ {Sum.inl (C.pos k), Sum.inr k} :=
    fun k hk => by
      obtain ⟨T, hT, hT'⟩ := hsupp (Sum.inl k)
      have := support_pullP_subset hemb hT
      rwa [hT' (by simpa using hk)] at this
  have hG2 : ∀ k ∉ Φ.toRight.toLeft, P' (Sum.inl k) = 1 := fun k hk => by
    change pullP _ (Pf _) = 1
    rw [hPf2 _ (by simpa using hk)]
    rfl
  have hM1 : ∀ k ∈ Φ.toRight.toRight, (P' (Sum.inr k)).support ⊆ {Sum.inr k} :=
    fun k hk => by
      obtain ⟨T, hT, hT'⟩ := hsupp (Sum.inr k)
      have := support_pullP_subset hemb hT
      rwa [hT' (by simpa using hk)] at this
  have hM2 : ∀ k ∉ Φ.toRight.toRight, P' (Sum.inr k) = 1 := fun k hk => by
    change pullP _ (Pf _) = 1
    rw [hPf2 _ (by simpa using hk)]
    rfl
  have hMd : ∀ i, M.x (Sum.inl i) = 0 ∧ M.z (Sum.inl i) = 0 := fun i =>
    lprod_eq_zero_of hM1 hM2 (by intro l _ h; simp at h)
  have hGd : ∀ i, (∀ k, C.pos k ≠ i) → G.x (Sum.inl i) = 0 ∧ G.z (Sum.inl i) = 0 :=
    fun i hi => lprod_eq_zero_of hG1 hG2 (by
      intro l _ h
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
        Sum.inl.injEq] at h
      exact hi l h.symm)
  -- the frame branch and its number of faults
  set cf : CatFaults κ := ⟨siteSymp Sum.inr G, siteSymp (fun k => Sum.inl (C.pos k)) G,
    fun k => M.z (Sum.inr k)⟩
  have hcount : (C.gadget Gc).faults (φc, cf) ≤ Φ.card := by
    have c1 : (Symp.support (siteSymp Sum.inr G) ∪
        Symp.support (siteSymp (fun k => Sum.inl (C.pos k)) G)).card ≤ Φ.toRight.toLeft.card :=
      Finset.card_le_card (Finset.union_subset
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro k q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp_all))
        (support_siteSymp_lprod_subset hG1 hG2 (by
          intro k q hq j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · simp only [Sum.inl.injEq] at hj
            exact C.pos_injective hj.symm
          · simp at hj)))
    have c2 : hammingNorm (fun k => M.z (Sum.inr k)) ≤ Φ.toRight.toRight.card :=
      (Symp.hammingNorm_z_le_weight (siteSymp Sum.inr M)).trans (Finset.card_le_card
        (support_siteSymp_lprod_subset hM1 hM2 (by
          intro k q hq j hj
          rw [Finset.mem_singleton] at hq
          subst hq
          simpa using hj.symm)))
    have hc := card_catLoc Φ
    change Gc.faults φc + ((Symp.support (siteSymp Sum.inr G) ∪
      Symp.support (siteSymp (fun k => Sum.inl (C.pos k)) G)).card +
        hammingNorm (fun k => M.z (Sum.inr k))) ≤ Φ.card
    omega
  -- the value of the branch
  have hbody : catBody C e (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
      Pauli.toMatrix M * 1 * (Pauli.toMatrix G * catU C) := by
    simp only [catBody, MultilinearMap.compLinearMap_apply, hbodyR, mlSumElim_apply, seqBilQ,
      LinearMap.flip_apply, LinearMap.mul_apply', layerQ_pauli]
    rfl
  intro E
  obtain ⟨c, hc⟩ := cat_chain C m M G E (Gc.out φc)
  refine ⟨(φc, cf), hcount, cγ * c, fun χ => ?_⟩
  have hval : (catMeasCircuit C Pc e m).pauliBranch Pf =
      measX m * (Pauli.toMatrix M * 1 * (Pauli.toMatrix G * catU C)) *
        embed2 (cγ • frameState (Gc.out φc) (catVec κ)) := by
    rw [← hbody, ← hγ']
    rfl
  rw [hval, map_smul, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    embed2_mulVec, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hc, smul_smul, pullP0_catTotal C M G E (Gc.out φc) _ hMd hGd,
    sum_catTotal_record]
  rfl

end Circuit

/-! ### Lemma 12.2 in Hilbert space: decoherence in the eigenbasis of the measured operator -/

section Decoherence

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **Decoherence correctness** (Gottesman, eqs. (12.10) and (12.13), as a Kraus-level condition):
after the ideal decoder, every syndrome branch of `op` on the `r`-filtered inputs is a
combination of the Kraus operators `Pbar b · decodeKraus s_in` of the ideal decoder followed by
the ideal decoherence `{Pbar 0, Pbar 1}` in the eigenbasis of the measured logical operator. -/
def DecoheresCorrect {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (r : ℕ) (Pbar : F2 → Matrix (lam → F2) (lam → F2) ℂ) (op : Matrix (ι → F2) (ι → F2) ℂ) :
    Prop :=
  ∃ A : F2 → Matrix (κ → F2) (κ → F2) ℂ, ∀ s_out : κ → F2,
    F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix =
      ∑ b : F2, ∑ s_in : κ → F2, A b s_out s_in • (Pbar b * F.decodeKraus z s_in)

/-- The operators that are decoherence-correct, a subspace. -/
def decoherenceSpace {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (r : ℕ) (Pbar : F2 → Matrix (lam → F2) (lam → F2) ℂ) :
    Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) where
  carrier := {op | DecoheresCorrect F z r Pbar op}
  add_mem' {a b} ha hb := by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun s_out => ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s_in _ => ?_
    rw [Pi.add_apply, Matrix.add_apply, add_smul]
  zero_mem' := ⟨0, fun s_out => by simp⟩
  smul_mem' c a ha := by
    obtain ⟨A, hA⟩ := ha
    refine ⟨c • A, fun s_out => ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s_in _ => ?_
    rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul]

/-- **Decoherence correctness from the blocks.** For a correction table of least weight, `op` is
decoherence-correct on `S.errorSpace r` as soon as on every block `dec t · codeword` with
`wt (dec t) ≤ r` every syndrome branch of the ideal decoder after `op` is a multiple of one
`Pbar (b t)`. -/
theorem decoheresCorrect_of_blocks {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {r : ℕ}
    {Pbar : F2 → Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (b : (κ → F2) → F2) (β : (κ → F2) → (κ → F2) → ℂ)
    (h : ∀ t : κ → F2, (F.dec t).weight ≤ r → ∀ s_out : κ → F2,
      F.decodeKraus z s_out * op * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) =
        β s_out t • Pbar (b t)) :
    DecoheresCorrect F z r Pbar op := by
  refine ⟨fun b' s_out s_in => if (F.dec s_in).weight ≤ r ∧ b s_in = b' then β s_out s_in else 0,
    fun s_out => Gadget.eq_of_forall_mul_dec_mul_encoder F z fun t => ?_⟩
  rw [Matrix.mul_assoc, Gadget.projMatrix_mul_dec_mul_encoder F z hMin, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.sum_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Gadget.decodeKraus_mul_dec_mul_encoder]
  have hin : ∀ b' : F2, ∑ s_in : κ → F2, (if (F.dec s_in).weight ≤ r ∧ b s_in = b' then
      β s_out s_in else 0) • (Pbar b' * if s_in = t then 1 else 0) =
      (if (F.dec t).weight ≤ r ∧ b t = b' then β s_out t else 0) • Pbar b' := by
    intro b'
    rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (fun h => absurd (mem_univ t) h)]
    simp
  simp only [hin]
  split_ifs with ht
  · rw [← Matrix.mul_assoc (F.decodeKraus z s_out), h t ht s_out, one_smul]
    rw [Finset.sum_eq_single (b t)]
    · simp [ht]
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  · simp [ht]

end Decoherence

/-! ### The cat-state measurement in Hilbert space: eqs. (12.7), (12.8) and Lemma 12.2 -/

section CatHilbert

variable {ι lam κ' κ Qc Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Fintype Qc] [DecidableEq Qc]

/-- The projector of the ideal measurement of a Hermitian Pauli `g` of the normalizer maps codewords
to codewords. -/
theorem pauliProj_mulVec_mem_codeSpace {S : StabCode ι} {g : Pauli ι}
    (hg : g.toSymp ∈ Symp.dual S.hat) (b : F2) {χ : (ι → F2) → ℂ} (hχ : χ ∈ S.codeSpace) :
    pauliProj g b *ᵥ χ ∈ S.codeSpace := by
  rw [StabCode.mem_codeSpace] at hχ ⊢
  intro h hh
  have hcomm : Pauli.toMatrix h * Pauli.toMatrix g = Pauli.toMatrix g * Pauli.toMatrix h :=
    Pauli.toMatrix_mul_eq_iff.2 (Symp.mem_dual.1 hg _ (StabCode.toSymp_mem_hat hh))
  have hc : Pauli.toMatrix h * pauliProj g b = pauliProj g b * Pauli.toMatrix h := by
    rw [pauliProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hχ h hh]

/-- The Pauli operator without phase of the vector of a Hermitian Pauli `g` acts on its
eigenspace of eigenvalue `(-1)^b` as a scalar. -/
theorem exists_sympMat_pauliProj {g : Pauli ι} (hg : g.IsHermitian) (a b : F2) :
    ∃ c : ℂ, sympMat (a • g.toSymp) * pauliProj g b = c • pauliProj g b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · refine ⟨1, ?_⟩
    have h0 : (GenPauli.ofSymp (0 : Symp ι F2) : Pauli ι) = 1 := rfl
    rw [zero_smul, one_smul, sympMat, h0, map_one, Matrix.one_mul]
  · obtain ⟨d, hd⟩ := exists_eq_scalar_mul_of_toSymp_eq (P := GenPauli.ofSymp g.toSymp)
      (P' := g) (by rw [GenPauli.toSymp_ofSymp])
    refine ⟨Complex.I ^ d.val * sgn b, ?_⟩
    rw [one_smul, sympMat, hd, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, toMatrix_mul_pauliProj hg, smul_smul]

/-- **A realization of a measurement step is decoherence-correct** (Lemma 12.2 for one Pauli
branch). Let `G` be a frame measurement step of the logical operator `P = g.toSymp` (`g`
Hermitian, `P ∈ N(S)`) on a code of distance at least `2 t + 1`, and let `K` realize `G` with `s`
faults for the projectors of the ideal measurement of `g`. Then for `r + s ≤ t`, after the ideal
decoder `K` acts on `r`-filtered inputs as the ideal decoder followed by the ideal decoherence in
the eigenbasis of the logical `g`. -/
theorem RealizesStep.decoheresCorrect {Ψ : Type*} [Fintype κ'] [DecidableEq κ'] {S : StabCode ι}
    {G : StepGadget ι Ψ} {g : Pauli ι} {t s r : ℕ} {o : F2} {K : Matrix (ι → F2) (ι → F2) ℂ}
    (F : S.Frame lam κ') (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hg : g.IsHermitian) (hgN : g.toSymp ∈ Symp.dual S.hat)
    (hG : G.IsMeasStep g.toSymp t) (h : RealizesStep G (pauliProj g) s o K) (hrs : r + s ≤ t) :
    DecoheresCorrect F z r (fun b => Gadget.logicalOp F z (pauliProj g b)) K := by
  have hPm : ∀ b, ∀ χ ∈ S.codeSpace, pauliProj g b *ᵥ χ ∈ S.codeSpace :=
    fun b _ hχ => pauliProj_mulVec_mem_codeSpace hgN b hχ
  have key : ∀ t' : κ' → F2, ∃ b : F2, ∀ s_out : κ' → F2, ∃ β : ℂ, (F.dec t').weight ≤ r →
      F.decodeKraus z s_out * K * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
        β • Gadget.logicalOp F z (pauliProj g b) := by
    intro t'
    obtain ⟨ψ, hψ, c, hK⟩ := h (F.dec t')
    refine ⟨o + G.bit (F.dec t').toSymp ψ, fun s_out => ?_⟩
    by_cases ht' : (F.dec t').weight ≤ r
    swap
    · exact ⟨0, fun h' => absurd h' ht'⟩
    set β := o + G.bit (F.dec t').toSymp ψ
    obtain ⟨a, f, hf, hm⟩ := (hG (F.dec t').toSymp ψ (by omega)).decodes
      (decodes_of_weight_le (V := S.hat) ht')
    rw [zero_add] at hm
    have hsplit : G.out (F.dec t').toSymp ψ =
        (f + a • g.toSymp) + (G.out (F.dec t').toSymp ψ + f + a • g.toSymp) := by
      f2_abel
    obtain ⟨c₁, hc₁⟩ := exists_frameState_add_mem_hat hm (f + a • g.toSymp)
    obtain ⟨c₂, hc₂⟩ := exists_toMatrix_ofSymp_add f (a • g.toSymp)
    obtain ⟨c₃, hc₃⟩ := exists_sympMat_pauliProj hg a β
    obtain ⟨c₄, hc₄⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
      (Pauli.toMatrix_mem_siteErrors (P := (GenPauli.ofSymp f : Pauli ι))
        (by rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]; omega)) s_out
    refine ⟨c * c₁ * c₂ * c₃ * c₄, fun _ => matrix_eq_of_forall_mulVec fun v => ?_⟩
    have hχ := encoderMatrix_mulVec_mem_codeSpace F z v
    have e1 : K *ᵥ (Pauli.toMatrix (F.dec t') *ᵥ (F.encoderMatrix z *ᵥ v)) =
        (c * c₁ * c₂ * c₃) • (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ
          (F.encoderMatrix z *ᵥ (Gadget.logicalOp F z (pauliProj g β) *ᵥ v))) := by
      rw [hK, hsplit, hc₁ _ (hPm β _ hχ), frameState, hc₂, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := sympMat (a • g.toSymp)), hc₃,
        Matrix.smul_mulVec, Gadget.mulVec_encoderMatrix_eq F z (hPm β)]
      simp only [Matrix.mulVec_smul, smul_smul]
      congr 1
      ring
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc₄, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, Matrix.smul_mulVec]
  choose b hb using key
  choose β hβ using hb
  exact decoheresCorrect_of_blocks F z hMin b (fun s_out t' => β t' s_out)
    fun t' ht' s_out => hβ t' s_out ht'

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype Qc] [DecidableEq Qc] in
/-- **A realization of a measurement step propagates filters** (eq. (12.7) for one Pauli branch):
it maps the `r`-filter space into the `(r + s)`-filter space when `r + s ≤ t`. -/
theorem RealizesStep.mapsErrorSpace {Ψ : Type*} [Finite κ'] {S : StabCode ι}
    {G : StepGadget ι Ψ} {g : Pauli ι} {t s r : ℕ} {o : F2} {K : Matrix (ι → F2) (ι → F2) ℂ}
    (F : S.Frame lam κ') (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hgN : g.toSymp ∈ Symp.dual S.hat) (hG : G.IsMeasStep g.toSymp t)
    (h : RealizesStep G (pauliProj g) s o K) (hrs : r + s ≤ t) :
    Gadget.MapsErrorSpace S r (r + s) K := by
  classical
  intro ψ hψ
  refine Gadget.forall_mem_errorSpace_of_blocks F z hMin (fun t' ht' v => ?_) hψ
  obtain ⟨ψ', hψ', c, hK⟩ := h (F.dec t')
  have hχ := pauliProj_mulVec_mem_codeSpace (b := o + G.bit (F.dec t').toSymp ψ') hgN
    (encoderMatrix_mulVec_mem_codeSpace F z v)
  obtain ⟨a, hdec⟩ := (hG (F.dec t').toSymp ψ' (by omega)).decodes
    (decodes_of_weight_le (V := S.hat) ht')
  have hP := (hdec.passesFilter S.hat_le_dual ((Symp.dual S.hat).add_mem
    (Symp.dual S.hat).zero_mem ((Symp.dual S.hat).smul_mem a hgN))).mono
    (by omega : r + G.faults ψ' ≤ r + s)
  rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp ψ')] at hP
  rw [hK]
  exact Submodule.smul_mem _ c (passesFilter_toMatrix_mulVec_mem_errorSpace hP hχ)

/-- **Equation (12.8) in Hilbert space for the cat-state measurement circuit.** With the ideal
cat preparation and no faults (every fault operator the identity), the Kraus operator for the
record `m` is a nonzero multiple of the projector of the ideal measurement of the measured
operator `P` onto the parity `∑ m` of the record: the fault-free gadget is the ideal measurement
of `P`, and the reported bit is its outcome. -/
theorem catMeasCircuit_ideal_eval (C : CatCircuit ι κ) (m : κ → F2) :
    (catMeasCircuit C (idealPrep (catVec κ)) id m).eval (fun _ => 1) =
      (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ) • catProj C (∑ k, m k) := by
  change measX m * (seqBilQ (layerQ (L := κ) (catU C) fun _ =>
      restrictLin (Sum.map id id) (1 : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ))
      (layerQ (L := κ) 1 fun _ =>
        restrictLin (Sum.map id id) (1 : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ))) *
      embed2 ((idealPrep (catVec κ)).eval fun _ =>
        restrictLin (Sum.inr : κ → ι ⊕ κ) (1 : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ)) = _
  rw [restrictLin_one (Function.Injective.sumMap Function.injective_id Function.injective_id),
    restrictLin_one Sum.inr_injective]
  have hprep : (idealPrep (catVec κ)).eval (fun _ => (1 : Matrix (κ → F2) (κ → F2) ℂ)) =
      catVec κ := by
    change applyLin (catVec κ) (prodML κ _ fun _ => 1) = _
    rw [prodML_one]
    exact Matrix.one_mulVec _
  rw [hprep, seqBilQ, LinearMap.flip_apply, LinearMap.mul_apply', layerQ, layerQ,
    LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, prodML_one]
  simp only [LinearMap.mulRight_apply, Matrix.one_mul]
  exact measX_catU_catVec C m

end CatHilbert

/-! ### Theorem 12.1 in Hilbert space: repeated measurement with interspersed EC -/

section Majority

/-- The majority only depends on the bits it counts. -/
theorem majority_congr {n : ℕ} {x y : ℕ → F2} (h : ∀ i < n, x i = y i) :
    majority n x = majority n y := by
  unfold majority
  rw [Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]]

/-- **The majority of `2 t + 1` bits commutes with a common flip.** -/
theorem majority_add_const (t : ℕ) (b : F2) (x : ℕ → F2) :
    majority (2 * t + 1) (fun i => b + x i) = b + majority (2 * t + 1) x := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · have htot := Finset.card_filter_add_card_filter_not (s := range (2 * t + 1))
      (fun i => x i = 1)
    rw [card_range] at htot
    have hfl : ((range (2 * t + 1)).filter fun i => 1 + x i = 1) =
        (range (2 * t + 1)).filter fun i => ¬ x i = 1 := by
      refine Finset.filter_congr fun i _ => ?_
      rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h]
    unfold majority
    rw [hfl]
    split_ifs with h1 h2 h2 <;> first | omega | rfl

end Majority

section Repeated

variable {ι Ψ Φ : Type*} [Fintype ι] [DecidableEq ι]

/-- **The repeated measurement as a Kraus operator**: the measurement branches `A i` and the EC
branches `B j` composed as `A n B (n-1) A (n-1) ⋯ B 0 A 0`. -/
def repProd {n : Type*} [Fintype n] [DecidableEq n] (A B : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => A 0
  | k + 1 => A (k + 1) * B k * repProd A B k

theorem repProd_congr {n : Type*} [Fintype n] [DecidableEq n] {A A' B B' : ℕ → Matrix n n ℂ}
    (N : ℕ) (hA : ∀ i ≤ N, A i = A' i) (hB : ∀ j < N, B j = B' j) :
    repProd A B N = repProd A' B' N := by
  induction N with
  | zero => exact hA 0 le_rfl
  | succ N ih =>
    change A (N + 1) * B N * repProd A B N = A' (N + 1) * B' N * repProd A' B' N
    rw [hA _ le_rfl, hB _ (Nat.lt_succ_self N),
      ih (fun i hi => hA i (by omega)) (fun j hj => hB j (by omega))]

/-- **Corollary 10.2 for the repeated measurement**: if every factor lies in the span of a set of
branches, the product lies in the span of the products of branches. -/
theorem repProd_mem_span {n : Type*} [Fintype n] [DecidableEq n]
    (SA SB : ℕ → Set (Matrix n n ℂ)) {A B : ℕ → Matrix n n ℂ}
    (hA : ∀ i, A i ∈ Submodule.span ℂ (SA i)) (hB : ∀ j, B j ∈ Submodule.span ℂ (SB j))
    (N : ℕ) : repProd A B N ∈ Submodule.span ℂ {M | ∃ A' B' : ℕ → Matrix n n ℂ,
      (∀ i ≤ N, A' i ∈ SA i) ∧ (∀ j < N, B' j ∈ SB j) ∧ M = repProd A' B' N} := by
  induction N with
  | zero =>
    refine Submodule.span_mono (fun M hM => ?_) (hA 0)
    refine ⟨fun _ => M, fun _ => M, fun i hi => ?_, fun j hj => absurd hj (Nat.not_lt_zero j),
      rfl⟩
    rw [Nat.le_zero.1 hi]
    exact hM
  | succ N ih =>
    change A (N + 1) * B N * repProd A B N ∈ _
    have h1 := Submodule.mul_mem_mul (Submodule.mul_mem_mul (hA (N + 1)) (hB N)) ih
    rw [Submodule.span_mul_span, Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, _, ⟨A', B', hA', hB', rfl⟩, rfl⟩
    refine ⟨Function.update A' (N + 1) x, Function.update B' N y, fun i hi => ?_,
      fun j hj => ?_, ?_⟩
    · rcases Nat.lt_or_ge i (N + 1) with h | h
      · rw [Function.update_of_ne (by omega)]
        exact hA' i (by omega)
      · rw [show i = N + 1 by omega, Function.update_self]
        exact hx
    · rcases Nat.lt_or_ge j N with h | h
      · rw [Function.update_of_ne (by omega)]
        exact hB' j h
      · rw [show j = N by omega, Function.update_self]
        exact hy
    · change x * y * repProd A' B' N = Function.update A' (N + 1) x (N + 1) *
        Function.update B' N y N * repProd (Function.update A' (N + 1) x)
          (Function.update B' N y) N
      rw [Function.update_self, Function.update_self,
        repProd_congr (A := Function.update A' (N + 1) x) (A' := A')
          (B := Function.update B' N y) (B' := B') N
          (fun i hi => Function.update_of_ne (by omega) _ _)
          (fun j hj => Function.update_of_ne (by omega) _ _)]

/-- **The repeated measurement with the outcome of the ideal measurement as randomness**: the
frame gadget `repeatedMeas` of Theorem 12.1 records its outcome relative to the ideal outcome;
here the ideal outcome `b` is a parameter and the outcome is `b` flipped by the frame outcome. -/
def repeatedMeasB (G : StepGadget ι Ψ) (E : ECGadget ι Φ) (t : ℕ) :
    MeasGadget ι F2 ((ℕ → Ψ) × (ℕ → Φ)) F2 where
  outcome b e br := b + (repeatedMeas G E t).outcome () e br
  faults := (repeatedMeas G E t).faults

omit [DecidableEq ι] in
/-- **Theorem 12.1 (frame model) with the ideal outcome as randomness.** -/
theorem repeatedMeasB_isMCP {V : Submodule F2 (Symp ι F2)} (hV : V ≤ Symp.dual V) {t : ℕ}
    (hd : DistGE V (2 * t + 1)) {P : Symp ι F2} (hP : P ∈ Symp.dual V) {G : StepGadget ι Ψ}
    {E : ECGadget ι Φ} (hG : G.IsMeasStep P t) (hE : E.IsFTEC V t) :
    (repeatedMeasB G E t).IsMCP V t (fun b l => b + Symp.form l P) := by
  intro b r e l φ hl hdec hrs
  change b + (repeatedMeas G E t).outcome () e φ = _
  rw [repeatedMeas_isMCP hV hd hP hG hE () r e l φ hl hdec hrs]

omit [DecidableEq ι] in
theorem repTraj_congr {G : StepGadget ι Ψ} {E : ECGadget ι Φ} {e : Symp ι F2}
    {ψ ψ' : ℕ → Ψ} {φ φ' : ℕ → Φ} (n : ℕ) (hψ : ∀ i < n, ψ i = ψ' i) (hφ : ∀ i < n, φ i = φ' i) :
    repTraj G E e ψ φ n = repTraj G E e ψ' φ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change E.out (G.out (repTraj G E e ψ φ n) (ψ n)) (φ n) =
      E.out (G.out (repTraj G E e ψ' φ' n) (ψ' n)) (φ' n)
    rw [ih (fun i hi => hψ i (by omega)) (fun i hi => hφ i (by omega)), hψ n (by omega),
      hφ n (by omega)]

/-- The projectors of the ideal measurement of a Hermitian Pauli onto two outcomes. -/
theorem pauliProj_mul_pauliProj {g : Pauli ι} (hg : g.IsHermitian) (b b' : F2) :
    pauliProj g b' * pauliProj g b = if b' = b then pauliProj g b else 0 := by
  conv_lhs => rw [pauliProj]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, toMatrix_mul_pauliProj hg,
    smul_smul, ← sgn_add]
  split_ifs with h
  · subst h
    rw [f2_add_self, sgn_zero, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · have h1 : b' + b = 1 := by
      rcases F2.eq_zero_or_eq_one b' with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> first | rfl | exact absurd rfl h
    rw [h1, sgn_one, neg_one_smul, add_neg_cancel, smul_zero]

/-- **The repeated measurement on a Pauli branch** (the induction of the proof of Theorem 12.1,
eqs. (12.17)–(12.26)). Let the measurement branches `A i` realize the measurement step `G` of the
Hermitian logical Pauli `g` with `sA i` faults and reported bits `oA i`, and the EC branches `B j`
realize the EC gadget `E` with `sB j` faults. On a Pauli error `Ep` of a codeword `χ`, the product
of the first `n + 1` measurements is a sum over the eigenvalues `b` of `g` of the frame state of
the frame trajectory applied to the projection of `χ` onto `b`; a branch `b` survives only if every
reported bit is `b` flipped by the frame bit of its round. -/
theorem repProd_eq_sum {S : StabCode ι} [Nonempty Φ] {G : StepGadget ι Ψ} {E : ECGadget ι Φ}
    {g : Pauli ι} (hg : g.IsHermitian) (hgN : g.toSymp ∈ Symp.dual S.hat)
    {A B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2} (n : ℕ)
    (hA : ∀ i ≤ n, RealizesStep G (pauliProj g) (sA i) (oA i) (A i))
    (hB : ∀ j < n, RealizesEC S E (sB j) (B j)) (Ep : Pauli ι) :
    ∃ (ψ : ℕ → Ψ) (φ : ℕ → Φ), (∀ i ≤ n, G.faults (ψ i) ≤ sA i) ∧
      (∀ j < n, E.faults (φ j) ≤ sB j) ∧ ∃ c : F2 → ℂ,
        (∀ b, c b ≠ 0 → ∀ i ≤ n, oA i = b + G.bit (repTraj G E Ep.toSymp ψ φ i) (ψ i)) ∧
        ∀ χ ∈ S.codeSpace, repProd A B n *ᵥ (Pauli.toMatrix Ep *ᵥ χ) =
          ∑ b, c b • frameState (G.out (repTraj G E Ep.toSymp ψ φ n) (ψ n))
            (pauliProj g b *ᵥ χ) := by
  induction n with
  | zero =>
    obtain ⟨ψ0, hψ0, c0, hc0⟩ := hA 0 le_rfl Ep
    refine ⟨fun _ => ψ0, fun _ => Classical.arbitrary Φ, fun i hi => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero j),
      fun b => if b = oA 0 + G.bit Ep.toSymp ψ0 then c0 else 0, fun b hb i hi => ?_,
      fun χ _ => ?_⟩
    · rw [Nat.le_zero.1 hi]
      exact hψ0
    · rw [Nat.le_zero.1 hi]
      have hb' : b = oA 0 + G.bit Ep.toSymp ψ0 := by
        by_contra h
        exact hb (ite_eq_right_of_eq_false _ _ (eq_false h))
      change oA 0 = b + G.bit Ep.toSymp ψ0
      rw [hb', add_assoc, f2_add_self, add_zero]
    · change A 0 *ᵥ _ = _
      rw [hc0 χ]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
  | succ n ih =>
    obtain ⟨ψ, φ, hψ, hφ, c, hc, hval⟩ := ih (fun i hi => hA i (by omega))
      (fun j hj => hB j (by omega))
    set T := repTraj G E Ep.toSymp ψ φ
    set f := G.out (T n) (ψ n)
    obtain ⟨φn, hφn, c₁, hc₁⟩ := hB n (Nat.lt_succ_self n) (GenPauli.ofSymp f)
    rw [GenPauli.toSymp_ofSymp] at hc₁
    set T' := E.out f φn
    obtain ⟨ψn, hψn, c₂, hc₂⟩ := hA (n + 1) le_rfl (GenPauli.ofSymp T')
    rw [GenPauli.toSymp_ofSymp] at hc₂
    set ψ' := Function.update ψ (n + 1) ψn
    set φ' := Function.update φ n φn
    have hT : ∀ i ≤ n, repTraj G E Ep.toSymp ψ' φ' i = T i := fun i hi =>
      repTraj_congr i (fun j hj => Function.update_of_ne (by omega) _ _)
        (fun j hj => Function.update_of_ne (by omega) _ _)
    have hψ'0 : ψ' n = ψ n := Function.update_of_ne (by omega) _ _
    have hφ'0 : φ' n = φn := Function.update_self _ _ _
    have hT' : repTraj G E Ep.toSymp ψ' φ' (n + 1) = T' := by
      change E.out (G.out (repTraj G E Ep.toSymp ψ' φ' n) (ψ' n)) (φ' n) = T'
      rw [hT n le_rfl, hψ'0, hφ'0]
    have hψ'n : ψ' (n + 1) = ψn := Function.update_self _ _ _
    set β := oA (n + 1) + G.bit T' ψn
    refine ⟨ψ', φ', fun i hi => ?_, fun j hj => ?_,
      fun b => c b * c₁ * c₂ * (if β = b then 1 else 0), fun b hb i hi => ?_, fun χ hχ => ?_⟩
    · rcases Nat.lt_or_ge i (n + 1) with h | h
      · rw [show ψ' i = ψ i from Function.update_of_ne (by omega) _ _]
        exact hψ i (by omega)
      · rw [show i = n + 1 by omega, hψ'n]
        exact hψn
    · rcases Nat.lt_or_ge j n with h | h
      · rw [show φ' j = φ j from Function.update_of_ne (by omega) _ _]
        exact hφ j h
      · rw [show j = n by omega, hφ'0]
        exact hφn
    · have hcb : c b ≠ 0 := fun h0 => hb (by
        change c b * c₁ * c₂ * (if β = b then 1 else 0) = 0
        rw [h0]
        ring)
      have hβ : β = b := by
        by_contra h
        exact hb (by
          change c b * c₁ * c₂ * (if β = b then 1 else 0) = 0
          rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero])
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · rw [hT i (by omega), show ψ' i = ψ i from Function.update_of_ne (by omega) _ _]
        exact hc b hcb i (by omega)
      · rw [show i = n + 1 by omega, hT', hψ'n, ← hβ]
        change oA (n + 1) = oA (n + 1) + G.bit T' ψn + G.bit T' ψn
        rw [add_assoc, f2_add_self, add_zero]
    · rw [show repProd A B (n + 1) = A (n + 1) * B n * repProd A B n from rfl,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hval χ hχ, Matrix.mulVec_sum,
        Matrix.mulVec_sum, hT', hψ'n]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hPχ := pauliProj_mulVec_mem_codeSpace hgN b hχ
      rw [Matrix.mulVec_smul, frameState, hc₁ _ hPχ, Matrix.mulVec_smul, Matrix.mulVec_smul,
        frameState, hc₂, Matrix.mulVec_mulVec, pauliProj_mul_pauliProj hg, smul_smul, smul_smul]
      change _ = (c b * c₁ * c₂ * (if β = b then 1 else 0)) • _
      split_ifs with h
      · rw [mul_one]
      · simp [frameState]

/-- **The Pauli branches of the repeated measurement realize the frame gadget of Theorem 12.1.**
The product of `2 t + 1` measurement branches realizing `G` and `2 t` EC branches realizing `E`
realizes `repeatedMeasB G E t` with the total number of faults, for the projectors of the ideal
measurement of `g` and the majority of the reported bits. -/
theorem repProd_realizesMeas {S : StabCode ι} [Nonempty Φ] {G : StepGadget ι Ψ}
    {E : ECGadget ι Φ} {g : Pauli ι} (hg : g.IsHermitian) (hgN : g.toSymp ∈ Symp.dual S.hat)
    {A B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2} {t : ℕ}
    (hA : ∀ i ≤ 2 * t, RealizesStep G (pauliProj g) (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, RealizesEC S E (sB j) (B j)) :
    RealizesMeas S (repeatedMeasB G E t) (fun b l => b + Symp.form l g.toSymp) (pauliProj g)
      (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)
      (majority (2 * t + 1) oA) (repProd A B (2 * t)) := by
  intro Ep χ hχ hne
  obtain ⟨ψ, φ, hψ, hφ, c, hc, hval⟩ := repProd_eq_sum hg hgN (2 * t) hA hB Ep
  have hex : ∃ b, c b ≠ 0 ∧ pauliProj g b *ᵥ χ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [hval χ hχ]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : c b = 0
    · rw [hb, zero_smul]
    · rw [hcon b hb, frameState, Matrix.mulVec_zero, smul_zero]
  obtain ⟨b, hcb, hPb⟩ := hex
  refine ⟨b, (ψ, φ), ?_, ?_, ?_⟩
  · change (∑ i ∈ range (2 * t + 1), G.faults (ψ i)) + ∑ j ∈ range (2 * t), E.faults (φ j) ≤ _
    exact add_le_add (Finset.sum_le_sum fun i hi => hψ i (by
        have := Finset.mem_range.1 hi
        omega))
      (Finset.sum_le_sum fun j hj => hφ j (Finset.mem_range.1 hj))
  · change b + majority (2 * t + 1) (fun i => G.bit (repTraj G E Ep.toSymp ψ φ i) (ψ i)) = _
    rw [← majority_add_const]
    exact majority_congr fun i hi => (hc b hcb i (by omega)).symm
  · change pauliProj g (b + Symp.form 0 g.toSymp) *ᵥ χ ≠ 0
    rwa [map_zero, LinearMap.zero_apply, add_zero]

end Repeated

/-! ### Theorem 12.1 for the cat-state measurement circuit, in Hilbert space -/

section CatRepeated

variable {ι lam κ' κ Qc Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Fintype Qc] [DecidableEq Qc]

/-- **Theorem 12.1 in Hilbert space, arbitrary faults.** Let `S` be a stabilizer code of distance
at least `2 t + 1`, `C` a cat-state measurement circuit of a logical Pauli `P = C.pauli ∈ N(S)`
whose cat preparation `Pc` realizes a verified cat preparation `Gc` (with `s ≤ t` faults the cat
state is at most `s` errors away from the ideal cat state), and `ec j` EC circuits (on any register)
whose Pauli branches realize a fault-tolerant frame EC gadget `E`. For all records `m i` of the
`2 t + 1` cat measurements, all fault paths `Φ i` of the cat measurements and `Ψ j` of the `2 t`
EC circuits, and all families of fault operators faulty at most on these paths (arbitrary
operators on the qubits of the faulty locations), the Kraus operator of the repeated measurement
`K_{2t} EC_{2t-1} ⋯ EC_0 K_0`, reporting the majority of the parities `∑ m i`, satisfies the
Hilbert MCP with the total number of faulty locations for the ideal measurement of the measured
operator, for every frame of least weight. -/
theorem catRepeatedMeas_hilbert_isMCPH {Q₂ Loc₂ Φe : Type*} [Fintype Q₂] [DecidableEq Q₂]
    [Finite Loc₂] [Finite κ'] [Finite Lc] {S : StabCode ι} {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (C : CatCircuit ι κ) (hP : C.pauli ∈ Symp.dual S.hat)
    {Φc : Type*} {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget Qc Lc ((κ → F2) → ℂ)} {e : κ → Qc} (he : Function.Injective e)
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli Qc), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (catVec κ) (Pc.pauliBranch Pf))
    {E : ECGadget ι Φe} [Nonempty Φe] (hE : E.IsFTEC S.hat t)
    (ec : ℕ → LocGadget Q₂ Loc₂ (Matrix (ι → F2) (ι → F2) ℂ))
    (hec : ∀ (j : ℕ) (Ψ : Finset Loc₂) (Pf : Loc₂ → Pauli Q₂), (ec j).IsPauliFault Ψ Pf →
      RealizesEC S E Ψ.card ((ec j).pauliBranch Pf))
    (F : S.Frame lam κ') (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ℕ → κ → F2) (Φ : ℕ → Finset (CatLoc κ Lc))
    (N : ℕ → CatLoc κ Lc → Matrix (ι ⊕ Qc → F2) (ι ⊕ Qc → F2) ℂ)
    (hN : ∀ i, (catMeasCircuit C Pc e (m i)).IsFaultFamily (Φ i) (N i))
    (Ψ : ℕ → Finset Loc₂) (N' : ℕ → Loc₂ → Matrix (Q₂ → F2) (Q₂ → F2) ℂ)
    (hN' : ∀ j, (ec j).IsFaultFamily (Ψ j) (N' j)) :
    Gadget.IsMCPH F z t (catProj C (majority (2 * t + 1) fun i => ∑ k, m i k))
      (repProd (fun i => (catMeasCircuit C Pc e (m i)).eval (N i))
        (fun j => (ec j).eval (N' j)) (2 * t))
      (∑ i ∈ range (2 * t + 1), (Φ i).card + ∑ j ∈ range (2 * t), (Ψ j).card) := by
  have hgN : (measOp C).toSymp ∈ Symp.dual S.hat := by rw [toSymp_measOp]; exact hP
  set SA : ℕ → Set (Matrix (ι → F2) (ι → F2) ℂ) := fun i =>
    {K | ∃ Pf, (catMeasCircuit C Pc e (m i)).IsPauliFault (Φ i) Pf ∧
      K = (catMeasCircuit C Pc e (m i)).pauliBranch Pf}
  set SB : ℕ → Set (Matrix (ι → F2) (ι → F2) ℂ) := fun j =>
    {K | ∃ Pf, (ec j).IsPauliFault (Ψ j) Pf ∧ K = (ec j).pauliBranch Pf}
  have hA : ∀ i, (catMeasCircuit C Pc e (m i)).eval (N i) ∈ Submodule.span ℂ (SA i) :=
    fun i => (catMeasCircuit C Pc e (m i)).mem_of_forall_pauli
      (fun Pf hPf => Submodule.subset_span (show _ ∈ SA i from ⟨Pf, hPf, rfl⟩)) (hN i)
  have hB : ∀ j, (ec j).eval (N' j) ∈ Submodule.span ℂ (SB j) :=
    fun j => (ec j).mem_of_forall_pauli
      (fun Pf hPf => Submodule.subset_span (show _ ∈ SB j from ⟨Pf, hPf, rfl⟩)) (hN' j)
  rw [← Gadget.mem_mcpSpace]
  refine Submodule.span_le.2 ?_ (repProd_mem_span SA SB hA hB (2 * t))
  rintro _ ⟨A', B', hA', hB', rfl⟩
  rw [SetLike.mem_coe, Gadget.mem_mcpSpace]
  have hAr : ∀ i ≤ 2 * t, RealizesStep (C.gadget Gc) (pauliProj (measOp C)) (Φ i).card
      (∑ k, m i k) (A' i) := by
    intro i hi
    obtain ⟨Pf, hPf, hK⟩ := hA' i hi
    rw [hK]
    exact catMeasCircuit_realizesStep C he hPc (m i) hPf
  have hBr : ∀ j < 2 * t, RealizesEC S E (Ψ j).card (B' j) := by
    intro j hj
    obtain ⟨Pf, hPf, hK⟩ := hB' j hj
    rw [hK]
    exact hec j _ _ hPf
  exact (repProd_realizesMeas (measOp_isHermitian C) hgN hAr hBr).isMCPH F z hMin
    (repeatedMeasB_isMCP S.hat_le_dual (StabCode.distGE_iff_frame.1 hd) hgN
      (by rw [toSymp_measOp]; exact C.gadget_isMeasStep hGc) hE)

/-- **Lemma 12.2 and eq. (12.7) in Hilbert space, arbitrary faults.** For a single cat-state
measurement with a verified cat preparation, every fault path `Φ` and every family of fault
operators faulty at most on `Φ`, if `r + #Φ ≤ t`, the Kraus operator for any record (i) maps the
`r`-filter space into the `(r + #Φ)`-filter space (eq. (12.7)), and (ii) after the ideal decoder
acts on `r`-filtered inputs as the ideal decoder followed by the ideal decoherence in the
eigenbasis of the measured logical operator (eqs. (12.10) and (12.13): discarding the outcome,
the noisy measurement only decoheres the logical state in the eigenbasis of `P`). -/
theorem catMeasCircuit_hilbert [Fintype κ'] [DecidableEq κ'] [Finite Lc] {S : StabCode ι}
    {t r : ℕ} (hd : S.DistGE (2 * t + 1)) (C : CatCircuit ι κ)
    (hP : C.pauli ∈ Symp.dual S.hat) {Φc : Type*} {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget Qc Lc ((κ → F2) → ℂ)} {e : κ → Qc} (he : Function.Injective e)
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli Qc), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (catVec κ) (Pc.pauliBranch Pf))
    (F : S.Frame lam κ') (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : κ → F2) {Φ : Finset (CatLoc κ Lc)}
    {N : CatLoc κ Lc → Matrix (ι ⊕ Qc → F2) (ι ⊕ Qc → F2) ℂ}
    (hN : (catMeasCircuit C Pc e m).IsFaultFamily Φ N) (hrs : r + Φ.card ≤ t) :
    DecoheresCorrect F z r (fun b => Gadget.logicalOp F z (catProj C b))
        ((catMeasCircuit C Pc e m).eval N) ∧
      Gadget.MapsErrorSpace S r (r + Φ.card) ((catMeasCircuit C Pc e m).eval N) := by
  have hgN : (measOp C).toSymp ∈ Symp.dual S.hat := by rw [toSymp_measOp]; exact hP
  have hG : (C.gadget Gc).IsMeasStep (measOp C).toSymp t := by
    rw [toSymp_measOp]; exact C.gadget_isMeasStep hGc
  refine ⟨(catMeasCircuit C Pc e m).mem_of_forall_pauli
      (P := decoherenceSpace F z r (fun b => Gadget.logicalOp F z (catProj C b)))
      (fun Pf hPf => (catMeasCircuit_realizesStep C he hPc m hPf).decoheresCorrect F z hMin hd
        (measOp_isHermitian C) hgN hG hrs) hN,
    (catMeasCircuit C Pc e m).mem_of_forall_pauli (P := Gadget.passesSpace S r (r + Φ.card))
      (fun Pf hPf => (catMeasCircuit_realizesStep C he hPc m hPf).mapsErrorSpace F z hMin hgN hG
        hrs) hN⟩

/-- **Theorem 12.1 in Hilbert space, unconditionally, for every stabilizer code.** For every
stabilizer code of distance at least `2 t + 1` and every cat-state measurement circuit of a logical
Pauli, with the cat state from its ideal preparation followed by a fault location on each cat
qubit, and with Knill EC (minimum-weight decoder, Bell pair from its ideal preparation followed by
a fault location on each qubit) between the repetitions: for all records of the cat measurements
and of the Bell measurements, all fault paths and all families of fault operators faulty at most
on them, the Kraus operator of the repeated measurement reporting the majority of the parities
satisfies the Hilbert MCP with the total number of faulty locations, for every frame of least
weight. -/
theorem catRepeatedMeas_knill_hilbert_isMCPH [Finite κ'] (S : StabCode ι) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (C : CatCircuit ι κ) (hP : C.pauli ∈ Symp.dual S.hat)
    (F : S.Frame lam κ') (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ℕ → κ → F2) (mx mz : ℕ → ι → F2) (Φ : ℕ → Finset (CatLoc κ κ))
    (N : ℕ → CatLoc κ κ → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ)
    (hN : ∀ i, (catMeasCircuit C (idealPrep (catVec κ)) id (m i)).IsFaultFamily (Φ i) (N i))
    (Ψ : ℕ → Finset (ECCircuit.KnillLoc ι (Fin 2 × ι)))
    (N' : ℕ → ECCircuit.KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
    (hN' : ∀ j, (ECCircuit.knillCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (ECCircuit.bellState S)) (mx j)
        (mz j)).IsFaultFamily (Ψ j) (N' j)) :
    Gadget.IsMCPH F z t (catProj C (majority (2 * t + 1) fun i => ∑ k, m i k))
      (repProd (fun i => (catMeasCircuit C (idealPrep (catVec κ)) id (m i)).eval (N i))
        (fun j => (ECCircuit.knillCircuit (Subtype.val : S.hat → Symp ι F2)
          (minWeightSympDecoder Subtype.val) (idealPrep (ECCircuit.bellState S)) (mx j)
            (mz j)).eval (N' j)) (2 * t))
      (∑ i ∈ range (2 * t + 1), (Φ i).card + ∑ j ∈ range (2 * t), (Ψ j).card) := by
  have hM := span_range_subtype_val S.hat
  have hδ := isSympDecoder_minWeightSympDecoder (Subtype.val : S.hat → Symp ι F2) t
  have : Nonempty (KnillECFaults S.hat (Symp ι F2 × Symp ι F2)) := ⟨⟨(0, 0), ⟨0, 0, 0, 0⟩, 0, 0⟩⟩
  exact catRepeatedMeas_hilbert_isMCPH hd C hP
    (fun φ _ => PrepGadget.idealWithError_decodes (catHat κ) φ) Function.injective_id
    (fun _ _ hPf => idealPrep_realizesPrep (catVec κ) hPf)
    (knillEC_isFTEC S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hδ
      (TwoPrepGadget.idealWithError_isPPP _ t) (TwoPrepGadget.idealWithError_isPCP _ t))
    _ (fun j _ _ hPf => ECCircuit.knillCircuit_realizesEC S _ _ (generators_mem hM)
      (hδ.zero_mem hM (StabCode.distGE_iff_frame.1 hd))
      (fun _ _ hPf => ECCircuit.idealPrep_realizesTwoPrep _ hPf) (mx j) (mz j) hPf)
    F z hMin m Φ N hN Ψ N' hN'

end CatRepeated

end CatMeasCircuit

end PauliFrame
