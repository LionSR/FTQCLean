/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredDeterminism

/-!
# Detection events that vanish without errors

Without errors, a parity of measurement outcomes that is fixed by the input state has the value `0`
or `1`. This file shows that the value is `0` for all detection events and logical readouts of the
syndrome extraction circuits of the surface code (Fowler `1206.0800`, p. 2), for which all measured
operators in the parity are products of `Z` operators without a sign, or all are products of `X`
operators without a sign. `CNOT` gates turn such products into such products, and the stabilizer
group of the input state contains them without a sign.

It also gives the law of the outcomes of the noisy circuit in this case: the probability that the
corrected logical readout is wrong is the probability of the sets of errors for which the
correction fails.

## Main definitions

* `FlatCircuit.zOps`, `FlatCircuit.xOps`: the products of `Z` operators and of `X` operators without
  a sign.

## Main results

* `FlatCircuit.backPropPauli_mem`: products of this type stay of this type when they are pulled back
  through the circuit.
* `FlatCircuit.cleanDetObsProb_eq_delta`: **without errors all detection events and logical readouts
  vanish**.
* `FlatCircuit.prob_wrong_readout_eq`: **the probability of a wrong corrected readout**, by the Born
  rule, is the probability that the decoder fails.
-/

open Matrix Finset

namespace FlatCircuit

/-! ### Products of `Z` operators and of `X` operators -/

section Ops

variable {Q : Type} [Fintype Q]

variable (Q) in
/-- The products of `Z` operators, without a sign. -/
def zOps : Submonoid (Pauli Q) where
  carrier := Set.range Pauli.ofZ
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, GenPauli.ofZ_add a b⟩
  one_mem' := ⟨0, rfl⟩

variable (Q) in
/-- The products of `X` operators, without a sign. -/
def xOps : Submonoid (Pauli Q) where
  carrier := Set.range Pauli.ofX
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, GenPauli.ofX_add a b⟩
  one_mem' := ⟨0, rfl⟩

/-- A product of `Z` operators whose symplectic vector belongs to a stabilizer of `xStateCode D` is
itself a stabilizer. -/
theorem mem_xStateCode_of_mem_zOps {D : LinearCode F2 Q} {P : Pauli Q} (hP : P ∈ zOps Q)
    (h : P.toSymp ∈ (xStateCode D).hat) : P ∈ xStateCode D := by
  obtain ⟨z, rfl⟩ := hP
  exact CSSCode.ofZ_mem_toStabCode_iff.2 (CSSCode.mem_hat_toStabCode.1 h).2

/-- A product of `X` operators whose symplectic vector belongs to a stabilizer of `xStateCode D` is
itself a stabilizer. -/
theorem mem_xStateCode_of_mem_xOps {D : LinearCode F2 Q} {P : Pauli Q} (hP : P ∈ xOps Q)
    (h : P.toSymp ∈ (xStateCode D).hat) : P ∈ xStateCode D := by
  obtain ⟨x, rfl⟩ := hP
  exact CSSCode.ofX_mem_toStabCode_iff.2 (CSSCode.mem_hat_toStabCode.1 h).1

variable [DecidableEq Q]

/-- The set `N` of Pauli operators is preserved when an operator is pulled back through the gates of
the circuit `c`. -/
def PullsBack (N : Submonoid (Pauli Q)) (c : FlatCircuit Q) : Prop :=
  ∀ g, CircuitInstr.gate g ∈ c → ∀ P ∈ N, g.toPauliAut⁻¹ P ∈ N

/-- A product of measured operators in `N` is an operator in `N` at the start of the circuit. -/
theorem backPropPauli_mem {N : Submonoid (Pauli Q)} :
    ∀ {c : FlatCircuit Q}, PullsBack N c → ∀ {w : Fin (numMeas c) → F2},
      (∀ m, w m ≠ 0 → measPauli c m ∈ N) → backPropPauli c w ∈ N
  | [], _, _, _ => N.one_mem
  | .gate g :: c, hN, w, hw =>
    hN g List.mem_cons_self _ (backPropPauli_mem (c := c) (w := w)
      (fun g' hg' => hN g' (List.mem_cons_of_mem _ hg')) hw)
  | .mpp P :: c, hN, w, hw => by
    refine N.mul_mem ?_ (backPropPauli_mem (c := c)
      (fun g' hg' => hN g' (List.mem_cons_of_mem _ hg')) fun m hm => hw m.succ hm)
    split_ifs with h
    · exact hw (0 : Fin (numMeas c + 1)) (by rw [h]; exact one_ne_zero)
    · exact N.one_mem

theorem toPauliAut_pauli_one_inv (P : Pauli Q) :
    (CliffordGate.pauli (1 : Pauli Q)).toPauliAut⁻¹ P = P := by
  have h : (CliffordGate.pauli (1 : Pauli Q)).toPauliAut P = P := by
    change 1 * P * 1⁻¹ = P
    simp
  conv_lhs => rw [← h]
  exact PauliAut.inv_apply_apply _ _

theorem toPauliAut_cnot_inv_mem_zOps {a b : Q} (h : a ≠ b) {P : Pauli Q} (hP : P ∈ zOps Q) :
    (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ zOps Q := by
  obtain ⟨v, rfl⟩ := hP
  refine ⟨Function.update v a (v a + v b), ?_⟩
  have h1 : PauliAut.cnot a b h (Pauli.ofZ (Function.update v a (v a + v b))) = Pauli.ofZ v := by
    rw [PauliAut.cnot_apply]
    ext i
    · by_cases hi : i = b <;> simp [Pauli.cnotFun, GenPauli.ofZ, hi]
    · by_cases hi : i = a
      · subst hi
        simp [Pauli.cnotFun, GenPauli.ofZ, h.symm, add_assoc, CharTwo.add_self_eq_zero]
      · simp [Pauli.cnotFun, GenPauli.ofZ, Function.update_apply, hi]
    · rfl
  change _ = (PauliAut.cnot a b h)⁻¹ _
  rw [← h1, PauliAut.inv_apply_apply]

theorem toPauliAut_cnot_inv_mem_xOps {a b : Q} (h : a ≠ b) {P : Pauli Q} (hP : P ∈ xOps Q) :
    (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ xOps Q := by
  obtain ⟨v, rfl⟩ := hP
  refine ⟨Function.update v b (v b + v a), ?_⟩
  have h1 : PauliAut.cnot a b h (Pauli.ofX (Function.update v b (v b + v a))) = Pauli.ofX v := by
    rw [PauliAut.cnot_apply]
    ext i
    · by_cases hi : i = b
      · subst hi
        simp [Pauli.cnotFun, GenPauli.ofX, h, add_assoc, CharTwo.add_self_eq_zero]
      · simp [Pauli.cnotFun, GenPauli.ofX, Function.update_apply, hi]
    · by_cases hi : i = a <;> simp [Pauli.cnotFun, GenPauli.ofX, hi]
    · rfl
  change _ = (PauliAut.cnot a b h)⁻¹ _
  rw [← h1, PauliAut.inv_apply_apply]

/-- **A parity of measurement outcomes is deterministic** on the stabilizer state whose `Z`-type
stabilizers are `D` if no error whose `Z` part lies in `D` flips it. -/
theorem deterministicCheck_xStateCode_dual (c : FlatCircuit Q) (D : LinearCode F2 Q)
    (w : Fin c.numMeas → F2)
    (h : ∀ E : Pauli Q, E.z ∈ D → w ⬝ᵥ c.pauliFlipVec 0 E = 0) :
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

end Ops

/-! ### The outcomes without errors -/

section Law

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
variable [DecidableEq O]

/-- **Without errors all detection events and logical readouts vanish**, if they are parities of
measured operators in a set `N` that is preserved by the gates and contains no stabilizer of the
input state up to a sign only. -/
theorem cleanDetObsProb_eq_delta (c : FlatCircuit Q) (hc : MeasHermitian c) (δ : DetectorData c D O)
    (S : StabCode Q) (hdet : δ.IsStateDeterministic S)
    (hcommD : ∀ d, IsCommutingCheck c (δ.det.row d))
    (hcommO : ∀ o, IsCommutingCheck c (δ.obs.row o)) {N : Submonoid (Pauli Q)}
    (hN : PullsBack N c) (hS : ∀ P ∈ N, P.toSymp ∈ S.hat → P ∈ S)
    (hND : ∀ d m, δ.det d m ≠ 0 → measPauli c m ∈ N)
    (hNO : ∀ o m, δ.obs o m ≠ 0 → measPauli c m ∈ N)
    {ψ : (Q → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (D → F2) × (O → F2)) :
    cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) x = if x = (0, 0) then 1 else 0 := by
  obtain ⟨d₀, o₀, h⟩ :=
    cleanDetObsProb_deterministic_of_isStateDeterministic c hc δ S hdet hcommD hcommO
  have hvanish : ∀ w : Fin (numMeas c) → F2, IsCommutingCheck c w → DeterministicCheck c S w →
      (∀ m, w m ≠ 0 → measPauli c m ∈ N) → ∀ r, w ⬝ᵥ r ≠ 0 → branchOp c r *ᵥ ψ = 0 := by
    intro w hw hdw hNw r hr
    have hmem : backPropPauli c w ∈ S := by
      refine hS _ (backPropPauli_mem hN hNw) ?_
      rw [toSymp_backPropPauli]
      exact hdw
    have hfix : Pauli.toMatrix (backPropPauli c w) *ᵥ ψ = ψ := hψ _ hmem
    have h1 := congrArg (· *ᵥ ψ) (branchOp_mul_toMatrix_backPropPauli c hc hw r)
    have h2 : (w ⬝ᵥ r).val = 1 := by
      rw [(F2.eq_zero_or_eq_one _).resolve_left hr]; rfl
    simp only [← Matrix.mulVec_mulVec, hfix, h2, pow_one, neg_smul, one_smul,
      Matrix.neg_mulVec] at h1
    exact funext fun s => CharZero.eq_neg_self_iff.1 (congrFun h1 s)
  have hex : ∃ p : (toQICCircuit c).Index, cleanDetObsReadout c δ p = (d₀, o₀) ∧
      branchOp c (readout c p) *ᵥ ψ ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := (h hψ hnorm (d₀, o₀)).trans (ite_eq_left rfl)
    refine one_ne_zero (h1.symm.trans ?_)
    rw [cleanDetObsProb, QuantumCircuit.Circuit.outcomeProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [QuantumCircuit.Circuit.prob, toQICCircuit_kraus_eq_branchOp c p, Matrix.mul_vecMulVec,
      hno p (Finset.mem_filter.1 hp).2]
    simp [Matrix.vecMulVec_eq (Fin 1)]
  obtain ⟨p, hp, hne⟩ := hex
  have hd : d₀ = 0 := funext fun d => by
    by_contra hd
    refine hne (hvanish (δ.det.row d) (hcommD d) (hdet.1 d) (hND d) _ fun h0 => hd ?_)
    exact (congrFun (congrArg Prod.fst hp) d).symm.trans h0
  have ho : o₀ = 0 := funext fun o => by
    by_contra ho
    refine hne (hvanish (δ.obs.row o) (hcommO o) (hdet.2 o) (hNO o) _ fun h0 => ho ?_)
    exact (congrFun (congrArg Prod.snd hp) o).symm.trans h0
  rw [h hψ hnorm x, hd, ho]

/-- **The probability of a wrong corrected readout** in a circuit whose detection events and logical
readout vanish without errors. The errors are drawn with the probabilities `ν`, and the outcomes
follow the Born rule. A decoder computes the correction `guess d` of the logical readout from the
detection events `d`. The corrected readout is wrong with the probability of the sets of errors
whose detection events lead to a correction different from the flip of the readout. -/
theorem prob_wrong_readout_eq (c : FlatCircuit Q) (δ : DetectorData c D Unit) (Λ : FaultModel c)
    (ν : Finset Λ.Mech → ℝ) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (hclean : ∀ x, cleanDetObsProb c δ ρ x = if x = (0, 0) then 1 else 0)
    (guess : (D → F2) → F2) (fails : Finset Λ.Mech → Prop) [hf : DecidablePred fails]
    (hfails : ∀ Φ, fails Φ ↔
      guess (δ.det *ᵥ c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ)) ≠
        (δ.obs *ᵥ c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ)) ()) :
    ∑ x : (D → F2) × (Unit → F2) with x.2 () + guess x.1 ≠ 0,
        noisyDetObsProb c δ Λ (fun f => ν (F2.support f)) ρ x =
      ∑ Φ with fails Φ, ν Φ := by
  have h1 : ∀ x : (D → F2) × (Unit → F2),
      noisyDetObsProb c δ Λ (fun f => ν (F2.support f)) ρ x =
        ∑ f : Λ.Mech → F2 with ((dem c δ Λ).H *ᵥ f, (dem c δ Λ).L *ᵥ f) = x,
          ν (F2.support f) := by
    intro x
    refine (dem_sound_law c δ Λ _ ρ 0 0 hclean x.1 x.2).trans
      (sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl)
    rw [zero_add, zero_add]
  have h2 : ∀ f : Λ.Mech → F2, fails (F2.support f) ↔
      ((dem c δ Λ).L *ᵥ f) () + guess ((dem c δ Λ).H *ᵥ f) ≠ 0 := by
    intro f
    obtain ⟨h3, h4⟩ := dem_sound_recordShift c δ Λ (F2.support f)
    rw [F2.indicator_support] at h3 h4
    rw [hfails, h3, h4]
    have h5 : ∀ a b : F2, b ≠ a ↔ a + b ≠ 0 := by decide
    exact h5 _ _
  simp only [h1]
  rw [sum_comm' (t' := univ.filter fun f => fails (F2.support f))
    (s' := fun f => {((dem c δ Λ).H *ᵥ f, (dem c δ Λ).L *ᵥ f)})]
  · simp only [sum_singleton]
    exact sum_nbij' F2.support F2.indicator (by simp) (by simp [F2.support_indicator])
      (by simp [F2.indicator_support]) (by simp [F2.support_indicator]) (by simp)
  · intro x f
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h2]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨hx, rfl⟩

end Law

end FlatCircuit
