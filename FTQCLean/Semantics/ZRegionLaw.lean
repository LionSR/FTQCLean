/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed
import FTQCLean.Semantics.ParityLaw

/-!
# The noiseless law of `Z`-type parities on the input `|0…0⟩`

Let `c` be a circuit of Hadamard gates, `CNOT` gates and measurements of `Z`-type Pauli operators,
and let `u` be a parity of its outcomes whose detecting region vanishes under the Hadamard gates
(`FlatCircuit.ZClosed`, `Circuit/ZRegion.lean`). Then the back-propagated operator of the parity is
`Z^r` with trivial phase, where `r` is the region at the start (`backPropPauli_parityMask`). On the
input `|0…0⟩` the parity is therefore zero with certainty. For detector data that consist of such
parities, all detectors and observables of the noiseless circuit are zero
(`cleanDetObsProb_zeroKet`).

## Main definitions

* `FlatCircuit.IsZRun`: the circuit has Hadamard and `CNOT` gates and `Z`-type measurements.
* `QuantumCircuit.zeroKet`: the vector `|0…0⟩`.
-/

open Matrix FTQCLean.Semantics QuantumCircuit

namespace FlatCircuit

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem parityMask_sum_smul {κ : Type*} [Fintype κ] (s : κ → F2) (u : κ → ι → F2)
    (c : FlatCircuit ι) :
    parityMask (∑ i, s i • u i) c = ∑ i, s i • parityMask (u i) c := by
  funext m
  simp only [parityMask, Finset.sum_apply, Pi.smul_apply, sum_dotProduct, smul_dotProduct]

omit [Fintype ι] in
theorem zInstr_sum_smul {κ : Type*} [Fintype κ] (s : κ → F2) (v : κ → ι → F2)
    (i : CircuitInstr ι) : i.zInstr (∑ k, s k • v k) = ∑ k, s k • i.zInstr (v k) := by
  funext q
  simp only [CircuitInstr.zInstr_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rcases i with (g | P)
  · rcases g with (_ | _ | ⟨c, t, h⟩ | _ | _) <;> simp only [CircuitInstr.ctrlVal, mul_zero,
      Finset.sum_const_zero]
    split_ifs <;> simp
  · simp [CircuitInstr.ctrlVal]

/-- The region is linear in the parity. -/
theorem zRegion_sum_smul {κ : Type*} [Fintype κ] (s : κ → F2) (u : κ → ι → F2) :
    ∀ c : FlatCircuit ι, zRegion (∑ i, s i • u i) c = ∑ i, s i • zRegion (u i) c
  | [] => by simp [zRegion]
  | .gate g :: c => by
    simp only [zRegion, zRegion_sum_smul s u c, zInstr_sum_smul]
  | .mpp P :: c => by
    simp only [zRegion, zRegion_sum_smul s u c, sum_dotProduct, smul_dotProduct, smul_add,
      Finset.sum_add_distrib, Finset.sum_smul, smul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The circuit consists of Hadamard gates, `CNOT` gates and measurements of operators `Z^v`. -/
def IsZRun : FlatCircuit ι → Prop
  | [] => True
  | .gate (.H _) :: c | .gate (.CNOT _ _ _) :: c => IsZRun c
  | .gate _ :: _ => False
  | .mpp P :: c => P = Pauli.ofZ P.z ∧ IsZRun c

omit [Fintype ι] [DecidableEq ι] in
theorem IsZRun.append : ∀ {c c' : FlatCircuit ι}, IsZRun c → IsZRun c' → IsZRun (c ++ c')
  | [], _, _, h' => h'
  | .gate (.H _) :: c, _, h, h' | .gate (.CNOT _ _ _) :: c, _, h, h' =>
    IsZRun.append (c := c) h h'
  | .gate (.S _) :: _, _, h, _ | .gate (.CZ _ _ _) :: _, _, h, _ | .gate (.pauli _) :: _, _, h, _ =>
    h.elim
  | .mpp _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩

/-- Sums of closed parities are closed. -/
theorem ZClosed.sum_smul {κ : Type*} [Fintype κ] (s : κ → F2) {u : κ → ι → F2} :
    ∀ {c : FlatCircuit ι}, IsZRun c → (∀ i, ZClosed (u i) c) → ZClosed (∑ i, s i • u i) c
  | [], _, _ => trivial
  | .gate (.H q) :: c, hc, h => by
    refine ⟨?_, ZClosed.sum_smul s hc fun i => (h i).2⟩
    rw [zRegion_sum_smul, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, show zRegion (u i) c q = 0 from (h i).1, smul_zero]
  | .gate (.CNOT _ _ _) :: _, hc, h => ⟨trivial, ZClosed.sum_smul s hc fun i => (h i).2⟩
  | .gate (.S _) :: _, hc, _ | .gate (.CZ _ _ _) :: _, hc, _ | .gate (.pauli _) :: _, hc, _ =>
    hc.elim
  | .mpp P :: _, hc, h =>
    ⟨by rw [hc.1]; rfl, ZClosed.sum_smul s hc.2 fun i => (h i).2⟩

end Linear

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem hadamard_inv_ofZ {q : Q} {v : Q → F2} (h : v q = 0) :
    (PauliAut.hadamard q)⁻¹ (Pauli.ofZ v) = Pauli.ofZ v := by
  have e : PauliAut.hadamard q (Pauli.ofZ v) = Pauli.ofZ v := by
    ext i
    · by_cases hi : i = q <;> simp [Pauli.hadamardFun, hi, h]
    · by_cases hi : i = q <;> simp [Pauli.hadamardFun, hi, h]
    · simp [Pauli.hadamardFun]
  rw [← e, PauliAut.inv_apply_apply, e]

/-- **The back-propagated operator of a closed parity** is `Z^r` with trivial phase, where `r` is
the region of the parity. -/
theorem backPropPauli_parityMask {u : Q → F2} : ∀ {c : FlatCircuit Q}, IsZRun c → ZClosed u c →
    backPropPauli c (parityMask u c) = Pauli.ofZ (zRegion u c)
  | [], _, _ => rfl
  | .gate (.H q) :: c, hc, h => by
    change (PauliAut.hadamard q)⁻¹ (backPropPauli c (parityMask u c)) = Pauli.ofZ (zRegion u c)
    rw [backPropPauli_parityMask (c := c) hc h.2, hadamard_inv_ofZ h.1]
  | .gate (.CNOT a b hab) :: c, hc, h => by
    change (PauliAut.cnot a b hab)⁻¹ (backPropPauli c (parityMask u c)) = _
    rw [backPropPauli_parityMask (c := c) hc h.2, cnot_inv_ofZ]
    rfl
  | .gate (.S _) :: _, hc, _ | .gate (.CZ _ _ _) :: _, hc, _ | .gate (.pauli _) :: _, hc, _ =>
    hc.elim
  | .mpp P :: c, hc, h => by
    change (if u ⬝ᵥ P.z = 1 then P else 1) * backPropPauli c (parityMask u c) =
      Pauli.ofZ (zRegion u c + (u ⬝ᵥ P.z) • P.z)
    rw [backPropPauli_parityMask hc.2 h.2, add_comm]
    rcases F2.eq_zero_or_eq_one (u ⬝ᵥ P.z) with h0 | h0
    · simp [h0]
    · rw [h0, ite_eq_left rfl, one_smul]
      conv_lhs => rw [hc.1]
      exact (GenPauli.ofZ_add _ _).symm

/-- A closed parity commutes with all measurements. -/
theorem isCommutingCheck_parityMask {u : Q → F2} : ∀ {c : FlatCircuit Q}, IsZRun c → ZClosed u c →
    IsCommutingCheck c (parityMask u c)
  | [], _, _ => trivial
  | .gate (.H _) :: c, hc, h | .gate (.CNOT _ _ _) :: c, hc, h =>
    isCommutingCheck_parityMask (c := c) hc h.2
  | .gate (.S _) :: _, hc, _ | .gate (.CZ _ _ _) :: _, hc, _ | .gate (.pauli _) :: _, hc, _ =>
    hc.elim
  | .mpp P :: c, hc, h => by
    refine ⟨?_, isCommutingCheck_parityMask hc.2 h.2⟩
    change Symp.form (backPropSymp c (parityMask u c)) P.toSymp = 0
    rw [← toSymp_backPropPauli, backPropPauli_parityMask hc.2 h.2, hc.1]
    simp [Symp.form_apply]

omit [DecidableEq Q] in
theorem IsZRun.measHermitian : ∀ {c : FlatCircuit Q}, IsZRun c → MeasHermitian c
  | [], _ => trivial
  | .gate (.H _) :: c, h | .gate (.CNOT _ _ _) :: c, h => IsZRun.measHermitian (c := c) h
  | .gate (.S _) :: _, h | .gate (.CZ _ _ _) :: _, h | .gate (.pauli _) :: _, h => h.elim
  | .mpp P :: _, h => by
    refine ⟨?_, h.2.measHermitian⟩
    rw [h.1]
    change (Pauli.ofZ P.z : Pauli Q)⁻¹ = Pauli.ofZ P.z
    ext i <;> simp

end FlatCircuit

/-- The vector `|0…0⟩`. -/
def QuantumCircuit.zeroKet (Q : Type) [Fintype Q] [DecidableEq Q] : (Q → F2) → ℂ := Pi.single 0 1

namespace FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem trace_ofZ_mul_zeroKet (v : Q → F2) :
    (Pauli.toMatrix (Pauli.ofZ v) * vecMulVec (zeroKet Q) (star (zeroKet Q))).trace = 1 := by
  rw [mul_vecMulVec, trace_vecMulVec, toMatrix_ofZ_mulVec]
  simp [zeroKet, dotProduct, Pi.single_apply]

/-- **On `|0…0⟩`, all closed parities of the noiseless circuit are zero with certainty.** -/
theorem cleanDetObsProb_zeroKet {D O : Type} [Fintype D] [Fintype O] [DecidableEq D]
    [DecidableEq O] {c : FlatCircuit Q} (hc : IsZRun c) (δ : DetectorData c D O)
    {a : D → Q → F2} {b : O → Q → F2} (ha : ∀ d, δ.det d = parityMask (a d) c)
    (hb : ∀ o, δ.obs o = parityMask (b o) c) (hac : ∀ d, ZClosed (a d) c)
    (hbc : ∀ o, ZClosed (b o) c) (x : (D → F2) × (O → F2)) :
    cleanDetObsProb c δ (vecMulVec (zeroKet Q) (star (zeroKet Q))) x =
      if x = (0, 0) then 1 else 0 := by
  let δ' : DetectorData c Empty (D ⊕ O) :=
    { det := fun d => d.elim, obs := Sum.elim δ.det δ.obs }
  have hrow : ∀ i, δ'.obs i = parityMask (Sum.elim a b i) c := by
    rintro (d | o)
    · exact ha d
    · exact hb o
  have hcl : ∀ s : D ⊕ O → F2, ZClosed (∑ i, s i • Sum.elim a b i) c := fun s =>
    ZClosed.sum_smul s hc (by rintro (d | o); exacts [hac d, hbc o])
  have hmask : ∀ s : D ⊕ O → F2, s ᵥ* δ'.obs = parityMask (∑ i, s i • Sum.elim a b i) c := by
    intro s
    rw [parityMask_sum_smul]
    funext m
    simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow]
  have h := sum_cleanDetObsProb_eq c hc.measHermitian δ'
    (fun s => hmask s ▸ isCommutingCheck_parityMask hc (hcl s))
    (vecMulVec (zeroKet Q) (star (zeroKet Q))) (Sum.elim x.1 x.2)
  have h1 : ∀ s : D ⊕ O → F2,
      (Pauli.toMatrix (backPropPauli c (s ᵥ* δ'.obs)) *
        vecMulVec (zeroKet Q) (star (zeroKet Q))).trace = 1 := fun s => by
    rw [hmask, backPropPauli_parityMask hc (hcl s), trace_ofZ_mul_zeroKet]
  simp only [h1, mul_one] at h
  rw [sum_neg_one_pow_dotProduct_F2, Fintype.sum_unique] at h
  have h2 : cleanDetObsProb c δ (vecMulVec (zeroKet Q) (star (zeroKet Q))) x =
      cleanDetObsProb c δ' (vecMulVec (zeroKet Q) (star (zeroKet Q)))
        (default, Sum.elim x.1 x.2) := by
    unfold cleanDetObsProb Circuit.outcomeProb
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    obtain ⟨d, o⟩ := x
    simp only [cleanDetObsReadout, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨Subsingleton.elim _ _, ?_⟩
      funext i
      rcases i with i | i <;> rfl
    · rintro ⟨-, h⟩
      exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
  refine h2.trans (h.trans ?_)
  have h3 : Sum.elim x.1 x.2 = 0 ↔ x = (0, 0) := by
    obtain ⟨d, o⟩ := x
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
      fun h => by rw [h.1, h.2]; funext i; rcases i with i | i <;> rfl⟩
  by_cases hx : x = (0, 0)
  · rw [ite_eq_left (h3.2 hx), ite_eq_left hx, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    rfl
  · rw [ite_eq_right (mt h3.1 hx), ite_eq_right hx, mul_zero]
    rfl

end FlatCircuit

namespace TimedCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : TimedCircuit Q)

open FlatCircuit

omit [Fintype Q] in
/-- The flat circuit of a timed circuit has Hadamard and `CNOT` gates and `Z` measurements. -/
theorem isZRun_flat : IsZRun C.flat := by
  have h1 : ∀ l : List (TimedOp Q), IsZRun (l.flatMap TimedOp.instrs) := by
    intro l
    induction l with
    | nil => trivial
    | cons op l ih =>
      rw [List.flatMap_cons]
      refine IsZRun.append ?_ ih
      cases op with
      | cnot a b =>
        simp only [TimedOp.instrs]
        split_ifs <;> trivial
      | meas q => exact ⟨rfl, trivial⟩
      | _ => trivial
  have h2 : ∀ l : List ℕ,
      IsZRun (l.flatMap fun k => (C.ops k).toList.flatMap TimedOp.instrs) := by
    intro l
    induction l with
    | nil => trivial
    | cons k l ih => exact IsZRun.append (h1 _) ih
  exact h2 _

end TimedCircuit
