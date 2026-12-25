/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Extraction

/-!
# The circuit-level `Z`-memory: faults, detectors and final-readout flips

For the extraction circuit `circ S T` of `FT/CircuitMemory/Extraction.lean` this file defines

* the circuit-level fault model `faultModel S T`: an arbitrary single-qubit Pauli on every data
  qubit at the start of every round (`idle`), an arbitrary two-qubit Pauli after every `CNOT` slot
  (`xg`, `zg`), an arbitrary Pauli on every fresh ancilla (`prepX`, `prepZ`), and a readout flip of
  every `Z`-ancilla measurement (`roZ`) and every final data readout (`roF`);
* the detectors `detectors S T zL`: the first `Z`-check outcome of every check, the change of
  every `Z`-check outcome between consecutive rounds, and the comparison of the last outcome with
  the parity of the final data readouts on the check; the observable is the parity of the final
  data readouts on the logical vector `zL` (Fowler–Mariantoni–Martinis–Cleland `1208.0928`,
  Section IV; Gidney `2103.02202`, the `memory_z` detector layout).

The `X`-check ancillas are measured but their outcomes are not used by the `Z`-memory detectors.

## Main results

* `CSSExtraction.pauliFlipVec_mIdx`: the flip of a `Z`-type measurement.
* `CSSExtraction.readoutRegion_dq`, `readoutRegion_zb`, `readoutRegion_xa`: the pull-back of a
  final-readout parity `Σ_q z q · M_q` to any fault location.
* `CSSExtraction.readoutFlip_idle` … `readoutFlip_roF`: the flip of the readout parity caused by
  every fault mechanism.
* `CSSExtraction.sum_detRow`: the detectors of one check sum to the readout parity on that check.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ}

/-! ### Measurement labels -/

/-- The `Z`-type measurements: the ancilla of `Z`-check `b` in round `r`, and the final readout of
data qubit `q`. -/
abbrev MLabel (V : Type) (S : Sched V) (T : ℕ) : Type := (Fin (T + 1) × Fin S.nZ) ⊕ V

/-- The slot of a `Z`-type measurement. -/
def MLabel.slot : MLabel V S T → Slot V S T
  | Sum.inl (r, b) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b)))
  | Sum.inr q => Sum.inr q

/-- The measured qubit of a `Z`-type measurement. -/
def MLabel.qubit : MLabel V S T → Qb V S T
  | Sum.inl (r, b) => zb r b
  | Sum.inr q => dq q

theorem MLabel.slot_injective : Function.Injective (MLabel.slot : MLabel V S T → Slot V S T) := by
  rintro (⟨r, b⟩ | q) (⟨r', b'⟩ | q') h <;> simp_all [MLabel.slot]

variable [DecidableEq V]

theorem slotInstr_mlabel (ℓ : MLabel V S T) : slotInstr ℓ.slot = .mpp (Pauli.Z ℓ.qubit) := by
  rcases ℓ with ⟨r, b⟩ | q <;> rfl

variable [Fintype V]

theorem code_mlabel_lt (ℓ : MLabel V S T) : code ℓ.slot < (circ S T).length := by
  rw [length_circ]; exact code_lt _

theorem exists_mIdx (ℓ : MLabel V S T) :
    ∃ m : Fin (circ S T).numMeas, ((circ S T).measStep m).val = code ℓ.slot ∧
      (circ S T).measPauli m = Pauli.Z ℓ.qubit := by
  obtain ⟨m, hm, hP⟩ := exists_measStep_eq (circ S T) (k := ⟨code ℓ.slot, code_mlabel_lt ℓ⟩)
    (P := Pauli.Z ℓ.qubit) (by simp only [getElem_circ_code, slotInstr_mlabel])
  exact ⟨m, congrArg Fin.val hm, hP⟩

/-- The measurement index of a `Z`-type measurement. -/
noncomputable def mIdx (ℓ : MLabel V S T) : Fin (circ S T).numMeas :=
  Classical.choose (exists_mIdx ℓ)

theorem measStep_mIdx (ℓ : MLabel V S T) : ((circ S T).measStep (mIdx ℓ)).val = code ℓ.slot :=
  (Classical.choose_spec (exists_mIdx ℓ)).1

theorem measPauli_mIdx (ℓ : MLabel V S T) : (circ S T).measPauli (mIdx ℓ) = Pauli.Z ℓ.qubit :=
  (Classical.choose_spec (exists_mIdx ℓ)).2

theorem mIdx_injective : Function.Injective (mIdx : MLabel V S T → Fin (circ S T).numMeas) := by
  intro ℓ ℓ' h
  have h1 := measStep_mIdx ℓ
  rw [h, measStep_mIdx] at h1
  exact MLabel.slot_injective (code_injective h1.symm)

/-- **Flip of a `Z`-type measurement** of the memory circuit. -/
theorem pauliFlipVec_mIdx (s : Fin ((circ S T).length + 1)) (E : Pauli (Qb V S T))
    (ℓ : MLabel V S T) :
    (circ S T).pauliFlipVec s E (mIdx ℓ) =
      if s.val ≤ code ℓ.slot then
        E.x ⬝ᵥ (circ S T).zR s.val (code ℓ.slot - s.val) (Pi.single ℓ.qubit 1)
      else 0 := by
  rw [pauliFlipVec_apply_of_ofZ (circ S T) isZInstr_circ s E (mIdx ℓ)
    (v := Pi.single ℓ.qubit 1) (by rw [measPauli_mIdx]; rfl), measStep_mIdx]
  rfl

/-! ### The fault model -/

/-- The fault mechanisms of the circuit-level `Z`-memory. -/
inductive Mech (V : Type) (nX nZ W T : ℕ) where
  /-- A single-qubit Pauli `τ` on data qubit `q` at the start of round `r`. -/
  | idle (r : Fin (T + 1)) (q : V) (τ : SinglePauliType)
  /-- A two-qubit Pauli `τa ⊗ τq` after slot `k` of `X`-check `a` in round `r`. -/
  | xg (r : Fin (T + 1)) (a : Fin nX) (k : Fin W) (τa τq : Option SinglePauliType)
  /-- A two-qubit Pauli `τq ⊗ τb` after slot `k` of `Z`-check `b` in round `r`. -/
  | zg (r : Fin (T + 1)) (b : Fin nZ) (k : Fin W) (τq τb : Option SinglePauliType)
  /-- A single-qubit Pauli `τ` on the fresh ancilla of `X`-check `a` of round `r`. -/
  | prepX (r : Fin (T + 1)) (a : Fin nX) (τ : SinglePauliType)
  /-- A single-qubit Pauli `τ` on the fresh ancilla of `Z`-check `b` of round `r`. -/
  | prepZ (r : Fin (T + 1)) (b : Fin nZ) (τ : SinglePauliType)
  /-- A readout flip of the ancilla measurement of `Z`-check `b` in round `r`. -/
  | roZ (r : Fin (T + 1)) (b : Fin nZ)
  /-- A readout flip of the final readout of data qubit `q`. -/
  | roF (q : V)
  deriving DecidableEq

/-- The fault mechanisms as a sum type. -/
abbrev MechSum (V : Type) (nX nZ W T : ℕ) : Type :=
  (Fin (T + 1) × V × SinglePauliType) ⊕
  (Fin (T + 1) × Fin nX × Fin W × Option SinglePauliType × Option SinglePauliType) ⊕
  (Fin (T + 1) × Fin nZ × Fin W × Option SinglePauliType × Option SinglePauliType) ⊕
  (Fin (T + 1) × Fin nX × SinglePauliType) ⊕ (Fin (T + 1) × Fin nZ × SinglePauliType) ⊕
  (Fin (T + 1) × Fin nZ) ⊕ V

/-- The fault mechanisms are the sum type `MechSum`. -/
def Mech.equivSum {V : Type} {nX nZ W T : ℕ} : Mech V nX nZ W T ≃ MechSum V nX nZ W T where
  toFun
    | .idle r q τ => Sum.inl (r, q, τ)
    | .xg r a k τa τq => Sum.inr (Sum.inl (r, a, k, τa, τq))
    | .zg r b k τq τb => Sum.inr (Sum.inr (Sum.inl (r, b, k, τq, τb)))
    | .prepX r a τ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, a, τ))))
    | .prepZ r b τ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, τ)))))
    | .roZ r b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))))
    | .roF q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))
  invFun
    | Sum.inl (r, q, τ) => .idle r q τ
    | Sum.inr (Sum.inl (r, a, k, τa, τq)) => .xg r a k τa τq
    | Sum.inr (Sum.inr (Sum.inl (r, b, k, τq, τb))) => .zg r b k τq τb
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, a, τ)))) => .prepX r a τ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, τ))))) => .prepZ r b τ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))))) => .roZ r b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) => .roF q
  left_inv μ := by cases μ <;> rfl
  right_inv x := by
    rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _⟩ | _ <;> rfl

noncomputable instance {V : Type} [Fintype V] {nX nZ W T : ℕ} :
    Fintype (Mech V nX nZ W T) :=
  Fintype.ofEquiv _ Mech.equivSum.symm

/-- The Pauli operator of an optional single-qubit Pauli type. -/
def optP (o : Option SinglePauliType) (j : Qb V S T) : Pauli (Qb V S T) :=
  match o with
  | none => 1
  | some τ => τ.toPauli j

/-- The `X` bit of a single-qubit Pauli type. -/
def xBit : SinglePauliType → F2
  | .X => 1
  | .Z => 0
  | .Y => 1

/-- The `X` bit of an optional single-qubit Pauli type. -/
def oxBit : Option SinglePauliType → F2
  | none => 0
  | some τ => xBit τ

theorem toPauli_x_dotProduct (τ : SinglePauliType) (j : Qb V S T) (w : Qb V S T → F2) :
    (τ.toPauli j).x ⬝ᵥ w = xBit τ * w j := by
  cases τ <;> simp [SinglePauliType.toPauli, xBit, GenPauli.X_def, GenPauli.Z_def, Pauli.Y,
    GenPauli.ofX, GenPauli.ofZ, single_dotProduct]

theorem optP_x_dotProduct (o : Option SinglePauliType) (j : Qb V S T) (w : Qb V S T → F2) :
    (optP o j).x ⬝ᵥ w = oxBit o * w j := by
  cases o with
  | none => simp [optP, oxBit]
  | some τ => exact toPauli_x_dotProduct τ j w

/-- The step at the start of round `r`. -/
def roundStep (r : Fin (T + 1)) : Fin ((circ S T).length + 1) :=
  ⟨S.K * r.val, by
    rw [length_circ, numSteps]
    have : S.K * r.val ≤ S.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt.le
    rw [Nat.mul_comm S.K (T + 1)] at this
    omega⟩

/-- The step right after slot `σ`. -/
noncomputable def afterStep (σ : Slot V S T) : Fin ((circ S T).length + 1) :=
  ⟨code σ + 1, by rw [length_circ]; have := code_lt σ; omega⟩

/-- The injection step of a fault mechanism. -/
noncomputable def mechStep : Mech V S.nX S.nZ S.W T → Fin ((circ S T).length + 1)
  | .idle r _ _ => roundStep r
  | .xg r a k _ _ => afterStep (Sum.inl (r, Sum.inl (a, k)))
  | .zg r b k _ _ => afterStep (Sum.inl (r, Sum.inr (Sum.inl (b, k))))
  | .prepX r _ _ => roundStep r
  | .prepZ r _ _ => roundStep r
  | .roZ _ _ => 0
  | .roF _ => 0

/-- The Pauli operator of a fault mechanism. -/
def mechPauli : Mech V S.nX S.nZ S.W T → Pauli (Qb V S T)
  | .idle _ q τ => τ.toPauli (dq q)
  | .xg r a k τa τq =>
      optP τa (xa r a) * (match S.sX a k with | some q => optP τq (dq q) | none => 1)
  | .zg r b k τq τb =>
      (match S.sZ b k with | some q => optP τq (dq q) | none => 1) * optP τb (zb r b)
  | .prepX r a τ => τ.toPauli (xa r a)
  | .prepZ r b τ => τ.toPauli (zb r b)
  | .roZ _ _ => 1
  | .roF _ => 1

/-- The readout flips of a fault mechanism. -/
noncomputable def mechRo : Mech V S.nX S.nZ S.W T → (Fin (circ S T).numMeas → F2)
  | .roZ r b => Pi.single (mIdx (Sum.inl (r, b))) 1
  | .roF q => Pi.single (mIdx (Sum.inr q)) 1
  | _ => 0

/-- **The circuit-level fault model** of the `Z`-memory experiment. -/
noncomputable def faultModel (S : Sched V) (T : ℕ) : FaultModel (circ S T) where
  Mech := Mech V S.nX S.nZ S.W T
  step := mechStep
  pauli := mechPauli
  roFlip := mechRo

/-! ### Detectors -/

/-- The measurement mask of the `Z`-check ancilla `(r, b)`. -/
noncomputable def mZ (r : Fin (T + 1)) (b : Fin S.nZ) : Fin (circ S T).numMeas → F2 :=
  Pi.single (mIdx (Sum.inl (r, b))) 1

/-- The measurement mask of the final readout of `q`. -/
noncomputable def mF (q : V) : Fin (circ S T).numMeas → F2 :=
  Pi.single (mIdx (Sum.inr q : MLabel V S T)) 1

/-- The detector masks: `(t, b)` for `t ≤ T` compares the outcome of `Z`-check `b` in round `t`
with the previous round (or with `+1` in round `0`); `(T + 1, b)` compares the last outcome with
the final readout parity on the check. -/
noncomputable def detRow : Fin (T + 2) × Fin S.nZ → Fin (circ S T).numMeas → F2
  | (t, b) =>
      if h : t.val ≤ T then
        mZ ⟨t.val, by omega⟩ b + (if h' : 0 < t.val then mZ ⟨t.val - 1, by omega⟩ b else 0)
      else (∑ q, S.hZ b q • mF q) + mZ (Fin.last T) b

/-- The observable mask: the final readout parity on the logical vector `zL`. -/
noncomputable def obsRow (zL : V → F2) : Fin (circ S T).numMeas → F2 :=
  ∑ q, zL q • mF q

/-- The detectors and the logical observable of the `Z`-memory experiment. -/
noncomputable def detectors (S : Sched V) (T : ℕ) (zL : V → F2) :
    DetectorData (circ S T) (Fin (T + 2) × Fin S.nZ) Unit where
  det := Matrix.of fun d => detRow d
  obs := Matrix.of fun _ => obsRow zL

/-- **The detector error model of the circuit-level `Z`-memory.** -/
noncomputable def memDem (S : Sched V) (T : ℕ) (zL : V → F2) :
    DistProblem (Fin (T + 2) × Fin S.nZ) Unit (Mech V S.nX S.nZ S.W T) :=
  dem (circ S T) (detectors S T zL) (faultModel S T)

/-- **Telescoping**: the detectors of one check sum to the final readout parity on the check. -/
theorem sum_detRow (b : Fin S.nZ) :
    ∑ t : Fin (T + 2), detRow (t, b) = ∑ q, S.hZ b q • (mF q : Fin (circ S T).numMeas → F2) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : detRow ((Fin.last (T + 1)), b) =
      (∑ q, S.hZ b q • (mF q : Fin (circ S T).numMeas → F2)) + mZ (Fin.last T) b := by
    simp [detRow]
  have hcast : ∀ t : Fin (T + 1), detRow (t.castSucc, b) =
      mZ t b + (if h' : 0 < t.val then mZ ⟨t.val - 1, by omega⟩ b else 0) := by
    intro t
    simp [detRow, show t.val ≤ T by omega]
  simp only [hcast, hlast, Finset.sum_add_distrib]
  have htel : (∑ t : Fin (T + 1), (if h' : 0 < t.val then mZ ⟨t.val - 1, by omega⟩ b else 0)) =
      ∑ t : Fin T, (mZ t.castSucc b : Fin (circ S T).numMeas → F2) := by
    rw [Fin.sum_univ_succ]
    simp
    rfl
  rw [htel, Fin.sum_univ_castSucc (f := fun t => (mZ t b : Fin (circ S T).numMeas → F2))]
  generalize (∑ t : Fin T, (mZ t.castSucc b : Fin (circ S T).numMeas → F2)) = A
  generalize (mZ (Fin.last T) b : Fin (circ S T).numMeas → F2) = B
  generalize (∑ q, S.hZ b q • (mF q : Fin (circ S T).numMeas → F2)) = C
  calc A + B + A + (C + B) = (A + A) + (B + B) + C := by abel
    _ = C := by rw [F2.vec_add_self, F2.vec_add_self, zero_add, zero_add]

/-! ### Final readout parities -/

theorem sum_zAt_sX (z : V → F2) (a : Fin S.nX) : ∑ k, zAt z (S.sX a k) = S.hX a ⬝ᵥ z := by
  simp only [Sched.hX, dotProduct, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases S.sX a k with _ | q
  · simp [zAt]
  · simp [zAt]

theorem sum_zAt_sZ (z : V → F2) (b : Fin S.nZ) : ∑ k, zAt z (S.sZ b k) = S.hZ b ⬝ᵥ z := by
  simp only [Sched.hZ, dotProduct, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases S.sZ b k with _ | q
  · simp [zAt]
  · simp [zAt]

/-- The pull-back of the final readout parity `Σ_q z q · M_q` to step `s`. -/
noncomputable def readoutRegion (z : V → F2) (s : ℕ) : Qb V S T → F2 :=
  ∑ q, z q • (circ S T).zR s (code (Sum.inr q : Slot V S T) - s) (Pi.single (dq q) 1)

omit [DecidableEq V] in
theorem le_code_fin_of_le {s : ℕ} (hs : s ≤ (T + 1) * S.K) (q : V) :
    s ≤ code (Sum.inr q : Slot V S T) := by
  rw [code_fin]; omega

theorem readoutRegion_zb (z : V → F2) (s : ℕ) (r : Fin (T + 1)) (b : Fin S.nZ) :
    readoutRegion (S := S) (T := T) z s (zb r b) = 0 := by
  simp [readoutRegion, zR_circ_zb]

theorem readoutRegion_dq (z : V → F2) (s : ℕ) (q : V) :
    readoutRegion (S := S) (T := T) z s (dq q) = z q := by
  simp only [readoutRegion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zR_circ_dq]
  have hzb : ∀ q₀ (r : Fin (T + 1)) (b : Fin S.nZ),
      (Pi.single (dq q₀) 1 : Qb V S T → F2) (zb r b) = 0 := fun _ _ _ => by simp
  simp only [hzb, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q₀ _ hq₀
    simp [Ne.symm hq₀]
  · simp

theorem readoutRegion_xa (z : V → F2) {s : ℕ} (hs : s ≤ (T + 1) * S.K) (r : Fin (T + 1))
    (a : Fin S.nX) :
    readoutRegion (S := S) (T := T) z s (xa r a) =
      ∑ k, if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) then zAt z (S.sX a k) else 0 := by
  simp only [readoutRegion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zR_circ_xa]
  have hxa : ∀ q₀, (Pi.single (dq q₀) 1 : Qb V S T → F2) (xa r a) = 0 := fun _ => by simp
  simp only [hxa, zero_add]
  have hinner : ∀ q₀ k, (if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) ∧
      code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) <
        s + (code (Sum.inr q₀ : Slot V S T) - s) then
      zAt (fun q => (circ S T).zR (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) + 1)
            (s + (code (Sum.inr q₀ : Slot V S T) - s) -
              code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) - 1)
            (Pi.single (dq q₀) 1) (dq q)) (S.sX a k) else 0) =
      if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) then
        (if S.sX a k = some q₀ then 1 else 0) else 0 := by
    intro q₀ k
    have hlt : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) <
        s + (code (Sum.inr q₀ : Slot V S T) - s) := by
      have h1 : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) < code (Sum.inr q₀ : Slot V S T) :=
        code_round_lt_code_fin r _ q₀
      have h2 := le_code_fin_of_le (S := S) (T := T) hs q₀
      omega
    by_cases hs' : s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T)
    · rw [ite_eq_left ⟨hs', hlt⟩, ite_eq_left hs']
      rcases S.sX a k with _ | q
      · simp
      · simp only [zR_circ_dq]
        have hzb : ∀ (r : Fin (T + 1)) (b : Fin S.nZ),
            (Pi.single (dq q₀) 1 : Qb V S T → F2) (zb r b) = 0 := fun _ _ => by simp
        simp only [hzb, ite_self, Finset.sum_const_zero, add_zero]
        by_cases hq : q = q₀
        · subst hq; simp
        · simp [hq]
    · rw [ite_eq_right (fun h => hs' h.1), ite_eq_right hs']
  rw [Finset.sum_congr rfl fun q₀ _ => by rw [Finset.sum_congr rfl fun k _ => hinner q₀ k]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hs' : s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T)
  · simp only [hs', ite_true, mul_ite, mul_one, mul_zero]
    rcases S.sX a k with _ | q
    · simp [zAt]
    · simp [zAt]
  · simp only [hs', ite_false, mul_zero, Finset.sum_const_zero]

theorem mechStep_le (μ : Mech V S.nX S.nZ S.W T) : (mechStep μ).val ≤ (T + 1) * S.K := by
  have hround : ∀ (r : Fin (T + 1)) (o : RSlot S),
      code (Sum.inl (r, o) : Slot V S T) + 1 ≤ (T + 1) * S.K := by
    intro r o
    rw [code_round]
    have h1 := off_lt o
    have h2 : S.K * (r.val + 1) ≤ S.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt
    rw [Nat.mul_succ] at h2
    rw [Nat.mul_comm (T + 1)]
    omega
  have hr : ∀ r : Fin (T + 1), S.K * r.val ≤ (T + 1) * S.K := fun r => by
    rw [Nat.mul_comm (T + 1)]; exact Nat.mul_le_mul_left _ r.isLt.le
  cases μ with
  | idle r _ _ => exact hr r
  | xg r a k _ _ => exact hround r _
  | zg r b k _ _ => exact hround r _
  | prepX r _ _ => exact hr r
  | prepZ r _ _ => exact hr r
  | roZ _ _ => exact Nat.zero_le _
  | roF _ => exact Nat.zero_le _

/-- The flip of the final readout parity `Σ_q z q · M_q` caused by a fault mechanism. -/
noncomputable def readoutFlip (z : V → F2) (μ : Mech V S.nX S.nZ S.W T) : F2 :=
  (∑ q, z q • (mF q : Fin (circ S T).numMeas → F2)) ⬝ᵥ (faultModel S T).flipVec μ

theorem sum_smul_mF_dotProduct (z : V → F2) (w : Fin (circ S T).numMeas → F2) :
    (∑ q, z q • (mF q : Fin (circ S T).numMeas → F2)) ⬝ᵥ w =
      ∑ q, z q * w (mIdx (Sum.inr q)) := by
  simp only [sum_dotProduct, smul_dotProduct, mF, single_dotProduct, one_mul, smul_eq_mul]

theorem readoutFlip_eq (z : V → F2) (μ : Mech V S.nX S.nZ S.W T) :
    readoutFlip z μ = (mechPauli μ).x ⬝ᵥ readoutRegion z (mechStep μ).val +
      (∑ q, z q • (mF q : Fin (circ S T).numMeas → F2)) ⬝ᵥ mechRo μ := by
  change (∑ q, z q • (mF q : Fin (circ S T).numMeas → F2)) ⬝ᵥ
      ((circ S T).pauliFlipVec (mechStep μ) (mechPauli μ) + mechRo μ) = _
  rw [dotProduct_add]
  congr 1
  rw [sum_smul_mF_dotProduct]
  simp only [readoutRegion, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pauliFlipVec_mIdx, ite_eq_left (show (mechStep μ).val ≤
    code (MLabel.slot (Sum.inr q : MLabel V S T)) from le_code_fin_of_le (mechStep_le μ) q)]
  rfl

theorem readoutFlip_idle (z : V → F2) (r : Fin (T + 1)) (q : V) (τ : SinglePauliType) :
    readoutFlip (S := S) z (.idle r q τ) = xBit τ * z q := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rw [readoutRegion_dq z]

theorem readoutFlip_xg (z : V → F2) (r : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W)
    (τa τq : Option SinglePauliType) :
    readoutFlip (S := S) z (.xg r a k τa τq) =
      oxBit τa * (∑ k', if k < k' then zAt z (S.sX a k') else 0) +
        oxBit τq * zAt z (S.sX a k) := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct]
  have hs := mechStep_le (S := S) (T := T) (.xg r a k τa τq)
  rw [readoutRegion_xa z hs]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hiff : (mechStep (S := S) (T := T) (.xg r a k τa τq)).val ≤
        code (Sum.inl (r, Sum.inl (a, k')) : Slot V S T) ↔ k < k' := by
      simp only [mechStep, afterStep, code_round, off_xs]
      omega
    by_cases h : k < k'
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  · rcases S.sX a k with _ | q
    · simp [zAt]
    · simp only [optP_x_dotProduct, zAt]
      rw [readoutRegion_dq z]

theorem readoutFlip_zg (z : V → F2) (r : Fin (T + 1)) (b : Fin S.nZ) (k : Fin S.W)
    (τq τb : Option SinglePauliType) :
    readoutFlip (S := S) z (.zg r b k τq τb) = oxBit τq * zAt z (S.sZ b k) := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct, readoutRegion_zb, mul_zero]
  rcases S.sZ b k with _ | q
  · simp [zAt]
  · simp only [optP_x_dotProduct, zAt]
    rw [readoutRegion_dq z]

theorem readoutFlip_prepX (z : V → F2) (r : Fin (T + 1)) (a : Fin S.nX)
    (τ : SinglePauliType) :
    readoutFlip (S := S) z (.prepX r a τ) = xBit τ * (S.hX a ⬝ᵥ z) := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rw [readoutRegion_xa z (mechStep_le _), ← sum_zAt_sX]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left]
  simp only [mechStep, roundStep, code_round]
  omega

theorem readoutFlip_prepZ (z : V → F2) (r : Fin (T + 1)) (b : Fin S.nZ)
    (τ : SinglePauliType) :
    readoutFlip (S := S) z (.prepZ r b τ) = 0 := by
  rw [readoutFlip_eq]
  simp [mechPauli, mechRo, toPauli_x_dotProduct, readoutRegion_zb]

theorem readoutFlip_roZ (z : V → F2) (r : Fin (T + 1)) (b : Fin S.nZ) :
    readoutFlip (S := S) z (.roZ r b) = 0 := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, GenPauli.one_x, zero_dotProduct, zero_add,
    sum_smul_mF_dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Pi.single_apply, ite_eq_right (fun h => by simpa using mIdx_injective h), mul_zero]

theorem readoutFlip_roF (z : V → F2) (q : V) :
    readoutFlip (S := S) (T := T) z (.roF q) = z q := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, GenPauli.one_x, zero_dotProduct, zero_add,
    sum_smul_mF_dotProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    rw [Pi.single_apply, ite_eq_right (fun h => hq' (by simpa using mIdx_injective h)),
      mul_zero]
  · simp

end CSSExtraction
