/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Extraction
import FTQCLean.FT.CircuitMemory.Faults

/-!
# Faults, detectors and readout flips of time-varying extraction circuits

The fault mechanisms `CSSExtraction.Mech` and the measurement labels `CSSExtraction.MLabel` depend
only on the layout (`FT/CircuitMemory/Faults.lean`); the Paulis of the gate faults act on the data
qubits of the current round.

The detectors compare consecutive outcomes of each `Z`-check, as in the fixed case, except for a
set `E` of excluded comparisons (`detRowE`): those whose outcomes are random, for instance the
first outcome of a check that appears in the middle of the circuit, or the last outcome of a check
that disappears. A check that is idle in two consecutive rounds gives the trivial comparison of
two fresh ancillas. The observables are arbitrary measurement masks: a logical
gadget is correct when the *joint* law of its logical outcomes is the ideal one, for lattice
surgery the outcome of the logical measurement together with the logical readouts of the patches
afterwards.

## Main definitions

* `TVExtraction.faultModelT`, `TVExtraction.detRowE`.
* `TVExtraction.detectorsTM`, `TVExtraction.memDemTM`: the detectors and the detector error model
  with a family of observables; `TVExtraction.detectorsT`, `TVExtraction.memDemT`: with one.

## Main results

* `TVExtraction.readoutFlip_idle` … `readoutFlip_roF`: the flips of a final-readout parity.
-/

open Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V]

theorem slotInstr_mlabel (ℓ : MLabel V S.sh T) :
    slotInstr (S := S) ℓ.slot = .mpp (Pauli.Z ℓ.qubit) := by
  rcases ℓ with ⟨r, b⟩ | q <;> rfl

variable [Fintype V]

theorem code_mlabel_lt (ℓ : MLabel V S.sh T) : code ℓ.slot < (circT S).length := by
  rw [length_circT]; exact code_lt _

theorem exists_mIdx (ℓ : MLabel V S.sh T) :
    ∃ m : Fin (circT S).numMeas, ((circT S).measStep m).val = code ℓ.slot ∧
      (circT S).measPauli m = Pauli.Z ℓ.qubit := by
  obtain ⟨m, hm, hP⟩ := exists_measStep_eq (circT S) (k := ⟨code ℓ.slot, code_mlabel_lt ℓ⟩)
    (P := Pauli.Z ℓ.qubit) (by simp only [getElem_circT_code, slotInstr_mlabel])
  exact ⟨m, congrArg Fin.val hm, hP⟩

/-- The measurement index of a `Z`-type measurement. -/
noncomputable def mIdx (ℓ : MLabel V S.sh T) : Fin (circT S).numMeas :=
  Classical.choose (exists_mIdx ℓ)

theorem measStep_mIdx (ℓ : MLabel V S.sh T) :
    ((circT S).measStep (mIdx ℓ)).val = code ℓ.slot :=
  (Classical.choose_spec (exists_mIdx ℓ)).1

theorem measPauli_mIdx (ℓ : MLabel V S.sh T) :
    (circT S).measPauli (mIdx ℓ) = Pauli.Z ℓ.qubit :=
  (Classical.choose_spec (exists_mIdx ℓ)).2

theorem mIdx_injective :
    Function.Injective (mIdx : MLabel V S.sh T → Fin (circT S).numMeas) := by
  intro ℓ ℓ' h
  have h1 := measStep_mIdx ℓ
  rw [h, measStep_mIdx] at h1
  exact MLabel.slot_injective (code_injective h1.symm)

/-- **Flip of a `Z`-type measurement.** -/
theorem pauliFlipVec_mIdx (s : Fin ((circT S).length + 1)) (E : Pauli (Qb V S.sh T))
    (ℓ : MLabel V S.sh T) :
    (circT S).pauliFlipVec s E (mIdx ℓ) =
      if s.val ≤ code ℓ.slot then
        E.x ⬝ᵥ (circT S).zR s.val (code ℓ.slot - s.val) (Pi.single ℓ.qubit 1)
      else 0 := by
  rw [pauliFlipVec_apply_of_ofZ (circT S) isZInstr_circT s E (mIdx ℓ)
    (v := Pi.single ℓ.qubit 1) (by rw [measPauli_mIdx]; rfl), measStep_mIdx]
  rfl

/-! ### The fault model -/

/-- The step at the start of round `r`. -/
def roundStep (r : Fin (T + 1)) : Fin ((circT S).length + 1) :=
  ⟨S.sh.K * r.val, by
    rw [length_circT, numSteps]
    have : S.sh.K * r.val ≤ S.sh.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt.le
    rw [Nat.mul_comm S.sh.K (T + 1)] at this
    omega⟩

/-- The step right after slot `σ`. -/
noncomputable def afterStep (σ : Slot V S.sh T) : Fin ((circT S).length + 1) :=
  ⟨code σ + 1, by rw [length_circT]; have := code_lt σ; omega⟩

/-- The injection step of a fault mechanism. -/
noncomputable def mechStep : Mech V S.sh.nX S.sh.nZ S.sh.W T → Fin ((circT S).length + 1)
  | .idle r _ _ => roundStep r
  | .xg r a k _ _ => afterStep (Sum.inl (r, Sum.inl (a, k)))
  | .zg r b k _ _ => afterStep (Sum.inl (r, Sum.inr (Sum.inl (b, k))))
  | .prepX r _ _ => roundStep r
  | .prepZ r _ _ => roundStep r
  | .roZ _ _ => 0
  | .roF _ => 0

/-- The Pauli operator of a fault mechanism. -/
def mechPauli : Mech V S.sh.nX S.sh.nZ S.sh.W T → Pauli (Qb V S.sh T)
  | .idle _ q τ => τ.toPauli (dq q)
  | .xg r a k τa τq =>
      optP τa (xa r a) * (match S.tX r a k with | some q => optP τq (dq q) | none => 1)
  | .zg r b k τq τb =>
      (match S.tZ r b k with | some q => optP τq (dq q) | none => 1) * optP τb (zb r b)
  | .prepX r a τ => τ.toPauli (xa r a)
  | .prepZ r b τ => τ.toPauli (zb r b)
  | .roZ _ _ => 1
  | .roF _ => 1

/-- The readout flips of a fault mechanism. -/
noncomputable def mechRo : Mech V S.sh.nX S.sh.nZ S.sh.W T → (Fin (circT S).numMeas → F2)
  | .roZ r b => Pi.single (mIdx (Sum.inl (r, b))) 1
  | .roF q => Pi.single (mIdx (Sum.inr q)) 1
  | _ => 0

variable (S) in
/-- **The circuit-level fault model** of the time-varying extraction circuit. -/
noncomputable def faultModelT : FaultModel (circT S) where
  Mech := Mech V S.sh.nX S.sh.nZ S.sh.W T
  step := mechStep
  pauli := mechPauli
  roFlip := mechRo

/-! ### Detectors -/

/-- The measurement mask of the `Z`-check ancilla `(r, b)`. -/
noncomputable def mZ (r : Fin (T + 1)) (b : Fin S.sh.nZ) : Fin (circT S).numMeas → F2 :=
  Pi.single (mIdx (Sum.inl (r, b))) 1

/-- The measurement mask of the final readout of `q`. -/
noncomputable def mF (q : V) : Fin (circT S).numMeas → F2 :=
  Pi.single (mIdx (Sum.inr q : MLabel V S.sh T)) 1

/-- The comparison masks: `(t, b)` for `t ≤ T` compares the outcome of `Z`-check `b` in round `t`
with the previous round (or with `+1` in round `0`); `(T + 1, b)` compares the last outcome with
the final readout parity on the last-round check. -/
noncomputable def detRow : Fin (T + 2) × Fin S.sh.nZ → Fin (circT S).numMeas → F2
  | (t, b) =>
      if h : t.val ≤ T then
        mZ ⟨t.val, by omega⟩ b + (if h' : 0 < t.val then mZ ⟨t.val - 1, by omega⟩ b else 0)
      else (∑ q, S.hZ (Fin.last T) b q • mF q) + mZ (Fin.last T) b

/-- The detector masks with the comparisons of `E` excluded. -/
noncomputable def detRowE (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (d : Fin (T + 2) × Fin S.sh.nZ) : Fin (circT S).numMeas → F2 :=
  if d ∈ E then 0 else detRow d

/-- The final readout parity on `z`. -/
noncomputable def obsRow (zL : V → F2) : Fin (circT S).numMeas → F2 :=
  ∑ q, zL q • mF q

variable (S) in
/-- The detectors (the comparisons outside `E`) and the observables `W`. -/
noncomputable def detectorsTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DetectorData (circT S) (Fin (T + 2) × Fin S.sh.nZ) O where
  det := Matrix.of fun d => detRowE E d
  obs := Matrix.of W

variable (S) in
/-- The detector error model with the observables `W`. -/
noncomputable def memDemTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DistProblem (Fin (T + 2) × Fin S.sh.nZ) O (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  dem (circT S) (detectorsTM S E W) (faultModelT S)

variable (S) in
/-- The detectors (the comparisons outside `E`) and the single observable `w`. -/
noncomputable abbrev detectorsT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (w : Fin (circT S).numMeas → F2) :
    DetectorData (circT S) (Fin (T + 2) × Fin S.sh.nZ) Unit :=
  detectorsTM S E fun _ => w

variable (S) in
/-- **The detector error model** of the time-varying extraction circuit, with one observable. -/
noncomputable abbrev memDemT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (w : Fin (circT S).numMeas → F2) :
    DistProblem (Fin (T + 2) × Fin S.sh.nZ) Unit (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  memDemTM S E fun _ => w

/-! ### Final readout parities -/

theorem sum_zAt_tX (z : V → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX) :
    ∑ k, zAt z (S.tX r a k) = S.hX r a ⬝ᵥ z := by
  simp only [TSched.hX, dotProduct, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases S.tX r a k with _ | q
  · simp [zAt]
  · simp [zAt]

/-- The pull-back of the final readout parity `Σ_q z q · M_q` to step `s`. -/
noncomputable def readoutRegion (z : V → F2) (s : ℕ) : Qb V S.sh T → F2 :=
  ∑ q, z q • (circT S).zR s (code (Sum.inr q : Slot V S.sh T) - s) (Pi.single (dq q) 1)

theorem readoutRegion_zb (z : V → F2) (s : ℕ) (r : Fin (T + 1)) (b : Fin S.sh.nZ) :
    readoutRegion (S := S) z s (zb r b) = 0 := by
  simp [readoutRegion, zR_circT_zb]

theorem readoutRegion_dq (z : V → F2) (s : ℕ) (q : V) :
    readoutRegion (S := S) z s (dq q) = z q := by
  simp only [readoutRegion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zR_circT_dq]
  have hzb : ∀ q₀ (r : Fin (T + 1)) (b : Fin S.sh.nZ),
      (Pi.single (dq q₀) 1 : Qb V S.sh T → F2) (zb r b) = 0 := fun _ _ _ => by simp
  simp only [hzb, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q₀ _ hq₀
    simp [Ne.symm hq₀]
  · simp

theorem readoutRegion_xa (z : V → F2) {s : ℕ} (hs : s ≤ (T + 1) * S.sh.K) (r : Fin (T + 1))
    (a : Fin S.sh.nX) :
    readoutRegion (S := S) z s (xa r a) =
      ∑ k, if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) then zAt z (S.tX r a k)
        else 0 := by
  simp only [readoutRegion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zR_circT_xa]
  have hxa : ∀ q₀, (Pi.single (dq q₀) 1 : Qb V S.sh T → F2) (xa r a) = 0 := fun _ => by simp
  simp only [hxa, zero_add]
  have hinner : ∀ q₀ k, (if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) ∧
      code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) <
        s + (code (Sum.inr q₀ : Slot V S.sh T) - s) then
      zAt (fun q => (circT S).zR (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1)
            (s + (code (Sum.inr q₀ : Slot V S.sh T) - s) -
              code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) - 1)
            (Pi.single (dq q₀) 1) (dq q)) (S.tX r a k) else 0) =
      if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) then
        (if S.tX r a k = some q₀ then 1 else 0) else 0 := by
    intro q₀ k
    have hlt : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) <
        s + (code (Sum.inr q₀ : Slot V S.sh T) - s) := by
      have h1 : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) <
          code (Sum.inr q₀ : Slot V S.sh T) :=
        code_round_lt_code_fin r _ q₀
      have h2 := le_code_fin_of_le (S := S.sh) (T := T) hs q₀
      omega
    by_cases hs' : s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T)
    · rw [ite_eq_left ⟨hs', hlt⟩, ite_eq_left hs']
      rcases S.tX r a k with _ | q
      · simp
      · simp only [zR_circT_dq]
        have hzb : ∀ (r : Fin (T + 1)) (b : Fin S.sh.nZ),
            (Pi.single (dq q₀) 1 : Qb V S.sh T → F2) (zb r b) = 0 := fun _ _ => by simp
        simp only [hzb, ite_self, Finset.sum_const_zero, add_zero]
        by_cases hq : q = q₀
        · subst hq; simp
        · simp [hq]
    · rw [ite_eq_right (fun h => hs' h.1), ite_eq_right hs']
  rw [Finset.sum_congr rfl fun q₀ _ => by rw [Finset.sum_congr rfl fun k _ => hinner q₀ k]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hs' : s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T)
  · simp only [hs', ite_true, mul_ite, mul_one, mul_zero]
    rcases S.tX r a k with _ | q
    · simp [zAt]
    · simp [zAt]
  · simp only [hs', ite_false, mul_zero, Finset.sum_const_zero]

theorem mechStep_le (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (mechStep (S := S) μ).val ≤ (T + 1) * S.sh.K := by
  have hround : ∀ (r : Fin (T + 1)) (o : RSlot S.sh),
      code (Sum.inl (r, o) : Slot V S.sh T) + 1 ≤ (T + 1) * S.sh.K := by
    intro r o
    rw [code_round]
    have h1 := off_lt o
    have h2 : S.sh.K * (r.val + 1) ≤ S.sh.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt
    rw [Nat.mul_succ] at h2
    rw [Nat.mul_comm (T + 1)]
    omega
  have hr : ∀ r : Fin (T + 1), S.sh.K * r.val ≤ (T + 1) * S.sh.K := fun r => by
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
noncomputable def readoutFlip (z : V → F2) (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) : F2 :=
  (∑ q, z q • (mF q : Fin (circT S).numMeas → F2)) ⬝ᵥ (faultModelT S).flipVec μ

theorem sum_smul_mF_dotProduct (z : V → F2) (w : Fin (circT S).numMeas → F2) :
    (∑ q, z q • (mF q : Fin (circT S).numMeas → F2)) ⬝ᵥ w =
      ∑ q, z q * w (mIdx (Sum.inr q)) := by
  simp only [sum_dotProduct, smul_dotProduct, mF, single_dotProduct, one_mul, smul_eq_mul]

theorem readoutFlip_eq (z : V → F2) (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    readoutFlip (S := S) z μ = (mechPauli μ).x ⬝ᵥ readoutRegion z (mechStep μ).val +
      (∑ q, z q • (mF q : Fin (circT S).numMeas → F2)) ⬝ᵥ mechRo μ := by
  change (∑ q, z q • (mF q : Fin (circT S).numMeas → F2)) ⬝ᵥ
      ((circT S).pauliFlipVec (mechStep μ) (mechPauli μ) + mechRo μ) = _
  rw [dotProduct_add]
  congr 1
  rw [sum_smul_mF_dotProduct]
  simp only [readoutRegion, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pauliFlipVec_mIdx, ite_eq_left (show (mechStep (S := S) μ).val ≤
    code (MLabel.slot (Sum.inr q : MLabel V S.sh T)) from le_code_fin_of_le (mechStep_le μ) q)]
  rfl

theorem readoutFlip_idle (z : V → F2) (r : Fin (T + 1)) (q : V) (τ : SinglePauliType) :
    readoutFlip (S := S) z (.idle r q τ) = xBit τ * z q := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rw [readoutRegion_dq z]

/-- The ordered hook flip of a time-varying `X`-check on the readout parity on `z`. -/
def hookFlipT (S : TSched V T) (r : Fin (T + 1)) (z : V → F2) (a : Fin S.sh.nX) (k : Fin S.sh.W)
    (u v : F2) : F2 :=
  u * (∑ k', if k < k' then zAt z (S.tX r a k') else 0) + v * zAt z (S.tX r a k)

/-- The flip of a final readout parity by an `X`-check gate fault is its hook flip. -/
theorem readoutFlip_xg (z : V → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX) (k : Fin S.sh.W)
    (τa τq : Option SinglePauliType) :
    readoutFlip (S := S) z (.xg r a k τa τq) = hookFlipT S r z a k (oxBit τa) (oxBit τq) := by
  rw [readoutFlip_eq, hookFlipT]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct]
  have hs := mechStep_le (S := S) (.xg r a k τa τq)
  rw [readoutRegion_xa z hs]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hiff : (mechStep (S := S) (.xg r a k τa τq)).val ≤
        code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T) ↔ k < k' := by
      simp only [mechStep, afterStep, code_round, off_xs]
      omega
    by_cases h : k < k'
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  · rcases S.tX r a k with _ | q
    · simp [zAt]
    · simp only [optP_x_dotProduct, zAt]
      rw [readoutRegion_dq z]

theorem readoutFlip_zg (z : V → F2) (r : Fin (T + 1)) (b : Fin S.sh.nZ) (k : Fin S.sh.W)
    (τq τb : Option SinglePauliType) :
    readoutFlip (S := S) z (.zg r b k τq τb) = oxBit τq * zAt z (S.tZ r b k) := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct, readoutRegion_zb, mul_zero]
  rcases S.tZ r b k with _ | q
  · simp [zAt]
  · simp only [optP_x_dotProduct, zAt]
    rw [readoutRegion_dq z]

theorem readoutFlip_prepX (z : V → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX)
    (τ : SinglePauliType) :
    readoutFlip (S := S) z (.prepX r a τ) = xBit τ * (S.hX r a ⬝ᵥ z) := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rw [readoutRegion_xa z (mechStep_le _), ← sum_zAt_tX]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left]
  simp only [mechStep, roundStep, code_round]
  omega

theorem readoutFlip_prepZ (z : V → F2) (r : Fin (T + 1)) (b : Fin S.sh.nZ)
    (τ : SinglePauliType) :
    readoutFlip (S := S) z (.prepZ r b τ) = 0 := by
  rw [readoutFlip_eq]
  simp [mechPauli, mechRo, toPauli_x_dotProduct, readoutRegion_zb]

theorem readoutFlip_roZ (z : V → F2) (r : Fin (T + 1)) (b : Fin S.sh.nZ) :
    readoutFlip (S := S) z (.roZ r b) = 0 := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, GenPauli.one_x, zero_dotProduct, zero_add,
    sum_smul_mF_dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Pi.single_apply, ite_eq_right (fun h => by simpa using mIdx_injective h), mul_zero]

theorem readoutFlip_roF (z : V → F2) (q : V) :
    readoutFlip (S := S) z (.roF q) = z q := by
  rw [readoutFlip_eq]
  simp only [mechPauli, mechRo, GenPauli.one_x, zero_dotProduct, zero_add,
    sum_smul_mF_dotProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    rw [Pi.single_apply, ite_eq_right (fun h => hq' (by simpa using mIdx_injective h)),
      mul_zero]
  · simp

end TVExtraction
