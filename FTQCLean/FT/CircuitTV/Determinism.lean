/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Memory
import FTQCLean.FT.CircuitMemory.Determinism

/-!
# Detecting regions and determinism for time-varying extraction circuits

A parity `w` of `Z`-type measurements back-propagates through the time-varying extraction circuit
`circT S` to a `Z`-type operator (`region`). At step `0` its data part is
`dReg w 0 = Σ_{r, b} w_{r b} · hZ r b + w_F`, and its part on the ancilla of `X`-check `a` of round
`r` is `hX r a ⬝ dReg w r`, where `dReg w r = Σ_{r' ≥ r, b} w_{r' b} · hZ r' b + w_F` is the data
region seen by the `X`-checks of round `r` (`region_zero_dq`, `region_zero_xa`). So `w` is
deterministic on the input state `stateCode A` (data with `X`-stabilizers `A`, `X`-ancillas in
`|+⟩`, `Z`-ancillas in `|0⟩`) as soon as `dReg w 0 ∈ A^⊥` and every `X`-check of every round `r`
is orthogonal to `dReg w r` (`deterministicCheck_of_dReg`).

For a comparison of two consecutive outcomes of a check whose support does not change, this is the
orthogonality of the checks within a round; for the first outcome of a check that appears in round
`t`, it asks the check to commute with all earlier `X`-checks and to lie in `A^⊥`.

## Main results

* `TVExtraction.isCommutingCheck_of_zSupp`, `TVExtraction.measHermitian_circT`.
* `TVExtraction.deterministicCheck_of_dReg`: **the determinism criterion**.
* `TVExtraction.detectorsT_isStateDeterministic`, with the criteria `detCond_detRow_zero`,
  `detCond_detRow_eq`, `detCond_detRow_start`, `detCond_detRow_last`, `detCond_obsRow`.
-/

open Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- A measurement mask is `Z`-supported if it only involves `Z`-type measurements. -/
def ZSupp (w : Fin (circT S).numMeas → F2) : Prop :=
  ∀ m, (∀ ℓ : MLabel V S.sh T, m ≠ mIdx ℓ) → w m = 0

/-- The detecting region at step `t` of a `Z`-supported mask `w`. -/
noncomputable def region (w : Fin (circT S).numMeas → F2) (t : ℕ) : Qb V S.sh T → F2 :=
  fun j => ∑ ℓ : MLabel V S.sh T, if t ≤ code ℓ.slot then
    w (mIdx ℓ) * (circT S).zR t (code ℓ.slot - t) (Pi.single ℓ.qubit 1) j else 0

/-- **The back-propagation of a `Z`-supported mask** is the `Z`-type operator on its region. -/
theorem backPropSympAt_eq_region {w : Fin (circT S).numMeas → F2} (hw : ZSupp w)
    (t : Fin ((circT S).length + 1)) :
    (circT S).backPropSympAt t w =
      (Pauli.ofZ (region w t.val) : Pauli (Qb V S.sh T)).toSymp := by
  have hsum : (circT S).backPropSympAt t w = ∑ ℓ : MLabel V S.sh T,
      if t.val ≤ code ℓ.slot then w (mIdx ℓ) • (Pauli.ofZ ((circT S).zR t.val
        (code ℓ.slot - t.val) (Pi.single ℓ.qubit 1)) : Pauli (Qb V S.sh T)).toSymp else 0 := by
    rw [backPropSympAt]
    refine (Fintype.sum_of_injective (mIdx : MLabel V S.sh T → Fin (circT S).numMeas)
      mIdx_injective _ _ ?_ ?_).symm
    · intro m hm
      rw [hw m (fun ℓ h => hm ⟨ℓ, h.symm⟩), zero_smul, ite_self]
    · intro ℓ
      rw [measStep_mIdx, measPauli_mIdx]
      split_ifs with h
      · congr 1
        rw [cliffordBetween_eq_cliffordAut _ h]
        exact (toSymp_cliffordAut_inv_ofZ _ (fun instr hi =>
          isZInstr_circT (S := S) instr
            (List.mem_of_mem_drop (List.mem_of_mem_take hi))) _).symm
      · rfl
  rw [hsum]
  funext j
  rw [Finset.sum_apply]
  rcases j with j | j
  · simp [GenPauli.toSymp_ofZ, ite_apply]
  · simp [GenPauli.toSymp_ofZ, ite_apply, region]

/-! ### Single-measurement regions -/

/-- The pull-back of `Z` on a `Z`-check ancilla, at a data qubit. -/
theorem zR_single_zb_dq (s n : ℕ) (r : Fin (T + 1)) (b : Fin S.sh.nZ) (q : V) :
    (circT S).zR s n (Pi.single (zb r b) 1) (dq q) =
      ∑ k : Fin S.sh.W, if s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) ∧
          code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) < s + n ∧
          S.tZ r b k = some q then 1 else 0 := by
  rw [zR_circT_dq]
  have h0 : (Pi.single (zb r b) 1 : Qb V S.sh T → F2) (dq q) = 0 := by simp
  rw [h0, zero_add, Finset.sum_eq_single r, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hb']
  · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ => ?_
    simp [hr']
  · simp

/-- The pull-back of `Z` on a data qubit, at a data qubit. -/
theorem zR_single_dq_dq (s n : ℕ) (q₀ q : V) :
    (circT S).zR s n (Pi.single (dq q₀) 1) (dq q) = if q = q₀ then 1 else 0 := by
  rw [zR_circT_dq]
  simp [Pi.single_apply]

/-- The step-`0` region of a `Z`-check readout at a data qubit is the check. -/
theorem zR_zero_zm_dq (r : Fin (T + 1)) (b : Fin S.sh.nZ) (q : V) :
    (circT S).zR 0 (code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S.sh T))
      (Pi.single (zb r b) 1) (dq q) = S.hZ r b q := by
  rw [zR_single_zb_dq, TSched.hZ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := code_zs_lt_code_zm (V := V) (T := T) r b k
  by_cases hq : S.tZ r b k = some q
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega, hq⟩, ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]

/-- **The step-`0` region of a `Z`-check readout at an `X`-check ancilla**: the overlap of the
`X`-check with the `Z`-check, for the `X`-checks of the same or earlier rounds. -/
theorem zR_zero_zm_xa (r r' : Fin (T + 1)) (b : Fin S.sh.nZ) (a : Fin S.sh.nX) :
    (circT S).zR 0 (code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S.sh T))
      (Pi.single (zb r b) 1) (xa r' a) = if r' ≤ r then S.hX r' a ⬝ᵥ S.hZ r b else 0 := by
  rw [zR_circT_xa]
  have h0 : (Pi.single (zb r b) 1 : Qb V S.sh T → F2) (xa r' a) = 0 := by simp
  rw [h0, zero_add]
  by_cases hr : r' ≤ r
  · rw [ite_eq_left hr, ← sum_zAt_tX]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left ⟨Nat.zero_le _, by
      rw [zero_add]; exact (code_xs_lt_code_zm_iff _ _ _ _ _).2 hr⟩]
    congr 1
    funext q
    rw [zR_single_zb_dq, TSched.hZ]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hlt := (code_xs_lt_code_zs_iff r r' a k b k').2 hr
    have hlt' := code_zs_lt_code_zm (V := V) (T := T) r b k'
    by_cases hq : S.tZ r b k' = some q
    · rw [ite_eq_left ⟨by omega, by omega, hq⟩, ite_eq_left hq]
    · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    rw [zero_add] at h
    exact hr ((code_xs_lt_code_zm_iff _ _ _ _ _).1 h)

/-- The step-`0` region of the final readout of `q₀` at an `X`-check ancilla is `hX r a q₀`. -/
theorem zR_zero_fin_xa (q₀ : V) (r : Fin (T + 1)) (a : Fin S.sh.nX) :
    (circT S).zR 0 (code (Sum.inr q₀ : Slot V S.sh T)) (Pi.single (dq q₀) 1) (xa r a) =
      S.hX r a q₀ := by
  rw [zR_circT_xa]
  have h0 : (Pi.single (dq q₀) 1 : Qb V S.sh T → F2) (xa r a) = 0 := by simp
  rw [h0, zero_add, TSched.hX]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left ⟨Nat.zero_le _, by rw [zero_add]; exact code_round_lt_code_fin _ _ _⟩]
  simp only [zR_single_dq_dq]
  rcases S.tX r a k with _ | q
  · simp
  · simp only [zAt_some, Option.some.injEq]

/-! ### Measured Paulis and commuting checks -/

/-- Every measurement is either an `X`-check ancilla readout or a `Z`-type measurement. -/
theorem measPauli_cases (m : Fin (circT S).numMeas) :
    (∃ r a, ((circT S).measStep m).val =
        code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) : Slot V S.sh T) ∧
        (circT S).measPauli m = Pauli.X (xa r a)) ∨
      ∃ ℓ : MLabel V S.sh T, m = mIdx ℓ := by
  have hget := getElem_measStep (circT S) m
  obtain ⟨σ, hσ, hinstr⟩ := exists_code_eq ((circT S).measStep m).val
    ((circT S).measStep m).isLt
  rw [hinstr] at hget
  have hmIdx : ∀ ℓ : MLabel V S.sh T, ℓ.slot = σ → m = mIdx ℓ := by
    intro ℓ hℓ
    refine measStep_injective _ (Fin.ext ?_)
    rw [measStep_mIdx, hℓ, hσ]
  rcases σ with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · exfalso
    simp only [slotInstr] at hget
    split at hget <;> cases hget
  · exfalso
    simp only [slotInstr] at hget
    split at hget <;> cases hget
  · left
    simp only [slotInstr, CircuitInstr.mpp.injEq] at hget
    exact ⟨r, a, hσ.symm, hget.symm⟩
  · exact Or.inr ⟨Sum.inl (r, b), hmIdx _ rfl⟩
  · exact Or.inr ⟨Sum.inr q, hmIdx _ rfl⟩

/-- **Every measurement of the circuit is Hermitian.** -/
theorem measHermitian_circT : MeasHermitian (circT S) := by
  rw [measHermitian_iff]
  intro m
  rcases measPauli_cases m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
  · rw [hP]; exact Pauli.isHermitian_X _
  · rw [measPauli_mIdx]; exact Pauli.isHermitian_Z _

/-- **Every `Z`-supported mask is a commuting check.** -/
theorem isCommutingCheck_of_zSupp {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) :
    IsCommutingCheck (circT S) w := by
  rw [isCommutingCheck_iff_backPropSympAt]
  intro m
  rw [backPropSympAt_eq_region hw]
  rcases measPauli_cases m with ⟨r, a, hstep, hP⟩ | ⟨ℓ, rfl⟩
  · rw [hP]
    simp only [GenPauli.toSymp_ofZ, GenPauli.X_def, GenPauli.toSymp_ofX, Symp.form_mk,
      dotProduct_single, mul_one, zero_dotProduct, sub_zero]
    simp only [region, Fin.val_succ, hstep]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    split_ifs with h
    · rw [zR_circT_xa, single_qubit_xa, zero_add, Finset.sum_eq_zero, mul_zero]
      intro k _
      rw [ite_eq_right]
      rintro ⟨h', -⟩
      have := code_xs_lt_code_xm (V := V) (T := T) r a k
      omega
    · rfl
  · rw [measPauli_mIdx]
    simp [GenPauli.toSymp_ofZ, GenPauli.Z_def, Symp.form_mk]

/-! ### The determinism criterion -/

/-- The final-readout part of a mask. -/
noncomputable def finPart (w : Fin (circT S).numMeas → F2) : V → F2 :=
  fun q => w (mIdx (Sum.inr q))

/-- The data region of `w` seen by the `X`-checks of round `r`: the checks of the rounds `≥ r`
used by `w`, and its final-readout part. -/
noncomputable def dReg (w : Fin (circT S).numMeas → F2) (r : ℕ) : V → F2 :=
  (∑ r' : Fin (T + 1), ∑ b,
    (if r ≤ r'.val then w (mIdx (Sum.inl (r', b))) else 0) • S.hZ r' b) + finPart w

/-- The step-`0` region on the data. -/
theorem region_zero_dq (w : Fin (circT S).numMeas → F2) (q : V) :
    region w 0 (dq q) = dReg w 0 q := by
  simp only [region, Nat.zero_le, ite_true, Nat.sub_zero, Fintype.sum_sum_type,
    Fintype.sum_prod_type, MLabel.slot, MLabel.qubit, zR_zero_zm_dq, zR_single_dq_dq, dReg,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finPart, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ]

/-- The step-`0` region on the `X`-check ancillas of round `r`: the overlap of the check with the
data region of round `r`. -/
theorem region_zero_xa (w : Fin (circT S).numMeas → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX) :
    region w 0 (xa r a) = S.hX r a ⬝ᵥ dReg w r.val := by
  simp only [region, Nat.zero_le, ite_true, Nat.sub_zero, Fintype.sum_sum_type,
    Fintype.sum_prod_type, MLabel.slot, MLabel.qubit, zR_zero_zm_xa, zR_zero_fin_xa, dReg,
    dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_ite, mul_zero]
  congr 1
  · refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : r ≤ r'
    · rw [ite_eq_left h, ite_eq_left (show r.val ≤ r'.val from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ r.val ≤ r'.val from h), zero_mul]
  · rw [dotProduct]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- **The determinism criterion**: a `Z`-supported mask is deterministic on `stateCode A` if its
step-`0` data region lies in `A^⊥` and the `X`-checks of every round are orthogonal to the data
region of that round. -/
theorem deterministicCheck_of_dReg (A : LinearCode F2 V) {w : Fin (circT S).numMeas → F2}
    (hw : ZSupp w) (h0 : dReg w 0 ∈ A.dual) (hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0) :
    DeterministicCheck (circT S) (stateCode (S := S.sh) (T := T) A) w := by
  rw [DeterministicCheck, ← backPropSympAt_zero, backPropSympAt_eq_region hw, stateCode,
    CSSCode.mem_hat_toStabCode]
  refine ⟨by simp [GenPauli.toSymp_ofZ], ?_⟩
  simp only [GenPauli.toSymp_ofZ, Symp.z_mk]
  refine LinearCode.mem_dual.2 fun x hx => ?_
  obtain ⟨hxA, hxz⟩ := hx
  rw [dotProduct_qb]
  simp only [Fin.val_zero, region_zero_dq, region_zero_xa, hX, hxz, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  exact LinearCode.mem_dual.1 h0 _ hxA

/-- The determinism condition on a mask. -/
def DetCond (A : LinearCode F2 V) (w : Fin (circT S).numMeas → F2) : Prop :=
  ZSupp w ∧ dReg w 0 ∈ A.dual ∧ ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0

/-! ### Masks -/

theorem mZ_apply_inr (r : Fin (T + 1)) (b : Fin S.sh.nZ) (q : V) :
    (mZ r b : Fin (circT S).numMeas → F2) (mIdx (Sum.inr q)) = 0 := by
  rw [mZ, Pi.single_apply, ite_eq_right (fun h => by simpa using mIdx_injective h)]

theorem mZ_apply_inl (r r' : Fin (T + 1)) (b b' : Fin S.sh.nZ) :
    (mZ r b : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r', b'))) =
      if r' = r ∧ b' = b then 1 else 0 := by
  rw [mZ, Pi.single_apply]
  by_cases h : r' = r ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right (fun h' => h (by simpa using mIdx_injective h')), ite_eq_right h]

theorem mF_apply_inr (q q' : V) :
    (mF q : Fin (circT S).numMeas → F2) (mIdx (Sum.inr q')) = if q' = q then 1 else 0 := by
  rw [mF, Pi.single_apply]
  by_cases h : q' = q
  · simp [h]
  · rw [ite_eq_right (fun h' => h (by simpa using mIdx_injective h')), ite_eq_right h]

theorem mF_apply_inl (q : V) (r : Fin (T + 1)) (b : Fin S.sh.nZ) :
    (mF q : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b))) = 0 := by
  rw [mF, Pi.single_apply, ite_eq_right (fun h => by simpa using mIdx_injective h)]

theorem zSupp_mZ (r : Fin (T + 1)) (b : Fin S.sh.nZ) :
    ZSupp (mZ r b : Fin (circT S).numMeas → F2) := fun m hm => by
  rw [mZ, Pi.single_apply, ite_eq_right (hm _)]

theorem zSupp_mF (q : V) : ZSupp (mF q : Fin (circT S).numMeas → F2) := fun m hm => by
  rw [mF, Pi.single_apply, ite_eq_right (hm _)]

theorem ZSupp.add {w w' : Fin (circT S).numMeas → F2} (hw : ZSupp w) (hw' : ZSupp w') :
    ZSupp (w + w') := fun m hm => by rw [Pi.add_apply, hw m hm, hw' m hm, add_zero]

theorem ZSupp.smul {w : Fin (circT S).numMeas → F2} (c : F2) (hw : ZSupp w) :
    ZSupp (c • w) := fun m hm => by rw [Pi.smul_apply, hw m hm, smul_zero]

theorem ZSupp.sum {ι : Type*} (s : Finset ι) {w : ι → Fin (circT S).numMeas → F2}
    (hw : ∀ i ∈ s, ZSupp (w i)) : ZSupp (∑ i ∈ s, w i) := fun m hm => by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hw i hi m hm

theorem zSupp_zero : ZSupp (0 : Fin (circT S).numMeas → F2) := fun _ _ => rfl

theorem zSupp_detRow (d : Fin (T + 2) × Fin S.sh.nZ) :
    ZSupp (detRow d : Fin (circT S).numMeas → F2) := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs
  · exact (zSupp_mZ _ _).add (zSupp_mZ _ _)
  · exact (zSupp_mZ _ _).add zSupp_zero
  · exact (ZSupp.sum _ fun q _ => (zSupp_mF q).smul _).add (zSupp_mZ _ _)

theorem zSupp_detRowE (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (d : Fin (T + 2) × Fin S.sh.nZ) :
    ZSupp (detRowE E d : Fin (circT S).numMeas → F2) := by
  unfold detRowE
  split_ifs
  · exact zSupp_zero
  · exact zSupp_detRow d

theorem zSupp_obsRow (zL : V → F2) : ZSupp (obsRow zL : Fin (circT S).numMeas → F2) :=
  ZSupp.sum _ fun q _ => (zSupp_mF q).smul _

/-! ### Data regions of masks -/

theorem dReg_add (w w' : Fin (circT S).numMeas → F2) (r : ℕ) :
    dReg (w + w') r = dReg w r + dReg w' r := by
  have hF : finPart (w + w') = finPart w + finPart w' := rfl
  simp only [dReg, hF, Pi.add_apply, ite_add_zero, add_smul, Finset.sum_add_distrib]
  abel

theorem dReg_smul (c : F2) (w : Fin (circT S).numMeas → F2) (r : ℕ) :
    dReg (c • w) r = c • dReg w r := by
  have hF : finPart (c • w) = c • finPart w := rfl
  simp only [dReg, hF, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem dReg_zero (r : ℕ) : dReg (0 : Fin (circT S).numMeas → F2) r = 0 := by
  simp only [dReg, Pi.zero_apply, ite_self, zero_smul, Finset.sum_const_zero, zero_add]
  rfl

theorem dReg_sum {ι : Type*} (s : Finset ι) (w : ι → Fin (circT S).numMeas → F2) (r : ℕ) :
    dReg (∑ i ∈ s, w i) r = ∑ i ∈ s, dReg (w i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dReg_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dReg_add, ih]

theorem dReg_mZ (r₀ : Fin (T + 1)) (b₀ : Fin S.sh.nZ) (r : ℕ) :
    dReg (mZ r₀ b₀ : Fin (circT S).numMeas → F2) r = if r ≤ r₀.val then S.hZ r₀ b₀ else 0 := by
  have hF : finPart (mZ r₀ b₀ : Fin (circT S).numMeas → F2) = 0 := by
    funext q; exact mZ_apply_inr r₀ b₀ q
  simp only [dReg, hF, add_zero, mZ_apply_inl]
  rw [Finset.sum_eq_single r₀, Finset.sum_eq_single b₀]
  · simp only [and_self, ite_true]
    split_ifs <;> simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hr']
  · simp

theorem dReg_mF (q₀ : V) (r : ℕ) :
    dReg (mF q₀ : Fin (circT S).numMeas → F2) r = Pi.single q₀ 1 := by
  simp only [dReg, mF_apply_inl, ite_self, zero_smul, Finset.sum_const_zero, zero_add]
  funext q
  simp only [finPart, mF_apply_inr, Pi.single_apply]

theorem dReg_obsRow (zL : V → F2) (r : ℕ) :
    dReg (obsRow zL : Fin (circT S).numMeas → F2) r = zL := by
  rw [obsRow, dReg_sum]
  simp only [dReg_smul, dReg_mF]
  funext q
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Determinism of the detectors -/

/-- **The detectors and the observable are deterministic** if every comparison outside `E` and the
observable satisfy the determinism condition. -/
theorem detectorsT_isStateDeterministic (A : LinearCode F2 V)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (w : Fin (circT S).numMeas → F2)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2)) (hw : DetCond A w) :
    (detectorsT S E w).IsStateDeterministic (stateCode (S := S.sh) (T := T) A) := by
  refine ⟨fun d => ?_, fun _ => deterministicCheck_of_dReg A hw.1 hw.2.1 hw.2.2⟩
  change DeterministicCheck (circT S) _ (detRowE E d)
  unfold detRowE
  split_ifs with hd
  · exact deterministicCheck_of_dReg A zSupp_zero (by rw [dReg_zero]; exact A.dual.zero_mem)
      (fun r a => by rw [dReg_zero]; exact dotProduct_zero _)
  · obtain ⟨h1, h2, h3⟩ := hdet d hd
    exact deterministicCheck_of_dReg A h1 h2 h3

theorem isCommutingCheck_detT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (w : Fin (circT S).numMeas → F2) (d : Fin (T + 2) × Fin S.sh.nZ) :
    IsCommutingCheck (circT S) ((detectorsT S E w).det.row d) :=
  isCommutingCheck_of_zSupp (zSupp_detRowE E d)

theorem isCommutingCheck_obsT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (o : Unit) :
    IsCommutingCheck (circT S) ((detectorsT S E w).obs.row o) :=
  isCommutingCheck_of_zSupp hw

/-- The first comparison of a check is deterministic if the check lies in `A^⊥` and commutes with
the `X`-checks of round `0`. -/
theorem detCond_detRow_zero (A : LinearCode F2 V) (b : Fin S.sh.nZ)
    (hA : S.hZ 0 b ∈ A.dual) (hX : ∀ a, S.hX 0 a ⬝ᵥ S.hZ 0 b = 0) :
    DetCond A (detRow ((0 : Fin (T + 2)), b) : Fin (circT S).numMeas → F2) := by
  have hrow : (detRow ((0 : Fin (T + 2)), b) : Fin (circT S).numMeas → F2) = mZ 0 b := by
    simp [detRow]
  rw [hrow]
  refine ⟨zSupp_mZ _ _, ?_, fun r a => ?_⟩
  · rw [dReg_mZ, ite_eq_left (Nat.zero_le _)]; exact hA
  · rw [dReg_mZ]
    split_ifs with h
    · have : r = 0 := Fin.ext (by simpa using h)
      subst this; exact hX a
    · exact dotProduct_zero _

/-- A comparison of two consecutive outcomes of a check whose support does not change is
deterministic if the check commutes with the `X`-checks of its round. -/
theorem detCond_detRow_eq (A : LinearCode F2 V) (t : ℕ) (ht : t + 1 ≤ T) (b : Fin S.sh.nZ)
    (heq : S.hZ ⟨t + 1, by omega⟩ b = S.hZ ⟨t, by omega⟩ b)
    (hX : ∀ a, S.hX ⟨t + 1, by omega⟩ a ⬝ᵥ S.hZ ⟨t + 1, by omega⟩ b = 0) :
    DetCond A (detRow (⟨t + 1, by omega⟩, b) : Fin (circT S).numMeas → F2) := by
  have hrow : (detRow (⟨t + 1, by omega⟩, b) : Fin (circT S).numMeas → F2) =
      mZ ⟨t + 1, by omega⟩ b + mZ ⟨t, by omega⟩ b := by
    simp [detRow, show t + 1 ≤ T from ht]
  rw [hrow]
  refine ⟨(zSupp_mZ _ _).add (zSupp_mZ _ _), ?_, fun r a => ?_⟩
  · rw [dReg_add, dReg_mZ, dReg_mZ, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
      heq, F2.vec_add_self]
    exact A.dual.zero_mem
  · rw [dReg_add, dReg_mZ, dReg_mZ]
    simp only
    by_cases h1 : r.val ≤ t
    · rw [ite_eq_left (by omega), ite_eq_left h1, heq, F2.vec_add_self]
      exact dotProduct_zero _
    · by_cases h2 : r.val ≤ t + 1
      · rw [ite_eq_left h2, ite_eq_right h1, add_zero]
        have : r = ⟨t + 1, by omega⟩ := Fin.ext (by change r.val = t + 1; omega)
        rw [this]
        exact hX a
      · rw [ite_eq_right h2, ite_eq_right h1, add_zero]
        exact dotProduct_zero _

/-- The first comparison of a check that appears in round `t + 1` (idle in round `t`) is
deterministic if the check lies in `A^⊥` and commutes with all `X`-checks up to round `t + 1`. -/
theorem detCond_detRow_start (A : LinearCode F2 V) (t : ℕ) (ht : t + 1 ≤ T) (b : Fin S.sh.nZ)
    (h0 : S.hZ ⟨t, by omega⟩ b = 0) (hA : S.hZ ⟨t + 1, by omega⟩ b ∈ A.dual)
    (hX : ∀ r a, r.val ≤ t + 1 → S.hX r a ⬝ᵥ S.hZ ⟨t + 1, by omega⟩ b = 0) :
    DetCond A (detRow (⟨t + 1, by omega⟩, b) : Fin (circT S).numMeas → F2) := by
  have hrow : (detRow (⟨t + 1, by omega⟩, b) : Fin (circT S).numMeas → F2) =
      mZ ⟨t + 1, by omega⟩ b + mZ ⟨t, by omega⟩ b := by
    simp [detRow, show t + 1 ≤ T from ht]
  rw [hrow]
  refine ⟨(zSupp_mZ _ _).add (zSupp_mZ _ _), ?_, fun r a => ?_⟩
  · rw [dReg_add, dReg_mZ, dReg_mZ, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
      h0, add_zero]
    exact hA
  · rw [dReg_add, dReg_mZ, dReg_mZ, h0]
    simp only [ite_self, add_zero]
    split_ifs with h
    · exact hX r a h
    · exact dotProduct_zero _

/-- The last comparison of every check (with the final readout) is deterministic. -/
theorem detCond_detRow_last (A : LinearCode F2 V) (b : Fin S.sh.nZ) :
    DetCond A (detRow (Fin.last (T + 1), b) : Fin (circT S).numMeas → F2) := by
  have hrow : (detRow (Fin.last (T + 1), b) : Fin (circT S).numMeas → F2) =
      obsRow (S.hZ (Fin.last T) b) + mZ (Fin.last T) b := by
    simp [detRow, obsRow]
  rw [hrow]
  have hd : ∀ r : Fin (T + 1), dReg (obsRow (S.hZ (Fin.last T) b) + mZ (Fin.last T) b :
      Fin (circT S).numMeas → F2) r.val = 0 := fun r => by
    rw [dReg_add, dReg_obsRow, dReg_mZ, ite_eq_left (by simp only [Fin.val_last]; omega),
      F2.vec_add_self]
  refine ⟨(zSupp_obsRow _).add (zSupp_mZ _ _), ?_, fun r a => ?_⟩
  · rw [show (0 : ℕ) = (0 : Fin (T + 1)).val from rfl, hd]; exact A.dual.zero_mem
  · rw [hd]; exact dotProduct_zero _

/-- A final-readout parity is deterministic if it commutes with the `X`-checks of every round and
lies in `A^⊥`. -/
theorem detCond_obsRow (A : LinearCode F2 V) (zL : V → F2) (hA : zL ∈ A.dual)
    (hX : ∀ r a, S.hX r a ⬝ᵥ zL = 0) :
    DetCond A (obsRow zL : Fin (circT S).numMeas → F2) :=
  ⟨zSupp_obsRow zL, by rw [dReg_obsRow]; exact hA, fun r a => by rw [dReg_obsRow]; exact hX r a⟩

end TVExtraction
