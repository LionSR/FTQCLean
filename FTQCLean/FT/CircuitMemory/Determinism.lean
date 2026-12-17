/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Memory
import FTQCLean.FT.Gadgets
import FTQCLean.Semantics.CircuitBridge

/-!
# Detecting regions of the circuit-level `Z`-memory

Every detector and the observable of the `Z`-memory (`FT/CircuitMemory/Memory.lean`) is a parity
of `Z`-type measurements: `Z`-check ancilla readouts and final data readouts. Such a parity
back-propagates through the extraction circuit to a `Z`-type operator, its *detecting region*
(`region`), because every gate of the circuit is a `CNOT` or a Pauli gate (`Circuit/ZBack.lean`).

* **Commuting checks.** A `Z`-type region commutes with every `Z`-type measurement. The only
  `X`-type measurements are the `X`-check ancilla readouts; the ancilla of `X`-check `a` in round
  `r` controls `CNOT`s only before its readout, so the region right after the readout vanishes on
  it. Hence every parity of `Z`-type measurements is a commuting check
  (`isCommutingCheck_of_zSupp`).
* **State determinism.** The input state has the data in a stabilizer state with `X`-stabilizer
  space `A`, every `X`-check ancilla in `|+⟩` and every `Z`-check ancilla in `|0⟩`
  (`stateCode A`). The region of a `Z`-check readout at step `0` is `Z` on the ancilla and on the
  check's support (`X`-ancilla components `hX a ⬝ hZ b = 0`); the region of a final readout of
  `q` is `Z_q` together with `Z` on every `X`-ancilla whose check contains `q`. So a parity is
  deterministic when its final-readout part `wF` commutes with every `X`-check and lies in `A^⊥`,
  and every `Z`-check lies in `A^⊥` (`deterministicCheck_of_zSupp`).

## Main results

* `CSSExtraction.backPropSympAt_eq_region`: the back-propagation of a `Z`-supported mask.
* `CSSExtraction.measHermitian_circ`: every measurement of the circuit is Hermitian.
* `CSSExtraction.isCommutingCheck_of_zSupp`: every `Z`-supported mask is a commuting check.
* `CSSExtraction.detectors_isStateDeterministic`: the detectors and the observable are
  deterministic on `stateCode A`.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- A measurement mask is `Z`-supported if it only involves `Z`-type measurements: `Z`-check
ancilla readouts and final data readouts. -/
def ZSupp (w : Fin (circ S T).numMeas → F2) : Prop :=
  ∀ m, (∀ ℓ : MLabel V S T, m ≠ mIdx ℓ) → w m = 0

/-- The detecting region at step `t` of a `Z`-supported mask `w`: the `Z`-type operator obtained
by pulling back every measurement of `w` at a step `≥ t` to step `t`. -/
noncomputable def region (w : Fin (circ S T).numMeas → F2) (t : ℕ) : Qb V S T → F2 :=
  fun j => ∑ ℓ : MLabel V S T, if t ≤ code ℓ.slot then
    w (mIdx ℓ) * (circ S T).zR t (code ℓ.slot - t) (Pi.single ℓ.qubit 1) j else 0

/-- **The back-propagation of a `Z`-supported mask** is the `Z`-type operator on its region. -/
theorem backPropSympAt_eq_region {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w)
    (t : Fin ((circ S T).length + 1)) :
    (circ S T).backPropSympAt t w = (Pauli.ofZ (region w t.val) : Pauli (Qb V S T)).toSymp := by
  have hsum : (circ S T).backPropSympAt t w = ∑ ℓ : MLabel V S T,
      if t.val ≤ code ℓ.slot then w (mIdx ℓ) • (Pauli.ofZ ((circ S T).zR t.val
        (code ℓ.slot - t.val) (Pi.single ℓ.qubit 1)) : Pauli (Qb V S T)).toSymp else 0 := by
    rw [backPropSympAt]
    refine (Fintype.sum_of_injective (mIdx : MLabel V S T → Fin (circ S T).numMeas) mIdx_injective
      _ _ ?_ ?_).symm
    · intro m hm
      rw [hw m (fun ℓ h => hm ⟨ℓ, h.symm⟩), zero_smul, ite_self]
    · intro ℓ
      rw [measStep_mIdx, measPauli_mIdx]
      split_ifs with h
      · congr 1
        rw [cliffordBetween_eq_cliffordAut _ h]
        exact (toSymp_cliffordAut_inv_ofZ _ (fun instr hi =>
          isZInstr_circ (S := S) (T := T) instr
            (List.mem_of_mem_drop (List.mem_of_mem_take hi))) _).symm
      · rfl
  rw [hsum]
  funext j
  rw [Finset.sum_apply]
  rcases j with j | j
  · simp [GenPauli.toSymp_ofZ, ite_apply]
  · simp [GenPauli.toSymp_ofZ, ite_apply, region]

/-! ### Single-measurement regions -/

omit [Fintype V] in
theorem single_qubit_xa (ℓ : MLabel V S T) (r : Fin (T + 1)) (a : Fin S.nX) :
    (Pi.single ℓ.qubit 1 : Qb V S T → F2) (xa r a) = 0 := by
  rcases ℓ with ⟨r', b'⟩ | q <;> simp [MLabel.qubit]

omit [Fintype V] in
theorem single_qubit_zb_inr (q : V) (r : Fin (T + 1)) (b : Fin S.nZ) :
    (Pi.single (MLabel.qubit (Sum.inr q : MLabel V S T)) 1 : Qb V S T → F2) (zb r b) = 0 := by
  simp [MLabel.qubit]

/-- The pull-back of `Z` on a `Z`-check ancilla, at a data qubit. -/
theorem zR_single_zb_dq (s n : ℕ) (r : Fin (T + 1)) (b : Fin S.nZ) (q : V) :
    (circ S T).zR s n (Pi.single (zb r b) 1) (dq q) =
      ∑ k : Fin S.W, if s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) ∧
          code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) < s + n ∧
          S.sZ b k = some q then 1 else 0 := by
  rw [zR_circ_dq]
  have h0 : (Pi.single (zb r b) 1 : Qb V S T → F2) (dq q) = 0 := by simp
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
    (circ S T).zR s n (Pi.single (dq q₀) 1) (dq q) = if q = q₀ then 1 else 0 := by
  rw [zR_circ_dq]
  simp [Pi.single_apply]

omit [DecidableEq V] in
theorem code_xs_lt_code_xm (r : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W) :
    code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) : Slot V S T) := by
  have := off_xs_lt (S := S) a k
  simp only [code_round, off_xm] at this ⊢
  omega

omit [DecidableEq V] in
theorem code_zs_lt_code_zm (r : Fin (T + 1)) (b : Fin S.nZ) (k : Fin S.W) :
    code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T) := by
  have := off_zs_lt (S := S) b k
  simp only [code_round, off_zm] at this ⊢
  omega

omit [DecidableEq V] in
/-- An `X`-slot of round `r'` precedes a `Z`-slot of round `r` iff `r' ≤ r`. -/
theorem code_xs_lt_code_zs_iff (r r' : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W)
    (b : Fin S.nZ) (k' : Fin S.W) :
    code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k'))) : Slot V S T) ↔ r' ≤ r := by
  have h1 := off_xs_lt (S := S) a k
  have h2 := off_zs_lt (S := S) b k'
  simp only [code_round]
  rw [lt_iff_of_off (off_lt _) (off_lt _), Fin.le_iff_val_le_val]
  simp only [off_zs] at h2 ⊢
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩

omit [DecidableEq V] in
/-- An `X`-slot of round `r'` precedes the readout of a `Z`-check of round `r` iff `r' ≤ r`. -/
theorem code_xs_lt_code_zm_iff (r r' : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W)
    (b : Fin S.nZ) :
    code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T) ↔ r' ≤ r := by
  have h1 := off_xs_lt (S := S) a k
  simp only [code_round]
  rw [lt_iff_of_off (off_lt _) (off_lt _), Fin.le_iff_val_le_val]
  simp only [off_zm]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩

/-- **The step-`0` region of a `Z`-check readout** at an `X`-check ancilla vanishes, since the
checks are orthogonal. -/
theorem zR_zero_zm_xa (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (r r' : Fin (T + 1))
    (b : Fin S.nZ) (a : Fin S.nX) :
    (circ S T).zR 0 (code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T))
      (Pi.single (zb r b) 1) (xa r' a) = 0 := by
  rw [zR_circ_xa]
  have h0 : (Pi.single (zb r b) 1 : Qb V S T → F2) (xa r' a) = 0 := by simp
  rw [h0, zero_add]
  by_cases hr : r' ≤ r
  · rw [← horth a b, ← sum_zAt_sX]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left ⟨Nat.zero_le _, by
      rw [zero_add]; exact (code_xs_lt_code_zm_iff _ _ _ _ _).2 hr⟩]
    congr 1
    funext q
    rw [zR_single_zb_dq, Sched.hZ]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hlt := (code_xs_lt_code_zs_iff r r' a k b k').2 hr
    have hlt' := code_zs_lt_code_zm (V := V) (T := T) r b k'
    have hlt'' := (code_xs_lt_code_zm_iff r r' a k b).2 hr
    by_cases hq : S.sZ b k' = some q
    · rw [ite_eq_left ⟨by omega, by omega, hq⟩, ite_eq_left hq]
    · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    rw [zero_add] at h
    exact hr ((code_xs_lt_code_zm_iff _ _ _ _ _).1 h)

/-- The step-`0` region of the final readout of `q₀` at an `X`-check ancilla is `hX a q₀`. -/
theorem zR_zero_fin_xa (q₀ : V) (r : Fin (T + 1)) (a : Fin S.nX) :
    (circ S T).zR 0 (code (Sum.inr q₀ : Slot V S T)) (Pi.single (dq q₀) 1) (xa r a) =
      S.hX a q₀ := by
  rw [zR_circ_xa]
  have h0 : (Pi.single (dq q₀) 1 : Qb V S T → F2) (xa r a) = 0 := by simp
  rw [h0, zero_add, Sched.hX]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left ⟨Nat.zero_le _, by rw [zero_add]; exact code_round_lt_code_fin _ _ _⟩]
  simp only [zR_single_dq_dq]
  rcases S.sX a k with _ | q
  · simp
  · simp only [zAt_some, Option.some.injEq]

/-! ### Measured Paulis -/

/-- Every measurement is either an `X`-check ancilla readout or a `Z`-type measurement. -/
theorem measPauli_cases (m : Fin (circ S T).numMeas) :
    (∃ r a, ((circ S T).measStep m).val =
        code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) : Slot V S T) ∧
        (circ S T).measPauli m = Pauli.X (xa r a)) ∨
      ∃ ℓ : MLabel V S T, m = mIdx ℓ := by
  have hget := getElem_measStep (circ S T) m
  obtain ⟨σ, hσ, hinstr⟩ := exists_code_eq ((circ S T).measStep m).val
    ((circ S T).measStep m).isLt
  rw [hinstr] at hget
  have hmIdx : ∀ ℓ : MLabel V S T, ℓ.slot = σ → m = mIdx ℓ := by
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

/-- **Every measurement of the memory circuit is Hermitian.** -/
theorem measHermitian_circ : MeasHermitian (circ S T) := by
  rw [measHermitian_iff]
  intro m
  rcases measPauli_cases m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
  · rw [hP]; exact Pauli.isHermitian_X _
  · rw [measPauli_mIdx]; exact Pauli.isHermitian_Z _

/-! ### Commuting checks -/

/-- **Every `Z`-supported mask is a commuting check.** -/
theorem isCommutingCheck_of_zSupp {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) :
    IsCommutingCheck (circ S T) w := by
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
    · rw [zR_circ_xa, single_qubit_xa, zero_add, Finset.sum_eq_zero, mul_zero]
      intro k _
      rw [ite_eq_right]
      rintro ⟨h', -⟩
      have := code_xs_lt_code_xm (V := V) (T := T) r a k
      omega
    · rfl
  · rw [measPauli_mIdx]
    simp [GenPauli.toSymp_ofZ, GenPauli.Z_def, Symp.form_mk]

/-! ### State determinism -/

/-- The `X`-stabilizer space of the input state: data in `A`, `Z`-check ancillas trivial (and
`X`-check ancillas arbitrary). -/
def inputCX (A : LinearCode F2 V) : LinearCode F2 (Qb V S T) where
  carrier := {x | (fun q => x (dq q)) ∈ A ∧ ∀ r b, x (zb r b) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨A.add_mem hx hy, fun r b => by simp [hx' r b, hy' r b]⟩
  zero_mem' := ⟨A.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨A.smul_mem c hx, fun r b => by simp [hx' r b]⟩

/-- The input code on the qubits of the memory circuit, with `X`-stabilizer space `inputCX A`. -/
def inputCSS (A : LinearCode F2 V) : CSSCode (Qb V S T) where
  C_X := inputCX A
  C_Z := ⊥
  orth := fun x _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- **The input state** of the memory experiment: the data in the stabilizer state with
`X`-stabilizer space `A` (and `Z`-stabilizer space `A^⊥`), every `X`-check ancilla in `|+⟩` and
every `Z`-check ancilla in `|0⟩`. -/
def stateCode (A : LinearCode F2 V) : StabCode (Qb V S T) :=
  (Gadget.steaneZeroCSS (inputCSS (S := S) (T := T) A)).toStabCode

/-- The final-readout part of a mask. -/
noncomputable def finPart (w : Fin (circ S T).numMeas → F2) : V → F2 :=
  fun q => w (mIdx (Sum.inr q))

omit [DecidableEq V] in
theorem dotProduct_qb (x y : Qb V S T → F2) :
    x ⬝ᵥ y = (∑ q, x (dq q) * y (dq q)) + ((∑ r, ∑ a, x (xa r a) * y (xa r a)) +
      ∑ r, ∑ b, x (zb r b) * y (zb r b)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- **A `Z`-supported mask is deterministic on the input state** if its final-readout part lies
in `A^⊥` and commutes with every `X`-check, and every `Z`-check lies in `A^⊥`. -/
theorem deterministicCheck_of_zSupp (A : LinearCode F2 V) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hZA : ∀ b, S.hZ b ∈ A.dual) {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w)
    (hFA : finPart w ∈ A.dual) (hFX : ∀ a, S.hX a ⬝ᵥ finPart w = 0) :
    DeterministicCheck (circ S T) (stateCode A) w := by
  rw [DeterministicCheck, ← backPropSympAt_zero, backPropSympAt_eq_region hw, stateCode,
    CSSCode.mem_hat_toStabCode]
  refine ⟨by simp [GenPauli.toSymp_ofZ], ?_⟩
  simp only [GenPauli.toSymp_ofZ, Symp.z_mk]
  refine LinearCode.mem_dual.2 fun x hx => ?_
  obtain ⟨hxA, hxz⟩ := hx
  -- expand the region as a sum over measurements
  have hreg : x ⬝ᵥ region w (0 : Fin ((circ S T).length + 1)).val = ∑ ℓ : MLabel V S T,
      w (mIdx ℓ) * (x ⬝ᵥ (circ S T).zR 0 (code ℓ.slot) (Pi.single ℓ.qubit 1)) := by
    simp only [region, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hreg, Fintype.sum_sum_type, Fintype.sum_prod_type]
  -- `Z`-check readouts contribute nothing
  have hzm : ∀ (r : Fin (T + 1)) (b : Fin S.nZ),
      x ⬝ᵥ (circ S T).zR 0 (code (MLabel.slot (Sum.inl (r, b) : MLabel V S T)))
        (Pi.single (MLabel.qubit (Sum.inl (r, b) : MLabel V S T)) 1) = 0 := by
    intro r b
    simp only [MLabel.slot, MLabel.qubit]
    rw [dotProduct_qb]
    have h1 : ∀ q, (circ S T).zR 0 (code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) :
        Slot V S T)) (Pi.single (zb r b) 1) (dq q) = S.hZ b q := by
      intro q
      rw [zR_single_zb_dq, Sched.hZ]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := code_zs_lt_code_zm (V := V) (T := T) r b k
      by_cases hq : S.sZ b k = some q
      · rw [ite_eq_left ⟨Nat.zero_le _, by omega, hq⟩, ite_eq_left hq]
      · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]
    simp only [h1, zR_zero_zm_xa horth, hxz, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
    exact LinearCode.mem_dual.1 (hZA b) _ hxA
  -- final readouts
  have hfin : ∀ q₀ : V,
      x ⬝ᵥ (circ S T).zR 0 (code (MLabel.slot (Sum.inr q₀ : MLabel V S T)))
        (Pi.single (MLabel.qubit (Sum.inr q₀ : MLabel V S T)) 1) =
        x (dq q₀) + ∑ r, ∑ a, x (xa r a) * S.hX a q₀ := by
    intro q₀
    simp only [MLabel.slot, MLabel.qubit]
    rw [dotProduct_qb]
    simp only [zR_single_dq_dq, zR_zero_fin_xa, zR_circ_zb, hxz, zero_mul,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [hzm, mul_zero, Finset.sum_const_zero, zero_add, hfin, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  have h1 : ∑ q, w (mIdx (Sum.inr q)) * x (dq q) = 0 := by
    have := LinearCode.mem_dual.1 hFA _ hxA
    rw [dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [finPart]
    ring
  have h2 : ∑ q, ∑ r, ∑ a, w (mIdx (Sum.inr q)) * (x (xa r a) * S.hX a q) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have := hFX a
    rw [dotProduct] at this
    calc ∑ q, w (mIdx (Sum.inr q)) * (x (xa r a) * S.hX a q) =
        x (xa r a) * ∑ q, S.hX a q * finPart w q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [finPart]
          ring
      _ = 0 := by rw [this, mul_zero]
  rw [h1, h2, add_zero]

/-! ### The detectors of the memory -/

theorem mZ_apply_inr (r : Fin (T + 1)) (b : Fin S.nZ) (q : V) :
    (mZ r b : Fin (circ S T).numMeas → F2) (mIdx (Sum.inr q)) = 0 := by
  rw [mZ, Pi.single_apply, ite_eq_right (fun h => by simpa using mIdx_injective h)]

theorem mF_apply_inr (q q' : V) :
    (mF q : Fin (circ S T).numMeas → F2) (mIdx (Sum.inr q')) = if q' = q then 1 else 0 := by
  rw [mF, Pi.single_apply]
  by_cases h : q' = q
  · simp [h]
  · rw [ite_eq_right (fun h' => h (by simpa using mIdx_injective h')), ite_eq_right h]

theorem zSupp_mZ (r : Fin (T + 1)) (b : Fin S.nZ) :
    ZSupp (mZ r b : Fin (circ S T).numMeas → F2) := fun m hm => by
  rw [mZ, Pi.single_apply, ite_eq_right (hm _)]

theorem zSupp_mF (q : V) : ZSupp (mF q : Fin (circ S T).numMeas → F2) := fun m hm => by
  rw [mF, Pi.single_apply, ite_eq_right (hm _)]

theorem ZSupp.add {w w' : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (hw' : ZSupp w') :
    ZSupp (w + w') := fun m hm => by rw [Pi.add_apply, hw m hm, hw' m hm, add_zero]

theorem ZSupp.smul {w : Fin (circ S T).numMeas → F2} (c : F2) (hw : ZSupp w) :
    ZSupp (c • w) := fun m hm => by rw [Pi.smul_apply, hw m hm, smul_zero]

theorem ZSupp.sum {ι : Type*} (s : Finset ι) {w : ι → Fin (circ S T).numMeas → F2}
    (hw : ∀ i ∈ s, ZSupp (w i)) : ZSupp (∑ i ∈ s, w i) := fun m hm => by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hw i hi m hm

theorem zSupp_zero : ZSupp (0 : Fin (circ S T).numMeas → F2) := fun _ _ => rfl

theorem zSupp_detRow (d : Fin (T + 2) × Fin S.nZ) :
    ZSupp (detRow d : Fin (circ S T).numMeas → F2) := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs
  · exact (zSupp_mZ _ _).add (zSupp_mZ _ _)
  · exact (zSupp_mZ _ _).add zSupp_zero
  · exact (ZSupp.sum _ fun q _ => (zSupp_mF q).smul _).add (zSupp_mZ _ _)

theorem zSupp_obsRow (zL : V → F2) : ZSupp (obsRow zL : Fin (circ S T).numMeas → F2) :=
  ZSupp.sum _ fun q _ => (zSupp_mF q).smul _

theorem finPart_smul_mF_sum (z : V → F2) :
    finPart (∑ q, z q • (mF q : Fin (circ S T).numMeas → F2)) = z := by
  funext q'
  simp [finPart, Finset.sum_apply, mF_apply_inr]

theorem finPart_detRow (d : Fin (T + 2) × Fin S.nZ) :
    finPart (detRow d : Fin (circ S T).numMeas → F2) =
      if d.1.val ≤ T then 0 else S.hZ d.2 := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs
  · funext q; simp [finPart, mZ_apply_inr]
  · funext q; simp [finPart, mZ_apply_inr]
  · funext q; simp [finPart, mZ_apply_inr, mF_apply_inr, Finset.sum_apply]

theorem finPart_obsRow (zL : V → F2) :
    finPart (obsRow zL : Fin (circ S T).numMeas → F2) = zL :=
  finPart_smul_mF_sum zL

/-- **The detectors and the observable of the circuit-level `Z`-memory are deterministic** on the
input state `stateCode A`, provided the `Z`-checks and `zL` lie in `A^⊥` and commute with every
`X`-check. -/
theorem detectors_isStateDeterministic (A : LinearCode F2 V) (zL : V → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) :
    (detectors S T zL).IsStateDeterministic (stateCode A) := by
  refine ⟨fun d => ?_, fun _ => ?_⟩
  · refine deterministicCheck_of_zSupp (w := detRow d) A horth hZA (zSupp_detRow d) ?_ ?_
    · rw [finPart_detRow]; split_ifs
      · exact A.dual.zero_mem
      · exact hZA _
    · intro a; rw [finPart_detRow]; split_ifs
      · exact dotProduct_zero _
      · exact horth _ _
  · refine deterministicCheck_of_zSupp (w := obsRow zL) A horth hZA (zSupp_obsRow zL) ?_ ?_
    · rw [finPart_obsRow]; exact hzLA
    · intro a; rw [finPart_obsRow]; exact hzL a

/-- Every detector of the memory is a commuting check. -/
theorem isCommutingCheck_det (zL : V → F2) (d : Fin (T + 2) × Fin S.nZ) :
    IsCommutingCheck (circ S T) ((detectors S T zL).det.row d) :=
  isCommutingCheck_of_zSupp (zSupp_detRow d)

/-- The observable of the memory is a commuting check. -/
theorem isCommutingCheck_obs (zL : V → F2) (o : Unit) :
    IsCommutingCheck (circ S T) ((detectors S T zL).obs.row o) :=
  isCommutingCheck_of_zSupp (zSupp_obsRow zL)

end CSSExtraction
