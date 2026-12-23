/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Determinism

/-!
# Regions of single measurements and the flips of `Z`-supported parities

The detecting region `region w s` of a `Z`-supported mask (`FT/CircuitMemory/Determinism.lean`)
is linear in `w`, so it is the sum of the regions `rho ℓ s` of the single `Z`-type measurements
`ℓ` in `w`. This file evaluates `rho ℓ s` on every qubit and expresses the flip of any
`Z`-supported parity under every fault mechanism through the region at the mechanism's step.

## Main results

* `CSSExtraction.region_add`, `region_smul`, `region_sum`, `region_single`: linearity.
* `CSSExtraction.rho_zm_zb`, `rho_zm_dq`, `rho_zm_xa`: the region of a `Z`-check readout: the
  ancilla; the data of the check not yet coupled; the `X`-ancillas of the same or earlier rounds
  through the remaining overlap with the check.
* `CSSExtraction.rho_fin_dq`, `rho_fin_zb`, `rho_fin_xa`: the region of a final readout.
* `CSSExtraction.flip_idle` … `flip_roF`: the flip of a `Z`-supported parity by each fault
  mechanism.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-! ### Linearity -/

theorem region_add (w w' : Fin (circ S T).numMeas → F2) (s : ℕ) :
    region (w + w') s = region w s + region w' s := by
  funext j
  simp only [region, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> ring

theorem region_smul (c : F2) (w : Fin (circ S T).numMeas → F2) (s : ℕ) :
    region (c • w) s = c • region w s := by
  funext j
  simp only [region, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> ring

theorem region_zero (s : ℕ) : region (0 : Fin (circ S T).numMeas → F2) s = 0 := by
  funext j
  simp [region]

theorem region_sum {ι : Type*} (u : Finset ι) (w : ι → Fin (circ S T).numMeas → F2) (s : ℕ) :
    region (∑ i ∈ u, w i) s = ∑ i ∈ u, region (w i) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [region_zero]
  | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, region_add, ih]

/-- The region at step `s` of the single `Z`-type measurement `ℓ`. -/
noncomputable def rho (ℓ : MLabel V S T) (s : ℕ) : Qb V S T → F2 :=
  fun j => if s ≤ code ℓ.slot then
    (circ S T).zR s (code ℓ.slot - s) (Pi.single ℓ.qubit 1) j else 0

theorem region_single (ℓ : MLabel V S T) (s : ℕ) :
    region (Pi.single (mIdx ℓ) 1) s = rho ℓ s := by
  funext j
  simp only [region, rho]
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro ℓ' _ h
    rw [Pi.single_apply, ite_eq_right (fun h' => h (mIdx_injective h')), zero_mul, ite_self]
  · simp

theorem region_mZ (r : Fin (T + 1)) (b : Fin S.nZ) (s : ℕ) :
    region (mZ r b) s = rho (Sum.inl (r, b)) s := region_single _ _

theorem region_mF (q : V) (s : ℕ) :
    region (mF q : Fin (circ S T).numMeas → F2) s = rho (Sum.inr q : MLabel V S T) s :=
  region_single _ _

/-! ### Regions of a `Z`-check readout -/

theorem rho_zm_zb (r : Fin (T + 1)) (b : Fin S.nZ) (s : ℕ) (r' : Fin (T + 1))
    (b' : Fin S.nZ) :
    rho (Sum.inl (r, b)) s (zb r' b') =
      if s ≤ code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T) ∧ r' = r ∧ b' = b
      then 1 else 0 := by
  simp only [rho, MLabel.slot, MLabel.qubit, zR_circ_zb]
  by_cases h : r' = r ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have hne : (zb r' b' : Qb V S T) ≠ zb r b := fun h' => h (by simpa using h')
    simp [hne, h]

theorem rho_zm_dq (r : Fin (T + 1)) (b : Fin S.nZ) (s : ℕ) (q : V) :
    rho (Sum.inl (r, b)) s (dq q) =
      ∑ k : Fin S.W, if s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) ∧
        S.sZ b k = some q then 1 else 0 := by
  simp only [rho]
  by_cases hs : s ≤ code (MLabel.slot (Sum.inl (r, b) : MLabel V S T))
  · rw [ite_eq_left hs]
    simp only [MLabel.slot, MLabel.qubit] at hs ⊢
    rw [zR_single_zb_dq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := code_zs_lt_code_zm (V := V) (T := T) r b k
    by_cases h : s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) ∧
        S.sZ b k = some q
    · rw [ite_eq_left ⟨h.1, by omega, h.2⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.2⟩), ite_eq_right h]
  · rw [ite_eq_right hs]
    simp only [MLabel.slot] at hs
    symm
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    rintro ⟨h1, -⟩
    exact hs (le_of_lt (lt_of_le_of_lt h1 (code_zs_lt_code_zm r b k)))

theorem rho_zm_xa (r : Fin (T + 1)) (b : Fin S.nZ) (s : ℕ) (r' : Fin (T + 1))
    (a : Fin S.nX) :
    rho (Sum.inl (r, b)) s (xa r' a) =
      if r' ≤ r then ∑ k : Fin S.W,
        (if s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) then
          zAt (S.hZ b) (S.sX a k) else 0) else 0 := by
  simp only [rho]
  have h0 : (Pi.single (zb r b) 1 : Qb V S T → F2) (xa r' a) = 0 := by simp
  by_cases hs : s ≤ code (MLabel.slot (Sum.inl (r, b) : MLabel V S T)) <;>
    by_cases hr : r' ≤ r
  · rw [ite_eq_left hs, ite_eq_left hr]
    simp only [MLabel.slot, MLabel.qubit] at hs ⊢
    rw [zR_circ_xa, h0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt := (code_xs_lt_code_zm_iff r r' a k b).2 hr
    by_cases hk : s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T)
    · rw [ite_eq_left ⟨hk, by omega⟩, ite_eq_left hk]
      congr 1
      funext q
      rw [zR_single_zb_dq, Sched.hZ]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have h1 := (code_xs_lt_code_zs_iff r r' a k b k').2 hr
      have h2 := code_zs_lt_code_zm (V := V) (T := T) r b k'
      by_cases hq : S.sZ b k' = some q
      · rw [ite_eq_left ⟨by omega, by omega, hq⟩, ite_eq_left hq]
      · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]
    · rw [ite_eq_right (fun h => hk h.1), ite_eq_right hk]
  · rw [ite_eq_left hs, ite_eq_right hr]
    simp only [MLabel.slot, MLabel.qubit] at hs ⊢
    rw [zR_circ_xa, h0, zero_add]
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    rintro ⟨-, h⟩
    exact hr ((code_xs_lt_code_zm_iff r r' a k b).1 (by omega))
  · rw [ite_eq_right hs, ite_eq_left hr]
    simp only [MLabel.slot] at hs
    symm
    refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hs ?_
    exact le_of_lt (lt_of_le_of_lt hk ((code_xs_lt_code_zm_iff r r' a k b).2 hr))
  · rw [ite_eq_right hs, ite_eq_right hr]

/-! ### Regions of a final readout -/

theorem rho_fin_dq (q₀ : V) {s : ℕ} (hs : s ≤ (T + 1) * S.K) (q : V) :
    rho (Sum.inr q₀ : MLabel V S T) s (dq q) = if q = q₀ then 1 else 0 := by
  simp only [rho]
  rw [ite_eq_left (show s ≤ code (MLabel.slot (Sum.inr q₀ : MLabel V S T)) from
    le_code_fin_of_le hs q₀)]
  simp only [MLabel.slot, MLabel.qubit]
  rw [zR_single_dq_dq]

theorem rho_fin_zb (q₀ : V) (s : ℕ) (r : Fin (T + 1)) (b : Fin S.nZ) :
    rho (Sum.inr q₀ : MLabel V S T) s (zb r b) = 0 := by
  simp [rho, MLabel.slot, MLabel.qubit, zR_circ_zb]

theorem rho_fin_xa (q₀ : V) {s : ℕ} (hs : s ≤ (T + 1) * S.K) (r : Fin (T + 1))
    (a : Fin S.nX) :
    rho (Sum.inr q₀ : MLabel V S T) s (xa r a) =
      ∑ k : Fin S.W, if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) ∧
        S.sX a k = some q₀ then 1 else 0 := by
  simp only [rho]
  rw [ite_eq_left (show s ≤ code (MLabel.slot (Sum.inr q₀ : MLabel V S T)) from
    le_code_fin_of_le hs q₀)]
  simp only [MLabel.slot, MLabel.qubit]
  rw [zR_circ_xa]
  have h0 : (Pi.single (dq q₀) 1 : Qb V S T → F2) (xa r a) = 0 := by simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlt := code_round_lt_code_fin (S := S) r (Sum.inl (a, k)) q₀
  by_cases hk : s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T)
  · rw [ite_eq_left ⟨hk, by omega⟩]
    simp only [zR_single_dq_dq]
    rcases S.sX a k with _ | q
    · simp
    · simp only [zAt_some, Option.some.injEq, hk, true_and]
  · rw [ite_eq_right (fun h => hk h.1), ite_eq_right (fun h => hk h.1)]

/-! ### Flips of `Z`-supported parities -/

/-- **The flip of a `Z`-supported parity** by a fault mechanism: the `X` part of its Pauli
against the region at its step, plus its readout flips. -/
theorem flip_eq {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w)
    (μ : Mech V S.nX S.nZ S.W T) :
    w ⬝ᵥ (faultModel S T).flipVec μ =
      (mechPauli μ).x ⬝ᵥ region w (mechStep μ).val + w ⬝ᵥ mechRo μ := by
  change w ⬝ᵥ ((circ S T).pauliFlipVec (mechStep μ) (mechPauli μ) + mechRo μ) = _
  rw [dotProduct_add, dotProduct_pauliFlipVec_eq_form_backPropAt, backPropSympAt_eq_region hw,
    form_toSymp_ofZ]

theorem flip_idle {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1)) (q : V)
    (τ : SinglePauliType) :
    w ⬝ᵥ (faultModel S T).flipVec (.idle r q τ) = xBit τ * region w (S.K * r.val) (dq q) := by
  rw [flip_eq hw]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rfl

theorem flip_xg {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (a : Fin S.nX) (k : Fin S.W) (τa τq : Option SinglePauliType) :
    w ⬝ᵥ (faultModel S T).flipVec (.xg r a k τa τq) =
      oxBit τa * region w (code (Sum.inl (r, Sum.inl (a, k))) + 1) (xa r a) +
        oxBit τq * zAt (fun q => region w (code (Sum.inl (r, Sum.inl (a, k))) + 1) (dq q))
          (S.sX a k) := by
  rw [flip_eq hw]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct]
  congr 1
  rcases S.sX a k with _ | q
  · simp [zAt]
  · simp only [optP_x_dotProduct, zAt]
    rfl

theorem flip_zg {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (b : Fin S.nZ) (k : Fin S.W) (τq τb : Option SinglePauliType) :
    w ⬝ᵥ (faultModel S T).flipVec (.zg r b k τq τb) =
      oxBit τq * zAt (fun q =>
          region w (code (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) + 1) (dq q)) (S.sZ b k) +
        oxBit τb * region w (code (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) + 1) (zb r b) := by
  rw [flip_eq hw]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, GenPauli.mul_x, add_dotProduct,
    optP_x_dotProduct]
  congr 1
  rcases S.sZ b k with _ | q
  · simp [zAt]
  · simp only [optP_x_dotProduct, zAt]
    rfl

theorem flip_prepX {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (a : Fin S.nX) (τ : SinglePauliType) :
    w ⬝ᵥ (faultModel S T).flipVec (.prepX r a τ) =
      xBit τ * region w (S.K * r.val) (xa r a) := by
  rw [flip_eq hw]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rfl

theorem flip_prepZ {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (b : Fin S.nZ) (τ : SinglePauliType) :
    w ⬝ᵥ (faultModel S T).flipVec (.prepZ r b τ) =
      xBit τ * region w (S.K * r.val) (zb r b) := by
  rw [flip_eq hw]
  simp only [mechPauli, mechRo, dotProduct_zero, add_zero, toPauli_x_dotProduct]
  rfl

theorem flip_roZ {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (b : Fin S.nZ) :
    w ⬝ᵥ (faultModel S T).flipVec (.roZ r b) = w (mIdx (Sum.inl (r, b))) := by
  rw [flip_eq hw]
  simp [mechPauli, mechRo, dotProduct_single]

theorem flip_roF {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w) (q : V) :
    w ⬝ᵥ (faultModel S T).flipVec (.roF q) = w (mIdx (Sum.inr q)) := by
  rw [flip_eq hw]
  simp [mechPauli, mechRo, dotProduct_single]

end CSSExtraction
