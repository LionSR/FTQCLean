/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Region
import FTQCLean.FT.CircuitMemory.Distance

/-!
# Locality of the circuit-level `Z`-memory detector error model

A fault mechanism of round `r` can only trigger detectors of round `r` or `r + 1` (or the final
detectors when `r = T`), and only detectors of checks next to it. This file proves this for the
detector error model `memDem S T zL` from the regions of the detectors
(`FT/CircuitMemory/Region.lean`).

* The region of the detector `(t, b)` on a data qubit `q` at a step of round `r₀` is the
  difference of the regions of the `Z`-check readouts of rounds `t` and `t - 1`: it vanishes
  unless `q` is scheduled in check `b` and `r₀ ∈ {t - 1, t}` (`dq_support`).
* Its region on an ancilla of `Z`-check `b'` of round `r'` vanishes unless `b' = b` and
  `r' ∈ {t - 1, t}` (`zb_support`).
* Its region on the ancilla of `X`-check `a` of round `r'` vanishes unless `r' = t` and checks `a`
  and `b` share a scheduled qubit (`xa_support`): the readouts of rounds `t` and `t - 1` both see
  the `X`-ancillas of earlier rounds, which cancel.

Every mechanism is labelled by its round and a *location* (`mechLoc`); a nonzero entry of the
check matrix relates the detector to the label of the mechanism (`H_support`).

## Main results

* `CSSExtraction.RoundOK`: the rounds of mechanisms that can trigger a detector.
* `CSSExtraction.Nb`: the locations next to a `Z`-check.
* `CSSExtraction.H_support`: `H d μ ≠ 0 → RoundOK d.1 (mechLoc μ).1 ∧ Nb d.2 (mechLoc μ).2`.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The rounds `r` of mechanisms that can trigger a detector of round `t`: `t - 1` and `t` for
the comparison detectors, `T` for the final detectors. -/
def RoundOK (t : Fin (T + 2)) (r : Fin (T + 1)) : Prop :=
  if t.val ≤ T then r.val = t.val ∨ r.val + 1 = t.val else r.val = T

instance (t : Fin (T + 2)) (r : Fin (T + 1)) : Decidable (RoundOK t r) := by
  unfold RoundOK; infer_instance

/-! ### Regions of detectors -/

theorem region_detRow_le {t : Fin (T + 2)} (ht : t.val ≤ T) (b : Fin S.nZ) (s : ℕ)
    (j : Qb V S T) :
    region (detRow (t, b)) s j = rho (Sum.inl (⟨t.val, by omega⟩, b)) s j +
      if h : 0 < t.val then rho (Sum.inl (⟨t.val - 1, by omega⟩, b)) s j else 0 := by
  simp only [detRow, ht, ↓reduceDIte]
  rw [region_add, Pi.add_apply, region_mZ]
  by_cases h : 0 < t.val
  · simp only [h, ↓reduceDIte, region_mZ]
  · simp only [h, ↓reduceDIte, region_zero, Pi.zero_apply]

theorem region_detRow_last {t : Fin (T + 2)} (ht : ¬ t.val ≤ T) (b : Fin S.nZ) (s : ℕ)
    (j : Qb V S T) :
    region (detRow (t, b)) s j = (∑ q, S.hZ b q * rho (Sum.inr q) s j) +
      rho (Sum.inl (Fin.last T, b)) s j := by
  simp only [detRow, ht, ↓reduceDIte, region_add, region_sum, region_smul, region_mF,
    region_mZ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq V] [Fintype V] in
theorem step_le_of_round {o : ℕ} (ho : o < S.K) (r₀ : Fin (T + 1)) :
    o + S.K * r₀.val ≤ (T + 1) * S.K := by
  have h1 : S.K * r₀.val ≤ S.K * T := Nat.mul_le_mul_left _ (by omega)
  have h2 : (T + 1) * S.K = S.K * T + S.K := by ring
  omega

omit [DecidableEq V] [Fintype V] in
theorem step_le_iff {o : ℕ} (ho : o < S.K) (r₀ r : Fin (T + 1)) (σ : RSlot S) :
    o + S.K * r₀.val ≤ off σ + S.K * r.val ↔
      r₀.val < r.val ∨ (r₀.val = r.val ∧ o ≤ off σ) :=
  le_iff_of_off ho (off_lt σ)

omit [Fintype V] in
theorem hZ_eq_zero_of_not_mem {b : Fin S.nZ} {q : V} (hno : ∀ k, S.sZ b k ≠ some q) :
    S.hZ b q = 0 := by
  rw [Sched.hZ]
  exact Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)

theorem rho_zm_dq_eq_zero {b : Fin S.nZ} {q : V} (hno : ∀ k, S.sZ b k ≠ some q)
    (r : Fin (T + 1)) (s : ℕ) : rho (Sum.inl (r, b)) s (dq q) = 0 := by
  rw [rho_zm_dq]
  exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hno k hk.2

/-- The full region of a `Z`-check readout of a later round on a data qubit: `hZ b q`. -/
theorem rho_zm_dq_of_lt {o : ℕ} (ho : o < S.K) {r₀ r : Fin (T + 1)} (hr : r₀.val < r.val)
    (b : Fin S.nZ) (q : V) :
    rho (Sum.inl (r, b)) (o + S.K * r₀.val) (dq q) = S.hZ b q := by
  rw [rho_zm_dq, Sched.hZ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : o + S.K * r₀.val ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) := by
    rw [code_round, step_le_iff ho]; exact Or.inl hr
  by_cases hq : S.sZ b k = some q
  · rw [ite_eq_left ⟨hle, hq⟩, ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]

/-- The region of a `Z`-check readout of an earlier round vanishes. -/
theorem rho_zm_of_lt {o : ℕ} (ho : o < S.K) {r₀ r : Fin (T + 1)} (hr : r.val < r₀.val)
    (b : Fin S.nZ) (j : Qb V S T) :
    rho (Sum.inl (r, b)) (o + S.K * r₀.val) j = 0 := by
  simp only [rho]
  refine ite_eq_right fun h => ?_
  simp only [MLabel.slot, code_round, step_le_iff ho] at h
  omega

/-! ### Supports -/

theorem dq_support {t : Fin (T + 2)} {b : Fin S.nZ} {o : ℕ} (ho : o < S.K) (r₀ : Fin (T + 1))
    {q : V} (h : region (detRow (t, b)) (o + S.K * r₀.val) (dq q) ≠ 0) :
    (∃ k, S.sZ b k = some q) ∧ RoundOK t r₀ := by
  have hs := step_le_of_round (T := T) ho r₀
  constructor
  · by_contra hno
    push Not at hno
    apply h
    by_cases ht : t.val ≤ T
    · rw [region_detRow_le ht, rho_zm_dq_eq_zero hno]
      split_ifs
      · rw [rho_zm_dq_eq_zero hno, add_zero]
      · rw [add_zero]
    · rw [region_detRow_last ht, rho_zm_dq_eq_zero hno, add_zero]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [rho_fin_dq q' hs]
      by_cases hq : q = q'
      · subst hq; rw [hZ_eq_zero_of_not_mem hno, zero_mul]
      · rw [ite_eq_right hq, mul_zero]
  · unfold RoundOK
    by_cases ht : t.val ≤ T
    · simp only [ht, ↓reduceIte]
      by_contra hne
      push Not at hne
      apply h
      rw [region_detRow_le ht]
      rcases Nat.lt_or_gt_of_ne hne.1 with hlt | hgt
      · -- `r₀ < t - 1`: the two readouts have the same full region
        have ht0 : 0 < t.val := by omega
        simp only [ht0, ↓reduceDIte]
        rw [rho_zm_dq_of_lt ho (by simp; omega), rho_zm_dq_of_lt ho (by simp; omega),
          F2.add_self]
      · -- `r₀ > t`: both regions vanish
        rw [rho_zm_of_lt ho (by simp; omega)]
        split_ifs
        · rw [rho_zm_of_lt ho (by simp; omega), add_zero]
        · rw [add_zero]
    · simp only [ht, ↓reduceIte]
      by_contra hne
      apply h
      rw [region_detRow_last ht, rho_zm_dq_of_lt ho (by simp; omega)]
      have : ∑ q', S.hZ b q' * rho (Sum.inr q' : MLabel V S T) (o + S.K * r₀.val) (dq q) =
          S.hZ b q := by
        simp only [rho_fin_dq _ hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [this, F2.add_self]

theorem zb_support {t : Fin (T + 2)} {b : Fin S.nZ} (s : ℕ) {r' : Fin (T + 1)} {b' : Fin S.nZ}
    (h : region (detRow (t, b)) s (zb r' b') ≠ 0) : b' = b ∧ RoundOK t r' := by
  unfold RoundOK
  by_cases ht : t.val ≤ T
  · simp only [ht, ↓reduceIte]
    rw [region_detRow_le ht, rho_zm_zb] at h
    by_contra hne
    apply h
    have h1 : ¬ (s ≤ code (Sum.inl (⟨t.val, by omega⟩, Sum.inr (Sum.inr (Sum.inr b))) :
        Slot V S T) ∧ r' = ⟨t.val, by omega⟩ ∧ b' = b) := by
      rintro ⟨-, rfl, rfl⟩; exact hne ⟨rfl, Or.inl rfl⟩
    rw [ite_eq_right h1, zero_add]
    split_ifs with h0
    · rw [rho_zm_zb, ite_eq_right]
      rintro ⟨-, rfl, rfl⟩
      exact hne ⟨rfl, Or.inr (by simp; omega)⟩
    · rfl
  · simp only [ht, ↓reduceIte]
    rw [region_detRow_last ht, rho_zm_zb] at h
    simp only [rho_fin_zb, mul_zero, Finset.sum_const_zero, zero_add] at h
    by_contra hne
    apply h
    refine ite_eq_right ?_
    rintro ⟨-, rfl, rfl⟩
    exact hne ⟨rfl, rfl⟩

/-- Two `X`- and `Z`-checks *touch* if they share a scheduled qubit. -/
def TouchX (S : Sched V) (a : Fin S.nX) (b : Fin S.nZ) : Prop :=
  ∃ k k' q, S.sX a k = some q ∧ S.sZ b k' = some q

omit [Fintype V] in
theorem touchX_of_zAt {a : Fin S.nX} {b : Fin S.nZ} {k : Fin S.W}
    (h : zAt (S.hZ b) (S.sX a k) ≠ 0) : TouchX S a b := by
  rcases hk : S.sX a k with _ | q
  · rw [hk] at h; exact absurd rfl h
  · rw [hk, zAt_some] at h
    by_contra hno
    exact h (hZ_eq_zero_of_not_mem fun k' hk' => hno ⟨k, k', q, hk, hk'⟩)

theorem xa_support {t : Fin (T + 2)} {b : Fin S.nZ} {s : ℕ} (hs : s ≤ (T + 1) * S.K)
    {r' : Fin (T + 1)} {a : Fin S.nX} (h : region (detRow (t, b)) s (xa r' a) ≠ 0) :
    t.val ≤ T ∧ r'.val = t.val ∧ TouchX S a b := by
  -- the overlap of the region of round-`r` readouts with `X`-check `a`
  set P : F2 := ∑ k : Fin S.W, if s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) then
    zAt (S.hZ b) (S.sX a k) else 0 with hP
  have hPtouch : P ≠ 0 → TouchX S a b := by
    intro hP0
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP0
    exact touchX_of_zAt (fun h0 => hk (by rw [h0, ite_self]))
  by_cases ht : t.val ≤ T
  · rw [region_detRow_le ht, rho_zm_xa] at h
    refine ⟨ht, ?_⟩
    by_cases hr : r'.val = t.val
    · refine ⟨hr, hPtouch fun hP0 => h ?_⟩
      have hle : r' ≤ ⟨t.val, by omega⟩ := by simp [Fin.le_iff_val_le_val, hr]
      rw [ite_eq_left hle, ← hP, hP0, zero_add]
      split_ifs with h0
      · rw [rho_zm_xa, ite_eq_right]
        simp [Fin.le_iff_val_le_val]
        omega
      · rfl
    · exfalso
      apply h
      rcases Nat.lt_or_gt_of_ne hr with hlt | hgt
      · have ht0 : 0 < t.val := by omega
        simp only [ht0, ↓reduceDIte]
        rw [rho_zm_xa, ite_eq_left (by simp [Fin.le_iff_val_le_val]; omega),
          ite_eq_left (by simp [Fin.le_iff_val_le_val]; omega), F2.add_self]
      · rw [ite_eq_right (by simp [Fin.le_iff_val_le_val]; omega), zero_add]
        split_ifs with h0
        · rw [rho_zm_xa, ite_eq_right]
          simp [Fin.le_iff_val_le_val]
          omega
        · rfl
  · exfalso
    apply h
    rw [region_detRow_last ht, rho_zm_xa, ite_eq_left (by simp [Fin.le_iff_val_le_val]; omega)]
    have : ∑ q, S.hZ b q * rho (Sum.inr q : MLabel V S T) s (xa r' a) = P := by
      simp only [rho_fin_xa _ hs, Finset.mul_sum, hP]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases S.sX a k with _ | q₀
      · simp
      · by_cases hk : s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T)
        · simp only [hk, true_and, Option.some.injEq, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zAt_some]
        · simp only [hk, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [this, F2.add_self]

/-! ### Locations of mechanisms -/

/-- The location of a fault mechanism: a data qubit, an `X`- or `Z`-check slot, or an `X`- or
`Z`-check. -/
abbrev Loc (V : Type) (S : Sched V) : Type :=
  V ⊕ (Fin S.nX × Fin S.W) ⊕ (Fin S.nZ × Fin S.W) ⊕ Fin S.nX ⊕ Fin S.nZ

/-- The round and the location of a fault mechanism. -/
def mechLoc : Mech V S.nX S.nZ S.W T → Fin (T + 1) × Loc V S
  | .idle r q _ => (r, Sum.inl q)
  | .xg r a k _ _ => (r, Sum.inr (Sum.inl (a, k)))
  | .zg r b k _ _ => (r, Sum.inr (Sum.inr (Sum.inl (b, k))))
  | .prepX r a _ => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
  | .prepZ r b _ => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))
  | .roZ r b => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))
  | .roF q => (Fin.last T, Sum.inl q)

/-- A `Z`-check slot *touches* check `b` if it is a slot of `b` or its qubit is scheduled in
`b`. -/
def TouchZ (S : Sched V) (b' : Fin S.nZ) (k : Fin S.W) (b : Fin S.nZ) : Prop :=
  b' = b ∨ ∃ q k', S.sZ b' k = some q ∧ S.sZ b k' = some q

/-- The locations next to `Z`-check `b`. -/
def Nb (b : Fin S.nZ) : Loc V S → Prop
  | Sum.inl q => ∃ k, S.sZ b k = some q
  | Sum.inr (Sum.inl (a, _)) => TouchX S a b
  | Sum.inr (Sum.inr (Sum.inl (b', k))) => TouchZ S b' k b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) => TouchX S a b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b'))) => b' = b

/-- The footprint relation between detectors and labelled locations. -/
def Rel (d : Fin (T + 2) × Fin S.nZ) (l : Fin (T + 1) × Loc V S) : Prop :=
  RoundOK d.1 l.1 ∧ Nb d.2 l.2

theorem detRow_mIdx_inl {t : Fin (T + 2)} {b : Fin S.nZ} {r : Fin (T + 1)} {b' : Fin S.nZ}
    (h : (detRow (t, b) : Fin (circ S T).numMeas → F2) (mIdx (Sum.inl (r, b'))) ≠ 0) :
    b' = b ∧ RoundOK t r := by
  have hmZ : ∀ (r₁ : Fin (T + 1)) (b₁ : Fin S.nZ),
      (mZ r₁ b₁ : Fin (circ S T).numMeas → F2) (mIdx (Sum.inl (r, b'))) ≠ 0 →
        r = r₁ ∧ b' = b₁ := by
    intro r₁ b₁ h1
    rw [mZ, Pi.single_apply] at h1
    by_contra hne
    exact h1 (ite_eq_right fun h' => hne (by simpa using mIdx_injective h'))
  unfold RoundOK
  by_cases ht : t.val ≤ T
  · simp only [ht, ↓reduceIte]
    simp only [detRow, ht, ↓reduceDIte, Pi.add_apply] at h
    by_cases h1 : (mZ ⟨t.val, by omega⟩ b : Fin (circ S T).numMeas → F2)
        (mIdx (Sum.inl (r, b'))) = 0
    · rw [h1, zero_add] at h
      split_ifs at h with h0
      · obtain ⟨rfl, rfl⟩ := hmZ _ _ h
        exact ⟨rfl, Or.inr (by simp; omega)⟩
      · exact absurd rfl h
    · obtain ⟨rfl, rfl⟩ := hmZ _ _ h1
      exact ⟨rfl, Or.inl rfl⟩
  · simp only [ht, ↓reduceIte]
    simp only [detRow, ht, ↓reduceDIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    have h0 : ∀ q, (mF q : Fin (circ S T).numMeas → F2) (mIdx (Sum.inl (r, b'))) = 0 := by
      intro q
      rw [mF, Pi.single_apply, ite_eq_right (fun h' => by simpa using mIdx_injective h')]
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_add] at h
    obtain ⟨rfl, rfl⟩ := hmZ _ _ h
    exact ⟨rfl, rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem ne_zero_or_of_add {x y : F2} (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra h'
  push Not at h'
  rw [h'.1, h'.2, add_zero] at h
  exact h rfl

omit [DecidableEq V] [Fintype V] in
theorem off_xs_succ_lt (a : Fin S.nX) (k : Fin S.W) :
    off (Sum.inl (a, k) : RSlot S) + 1 < S.K := by
  have h1 := off_xs_lt (S := S) a k
  have h2 := off_lt (Sum.inr (Sum.inr (Sum.inl a)) : RSlot S)
  rw [off_xm] at h2
  omega

omit [DecidableEq V] [Fintype V] in
theorem off_zs_succ_lt (b : Fin S.nZ) (k : Fin S.W) :
    off (Sum.inr (Sum.inl (b, k)) : RSlot S) + 1 < S.K := by
  have h1 := off_zs_lt (S := S) b k
  have h2 := off_lt (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S)
  rw [off_zm] at h2
  omega

/-- **Locality of the circuit-level detector error model**: a mechanism triggers a detector only
if the detector is in one of its rounds and its location is next to the detector's check. -/
theorem H_support (zL : V → F2) {d : Fin (T + 2) × Fin S.nZ} {μ : Mech V S.nX S.nZ S.W T}
    (h : (memDem S T zL).H d μ ≠ 0) : Rel d (mechLoc μ) := by
  obtain ⟨t, b⟩ := d
  have hK : 0 < S.K := lt_of_le_of_lt (Nat.zero_le _)
    (off_lt (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S))
  rw [memDem_H_apply] at h
  have hw := zSupp_detRow (S := S) (T := T) (t, b)
  cases μ with
  | idle r q τ =>
      rw [flip_idle hw] at h
      have h1 := right_ne_zero_of_mul h
      rw [← zero_add (S.K * r.val)] at h1
      obtain ⟨hk, hr⟩ := dq_support hK r h1
      exact ⟨hr, hk⟩
  | xg r a k τa τq =>
      rw [flip_xg hw] at h
      have hstep : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) + 1 =
          (off (Sum.inl (a, k) : RSlot S) + 1) + S.K * r.val := by
        rw [code_round]; ring
      rw [hstep] at h
      rcases ne_zero_or_of_add h with h1 | h1
      · obtain ⟨ht, hr, htouch⟩ := xa_support (step_le_of_round (off_xs_succ_lt a k) r)
          (right_ne_zero_of_mul h1)
        refine ⟨?_, htouch⟩
        simp only [mechLoc, RoundOK, ht, ↓reduceIte]
        exact Or.inl hr
      · have h2 := right_ne_zero_of_mul h1
        rcases hq : S.sX a k with _ | q
        · rw [hq] at h2; exact absurd rfl h2
        · rw [hq, zAt_some] at h2
          obtain ⟨⟨k', hk'⟩, hr⟩ := dq_support (off_xs_succ_lt a k) r h2
          exact ⟨hr, k, k', q, hq, hk'⟩
  | zg r b' k τq τb =>
      rw [flip_zg hw] at h
      have hstep : code (Sum.inl (r, Sum.inr (Sum.inl (b', k))) : Slot V S T) + 1 =
          (off (Sum.inr (Sum.inl (b', k)) : RSlot S) + 1) + S.K * r.val := by
        rw [code_round]; ring
      rw [hstep] at h
      rcases ne_zero_or_of_add h with h1 | h1
      · have h2 := right_ne_zero_of_mul h1
        rcases hq : S.sZ b' k with _ | q
        · rw [hq] at h2; exact absurd rfl h2
        · rw [hq, zAt_some] at h2
          obtain ⟨⟨k', hk'⟩, hr⟩ := dq_support (off_zs_succ_lt b' k) r h2
          exact ⟨hr, Or.inr ⟨q, k', hq, hk'⟩⟩
      · obtain ⟨hb, hr⟩ := zb_support _ (right_ne_zero_of_mul h1)
        exact ⟨hr, Or.inl hb⟩
  | prepX r a τ =>
      rw [flip_prepX hw] at h
      have h1 := right_ne_zero_of_mul h
      rw [← zero_add (S.K * r.val)] at h1
      obtain ⟨ht, hr, htouch⟩ := xa_support (step_le_of_round hK r) h1
      refine ⟨?_, htouch⟩
      simp only [mechLoc, RoundOK, ht, ↓reduceIte]
      exact Or.inl hr
  | prepZ r b' τ =>
      rw [flip_prepZ hw] at h
      obtain ⟨hb, hr⟩ := zb_support _ (right_ne_zero_of_mul h)
      exact ⟨hr, hb⟩
  | roZ r b' =>
      rw [flip_roZ hw] at h
      obtain ⟨hb, hr⟩ := detRow_mIdx_inl h
      exact ⟨hr, hb⟩
  | roF q =>
      rw [flip_roF hw] at h
      have h1 : finPart (detRow (t, b) : Fin (circ S T).numMeas → F2) q ≠ 0 := h
      rw [finPart_detRow] at h1
      by_cases ht : t.val ≤ T
      · simp [ht] at h1
      · simp only [ht, ↓reduceIte] at h1
        refine ⟨?_, ?_⟩
        · simp [mechLoc, RoundOK, ht]
        · by_contra hno
          exact h1 (hZ_eq_zero_of_not_mem fun k hk => hno ⟨k, hk⟩)

end CSSExtraction
