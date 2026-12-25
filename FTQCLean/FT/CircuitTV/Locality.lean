/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Region

/-!
# Locality of the time-varying detector error model

A time-varying schedule is a *sub-schedule* of its layout (`TSched.IsSub`) if every round uses a
subset of the slots of `sh`. Then a fault mechanism of round `r` can only trigger a comparison of
round `r` or `r + 1` of a check next to it in `sh`, provided the comparison compares two outcomes
of the check with the same support (`hconst`). (A comparison involving the first outcome of a
check that appears in the middle of the circuit sees all earlier faults on its support; such
comparisons are either random, hence excluded, or would break locality in time.) The footprint
relation is `CSSExtraction.Rel` of the layout `sh`, so the degree bound of
`FT/CircuitMemory/Degree.lean` applies.

## Main results

* `TVExtraction.H_support`: locality of `memDemTM`.
-/

open Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T}

/-- Every round uses a subset of the slots of the layout. -/
def TSched.IsSub (S : TSched V T) : Prop :=
  (∀ r a k q, S.tX r a k = some q → S.sh.sX a k = some q) ∧
    ∀ r b k q, S.tZ r b k = some q → S.sh.sZ b k = some q

variable [DecidableEq V] [Fintype V]

/-! ### Regions of detectors -/

theorem region_detRow_le {t : Fin (T + 2)} (ht : t.val ≤ T) (b : Fin S.sh.nZ) (s : ℕ)
    (j : Qb V S.sh T) :
    region (detRow (t, b) : Fin (circT S).numMeas → F2) s j =
      rho (Sum.inl (⟨t.val, by omega⟩, b)) s j +
        if h : 0 < t.val then rho (Sum.inl (⟨t.val - 1, by omega⟩, b)) s j else 0 := by
  simp only [detRow, ht, ↓reduceDIte]
  rw [region_add, Pi.add_apply, region_mZ]
  by_cases h : 0 < t.val
  · simp only [h, ↓reduceDIte, region_mZ]
  · simp only [h, ↓reduceDIte, region_zero, Pi.zero_apply]

theorem region_detRow_last {t : Fin (T + 2)} (ht : ¬ t.val ≤ T) (b : Fin S.sh.nZ) (s : ℕ)
    (j : Qb V S.sh T) :
    region (detRow (t, b) : Fin (circT S).numMeas → F2) s j =
      (∑ q, S.hZ (Fin.last T) b q * rho (Sum.inr q) s j) +
        rho (Sum.inl (Fin.last T, b)) s j := by
  simp only [detRow, ht, ↓reduceDIte, region_add, region_sum, region_smul, region_mF,
    region_mZ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype V] in
theorem hZ_eq_zero_of_not_mem {r : Fin (T + 1)} {b : Fin S.sh.nZ} {q : V}
    (hno : ∀ k, S.tZ r b k ≠ some q) : S.hZ r b q = 0 := by
  rw [TSched.hZ]
  exact Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)

theorem rho_zm_dq_eq_zero {r : Fin (T + 1)} {b : Fin S.sh.nZ} {q : V}
    (hno : ∀ k, S.tZ r b k ≠ some q) (s : ℕ) : rho (S := S) (Sum.inl (r, b)) s (dq q) = 0 := by
  rw [rho_zm_dq]
  exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hno k hk.2

/-- The full region of a `Z`-check readout of a later round on a data qubit. -/
theorem rho_zm_dq_of_lt {o : ℕ} (ho : o < S.sh.K) {r₀ r : Fin (T + 1)} (hr : r₀.val < r.val)
    (b : Fin S.sh.nZ) (q : V) :
    rho (S := S) (Sum.inl (r, b)) (o + S.sh.K * r₀.val) (dq q) = S.hZ r b q := by
  rw [rho_zm_dq, TSched.hZ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : o + S.sh.K * r₀.val ≤
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) := by
    rw [code_round, step_le_iff ho]; exact Or.inl hr
  by_cases hq : S.tZ r b k = some q
  · rw [ite_eq_left ⟨hle, hq⟩, ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]

/-- The region of a `Z`-check readout of an earlier round vanishes. -/
theorem rho_zm_of_lt {o : ℕ} (ho : o < S.sh.K) {r₀ r : Fin (T + 1)} (hr : r.val < r₀.val)
    (b : Fin S.sh.nZ) (j : Qb V S.sh T) :
    rho (S := S) (Sum.inl (r, b)) (o + S.sh.K * r₀.val) j = 0 := by
  simp only [rho]
  refine ite_eq_right fun h => ?_
  simp only [MLabel.slot, code_round, step_le_iff ho] at h
  omega

/-- The comparison `(t, b)` compares two outcomes of a check with the same support. -/
def ConstAt (S : TSched V T) (d : Fin (T + 2) × Fin S.sh.nZ) : Prop :=
  ∀ (h0 : 0 < d.1.val) (hT : d.1.val ≤ T),
    S.hZ ⟨d.1.val, by omega⟩ d.2 = S.hZ ⟨d.1.val - 1, by omega⟩ d.2

omit [DecidableEq V] [Fintype V] in
/-- A fixed schedule is a sub-schedule of its layout. -/
theorem isSub_ofSched (sh : Sched V) (T : ℕ) : (TSched.ofSched sh T).IsSub :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

omit [Fintype V] in
/-- The checks of a fixed schedule do not change. -/
theorem constAt_ofSched (sh : Sched V) (T : ℕ) (d : Fin (T + 2) × Fin sh.nZ) :
    ConstAt (TSched.ofSched sh T) d := fun _ _ => rfl

/-! ### Supports -/

theorem dq_support (hsub : S.IsSub) {t : Fin (T + 2)} {b : Fin S.sh.nZ} (hc : ConstAt S (t, b))
    {o : ℕ} (ho : o < S.sh.K) (r₀ : Fin (T + 1)) {q : V}
    (h : region (detRow (t, b) : Fin (circT S).numMeas → F2) (o + S.sh.K * r₀.val) (dq q) ≠ 0) :
    (∃ k, S.sh.sZ b k = some q) ∧ RoundOK t r₀ := by
  have hs := step_le_of_round (T := T) ho r₀
  constructor
  · by_contra hno
    push Not at hno
    have hno' : ∀ r k, S.tZ r b k ≠ some q := fun r k hk => hno k (hsub.2 r b k q hk)
    apply h
    by_cases ht : t.val ≤ T
    · rw [region_detRow_le ht, rho_zm_dq_eq_zero (hno' _)]
      split_ifs
      · rw [rho_zm_dq_eq_zero (hno' _), add_zero]
      · rw [add_zero]
    · rw [region_detRow_last ht, rho_zm_dq_eq_zero (hno' _), add_zero]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [rho_fin_dq q' hs]
      by_cases hq : q = q'
      · subst hq; rw [hZ_eq_zero_of_not_mem (hno' _), zero_mul]
      · rw [ite_eq_right hq, mul_zero]
  · unfold RoundOK
    by_cases ht : t.val ≤ T
    · simp only [ht, ↓reduceIte]
      by_contra hne
      push Not at hne
      apply h
      rw [region_detRow_le ht]
      rcases Nat.lt_or_gt_of_ne hne.1 with hlt | hgt
      · have ht0 : 0 < t.val := by omega
        simp only [ht0, ↓reduceDIte]
        rw [rho_zm_dq_of_lt ho (by simp; omega), rho_zm_dq_of_lt ho (by simp; omega),
          hc ht0 ht, F2.add_self]
      · rw [rho_zm_of_lt ho (by simp; omega)]
        split_ifs
        · rw [rho_zm_of_lt ho (by simp; omega), add_zero]
        · rw [add_zero]
    · simp only [ht, ↓reduceIte]
      by_contra hne
      apply h
      rw [region_detRow_last ht, rho_zm_dq_of_lt ho (by simp; omega)]
      have : ∑ q', S.hZ (Fin.last T) b q' *
          rho (Sum.inr q' : MLabel V S.sh T) (o + S.sh.K * r₀.val) (dq q) =
          S.hZ (Fin.last T) b q := by
        simp only [rho_fin_dq _ hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [this, F2.add_self]

theorem zb_support {t : Fin (T + 2)} {b : Fin S.sh.nZ} (s : ℕ) {r' : Fin (T + 1)}
    {b' : Fin S.sh.nZ}
    (h : region (detRow (t, b) : Fin (circT S).numMeas → F2) s (zb r' b') ≠ 0) :
    b' = b ∧ RoundOK t r' := by
  unfold RoundOK
  by_cases ht : t.val ≤ T
  · simp only [ht, ↓reduceIte]
    rw [region_detRow_le ht, rho_zm_zb] at h
    by_contra hne
    apply h
    have h1 : ¬ (s ≤ code (Sum.inl (⟨t.val, by omega⟩, Sum.inr (Sum.inr (Sum.inr b))) :
        Slot V S.sh T) ∧ r' = ⟨t.val, by omega⟩ ∧ b' = b) := by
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

omit [Fintype V] in
theorem touchX_of_zAt (hsub : S.IsSub) {r : Fin (T + 1)} {a : Fin S.sh.nX} {b : Fin S.sh.nZ}
    {k : Fin S.sh.W} (h : zAt (S.hZ r b) (S.tX r a k) ≠ 0) : TouchX S.sh a b := by
  rcases hk : S.tX r a k with _ | q
  · rw [hk] at h; exact absurd rfl h
  · rw [hk, zAt_some] at h
    by_contra hno
    exact h (hZ_eq_zero_of_not_mem fun k' hk' =>
      hno ⟨k, k', q, hsub.1 r a k q hk, hsub.2 r b k' q hk'⟩)

theorem xa_support (hsub : S.IsSub) {t : Fin (T + 2)} {b : Fin S.sh.nZ} (hc : ConstAt S (t, b))
    {s : ℕ} (hs : s ≤ (T + 1) * S.sh.K) {r' : Fin (T + 1)} {a : Fin S.sh.nX}
    (h : region (detRow (t, b) : Fin (circT S).numMeas → F2) s (xa r' a) ≠ 0) :
    t.val ≤ T ∧ r'.val = t.val ∧ TouchX S.sh a b := by
  by_cases ht : t.val ≤ T
  · rw [region_detRow_le ht, rho_zm_xa] at h
    refine ⟨ht, ?_⟩
    by_cases hr : r'.val = t.val
    · refine ⟨hr, ?_⟩
      by_contra hno
      apply h
      have hle : r' ≤ ⟨t.val, by omega⟩ := by simp [Fin.le_iff_val_le_val, hr]
      rw [ite_eq_left hle]
      have hP : (∑ k : Fin S.sh.W,
          if s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S.sh T) then
            zAt (S.hZ ⟨t.val, by omega⟩ b) (S.tX r' a k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · by_contra hk
          have hr' : r' = ⟨t.val, by omega⟩ := Fin.ext hr
          rw [← hr'] at hk
          exact hno (touchX_of_zAt hsub hk)
        · rfl
      rw [hP, zero_add]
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
          ite_eq_left (by simp [Fin.le_iff_val_le_val]; omega), hc ht0 ht, F2.add_self]
      · rw [ite_eq_right (by simp [Fin.le_iff_val_le_val]; omega), zero_add]
        split_ifs with h0
        · rw [rho_zm_xa, ite_eq_right]
          simp [Fin.le_iff_val_le_val]
          omega
        · rfl
  · exfalso
    apply h
    rw [region_detRow_last ht, rho_zm_xa, ite_eq_left (by simp [Fin.le_iff_val_le_val]; omega)]
    have : ∑ q, S.hZ (Fin.last T) b q * rho (Sum.inr q : MLabel V S.sh T) s (xa r' a) =
        ∑ k : Fin S.sh.W, if s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S.sh T) then
          zAt (S.hZ (Fin.last T) b) (S.tX r' a k) else 0 := by
      simp only [rho_fin_xa _ hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases S.tX r' a k with _ | q₀
      · simp
      · by_cases hk : s ≤ code (Sum.inl (r', Sum.inl (a, k)) : Slot V S.sh T)
        · simp only [hk, true_and, Option.some.injEq, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zAt_some]
        · simp only [hk, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [this, F2.add_self]

theorem detRow_mIdx_inl {t : Fin (T + 2)} {b : Fin S.sh.nZ} {r : Fin (T + 1)}
    {b' : Fin S.sh.nZ}
    (h : (detRow (t, b) : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b'))) ≠ 0) :
    b' = b ∧ RoundOK t r := by
  have hmZ : ∀ (r₁ : Fin (T + 1)) (b₁ : Fin S.sh.nZ),
      (mZ r₁ b₁ : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b'))) ≠ 0 →
        r = r₁ ∧ b' = b₁ := by
    intro r₁ b₁ h1
    rw [mZ, Pi.single_apply] at h1
    by_contra hne
    exact h1 (ite_eq_right fun h' => hne (by simpa using mIdx_injective h'))
  unfold RoundOK
  by_cases ht : t.val ≤ T
  · simp only [ht, ↓reduceIte]
    simp only [detRow, ht, ↓reduceDIte, Pi.add_apply] at h
    by_cases h1 : (mZ ⟨t.val, by omega⟩ b : Fin (circT S).numMeas → F2)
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
      smul_eq_mul, mF_apply_inl, mul_zero, Finset.sum_const_zero, zero_add] at h
    obtain ⟨rfl, rfl⟩ := hmZ _ _ h
    exact ⟨rfl, rfl⟩

theorem finPart_detRow (d : Fin (T + 2) × Fin S.sh.nZ) :
    finPart (detRow d : Fin (circT S).numMeas → F2) =
      if d.1.val ≤ T then 0 else S.hZ (Fin.last T) d.2 := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs
  · funext q; simp [finPart, mZ_apply_inr]
  · funext q; simp [finPart, mZ_apply_inr]
  · funext q; simp [finPart, mZ_apply_inr, mF_apply_inr, Finset.sum_apply]

variable {O : Type} [Fintype O]

theorem memDemTM_H_apply (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (c : Fin (T + 2) × Fin S.sh.nZ)
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (memDemTM S E W).H c μ = detRowE E c ⬝ᵥ (faultModelT S).flipVec μ := rfl

theorem memDemTM_L_apply (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (o : O) (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (memDemTM S E W).L o μ = W o ⬝ᵥ (faultModelT S).flipVec μ := rfl

/-- **Locality of the time-varying detector error model**: if the schedule is a sub-schedule of
its layout and every comparison outside `E` compares outcomes of a check with the same support,
a mechanism triggers a detector only if the detector is in one of its rounds and its location is
next to the detector's check in the layout. -/
theorem H_support (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hconst : ∀ d ∉ E, ConstAt S d) (W : O → Fin (circT S).numMeas → F2)
    {d : Fin (T + 2) × Fin S.sh.nZ} {μ : Mech V S.sh.nX S.sh.nZ S.sh.W T}
    (h : (memDemTM S E W).H d μ ≠ 0) : Rel (S := S.sh) d (mechLoc μ) := by
  rw [memDemTM_H_apply, detRowE] at h
  split_ifs at h with hdE
  · exact absurd (zero_dotProduct _) h
  obtain ⟨t, b⟩ := d
  have hc := hconst _ hdE
  have hK : 0 < S.sh.K := lt_of_le_of_lt (Nat.zero_le _)
    (off_lt (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S.sh))
  have hw := zSupp_detRow (S := S) (t, b)
  cases μ with
  | idle r q τ =>
      rw [flip_idle hw] at h
      have h1 := right_ne_zero_of_mul h
      rw [← zero_add (S.sh.K * r.val)] at h1
      obtain ⟨hk, hr⟩ := dq_support hsub hc hK r h1
      exact ⟨hr, hk⟩
  | xg r a k τa τq =>
      rw [flip_xg hw] at h
      have hstep : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1 =
          (off (Sum.inl (a, k) : RSlot S.sh) + 1) + S.sh.K * r.val := by
        rw [code_round]; ring
      rw [hstep] at h
      rcases ne_zero_or_of_add h with h1 | h1
      · obtain ⟨ht, hr, htouch⟩ := xa_support hsub hc
          (step_le_of_round (off_xs_succ_lt a k) r) (right_ne_zero_of_mul h1)
        refine ⟨?_, htouch⟩
        simp only [mechLoc, RoundOK, ht, ↓reduceIte]
        exact Or.inl hr
      · have h2 := right_ne_zero_of_mul h1
        rcases hq : S.tX r a k with _ | q
        · rw [hq] at h2; exact absurd rfl h2
        · rw [hq, zAt_some] at h2
          obtain ⟨⟨k', hk'⟩, hr⟩ := dq_support hsub hc (off_xs_succ_lt a k) r h2
          exact ⟨hr, k, k', q, hsub.1 r a k q hq, hk'⟩
  | zg r b' k τq τb =>
      rw [flip_zg hw] at h
      have hstep : code (Sum.inl (r, Sum.inr (Sum.inl (b', k))) : Slot V S.sh T) + 1 =
          (off (Sum.inr (Sum.inl (b', k)) : RSlot S.sh) + 1) + S.sh.K * r.val := by
        rw [code_round]; ring
      rw [hstep] at h
      rcases ne_zero_or_of_add h with h1 | h1
      · have h2 := right_ne_zero_of_mul h1
        rcases hq : S.tZ r b' k with _ | q
        · rw [hq] at h2; exact absurd rfl h2
        · rw [hq, zAt_some] at h2
          obtain ⟨⟨k', hk'⟩, hr⟩ := dq_support hsub hc (off_zs_succ_lt b' k) r h2
          exact ⟨hr, Or.inr ⟨q, k', hsub.2 r b' k q hq, hk'⟩⟩
      · obtain ⟨hb, hr⟩ := zb_support _ (right_ne_zero_of_mul h1)
        exact ⟨hr, Or.inl hb⟩
  | prepX r a τ =>
      rw [flip_prepX hw] at h
      have h1 := right_ne_zero_of_mul h
      rw [← zero_add (S.sh.K * r.val)] at h1
      obtain ⟨ht, hr, htouch⟩ := xa_support hsub hc (step_le_of_round hK r) h1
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
      have h1 : finPart (detRow (t, b) : Fin (circT S).numMeas → F2) q ≠ 0 := h
      rw [finPart_detRow] at h1
      by_cases ht : t.val ≤ T
      · simp [ht] at h1
      · simp only [ht, ↓reduceIte] at h1
        refine ⟨?_, ?_⟩
        · simp [mechLoc, RoundOK, ht]
        · by_contra hno
          exact h1 (hZ_eq_zero_of_not_mem fun k hk => hno ⟨k, hsub.2 _ b k q hk⟩)

end TVExtraction
