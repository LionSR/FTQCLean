/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.Locality
import FTQCLean.FT.CircuitMemory.Distance

/-!
# Distance of time-varying circuits from round cuts

The circuit-level distance of a fixed-schedule memory is certified by final readout parities
(`TVExtraction.distGE_memDemT_readout`). With time-varying schedules the logical outcome may be read
from check outcomes in the middle of the circuit (lattice surgery), and then the relevant cuts are
*round cuts*: the parity `rMask τ U` of the outcomes of the `Z`-checks of `U` in round `τ`. A fault
flips it iff it flips the parity of the data on `zU τ U = Σ_{b ∈ U} hZ τ b` before round `τ`, or
flips the readout of a check of `U` in round `τ`, or acts on a data qubit in the middle of the
round-`τ` measurement of `U`.

Since all `X`-check gates of a round precede its `Z`-check gates, a round cut sees `X`-check gate
faults of rounds `≤ τ` exactly like a readout cut (`hookFlipT`). The only new effect comes from
faults on `Z`-check gates of round `τ`, which can flip the cut although they act on qubits outside
`zU τ U`; they are harmless for a later cut `j` as long as the qubits measured by the checks of `U`
in round `τ` are outside `zU (τ j) (U j)` (`hout`).

## Main results

* `TVExtraction.rMask_disj`: disjointness of round cuts.
* `TVExtraction.distGE_memDemT_of_rMask`: the circuit-level distance from round cuts.
* `TVExtraction.sum_detRow_le`, `TVExtraction.sum_detRow_window`: telescoping detectors.
-/

open Finset Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T}

/-- The ordered hook flip of a time-varying `X`-check on the readout parity on `z`. -/
def hookFlipT (S : TSched V T) (r : Fin (T + 1)) (z : V → F2) (a : Fin S.sh.nX) (k : Fin S.sh.W)
    (u v : F2) : F2 :=
  u * (∑ k', if k < k' then zAt z (S.tX r a k') else 0) + v * zAt z (S.tX r a k)

variable [DecidableEq V] [Fintype V]

/-- The product of the round-`τ` checks of `U`. -/
def zU (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) : V → F2 := ∑ b ∈ U, S.hZ τ b

/-- The round cut: the parity of the outcomes of the checks of `U` in round `τ`. -/
noncomputable def rMask (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) :
    Fin (circT S).numMeas → F2 :=
  ∑ b ∈ U, mZ τ b

theorem zSupp_rMask (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) : ZSupp (rMask τ U) :=
  ZSupp.sum _ fun b _ => zSupp_mZ τ b

theorem dReg_rMask (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : ℕ) :
    dReg (rMask τ U) r = if r ≤ τ.val then zU τ U else 0 := by
  rw [rMask, dReg_sum]
  simp only [dReg_mZ]
  split_ifs <;> simp [zU]

omit [DecidableEq V] [Fintype V] in
theorem zAt_sum {ι : Type*} (U : Finset ι) (f : ι → V → F2) (o : Option V) :
    zAt (∑ i ∈ U, f i) o = ∑ i ∈ U, zAt (f i) o := by
  cases o with
  | none => simp
  | some q => simp [zAt, Finset.sum_apply]

/-! ### Regions of round cuts -/

theorem region_rMask (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (s : ℕ) :
    region (rMask τ U) s = ∑ b ∈ U, rho (Sum.inl (τ, b)) s := by
  rw [rMask, region_sum]
  exact Finset.sum_congr rfl fun b _ => region_mZ τ b s

theorem region_rMask_dq {τ : Fin (T + 1)} (U : Finset (Fin S.sh.nZ)) {s : ℕ}
    (hs : s ≤ S.sh.nX * S.sh.W + S.sh.K * τ.val) (q : V) :
    region (rMask τ U) s (dq q) = zU τ U q := by
  rw [region_rMask, Finset.sum_apply, zU, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rho_zm_dq, TSched.hZ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : s ≤ code (Sum.inl (τ, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) := by
    simp only [code_round, off_zs]; omega
  simp only [this, true_and]

theorem region_rMask_dq_after {τ : Fin (T + 1)} (U : Finset (Fin S.sh.nZ)) {s : ℕ}
    (hs : S.sh.K * (τ.val + 1) ≤ s) (q : V) : region (rMask τ U) s (dq q) = 0 := by
  rw [region_rMask, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [rho_zm_dq]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
  rintro ⟨h, -⟩
  have := off_lt (Sum.inr (Sum.inl (b, k)) : RSlot S.sh)
  simp only [code_round] at h
  rw [Nat.mul_succ] at hs
  omega

theorem region_rMask_xa (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (s : ℕ) (r : Fin (T + 1))
    (a : Fin S.sh.nX) :
    region (rMask τ U) s (xa r a) = if r ≤ τ then ∑ k : Fin S.sh.W,
      (if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) then
        zAt (zU τ U) (S.tX r a k) else 0) else 0 := by
  rw [region_rMask, Finset.sum_apply]
  simp only [rho_zm_xa]
  split_ifs with hr
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [zU, zAt_sum]
    · simp
  · simp

theorem region_rMask_zb_ne {τ : Fin (T + 1)} {U : Finset (Fin S.sh.nZ)} {s : ℕ}
    {r : Fin (T + 1)} {b : Fin S.sh.nZ} (h : region (rMask τ U) s (zb r b) ≠ 0) :
    r = τ ∧ b ∈ U := by
  rw [region_rMask, Finset.sum_apply] at h
  obtain ⟨b', hb', h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [rho_zm_zb] at h'
  split_ifs at h' with hc
  · exact ⟨hc.2.1, hc.2.2 ▸ hb'⟩
  · exact absurd rfl h'

/-! ### Flips of round cuts -/

theorem rMask_flip_idle (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : Fin (T + 1)) (q : V)
    (τp : SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.idle r q τp) =
      xBit τp * (if r ≤ τ then zU τ U q else 0) := by
  rw [flip_idle (zSupp_rMask τ U)]
  congr 1
  split_ifs with hr
  · refine region_rMask_dq U ?_ q
    have : S.sh.K * r.val ≤ S.sh.K * τ.val := Nat.mul_le_mul_left _ hr
    omega
  · refine region_rMask_dq_after U ?_ q
    exact Nat.mul_le_mul_left _ (by rw [Fin.le_iff_val_le_val] at hr; omega)

theorem rMask_flip_xg (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : Fin (T + 1))
    (a : Fin S.sh.nX) (k : Fin S.sh.W) (τa τq : Option SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.xg r a k τa τq) =
      if r ≤ τ then hookFlipT S r (zU τ U) a k (oxBit τa) (oxBit τq) else 0 := by
  rw [flip_xg (zSupp_rMask τ U), region_rMask_xa]
  have hlt := off_xs_lt (S := S.sh) a k
  split_ifs with hr
  · rw [hookFlipT]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k' _ => ?_
      have : code (Sum.inl (r, Sum.inl (a, k))) + 1 ≤
          code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T) ↔ k < k' := by
        simp only [code_round, off_xs, Fin.lt_def]; omega
      by_cases hk : k < k'
      · rw [ite_eq_left (this.2 hk), ite_eq_left hk]
      · rw [ite_eq_right (fun h => hk (this.1 h)), ite_eq_right hk]
    · congr 2
      funext q
      refine region_rMask_dq U ?_ q
      have : S.sh.K * r.val ≤ S.sh.K * τ.val := Nat.mul_le_mul_left _ hr
      simp only [code_round, off_xs] at hlt ⊢
      omega
  · have h0 : (fun q => region (rMask τ U) (code (Sum.inl (r, Sum.inl (a, k))) + 1) (dq q)) =
        0 := by
      funext q
      refine region_rMask_dq_after U ?_ q
      have : S.sh.K * (τ.val + 1) ≤ S.sh.K * r.val :=
        Nat.mul_le_mul_left _ (by rw [Fin.le_iff_val_le_val] at hr; omega)
      simp only [code_round]
      omega
    rw [h0]
    cases S.tX r a k <;> simp [zAt]

theorem rMask_flip_zg_lt {τ : Fin (T + 1)} (U : Finset (Fin S.sh.nZ)) {r : Fin (T + 1)}
    (hr : r < τ) (b : Fin S.sh.nZ) (k : Fin S.sh.W) (τq τb : Option SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.zg r b k τq τb) =
      oxBit τq * zAt (zU τ U) (S.tZ r b k) := by
  rw [flip_zg (zSupp_rMask τ U)]
  have hzb : region (rMask τ U) (code (Sum.inl (r, Sum.inr (Sum.inl (b, k))))
      + 1) (zb r b) = 0 := by
    by_contra h
    exact absurd (region_rMask_zb_ne h).1 hr.ne
  rw [hzb, mul_zero, add_zero]
  congr 2
  funext q
  refine region_rMask_dq U ?_ q
  have h1 := off_lt (Sum.inr (Sum.inl (b, k)) : RSlot S.sh)
  have : S.sh.K * (r.val + 1) ≤ S.sh.K * τ.val := Nat.mul_le_mul_left _ hr
  simp only [code_round]
  rw [Nat.mul_succ] at this
  omega

theorem rMask_flip_zg_gt {τ : Fin (T + 1)} (U : Finset (Fin S.sh.nZ)) {r : Fin (T + 1)}
    (hr : τ < r) (b : Fin S.sh.nZ) (k : Fin S.sh.W) (τq τb : Option SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.zg r b k τq τb) = 0 := by
  rw [flip_zg (zSupp_rMask τ U)]
  have hzb : region (rMask τ U) (code (Sum.inl (r, Sum.inr (Sum.inl (b, k))))
      + 1) (zb r b) = 0 := by
    by_contra h
    exact absurd (region_rMask_zb_ne h).1 hr.ne'
  have h0 : (fun q => region (rMask τ U)
      (code (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) + 1) (dq q)) = 0 := by
    funext q
    refine region_rMask_dq_after U ?_ q
    have : S.sh.K * (τ.val + 1) ≤ S.sh.K * r.val := Nat.mul_le_mul_left _ hr
    simp only [code_round]
    omega
  rw [hzb, h0]
  cases S.tZ r b k <;> simp [zAt]

/-- A fault on a `Z`-check gate of round `τ` acting on a data qubit that no check of `U` measures
in round `τ` does not flip the round cut. -/
theorem rMask_flip_zg_eq {τ : Fin (T + 1)} {U : Finset (Fin S.sh.nZ)} (b : Fin S.sh.nZ)
    (k : Fin S.sh.W) {q : V} (hq : S.tZ τ b k = some q)
    (hU : ∀ b' ∈ U, ∀ k', S.tZ τ b' k' ≠ some q) (τq τb : Option SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.zg τ b k τq τb) = 0 := by
  rw [flip_zg (zSupp_rMask τ U), hq]
  have hzb : region (rMask τ U) (code (Sum.inl (τ, Sum.inr (Sum.inl (b, k))))
      + 1) (zb τ b) = 0 := by
    by_contra h
    exact hU b (region_rMask_zb_ne h).2 k hq
  have hdq : region (rMask τ U) (code (Sum.inl (τ, Sum.inr (Sum.inl (b, k)))) + 1) (dq q) =
      0 := by
    rw [region_rMask, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b' hb' => ?_
    rw [rho_zm_dq]
    exact Finset.sum_eq_zero fun k' _ => ite_eq_right fun h => hU b' hb' k' h.2
  simp only [zAt, hdq, hzb, mul_zero, add_zero]

theorem rMask_flip_prepX (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : Fin (T + 1))
    (a : Fin S.sh.nX) (τp : SinglePauliType) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.prepX r a τp) =
      xBit τp * (if r ≤ τ then S.hX r a ⬝ᵥ zU τ U else 0) := by
  rw [flip_prepX (zSupp_rMask τ U), region_rMask_xa]
  congr 1
  split_ifs
  · rw [← sum_zAt_tX]
    refine Finset.sum_congr rfl fun k _ => ite_eq_left ?_
    simp only [code_round]
    omega
  · rfl

theorem rMask_flip_prepZ_ne {τ : Fin (T + 1)} {U : Finset (Fin S.sh.nZ)} {r : Fin (T + 1)}
    {b : Fin S.sh.nZ} {τp : SinglePauliType}
    (h : rMask τ U ⬝ᵥ (faultModelT S).flipVec (.prepZ r b τp) ≠ 0) : r = τ ∧ b ∈ U := by
  rw [flip_prepZ (zSupp_rMask τ U)] at h
  exact region_rMask_zb_ne (right_ne_zero_of_mul h)

theorem rMask_apply_inl (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : Fin (T + 1))
    (b : Fin S.sh.nZ) :
    rMask τ U (mIdx (Sum.inl (r, b))) = if r = τ ∧ b ∈ U then 1 else 0 := by
  rw [rMask, Finset.sum_apply]
  simp only [mZ_apply_inl]
  by_cases hr : r = τ
  · subst hr
    simp
  · simp [hr]

theorem rMask_flip_roZ_ne {τ : Fin (T + 1)} {U : Finset (Fin S.sh.nZ)} {r : Fin (T + 1)}
    {b : Fin S.sh.nZ} (h : rMask τ U ⬝ᵥ (faultModelT S).flipVec (.roZ r b) ≠ 0) :
    r = τ ∧ b ∈ U := by
  rw [flip_roZ (zSupp_rMask τ U), rMask_apply_inl] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem rMask_flip_roF (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (q : V) :
    rMask τ U ⬝ᵥ (faultModelT S).flipVec (.roF q) = 0 := by
  rw [flip_roF (zSupp_rMask τ U), rMask, Finset.sum_apply]
  exact Finset.sum_eq_zero fun b _ => mZ_apply_inr τ b q

/-! ### Disjointness and distance -/

/-- The `Z`-gate case of `rMask_disj`: a fault on a `Z`-check gate of round `τ i < τ j` does not
flip both cuts. -/
theorem rMask_zg_not_both {τi τj : Fin (T + 1)} {Ui Uj : Finset (Fin S.sh.nZ)} (hij : τi < τj)
    (hout : ∀ b ∈ Ui, ∀ k q, S.tZ τi b k = some q → zU τj Uj q = 0) (b : Fin S.sh.nZ)
    (k : Fin S.sh.W) (τq τb : Option SinglePauliType)
    (hi : rMask τi Ui ⬝ᵥ (faultModelT S).flipVec (.zg τi b k τq τb) ≠ 0)
    (hj : rMask τj Uj ⬝ᵥ (faultModelT S).flipVec (.zg τi b k τq τb) ≠ 0) : False := by
  rw [rMask_flip_zg_lt Uj hij] at hj
  have hj' := right_ne_zero_of_mul hj
  cases hq : S.tZ τi b k with
  | none => rw [hq] at hj'; exact hj' rfl
  | some q =>
      rw [hq] at hj'
      refine hi (rMask_flip_zg_eq b k hq (fun b' hb' k' h => hj' ?_) τq τb)
      exact hout b' hb' k' q h

/-- **Disjointness of round cuts.** Round cuts at distinct rounds, on data parities `zU (τ i) (U i)`
with disjoint supports satisfying the ordered hook condition and commuting with the `X`-checks of
all earlier rounds, are flipped by no common fault, provided the qubits measured by an earlier
cut lie outside the parities of the later cuts. -/
theorem rMask_disj {D : ℕ} (τ : Fin D → Fin (T + 1)) (U : Fin D → Finset (Fin S.sh.nZ))
    (hτ : Function.Injective τ)
    (hdisj : ∀ q i j, zU (τ i) (U i) q ≠ 0 → zU (τ j) (U j) q ≠ 0 → i = j)
    (hhook : ∀ r a k u v i j, r ≤ τ i → r ≤ τ j → hookFlipT S r (zU (τ i) (U i)) a k u v ≠ 0 →
      hookFlipT S r (zU (τ j) (U j)) a k u v ≠ 0 → i = j)
    (hXz : ∀ i r a, r ≤ τ i → S.hX r a ⬝ᵥ zU (τ i) (U i) = 0)
    (hout : ∀ i j, τ i < τ j → ∀ b ∈ U i, ∀ k q, S.tZ (τ i) b k = some q →
      zU (τ j) (U j) q = 0)
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) (i j : Fin D)
    (hi : rMask (τ i) (U i) ⬝ᵥ (faultModelT S).flipVec μ ≠ 0)
    (hj : rMask (τ j) (U j) ⬝ᵥ (faultModelT S).flipVec μ ≠ 0) : i = j := by
  cases μ with
  | idle r q τp =>
      rw [rMask_flip_idle] at hi hj
      have hi' := right_ne_zero_of_mul hi
      have hj' := right_ne_zero_of_mul hj
      split_ifs at hi' hj'
      · exact hdisj q i j hi' hj'
      all_goals exact absurd rfl ‹_›
  | xg r a k τa τq =>
      rw [rMask_flip_xg] at hi hj
      split_ifs at hi hj with h1 h2
      · exact hhook r a k _ _ i j h1 h2 hi hj
      all_goals exact absurd rfl ‹_›
  | zg r b k τq τb =>
      rcases lt_trichotomy r (τ i) with h1 | h1 | h1 <;>
        rcases lt_trichotomy r (τ j) with h2 | h2 | h2
      · rw [rMask_flip_zg_lt _ h1] at hi
        rw [rMask_flip_zg_lt _ h2] at hj
        exact eq_of_zAt_ne hdisj (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
      · subst h2
        exact (rMask_zg_not_both h1 (hout j i h1) b k τq τb hj hi).elim
      · exact absurd (rMask_flip_zg_gt _ h2 b k τq τb) hj
      · subst h1
        exact (rMask_zg_not_both h2 (hout i j h2) b k τq τb hi hj).elim
      · exact hτ (h1.symm.trans h2)
      · exact absurd (rMask_flip_zg_gt _ h2 b k τq τb) hj
      all_goals exact absurd (rMask_flip_zg_gt _ h1 b k τq τb) hi
  | prepX r a τp =>
      rw [rMask_flip_prepX] at hi
      split_ifs at hi with h1
      · rw [hXz i r a h1, mul_zero] at hi; exact absurd rfl hi
      · rw [mul_zero] at hi; exact absurd rfl hi
  | prepZ r b τp =>
      exact hτ ((rMask_flip_prepZ_ne hi).1.symm.trans (rMask_flip_prepZ_ne hj).1)
  | roZ r b =>
      exact hτ ((rMask_flip_roZ_ne hi).1.symm.trans (rMask_flip_roZ_ne hj).1)
  | roF q =>
      rw [rMask_flip_roF] at hi
      exact absurd rfl hi

/-- **The circuit-level distance from round cuts.** If each round cut is the observable plus a
combination of the kept detectors, then disjoint round cuts certify the distance. -/
theorem distGE_memDemT_of_rMask {D : ℕ} (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (w : Fin (circT S).numMeas → F2) (a : Fin D → Fin (T + 2) × Fin S.sh.nZ → F2)
    (τ : Fin D → Fin (T + 1)) (U : Fin D → Finset (Fin S.sh.nZ))
    (hm : ∀ i, ∑ c, a i c • detRowE E c + w = rMask (τ i) (U i))
    (hτ : Function.Injective τ)
    (hdisj : ∀ q i j, zU (τ i) (U i) q ≠ 0 → zU (τ j) (U j) q ≠ 0 → i = j)
    (hhook : ∀ r a k u v i j, r ≤ τ i → r ≤ τ j → hookFlipT S r (zU (τ i) (U i)) a k u v ≠ 0 →
      hookFlipT S r (zU (τ j) (U j)) a k u v ≠ 0 → i = j)
    (hXz : ∀ i r a, r ≤ τ i → S.hX r a ⬝ᵥ zU (τ i) (U i) = 0)
    (hout : ∀ i j, τ i < τ j → ∀ b ∈ U i, ∀ k q, S.tZ (τ i) b k = some q →
      zU (τ j) (U j) q = 0) :
    (memDemT S E w).DistGE D := by
  refine DistProblem.distGE_of_cuts _ a
    (fun i μ => rMask (τ i) (U i) ⬝ᵥ (faultModelT S).flipVec μ) (fun i μ => ?_)
    (rMask_disj τ U hτ hdisj hhook hXz hout)
  simp only [memDemT_H_apply, memDemT_L_apply, ← hm i, add_dotProduct, sum_dotProduct,
    smul_dotProduct, smul_eq_mul]

/-! ### Telescoping detectors -/

theorem sum_detRow_le (b : Fin S.sh.nZ) (n : ℕ) (hn : n ≤ T) :
    ∑ t : Fin (T + 2), (if t.val ≤ n then (1 : F2) else 0) • detRow (t, b) =
      (mZ ⟨n, by omega⟩ b : Fin (circT S).numMeas → F2) := by
  induction n with
  | zero =>
      rw [Finset.sum_eq_single (0 : Fin (T + 2))]
      · simp [detRow]
      · intro t _ ht
        rw [ite_eq_right (fun h => ht (Fin.ext (by simpa using h))), zero_smul]
      · simp
  | succ n ih =>
      have hsplit : ∀ t : Fin (T + 2), (if t.val ≤ n + 1 then (1 : F2) else 0) =
          (if t.val ≤ n then 1 else 0) + (if t = ⟨n + 1, by omega⟩ then 1 else 0) := by
        intro t
        by_cases h1 : t.val ≤ n
        · have : t ≠ ⟨n + 1, by omega⟩ := fun h => by rw [h] at h1; simp at h1
          simp [h1, this, show t.val ≤ n + 1 by omega]
        · by_cases h2 : t = ⟨n + 1, by omega⟩
          · rw [h2]; simp
          · have : ¬ t.val ≤ n + 1 := fun h =>
              h2 (Fin.ext (by simp only; omega))
            simp [h1, h2, this]
      have ih' := ih (by omega)
      simp only [ite_smul, one_smul, zero_smul] at ih'
      simp only [hsplit, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [ih']
      simp only [detRow, show n + 1 ≤ T from hn, dite_true, show 0 < n + 1 by omega,
        Nat.add_sub_cancel]
      rw [add_left_comm, F2.vec_add_self, add_zero]

theorem sum_detRow_window (b : Fin S.sh.nZ) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) :
    ∑ t : Fin (T + 2), (if m < t.val ∧ t.val ≤ n then (1 : F2) else 0) • detRow (t, b) =
      (mZ ⟨n, by omega⟩ b + mZ ⟨m, by omega⟩ b : Fin (circT S).numMeas → F2) := by
  rw [← sum_detRow_le b n hn, ← sum_detRow_le b m (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← add_smul]
  congr 1
  by_cases h1 : t.val ≤ m
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
    decide
  · by_cases h2 : t.val ≤ n
    · simp [h1, h2, show m < t.val by omega]
    · simp [h1, h2]

end TVExtraction
