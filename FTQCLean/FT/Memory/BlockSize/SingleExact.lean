/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleSize
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
import FTQCLean.FT.Memory.BlockSize.RateLower
import FTQCLean.FT.Memory.CheckBudget.DirectSum

/-!
# Exact operational block size at the one-fault scale

Two new inverse formulas for the ideal-increment model. A risk
budget below one singleton per stage forces distance three even
for joint processing. If every pair fits in the budget at the
predicted length, that length is attained. No rounding of payload,
block length or reciprocal rate deficit is needed.
-/

open IsLocalStochastic.Count

namespace StabCode.Memory

variable {a n k : ℕ} {p ε : ℝ} {J B : Type*} [Fintype J] [DecidableEq J]
  [DecidableEq B] {block : J → B}

theorem Stores.singleSize [Nonempty J] (h : Stores n k block p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p) :
    StabCode.singleSize k ≤ n := by
  obtain ⟨S, M, hm, hk, hr⟩ := h
  have hd : S.DistGE 3 :=
    hr.distance_sharp hm.isGeneratedBy hp hp' he (t := 1) (by rwa [pow_one])
  exact hd.singleSize_le hk

theorem AtDensity.densitySize [Nonempty J] (h : AtDensity n a block p ε)
    (ha : 2 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p) :
    StabCode.densitySize a ≤ n := by
  obtain ⟨S, M, hm, hk, hw, hr⟩ := h
  have hd : S.DistGE 3 :=
    hr.distance_sharp hm.isGeneratedBy hp hp' he (t := 1) (by rwa [pow_one])
  exact SingleRate.optimal ⟨S, hk, hw, hd⟩ ha

theorem reliable_pairs {S : StabCode (Fin n)} {κ : Type*} {M : κ → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hn : 2 ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε) :
    Reliable S M block p ε := by
  refine (reliable_of_distance hm block hp hp' (t := 2) (by simpa) hd).mono ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (sharp_le_choose hn hp hp') (Nat.cast_nonneg _)).trans hu

/-- An exact test at fixed length in the single-error risk window. -/
theorem stores_single_iff [Nonempty J] (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ε < 1) (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε) :
    Stores n k block p ε ↔ singleSize k ≤ n := by
  refine ⟨fun h => h.singleSize hp hp' he hl, fun h => ?_⟩
  obtain ⟨S, hk, hd⟩ := singleSize_iff.mp h
  obtain ⟨M, hm⟩ := S.exists_isBasis
  exact ⟨S, M, hm, hk.ge, reliable_pairs hm.isGeneratedBy hd hn hp hp' hu⟩

/-- **Exact inverse at fixed payload.** The upper tail need only
fit at the minimum, regardless of the available physical budget. -/
theorem within_single_iff [Nonempty J] (hk : 1 ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ε < 1) (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * ((singleSize k).choose 2 * p ^ 2) ≤ ε) :
    (∃ m ≤ n, Stores m k block p ε) ↔ singleSize k ≤ n := by
  refine ⟨fun ⟨_, hm, h⟩ => (h.singleSize hp hp' he hl).trans hm, fun h => ?_⟩
  have := (singleSize_bounds hk).1
  have := singleBase_ge k
  exact ⟨_, h, (stores_single_iff (by omega) hp hp' he hl hu).mpr le_rfl⟩

/-- **Exact inverse at fixed rate.** Applicable to every integer
denominator `a ≥ 2`. The minimum is witnessed by a nonempty code. -/
theorem minimumBlock_single [Nonempty J] (ha : 2 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ε < 1) (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * ((densitySize a).choose 2 * p ^ 2) ≤ ε) :
    AtDensity (densitySize a) a block p ε ∧ minimumBlock a block p ε = densitySize a := by
  obtain ⟨S, hk, hw, hd⟩ := densitySize_attained ha
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have hn := rains_odd_all (t := 1) hk hd
  rw [Fintype.card_fin] at hn
  have ht : AtDensity (densitySize a) a block p ε :=
    ⟨S, M, hm, hk, hw, reliable_pairs hm.isGeneratedBy hd (by omega) hp hp' hu⟩
  obtain ⟨hh, hv⟩ := minimumBlock_spec ht
  exact ⟨ht, le_antisymm hv (hh.densitySize ha hp hp' he hl)⟩

end StabCode.Memory
