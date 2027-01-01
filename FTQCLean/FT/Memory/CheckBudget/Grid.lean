/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Provision
import FTQCLean.Stabilizer.CodeFamilies.PowerChecks

/-!
# Memory blocks with power checks

Two uses of the explicit binary grids. First, in a window of error
budgets where single-error correction is both necessary and sufficient,
packing can determine the exact minimum length. Second, a separate
high-rate sizing law uses at most three extension-field checks per two
correctable errors. The extension degree need only cover the proposed
block length, and the rate denominator absorbs grid alignment.
-/

open Finset IsLocalStochastic.Count QCode.PowerChecks

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {block : J → B} {p ε : ℝ} {n k m s w : ℕ}

/-- General sufficient condition for a block with a specified check budget. -/
theorem stores_of_checks {r : ℕ} (hc : ∃ S : StabCode (Fin n),
    S.rank ≤ r ∧ S.DistGE (2 * s + 1)) (hk : k + r ≤ n) (hs : s < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : Fintype.card J * sharp n (s + 1) p ≤ ε) :
    Stores n k block p ε := by
  obtain ⟨S,hr,hd⟩ := hc
  obtain ⟨M,hM⟩ := S.exists_isBasis
  have h := S.rank_add_numLogical
  rw [Fintype.card_fin] at h
  have hu := reliable_of_distance hM.isGeneratedBy block hp hp'
    (show s + 1 ≤ Fintype.card (Fin n) by simpa) (hd.anti (by omega))
  exact ⟨S,M,hM,by omega,hu.mono (by simpa using he)⟩

/-- The number of checks cannot be decreased by changing the code
or processing the full history jointly. -/
theorem Stores.packing [Nonempty J] (hs : Stores n k block p ε) (hk : 1 ≤ k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (ht : 2 * ε < Fintype.card J * p ^ s) :
    k + 4 * s ≤ n ∧ QCode.volume s n ≤ 2 ^ (n - k) := by
  obtain ⟨S,M,hM,hk',hr⟩ := hs
  have h := S.rank_add_numLogical
  obtain ⟨h₁,_,h₂⟩ := hr.redundancy hM.isGeneratedBy (hk.trans hk') hp hp' he ht
  rw [Fintype.card_fin] at h h₂
  exact ⟨by omega, h₂.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A length at which the packing inequality fails remains excluded
at every shorter length, including the case of degenerate codes. -/
private theorem single_packing {a : ℕ} (h : 1 ≤ a) (h' : a ≤ n)
    (ha : 1 + 3 * a ≤ 2 ^ (a - k)) (hk : k ≤ a) : 1 + 3 * n ≤ 2 ^ (n - k) := by
  induction n,h' using Nat.le_induction with
  | base => exact ha
  | succ b hb ih =>
    rw [Nat.succ_sub (hk.trans hb),pow_succ]
    omega

/-- **Exact minimum** at single-error correction. The threshold
on `p` is explicit, and each inequality can be checked rationally. -/
theorem exact_single [Nonempty J] (block : J → B)
    (hm : 3 ≤ m) (hn : n ≤ 2 ^ m) (hdn : 8 ∣ n) (hk : k + (m + 2) = n)
    (hk' : 1 ≤ k) (hpack : 2 ^ (m + 1) < 1 + 3 * (n - 1))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    (hl : 2 * ε < Fintype.card J * p)
    (hu : Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε) :
    IsLeast {a : ℕ | Stores a k block p ε} n := by
  refine ⟨stores_of_checks (s := 1) (single_grid hm hn hdn) hk.le (by omega) hp hp'
    ((mul_le_mul_of_nonneg_left (sharp_le_choose (by omega) hp hp') (Nat.cast_nonneg _)).trans hu),
    ?_⟩
  intro a ha
  by_contra! h
  have hc : Stores a k block p ε := ha
  obtain ⟨ha',ha''⟩ := hc.packing (s := 1) hk' hp hp' he (by rwa [pow_one])
  have hv : 1 + 3 * a ≤ 2 ^ (a - k) := by
    simpa [QCode.volume,sum_range_succ] using ha''
  have hh := single_packing (n := n - 1) (by omega) (by omega) hv (by omega)
  rw [show n - 1 - k = m + 1 by omega] at hh
  exact hpack.not_ge hh

/-- Upper bound on block length per correctable error while the
degree stays below `2w`. -/
def gridStep (w : ℕ) := 2 ^ w * (2 + 3 * w)

/-- Round the required address space up to an extension of even degree. -/
def degree (w s : ℕ) := evenDegree 2 (2 ^ w * (2 + 3 * s * w))

def gridChecks (w s : ℕ) := 2 + count 2 2 s * degree w s

def gridWidth (w s : ℕ) := 2 ^ w * gridChecks w s

theorem grid_cost (hc : 2 + 3 * s * w ≤ 2 ^ w) :
    w ≤ degree w s ∧ degree w s ≤ 2 * w ∧
    gridChecks w s ≤ 2 + 3 * s * w ∧ gridWidth w s ≤ 2 ^ degree w s := by
  obtain ⟨hl,hu⟩ := evenDegree_bounds 2 (2 ^ w * (2 + 3 * s * w))
  have ha : Nat.clog 2 (2 ^ w * (2 + 3 * s * w)) ≤ 2 * w := by
    apply Nat.clog_le_of_le_pow
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_left _ hc
  have h₁ : degree w s ≤ 2 * w := by
    unfold degree evenDegree
    omega
  have h₂ : 2 ^ w * (2 + 3 * s * w) ≤ 2 ^ degree w s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hl
  have h₃ : w ≤ degree w s := by
    rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    exact (le_mul_of_one_le_right (Nat.zero_le _) (by omega)).trans h₂
  have hj : 2 * count 2 2 s ≤ 3 * s := by
    have h := count_le (by decide : 1 < 2) s
    omega
  have h₄ : gridChecks w s ≤ 2 + 3 * s * w := by
    unfold gridChecks
    refine Nat.add_le_add_left ((Nat.mul_le_mul_left _ h₁).trans ?_) _
    rw [← mul_assoc,mul_comm _ 2]
    exact Nat.mul_le_mul_right _ hj
  exact ⟨h₃,h₁,h₄,(Nat.mul_le_mul_left _ h₄).trans h₂⟩

/-- The address range and grid dimensions are verified by two
integer tests. No numerical search for quantum codes is needed. -/
theorem grid_works (hw : 1 ≤ w) (hs : 1 ≤ s)
    (hc : 2 + 3 * s * w ≤ 2 ^ w) (hd : dimension 2 s ≤ w)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * sharp (gridStep w * s) (s + 1) p ≤ ε) :
    AtRate (gridWidth w s) w block p ε := by
  obtain ⟨hl,_,hr,hn⟩ := grid_cost hc
  have hu : gridWidth w s ≤ gridStep w * s := by
    rw [gridWidth,gridStep,mul_assoc]
    refine Nat.mul_le_mul_left _ (hr.trans ?_)
    rw [add_mul,mul_right_comm 3]
    omega
  have hdiv : 2 ^ w ∣ gridWidth w s := dvd_mul_right _ _
  obtain ⟨C,hC,hD⟩ := power_grid (r := 2) le_rfl (dvd_mul_right _ _) hd hl hn hdiv
  have hs' : s < gridWidth w s := by
    have h : s ≤ s * w := le_mul_of_one_le_right (Nat.zero_le _) hw
    rw [mul_assoc 3] at hc
    refine lt_of_lt_of_le (by omega : s < 2 ^ w) ?_
    exact le_mul_of_one_le_right (Nat.zero_le _) (by unfold gridChecks; omega)
  have hC' : C.rank ≤ gridChecks w s := hC
  have hn' : gridChecks w s < gridWidth w s :=
    lt_mul_of_one_lt_left (by unfold gridChecks; omega) (Nat.one_lt_pow (by omega) (by decide))
  obtain ⟨M,hM⟩ := C.exists_isBasis
  have hk := C.rank_add_numLogical
  rw [Fintype.card_fin] at hk
  refine ⟨C,M,hM,by omega,?_,?_⟩
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ hC'
  have h := reliable_of_distance hM.isGeneratedBy block hp hp'
    (show s + 1 ≤ Fintype.card (Fin (gridWidth w s)) by simpa) (hD.anti (by omega))
  refine h.mono ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (sharp_mono hu le_rfl hs' hp hp') (Nat.cast_nonneg _)).trans he

/-- Pauli power-check alternative to `plan_works`. -/
theorem grid_plan_works [Nonempty J] (block : J → B) (hw : 1 ≤ w)
    (hp : 0 < p) (hp' : p < (gridStep w : ℝ)⁻¹) (he : 0 < ε) (he' : ε < 1)
    (hc : let s := steps (gridStep w) (Fintype.card J) p ε
          2 + 3 * s * w ≤ 2 ^ w ∧ dimension 2 s ≤ w) :
    AtRate (gridWidth w (steps (gridStep w) (Fintype.card J) p ε)) w block p ε := by
  have hg : 1 < gridStep w := by
    have h := Nat.one_le_two_pow (n := w)
    unfold gridStep
    exact lt_of_lt_of_le (by omega : 1 < 2 + 3 * w) (le_mul_of_one_le_left (Nat.zero_le _) h)
  have hg' : (1 : ℝ) < gridStep w := by exact_mod_cast hg
  obtain ⟨hs,h⟩ := steps_spec (m := Fintype.card J) Fintype.card_pos hg hp hp' he he'
  exact grid_works hw hs hc.1 hc.2 hp.le (hp'.trans (inv_lt_one_of_one_lt₀ hg')).le h

end StabCode.Memory
