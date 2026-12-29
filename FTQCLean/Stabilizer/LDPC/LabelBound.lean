/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.BinaryRate
import FTQCLean.Stabilizer.LDPC.Distance

/-!
# From the coupled incidence bound to stabilizer codes

The generating family may be redundant. The bound uses the rank of a basis
selected from it and the number of sites using three labels in the original
list. The latter quantity can be dropped altogether by setting b to zero.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}
  {w q m b a t d : ℕ}

/-- Sites at which X, Y, and Z all occur among the given checks. -/
noncomputable def threeSites (M : κ → Pauli ι) : Finset ι := by
  classical
  exact univ.filter fun i => ∀ a : Letter, a ≠ 0 → ∃ j, letter i (M j).toSymp = a

@[simp] theorem mem_threeSites {i : ι} :
    i ∈ threeSites M ↔ ∀ a : Letter, a ≠ 0 → ∃ j, letter i (M j).toSymp = a := by
  classical
  simp [threeSites]

theorem tricolored_subset {μ : Type*} [Fintype μ] (u : μ → κ) :
    tricolored (fun j => (M (u j)).toSymp) ⊆ threeSites M := by
  intro i hi
  have he := Finset.eq_of_subset_of_card_le (palette_subset (fun j => (M (u j)).toSymp) i)
    (by rw [card_axes]; exact (mem_tricolored _).1 hi)
  refine mem_threeSites.2 fun a ha => ?_
  have h : a ∈ palette (fun j => (M (u j)).toSymp) i := by rwa [he, mem_axes]
  obtain ⟨j, hj⟩ := ((mem_palette _).1 h).2
  exact ⟨u j, hj⟩

/-- The finite coupled bound with an arbitrary valid shortening schedule.
No assumption of CSS form or a bound on column degree is imposed. -/
theorem label_bound (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q) (hm' : 0 < m)
    (ha : (1 + b) * a + 3 + b ≤ w)
    (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ w)
    (hs : q * w ^ t ≤ savings w a t) (hm : q ^ m * (S.rank + 1) < (q + 1) ^ m)
    (hd : S.DistGE d) (hl : budget m w q t < d) :
    q * (siteCoeff w b * Fintype.card ι) ≤ q * (rowCoeff w b * S.rank) +
      q * b * (margin w b + 2) * (threeSites M).card +
      2 * (w + 2) * (S.rank + q + 1) + remainder w b * Fintype.card ι := by
  obtain ⟨u, he, _⟩ := hM.exists_hat_basis
  rw [← Fintype.card_fin S.rank] at hm
  have h := binary_bound (g := fun i => (M (u i)).toSymp) hw hb hq hm' ha (fun i => hg (u i))
    hs hm (protected_of_span he hd hl)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  have := tricolored_subset (M := M) u
  gcongr

/-- Largest integral slack per deleted site in the outer shortening rule. -/
def allowance (w b : ℕ) := (w - (3 + b)) / (1 + b)

theorem allowance_le (hw : 4 ≤ w) (hb : b ≤ 1) :
    (1 + b) * allowance w b + 3 + b ≤ w := by
  have := Nat.mul_div_le (w - (3 + b)) (1 + b)
  unfold allowance
  omega

/-- A block-length independent factor multiplying the binary logarithm in the
finite distance cutoff. -/
def cutoff (w b q : ℕ) :=
  (2 * q + 1) * Frame.innerCost w q * (q * (w - 1) ^ depth w (allowance w b) q)

theorem cutoff_ge (hw : 4 ≤ w) (hq : 0 < q) (b : ℕ) : q ≤ cutoff w b q := by
  unfold cutoff Frame.innerCost
  exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

/-- Asymptotic numerator of the bound without its three-label correction. -/
def logicalCoeff (w b : ℕ) := margin w b * (w - (3 + b))

/-- Finite-size correction in units of the inverse tolerance. -/
def errorCoeff (w b : ℕ) := remainder w b + 4 * (w + 2)

theorem coeff_identity (hw : 4 ≤ w) (hb : b ≤ 1) :
    logicalCoeff w b + siteCoeff w b = rowCoeff w b := by
  unfold logicalCoeff siteCoeff rowCoeff
  linarith only [congrArg (margin w b * ·) (Nat.sub_add_cancel (show 3 + b ≤ w by omega))]

/-- **Logarithmic distance tradeoff.** If the distance exceeds the indicated
multiple of log₂(n+1), then the rate obeys the coupled bound with a correction
of order 1/q. The bound also holds for codes that encode zero qubits. -/
theorem logical_label_bound (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q)
    (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ w) (hd : S.DistGE d)
    (hl : cutoff w b q * (Nat.log 2 (Fintype.card ι + 1) + 1) < d) :
    q * (rowCoeff w b * S.numLogical) ≤
      (q * logicalCoeff w b + errorCoeff w b) * Fintype.card ι +
        q * b * (margin w b + 2) * (threeSites M).card := by
  by_cases hk : S.numLogical = 0
  · simp [hk]
  have hn : d ≤ Fintype.card ι :=
    Nat.cast_le.1 ((StabCode.le_distance_iff.2 hd).trans (StabCode.distance_le_card hk))
  have hq' : q + 1 ≤ Fintype.card ι :=
    (Nat.succ_le_of_lt (lt_of_le_of_lt ((cutoff_ge hw hq b).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hl)).trans hn
  let L := Nat.log 2 (Fintype.card ι + 1) + 1
  have hL : 0 < L := Nat.succ_pos _
  have hm : q ^ (q * L) * (S.rank + 1) < (q + 1) ^ (q * L) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right S.rank_le_card 1))
      (pow_growth hq (show q ≤ q * 1 by simp) _)
  have hcut : budget (q * L) w q (depth w (allowance w b) q) < d := by
    refine lt_of_le_of_lt ?_ hl
    change _ ≤ cutoff w b q * L
    unfold cutoff budget
    rw [mul_right_comm _ _ L, mul_right_comm _ (Frame.innerCost w q) L]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by linarith only [hL]))
  have h := label_bound hw hb hq (Nat.mul_pos hq hL) (allowance_le hw hb) hM hg
    (savings_depth (by omega : 0 < w) (allowance w b) q) hm hd hcut
  have hr : S.rank + q + 1 ≤ 2 * Fintype.card ι := by have := S.rank_le_card; omega
  unfold errorCoeff
  linarith only [h, Nat.mul_le_mul_left (2 * (w + 2)) hr,
    congrArg (fun x => q * (rowCoeff w b * x)) S.rank_add_numLogical,
    congrArg (fun x => q * (x * Fintype.card ι)) (coeff_identity hw hb)]

end CheckWeight
