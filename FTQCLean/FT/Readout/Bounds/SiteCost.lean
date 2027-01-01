/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Schedule
import FTQCLean.Codes.Quantum.Small.Light1000Optimal

/-!
# Balanced site loads for the 988-qubit payload

On 1,000 qubits the minimum number of check incidences is 7,864.
The presentation in `Light1000` distributes them as evenly as
possible. This simultaneously minimizes every nondecreasing
discrete convex function of the load, summed over the sites.
-/

open Finset StabCode PauliReadout

namespace Light1000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {S : StabCode ι}
  {M : κ → Pauli ι} {f : ℕ → ℝ}

/-- A unit of load never costs less than the previous unit. -/
def ConvexCost (f : ℕ → ℝ) : Prop :=
  Monotone f ∧ Monotone (fun j => f (j + 1) - f j)

theorem ConvexCost.line (hf : ConvexCost f) (m n : ℕ) :
    f m + ((n : ℝ) - m) * (f (m + 1) - f m) ≤ f n := by
  have h (x y : ℕ) (hxy : x ≤ y) :
      m ≤ x → f x + ((y : ℝ) - x) * (f (m + 1) - f m) ≤ f y := by
    intro hxm
    induction y, hxy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      have hh : f (m + 1) - f m ≤ f (y + 1) - f y := hf.2 (hxm.trans hy)
      push_cast
      linarith
  rcases le_total m n with hmn | hnm
  · exact h m n hmn le_rfl
  have hh : ∀ j, n ≤ j → j ≤ m →
      f j ≤ f n + ((j : ℝ) - n) * (f (m + 1) - f m) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro hj'
      have h₁ : f (j + 1) - f j ≤ f (m + 1) - f m := hf.2 (by omega)
      push_cast
      linarith [ih (by omega)]
  linarith only [hh m hnm le_rfl]

/-- A maximum site load of seven is impossible even if the check
list is redundant or the distance target is exceeded. -/
theorem site_peak (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) (hM : S.IsGeneratedBy M) : ∃ i, 8 ≤ #(rows M i) := by
  have hw := (lower hn hk hd hM).2.1
  rw [sum_rows] at hw
  by_contra! hh
  have hu := sum_le_card_nsmul univ (fun i => #(rows M i)) 7
    (fun i _ => Nat.le_of_lt_succ (hh i))
  rw [card_univ, hn, smul_eq_mul] at hu
  omega

/-- Total site cost without any restriction on row weights. -/
def siteCost (M : κ → Pauli ι) (f : ℕ → ℝ) := ∑ i, f #(rows M i)

theorem site_cost_lower (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) (hM : S.IsGeneratedBy M) (hf : ConvexCost f) :
    136 * f 7 + 864 * f 8 ≤ siteCost M f := by
  have hw := (lower hn hk hd hM).2.1
  rw [sum_rows] at hw
  have hb : (7864 : ℝ) ≤ ∑ i, (#(rows M i) : ℝ) := by exact_mod_cast hw
  have hu := sum_le_sum (s := univ) fun i _ => hf.line 7 #(rows M i)
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, sum_const,
    card_univ, hn, nsmul_eq_mul, nsmul_eq_mul] at hu
  push_cast at hu
  have hf₀ := sub_nonneg.mpr (hf.1 (by decide : 7 ≤ 8))
  unfold siteCost
  linarith only [hu, mul_le_mul_of_nonneg_right hb hf₀]

theorem site_cost_eq (hn : Fintype.card ι = 1000) (hw : ∑ j, (M j).weight = 7864)
    (hc : ∀ i, 7 ≤ #(rows M i) ∧ #(rows M i) ≤ 8) (f : ℕ → ℝ) :
    siteCost M f = 136 * f 7 + 864 * f 8 := by
  rw [sum_rows] at hw
  have hb : ∑ i, (#(rows M i) : ℝ) = 7864 := by exact_mod_cast hw
  have he (i : ι) :
      f #(rows M i) = f 7 + ((#(rows M i) : ℝ) - 7) * (f 8 - f 7) := by
    obtain ⟨h₁, h₂⟩ := hc i
    rcases (show #(rows M i) = 7 ∨ #(rows M i) = 8 by omega) with h | h <;>
      rw [h] <;> push_cast <;> ring
  unfold siteCost
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hb, sum_const, sum_const, card_univ, hn,
    nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **Simultaneous minimum.** One presentation attains the site
cost for every increasing convex tariff and also minimizes total
support, peak row weight and check count. -/
theorem balanced :
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000)),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.distance = 3 ∧ S.DistGE 3 ∧
      (∀ j, (M j).weight = if j.val = 0 then 648 else 656) ∧
      ∑ j, (M j).weight = 7864 ∧ (∀ i, 7 ≤ #(rows M i) ∧ #(rows M i) ≤ 8) ∧
      ∀ f : ℕ → ℝ, siteCost M f = 136 * f 7 + 864 * f 8 := by
  obtain ⟨S, M, hM, hk, he, hd, hr, hw, hc⟩ := achieved
  exact ⟨S, M, hM, hk, he, hd, hr, hw, hc, site_cost_eq (Fintype.card_fin _) hw hc⟩

/-- Quadratic site costs count pairs of checks sharing data. -/
theorem overlap_lower (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) (hM : S.IsGeneratedBy M) :
    27048 ≤ ∑ i, (#(rows M i)).choose 2 := by
  let f (n : ℕ) := (n.choose 2 : ℝ)
  have hh (n : ℕ) : f (n + 1) - f n = n := by
    simp [f, Nat.choose_succ_succ]
  have hf : ConvexCost f := by
    refine ⟨fun _ _ h => Nat.cast_le.mpr (Nat.choose_le_choose _ h), ?_⟩
    simp_rw [hh]
    exact fun _ _ h => Nat.cast_le.mpr h
  have hv := site_cost_lower hn hk hd hM hf
  norm_num [f, siteCost] at hv
  exact_mod_cast hv

end Light1000
