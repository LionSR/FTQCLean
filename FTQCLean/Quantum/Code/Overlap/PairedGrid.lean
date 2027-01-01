/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.PairedCode
import FTQCLean.ForMathlib.Algebra.QuadraticNodes

/-!
# A high-overlap qubit code with quadratic loss in distance

Quadratically spaced pairs, each separated by just two, have a
summable relative shell ratio. The translated singleton correction
has the same order of cost as the nonvacuum pairs. Together they give
vacuum rejection at most `42 d²/N` at all lengths `N ≥ (16 d²+1)(d+3)`.
The code need not have sparse checks.
-/

open Finset Lagrange Module

namespace Dicke.Paired

variable {α : Type*} [Fintype α] [DecidableEq α] {a : α → ℕ} {o : α} {g c d n L : ℕ}

/-- Mass estimate using three quantities of the unshifted grid.
The reciprocal row sums, largest relative barycentric weight and
total relative shell ratio outside the vacuum suffice. -/
theorem mass_le (h : Paired a o g c d n) {Q M T : ℝ}
    (hQ : ∀ i, ∑ j ∈ univ.erase i, 1 / |(a i : ℝ) - a j| ≤ Q)
    (hq : 0 ≤ Q) (hr : 4 * Q * c ≤ 1)
    (hM : 0 ≤ M) (hb : ∀ i, |signWeight a o i| ≤ M)
    (hT : ∑ i ∈ univ.erase o, relative n g (a i) ≤ T) :
    mass a o n g c ≤ 1 + M * T + 2 * Q * M * g * (1 + T) := by
  let v (i : α) := ((a i + c : ℕ) : ℝ)
  let y (i : α) := (a i : ℝ)
  let z (i : α) := ((a i + g : ℕ) : ℝ)
  let u (i : α) := relative n g (a i)
  have hv : Function.Injective v := fun _ _ e =>
    h.injective (Nat.add_right_cancel (Nat.cast_injective e))
  have he (i : α) : normalizedWeight v o i = signWeight a o i := by
    simp only [v, Nat.cast_add, normalizedWeight_shift, signWeight]
  have hvQ (i : α) : ∑ j ∈ univ.erase i, 1 / |v i - v j| ≤ Q := by
    simpa only [v, Nat.cast_add, add_sub_add_right_eq_sub] using hQ i
  have hgc : (g : ℝ) ≤ c := by exact_mod_cast (show g ≤ c by have := h.gap; omega)
  have hy (i : α) : |y i - v i| ≤ (c : ℝ) := by simp [v, y]
  have hz (i : α) : |z i - v i| ≤ (c : ℝ) := by
    simp only [z, v, Nat.cast_add, add_sub_add_left_eq_sub, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) g]
  have hg (i : α) : |z i - y i| ≤ (g : ℝ) := by simp [z, y]
  have hs : 2 * ∑ j, max (shiftMass a o n g c j) 0 ≤ 4 * Q * M * g * ∑ i, u i := by
    have hcost := positive_correction_le hv hvQ hq (Nat.cast_nonneg _) hr hM
      (a := o) (fun i => (congrArg abs (he i)).le.trans (hb i)) hy hz hg
      (u := u) (fun _ => relative_nonneg _ _ _)
    simpa only [he] using! hcost
  have ha : ∑ i, u i ≤ 1 + T := by
    rw [← add_sum_erase _ _ (mem_univ o), show u o = 1 by
      rw [show u o = relative n g (a o) from rfl, h.zero, relative_zero]
      have := h.top o
      omega]
    exact add_le_add_right hT _
  have hc : ∑ i, population a o n g i ≤ 1 + M * T := by
    rw [← add_sum_erase _ _ (mem_univ o), h.population_zero]
    refine add_le_add_right (le_trans ?_ (mul_le_mul_of_nonneg_left hT hM)) _
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (relative_nonneg _ _ _)
  have hs' := hs.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  exact add_le_add hc (by linarith)

/-- The first member of each pair on an integer quadratic grid. -/
def grid (d L : ℕ) (i : Fin (d + 1)) := L * i.val ^ 2

theorem paired_grid (hd : 2 ≤ d) (hL : 16 * (d + 3) ≤ L)
    (hn : L * d ^ 2 + (d + 3) ≤ n) : Paired (grid d L) 0 2 (d + 3) d n := by
  have hsep (i j : Fin (d + 1)) (h : i < j) :
      grid d L i + (d + 3) + d < grid d L j := by
    have hp := Nat.pow_lt_pow_left (Fin.lt_def.mp h) (show 2 ≠ 0 by decide)
    have := Nat.mul_le_mul_left L hp
    rw [Nat.mul_succ] at this
    unfold grid
    omega
  refine ⟨by simp [grid], Fintype.card_fin _, by decide, hd, by omega,
    fun i => ?_, fun i j hij => ?_⟩
  · exact le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (by omega : i.val ≤ d) 2)) _) hn
  · exact (lt_or_gt_of_ne hij).imp (hsep i j) (hsep j i)

private theorem sum_relative_grid (hL : 0 < L) (hn : L * d ^ 2 + (d + 3) ≤ n) :
    ∑ i ∈ univ.erase (0 : Fin (d + 1)), relative n 2 (grid d L i) ≤ 4 / L := by
  have hsub : ∑ i ∈ univ.erase (0 : Fin (d + 1)), 1 / (i.val : ℝ) ^ 2 ≤ 2 := by
    refine le_trans (sum_le_sum_of_injOn Fin.val ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)) (sum_inv_sq d)
    · exact Fin.val_injective.injOn
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hh : 0 < i.val := Nat.pos_of_ne_zero
        (fun he => (mem_erase.mp hi).1 (Fin.ext he))
      exact mem_Ico.mpr ⟨hh, i.isLt⟩
  calc
    _ ≤ (2 / (L : ℝ)) * ∑ i ∈ univ.erase (0 : Fin (d + 1)), 1 / (i.val : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hh : 0 < i.val := Nat.pos_of_ne_zero
        (fun he => (mem_erase.mp hi).1 (Fin.ext he))
      have htop : grid d L i + 2 ≤ n := by
        have := Nat.mul_le_mul_left L (Nat.pow_le_pow_left (by omega : i.val ≤ d) 2)
        unfold grid
        omega
      refine (relative_two_le htop).trans ?_
      rw [div_mul_div_comm, mul_one]
      simp only [grid, Nat.cast_mul, Nat.cast_pow]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (le_add_of_nonneg_right zero_le_one)
    _ ≤ 4 / L := (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 / (L : ℝ))).trans_eq
      (by ring)

theorem mass_grid (hd : 2 ≤ d) (hL : 16 * (d + 3) ≤ L)
    (hn : L * d ^ 2 + (d + 3) ≤ n) :
    mass (grid d L) 0 n 2 (d + 3) ≤ 1 + 42 / (L : ℝ) := by
  have hl : (64 : ℝ) ≤ L := by exact_mod_cast (show 64 ≤ L by omega)
  have hl' : (0 : ℝ) < L := by linarith
  have he : (fun i => (grid d L i : ℝ)) = squares d L := by
    ext i
    simp [grid, squares]
  have hQ (i : Fin (d + 1)) :
      ∑ j ∈ univ.erase i, 1 / |(grid d L i : ℝ) - grid d L j| ≤ 4 / L := by
    simpa only [← he] using sum_inv_squares_sub_le hl' i
  have hb (i : Fin (d + 1)) : |signWeight (grid d L) 0 i| ≤ 2 := by
    rw [signWeight, he]
    exact normalizedWeight_squares_le_two hl' i
  have hr : 4 * (4 / (L : ℝ)) * ((d + 3 : ℕ) : ℝ) ≤ 1 := by
    have hh : (16 : ℝ) * ((d + 3 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    field_simp
    linarith
  refine ((paired_grid hd hL hn).mass_le hQ (by positivity) hr (by norm_num) hb
    (sum_relative_grid (by omega) hn)).trans ?_
  push_cast
  field_simp
  linarith

end Dicke.Paired

namespace QCode

open Dicke.Paired

/-- **Quadratic vacuum loss.** At all lengths `N ≥ (16 d²+1)(d+3)`, a binary
qubit code of exact distance `d ≥ 2` has projection probability at least
`1 - 42 d²/N` on the all-zero input. The encoding uses paired Dicke levels.
No locality of checks is asserted. -/
theorem exists_pairedCode (ι : Type*) [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) (hn : (16 * d ^ 2 + 1) * (d + 3) ≤ Fintype.card ι) :
    ∃ Q : QCode (ι → F2), finrank ℂ Q = 2 ∧ Q.distance = d ∧
      (Fintype.card ι : ℝ) * (1 - Q.basisOverlap 0) ≤ 42 * (d : ℝ) ^ 2 := by
  let N := Fintype.card ι
  let L := (N - (d + 3)) / d ^ 2
  have hd' : 0 < d ^ 2 := by
    have : 0 < d := by omega
    positivity
  have hn' : 16 * (d + 3) * d ^ 2 + (d + 3) ≤ N := by
    rwa [show 16 * (d + 3) * d ^ 2 + (d + 3) = (16 * d ^ 2 + 1) * (d + 3) by ring]
  have hL : 16 * (d + 3) ≤ L := (Nat.le_div_iff_mul_le hd').mpr (by omega)
  have h₁ : L * d ^ 2 + (d + 3) ≤ N := by
    have hm : L * d ^ 2 ≤ N - (d + 3) := Nat.div_mul_le_self _ _
    omega
  have h₂ : (N : ℝ) ≤ (L + 42 : ℝ) * (d : ℝ) ^ 2 := by
    have ht : N - (d + 3) < (L + 1) * d ^ 2 := by
      rw [Nat.mul_comm (L + 1)]
      exact Nat.lt_mul_div_succ _ hd'
    have ht' : N < (L + 1) * d ^ 2 + (d + 3) := by omega
    exact_mod_cast (show N ≤ (L + 42) * d ^ 2 by nlinarith)
  have hw := paired_grid hd hL h₁
  refine ⟨code ι (grid d L) 0 2 (d + 3), hw.finrank_code, hw.distance, ?_⟩
  rw [hw.basisOverlap_zero]
  let M := mass (grid d L) 0 N 2 (d + 3)
  have hp : 1 ≤ M := hw.one_le_mass
  have hpos : 0 < M := zero_lt_one.trans_le hp
  have hm : M ≤ 1 + 42 / (L : ℝ) := mass_grid hd hL h₁
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ha : (L + 42 : ℝ) * (1 - M⁻¹) ≤ 42 := by
    field_simp at hm ⊢
    linarith
  have hb : 0 ≤ 1 - M⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  refine (mul_le_mul_of_nonneg_right h₂ hb).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

end QCode
