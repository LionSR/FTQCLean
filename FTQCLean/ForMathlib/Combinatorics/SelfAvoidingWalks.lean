/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Self-avoiding walks on the square lattice and the connective constant

A walk of length `n` on `ℤ²` starting at the origin is a word `w : Fin n → Fin 4` of unit steps;
its position after `k` steps is `pos w k`. It is **self-avoiding** if the positions
`pos w 0, …, pos w n` are distinct. Let `c n` be the number of self-avoiding walks.

* `isSAW_castAdd`, `isSAW_natAdd`: prefixes and suffixes of self-avoiding walks are
  self-avoiding (suffixes after translation);
* `c_add_le` (**submultiplicativity**): `c (n + m) ≤ c n · c m`;
* `two_pow_le_c`: `2ⁿ ≤ c n` (walks using only `+x` and `+y` steps);
* `c_le_four_pow`: `c n ≤ 4ⁿ`;
* `tendsto_connective` (**Hammersley–Morton**): by Fekete's lemma, `c n^{1/n}` converges to the
  **connective constant** `μ`, and `two_le_mu`, `mu_le_four`: `2 ≤ μ ≤ 4`.

Counting self-avoiding walks is the combinatorial core of the Dennis–Kitaev–Landahl–Preskill
threshold bound for the toric code: a logical failure of minimum-weight matching requires a
self-avoiding chain of length `≥ d`, and `∑_{L ≥ d} c L · (2√(p(1-p)))^L` decays when
`μ · 2√(p(1-p)) < 1`.

## References

* J. M. Hammersley, K. W. Morton, *Poor man's Monte Carlo*, J. R. Stat. Soc. B 16 (1954).
* N. Madras, G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993), Ch. 1.
* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43 (2002).
-/

open Finset Filter Topology

namespace SelfAvoidingWalks

/-- The four unit steps of the square lattice. -/
def step : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The position after `k` steps. -/
def pos {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if (i : ℕ) < k then step (w i) else 0

/-- Self-avoidance: the positions after `0, …, n` steps are distinct. -/
def IsSAW {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  ∀ k l, k ≤ n → l ≤ n → pos w k = pos w l → k = l

open scoped Classical in
/-- The number of self-avoiding walks of length `n`. -/
noncomputable def c (n : ℕ) : ℕ := #(univ.filter fun w : Fin n → Fin 4 => IsSAW w)

theorem pos_castAdd {n m : ℕ} (w : Fin (n + m) → Fin 4) {k : ℕ} (hk : k ≤ n) :
    pos (fun i => w (Fin.castAdd m i)) k = pos w k := by
  rw [pos, pos, Fin.sum_univ_add]
  have h0 : ∑ j : Fin m, (if ((Fin.natAdd n j : Fin (n + m)) : ℕ) < k then
      step (w (Fin.natAdd n j)) else 0) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [Fin.val_natAdd]
    split_ifs with h
    · omega
    · rfl
  rw [h0, add_zero]
  simp only [Fin.val_castAdd]

theorem pos_natAdd {n m : ℕ} (w : Fin (n + m) → Fin 4) (j : ℕ) :
    pos (fun i => w (Fin.natAdd n i)) j = pos w (n + j) - pos w n := by
  rw [pos, pos, pos, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, add_lt_add_iff_left, Fin.is_lt, ↓reduceIte]
  have h1 : ∀ i : Fin n, (if (i : ℕ) < n + j then step (w (Fin.castAdd m i)) else 0) =
      step (w (Fin.castAdd m i)) := fun i => by
    split_ifs with h
    · rfl
    · omega
  have h2 : ∀ i : Fin m, (if n + (i : ℕ) < n then step (w (Fin.natAdd n i)) else 0) = 0 :=
    fun i => by
      split_ifs with h
      · omega
      · rfl
  simp only [h1, h2, sum_const_zero, add_zero, add_sub_cancel_left]

theorem isSAW_castAdd {n m : ℕ} {w : Fin (n + m) → Fin 4} (hw : IsSAW w) :
    IsSAW fun i => w (Fin.castAdd m i) := by
  intro k l hk hl h
  rw [pos_castAdd w hk, pos_castAdd w hl] at h
  exact hw k l (by omega) (by omega) h

theorem isSAW_natAdd {n m : ℕ} {w : Fin (n + m) → Fin 4} (hw : IsSAW w) :
    IsSAW fun i => w (Fin.natAdd n i) := by
  intro k l hk hl h
  rw [pos_natAdd, pos_natAdd, sub_left_inj] at h
  have := hw (n + k) (n + l) (by omega) (by omega) h
  omega

/-- **Submultiplicativity** of the number of self-avoiding walks. -/
theorem c_add_le (n m : ℕ) : c (n + m) ≤ c n * c m := by
  classical
  unfold c
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun w => (fun i => w (Fin.castAdd m i), fun i => w (Fin.natAdd n i))) ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨isSAW_castAdd hw, isSAW_natAdd hw⟩
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    rw [← Fin.append_castAdd_natAdd (f := w), ← Fin.append_castAdd_natAdd (f := w'), h.1, h.2]

theorem c_le_four_pow (n : ℕ) : c n ≤ 4 ^ n := by
  classical
  unfold c
  calc _ ≤ #(univ : Finset (Fin n → Fin 4)) := card_le_card (filter_subset _ _)
    _ = 4 ^ n := by simp

/-- Monotone walks (`+x` and `+y` steps only) are self-avoiding. -/
theorem isSAW_monotone {n : ℕ} (u : Fin n → Bool) :
    IsSAW fun i => if u i then (0 : Fin 4) else 1 := by
  set w : Fin n → Fin 4 := fun i => if u i then 0 else 1
  have hs : ∀ k, (pos w k).1 + (pos w k).2 = ∑ i : Fin n, if (i : ℕ) < k then (1 : ℤ) else 0 := by
    intro k
    rw [pos, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rcases Bool.eq_false_or_eq_true (u i) with h | h <;> simp [w, step, h]
    · simp
  have hmono : ∀ k l, k < l → l ≤ n → (pos w k).1 + (pos w k).2 < (pos w l).1 + (pos w l).2 := by
    intro k l hkl hl
    rw [hs, hs, ← sub_pos, ← sum_sub_distrib]
    have hnn : ∀ i ∈ (univ : Finset (Fin n)),
        0 ≤ (if (i : ℕ) < l then (1 : ℤ) else 0) - if (i : ℕ) < k then 1 else 0 := by
      intro i _; split_ifs <;> omega
    have := single_le_sum hnn (mem_univ (⟨k, by omega⟩ : Fin n))
    have e : ((if ((⟨k, by omega⟩ : Fin n) : ℕ) < l then (1 : ℤ) else 0) -
        if ((⟨k, by omega⟩ : Fin n) : ℕ) < k then 1 else 0) = 1 := by
      simp [hkl]
    linarith
  intro k l hk hl h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hkl
  · have := hmono k l hkl hl; rw [h] at this; exact lt_irrefl _ this
  · have := hmono l k hkl hk; rw [h] at this; exact lt_irrefl _ this

theorem two_pow_le_c (n : ℕ) : 2 ^ n ≤ c n := by
  classical
  unfold c
  have hinj : Function.Injective fun (u : Fin n → Bool) (i : Fin n) =>
      if u i then (0 : Fin 4) else 1 := by
    intro u u' h
    funext i
    have := congrFun h i
    cases hu : u i <;> cases hu' : u' i <;> simp_all
  calc 2 ^ n = #(univ : Finset (Fin n → Bool)) := by simp
    _ = #((univ : Finset (Fin n → Bool)).image fun u i => if u i then (0 : Fin 4) else 1) :=
        (card_image_of_injective _ hinj).symm
    _ ≤ _ := by
        refine card_le_card fun w hw => ?_
        obtain ⟨u, -, rfl⟩ := mem_image.mp hw
        simpa using isSAW_monotone u

theorem submultiplicative : Submultiplicative fun n => (c n : ℝ) := fun m n => by
  change (c (m + n) : ℝ) ≤ c m * c n
  exact_mod_cast c_add_le m n

/-- The connective constant of the square lattice. -/
noncomputable def mu : ℝ := submultiplicative.lim

/-- **Hammersley–Morton**: `c n ^ (1/n) → μ`. -/
theorem tendsto_connective :
    Tendsto (fun n : ℕ => (c n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 mu) :=
  submultiplicative.tendsto_lim fun _ => Nat.cast_nonneg _

theorem mu_le_four : mu ≤ 4 := by
  have h := submultiplicative.lim_le_rpow (fun _ => Nat.cast_nonneg _) one_ne_zero
  have h1 : (c 1 : ℝ) ≤ 4 := by exact_mod_cast (c_le_four_pow 1).trans (by norm_num)
  calc mu ≤ (c 1 : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ := h
    _ = c 1 := by simp
    _ ≤ 4 := h1

theorem two_le_mu : 2 ≤ mu := by
  refine ge_of_tendsto tendsto_connective ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h : ((2 : ℝ) ^ n) ≤ c n := by exact_mod_cast two_pow_le_c n
  calc (2 : ℝ) = ((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_inv_cancel₀ (by exact_mod_cast hn), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)

end SelfAvoidingWalks
