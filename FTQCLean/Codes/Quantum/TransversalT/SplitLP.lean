/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LP

/-!
# The split linear program for codes with transversal `T`

Let `y` be a logical X operator of least weight `w` in its coset `x + D`, and `W` its support.
`SplitData w N d` (`N = n - w`) collects the split weight counts `A u v` of `D` (the number of
`a ∈ D` with `u` ones on `W` and `v` ones off `W`), the right-hand sides `E s t` of the split
MacWilliams identities (`|D|` times the split counts of `D^⊥`) and `S = |D|`, with:

* `A u v = 0` unless `4 ∣ u`, `8 ∣ u + v` and `u ≤ v` (`splitSupp`): weights in `D` are `0`
  and in `x + D` constant modulo 8, and `wt (y + a) = w - u + v ≥ w`;
* `E s t ≥ |D| A s t`, since `D ⊆ D^⊥`;
* `E s t = 0` for `s` odd and `s + t < d`: such `b ∈ D^⊥` has `y · b = 1`, a Z logical of
  weight `s + t`.

Adding a qubit in `|0⟩` pads `N` (`SplitData.succ`, by the Pascal rule for Krawtchouk
polynomials), so it suffices to refute the program at one length.
-/

open Finset

namespace TransversalT

/-- The possible split weights `(u, v)` of X stabilizers. -/
def splitSupp (w N : ℕ) : Finset (ℕ × ℕ) :=
  (range (w + 1) ×ˢ range (N + 1)).filter fun p => 4 ∣ p.1 ∧ 8 ∣ p.1 + p.2 ∧ p.1 ≤ p.2

/-- The data of the split linear program. -/
structure SplitData (w N d : ℕ) where
  A : ℕ → ℕ → ℝ
  E : ℕ → ℕ → ℝ
  S : ℝ
  A_nonneg : ∀ u v, 0 ≤ A u v
  A_zero : A 0 0 = 1
  A_eq_zero : ∀ u v, (u, v) ∉ splitSupp w N → A u v = 0
  sum_A : ∑ u ∈ range (w + 1), ∑ v ∈ range (N + 1), A u v = S
  e : ∀ s t, ∑ u ∈ range (w + 1), ∑ v ∈ range (N + 1),
    (krawtchouk 1 w s u * krawtchouk 1 N t v : ℝ) * A u v = E s t
  E_nonneg : ∀ s t, 0 ≤ E s t
  E_ge : ∀ s t, S * A s t ≤ E s t
  E_eq_zero : ∀ s t, s % 2 = 1 → s + t < d → E s t = 0
  S_pow : ∃ m : ℕ, S = 2 ^ m

namespace SplitData

variable {w N d : ℕ}

theorem mem_splitSupp {u v : ℕ} :
    (u, v) ∈ splitSupp w N ↔ u ≤ w ∧ v ≤ N ∧ 4 ∣ u ∧ 8 ∣ u + v ∧ u ≤ v := by
  simp only [splitSupp, mem_filter, mem_product, mem_range]
  omega

/-- A smaller distance. -/
def ofLE (L : SplitData w N d) {d' : ℕ} (h : d' ≤ d) : SplitData w N d' :=
  { L with E_eq_zero := fun s t hs hst => L.E_eq_zero s t hs (by omega) }

theorem sum_succ (L : SplitData w N d) (f g : ℕ → ℕ → ℝ) (hfg : ∀ u v, v ≤ N → f u v = g u v) :
    ∑ u ∈ range (w + 1), ∑ v ∈ range (N + 2), f u v * L.A u v =
      ∑ u ∈ range (w + 1), ∑ v ∈ range (N + 1), g u v * L.A u v := by
  refine sum_congr rfl fun u _ => ?_
  rw [sum_range_succ, L.A_eq_zero u (N + 1) (by rw [mem_splitSupp]; omega), mul_zero, add_zero]
  exact sum_congr rfl fun v hv => by rw [hfg u v (by simp at hv; omega)]

/-- **Padding.** Data at `(w, N)` give data at `(w, N + 1)`. -/
def succ (L : SplitData w N d) : SplitData w (N + 1) d where
  A := L.A
  E := fun s t => if t = 0 then L.E s 0 else L.E s t + L.E s (t - 1)
  S := L.S
  A_nonneg := L.A_nonneg
  A_zero := L.A_zero
  A_eq_zero := fun u v h => L.A_eq_zero u v fun h' => h (by
    rw [mem_splitSupp] at h' ⊢; omega)
  sum_A := by
    rw [← L.sum_A]
    simpa using L.sum_succ (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => rfl)
  e := fun s t => by
    rcases t with _ | t
    · simp only [↓reduceIte]
      rw [← L.e s 0]
      exact L.sum_succ _ _ fun u v _ => by simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      rw [L.sum_succ _ (fun u v => (krawtchouk 1 w s u * krawtchouk 1 N (t + 1) v : ℝ) +
        krawtchouk 1 w s u * krawtchouk 1 N t v) fun u v hv => by
          rw [krawtchouk_succ hv]; push_cast; ring]
      rw [← L.e s (t + 1), ← L.e s t, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
  E_nonneg := fun s t => by
    split_ifs
    · exact L.E_nonneg s 0
    · exact add_nonneg (L.E_nonneg s t) (L.E_nonneg s (t - 1))
  E_ge := fun s t => by
    split_ifs with ht
    · subst ht; exact L.E_ge s 0
    · linarith [L.E_ge s t, L.E_nonneg s (t - 1)]
  E_eq_zero := fun s t hs hst => by
    split_ifs with ht
    · exact L.E_eq_zero s 0 hs (by omega)
    · rw [L.E_eq_zero s t hs hst, L.E_eq_zero s (t - 1) hs (by omega), add_zero]
  S_pow := L.S_pow

/-- Data at `(w, N)` give data at `(w, M)` for every `M ≥ N`. -/
def lift (L : SplitData w N d) : ∀ M, N ≤ M → SplitData w M d
  | M, h => if hM : M = N then hM ▸ L else
      have : N ≤ M - 1 := by omega
      (show M - 1 + 1 = M by omega) ▸ (lift L (M - 1) this).succ
termination_by M => M - N

theorem sum_supp (L : SplitData w N d) (f : ℕ → ℕ → ℝ) :
    ∑ u ∈ range (w + 1), ∑ v ∈ range (N + 1), f u v * L.A u v =
      ∑ p ∈ splitSupp w N, f p.1 p.2 * L.A p.1 p.2 := by
  rw [← sum_product (f := fun p : ℕ × ℕ => f p.1 p.2 * L.A p.1 p.2)]
  refine (sum_subset (filter_subset _ _) fun p _ hp => ?_).symm
  rw [L.A_eq_zero p.1 p.2 hp, mul_zero]

/-- The MacWilliams identities summed over the support. -/
theorem e_supp (L : SplitData w N d) (s t : ℕ) :
    ∑ p ∈ splitSupp w N, (krawtchouk 1 w s p.1 * krawtchouk 1 N t p.2 : ℝ) * L.A p.1 p.2 =
      L.E s t := by
  rw [← L.sum_supp (fun u v => (krawtchouk 1 w s u * krawtchouk 1 N t v : ℝ)), L.e]

theorem sum_A_supp (L : SplitData w N d) : ∑ p ∈ splitSupp w N, L.A p.1 p.2 = L.S := by
  rw [← L.sum_A]
  simpa using (L.sum_supp fun _ _ => 1).symm

end SplitData

end TransversalT
