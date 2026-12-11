/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Fisher–Yates shuffle is uniform

The Fisher–Yates (Knuth) shuffle of `{0, …, m - 1}` draws, for `i = 0, …, m - 1`, an index
`cᵢ ≤ i` and applies the transposition `(i cᵢ)`:
`shuffle c = (m-1 c_{m-1}) ⋯ (1 c₁) (0 c₀)`.

* `FisherYates.shuffle_fix`: the result fixes every `x ≥ m`;
* `FisherYates.shuffle_injective`: distinct choice sequences give distinct permutations;
* `FisherYates.shuffle_surjective`: every permutation of `{0, …, m - 1}` arises;
* `FisherYates.card_choices`: there are `m!` choice sequences;
* `FisherYates.card_fiber`: **each permutation arises from exactly one choice sequence**, so with
  independent uniform choices the output is a uniformly random permutation.
-/

open Finset Equiv

namespace FisherYates

/-- The shuffle determined by the choices `c i ≤ i`. -/
def shuffle : (m : ℕ) → (Fin m → ℕ) → Perm ℕ
  | 0, _ => 1
  | m + 1, c => swap m (c (Fin.last m)) * shuffle m (Fin.init c)

/-- Admissible choices: `c i ≤ i`. -/
def Valid (m : ℕ) (c : Fin m → ℕ) : Prop := ∀ i : Fin m, c i ≤ i

theorem Valid.init {m : ℕ} {c : Fin (m + 1) → ℕ} (h : Valid (m + 1) c) : Valid m (Fin.init c) :=
  fun i => h i.castSucc

theorem shuffle_fix : ∀ (m : ℕ) {c : Fin m → ℕ}, Valid m c → ∀ x, m ≤ x → shuffle m c x = x
  | 0, _, _, x, _ => rfl
  | m + 1, c, h, x, hx => by
    have hj := h (Fin.last m)
    simp only [Fin.val_last] at hj
    simp only [shuffle, Perm.mul_apply, shuffle_fix m h.init x (by omega)]
    exact swap_apply_of_ne_of_ne (by omega) (by omega)

theorem shuffle_last {m : ℕ} {c : Fin (m + 1) → ℕ} (h : Valid (m + 1) c) :
    shuffle (m + 1) c m = c (Fin.last m) := by
  simp only [shuffle, Perm.mul_apply, shuffle_fix m h.init m le_rfl, swap_apply_left]

theorem shuffle_injective : ∀ (m : ℕ) {c c' : Fin m → ℕ}, Valid m c → Valid m c' →
    shuffle m c = shuffle m c' → c = c'
  | 0, c, c', _, _, _ => funext fun i => i.elim0
  | m + 1, c, c', h, h', he => by
    have hl : c (Fin.last m) = c' (Fin.last m) := by
      rw [← shuffle_last h, ← shuffle_last h', he]
    have hi : shuffle m (Fin.init c) = shuffle m (Fin.init c') := by
      have e1 : shuffle m (Fin.init c) = swap m (c (Fin.last m)) * shuffle (m + 1) c := by
        simp only [shuffle, ← mul_assoc, swap_mul_self, one_mul]
      have e2 : shuffle m (Fin.init c') = swap m (c' (Fin.last m)) * shuffle (m + 1) c' := by
        simp only [shuffle, ← mul_assoc, swap_mul_self, one_mul]
      rw [e1, e2, hl, he]
    have := shuffle_injective m h.init h'.init hi
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun this j

theorem shuffle_surjective : ∀ (m : ℕ) (σ : Perm ℕ), (∀ x, m ≤ x → σ x = x) →
    ∃ c, Valid m c ∧ shuffle m c = σ
  | 0, σ, hσ => ⟨Fin.elim0, fun i => i.elim0, by ext x; simp [shuffle, hσ x (Nat.zero_le x)]⟩
  | m + 1, σ, hσ => by
    set j := σ m
    have hj : j ≤ m := by
      by_contra hlt
      have h1 : σ j = j := hσ j (by omega)
      have : j = m := σ.injective h1
      omega
    set τ := swap m j * σ
    have hτ : ∀ x, m ≤ x → τ x = x := fun x hx => by
      rcases Nat.eq_or_lt_of_le hx with rfl | hx
      · simp [τ, j]
      · simp only [τ, Perm.mul_apply, hσ x (by omega)]
        exact swap_apply_of_ne_of_ne (by omega) (by omega)
    obtain ⟨c', hc', he⟩ := shuffle_surjective m τ hτ
    refine ⟨Fin.snoc c' j, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hj
      · simpa using hc' k
    · simp only [shuffle, Fin.snoc_last, Fin.init_snoc, he, τ, ← mul_assoc, swap_mul_self,
        one_mul]

/-- The admissible choice sequences. -/
def choices (m : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m => range (i + 1)

theorem mem_choices {m : ℕ} {c : Fin m → ℕ} : c ∈ choices m ↔ Valid m c := by
  simp [choices, Valid, Nat.lt_succ_iff]

/-- There are `m!` choice sequences. -/
theorem card_choices (m : ℕ) : (choices m).card = m.factorial := by
  rw [choices, Fintype.card_piFinset]
  simp only [card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]

/-- **Uniformity**: every permutation of `{0, …, m - 1}` is produced by exactly one admissible
choice sequence. -/
theorem card_fiber (m : ℕ) (σ : Perm ℕ) (hσ : ∀ x, m ≤ x → σ x = x)
    [DecidablePred fun c => shuffle m c = σ] :
    ((choices m).filter fun c => shuffle m c = σ).card = 1 := by
  obtain ⟨c, hc, he⟩ := shuffle_surjective m σ hσ
  rw [card_eq_one]
  refine ⟨c, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_choices.mpr hc, he⟩,
    fun c' hc' => ?_⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp hc'
  exact shuffle_injective m (mem_choices.mp h1) hc (h2.trans he.symm)

end FisherYates
