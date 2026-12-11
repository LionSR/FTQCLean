/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

/-!
# Floyd's tortoise-and-hare cycle detection

Iterating `f : α → α` from `x₀` gives the sequence `seq i = f^[i] x₀`. It has *tail* `μ` and
*period* `λ > 0` (`FloydCycle.IsRho`) when `seq (i + λ) = seq i` for all `i ≥ μ` and the
first `μ + λ` terms are distinct; on a finite type such `μ, λ` always exist
(`FloydCycle.exists_isRho`).

* `FloydCycle.IsRho.eq_iff`: for `i < j`, `seq i = seq j ↔ μ ≤ i ∧ λ ∣ j - i`;
* `FloydCycle.IsRho.meet_iff`: the tortoise (`seq ν`) meets the hare (`seq (2ν)`) at `ν ≥ 1`
  iff `μ ≤ ν` and `λ ∣ ν`; such a `ν ≤ μ + λ` exists (`FloydCycle.IsRho.meet_exists`);
* `FloydCycle.IsRho.phase_two`: after a meeting at `ν`, restarting the tortoise at `x₀` and
  stepping both at unit speed, they first coincide at time `μ`;
* `FloydCycle.IsRho.phase_three`: from `seq μ`, the first return is after `λ` steps.

Hence `μ` and `λ` are uniquely determined (`FloydCycle.IsRho.unique`), and Floyd's algorithm
finds both using `O(μ + λ)` evaluations of `f` and `O(1)` memory.

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 2, §3.1, Exercise 6.
-/

namespace FloydCycle

variable {α : Type*} (f : α → α) (x₀ : α)

/-- The iterates `f^[i] x₀`. -/
def seq (i : ℕ) : α := f^[i] x₀

theorem seq_add (a b : ℕ) : seq f x₀ (a + b) = f^[a] (seq f x₀ b) := by
  simp [seq, Function.iterate_add_apply]

/-- `μ` is the tail length and `λ` the period of the iteration. -/
structure IsRho (μ l : ℕ) : Prop where
  pos : 0 < l
  per : ∀ i, μ ≤ i → seq f x₀ (i + l) = seq f x₀ i
  inj : ∀ i j, i < μ + l → j < μ + l → seq f x₀ i = seq f x₀ j → i = j

namespace IsRho

variable {f x₀} {μ l : ℕ} (h : IsRho f x₀ μ l)
include h

theorem per_mul (i k : ℕ) (hi : μ ≤ i) : seq f x₀ (i + k * l) = seq f x₀ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, h.per _ (by omega), ih]

/-- The canonical representative in `[0, μ + λ)`. -/
def red (μ l i : ℕ) : ℕ := if i < μ then i else μ + (i - μ) % l

theorem seq_red (i : ℕ) : seq f x₀ (red μ l i) = seq f x₀ i := by
  unfold red
  split_ifs with hi
  · rfl
  · have := h.per_mul (μ + (i - μ) % l) ((i - μ) / l) (by omega)
    rw [← this]
    congr 1
    have := Nat.mod_add_div (i - μ) l
    rw [mul_comm] at this
    omega

theorem red_lt (i : ℕ) : red μ l i < μ + l := by
  unfold red
  split_ifs
  · omega
  · have := Nat.mod_lt (i - μ) h.pos; omega

/-- **Characterization of repeats.** -/
theorem eq_iff {i j : ℕ} (hij : i < j) : seq f x₀ i = seq f x₀ j ↔ μ ≤ i ∧ l ∣ j - i := by
  constructor
  · intro he
    have hr := h.inj _ _ (h.red_lt i) (h.red_lt j) (by rw [h.seq_red, h.seq_red, he])
    unfold red at hr
    split_ifs at hr with h1 h2 h2
    · omega
    · omega
    · omega
    · refine ⟨by omega, ?_⟩
      have := Nat.sub_mod_eq_zero_of_mod_eq (show (j - μ) % l = (i - μ) % l by omega)
      rw [show j - μ - (i - μ) = j - i by omega] at this
      exact Nat.dvd_of_mod_eq_zero this
  · rintro ⟨hi, k, hk⟩
    rw [show j = i + k * l by rw [mul_comm]; omega, h.per_mul _ _ hi]

/-- **The tortoise meets the hare** at `ν ≥ 1` iff `μ ≤ ν` and `λ ∣ ν`. -/
theorem meet_iff {ν : ℕ} (hν : 0 < ν) : seq f x₀ ν = seq f x₀ (2 * ν) ↔ μ ≤ ν ∧ l ∣ ν := by
  rw [h.eq_iff (by omega), show 2 * ν - ν = ν by omega]

/-- A meeting happens within `μ + λ` steps. -/
theorem meet_exists : ∃ ν, 0 < ν ∧ ν ≤ μ + l ∧ seq f x₀ ν = seq f x₀ (2 * ν) := by
  have hpos := h.pos
  refine ⟨l * (μ / l + 1), Nat.mul_pos hpos (Nat.succ_pos _), ?_, ?_⟩
  · have := Nat.mul_div_le μ l; rw [Nat.mul_add, Nat.mul_one]; omega
  · rw [h.meet_iff (Nat.mul_pos hpos (Nat.succ_pos _))]
    refine ⟨?_, dvd_mul_right _ _⟩
    exact (Nat.lt_mul_div_succ μ hpos).le

/-- **Phase two.** If `λ ∣ ν` and `ν > 0`, then `seq t = seq (t + ν)` iff `μ ≤ t`: the
tortoise restarted at `x₀` and the hare left at `seq ν` first meet at time `μ`. -/
theorem phase_two {ν : ℕ} (hν : 0 < ν) (hl : l ∣ ν) (t : ℕ) :
    seq f x₀ t = seq f x₀ (t + ν) ↔ μ ≤ t := by
  rw [h.eq_iff (by omega), show t + ν - t = ν by omega]
  exact ⟨fun h => h.1, fun ht => ⟨ht, hl⟩⟩

/-- **Phase three.** From `seq μ`, the walk returns after `k ≥ 1` steps iff `λ ∣ k`. -/
theorem phase_three {k : ℕ} (hk : 0 < k) : seq f x₀ μ = seq f x₀ (μ + k) ↔ l ∣ k := by
  rw [h.eq_iff (by omega), show μ + k - μ = k by omega]
  exact ⟨fun h => h.2, fun hl => ⟨le_rfl, hl⟩⟩

/-- Tail and period are unique. -/
theorem unique {μ' l' : ℕ} (h' : IsRho f x₀ μ' l') : μ = μ' ∧ l = l' := by
  have hp := h.pos
  have hp' := h'.pos
  have hν : 0 < l * l' := Nat.mul_pos hp hp'
  have hμ : μ = μ' := by
    have := (h.phase_two hν (dvd_mul_right _ _) μ').1
      ((h'.phase_two hν (dvd_mul_left _ _) μ').2 le_rfl)
    have := (h'.phase_two hν (dvd_mul_left _ _) μ).1
      ((h.phase_two hν (dvd_mul_right _ _) μ).2 le_rfl)
    omega
  subst hμ
  have a := (h.phase_three hp').1 ((h'.phase_three hp').2 dvd_rfl)
  have b := (h'.phase_three hp).1 ((h.phase_three hp).2 dvd_rfl)
  exact ⟨rfl, Nat.dvd_antisymm a b⟩

end IsRho

/-- On a finite type every iteration is a rho. -/
theorem exists_isRho [Finite α] : ∃ μ l, IsRho f x₀ μ l := by
  classical
  have hex : ∃ j, ∃ i < j, seq f x₀ i = seq f x₀ j := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (seq f x₀)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b, a, h, he⟩
    · exact ⟨a, b, h, he.symm⟩
  obtain ⟨i₀, hi₀, he₀⟩ := Nat.find_spec hex
  set j₀ := Nat.find hex
  have hmin : ∀ a b, a < b → b < j₀ → seq f x₀ a ≠ seq f x₀ b := fun a b hab hb he =>
    Nat.find_min hex hb ⟨a, hab, he⟩
  refine ⟨i₀, j₀ - i₀, by omega, fun i hi => ?_, fun a b ha hb he => ?_⟩
  · have := seq_add f x₀ (i - i₀) j₀
    rw [show i - i₀ + j₀ = i + (j₀ - i₀) by omega] at this
    rw [this, ← he₀, ← seq_add, show i - i₀ + i₀ = i by omega]
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hmin a b hlt (by omega) he
    · exact hmin b a hlt (by omega) he.symm

end FloydCycle
