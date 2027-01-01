/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.Overhead.ScrambledGates
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# Circuits of depth `T` and their number of noisy gates

`Protocol.IsCircuit p k a b` describes a circuit on the sites `V`, of local dimension `|X|`: gates
that read the input act on at most `a` sites, depend on at most `k` inputs, and scramble their sites
with probability `p`. The function `b` counts the layers which are left on every site; a circuit of
depth `T` starts with `b v = T`. Between these gates every quantum instrument that does not depend
on the input is allowed, without noise and without a cost in time, and later gates may depend on its
outcome.

`circuit_influence_le`: if such a circuit computes `f` with error at most `δ < 1/2`, then
`|V| * T` is at least of order `I * log I`, where `I` is the total influence of `f`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace NoisyReads

variable {ι α V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- The protocol is a circuit with at most `b v` layers on the site `v`: every gate that reads the
input depends on at most `k` inputs, acts on at most `a` sites and scrambles them with probability
`p`. In the read, `t` is the number of layers after the gate. -/
def Protocol.IsCircuit (p : ℝ) (k a : ℕ) : Protocol ι α (V → X) → (V → ℕ) → Prop
  | .done E, _ => E.PosSemidef ∧ (1 - E).PosSemidef
  | .free Φ next, b => (∀ c, IsPositiveMap (Φ c)) ∧ (∀ ρ, ∑ c, (Φ c ρ).trace = ρ.trace) ∧
      ∀ c, (next c).IsCircuit p k a b
  | .read I G next, b => #I ≤ k ∧ ∃ A : Finset V, A.Nonempty ∧ #A ≤ a ∧ IsScrambledGate p A I G ∧
      ∃ t, (∀ v ∈ A, t < b v) ∧ next.IsCircuit p k a fun v => if v ∈ A then t else b v

/-- The protocol consists of gates and a final measurement, without free operations. -/
def Protocol.GatesOnly {n : Type*} : Protocol ι α n → Prop
  | .done _ => True
  | .free _ _ => False
  | .read _ _ next => next.GatesOnly

variable {p δ : ℝ} {k a : ℕ}

theorem Protocol.IsCircuit.mono {P : Protocol ι α (V → X)} {b b' : V → ℕ}
    (h : P.IsCircuit p k a b) (hb : ∀ v, b v ≤ b' v) : P.IsCircuit p k a b' := by
  induction P generalizing b b' with
  | done E => exact h
  | free Φ next ih => exact ⟨h.1, h.2.1, fun c => ih c (h.2.2 c) hb⟩
  | read I G next ih =>
    obtain ⟨hI, A, hA, hAa, hG, t, ht, hN⟩ := h
    refine ⟨hI, A, hA, hAa, hG, t, fun v hv => (ht v hv).trans_le (hb v), ih hN fun v => ?_⟩
    split_ifs <;> [exact le_rfl; exact hb v]

theorem Protocol.IsCircuit.isValid [Nonempty X] (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P : Protocol ι α (V → X)} {b : V → ℕ} (h : P.IsCircuit p k a b) :
    P.IsValid (p / ((Fintype.card X : ℝ) ^ a) ^ 2) k := by
  classical
  induction P generalizing b with
  | done E => exact h
  | free Φ next ih => exact ⟨h.1, h.2.1, fun c => ih c (h.2.2 c)⟩
  | read I G next ih =>
    obtain ⟨hI, A, hA, hAa, hG, t, ht, hN⟩ := h
    have hX : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.2 Fintype.card_pos
    refine ⟨hG.isNoisyRead hp0 hp1 (by positivity) ?_, hI, ih hN⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hX hAa) 2) hp0

/-- A circuit of depth `T` has at most `T` gates on every site. -/
theorem Protocol.IsCircuit.readsLe {P : Protocol ι α (V → X)} {b : V → ℕ}
    (h : P.IsCircuit p k a b) {N : ℕ} (hN : ∑ v, b v ≤ N) : P.ReadsLe N := by
  induction P generalizing b N with
  | done E => trivial
  | free Φ next ih => exact fun c => ih c (h.2.2 c) hN
  | read I G next ih =>
    obtain ⟨hI, A, ⟨w, hw⟩, hAa, hG, t, ht, h'⟩ := h
    have hlt : ∑ v, (if v ∈ A then t else b v) < ∑ v, b v :=
      sum_lt_sum (fun v _ => by split_ifs with hv <;> [exact (ht v hv).le; exact le_rfl])
        ⟨w, mem_univ w, by simpa [hw] using ht w hw⟩
    exact ⟨by omega, ih h' (by omega)⟩

/-- **Noisy circuits need `Ω(I log I)` gates.** If a circuit of depth `T` on the sites `V` computes
`f` with error at most `δ`, then `|V| * T` is at least of order `I * log I`, where `I` is the total
influence of `f`. -/
theorem circuit_influence_le [Nonempty X] [Fintype ι] [DecidableEq ι] (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hk : 0 < k) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) {f : (ι → Bool) → Bool}
    {P : Protocol ι Bool (V → X)} {T : ℕ} (hP : P.IsCircuit p k a fun _ => T)
    {ρ : Matrix (V → X) (V → X) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hf : Computes P ρ f δ) :
    (1 - 2 * δ) ^ 2 / 6 * influence f * Real.log ((1 - 2 * δ) ^ 2 * influence f) ≤
      k * (Fintype.card V * T) * Real.log (k * ((Fintype.card X : ℝ) ^ a) ^ 2 / p) := by
  have hX : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.2 Fintype.card_pos
  have hD : (1 : ℝ) ≤ ((Fintype.card X : ℝ) ^ a) ^ 2 := one_le_pow₀ (one_le_pow₀ hX)
  have hη : 0 < p / ((Fintype.card X : ℝ) ^ a) ^ 2 := by positivity
  have hV := hP.isValid hp0.le hp1
  have key := influence_mul_log_le hη (div_le_one_of_le₀ (hp1.trans hD) (by positivity)) hk hδ0 hδ
    hV hρ hρ1 hf
  rw [div_div_eq_mul_div] at key
  refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.log_nonneg ?_))
  · rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    have h1 : ∀ x : ι → Bool, P.hits (fun _ => 1) x ρ ≤ Fintype.card V * T := fun x => by
      have h2 := Protocol.hits_one_le hV (hP.readsLe (N := Fintype.card V * T) (by simp)) x hρ
      rw [hρ1, Complex.one_re, mul_one] at h2
      exact_mod_cast h2
    refine (sum_le_sum fun x _ => h1 x).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  · rw [le_div_iff₀ hp0, one_mul]
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    nlinarith

/-- The value of a bit in `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The parity of the input bits. -/
def parity [Fintype ι] (x : ι → Bool) : Bool := decide (∑ i, bit (x i) = 1)

theorem influence_parity [Fintype ι] [DecidableEq ι] :
    influence (parity : (ι → Bool) → Bool) = Fintype.card ι := by
  have h : ∀ x : ι → Bool, sens parity x = univ := by
    intro x
    refine filter_true_of_mem fun i _ => ?_
    have h1 : ∑ j, bit (flip x i j) = ∑ j, bit (x j) + 1 := by
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => bit (x j)) (mem_univ i),
        sum_congr rfl fun j hj => by
          rw [show flip x i j = x j from Function.update_of_ne (ne_of_mem_erase hj) _ _]]
      have : bit (flip x i i) = bit (x i) + 1 := by
        simp only [flip, Function.update_self]
        cases x i <;> decide
      rw [this]
      ring
    unfold parity
    rw [h1]
    generalize ∑ j, bit (x j) = s
    revert s
    decide
  unfold influence
  simp only [h, card_univ, sum_const, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end NoisyReads
