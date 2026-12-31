/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricErasurePauli
import FTQCLean.FT.UnionFind.PauliDecoding

/-!
# The threshold theorem for union-find decoding of the toric code

The toric code `[[2 L², 2, L]]` with perfect syndrome measurement, and local stochastic Pauli errors
and erasures on its qubits. The `X` part of the error is decoded on the graph of the plaquettes and
the `Z` part on the graph of the vertices.

## Main statements

* `Toric.toric_unionFind_fail_le`: for rates `p ≤ (ρ / 33) ^ 6` with `ρ < 1` the residual error is
  not a stabilizer with probability at most `L² ρ ^ L / (4 (1 - ρ))`.
* `Toric.toric_unionFind_threshold`: the bound `(p / p_th) ^ (L / 6)` with `p_th = 66 ^ (-6)`.
* `Toric.toric_unionFind_mixed_le`, `Toric.toric_unionFind_errors_threshold`: the optimal exponent,
  `L / 2` for errors without erasures, with a much smaller threshold.
* `Toric.toric_expected_rounds_le`: the expected number of rounds of growth is at most
  `6 + 4 log₂ L` on each of the two graphs.

The source of the union-find decoder is Delfosse–Nickerson, arXiv:1709.06218v3. Their Theorem 1
corrects `t` erasures and `s` errors if `t + 2 s < L`. That does not give a threshold, because at a
constant rate the number of faults is proportional to `L²`. Compare Yoshida, Lake and Yamasaki,
arXiv:2602.20238, Theorem 1, for the rotated surface code; the toric code with erasures is not
treated there.
-/

open Finset Peeling UnionFind

namespace Toric

variable {L : ℕ}

/-- At most four edges end at every vertex of the toric lattice. -/
theorem card_filter_toricEnds_le (v : Site L) :
    #(univ.filter fun e => (toricEnds e).1 = v ∨ (toricEnds e).2 = v) ≤ 4 := by
  refine (card_le_card (t := {.inl v, .inl (finRotate L v.1, v.2), .inr v,
    .inr (v.1, (finRotate L).symm v.2)}) fun e he => ?_).trans card_le_four
  simp only [mem_insert, mem_singleton]
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases (mem_filter.1 he).2 with rfl | rfl <;>
    simp only [toricEnds, Equiv.apply_symm_apply, Equiv.symm_apply_apply, true_or, or_true]

/-- At most four edges end at every plaquette. -/
theorem card_filter_plaquetteEnds_le (v : Site L) :
    #(univ.filter fun e => (plaquetteEnds e).1 = v ∨ (plaquetteEnds e).2 = v) ≤ 4 := by
  refine le_trans (le_of_eq ?_) (card_filter_toricEnds_le v.swap)
  refine card_equiv (dualPerm L).symm fun e => ?_
  have h : ∀ a : Site L, a.swap = v ↔ a = v.swap := fun a =>
    ⟨fun h => h ▸ a.swap_swap.symm, fun h => h ▸ v.swap_swap⟩
  simp only [mem_filter, mem_univ, true_and, plaquetteEnds, h]

theorem card_edge (L : ℕ) : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- A vertex cycle of weight below `L` is a `Z` stabilizer. -/
theorem mem_C_Z_of_relBd (hL : 2 ≤ L) (w : Edge L → F2)
    (hw0 : relBd toricEnds (fun _ => False) w = 0) (hw : #(univ.filter (w · ≠ 0)) < L) :
    w ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  rw [relBd_toricEnds] at hw0
  exact hd w ((mem_dual_xStabilizers_iff hL w).2 hw0) hw

/-- The event that the two union-find decoders of the toric code can fail for a Pauli error and an
erasure inside the fault set. -/
abbrev PauliFails (hL : 2 ≤ L) : Finset (Edge L) → Prop :=
  UnionFind.PauliFails plaquetteEnds (fun _ => False) toricEnds (fun _ => False)
    (toricCode L hL).C_X (toricCode L hL).C_Z

/-- **Exponential suppression for union-find decoding of the toric code.** Let the qubits suffer
local stochastic Pauli errors and erasures of rate `p ≤ (ρ / 33) ^ 6` with `ρ < 1`. The probability
that the residual error after union-find decoding is not a stabilizer is at most `L² ρ ^ L / (4 (1 -
ρ))`.
-/ theorem toric_unionFind_fail_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p ρ : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : p ≤ (ρ / 33) ^ 6) :
    eventProb w (PauliFails hL) ≤ (L : ℝ) ^ 2 / 4 * ρ ^ L / (1 - ρ) := by
  refine (prob_pauliFails_le_of_degree_four hL (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) hw hp0 hρ0 hρ1 hp).trans_eq ?_
  rw [card_edge]
  push_cast
  ring

/-- **The threshold theorem for union-find decoding of the toric code**: for local stochastic Pauli
errors and erasures of rate `p < p_th = 66 ^ (-6)`, the residual error is not a stabilizer with
probability at most `(p / p_th) ^ (L / 6)`. -/
theorem toric_unionFind_threshold (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / 66 ^ 6) :
    eventProb w (PauliFails hL) ≤ (p / (1 / 66 ^ 6)) ^ ((L : ℝ) / 6) :=
  prob_pauliFails_le_rpow hL (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) (card_edge L).le hw hp0 hp

/-- **The optimal exponent for union-find decoding of the toric code**: for local stochastic
erasures of rate `pₑ ≤ y` and Pauli errors of rate `p ≤ y²` with `2 · 131^10 · y ≤ 1`, the residual
error is not a stabilizer with probability at most `(2 · 131^10 · y) ^ L`. -/
theorem toric_unionFind_mixed_le (hL : 2 ≤ L)
    {w : Finset (Edge L ⊕ Edge L) → ℝ} {pₑ p y : ℝ}
    (hw : IsLocalStochastic w (Sum.elim (fun _ => pₑ) fun _ => p)) (hpₑ0 : 0 ≤ pₑ) (hp0 : 0 ≤ p)
    (hy0 : 0 ≤ y) (hpₑ : pₑ ≤ y) (hp : p ≤ y ^ 2) (hy : 2 * 131 ^ 10 * y ≤ 1) :
    eventProb w (PauliFailsMixed plaquetteEnds (fun _ => False) toricEnds (fun _ => False)
      (toricCode L hL).C_X (toricCode L hL).C_Z) ≤
      (2 * 131 ^ 10 * y) ^ L :=
  prob_pauliFailsMixed_le (by omega) (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) (card_edge L).le
    hw hpₑ0 hp0 hy0 hpₑ hp hy

/-- **The threshold theorem with exponent `L / 2` for the toric code**: for local stochastic
Pauli errors of rate `p < p_th = 1 / (4 · 131 ^ 20)` without erasures, the residual error is not a
stabilizer with probability at most `(p / p_th) ^ (L / 2)`. -/
theorem toric_unionFind_errors_threshold (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / (4 * 131 ^ 20)) :
    eventProb w (PauliFailsErrors plaquetteEnds (fun _ => False) toricEnds (fun _ => False)
      (toricCode L hL).C_X (toricCode L hL).C_Z) ≤
      (p / (1 / (4 * 131 ^ 20))) ^ ((L : ℝ) / 2) :=
  prob_pauliFailsErrors_le_rpow (by omega) (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) (card_edge L).le
    hw hp0 hp

/-- **The expected number of rounds of growth on the toric code** is at most `6 + 4 log₂ L`, on the
vertex graph (first part) and on the plaquette graph (second part), for local stochastic Pauli
errors and erasures of rate `p ≤ 66 ^ (-3)`. -/
theorem toric_expected_rounds_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 66 ^ 3)
    {z : Finset (Edge L) → Edge L → F2} (hz : ∀ Φ e, z Φ e ≠ 0 → e ∈ Φ)
    {ε : Finset (Edge L) → Finset (Edge L)} (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * rounds toricEnds (fun _ => False) (z Φ) (ε Φ) ≤ 6 + 4 * Real.logb 2 L ∧
      ∑ Φ, w Φ * rounds plaquetteEnds (fun _ => False) (z Φ) (ε Φ) ≤ 6 + 4 * Real.logb 2 L :=
  ⟨expected_rounds_le_of_degree_four (by omega) (fun v _ => card_filter_toricEnds_le v)
    (card_edge L).le hw hp0 hp hz hε,
    expected_rounds_le_of_degree_four (by omega) (fun v _ => card_filter_plaquetteEnds_le v)
    (card_edge L).le hw hp0 hp hz hε⟩

end Toric
