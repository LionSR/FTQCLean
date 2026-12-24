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

* `Toric.toric_unionFind_fail_le`: for rates `p ≤ (ρ / 33) ^ 8` with `ρ < 1` the residual error is
  not a stabilizer with probability at most `L² ρ ^ L / (4 (1 - ρ))`.
* `Toric.toric_unionFind_threshold`: the bound `(p / p_th) ^ (L / 8)` with `p_th = 66 ^ (-8)`.
* `Toric.toric_expected_rounds_le`: the expected number of rounds of growth is at most
  `9 + 6 log₂ L` on each of the two graphs.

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
  refine card_equiv edgeSwap.symm fun e => ?_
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
local stochastic Pauli errors and erasures of rate `p ≤ (ρ / 33) ^ 8` with `ρ < 1`. The probability
that the residual error after union-find decoding is not a stabilizer is at most `L² ρ ^ L / (4 (1 -
ρ))`.
-/ theorem toric_unionFind_fail_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p ρ : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : p ≤ (ρ / 33) ^ 8) :
    eventProb w (PauliFails hL) ≤ (L : ℝ) ^ 2 / 4 * ρ ^ L / (1 - ρ) := by
  refine (prob_pauliFails_le_of_degree_four hL (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) hw hp0 hρ0 hρ1 hp).trans_eq ?_
  rw [card_edge]
  push_cast
  ring

/-- **The threshold theorem for union-find decoding of the toric code**: for local stochastic Pauli
errors and erasures of rate `p < p_th = 66 ^ (-8)`, the residual error is not a stabilizer with
probability at most `(p / p_th) ^ (L / 8)`. -/
theorem toric_unionFind_threshold (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / 66 ^ 8) :
    eventProb w (PauliFails hL) ≤ (p / (1 / 66 ^ 8)) ^ ((L : ℝ) / 8) :=
  prob_pauliFails_le_rpow hL (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (fun v _ => card_filter_plaquetteEnds_le v)
    (fun v _ => card_filter_toricEnds_le v) (card_edge L).le hw hp0 hp

/-- **The expected number of rounds of growth on the toric code** is at most `9 + 6 log₂ L`, on the
vertex graph (first part) and on the plaquette graph (second part), for local stochastic Pauli
errors and erasures of rate `p ≤ 66 ^ (-4)`. -/
theorem toric_expected_rounds_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 66 ^ 4)
    {z : Finset (Edge L) → Edge L → F2} (hz : ∀ Φ e, z Φ e ≠ 0 → e ∈ Φ)
    {ε : Finset (Edge L) → Finset (Edge L)} (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * rounds toricEnds (fun _ => False) (z Φ) (ε Φ) ≤ 9 + 6 * Real.logb 2 L ∧
      ∑ Φ, w Φ * rounds plaquetteEnds (fun _ => False) (z Φ) (ε Φ) ≤ 9 + 6 * Real.logb 2 L :=
  ⟨expected_rounds_le_of_degree_four (by omega) (fun v _ => card_filter_toricEnds_le v)
    (card_edge L).le hw hp0 hp hz hε,
    expected_rounds_le_of_degree_four (by omega) (fun v _ => card_filter_plaquetteEnds_le v)
    (card_edge L).le hw hp0 hp hz hε⟩

end Toric
