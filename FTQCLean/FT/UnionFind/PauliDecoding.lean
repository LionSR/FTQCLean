/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UnionFind.Constants
import FTQCLean.FT.UnionFind.ExpectedRounds
import FTQCLean.FT.Noise.EventProb

/-!
# Union-find decoding of Pauli errors and erasures on a pair of graphs

A CSS code whose checks of each type form a graph on the qubits (toric and surface codes) is decoded
by two runs of the union-find decoder: one on the graph of the `Z`-checks for the `X` part `x` of
the error, one on the graph of the `X`-checks for the `Z` part `z`. Both runs know the erasure `ε`.

The noise is local stochastic on the qubits: every set of qubits is faulty with probability at most
`p` to the power of its size, and on the faulty qubits the Pauli error and the choice of the erased
qubits are arbitrary (`PauliFails`).

## Main statements

* `UnionFind.prob_pauliFails_le`: the general bound for graphs of bounded degree.
* `UnionFind.prob_pauliFails_le_of_degree_four`: at most four edges at every vertex that is not
  open.
* `UnionFind.prob_pauliFails_le_rpow`: the bound `(p / p_th) ^ (d / 8)` with `p_th = 66 ^ (-8)` for
  such graphs with at most `2 d²` edges.
* `UnionFind.expected_rounds_le_of_degree_four`: at most `9 + 6 log₂ d` rounds of growth in
  expectation.

Source of the decoder: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, Algorithm 1.
-/

open Finset Peeling

namespace UnionFind

variable {U V E : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **Union-find can fail to correct a Pauli error with faults in `Φ`**: for some error `(x, z)` and
some erasure `ε` inside `Φ`, some spanning forests of the grown erasures and some runs of the
peeling loop, the residual error `(x + Cx, z + Cz)` is not a stabilizer. The part `x` is decoded on
the graph `endsX` with open vertices `OX`, and `z` on the graph `endsZ` with open vertices `OZ`. -/
def PauliFails (endsX : E → U × U) (OX : U → Prop) [DecidablePred OX] (endsZ : E → V × V)
    (OZ : V → Prop) [DecidablePred OZ] (SX SZ : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ x z : E → F2, ∃ ε : Finset E, (∀ e, x e ≠ 0 → e ∈ Φ) ∧ (∀ e, z e ≠ 0 → e ∈ Φ) ∧ ε ⊆ Φ ∧
    ∃ Fx σx Cx Fz σz Cz,
      (IsForest endsX OX Fx ∧ Spans endsX OX (ufErasure endsX OX (relBd endsX OX x) ε) Fx ∧
        Run endsX OX (Fx, relBd endsX OX x, 0) (∅, σx, Cx)) ∧
      (IsForest endsZ OZ Fz ∧ Spans endsZ OZ (ufErasure endsZ OZ (relBd endsZ OZ z) ε) Fz ∧
        Run endsZ OZ (Fz, relBd endsZ OZ z, 0) (∅, σz, Cz)) ∧
      ¬ (x + Cx ∈ SX ∧ z + Cz ∈ SZ)

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem faults_subset {z : E → F2} {ε Φ : Finset E} (hz : ∀ e, z e ≠ 0 → e ∈ Φ) (hε : ε ⊆ Φ) :
    faults z ε ⊆ Φ :=
  union_subset hε fun e he => hz e (mem_filter.1 he).2

variable {endsX : E → U × U} {OX : U → Prop} [DecidablePred OX] {endsZ : E → V × V}
  {OZ : V → Prop} [DecidablePred OZ] {SX SZ : Submodule F2 (E → F2)}

theorem PauliFails.fails {Φ : Finset E} (h : PauliFails endsX OX endsZ OZ SX SZ Φ) :
    Fails endsX OX SX Φ ∨ Fails endsZ OZ SZ Φ := by
  obtain ⟨x, z, ε, hx, hz, hε, Fx, σx, Cx, Fz, σz, Cz, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := h
  rcases not_and_or.1 h7 with h7 | h7
  · exact Or.inl ⟨x, ε, faults_subset hx hε, Fx, σx, Cx, h1, h2, h3, h7⟩
  · exact Or.inr ⟨z, ε, faults_subset hz hε, Fz, σz, Cz, h4, h5, h6, h7⟩

/-- **Exponential suppression for Pauli errors and erasures.** Let at most `D ≥ 2` edges end at
every vertex of either graph that is not open, and let every relative cycle of weight less than `d ≥
2` be a stabilizer. For local stochastic noise of rate `p ≤ s ^ 8` with `r = 2eΔs < 1`, `Δ = 2 (D -
1)`, the two union-find decoders fail with probability at most `2 |E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_pauliFails_le {d D : ℕ} (hd2 : 2 ≤ d) (hD : 2 ≤ D)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ D)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p s : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ 8)
    (hr : 2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s < 1) :
    eventProb w (PauliFails endsX OX endsZ OZ SX SZ) ≤
      2 * ((Fintype.card E : ℝ) / (Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s) ^ d /
        (1 - 2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s)) := by
  classical
  have h1 := prob_uf_fail_le hd2 hdX (card_neighborFinset_edgeGraph_le hDX) (by omega) hw hp0 hs0
    hs1 hps hr
  have h2 := prob_uf_fail_le hd2 hdZ (card_neighborFinset_edgeGraph_le hDZ) (by omega) hw hp0 hs0
    hs1 hps hr
  rw [sum_filter_eq_eventProb] at h1 h2
  refine (eventProb_le_sum hw.nonneg (univ : Finset Bool)
    (fun i Φ => if i then Fails endsX OX SX Φ else Fails endsZ OZ SZ Φ)
    (fun Φ hΦ => ?_) (b := fun _ => (Fintype.card E : ℝ) /
      (Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s) ^ d /
        (1 - 2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s)) fun i _ => ?_).trans_eq ?_
  · rcases hΦ.fails with h | h
    · exact ⟨true, mem_univ _, by simpa using h⟩
    · exact ⟨false, mem_univ _, by simpa using h⟩
  · cases i
    · simpa using h2
    · simpa using h1
  · simp

/-- **The case of at most four edges at every vertex**, as on the square lattice: failure
probability at most `|E| ρ^d / (8 (1 - ρ))` for rates `p ≤ (ρ / 33) ^ 8`. -/
theorem prob_pauliFails_le_of_degree_four {d : ℕ} (hd2 : 2 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    {w : Finset E → ℝ} {p ρ : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hp : p ≤ (ρ / 33) ^ 8) :
    eventProb w (PauliFails endsX OX endsZ OZ SX SZ) ≤
      (Fintype.card E : ℝ) / 8 * ρ ^ d / (1 - ρ) := by
  obtain ⟨h1, h2⟩ := exp_degree_6
  have hr : 2 * Real.exp 1 * ((6 : ℕ) : ℝ) * (ρ / 33) ≤ ρ :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  refine (prob_pauliFails_le hd2 (by norm_num) hdX hdZ hDX hDZ hw hp0 (s := ρ / 33) (by positivity)
    (by linarith) hp (hr.trans_lt hρ1)).trans ((mul_le_mul_of_nonneg_left (tail_le
      (Nat.cast_nonneg _) (by norm_num) h1 (by positivity) hr hρ1 _) zero_le_two).trans_eq ?_)
  ring

/-- **The threshold theorem at code level**: for graphs with at most four edges at every vertex that
is not open and at most `2 d²` edges in total, and local stochastic Pauli errors and erasures of
rate `p < p_th = 66 ^ (-8)`, the union-find decoders fail with probability at most
`(p / p_th) ^ (d / 8)`. -/
theorem prob_pauliFails_le_rpow {d : ℕ} (hd2 : 2 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset E → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / 66 ^ 8) :
    eventProb w (PauliFails endsX OX endsZ OZ SX SZ) ≤ (p / (1 / 66 ^ 8)) ^ ((d : ℝ) / 8) := by
  obtain ⟨y, hy0, hy1, hy8, hyd⟩ := exists_eighth_root (x := p / (1 / 66 ^ 8)) (by positivity)
    ((div_lt_one (by positivity)).2 hp)
  refine (prob_pauliFails_le_of_degree_four hd2 hdX hdZ hDX hDZ hw hp0 (ρ := y / 2) (by positivity)
    (by linarith) (le_of_eq ?_)).trans ?_
  · rw [div_div, div_pow, hy8]
    ring
  · rw [← hyd]
    refine le_trans ?_ (prefactor_sq_le hy0 hy1 d)
    have hE' : (Fintype.card E : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hE
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by linarith)

/-- **The expected number of rounds of growth** on a graph with at most four edges at every vertex
that is not open and at most `2 d²` edges in total is at most `9 + 6 log₂ d`, for local stochastic
Pauli errors and erasures of rate `p ≤ 66 ^ (-4)`. The error `z Φ` and the erasure `ε Φ` may depend
on the fault set `Φ` in any way. -/
theorem expected_rounds_le_of_degree_four {d : ℕ} (hd : 1 ≤ d)
    (hD : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset E → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 66 ^ 4)
    {z : Finset E → E → F2} (hz : ∀ Φ e, z Φ e ≠ 0 → e ∈ Φ) {ε : Finset E → Finset E}
    (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * rounds endsZ OZ (z Φ) (ε Φ) ≤ 9 + 6 * Real.logb 2 d := by
  classical
  obtain ⟨-, h2⟩ := exp_degree_6
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := expected_rounds_le_log (card_neighborFinset_edgeGraph_le hD) (by norm_num) hw hp0
    (hp.trans ?_) (Nat.succ_le_of_lt (by positivity)) hE
  · refine (sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2
      (rounds_le_maxRounds (faults_subset (hz Φ) (hε Φ)))) (hw.nonneg Φ)).trans (h1.trans_eq ?_)
    push_cast
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_pow]
    push_cast
    ring
  · rw [← one_div_pow]
    refine pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le (by positivity) ?_) 4
    change 4 * Real.exp 1 * ((6 : ℕ) : ℝ) ≤ 66
    linarith

end UnionFind
