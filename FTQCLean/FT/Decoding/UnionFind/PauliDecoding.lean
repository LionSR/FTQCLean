/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Constants
import FTQCLean.FT.Decoding.UnionFind.ExpectedRounds
import FTQCLean.FT.Noise.TailBounds.EventProb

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
* `UnionFind.prob_pauliFails_le_rpow`: the bound `(p / p_th) ^ (d / 6)` with `p_th = 66 ^ (-6)` for
  such graphs with at most `2 d²` edges.
* `UnionFind.prob_pauliFailsMixed_le`: the optimal exponent, with erasures of rate `y` and errors of
  rate `y²`; `UnionFind.prob_pauliFailsErrors_le_rpow`: the bound `(p / p_th) ^ (d / 2)` for errors
  without erasures, with a much smaller `p_th`.
* `UnionFind.expected_rounds_le_of_degree_four`: at most `6 + 4 log₂ d` rounds of growth in
  expectation.

Source of the decoder: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, Algorithm 1.
-/

open Finset Peeling

namespace UnionFind

variable {U V E : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **Union-find can fail on the Pauli error `(x, z)` with the erasure `ε`**: for some spanning
forests of the grown erasures and some runs of the peeling loop, the residual error
`(x + Cx, z + Cz)` is not a stabilizer. The part `x` is decoded on the graph `endsX` with open
vertices `OX`, and `z` on the graph `endsZ` with open vertices `OZ`. -/
def PauliFailsAt (endsX : E → U × U) (OX : U → Prop) [DecidablePred OX] (endsZ : E → V × V)
    (OZ : V → Prop) [DecidablePred OZ] (SX SZ : Submodule F2 (E → F2)) (x z : E → F2)
    (ε : Finset E) : Prop :=
  ∃ Fx σx Cx Fz σz Cz,
    (IsForest endsX OX Fx ∧ Spans endsX OX (ufErasure endsX OX (relBd endsX OX x) ε) Fx ∧
      Run endsX OX (Fx, relBd endsX OX x, 0) (∅, σx, Cx)) ∧
    (IsForest endsZ OZ Fz ∧ Spans endsZ OZ (ufErasure endsZ OZ (relBd endsZ OZ z) ε) Fz ∧
      Run endsZ OZ (Fz, relBd endsZ OZ z, 0) (∅, σz, Cz)) ∧
    ¬ (x + Cx ∈ SX ∧ z + Cz ∈ SZ)

/-- Union-find can fail for some Pauli error and some erasure inside the fault set `Φ`. -/
def PauliFails (endsX : E → U × U) (OX : U → Prop) [DecidablePred OX] (endsZ : E → V × V)
    (OZ : V → Prop) [DecidablePred OZ] (SX SZ : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ x z : E → F2, ∃ ε : Finset E, (∀ e, x e ≠ 0 → e ∈ Φ) ∧ (∀ e, z e ≠ 0 → e ∈ Φ) ∧ ε ⊆ Φ ∧
    PauliFailsAt endsX OX endsZ OZ SX SZ x z ε

/-- Union-find can fail for some Pauli error inside the fault set `Φ`, without erasures. -/
def PauliFailsErrors (endsX : E → U × U) (OX : U → Prop) [DecidablePred OX] (endsZ : E → V × V)
    (OZ : V → Prop) [DecidablePred OZ] (SX SZ : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ x z : E → F2, (∀ e, x e ≠ 0 → e ∈ Φ) ∧ (∀ e, z e ≠ 0 → e ∈ Φ) ∧
    PauliFailsAt endsX OX endsZ OZ SX SZ x z ∅

/-- Union-find can fail for a fault set `Φ` with an erasure location `inl e` and an error location
`inr e` for every qubit `e`: the erasure `ε` lies in the faulty erasure locations, and the Pauli
error is arbitrary on `ε` and supported on faulty error locations outside `ε`. -/
def PauliFailsMixed (endsX : E → U × U) (OX : U → Prop) [DecidablePred OX] (endsZ : E → V × V)
    (OZ : V → Prop) [DecidablePred OZ] (SX SZ : Submodule F2 (E → F2)) (Φ : Finset (E ⊕ E)) :
    Prop :=
  ∃ x z : E → F2, ∃ ε : Finset E, (∀ e ∈ ε, .inl e ∈ Φ) ∧
    (∀ e, x e ≠ 0 → e ∈ ε ∨ .inr e ∈ Φ) ∧ (∀ e, z e ≠ 0 → e ∈ ε ∨ .inr e ∈ Φ) ∧
    PauliFailsAt endsX OX endsZ OZ SX SZ x z ε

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

/-- The union bound for two events with the same bound. -/
theorem eventProb_or_le {L : Type*} [Fintype L] {w : Finset L → ℝ} (hw : ∀ Φ, 0 ≤ w Φ)
    {R R₁ R₂ : Finset L → Prop} (h : ∀ Φ, R Φ → R₁ Φ ∨ R₂ Φ) {B : ℝ} (h₁ : eventProb w R₁ ≤ B)
    (h₂ : eventProb w R₂ ≤ B) : eventProb w R ≤ 2 * B := by
  classical
  refine (eventProb_le_sum hw (univ : Finset Bool) (fun i Φ => if i then R₁ Φ else R₂ Φ)
    (fun Φ hΦ => ?_) (b := fun _ => B) fun i _ => ?_).trans_eq (by simp)
  · rcases h Φ hΦ with h | h
    · exact ⟨true, mem_univ _, by simpa using h⟩
    · exact ⟨false, mem_univ _, by simpa using h⟩
  · cases i
    · simpa using h₂
    · simpa using h₁

theorem scale_le {y : ℝ} (hy : 0 ≤ y) :
    (8 * (Real.exp 1 * ((2 * (4 - 1) : ℕ) : ℝ))) ^ 10 * y ≤ 131 ^ 10 * y :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) exp_degree_6' 10) hy

omit [DecidableEq E] in
/-- The prefactor of the bounds with the optimal exponent is absorbed in the base. -/
theorem two_mul_tail_le {d : ℕ} (hE : Fintype.card E ≤ 2 * d ^ 2) {y : ℝ} (hy : 0 ≤ y) :
    2 * ((Fintype.card E : ℝ) / (Real.exp 1 * ((2 * (4 - 1) : ℕ) : ℝ)) *
      ((8 * (Real.exp 1 * ((2 * (4 - 1) : ℕ) : ℝ))) ^ 10 * y) ^ d) ≤ (2 * 131 ^ 10 * y) ^ d := by
  have hE' : (Fintype.card E : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h1 : (Fintype.card E : ℝ) / (Real.exp 1 * ((2 * (4 - 1) : ℕ) : ℝ)) ≤ 2 ^ d / 2 := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) exp_degree_6.1).trans ?_
    have := sq_le_two_pow d
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) d]
  have h2 := pow_le_pow_left₀ (by positivity) (scale_le hy) d
  calc _ ≤ 2 * (2 ^ d / 2 * (131 ^ 10 * y) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) zero_le_two
    _ = _ := by rw [mul_assoc 2 (131 ^ 10 : ℝ) y, mul_pow 2]; ring

/-- **Exponential suppression for Pauli errors and erasures.** Let at most `D ≥ 2` edges end at
every vertex of either graph that is not open, and let every relative cycle of weight less than `d ≥
2` be a stabilizer. For local stochastic noise of rate `p ≤ s ^ 6` with `r = 2eΔs < 1`, `Δ = 2 (D -
1)`, the two union-find decoders fail with probability at most `2 |E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_pauliFails_le {d D : ℕ} (hd2 : 2 ≤ d) (hD : 2 ≤ D)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ D)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p s : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ 6)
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
probability at most `|E| ρ^d / (8 (1 - ρ))` for rates `p ≤ (ρ / 33) ^ 6`. -/
theorem prob_pauliFails_le_of_degree_four {d : ℕ} (hd2 : 2 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    {w : Finset E → ℝ} {p ρ : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hp : p ≤ (ρ / 33) ^ 6) :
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
rate `p < p_th = 66 ^ (-6)`, the union-find decoders fail with probability at most
`(p / p_th) ^ (d / 6)`. -/
theorem prob_pauliFails_le_rpow {d : ℕ} (hd2 : 2 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset E → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / 66 ^ 6) :
    eventProb w (PauliFails endsX OX endsZ OZ SX SZ) ≤ (p / (1 / 66 ^ 6)) ^ ((d : ℝ) / 6) := by
  obtain ⟨y, hy0, hy1, hy6, hyd⟩ := exists_root (x := p / (1 / 66 ^ 6)) (by positivity)
    ((div_lt_one (by positivity)).2 hp) (k := 6) (by norm_num)
  refine (prob_pauliFails_le_of_degree_four hd2 hdX hdZ hDX hDZ hw hp0 (ρ := y / 2) (by positivity)
    (by linarith) (le_of_eq ?_)).trans ?_
  · rw [div_div, div_pow, hy6]
    ring
  · have h6 := hyd d
    norm_num only [Nat.cast_ofNat] at h6 ⊢
    rw [← h6]
    refine le_trans ?_ (prefactor_sq_le hy0 hy1 d)
    have hE' : (Fintype.card E : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hE
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by linarith)

/-- **The optimal exponent for Pauli errors mixed with erasures.** For graphs with at most four
edges at every vertex that is not open and at most `2 d²` edges in total, let qubits be erased with
local stochastic rate `pₑ ≤ y` and suffer Pauli errors with rate `p ≤ y²`, where `2 · 131^10 · y ≤
1`. The union-find decoders fail with probability at most `(2 · 131^10 · y) ^ d`: every erasure
counts once and every error twice towards `d`. -/
theorem prob_pauliFailsMixed_le {d : ℕ} (hd1 : 1 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset (E ⊕ E) → ℝ} {pₑ p y : ℝ}
    (hw : IsLocalStochastic w (Sum.elim (fun _ => pₑ) fun _ => p)) (hpₑ0 : 0 ≤ pₑ) (hp0 : 0 ≤ p)
    (hy0 : 0 ≤ y) (hpₑ : pₑ ≤ y) (hp : p ≤ y ^ 2) (hy : 2 * 131 ^ 10 * y ≤ 1) :
    eventProb w (PauliFailsMixed endsX OX endsZ OZ SX SZ) ≤ (2 * 131 ^ 10 * y) ^ d := by
  classical
  have hr := scale_le hy0
  have h1 := prob_uf_fail_optimal_le hd1 hdX (card_neighborFinset_edgeGraph_le hDX) (by norm_num)
    hw hpₑ0 hp0 hy0 hpₑ hp (hr.trans (by linarith))
  have h2 := prob_uf_fail_optimal_le hd1 hdZ (card_neighborFinset_edgeGraph_le hDZ) (by norm_num)
    hw hpₑ0 hp0 hy0 hpₑ hp (hr.trans (by linarith))
  rw [sum_filter_eq_eventProb] at h1 h2
  refine (eventProb_or_le hw.nonneg (R₁ := FailsMixed endsX OX SX) (R₂ := FailsMixed endsZ OZ SZ)
    (fun Φ hΦ => ?_) h1 h2).trans (two_mul_tail_le hE hy0)
  obtain ⟨x, z, ε, hε, hx, hz, Fx, σx, Cx, Fz, σz, Cz, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, h7⟩ := hΦ
  rcases not_and_or.1 h7 with h7 | h7
  · exact Or.inl ⟨x, ε, hε, hx, Fx, σx, Cx, a1, a2, a3, h7⟩
  · exact Or.inr ⟨z, ε, hε, hz, Fz, σz, Cz, a4, a5, a6, h7⟩

/-- **The threshold theorem with exponent `d / 2`** for local stochastic Pauli errors of rate
`p < p_th = 1 / (4 · 131 ^ 20)` without erasures, on graphs with at most four edges at every vertex
that is not open and at most `2 d²` edges in total. -/
theorem prob_pauliFailsErrors_le_rpow {d : ℕ} (hd1 : 1 ≤ d)
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    (hDX : ∀ v, ¬ OX v → #(univ.filter fun e => (endsX e).1 = v ∨ (endsX e).2 = v) ≤ 4)
    (hDZ : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset E → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / (4 * 131 ^ 20)) :
    eventProb w (PauliFailsErrors endsX OX endsZ OZ SX SZ) ≤
      (p / (1 / (4 * 131 ^ 20))) ^ ((d : ℝ) / 2) := by
  classical
  obtain ⟨y, hy0, hy1, hy2, hyd⟩ := exists_root (x := p / (1 / (4 * 131 ^ 20))) (by positivity)
    ((div_lt_one (by positivity)).2 hp) (k := 2) (by norm_num)
  have hs : √p = y / (2 * 131 ^ 10) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hp0 (by positivity), ← sq, div_pow, hy2]
    field_simp
    ring
  have hr := scale_le (Real.sqrt_nonneg p)
  have hy : 2 * 131 ^ 10 * √p = y := by rw [hs]; field_simp
  have h1 := prob_uf_fail_errors_le hd1 hdX (card_neighborFinset_edgeGraph_le hDX) (by norm_num)
    hw hp0 (hr.trans (by linarith))
  have h2 := prob_uf_fail_errors_le hd1 hdZ (card_neighborFinset_edgeGraph_le hDZ) (by norm_num)
    hw hp0 (hr.trans (by linarith))
  rw [sum_filter_eq_eventProb] at h1 h2
  refine (eventProb_or_le hw.nonneg (fun Φ hΦ => ?_) h1 h2).trans
    ((two_mul_tail_le hE (Real.sqrt_nonneg p)).trans_eq ?_)
  · obtain ⟨x, z, hx, hz, Fx, σx, Cx, Fz, σz, Cz, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, h7⟩ := hΦ
    rcases not_and_or.1 h7 with h7 | h7
    · exact Or.inl ⟨x, hx, Fx, σx, Cx, a1, a2, a3, h7⟩
    · exact Or.inr ⟨z, hz, Fz, σz, Cz, a4, a5, a6, h7⟩
  · rw [hy, hyd]
    norm_num

/-- **The expected number of rounds of growth** on a graph with at most four edges at every vertex
that is not open and at most `2 d²` edges in total is at most `6 + 4 log₂ d`, for local stochastic
Pauli errors and erasures of rate `p ≤ 66 ^ (-3)`. The error `z Φ` and the erasure `ε Φ` may depend
on the fault set `Φ` in any way. -/
theorem expected_rounds_le_of_degree_four {d : ℕ} (hd : 1 ≤ d)
    (hD : ∀ v, ¬ OZ v → #(univ.filter fun e => (endsZ e).1 = v ∨ (endsZ e).2 = v) ≤ 4)
    (hE : Fintype.card E ≤ 2 * d ^ 2) {w : Finset E → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 66 ^ 3)
    {z : Finset E → E → F2} (hz : ∀ Φ e, z Φ e ≠ 0 → e ∈ Φ) {ε : Finset E → Finset E}
    (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * rounds endsZ OZ (z Φ) (ε Φ) ≤ 6 + 4 * Real.logb 2 d := by
  classical
  obtain ⟨-, h2⟩ := exp_degree_6
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := expected_rounds_le_logb (card_neighborFinset_edgeGraph_le hD) (by norm_num) hw hp0
    (hp.trans ?_) (Nat.succ_le_of_lt (by positivity)) hE
  · refine (sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2
      (rounds_le_maxRounds (faults_subset (hz Φ) (hε Φ)))) (hw.nonneg Φ)).trans (h1.trans_eq ?_)
    push_cast
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_pow]
    push_cast
    ring
  · rw [← one_div_pow]
    refine pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le (by positivity) ?_) 3
    change 4 * Real.exp 1 * ((6 : ℕ) : ℝ) ≤ 66
    linarith

end UnionFind
