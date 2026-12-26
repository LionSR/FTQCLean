/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The `O(k^{3/4})` depth count for a layer of logical Clifford gates

arXiv:2407.18490 (Xu et al.), Thm. `theorem:parallel_Clifford_gates`, second claim, and its
proof in App. `sec:proof_parallel_Clifford_gates` (`main_arXiv.tex`, lines 1718–1741): a layer of
Hadamard, `S` and `CNOT` gates on the `k = s²` logical qubits of an `s × s` grid is implemented in
`O(k^{3/4})` logical cycles. The `CNOT`s whose ancilla is shared are grouped into clusters; a
cluster is *dense* when it has more than `m` `CNOT`s and *sparse* otherwise. The sparse clusters
are run in at most `m` sequences, each taking one `CNOT` from every cluster and costing `O(√k)`
cycles; the dense clusters are run one by one at `O(1)` cycles each, and there are at most `k / m`
of them. With `m = Θ(k^{1/4})` the total is `O(m √k) + O(k / m) = O(k^{3/4})`, and the Hadamard and
`S` parts, of cost `O(√k log k)`, fit in the same bound.

This file proves the two combinatorial steps and the arithmetic:

* `HGPCliffordDepth.exists_sparse_schedule`: clusters of size at most `m` are scheduled in `m`
  rounds with at most one `CNOT` of each cluster per round;
* `HGPCliffordDepth.card_dense_mul_le`: the number of dense clusters times `m + 1` is at most the
  number of `CNOT`s;
* `HGPCliffordDepth.depth_le`: with `m = ⌈√s⌉₊` the total cost
  `c₁ s log k + c₂ s + a m s + b D` is at most `(4 c₁ + c₂ + 2 a + b) k^{3/4}`.

**Scope restriction (cost model):** the cycle costs of the individual steps (`O(√k)` per sparse
sequence and per column-by-column or row-by-row sweep, `O(1)` per dense cluster, `O(√k log k)` for
the transversal Hadamard and `|i⟩` preparation) are not derived from a circuit model; they enter as
the constants `a`, `b`, `c₁`, `c₂`. The count bounds the sum of these costs. Documented in
`docs/paper-gaps/xu24_hgp_clifford_generation.tex`.
-/

open Finset

namespace HGPCliffordDepth

/-- arXiv:2407.18490, App. `sec:proof_parallel_Clifford_gates` (line 1736): `CNOT`s `E` grouped
into clusters by `cl`, each of size at most `m`, are run in `m` rounds `r e : Fin m` so that two
`CNOT`s of one cluster never share a round. -/
theorem exists_sparse_schedule {E A : Type*} [Fintype E] [DecidableEq A] (cl : E → A) (m : ℕ)
    (h : ∀ a, #{e | cl e = a} ≤ m) :
    ∃ r : E → Fin m, ∀ e e', cl e = cl e' → r e = r e' → e = e' := by
  classical
  let idx := Fintype.equivFin E
  let rk : E → ℕ := fun e => #{e' | cl e' = cl e ∧ idx e' < idx e}
  have hrk : ∀ e, rk e < m := fun e => by
    refine lt_of_lt_of_le (card_lt_card ?_) (h (cl e))
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.1
    · have := hsub (mem_filter.2 ⟨mem_univ e, rfl⟩)
      simp at this
  have hlt : ∀ e e', cl e = cl e' → idx e < idx e' → rk e < rk e' := fun e e' hc hi => by
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hc, hx.2.trans hi⟩
    · have := hsub (mem_filter.2 ⟨mem_univ e, hc, hi⟩)
      simp at this
  refine ⟨fun e => ⟨rk e, hrk e⟩, fun e e' hc hr => ?_⟩
  have hr' : rk e = rk e' := congrArg Fin.val hr
  rcases lt_trichotomy (idx e) (idx e') with hi | hi | hi
  · exact absurd hr' (hlt e e' hc hi).ne
  · exact idx.injective hi
  · exact absurd hr' (hlt e' e hc.symm hi).ne'

/-- arXiv:2407.18490, App. `sec:proof_parallel_Clifford_gates` (line 1738): the clusters with
more than `m` `CNOT`s number at most `N / (m + 1)`, where `N` is the number of `CNOT`s. -/
theorem card_dense_mul_le {A : Type*} (s : Finset A) (n : A → ℕ) (m : ℕ) :
    #{a ∈ s | m < n a} * (m + 1) ≤ ∑ a ∈ s, n a := by
  classical
  calc #{a ∈ s | m < n a} * (m + 1) = #{a ∈ s | m < n a} • (m + 1) := by rw [smul_eq_mul]
    _ ≤ ∑ a ∈ s with m < n a, n a := card_nsmul_le_sum _ _ _ fun a ha => (mem_filter.1 ha).2
    _ ≤ ∑ a ∈ s, n a := sum_le_sum_of_subset (filter_subset _ _)

/-- `√s · log (s²) ≤ 4 s^{3/2}` for `s ≥ 0`: the transversal Hadamard and `S` parts, of cost
`O(√k log k)` (arXiv:2407.18490, line 1724), fit in `O(k^{3/4})`. -/
theorem mul_log_sq_le {s : ℝ} (hs : 0 ≤ s) : s * Real.log (s ^ 2) ≤ 4 * s ^ (3 / 2 : ℝ) := by
  have h1 : Real.log s ≤ s ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hs (by norm_num)
  have h2 : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hs (by norm_num),
      Real.rpow_one]
  rw [Real.log_pow, h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs]

/-- arXiv:2407.18490, App. `sec:proof_parallel_Clifford_gates` (lines 1718–1741), the depth count
for an `s × s` grid of `k = s²` logical qubits. With `m = ⌈√s⌉₊ = Θ(k^{1/4})`, `D` dense clusters
with `D (m + 1) ≤ k`, cost at most `c₁ √k log k` for the Hadamard and `S` parts, `c₂ √k` for the
aligned `CNOT`s and the sweeps, `a √k` for each of the `m` sparse sequences and `b` for each dense
cluster, the total is at most `(4 c₁ + c₂ + 2 a + b) k^{3/4}`.

**Scope restriction (cost model):** the per-step costs are the hypotheses `a, b, c₁, c₂ ≥ 0` of
the cost model, not derived from a circuit; see
`docs/paper-gaps/xu24_hgp_clifford_generation.tex`. -/
theorem depth_le {s k D : ℕ} (hs : 1 ≤ s) (hk : k = s ^ 2) {a b c₁ c₂ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hD : D * (⌈Real.sqrt s⌉₊ + 1) ≤ k) :
    c₁ * s * Real.log k + c₂ * s + a * ⌈Real.sqrt s⌉₊ * s + b * D ≤
      (4 * c₁ + c₂ + 2 * a + b) * (k : ℝ) ^ (3 / 4 : ℝ) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set r := Real.sqrt s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = s := Real.mul_self_sqrt hs0
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hs1
  have hK : (k : ℝ) ^ (3 / 4 : ℝ) = s * r := by
    rw [hk, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs0, hr, Real.sqrt_eq_rpow,
      ← Real.rpow_one_add' hs0 (by norm_num)]
    norm_num
  have hK' : (s : ℝ) ^ (3 / 2 : ℝ) = s * r := by
    rw [hr, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hs0 (by norm_num), Real.rpow_one]
  -- the Hadamard and `S` parts
  have hlog : s * Real.log k ≤ 4 * (s * r) := by
    rw [hk, Nat.cast_pow, ← hK']
    exact mul_log_sq_le hs0
  -- the sparse clusters: `m ≤ √s + 1 ≤ 2 √s`
  set m := ⌈r⌉₊
  have hm : (m : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one hr0
    linarith
  have hmr : r ≤ m := Nat.le_ceil r
  -- the dense clusters: `D ≤ s² / (m + 1) ≤ s √s`
  have hDr : (D : ℝ) * r ≤ s * s := by
    have h : (D : ℝ) * (m + 1) ≤ s * s := by
      have := (Nat.cast_le (α := ℝ)).2 hD
      rw [hk] at this
      push_cast at this
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hDle : (D : ℝ) ≤ s * r := by
    have h : (D : ℝ) * r ≤ (s * r) * r := by nlinarith
    exact le_of_mul_le_mul_right h (by linarith)
  rw [hK]
  have e1 : c₁ * s * Real.log k ≤ c₁ * (4 * (s * r)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog hc₁
  have e2 : c₂ * s ≤ c₂ * (s * r) := mul_le_mul_of_nonneg_left (by nlinarith) hc₂
  have e3 : a * m * s ≤ a * (2 * r) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha) hs0
  have e4 : b * D ≤ b * (s * r) := mul_le_mul_of_nonneg_left hDle hb
  nlinarith

end HGPCliffordDepth
