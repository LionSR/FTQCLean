/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ClosedSurfaceCodes

/-!
# The Fetaya and Delfosse bounds for surface codes, from systolic inequalities

Breuckmann and Eberhardt (arXiv:2103.06309v2, §3.4, main.tex L449–450) quote two tradeoffs for
surface codes, the codes of graphs cellularly embedded in closed surfaces:

* Fetaya (J. Math. Phys. 53 (2012) 062202): `d² = O(n)`;
* Delfosse (arXiv:1301.6588): `k d² = O((log k)² n)`.

Both are consequences of **systolic inequalities** of the surface: the distance of the code of
a combinatorial map `M` is the smaller of the two combinatorial systoles, the length `sys(G)` of
the shortest homologically nontrivial loop of the graph and the length `sys(G*)` of the
shortest one of the dual graph (`CombinatorialMap.distance_eq_min_systole`), and the number of
logical qubits is `k = 2g` (`CombinatorialMap.numLogical_eq_two_mul_genus`).

This file names the two geometric inputs as hypotheses on a combinatorial map and proves the
code-theoretic consequences:

* `CombinatorialMap.SystolicProductLe c`: `sys(G) · sys(G*) ≤ c n`, a combinatorial Loewner
  inequality; then `d² ≤ c n` (`CombinatorialMap.sq_le_of_systolicProductLe`, Fetaya's bound).
* `CombinatorialMap.GromovSystolicLe c`: `g · sys(G) · sys(G*) ≤ c (log g)² n`, the
  combinatorial form of Gromov's inequality `sys² ≤ C (log g)² Area / g` for surfaces of genus
  `g`; then `k d² ≤ 2c (log k)² n` (`CombinatorialMap.numLogical_mul_sq_le_of_gromovSystolicLe`,
  Delfosse's bound).

The hypotheses are stated for every lower bound of the systoles, so that no arithmetic in
`ℕ∞` is needed, and the systoles are written as the distances `d_Z` and `d_X`, which equal them
(`CombinatorialMap.zDistance_eq_systole`, `CombinatorialMap.xDistance_eq_systole_dual`).

**Scope restriction (BE-19, systolic inputs):** the two systolic inequalities themselves
(Fetaya's combinatorial Loewner-type argument; the exponential growth of balls of radius below
`sys/2` used by Delfosse, after Gromov) are not formalized; they are explicit hypotheses
(`SystolicProductLe`, `GromovSystolicLe`). Only closed orientable surfaces given by combinatorial
maps are treated. Recorded in `docs/paper-gaps/breuckmann_eberhardt_errata.tex` (BE-19).

## Main definitions

* `CombinatorialMap.systole`: the combinatorial homological systole of the graph of a map.
* `CombinatorialMap.SystolicProductLe`, `CombinatorialMap.GromovSystolicLe`: the two hypotheses.

## Main statements

* `CombinatorialMap.zDistance_eq_systole`, `CombinatorialMap.xDistance_eq_systole_dual`.
* `CombinatorialMap.sq_le_mul_of_le_distance`: `d² ≤ a b` for lower bounds `a ≤ d_Z`, `b ≤ d_X`
  attained by `d`.
* `CombinatorialMap.sq_le_of_systolicProductLe`: Fetaya's bound `d² ≤ c n`.
* `CombinatorialMap.numLogical_mul_sq_le_of_gromovSystolicLe`: Delfosse's bound
  `k d² ≤ 2c (log k)² n`.
-/

open Finset

namespace SurfaceCode

namespace CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- The **combinatorial homological systole** of the graph of a map: the least length of a
simple loop that is not the boundary of a set of faces (`⊤` if there is none). Breuckmann and
Eberhardt, arXiv:2103.06309v2, §2.2, L307–309 (the distance is the `1`-systole) and §3.4,
L449–450. -/
noncomputable def systole : ℕ∞ :=
  ⨅ C : {C : Finset M.Edge // M.IsSimpleLoop C ∧ ¬M.IsBoundary (indicator C)}, (C.1.card : ℕ∞)

/-- The `Z`-distance of a closed surface code is the systole of its graph
(`zDistance_eq_iInf_simpleLoop`; review §2.2, L307–309). -/
theorem zDistance_eq_systole : M.code.zDistance = M.systole :=
  M.zDistance_eq_iInf_simpleLoop

/-- The `X`-distance of a closed surface code is the systole of the dual graph
(`xDistance_eq_iInf_dualSimpleLoop`; review §2.2, L307–309). -/
theorem xDistance_eq_systole_dual : M.code.xDistance = M.dual.systole :=
  M.xDistance_eq_iInf_dualSimpleLoop

/-- **The distance is the smaller systole** (review §2.2, L307–309):
`d = min(sys(G), sys(G*))`. -/
theorem distance_eq_min_systole_dual :
    M.code.toStabCode.distance = min M.systole M.dual.systole :=
  M.distance_eq_min_systole

/-- A lower bound on the distance bounds both systoles from below (review §2.2, L307–309). -/
theorem le_systole_of_le_distance {d : ℕ} (hd : (d : ℕ∞) ≤ M.code.toStabCode.distance) :
    (d : ℕ∞) ≤ M.systole ∧ (d : ℕ∞) ≤ M.dual.systole := by
  rw [distance_eq_min_systole_dual, le_min_iff] at hd
  exact hd

/-- **Combinatorial Loewner inequality** with constant `c` (the geometric input of Fetaya,
J. Math. Phys. 53 (2012) 062202; review §3.4, L449): the product of the systoles of the graph
and of its dual graph is at most `c n`, `n` the number of edges. Stated for all lower bounds of
the two systoles.

**Scope restriction (BE-19, systolic inputs):** a hypothesis, not proved here
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-19). -/
def SystolicProductLe (c : ℝ) : Prop :=
  ∀ a b : ℕ, (a : ℕ∞) ≤ M.systole → (b : ℕ∞) ≤ M.dual.systole →
    (a : ℝ) * b ≤ c * Fintype.card M.Edge

/-- **Combinatorial Gromov inequality** with constant `c` (the geometric input of Delfosse,
arXiv:1301.6588, after Gromov's `sys² ≤ C (log g)² Area / g`; review §3.4, L450): for a map of
genus `g`, `g · sys(G) · sys(G*) ≤ c (log g)² n`. Stated for all lower bounds of the two
systoles.

**Scope restriction (BE-19, systolic inputs):** a hypothesis, not proved here
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-19). -/
def GromovSystolicLe (c : ℝ) : Prop :=
  ∀ a b : ℕ, (a : ℕ∞) ≤ M.systole → (b : ℕ∞) ≤ M.dual.systole →
    (M.genus : ℝ) * (a * b) ≤ c * Real.log M.genus ^ 2 * Fintype.card M.Edge

/-- **Fetaya's bound** `d² = O(n)` for surface codes (Fetaya, J. Math. Phys. 53 (2012) 062202;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.4, L449), from the combinatorial Loewner
inequality: if `d` is at most the distance, then `d² ≤ c n`.

**Scope restriction (BE-19, systolic inputs):** the systolic inequality is the hypothesis
`SystolicProductLe` (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-19). -/
theorem sq_le_of_systolicProductLe {c : ℝ} (h : M.SystolicProductLe c) {d : ℕ}
    (hd : (d : ℕ∞) ≤ M.code.toStabCode.distance) :
    (d : ℝ) ^ 2 ≤ c * Fintype.card M.Edge := by
  obtain ⟨h1, h2⟩ := M.le_systole_of_le_distance hd
  rw [sq]
  exact h d d h1 h2

/-- **Delfosse's bound** `k d² = O((log k)² n)` for surface codes (Delfosse, arXiv:1301.6588;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.4, L450), from the combinatorial Gromov
inequality: for a connected map with `k = 2g` logical qubits (`numLogical_eq_two_mul_genus`)
and `d` at most the distance, `k d² ≤ 2c (log k)² n`. The factor `2` comes from `k = 2g` and
`log g ≤ log k`.

**Scope restriction (BE-19, systolic inputs):** the systolic inequality is the hypothesis
`GromovSystolicLe` (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-19). -/
theorem numLogical_mul_sq_le_of_gromovSystolicLe [Nonempty D] (hc : M.Connected) {c : ℝ}
    (hc0 : 0 ≤ c) (h : M.GromovSystolicLe c) {d : ℕ}
    (hd : (d : ℕ∞) ≤ M.code.toStabCode.distance) :
    (M.code.toStabCode.numLogical : ℝ) * d ^ 2 ≤
      2 * c * Real.log M.code.toStabCode.numLogical ^ 2 * Fintype.card M.Edge := by
  obtain ⟨h1, h2⟩ := M.le_systole_of_le_distance hd
  have hdd := h d d h1 h2
  rw [M.numLogical_eq_two_mul_genus hc]
  push_cast
  have hn : (0 : ℝ) ≤ Fintype.card M.Edge := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos M.genus with hg | hg
  · rw [hg]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.log_zero]
    positivity
  have hg1 : (1 : ℝ) ≤ M.genus := by exact_mod_cast hg
  have hlog0 : 0 ≤ Real.log (M.genus : ℝ) := Real.log_nonneg hg1
  have hlog : Real.log (M.genus : ℝ) ≤ Real.log (2 * M.genus) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq : Real.log (M.genus : ℝ) ^ 2 ≤ Real.log (2 * M.genus) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hcn : 0 ≤ c * Fintype.card M.Edge := mul_nonneg hc0 hn
  calc (2 * (M.genus : ℝ)) * d ^ 2 = 2 * ((M.genus : ℝ) * (d * d)) := by ring
    _ ≤ 2 * (c * Real.log M.genus ^ 2 * Fintype.card M.Edge) := by linarith
    _ = 2 * (Real.log M.genus ^ 2 * (c * Fintype.card M.Edge)) := by ring
    _ ≤ 2 * (Real.log (2 * M.genus) ^ 2 * (c * Fintype.card M.Edge)) := by
        have := mul_le_mul_of_nonneg_right hsq hcn
        linarith
    _ = 2 * c * Real.log (2 * M.genus) ^ 2 * Fintype.card M.Edge := by ring

end CombinatorialMap

end SurfaceCode
