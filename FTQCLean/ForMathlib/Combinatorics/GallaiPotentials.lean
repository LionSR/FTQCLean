/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BellmanFord
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Feasible potentials (Gallai) and Johnson reweighting

For a finite digraph `E` with integer weights `w`, a **feasible potential** is `p : V → ℤ`
with `p v ≤ p u + w u v` on every arc `u → v`.

* `GallaiPotentials.cost_reweight`: under the reduced weights `w' u v = w u v + p u - p v`
  the cost of a walk changes by `p (start) - p (end)`; on closed walks it is unchanged.
* `GallaiPotentials.exists_potential_iff` (Gallai 1958): a feasible potential exists iff no
  closed walk has negative cost. The potential is built from the Bellman–Ford tables:
  `p v = min_s bf s (|V| - 1) v`.
* `GallaiPotentials.reweight_nonneg`: with a feasible potential all reduced weights are
  nonnegative (Johnson's reweighting, which lets Dijkstra-type methods run on graphs with
  negative arcs).

## References

* T. Gallai, *Maximum-minimum Sätze über Graphen*, Acta Math. Acad. Sci. Hungar. 9 (1958).
* D. B. Johnson, *Efficient algorithms for shortest paths in sparse networks*, J. ACM 24 (1977).
-/

namespace GallaiPotentials

open Finset BellmanFord

variable {V : Type*} (E : V → V → Prop) (w : V → V → ℤ)

/-- `p` is a feasible potential. -/
def Feasible (p : V → ℤ) : Prop := ∀ u v, E u v → p v ≤ p u + w u v

/-- Reduced weights. -/
def reweight (p : V → ℤ) (u v : V) : ℤ := w u v + p u - p v

/-- Reweighting changes the cost of a walk by the potential difference of its endpoints. -/
theorem cost_reweight (p : V → ℤ) (f : ℕ → V) (j : ℕ) :
    cost (reweight w p) f j = cost w f j + p (f 0) - p (f j) := by
  induction j with
  | zero => simp [cost]
  | succ j ih => rw [cost_succ, cost_succ, ih, reweight]; ring

theorem reweight_nonneg {p : V → ℤ} (hp : Feasible E w p) {u v : V} (h : E u v) :
    0 ≤ reweight w p u v := by
  have := hp u v h; unfold reweight; linarith

/-- A feasible potential certifies that every closed walk is nonnegative. -/
theorem cost_nonneg_of_feasible {p : V → ℤ} (hp : Feasible E w p) (c : ℕ → V) (L : ℕ)
    (hc : IsWalk E c L) (hcl : c L = c 0) : 0 ≤ cost w c L := by
  have h := cost_reweight w p c L
  rw [hcl, add_sub_cancel_right] at h
  rw [← h]
  exact sum_nonneg fun i hi => reweight_nonneg E w hp (hc i (mem_range.1 hi))

variable [Finite V]

/-- **Gallai's theorem.** A feasible potential exists iff no closed walk has negative cost. -/
theorem exists_potential_iff :
    (∃ p, Feasible E w p) ↔ ∀ c L, IsWalk E c L → c L = c 0 → 0 ≤ cost w c L := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun ⟨p, hp⟩ => cost_nonneg_of_feasible E w hp, fun hneg => ?_⟩
  have hneg' : ∀ s : V, ∀ c L, IsWalk E c L → c L = c 0 → Reach E s (c 0) →
      0 ≤ cost w c L := fun _ c L hc hcl _ => hneg c L hc hcl
  set m := Fintype.card V - 1
  let π : V → WithTop ℤ := fun v => univ.inf fun s => bf E w s m v
  have hfin : ∀ v, π v ≠ ⊤ := by
    intro v
    have h1 : π v ≤ bf E w v m v := inf_le (mem_univ v)
    have h2 := bf_le E w v (fun _ => v) m 0 (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
      (Nat.zero_le _)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (h1.trans h2)
  have hrel : ∀ u v, E u v → π v ≤ π u + (w u v : WithTop ℤ) := by
    intro u v h
    obtain ⟨s', -, hs'⟩ := exists_mem_eq_inf univ ⟨u, mem_univ u⟩ fun s => bf E w s m u
    calc π v ≤ bf E w s' m v := inf_le (mem_univ s')
      _ ≤ bf E w s' (m + 1) v := bf_stable E w s' (hneg' s') _ v
      _ ≤ bf E w s' m u + (w u v : WithTop ℤ) := step_le_edge E w _ h
      _ = π u + (w u v : WithTop ℤ) := by change _ = (univ.inf _) + _; rw [hs']
  refine ⟨fun v => (π v).untop (hfin v), fun u v h => ?_⟩
  have := hrel u v h
  rw [← WithTop.coe_untop (π v) (hfin v), ← WithTop.coe_untop (π u) (hfin u),
    ← WithTop.coe_add, WithTop.coe_le_coe] at this
  exact this

end GallaiPotentials
