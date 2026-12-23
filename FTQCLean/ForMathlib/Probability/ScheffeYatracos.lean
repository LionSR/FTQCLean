/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# The Scheffé–Yatracos minimum distance estimate

We choose among candidate distributions `q₁, …, q_N` on a finite set the one closest to an unknown
distribution `p`, using an empirical measure `μ` (any function `Ω → ℝ`). The **Yatracos sets** are
`A_{jk} = {q_j > q_k}` (`Yatracos.yat`), and the **minimum distance estimate** `î` minimises
`D(i) = max_{j,k} |q_i(A_{jk}) - μ(A_{jk})|` (`Yatracos.D`).

* `Yatracos.l1_eq` (Scheffé's identity) : `‖q_j - q_k‖₁ = 2 (q_j(A_{jk}) - q_k(A_{jk}))` for
  distributions of equal mass.
* `Yatracos.abs_mass_sub_le` : `|q(A) - p(A)| ≤ ‖q - p‖₁ / 2` for distributions of equal mass.
* `Yatracos.l1_le` (Devroye–Lugosi) : if `|μ(A_{jk}) - p(A_{jk})| ≤ Δ` on all Yatracos sets,
  then `‖q_î - p‖₁ ≤ 3 minᵢ ‖qᵢ - p‖₁ + 4 Δ`. The estimate is within a constant factor of the
  best candidate, plus a uniform deviation over only `N²` sets, which a union bound controls.
* `Yatracos.exists_mde` : a minimum distance estimate exists.

## References

* Y. G. Yatracos, *Rates of convergence of minimum distance estimators and Kolmogorov's
  entropy*, Ann. Statist. 13 (1985).
* L. Devroye and G. Lugosi, *Combinatorial Methods in Density Estimation*, Springer (2001),
  Theorem 6.3.
-/

open Finset

namespace Yatracos

variable {Ω ι : Type*} [Fintype Ω]

/-- The `ℓ¹` distance. -/
def l1 (f g : Ω → ℝ) : ℝ := ∑ ω, |f ω - g ω|

/-- The mass of `A`. -/
def mass (f : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ ω ∈ A, f ω

/-- The Yatracos set `{q_j > q_k}`. -/
noncomputable def yat (q : ι → Ω → ℝ) (j k : ι) : Finset Ω :=
  univ.filter fun ω => q k ω < q j ω

lemma mass_add_compl (f : Ω → ℝ) (A : Finset Ω) [DecidableEq Ω] :
    mass f A + mass f Aᶜ = ∑ ω, f ω := by
  unfold mass; rw [sum_add_sum_compl]

/-- **Scheffé's identity.** -/
theorem l1_eq {f g : Ω → ℝ} (h : ∑ ω, f ω = ∑ ω, g ω) :
    l1 f g = 2 * (mass f (univ.filter fun ω => g ω < f ω) -
      mass g (univ.filter fun ω => g ω < f ω)) := by
  classical
  set A := univ.filter fun ω => g ω < f ω
  have hsplit : l1 f g = ∑ ω ∈ A, (f ω - g ω) + ∑ ω ∈ Aᶜ, (g ω - f ω) := by
    unfold l1
    rw [← sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl fun ω hω => abs_of_pos (sub_pos.mpr (mem_filter.mp hω).2)
    · refine sum_congr rfl fun ω hω => ?_
      have : ¬ g ω < f ω := fun h' => (mem_compl.mp hω) (mem_filter.mpr ⟨mem_univ _, h'⟩)
      rw [abs_of_nonpos (by linarith [not_lt.mp this]), neg_sub]
  have htot : ∑ ω ∈ A, (f ω - g ω) + ∑ ω ∈ Aᶜ, (f ω - g ω) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, h, sub_self]
  rw [hsplit]
  unfold mass
  rw [← sum_sub_distrib]
  have : ∑ ω ∈ Aᶜ, (g ω - f ω) = -∑ ω ∈ Aᶜ, (f ω - g ω) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun ω _ => by ring
  linarith

/-- `|q(A) - p(A)| ≤ ‖q - p‖₁ / 2` for functions of equal total mass. -/
theorem abs_mass_sub_le {f g : Ω → ℝ} (h : ∑ ω, f ω = ∑ ω, g ω) (A : Finset Ω) :
    |mass f A - mass g A| ≤ l1 f g / 2 := by
  classical
  have h1 : mass f A - mass g A = ∑ ω ∈ A, (f ω - g ω) := by unfold mass; rw [sum_sub_distrib]
  have h2 : ∑ ω ∈ A, (f ω - g ω) = -∑ ω ∈ Aᶜ, (f ω - g ω) := by
    have := sum_add_sum_compl A fun ω => f ω - g ω
    have h3 : ∑ ω, (f ω - g ω) = 0 := by rw [sum_sub_distrib, h, sub_self]
    linarith
  have hA : |∑ ω ∈ A, (f ω - g ω)| ≤ ∑ ω ∈ A, |f ω - g ω| := abs_sum_le_sum_abs _ _
  have hAc : |∑ ω ∈ Aᶜ, (f ω - g ω)| ≤ ∑ ω ∈ Aᶜ, |f ω - g ω| := abs_sum_le_sum_abs _ _
  have htot : l1 f g = ∑ ω ∈ A, |f ω - g ω| + ∑ ω ∈ Aᶜ, |f ω - g ω| := by
    unfold l1; rw [sum_add_sum_compl]
  have : |∑ ω ∈ A, (f ω - g ω)| = |∑ ω ∈ Aᶜ, (f ω - g ω)| := by rw [h2, abs_neg]
  rw [h1, htot]
  linarith

variable [Fintype ι] [Nonempty ι]

/-- The Yatracos discrepancy of candidate `i` against `μ`. -/
noncomputable def D (q : ι → Ω → ℝ) (μ : Ω → ℝ) (i : ι) : ℝ :=
  (univ : Finset (ι × ι)).sup' univ_nonempty fun jk =>
    |mass (q i) (yat q jk.1 jk.2) - mass μ (yat q jk.1 jk.2)|

lemma le_D (q : ι → Ω → ℝ) (μ : Ω → ℝ) (i j k : ι) :
    |mass (q i) (yat q j k) - mass μ (yat q j k)| ≤ D q μ i :=
  le_sup' (fun jk : ι × ι => |mass (q i) (yat q jk.1 jk.2) - mass μ (yat q jk.1 jk.2)|)
    (mem_univ (j, k))

lemma D_le {q : ι → Ω → ℝ} {μ p : Ω → ℝ} {Δ : ℝ} (i : ι) (hp : ∑ ω, q i ω = ∑ ω, p ω)
    (hΔ : ∀ j k, |mass μ (yat q j k) - mass p (yat q j k)| ≤ Δ) :
    D q μ i ≤ l1 (q i) p / 2 + Δ := by
  refine sup'_le _ _ fun jk _ => ?_
  have h1 := abs_mass_sub_le hp (yat q jk.1 jk.2)
  have h2 := hΔ jk.1 jk.2
  calc |mass (q i) (yat q jk.1 jk.2) - mass μ (yat q jk.1 jk.2)|
      ≤ |mass (q i) (yat q jk.1 jk.2) - mass p (yat q jk.1 jk.2)| +
        |mass p (yat q jk.1 jk.2) - mass μ (yat q jk.1 jk.2)| := abs_sub_le _ _ _
    _ ≤ l1 (q i) p / 2 + Δ := by rw [abs_sub_comm (mass p _)]; linarith

omit [Nonempty ι] in
lemma l1_triangle (f g h : Ω → ℝ) : l1 f h ≤ l1 f g + l1 g h := by
  unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun ω _ => abs_sub_le _ _ _

/-- **The minimum distance estimate is within a factor `3` of the best candidate.** -/
theorem l1_le {q : ι → Ω → ℝ} {μ p : Ω → ℝ} {Δ : ℝ} (hq : ∀ i, ∑ ω, q i ω = 1)
    (hp : ∑ ω, p ω = 1) (hΔ : ∀ j k, |mass μ (yat q j k) - mass p (yat q j k)| ≤ Δ)
    {î : ι} (hî : ∀ i, D q μ î ≤ D q μ i) (i : ι) :
    l1 (q î) p ≤ 3 * l1 (q i) p + 4 * Δ := by
  have hqi : ∑ ω, q i ω = ∑ ω, p ω := by rw [hq, hp]
  have hs := l1_eq (f := q î) (g := q i) (by rw [hq, hq])
  change l1 (q î) (q i) = 2 * (mass (q î) (yat q î i) - mass (q i) (yat q î i)) at hs
  have h1 := le_D q μ î î i
  have h2 := le_D q μ i î i
  have h3 := hî i
  have h4 := D_le i hqi hΔ
  have hab : mass (q î) (yat q î i) - mass (q i) (yat q î i) ≤
      |mass (q î) (yat q î i) - mass μ (yat q î i)| +
        |mass (q i) (yat q î i) - mass μ (yat q î i)| := by
    rw [abs_sub_comm (mass (q i) _)]
    exact (le_abs_self _).trans (abs_sub_le _ _ _)
  have := l1_triangle (q î) (q i) p
  linarith

/-- A minimum distance estimate exists. -/
theorem exists_mde (q : ι → Ω → ℝ) (μ : Ω → ℝ) : ∃ î, ∀ i, D q μ î ≤ D q μ i :=
  Finite.exists_min (D q μ)

end Yatracos
