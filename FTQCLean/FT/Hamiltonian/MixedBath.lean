/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.StatDist
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mixed initial states of the bath

Definition 15.2 (p. 308) lets the bath be any quantum system, in any initial state, pure or
mixed. A mixed state `ρ` of the bath is given here by an ensemble: weights `w i ≥ 0` with sum `1`
and unit vectors `h i` of the bath, `ρ = ∑ i, w i |h i⟩⟨h i|` (`QHam.BathMixture`). Every density
operator on a Hilbert space is of this form, with countably many terms: its spectral
decomposition. The index type is arbitrary, so finite and countable ensembles are both covered.

A mixed state is an initial state, not a noise model. A Hamiltonian model
(`HamNoise.HamModel I H r`) gives the evolution of computer and bath and does not mention the state
in which the bath starts; the statements about a model hold for every state of its bath `H`, a unit
vector or an ensemble `ρ : BathMixture H ι` on the same space.

Started with the bath in `ρ`, the computer produces the mixture `∑ i, w i P_{h i}` of the outcome
distributions `P_h` it produces from the pure states `h i` of the bath: the Born probability
`tr (Π_o U (|0⟩⟨0| ⊗ ρ) U†)` is linear in `ρ` (`QHam.BathMixture.law`). Two ensembles of the same
density operator give the same mixture; the statements below hold for every ensemble, so they do
not need this.

The threshold statements of Theorem 15.5 on main hold for every unit vector of the bath, with a
Hamiltonian model that does not depend on it. Their mixed forms follow by convexity: the
statistical distance to a fixed distribution is convex (`QHam.BathMixture.statDist_law_le`), and
an average of numbers at most `δ` is at most `δ` (`QHam.BathMixture.avg_le`).

## Main definitions

* `QHam.BathMixture H ι`: a mixed state of the bath `H`, as an ensemble indexed by `ι`.
* `QHam.BathMixture.avg`, `QHam.BathMixture.law`: the average of a function of the pure states,
  and the outcome distribution of the mixture.
* `QHam.BathMixture.pure`: a unit vector as a mixed state.

## Main statements

* `QHam.BathMixture.avg_le`, `QHam.BathMixture.statDist_law_le`: averages and statistical
  distances of the mixture are bounded by the bounds for the pure states.
* `QHam.BathMixture.isProbDist_law`: the mixture of probability distributions is one.
* `QHam.BathMixture.law_pure`: the mixed forms contain the pure ones.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309).
-/

open Finset

namespace QHam

/-- **A mixed state of the bath** `ρ = ∑ i, w i |h i⟩⟨h i|` (Definition 15.2, any initial state
of the bath), given by nonnegative weights `w` with sum `1` and unit vectors `h = vec` of the
bath. The model of the noise (`HamNoise.HamModel`) is separate: it fixes the space `H` of the bath
and its Hamiltonian, and one model is used with every state of its bath. -/
structure BathMixture (H : Type*) [NormedAddCommGroup H] (ι : Type) where
  /-- The weights of the ensemble. -/
  w : ι → ℝ
  /-- The weights are nonnegative. -/
  w_nonneg : ∀ i, 0 ≤ w i
  /-- The weights sum to one. -/
  hasSum_w : HasSum w 1
  /-- The pure states of the ensemble. -/
  vec : ι → H
  /-- They are unit vectors. -/
  norm_vec : ∀ i, ‖vec i‖ = 1

namespace BathMixture

variable {H : Type*} [NormedAddCommGroup H] {ι : Type} (ρ : BathMixture H ι)

/-- **The average over the ensemble** of a real function `f` of the pure states of the bath:
`∑ i, w i f (h i)`. For `f h` the probability of an event from the bath state `h`, it is the
probability of the event from the mixed state. -/
noncomputable def avg (f : H → ℝ) : ℝ :=
  ∑' i, ρ.w i * f (ρ.vec i)

/-- **The outcome distribution from the mixed state**: the mixture `∑ i, w i P (h i)` of the
outcome distributions `P h` from the pure states of the bath. -/
noncomputable def law {Out : Type*} (P : H → Out → ℝ) (o : Out) : ℝ :=
  ρ.avg fun h => P h o

/-- **A unit vector of the bath as a mixed state**, the ensemble with one member. -/
def pure (h : H) (hh : ‖h‖ = 1) : BathMixture H Unit where
  w _ := 1
  w_nonneg _ := zero_le_one
  hasSum_w := by simp
  vec _ := h
  norm_vec _ := hh

/-- The average over a one-member ensemble is the value at its vector. -/
theorem avg_pure (h : H) (hh : ‖h‖ = 1) (f : H → ℝ) : (pure h hh).avg f = f h := by
  simp [avg, pure]

/-- **The mixed forms contain the pure ones**: the outcome distribution of a unit vector as a
mixed state is its outcome distribution. -/
theorem law_pure {Out : Type*} (h : H) (hh : ‖h‖ = 1) (P : H → Out → ℝ) :
    (pure h hh).law P = P h := by
  funext o
  exact avg_pure h hh _

/-- **An average of numbers in `[0, δ]` is at most `δ`**: if a function of the pure states of the
bath is nonnegative and at most `δ` on unit vectors, its average over a mixed state is at most
`δ`. -/
theorem avg_le {f : H → ℝ} {δ : ℝ} (hf0 : ∀ h, ‖h‖ = 1 → 0 ≤ f h)
    (hf : ∀ h, ‖h‖ = 1 → f h ≤ δ) : ρ.avg f ≤ δ := by
  have hle : ∀ i, ρ.w i * f (ρ.vec i) ≤ δ * ρ.w i := fun i => by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hf _ (ρ.norm_vec i)) (ρ.w_nonneg i)
  have hsum : HasSum (fun i => δ * ρ.w i) δ := by simpa using ρ.hasSum_w.mul_left δ
  have hs : Summable fun i => ρ.w i * f (ρ.vec i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ρ.w_nonneg i) (hf0 _ (ρ.norm_vec i))) hle
      hsum.summable
  exact (hs.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq

/-- **The weighted family of a bounded function is summable**: if `|f h| ≤ c` on the unit vectors
of the bath, the family `i ↦ w i f (h i)` is summable. -/
theorem summable_of_abs_le {f : H → ℝ} {c : ℝ} (hf : ∀ h, ‖h‖ = 1 → |f h| ≤ c) :
    Summable fun i => ρ.w i * f (ρ.vec i) :=
  Summable.of_norm_bounded (ρ.hasSum_w.summable.mul_right c) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.w_nonneg i)]
    exact mul_le_mul_of_nonneg_left (hf _ (ρ.norm_vec i)) (ρ.w_nonneg i)

/-- **The sum of the averages is the average of the sum**, for finitely many functions bounded on
the unit vectors of the bath. -/
theorem sum_avg {Out : Type*} [Fintype Out] {f : Out → H → ℝ} {c : Out → ℝ}
    (hf : ∀ o h, ‖h‖ = 1 → |f o h| ≤ c o) :
    ∑ o, ρ.avg (f o) = ρ.avg fun h => ∑ o, f o h := by
  simp only [avg, mul_sum]
  exact (Summable.tsum_finsetSum fun o _ => ρ.summable_of_abs_le (hf o)).symm

/-- **The average of a function constant on unit vectors** is that constant. -/
theorem avg_eq_of_forall {f : H → ℝ} {c : ℝ} (hf : ∀ h, ‖h‖ = 1 → f h = c) : ρ.avg f = c := by
  unfold avg
  rw [tsum_congr fun i => by rw [hf _ (ρ.norm_vec i)]]
  simpa using (ρ.hasSum_w.mul_right c).tsum_eq

/-- **The distance of an average to a number is at most the average distance**: if
`|f h - c| ≤ b` on the unit vectors of the bath, then `|avg f - c| ≤ avg |f - c|`. -/
theorem abs_avg_sub_le {f : H → ℝ} {c b : ℝ} (hf : ∀ h, ‖h‖ = 1 → |f h - c| ≤ b) :
    |ρ.avg f - c| ≤ ρ.avg fun h => |f h - c| := by
  have hs := ρ.summable_of_abs_le hf
  have hc : HasSum (fun i => ρ.w i * c) c := by simpa using ρ.hasSum_w.mul_right c
  have heq : ρ.avg f - c = ∑' i, ρ.w i * (f (ρ.vec i) - c) := by
    have h := (hs.hasSum.add hc).tsum_eq
    simp only [← mul_add, sub_add_cancel] at h
    unfold avg
    linarith
  have ha : Summable fun i => ‖ρ.w i * (f (ρ.vec i) - c)‖ := hs.abs
  have hn := norm_tsum_le_tsum_norm ha
  simp only [Real.norm_eq_abs] at hn
  rw [heq]
  refine hn.trans_eq (tsum_congr fun i => ?_)
  rw [abs_mul, abs_of_nonneg (ρ.w_nonneg i)]

/-- **The outcome distribution from a mixed state is a probability distribution** when those
from the unit vectors of the bath are. -/
theorem isProbDist_law {Out : Type*} [Fintype Out] {P : H → Out → ℝ}
    (hP : ∀ h, ‖h‖ = 1 → IsProbDist (P h)) : IsProbDist (ρ.law P) := by
  refine ⟨fun o => tsum_nonneg fun i =>
    mul_nonneg (ρ.w_nonneg i) ((hP _ (ρ.norm_vec i)).nonneg o), ?_⟩
  have hb : ∀ o h, ‖h‖ = 1 → |P h o| ≤ 1 := fun o h hh => by
    have hd := hP h hh
    rw [abs_of_nonneg (hd.nonneg o), ← hd.sum_eq_one]
    exact single_le_sum (fun o _ => hd.nonneg o) (mem_univ o)
  exact (ρ.sum_avg (f := fun o h => P h o) hb).trans
    (ρ.avg_eq_of_forall fun h hh => (hP h hh).sum_eq_one)

/-- **The statistical distance to a fixed distribution is convex**: if every unit vector of the
bath gives an outcome distribution within statistical distance `ε` of `Q`, so does every mixed
state of the bath. -/
theorem statDist_law_le {Out : Type*} [Fintype Out] {P : H → Out → ℝ} {Q : Out → ℝ} {ε : ℝ}
    (hP : ∀ h, ‖h‖ = 1 → statDist (P h) Q ≤ ε) : statDist (ρ.law P) Q ≤ ε := by
  have hsum : ∀ h, ‖h‖ = 1 → ∑ o, |P h o - Q o| ≤ 2 * ε := fun h hh => by
    have := hP h hh
    unfold statDist at this
    linarith
  have hb : ∀ o h, ‖h‖ = 1 → |P h o - Q o| ≤ 2 * ε := fun o h hh =>
    (single_le_sum (fun o _ => abs_nonneg (P h o - Q o)) (mem_univ o)).trans (hsum h hh)
  unfold statDist
  calc (1 / 2) * ∑ o, |ρ.law P o - Q o|
      ≤ (1 / 2) * ∑ o, ρ.avg fun h => |P h o - Q o| := by
        gcongr with o
        exact ρ.abs_avg_sub_le (hb o)
    _ = (1 / 2) * ρ.avg fun h => ∑ o, |P h o - Q o| := by
        rw [ρ.sum_avg (f := fun o h => |P h o - Q o|) fun o h hh =>
          (abs_abs _).trans_le (hb o h hh)]
    _ ≤ (1 / 2) * (2 * ε) := by
        gcongr
        exact ρ.avg_le (fun h _ => sum_nonneg fun o _ => abs_nonneg _) hsum
    _ = ε := by ring

end BathMixture

end QHam
