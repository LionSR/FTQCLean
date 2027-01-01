/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Plant

/-!
# Joint fault and private-tape law

Factories prepare the supplies independently of the data input. Given
the complete physical fault draw, sample their finite private records
and then run the register. Summing out these unobserved tapes recovers
the original law on the physical draws for every event. This is the
only law to which the local-stochastic assumption will be applied.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceDelivery

namespace Draw

variable {Ω A : Type}

abbrev Joint (S : Ω → Draw A) := Σ ω, (S ω).Tape

noncomputable def law (S : Ω → Draw A) (μ : Ω → ℝ) (t : Joint S) : ℝ :=
  μ t.1 * (S t.1).weight t.2

theorem positive (S : Ω → Draw A) {μ : Ω → ℝ}
    (t : Joint S) (h : 0 < law S μ t) : 0 < (S t.1).weight t.2 := by
  refine lt_of_le_of_ne ((S _).nonneg _) ?_
  intro e
  exact h.ne (by rw [law, ← e, mul_zero])

variable [Fintype Ω]

theorem dist (S : Ω → Draw A) {μ : Ω → ℝ} (hμ : IsProbDist μ) : IsProbDist (law S μ) := by
  refine ⟨fun t => mul_nonneg (hμ.nonneg _) ((S _).nonneg _), ?_⟩
  rw [Fintype.sum_sigma]
  simp only [law, ← Finset.mul_sum, total, mul_one, hμ.sum_eq_one]

open scoped Classical in
theorem marginal (S : Ω → Draw A) (μ : Ω → ℝ) (E : Ω → Prop) :
    ∑ t : Joint S with E t.1, law S μ t = ∑ ω with E ω, μ ω := by
  rw [sum_filter, Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [law, h, ← Finset.mul_sum, total]

end Draw

variable {Ω Loc : Type} [DecidableEq Loc] {path : Ω → Finset Loc}
  {K m r : ℕ} {p N₀ : ℝ}
variable {k s n : ℕ} {Y : Type}

structure Facility (path : Ω → Finset Loc) (N₀ : ℝ) (K r : ℕ) where
  port : Port path (K + 1)
  plant : Plant path N₀ K r
  separated : plant.Separated

namespace Facility

variable (f : Facility path N₀ K r)

def Bad (ω : Ω) : Prop := f.port.Bad ω ∨ f.plant.Bad ω

noncomputable def region : Finset Loc := f.port.region ∪ f.plant.region

theorem witnessed (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed path (fun _ => p) f.region f.Bad
      (cost p (K + 2) + factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r) :=
  Witnessed.or (fun _ => hp) (f.port.witnessed (d := K + 2) (by omega) hp small)
    (f.plant.witnessed f.separated hp small hr)

theorem good {ω : Ω} (ok : ¬ f.Bad ω) :
    (f.plant.sample ω).Ensures (fun q => ((hardware f.port ω).site q).Good) := by
  obtain ⟨hd, hp⟩ := not_or.mp ok
  simp only [Port.Bad, not_or] at hd
  refine (f.plant.delivers hp).mono fun q h => ⟨hd.1, hd.2.1, hd.2.2, ?_⟩
  have live : q.ket ≠ 0 := fun he => zero_ne_one ((mass_eq_zero_iff _).mpr he |>.symm.trans q.unit)
  intro dst
  change ∃ c : ℂ, Target.supply q.ket dst = c • _
  cases dst with
  | t =>
    obtain ⟨a, ha⟩ := h
    refine ⟨(Real.sqrt (mass q.ket) : ℂ)⁻¹ * a, ?_⟩
    rw [Target.supply, normalized, ite_eq_right live, mul_smul, ← ha]
  | zero | y | plus => exact ⟨1, (one_smul ..).symm⟩

end Facility

abbrev Grid (path : Ω → Finset Loc) (N₀ : ℝ) (K r k s : ℕ) :=
  Fin k → Fin s → Facility path N₀ K r

namespace Grid

variable (D : Grid path N₀ K r k s)

noncomputable def supplies (ω : Ω) : Draw (Fin k → Fin s → Patch (K + 1)) :=
  Draw.all fun i => Draw.all fun j => (D i j).plant.sample ω

noncomputable def schedule : Schedule (Draw.Joint (supplies D)) (K + 1) k s :=
  fun i j t => (hardware (D i j).port t.1).site ((supplies D t.1).value t.2 i j)

def Bad (ω : Ω) : Prop := ∃ i j, (D i j).Bad ω

theorem good {μ : Ω → ℝ}
    (t : Draw.Joint (supplies D)) (pos : 0 < Draw.law (supplies D) μ t)
    (ok : ¬ Bad D t.1) : ∀ i j, (schedule D i j t).Good := by
  have h : (supplies D t.1).Ensures (fun v => ∀ i j,
      ((hardware (D i j).port t.1).site (v i j)).Good) := by
    refine Draw.ensures_all (P := fun i (row : Fin s → Patch (K + 1)) => ∀ j,
      ((hardware (D i j).port t.1).site (row j)).Good) fun i => ?_
    exact Draw.ensures_all (P := fun j q => ((hardware (D i j).port t.1).site q).Good)
      fun j => (D i j).good (fun he => ok ⟨i, j, he⟩)
  exact h t.2 (Draw.positive _ t pos)

end Grid

end LatticeSurgery.Seam.Parallel.Register.Factory
