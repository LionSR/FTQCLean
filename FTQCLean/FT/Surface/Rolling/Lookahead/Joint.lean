/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Law

/-!
# One independent field on all physical addresses

Bind preparation and readout to a single Bernoulli support on
their disjoint union. The nested averages used to derive the
lower bound are exactly this unconditional law. Each reserved
two-qubit occurrence remains a single Bernoulli variable.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : ℝ)

theorem factor (S : Finset I) (L : Finset J) :
    weight p (S.disjSum L) = weight p S * weight p L := by
  have e : (S.disjSum L)ᶜ = Sᶜ.disjSum Lᶜ := by ext (i|j) <;> simp
  simp only [weight, faultWeight, e, prod_const, card_disjSum, pow_add]
  ring

theorem double (f : Finset I → Finset J → F2 → ℝ) :
    mix p (fun T : Finset (I ⊕ J) => f T.toLeft T.toRight) =
      mix p (fun S => mix p (f S)) := by
  funext a
  unfold mix
  rw [← (Finset.sumEquiv (α := I) (β := J)).toEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun L _ => ?_
  change weight p (S.disjSum L) * f (S.disjSum L).toLeft (S.disjSum L).toRight a = _
  rw [factor, toLeft_disjSum, toRight_disjSum, mul_assoc]

abbrev Scene (m : ℕ) := Row.Site m ⊕ SurfaceQubit m

variable {m : ℕ} (b : ℕ) (T : Finset (Scene m))

noncomputable def noisy := Row.draw T.toLeft b (Row.stages m b)

def mask : PatchWord m := F2.indicator T.toRight

noncomputable def buffered := Row.output T.toLeft (mask T) b (Row.stages m b)

theorem one_draw (m : ℕ) : mix p (buffered (m := m) b) = Row.law m b p :=
  double p (fun S L => Row.output S (F2.indicator L) b (Row.stages m b))

theorem occupied (e : Row.Site m) :
    (noisy b T ((square m).table.place e).1 ((square m).table.place e).2).1 ≠ 0 ↔
      Sum.inl e ∈ T :=
  (Wiring.exact_support (square m) (Row.plan m b (Row.stages m b)) T.toLeft e).trans mem_toLeft

theorem at_read (q : SurfaceQubit m) : mask T q = 1 ↔ Sum.inr q ∈ T := by
  simp [mask, F2.indicator]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint
