/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Machine
import FTQCLean.FT.Surface.Window.Decoder.Cost
import FTQCLean.FT.Surface.Initialization.Ledger

/-!
# Fault-only output representative for a sliding preparation

On a sparse draw, the fit has a minimum-weight extension and the
usual disjoint component cover. The comparison variable also has
a cover on dense draws. Its value on those draws has no claimed
relation to the output. Those draws are billed as failures.
Physical feedback never receives the comparison variable.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)

variable [DecidableEq P] [DecidableEq Q]
variable (b : ℕ)

def overflow (g : Site P Q → F2) := Dense (Detector.dem A.H known _) b g

theorem represent (g : Site P Q → F2) :
    let D := Detector.dem A.H known (Fintype.card P)
    let u := (Detector.band A.H known _).decode b (D.H *ᵥ g)
    ∃ x, (EndLayer.shadow P Q A.count).Covered D.adjGraph (F2.support g) univ (F2.support x) ∧
      (¬ A.overflow known b g → A.state known x = A.signal known (g + u)) := by
  intro D u
  by_cases bad : A.overflow known b g
  · exact ⟨0, ⟨∅, by simp, by simp, by simp [subset_iff]⟩, fun h => (h bad).elim⟩
  have h : Optimal D (D.H *ᵥ g) u := (Detector.band A.H known _).optimal bad
  obtain ⟨dec, good, he⟩ := h.realize
  obtain ⟨x, hx, c⟩ := (EndLayer.shadow P Q A.count).divideWith D
    (A.signal known) (A.state known) dec good.isClusterHalving (A.realize known) g
  exact ⟨x, c, fun _ => by rwa [← he]⟩

noncomputable def proxy (g : Site P Q → F2) := (A.represent known b g).choose

theorem proxy_bound {Ω : Type} (g : Ω → Site P Q → F2) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (U : Finset P) :
    Witnessed (fun ω => F2.support (g ω)) (fun _ => loss r) univ
      (fun ω => U ⊆ F2.support (A.proxy known b (g ω))) (r ^ U.card) := by
  have w := (EndLayer.shadow P Q A.count).witnessed
    (Detector.dem A.H known _).adjGraph (Detector.degree _ _ A.row A.col)
    hr hu (fun ω => F2.support (g ω)) univ U
  refine w.mono Subset.rfl (fun ω h => ?_) le_rfl
  obtain ⟨W, s, d, c⟩ := (A.represent known b (g ω)).choose_spec.1
  exact ⟨W, s, d, h.trans c⟩

theorem agrees {g : Site P Q → F2} {u : Q → F2} {r : Reports P Q}
    (good : ¬ A.overflow known b g) (h : Detector.Matches A.H known g u r) :
    A.state known (A.buffered known b r + final g + A.gauge known u) =
      A.state known (A.proxy known b g) := by
  let D := Detector.band A.H known (Fintype.card P)
  rw [buffered_eq, Detector.on_record _ _ h]
  refine A.correct_of known (f := D.decode b ((Detector.dem A.H known _).H *ᵥ g)) h ?_
    ((A.represent known b g).choose_spec.2 good)
  rw [Matrix.mulVec_add, (D.optimal (f := g) (b := b) good).1, F2.vec_add_self]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
