/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Shift
import FTQCLean.FT.Surface.Initialization.Ledger

/-!
# Fault-only residuals with no overflow event

The minimum witness is chosen using the noise history alone,
before private outcomes. Gauge invariance then transfers its
signal to every compatible report. This is what permits joint
physical accounting across adaptive branches.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

open FrameDem SurfaceComputation.Window

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)

theorem state_zero : A.state known (A.gauge known 0) = 0 := by
  cases known <;> simp [Checks.state, Checks.gauge, Checks.lineAt, A.onto]

variable [DecidableEq P] [DecidableEq Q]

theorem representative (g : Checks.Site P Q → F2) :
    let D := Detector.dem A.H known (Fintype.card P)
    ∃ x, (EndLayer.shadow P Q A.count).Covered D.adjGraph (F2.support g) univ (F2.support x) ∧
      ∀ {r : Checks.Reports P Q} {u : Word Q}, Detector.Matches A.H known g u r →
        A.state known (output A known r + final g + A.gauge known u) = A.state known x := by
  intro D
  let q : Checks.Reports P Q := fun i => FrameDem.record A.H g i.castSucc
  have fit : Detector.Matches A.H known g 0 q := ⟨fun _ => rfl, fun _ => (add_zero _).symm⟩
  obtain ⟨f, opt, eq⟩ := optimal A known q
  rw [Detector.on_record _ _ fit] at opt
  obtain ⟨dec, good, he⟩ := opt.realize
  obtain ⟨x, hx, c⟩ := (EndLayer.shadow P Q A.count).divideWith D
    (A.signal known) (A.state known) dec good.isClusterHalving (A.realize known) g
  have rep : A.state known x = A.signal known (g + f) := by rwa [← he]
  have z : D.H *ᵥ (g + f) = 0 := by rw [Matrix.mulVec_add, opt.1, F2.vec_add_self]
  have h := A.correct_of known fit z rep
  rw [map_add, state_zero, add_zero, map_add] at h
  refine ⟨x, c, ?_⟩
  intro r u ok
  rw [add_right_comm, map_add, gauge_shift A known r q ok.1 ok.2, eq]
  exact h

noncomputable def residual (g : Checks.Site P Q → F2) : Word P :=
  (representative A known g).choose

theorem agrees {g : Checks.Site P Q → F2} {u : Word Q} {r : Checks.Reports P Q}
    (h : Detector.Matches A.H known g u r) :
    A.state known (output A known r + final g + A.gauge known u) =
      A.state known (residual A known g) :=
  (representative A known g).choose_spec.2 h

theorem charge {Ω : Type} (g : Ω → Checks.Site P Q → F2) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (U : Finset P) :
    Witnessed (fun ω => F2.support (g ω)) (fun _ => loss p) univ
      (fun ω => U ⊆ F2.support (residual A known (g ω))) (p ^ U.card) := by
  have w := (EndLayer.shadow P Q A.count).witnessed
    (Detector.dem A.H known _).adjGraph (Detector.degree _ _ A.row A.col)
    hp hu (fun ω => F2.support (g ω)) univ U
  refine w.mono Subset.rfl (fun ω h => ?_) le_rfl
  obtain ⟨W, s, d, c⟩ := (representative A known (g ω)).choose_spec.1
  exact ⟨W, s, d, h.trans c⟩

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
