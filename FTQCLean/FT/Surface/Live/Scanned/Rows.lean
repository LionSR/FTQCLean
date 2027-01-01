/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Cover

/-!
# One physical spread bound for all ports and both input origins

Each comparison is charged before the locations, controller path and
private tape are sampled. This includes every factory port, every
supply wait and every orientation of the two input residuals.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

attribute [local instance] Relay.Ledger.Port.eqInstruction

noncomputable instance allFinite (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype (All K A B) := by
  letI : Fintype (Event K) := inferInstance
  letI : Fintype (Old K A B) := inferInstance
  unfold All
  infer_instance

open Sweep.Latency.Concurrent.Live (rate)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (path : Ω → Finset (All K A B)) (L : Marks Ω K A B) (h : Admitted path)
    {ρ : All K A B → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)

include h hρ hp

theorem scenario_bound (c : Relay.Ledger.Choice K A B) :
    Witnessed path ρ univ (fun ω => (scenario (reduced path) (labels path L) c ω).Bad)
      (cost q (K + 2)) := by
  have hq : 0 ≤ q := by unfold q; positivity
  let D := labels path L
  let S := portPath (reduced path) c.1
  let M := portMarks D c.1
  let f := fun ω => D.merge ω c.1
  let a := Bell.fitted (.refl _) ((routes c).reached S)
    (Port.compare S M f (atPort c) c.2.1 c.2.2)
    (Relay.Ledger.Port.fits S M f (atPort c) c.2.1 c.2.2)
  have w := a.witnessed (d := K + 2) (by omega) hq (below (by norm_num) hq small).1
  refine (tight c).transfer path hρ hq (by unfold q; norm_num) ?_ (covered path h c)
    (w.mono (subset_univ _) ?_ le_rfl)
  · intro l
    rw [Bell.pulse_count]
    exact hp l
  · intro ω hw
    change (Port.compare (portPath (reduced path) c.1) (portMarks D c.1) f
      (atPort c) c.2.1 c.2.2 ω).Bad
    simp only [Port.compare, terminal_eq]
    exact hw

theorem rows_bound :
    Witnessed path ρ univ (BadRows (reduced path) (labels path L))
      (Fintype.card (Relay.Ledger.Choice K A B) * cost q (K + 2)) := by
  have w := Witnessed.biUnion hρ univ (fun c _ => scenario_bound path L h hρ hp c)
  rw [sum_const, card_univ, nsmul_eq_mul] at w
  exact w.mono (subset_univ _) (fun _ ⟨c, hc⟩ => ⟨c, mem_univ _, hc⟩) le_rfl

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
