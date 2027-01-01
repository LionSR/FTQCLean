/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Ledger

/-!
# A fixed instruction port on the shared physical ledger

Every controller and waiting port uses the same physical circuit.
Pull back all relevant frame origins in advance. The bound holds
for any of the gate, merge, memory and destructive-read choices.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (Stamp DeviceDraw instruction)
open Sweep.Latency.Concurrent.Live (q rate small)

namespace Ledger

noncomputable instance portEq (m : ℕ) : DecidableEq (PortEvent m) := Classical.decEq _
noncomputable instance leafEq (K : ℕ) : DecidableEq (LeafEvent K) := Classical.decEq _

namespace Port

noncomputable local instance eqInstruction (m : ℕ) : DecidableEq (Layout.Instruction m) :=
  Classical.decEq _

variable {Ω R : Type} {K : ℕ}

noncomputable def table (m : ℕ) := Sweep.Latency.Concurrent.Syndrome.LayoutTable.instruction m

variable (path : Ω → Finset (DeviceSpace (K + 1) R))
    (marks : Ω → DeviceSpace (K + 1) R → Stamp) (mf : Ω → Faults (K + 1) (K + 1))

noncomputable def original := (table (K + 1)).path (firstPath path)

noncomputable def labels : Memory.Extraction.Labels Ω (Layout.Instruction (K + 1)) (K + 1) where
  pauli ω := (table (K + 1)).expand fun e => marks ω (.inl e)
  merge ω _ := mf ω

noncomputable def seed (ω : Ω) : DeviceDraw (K + 1) :=
  (labels marks mf).seed (original path) ω

variable [DecidableEq R]

noncomputable def terminals (ω : Ω) :=
  packets (path ω) (fun t => marks ω (.inr t))

noncomputable def compare (i : R) (x y : Origin R) (ω : Ω) :=
  adjusted (seed path marks mf ω) (terminals path marks ω i)
    (residualAt (terminals path marks ω) x) (residualAt (terminals path marks ω) y)

noncomputable def relation (K : ℕ) (i : R) (x y : Origin R) :=
  (base (instruction (K + 1)) (table (K + 1))).beside
    (connections (.refl _) i x y)

theorem fits (i : R) (x y : Origin R) (ω : Ω) :
    Fits (.refl _) ((relation K i x y).reached path ω) (compare path marks mf i x y ω) := by
  have h : Covers (.refl _) ((relation K i x y).reached path ω)
      (residualAt (terminals path marks ω) x) (residualAt (terminals path marks ω) y)
      (terminals path marks ω i).arrive := by
    apply covered _ i x y (path ω) (fun t => marks ω (.inr t))
    intro l hl v hv
    exact Contact.sees (relation K i x y) path hl hv
  refine Fits.adjust ?_ h
  let L := labels marks mf
  let A := instruction (K + 1)
  have he := L.hardware_eq (original path) A (.refl _) (Memory.Extraction.Plan.Part.refl _) ω
  change Fits _ _ (DeviceDraw.device (((labels marks mf).seed (original path) ω).part (.refl _)))
  rw [← he]
  exact port_fits (L.wired (original path) A (.refl _)) (.refl _)
    rfl rfl rfl rfl (base_sub A (table (K + 1)) (connections (.refl _) i x y) path L.pauli ω)

theorem one [Fintype R] {ρ : DeviceSpace (K + 1) R → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)
    (i : R) (x y : Origin R) :
    Witnessed path ρ univ (fun ω => (compare path marks mf i x y ω).Bad) (cost q (K + 2)) := by
  have hq : 0 ≤ q := by unfold q; positivity
  let a := fitted (.refl _) ((relation K i x y).reached path) (compare path marks mf i x y)
    (fits path marks mf i x y)
  refine (relation K i x y).transfer path hρ hq (by unfold q; norm_num) ?_
    (fun _ => subset_rfl) (a.witnessed (d := K + 2) (by omega) hq (below (by norm_num) hq small).1)
  intro l
  rw [pulse_count]
  exact hp l

end Port

end Ledger

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
