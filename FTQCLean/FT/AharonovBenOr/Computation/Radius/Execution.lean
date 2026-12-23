/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Machine
import FTQCLean.FT.AharonovBenOr.Computation.Run.IssuedSimulation

/-!
# From the supplied gates to a fixed physical circuit at the counted depth
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

open PhysicalClock Entrance

variable (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)
    [Nonempty B] (u : Net (alphabet W).clocked J start B) (ht : u.Timed)

def radiusRun (ε : ℝ) : Execution W S B :=
  let _ := h.sites
  (h.machine hf hq).issue Nat.one_pos
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem radiusRun_level (ε : ℝ) :
    (h.radiusRun hf hq u ht ε).level = depth 1 (Release.volume u) (precision ε) := by
  change depth 1 (Release.volume (canonical u)) (precision ε) = _
  rw [Release.volume, canonical_length]
  rfl

theorem radiusRun_spec {ε : ℝ} (hε : 0 < ε) :
    let D := h.machine hf hq
    (h.radiusRun hf hq u ht ε).Simulates u D.budget D.rate ε := by
  let _ := h.sites
  exact ((h.machine hf hq).issue_simulates h (h.machine_fits hf hq) Nat.one_pos
    (margin_radius hq h.positive) (canonical u) (canonical_numbered u)
    ((canonical_timed u).mpr ht) hε).canonical

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
