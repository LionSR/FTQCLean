/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.IssuedSimulation

/-!
# A direct stochastic and local coherent compiler from Definition 20

Source vertices are renumbered by occurrence. The circuit has empty
external input and uses the supplied blank procedure. All quantum
readout gates, idle gates and discards are in its physical clock.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite)
    (hk : 0 < k) (hq : 2 * k ≤ q)

open Entrance

variable [Nonempty B] (u : Net (alphabet W).clocked J start B) (ht : u.Timed)

def protect (ε : ℝ) : Execution W S B :=
  let _ := h.sites
  (h.native hf hq).issue hk (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem protect_level (ε : ℝ) :
    (h.protect hf hk hq u ht ε).level = depth k (Release.volume u) (precision ε) := by
  change depth k (Release.volume (canonical u)) (precision ε) = _
  rw [Release.volume, canonical_length]
  rfl

theorem protect_spec (hε : 0 < ε) :
    (h.protect hf hk hq u ht ε).Simulates u (h.native hf hq).budget (h.native hf hq).rate ε := by
  let _ := h.sites
  exact ((h.native hf hq).issue_simulates h (h.native_compatible hf hq) hk (by omega)
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) hε).canonical

/-- A single strictly positive noise bound and a single budget for the
supplied procedures, uniform in the source circuit, error target, report
alphabet, joint fault law and location-dependent local replacements. -/
theorem native_threshold :
    let D := h.native hf hq
    0 < D.rate ∧ D.rate ≤ 1 ∧
      ∀ (J : Type) (B : Ports) [Nonempty B] (u : Net (alphabet W).clocked J start B)
        (ht : u.Timed) (ε : ℝ), 0 < ε →
        (h.protect hf hk hq u ht ε).Simulates u D.budget D.rate ε :=
  ⟨(h.native hf hq).rate_pos, (h.native hf hq).rate_le,
    fun _ _ _ u ht _ => h.protect_spec hf hk hq u ht⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
