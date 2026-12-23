/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Selection
import FTQCLean.FT.AharonovBenOr.Computation.Input.Experiments

/-!
# The charged repeated-input machine at its counted level
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)
    [Nonempty A] [Nonempty B] (u : Net (alphabet W).clocked J A B) (ht : u.Timed)

def external (ε : ℝ) : LoadedRun W S A B :=
  let _ := h.sites
  (h.radiusLibrary D hf hq).issue Nat.one_pos
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem external_level (ε : ℝ) :
    (h.external D hf hq u ht ε).level = depth 1 (volume u) (precision ε) := by
  change depth 1 (volume (canonical u)) (precision ε) = _
  rw [canonical_volume]

theorem external_spec (hd : D.Acts h.code W.blank) (hε : 0 < ε) :
    let Y := h.radiusLibrary D hf hq
    (h.external D hf hq u ht ε).Simulates u (Y.budget 0 0)
      (InputCompiler.copies W S 0 0) Y.rate ε := by
  let _ := h.sites
  intro Y
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hv := h.radius_verified D hf hq hd
  exact ⟨Y.issue_costed Nat.one_pos _ hn ht' hε (price_own u ε),
    (Y.issued_output Nat.one_pos _ hn ht' h hv (margin_radius hq h.positive) hε).canonical⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
