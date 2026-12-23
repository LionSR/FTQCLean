/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Experiments

/-!
# Direct protected computation with a separately verified logical input shift
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hk : 0 < k) (hq : 2 * k ≤ q)
    [Nonempty A] [Nonempty B] (u : Net (alphabet W).clocked J A B) (ht : u.Timed)

def encodeRun (ε : ℝ) : LoadedRun W S A B :=
  let _ := h.sites
  (h.library D hf hq).issue hk (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem encodeRun_level (ε : ℝ) :
    (h.encodeRun D hf hk hq u ht ε).level = depth k (volume u) (precision ε) := by
  change depth k (volume (canonical u)) (precision ε) = _
  rw [canonical_volume]

theorem encodeRun_spec (hd : D.Acts h.code W.blank) (hε : 0 < ε) :
    let Y := h.library D hf hq
    (h.encodeRun D hf hk hq u ht ε).Simulates u (Y.budget 0 0)
      (InputCompiler.copies W S 0 0) Y.rate ε := by
  let _ := h.sites
  intro Y
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hv := h.library_verified D hf hq hd
  exact ⟨Y.issue_costed hk _ hn ht' hε (price_own u ε),
    (Y.issued_output hk _ hn ht' h hv (by omega) hε).canonical⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
