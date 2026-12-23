/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Backend
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Family

/-!
# Running the supplied computation code with a different alphabet and dimension
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open CircuitCode Target

variable {W : SetUp Q}

/-- Install the finite recursive code once. The classical programs for
each source compute the entire physical circuit, its repeated raw data
and the decoded output, including both register conversions. -/
theorem Definition20.theorem14_selected_hardware_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧ DigitPress.Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → DigitPress.Compiles D a V := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  obtain ⟨Z, hz⟩ :=
    Launch.installed h hf hq (alphabet W).clocked (clocked_complete h.universal)
  exact ⟨Z, hz, fun _ _ hw => DigitPress.backend hz hf hp hw⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
