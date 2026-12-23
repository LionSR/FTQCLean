/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Native
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Family

/-!
# Three polynomial-time programs for the supplied code and hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target CircuitCode

variable {W : SetUp Q}

/-- A single calibration, before the source family is chosen. Each finite
source of polynomial-time channels has a circuit printer and two classical
programs with a common polynomial time bound. Their physical guarantee
applies to any realization of the printed table. -/
theorem Definition20.theorem14_selected_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    (H : Alphabet Q) (hw : H.UniversalFamily) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ (G : Alphabet Q) [Finite G.Symbol], PolySource G → Press.Compiles Z G := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := Launch.installed h hf hq H hw.complete
  exact ⟨Z, hz, Z.device.positive, fun _ _ hg => Press.compilation hz hf hp hg⟩

/-- The native machine on the supplied clocked gate family itself. -/
theorem Definition20.theorem12_13_selected_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
      0 < Z.device.threshold ∧ Press.Compiles Z (alphabet W).clocked := by
  let _ := h.sites
  let _ := clockedFinite hf
  obtain ⟨Z, hz⟩ := Launch.installed h hf hq _ (clocked_complete h.universal)
  exact ⟨Z, hz, Z.device.positive,
    Press.compilation hz hf hp (Press.poly_clocked h.universal hp)⟩

/-- The source and hardware may both be Definition 19 families different
from the one used by the code. Their local dimension is shared. -/
theorem Definition20.theorem14_selected_effective
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    {T : SetUp Q} (hw : T.Valid) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet T), Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ L : SetUp Q, L.Valid → L.letters.Finite → FinitePrecision.PolySet L.letters →
        Press.Compiles Z (Target.source L) := by
  let _ := h.sites
  obtain ⟨Z, hz, hn, hall⟩ :=
    h.theorem14_selected_executable hf hq hp _ (Alphabet.universal_target hw)
  refine ⟨Z, hz, hn, fun L hl ht he => ?_⟩
  let _ := source_finite ht
  exact hall _ (source_poly hl he)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
