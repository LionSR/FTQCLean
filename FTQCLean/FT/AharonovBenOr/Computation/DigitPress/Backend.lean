/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Compilation
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Family

/-!
# A single calibration before all effective source alphabets
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

theorem backend [Nonempty S] [Nonempty Q] {h : Definition20 (Target.alphabet W) W S q ℓ}
    {Z : Installation W S H} (hz : Z.Ready h) (hf : W.letters.Finite)
    (hp : FinitePrecision.PolySet W.letters)
    {Y : Alphabet T} (hw : Y.UniversalFamily) :
    let _ := @Nontrivial.to_nonempty T hw.dimension
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
      (D : Transit.Backend Z g Y), 0 < D.threshold ∧ Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → Compiles D a V := by
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T hw.dimension
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  obtain ⟨D⟩ := Transit.backend Z h g inferInstance hw.complete
  exact ⟨g, a, canonical D, (canonical D).positive, vacant D,
    fun _ _ hv => compilation hz hf hp (vacant D) a hv⟩

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
