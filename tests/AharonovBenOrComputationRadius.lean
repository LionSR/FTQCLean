/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Threshold
import FTQCLean.FT.AharonovBenOr.Computation.Code.LargerSpread

/-!
# A single location can damage two sites without breaking the recursive vote
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q}

-- Two damaged sites and one charged location are different bounds.
example (h : Definition20 (alphabet W) W S 6 2) (hf : W.letters.Finite) :
    let D := h.machine hf (by decide)
    D.book.LocalRule (cut h.code 2) 1 ∧ Consistent D.reader h.code 1 2 :=
  ⟨(h.machine_fits hf (by decide)).localRule, (h.machine_fits hf (by decide)).readerRule⟩

example (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q) [Nonempty B] (u : Net (alphabet W).clocked J start B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let D := h.machine hf hq
    let z := h.radiusRun hf hq u ht ε
    z.level = depth 1 (Release.volume u) (precision ε) ∧ z.Simulates u D.budget D.rate ε :=
  ⟨h.radiusRun_level hf hq u ht ε, h.radiusRun_spec hf hq u ht hε⟩

-- The stronger insertion test still accepts the old boundary case.
example (q : ℕ) : (1 + 1) * 1 ≤ q ↔ 2 ≤ q := Iff.rfl

-- The parameter range left open by the larger-spread argument is nonempty.
example : 2 * 1 * 2 ≤ (5 : ℕ) ∧ ¬ (2 + 1) * 2 ≤ (5 : ℕ) := by decide

#check Definition20.theorem12_13_radius

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
