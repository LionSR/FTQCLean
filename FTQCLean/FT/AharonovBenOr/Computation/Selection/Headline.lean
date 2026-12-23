/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Accuracy

/-!
# A threshold for a bank followed by arbitrary native processing
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector Target

/-- The comparison has an input-dependent permutation between
two fixed programs. The physical circuit contains no such
input-dependent wiring. Its raw input is a list of repetitions.
No equation for a transversal control is required. -/
theorem selected_threshold (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {T : SetUp Q} (hw : T.Valid) :
    ∃ Z : Installation W S (alphabet T), 0 < Z.device.threshold ∧
      ∀ (A B : Ports) [Nonempty A] [Nonempty B] (J : Type) [Fintype J]
        (u : Net (alphabet W).clocked J start (grid Q A))
        (p : Net (alphabet W).clocked J (grid Q A) B),
        (u.thenDo p).events.Nodup → (u.thenDo p).Timed → ∀ ε : ℝ, 0 < ε →
          let r := PhysicalClock.depth 1 (Fintype.card (J ⊕ B)) (precision ε)
          ∃ z : Panel (alphabet T) A B, Z.Cost r u p z ∧
            ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
              z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := installation h hf hq hw
  exact ⟨Z, Z.device.positive, fun _ _ _ _ _ _ u p hn ht _ he => hz.at_depth u p hn ht he⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
