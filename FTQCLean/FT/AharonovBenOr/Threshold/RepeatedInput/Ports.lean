/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Gate
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# External qudit repetition and addressed digit selection

Each input wire carries the original letter, copied once for
each combination of source digit, recursion address and hardware
digit. The plan depends only on these addresses.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

def original (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, x => x
  | r + 1, _, x => (original S r x).1

theorem repeat_original (S : Ports) (r : ℕ) (x : Wire A Q) (i : region S r A) :
    repetition S r x i = x (original S r i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (duplicate (S := S) x) i

def copies (S E F : Ports) (r : ℕ) (x : Wire A T) :
    Wire (grid (region S r (grid A E)) F) T :=
  duplicate (repetition S r (duplicate (S := E) x))

theorem copies_apply (S E F : Ports) (r : ℕ) (x : Wire A T) (i : grid (region S r (grid A E)) F) :
    copies S E F r x i = x (original S r i.1).1 :=
  repeat_original S r (duplicate (S := E) x) i.1

def selection (S : Ports) (r : ℕ) (A : Ports)
    (a : Adapter T (words E Q)) (g : Adapter Q (words F T)) :
    InputMap.Plan T (grid (region S r (grid A E)) F) :=
  some fun i x => g.embed (a.embed x (original S r i.1).2) i.2

theorem selected (S : Ports) (r : ℕ) (a : Adapter T (words E Q))
    (g : Adapter Q (words F T)) (x : Wire A T) :
    InputMap.value (selection S r A a g) (copies S E F r x) =
      g.load (repetition S r (a.load x)) := by
  funext i
  change g.embed (a.embed (copies S E F r x i) (original S r i.1).2) i.2 =
    g.embed (repetition S r (a.load x) i.1) i.2
  rw [copies_apply, repeat_original]
  rfl

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
