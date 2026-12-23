/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.OpenMachine
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.BlockResponse

/-!
# Printed operations remain the same through packing and the two schedules
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d) (P : Book K S m)
    (Z : Implementation (g.gates K) W t)

theorem open_body (c : ℕ) (u : Net G J A B) (k : ℕ) :
    let r := rounds c k u.events.length
    Spells (g.expand (P.compile r (translated a R c u k)))
      (hardwareOrder X S Y r A) (hardwareOrder X S Y r B)
      (digitFile g K (openBody a R P c (query u k))) := by
  intro r
  have he := internal_file P (enter_file a R c u k) r
  have hx : openBody a R P c (query u k) =
      (growFile P)^[r] (enter a R c (query u k)) := by
    change (growFile P)^[rounds c k (count (encode u))] (enter a R c (query u k)) = _
    rw [count_encode]
  rw [hx]
  exact digit_file g he

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
