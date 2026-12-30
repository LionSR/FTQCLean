/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Envelope
import FTQCLean.FT.Readout.TripartiteLatin.Certificate

/-!
# A finite instance near one trillion logical qubits

A single panel with classes of sizes 534, 534 and 357 leaves
a gap of at most 176 gates to the optimum over all lengths.
-/

open Symp.Checks.TripartiteLatin StabCode.Work

namespace TripartiteLatinTests

theorem panel : Design 998228118565 999114 7661118 :=
  Sharp.design (v := 89) (by decide)

example : StabCode.Work 998231115908 998228118565 3 2994695014156 :=
  panel.work

example : PauliReadout.Direct 998231115908 998228118565 2997343 2994695014156 2997343 :=
  .of_tripartite panel (by decide) (by decide)

example : 7660942 ≤ premium 998228118565 ∧ premium 998228118565 ≤ 7661118 := by
  have h : 7661118 ≤ premium 998228118565 + 176 := Sharp.gap (v := 89) (by decide)
  exact ⟨by omega, panel.fits.premium_le⟩

end TripartiteLatinTests
