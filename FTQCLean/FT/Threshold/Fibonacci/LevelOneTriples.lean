/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.LevelOneCodes

/-!
# Three faults of the preparation at level one

The number of the assignments of three faults of the preparation at level one after which the pair
is accepted and both blocks have an error on a given qubit. Each count runs over the `67660`
assignments of nonzero contributions to three locations.

## Main statements

* `FibonacciScheme.count_bothEv_three`: the counts.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV C; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open WeightedCover

namespace FibonacciScheme

set_option maxHeartbeats 0 in
-- thirty-two evaluations of a count over `67660` assignments in the kernel
theorem count_bothEv_three (m : Bool) (k l : Fin 4) :
    faultCount (bothEv m k l) (srcTable m) 3 0 ≤ bif m then 356 else 274 := by
  cases m <;> fin_cases k <;> fin_cases l <;> decide +kernel

end FibonacciScheme
