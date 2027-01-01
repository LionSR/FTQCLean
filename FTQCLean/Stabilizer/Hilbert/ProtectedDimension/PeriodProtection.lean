/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.PeriodLift
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorProfile

/-!
# The input dimension bounds protection of coherent error balls

At every positive test weight, no coherent error ball of a stabilizer
code can protect more qubits than the original code encodes. This holds
even beyond the correction radius. Below the shifted distance threshold
the bound is attained, without a locality or nondegeneracy assumption.
-/

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {e q K : ℕ}

/-- The seed can be larger without protecting any additional pairs
below the original distance. -/
theorem DistGE.errorSeed_distanceQubits (hd : S.DistGE (2 * e + q + 1)) (hq : 0 < q) :
    (S.errorSeed {P | P.weight ≤ e}).distanceQubits (2 * e + q) = S.numLogical :=
  le_antisymm (S.errorSeed_distanceQubits_le (Nat.le_add_right _ _))
    ((distanceQubits_eq_iff.2 hd).ge.trans (S.distanceQubits_le_errorSeed e hq))

variable [DecidableEq ι]

/-- **Input dimension bound**, for all radii and all stabilizers. -/
theorem protects_errorSpace_le (hq : 0 < q) (h : (S.errorSpace e).Protects q K) :
    K ≤ 2 ^ S.numLogical :=
  ((protects_errorSpace_iff_seed hq).1 h).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (S.errorSeed_distanceQubits_le (Nat.le_add_right _ _)))

/-- **Exact coherent error-ball profile below distance.** -/
theorem DistGE.protects_errorSpace_iff (hd : S.DistGE (2 * e + q + 1)) (hq : 0 < q) :
    (S.errorSpace e).Protects q K ↔ K ≤ 2 ^ S.numLogical := by
  rw [protects_errorSpace_iff_seed hq, hd.errorSeed_distanceQubits hq]

end StabCode
