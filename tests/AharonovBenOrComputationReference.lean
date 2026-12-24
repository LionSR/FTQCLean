/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.ReferenceSystem

/-!
# Reference systems and the cut before measured readout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Seam

variable {c : Code Q S} {v : Script H S S} {u : Net K J A B}
    [DecidableEq I] {x : Rows G I (region S r A) (region S r B)} {μ ε : ℝ}

-- Keeping only the exceptional probability would lose a factor of two
-- for the unhalved convention, already for two perfectly distinct outputs.
example (p : ℝ) (hp : 0 ≤ p) :
    Entrance.variation (fun b : Bool => if b then p else 1 - p)
      (fun b => if b then 0 else 1) = 2 * p := by
  simp only [Entrance.variation, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    sub_zero, sub_right_comm (1 : ℝ) p, sub_self, zero_sub, abs_neg, abs_of_nonneg hp, two_mul]

-- The reference operator need neither be positive nor factor as a tensor.
example (h : EncodedMap x c v u μ ε) (d : Hardware G I) (hd : d.Close μ)
    (L : Type) [Fintype L] [DecidableEq L]
    (M : Matrix (Wire A Q × L) (Wire A Q × L) ℂ) :
    rectangularTraceNorm (tensorMapIdLM
      (through (repeatedEncode c r A) (repeatedRead c v r B)
        (x.net.run (fun _ => true) d) - u.ideal.map) M) ≤
        ε * rectangularTraceNorm M :=
  h.coherent d hd L M

example (h : EncodedMap x c v u μ ε) {Ω : Type} [Fintype Ω]
    (p : FaultRecordLaw x.net.Live Ω) (hp : ∀ i, p.rates i ≤ μ)
    (d : ∀ F, Ω → x.Strategy F) :
    Diamond (averageMap (repeatedEncode c r A) (repeatedRead c v r B) x p d - u.ideal.map) ε :=
  h.joint Ω p hp d

example {y : Rows G I (region S r A) (region S r B)}
    (h : Initial x y) : x.net.ticks ≤ y.net.ticks ∧ x.net.space ≤ y.net.space :=
  h.bound.2

#check Seam.Logical.exact_map
#check Seam.Chain.comparison
#check Definition20.theorem12_13_channel
#check Definition20.theorem14_channel
#check Definition20.theorem14_closed

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
