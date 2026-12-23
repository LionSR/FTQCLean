/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Read

/-!
# The comparison identity uses only the input projection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {u : Net G J A B} {e : A ↪ J} {t : Chain m w r (gates e)}
    {F : Finset (J × Address m r)}

variable {E : Ports} [DecidableEq O]

theorem digit_compare (h : Retains c v P L u e t) (hr : RecoveryRange c v)
    (a : Adapter Q (words E T)) (hF : t.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (d : Hardware (InputMap.alphabet (a.gates G)) (sites m r J)) :
    let z := flatten m r (marks F)
    let b := Entrance.compile P L r e u
    born f ((extract a (repeatedRead c v r B)).map
      ((((a.expand b).primeInputs j).run z d).map (density y))) = expected u x f := by
  intro z b
  obtain ⟨M, hm, he⟩ := Net.at_input (a.expand b) j y (Net.run_accounts _ z d)
  rw [hy] at hm he
  have hh := Net.unroll_point (L := G.guard a) (u := b.guard a) hm
  rw [expected, Point.observed]
  funext i
  rw [extract_at a _ _ _ _ he, Point.outcome]
  exact congrArg Complex.re (h.point hr a hF x hh.mem hh.norm (test f i))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
