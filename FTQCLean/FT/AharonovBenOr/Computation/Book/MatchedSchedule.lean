/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedRule

/-!
# A closed-alphabet reduction rule with synchronized partial traces
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Prepared

variable (L : Prepared W c k ρ) (hm : L.count ≤ m)

def released : Released ((L.toLayout.book hm).recipe none) :=
  Classical.choice (Released.exists_of_tail
    ((tail_place ((L.size none).trans hm)).mpr L.tail))

def matched := (L.released hm).book

theorem aligned : (L.matched hm).Aligned (counterpart W) := (L.released hm).aligned

theorem schedule (h : ∀ g, 0 < max (Fintype.card ((alphabet W).clocked.input g))
    (Fintype.card ((alphabet W).clocked.output g))) :
    (L.matched hm).Schedule L.time L.width :=
  (L.released hm).schedule (L.toLayout.schedule hm h)

theorem rule [Nonempty Q] {u : Script G S S} (hc : Corrects c q u)
    (hr : RecoveryRange c u) (hk : ρ ≤ q) :
    (L.matched hm).LocalRule (cut c ρ) k :=
  (L.released hm).rule (L.toLayout.localRule hm) hc hr hk

end Prepared

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
