/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Watch

/-!
# Physical substitutions propagate their own boundary radii through an arbitrary network
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

variable [DecidableEq J] {P : Book G S m}

def trace (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (u : Net G J A B) (hd : u.events.Nodup) (f : A → Rule J m 1) :
    Trace P c ℓ w u f :=
  (watch x hl hp hw u (fun _ => true) (by simpa using hd) f).full

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
