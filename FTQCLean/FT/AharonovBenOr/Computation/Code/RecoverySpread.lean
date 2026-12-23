/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Sector

/-!
# Physical recovery on arbitrary correctable inputs

The input may already carry k errors. The output allowance depends on
the number of new faults. This is a linear statement for each Kraus
branch and includes coherent sums of old error operators.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.confined [Nonempty Q] (hc : Corrects c q u)
    (hp : Spread q ℓ (oneBlock S) (oneBlock S) c.embed u) (hk : k ≤ q)
    (hb : (k + n) * ℓ ≤ q) {M : Act Q S S} (hm : Branch u n M)
    {T : Act Q S one} (ht : T ∈ sector c k) :
    M * T ∈ sector c (n * ℓ) := by
  refine on_sector ?_ ht
  intro s hs d b
  have he := hc.exact s (hs.trans hk) (overwrite s d) (overwrite_tp s d)
    (overwrite_supported s d)
  rw [← overwrite_action]
  exact hp.branch ((overwrite_tp s d).comp c.channel)
    (overwrite_deviation (limit_one hs) d c.embed) (he.trans hc.clean.symm) hc.clean hb hm
    ((b, ()), ())

variable {W : Target.SetUp Q}

theorem Definition20.unit_spread [Nonempty Q] (h : Definition20 G W S q 1)
    (hb : k + n ≤ q) {M : Act Q S S} (hm : Branch h.recovery n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    M * T ∈ sector h.code n := by
  have he := h.corrects.confined (h.repairSpread rfl) (Nat.le_of_add_right_le hb)
    (by simpa only [mul_one] using hb) hm ht
  rwa [mul_one] at he

theorem Definition20.on_code [Nonempty Q] (h : Definition20 G W S q 1)
    (hb : n ≤ q) {M : Act Q S S} (hm : Branch h.recovery n M) :
    M * h.code.embed ∈ sector h.code n :=
  h.unit_spread (k := 0) (by simpa using hb) hm (sector_own h.code 0)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
