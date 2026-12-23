/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Columns
import FTQCLean.FT.AharonovBenOr.Network.Basis.Prefix

/-!
# Moving the choice across the two physical wire maps
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector

theorem compile_wires (P : Book G S m) (r : ℕ) (u : Net G J A B) (i : C ≃ A) (o : F ≃ B) :
    P.compile r (u.wires i o) = (P.compile r u).wires (raised S r i) (raised S r o) := by
  induction r generalizing J A B C F with
  | zero => rfl
  | succ r ih => exact ih (P.grow u) (gridMove S i) (gridMove S o)

theorem realign_twice (i : B ≃ B) (j : F ≃ F) (e : F ≃ B)
    (he : ∀ a, e (j a) = i (e a)) (M : Pull Q C B) :
    realign (.refl _) j (realign (.refl _) e M) =
      realign (.refl _) e (realign (.refl _) i M) := by
  have hh : j.trans e = e.trans i := Equiv.ext he
  change realign (.refl _) (j.trans e) M = realign (.refl _) (e.trans i) M
  rw [hh]

theorem realign_cancel (e : F ≃ B) (M : Pull Q C B) (N : Pull Q B A) :
    (realign (.refl _) e M).comp (realign e (.refl _) N) = M.comp N := by
  rw [← realign_comp]
  rfl

theorem route_full (u : Net G J C B) (v : Net G J B A) (i : B ≃ B) (j : F ≃ F)
    (e : F ≃ B) (he : ∀ a, e (j a) = i (e a)) (h : J → Bool) :
    (((u.wires (.refl _) e).wires (.refl _) j).thenDo (v.wires e (.refl _))).full
      (G.intact J) h ≤ ((u.wires (.refl _) i).thenDo v).full (G.intact J) h := by
  refine paired_le ?_
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩ _ ⟨N, hn, rfl⟩
  rw [realign_twice i j e he]
  change (realign (.refl _) e (realign (.refl _) i M)).comp (realign e (.refl _) N) ∈ _
  rw [realign_cancel]
  exact Net.full_seq (Net.full_wires _ _ hm) hn

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
