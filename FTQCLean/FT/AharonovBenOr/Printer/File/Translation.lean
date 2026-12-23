/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Program
import FTQCLean.FT.AharonovBenOr.Network.Basis.Canonical

/-!
# The bit machine uses the actual numbered translation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open Entrance

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

theorem digit_forget (u : Net G J A B) :
    (a.expand u).forget = a.expand u.forget :=
  ((digits a G).index u (fun _ => ())).symm

theorem canonical_erase (u : Net G J A B) :
    (a.expand (canonical u)).forget = (a.expand u).forget := by
  rw [digit_forget, canonical_forget, digit_forget]

theorem canonical_entry (u : Net G J A B) :
    (a.expand (canonical u)).ideal = (a.expand u).ideal := by
  calc
    _ = (a.expand (canonical u)).forget.ideal := (Net.ideal_index _ _).symm
    _ = (a.expand u).forget.ideal := congrArg Net.ideal (canonical_erase a u)
    _ = _ := Net.ideal_index _ _

def translated (c : ℕ) (u : Net G J A B) (k : ℕ) :=
  (R.impl (localPrecision c k u.events.length)).compile (a.expand (canonical u))

theorem enter_file (c : ℕ) (u : Net G J A B) (k : ℕ) :
    Spells (translated a R c u k)
      (blocksOf X (position A)) (blocksOf X (position B)) (enter a R c (query u k)) := by
  have he := ordered_file (canonical u)
  have hh : encode (canonical u) = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [hh] at he
  let V := R.impl (localPrecision c k u.events.length)
  have hv := expand_file V (digit_file a he)
  have hc : enter a R c (query u k) =
      expandFile V (digitFile a G (normalize (encode u))) := by
    change expandFile (R.impl (localPrecision c k (count (encode u))))
      (digitFile a G (normalize (encode u))) = _
    rw [count_encode]
  rw [hc]
  exact hv.index (V.expand (a.expand (canonical u))).enumerate

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
