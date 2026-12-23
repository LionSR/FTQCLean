/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Rack

/-!
# A rectangular grid with one physical fault register
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

namespace Rack

variable {u : Net G J A B}

def order (tag : T → J → I) (e : T ≃ S) (l : Rack u (tag ∘ e.symm)) : Rack u tag where
  net := l.net.wires (orderColumns A e) (orderColumns B e)
  time := l.time
  width := l.width.trans (by rw [Fintype.card_congr e])
  timed := l.timed
  inside i hi := by
    obtain ⟨j, k, hk⟩ := l.inside i hi
    exact ⟨e.symm j, k, hk⟩
  once hu ht := by
    refine l.once hu ?_
    intro i j k n he
    obtain ⟨hi, hj⟩ := ht (e.symm i) j (e.symm k) n he
    exact ⟨e.symm.injective hi, hj⟩
  paths h := by
    rw [Net.path]
    refine le_trans ?_ (bunch_order e (fun s => u.path (h ∘ tag s)))
    exact Submodule.map_mono (l.paths h)

def stripes (u : Net G J A B) : ∀ (n : ℕ) (tag : stripe n → J → I), Rack u tag
  | 0, tag => single u tag
  | n + 1, tag => pair (S := stripe n) (T := one) tag (stripes u n _) (single u _)

def make (u : Net G J A B) [Nonempty S] (tag : S → J → I) : Rack u tag :=
  order tag (stripeOrder S) (stripes u _ _)

end Rack

def label (S : Ports) (J : Type) (i : S) : J ↪ S × J :=
  ⟨Prod.mk i, fun _ _ he => (Prod.mk.inj he).2⟩

theorem label_unique (S : Ports) (J : Type) :
    UniqueTag (S := S) (fun i => label S J i) :=
  fun _ _ _ _ h => Prod.mk.inj h

def spread (u : Net G J A B) (S : Ports) [Nonempty S] :=
  Rack.make u (S := S) (fun i => label S J i)

theorem spread_once (u : Net G J A B) (S : Ports) [Nonempty S] (hn : u.events.Nodup) :
    (spread u S).net.events.Nodup :=
  (spread u S).once hn (label_unique S J)

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
