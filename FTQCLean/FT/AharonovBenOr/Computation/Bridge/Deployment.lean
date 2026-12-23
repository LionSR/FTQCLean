/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Select

/-!
# Packing occupied digit gates into one calibrated hardware circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable {a : Adapter Q (words E T)} {u : Net G J C B} {d' : Net G J B B} {D : Device Q B F}
    {x : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] [DecidableEq I] [Fintype I]
    [DecidableEq L] [Fintype L] {U V : Finset I} {δ : ℝ} {Y : Alphabet T}

def adapt (a : Adapter Q (words E T)) (u : Net G J C B) (p : InputMap.Plan T (grid C E)) :=
  (a.expand u).primeInputs p

omit [Fintype J] [DecidableEq J] in
theorem adapt_events (a : Adapter Q (words E T)) (u : Net G J C B)
    (p : InputMap.Plan T (grid C E)) : (adapt a u p).events = u.events := by
  rw [adapt, Net.prime_events, a.events]

theorem Probe.deploy (l : Chain m w r U) (s : Chain m w r V)
    (wire : I × Address m r → Option L) (hw : ReuseLE wire 1)
    {φ : Finset J → Finset L}
    (h : Probe a u d' D x f g ideal (fun E => l.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hn : (u.thenDo d').events.Nodup) (hd : D.IsTP) (hi : IsProbDist ideal)
    (p : InputMap.Plan T (grid C E)) (y : Wire (grid C E) T)
    (hy : InputMap.value p y = a.load x) (hb : limit n ≤ δ)
    (Z : JointBackend (InputMap.alphabet (a.gates G)) Y n)
    (b : Z.compiler.Schedule (adapt a (u.thenDo d') p).packed true) :
    b.rows.Accurate y (g ∘ a.read) ideal Z.threshold (2 * amount m w r (Fintype.card I)) ∧
    b.rows.net.LocalOutput y (g ∘ a.read) ideal Z.threshold
      (2 * amount m w r (Fintype.card I)) := by
  have he := (h.digits p y hy).packed
  let z := adapt a (u.thenDo d') p
  have hz : z.events.Nodup := by
    unfold z
    rwa [adapt_events]
  have hh := (packed_bound z hδ h1).thenMap hc
  exact Trial.deploy l s wire hw he hh (Net.packed_numbered hz)
    (repack_tp a hd) hi hb Z b

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
