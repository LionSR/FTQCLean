/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Deployment
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Logical

/-!
# A single hardware implementation accepts every selected word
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

open Selector SignedClock RecordChronology

variable [DecidableEq J] [Finite J] [Fintype O] [DecidableEq O] [Nonempty S]
    [DecidableEq I] [Fintype I] {U V : Finset I}
    {x : Q} {u : Net G J C (grid Q S)} {p : Net G J (grid Q S) B} {a : Net G J B B}
    {D : Device Q B F} {b : Wire S Q} {y : Wire C Q}
    {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}

theorem Trial.connected (t : Chain m w r U) (s : Chain m w r V)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1)
    (h : Trial (chosenRun u x b p) a D y f g ideal
      (fun E => t.coarse wire E = ∅) (fun E => s.coarse wire E = ∅))
    (hg : G.Bounded k) (hm : (original u p a).events.Nodup) (ht : (original u p a).Timed)
    (hd : D.IsTP) (hi : IsProbDist ideal)
    (hn : limit n ≤ tolerance Q k (strength m w)) (Y : JointBackend (menu G x) H n) :
    let z := memory x u.ticks u.ticks_pos
    let j := Sum.elim (z.coding S b) y
    ∀ q : Y.compiler.Schedule (finished z u p a).packed true,
      q.rows.Accurate j g ideal Y.threshold (2 * amount m w r (Fintype.card I)) ∧
      q.rows.net.LocalOutput j g ideal Y.threshold (2 * amount m w r (Fintype.card I)) := by
  let _ := Fintype.ofFinite J
  intro z j q
  obtain ⟨hu, _, _, _, _, _, hc, _⟩ := connected_input x hg u p a hm ht
  have hh := (h.selected z hg (prefix_once u p a hm)).packed
  have hφ := (hc _ (strength_pos m w) (strength_le m w)).2
  exact Trial.deploy t s wire hw hh hφ hu hd hi hn Y q

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
