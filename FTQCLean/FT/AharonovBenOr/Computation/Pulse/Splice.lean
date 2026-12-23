/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Source
import FTQCLean.FT.AharonovBenOr.Computation.Input.Levels
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Names

/-!
# Reducing a physical loader together with the following circuit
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

open Entrance

variable [DecidableEq J] {p : J → Bool} {L : Reader G S m} {e : A ↪ J} {x : Wire A Q}
    {u : Net G J A B}

def sourceFit (c : Code Q S) (x : Wire A Q) (β : A → Bool) :
    Fit c (fun _ => 1) (fun _ => 1) (basis x β) (accepted c 1 x β) where
  input := Clean start
  output := β
  before := right_clean _
  after := basis_left _ _
  inside := le_rfl

theorem Watch.loaded [Nonempty Q] [Nonempty A] (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q) (hL : Careful L c)
    (hw : 1 ≤ w) (ha : ∀ i, p (e i)) (he : ∀ i, e i ∉ u.events.filter p)
    (a : Record J m) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path (retain (child p) a))
      (basis (duplicate x) (a ∘ L.below e)))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M ∈
      serial (u.path (retain p (flags (frontRules t L e hw) a)))
        (basis x (flags (frontRules t L e hw) a ∘ e)) := by
  let z := flags (frontRules t L e hw) a
  have hz : ∀ j ∈ u.events.filter p, z j = (t.marks j).run a := by
    intro j hj
    unfold z
    rw [flags, frontRules, cover_on (to_fresh he) (List.mem_toFinset.mpr hj)]
  have hr : retain (child p) a ∘ L.below e = a ∘ L.below e := by
    funext i
    exact congrFun (retain_on (ha i.1) a) (L.last i.2)
  rw [← hr] at hm
  let f := (t.fits a z hz).val.compose (sourceFit c x (z ∘ e))
  rw [compare_bundle]
  exact f.remove (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (source_step (hL.fit t hw ha a) u hm)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
