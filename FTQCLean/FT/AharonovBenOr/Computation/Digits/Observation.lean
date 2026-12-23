/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Retained

/-!
# Test a guarded decoder at a single occupied input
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

variable [Nonempty B] [Finite O] [DecidableEq O] {o : B ↪ J} {s : Chain m w r (gates o)}

theorem guarded_result (h : Retains c v P L u e t)
    (g : Observed c v P R u (Terminal.root G o) s) (hr : RecoveryRange c v)
    (a : Adapter Q T) (ht : t.project F = ∅) (hs : s.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O) {M : Pull T (region S r A) (region S r B)} :
    let z := flatten m r (marks F)
    let W := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    ((W.finish b).guard a).AtInput z (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro z W b hm
  have hd := g.report hs f
  have hb := guard_prefix (P := P) (L := L) a r e u z
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := (hd.guard a).point hb hm
  rw [expected, Point.observed]
  funext i
  have hi := h.point hr a ht x hk h1 (test f i)
  rw [← eq i] at hi
  exact congrArg Complex.re hi

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
