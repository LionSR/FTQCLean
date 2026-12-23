/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.PackedWindow
import FTQCLean.FT.AharonovBenOr.Network.Induction.Banked
import FTQCLean.FT.AharonovBenOr.Network.Induction.Script

/-!
# From a charged column budget to the recursive boundary

Every marked operation belongs to exactly one of the two repair
passes or the gate body. The second repair and the body share a
single bound on the number of new faulty columns.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {S : Ports} {m : ℕ} {c : Coding Q S}
    {u : Stage G m S A B} {U : Space Q B A}

theorem Net.fired_zero_of_clear {u : Net G J A B} {h : J → Bool} (hc : u.Clear h) :
    u.fired h = 0 := by
  unfold fired
  rw [List.filter_eq_nil_iff.mpr (fun j hj => by simp [hc j hj])]
  rfl

def Carries (c : Coding Q S) (u : Stage G m S A B) (U : Space Q B A) : Prop :=
  ∀ (h : Fin m → Bool) (d : Hardware G (Fin m)) i (n : ℕ), n + u.fired h ≤ 1 →
    ∀ T ∈ columnErrors c.encode A n, blocks ((u.run h d).op i) * T ∈ c.cut.sent U

namespace Carries

theorem spread (hu : Carries c u U) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) : Stage.spread c u h U := by
  intro d i
  exact hu h d i 0 (by simpa using (u.fired_le h hd).trans ht) _ (cleanBank_mem _ _ _)

theorem quiet (hu : Carries c u U) : Stage.spread c u (fun _ => false) U :=
  fun d i => hu _ d i 0 (by rw [Net.fired_false]; decide) _ (cleanBank_mem _ _ _)

theorem rectangle (hu : Carries c u U) (hc : SiteCode c 1) {y : Stage G m S A A}
    (hy : Banked c y) (hd : (y.events ++ u.events).Nodup)
    (a : Fin m → Bool) (ht : tally a ≤ 1) :
    Stage.spread c (y.thenDo u) a U := by
  intro d i
  change blocks ((u.run a d).op i.1 * (y.run a d).op i.2) * cleanBank c.encode A ∈ _
  rw [blocks_mul, Matrix.mul_assoc]
  have hh := List.nodup_append.mp hd
  rcases Net.one_window_clear y u hd a ht with he | he
  · exact hu a d i.1 0 (by simpa using (u.fired_le a hh.2.1).trans ht) _
      (hy.repair.zero he d i.2)
  exact hu a d i.1 1 (by rw [Net.fired_zero_of_clear he]) _
    (hy.columns hc hh.1 a ht d i.2)

theorem procedure (hu : Carries c u U) (hc : SiteCode c 1) {x y : Stage G m S A A}
    (hx : Repair c x) (hy : Banked c y) (hd : (y.events ++ u.events).Nodup) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .of_repaired hx hy.repair hd hu.quiet (hu.rectangle hc hy hd)

end Carries

end

end FTQCLean.AharonovBenOr.LevelReduction
