/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# Parallel banks and sequential installation

The statement quantifies over every numbering using distinct
physical occurrences. Those exist by tagging, with exactly one
address per occurrence and no padding operations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

abbrev Draft (G : Alphabet Q) (S A B : Ports) := Script G (grid A S) (grid B S)

def Checks (c : Coding Q S) (U : Space Q B A) (v : Draft G S A B) : Prop :=
  ∀ {m : ℕ} (e : (Script.tag v).keys → Fin m), (Script.name v e).events.Nodup →
    Procedure c U (Script.name v e)

def RepairBank (c : Coding Q S) (u : Draft G S A A) : Prop :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m), (Script.name u e).events.Nodup →
    Banked c (Script.name u e)

def LaneBody (c : Coding Q S) (U : Space Q B A) (v : Draft G S A B) : Prop :=
  ∀ {m : ℕ} {w : Stage G m S A B}, w.forget = v → Carries c w U

def joinBank (u : Draft G S A A) (v : Draft G S B B) :
    Draft G S (side A B) (side A B) :=
  (u.both v).wires (splitGrid A B S) (splitGrid A B S)

def routeBank (i : B ≃ A) (u : Draft G S A A) : Draft G S B B :=
  u.wires (gridMove S i) (gridMove S i)

variable {c : Coding Q S} {U : Space Q B A} {u : Draft G S A A} {v : Draft G S A B}

theorem RepairBank.join {w : Draft G S B B} (hu : RepairBank c u) (hw : RepairBank c w) :
    RepairBank c (joinBank u w) := by
  intro m e hd
  change (Script.name (u.both w) e).events.Nodup at hd
  change Banked c ((Script.name (u.both w) e).wires (splitGrid A B S) (splitGrid A B S))
  rw [Script.name_pair u w e] at hd ⊢
  rw [Net.events] at hd
  have h := List.nodup_append.mp hd
  exact .pair (hu _ h.1) (hw _ h.2.1)

theorem RepairBank.route (i : B ≃ A) (hu : RepairBank c u) :
    RepairBank c (routeBank i u) := by
  intro m e hd
  exact .move i (hu e hd)

theorem LaneBody.protect (hv : LaneBody c U v) (hc : SiteCode c 1) (hu : RepairBank c u) :
    Checks c U (u.thenDo (u.thenDo v)) := by
  intro m e hd
  rw [Script.name_seq, Script.name_seq] at hd ⊢
  rw [Net.events, Net.events] at hd
  have h := List.nodup_append.mp hd
  refine Carries.procedure ?_ hc (hu _ h.1).repair
    (hu _ (List.nodup_append.mp h.2.1).1) h.2.1
  exact hv (Script.name_forget _ _)

theorem LaneBody.fresh (hv : LaneBody c U v) (ha : IsEmpty A) : Checks c U v := by
  intro m e hd
  exact Procedure.of_fresh hd ha ((hv (Script.name_forget v e)).spread hd)

theorem Checks.place (hv : Checks c U v) {m : ℕ} (h : v.events.length ≤ m) :
    Procedure c U (Script.place v h) :=
  hv _ (Script.place_once _ _)

end

end FTQCLean.AharonovBenOr.LevelReduction
