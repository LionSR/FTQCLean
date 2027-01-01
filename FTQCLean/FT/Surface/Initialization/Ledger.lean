/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Budget

/-!
# Routing the residual back to the native preparation ledger

The same physical paths and labels determine both sets of histories.
A CNOT and its two output marks are stored at one circuit address.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)
open Bell (Contact)
open Layout (Frames frameX frameZ)

noncomputable def narrow {I J V : Type} {s d : ℕ} (A : Contact I V s d) (e : J ↪ V) :
    Contact I J s d where
  toRel i j := A.toRel i (e j)
  sources j := A.sources (e j)
  targets i := by
    classical
    obtain ⟨S, hS, hit⟩ := A.targets i
    refine ⟨S.preimage e e.injective.injOn, ?_, fun j h => mem_preimage.mpr (hit _ h)⟩
    rw [← card_map (f := e)]
    exact (card_le_card (map_subset_iff_subset_preimage.mpr Subset.rfl)).trans hS

noncomputable def rate (r : ℝ) := loss (Charges.sideRate r) ^ 17 / 357

theorem rate_pos {r : ℝ} (h : 0 < r) : 0 < rate r := by
  unfold rate loss Charges.sideRate
  positivity

theorem rate_le {r : ℝ} (h : 0 ≤ r) (hu : r ≤ 1) : rate r ≤ r := by
  have a := Charges.side_le h hu
  have b : 0 ≤ Charges.sideRate r := sq_nonneg _
  have c : loss (Charges.sideRate r) ≤ r := by
    unfold loss
    nlinarith
  have d : 0 ≤ loss (Charges.sideRate r) := sq_nonneg _
  have e := pow_le_of_le_one d (c.trans hu) (by decide : (17 : ℕ) ≠ 0)
  unfold rate
  linarith

def support {P : Type} [Fintype P] [DecidableEq P] (a : Mask P) :=
  F2.support a.1 ∪ F2.support a.2

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

abbrev table := Reservation.series B.R (Fintype.card P)
abbrev Location := B.table.Event
abbrev Node (P X Z : Type) [Fintype P] := Frames P X Z (Fintype.card P)

noncomputable instance eqLocation : DecidableEq B.Location := Classical.decEq _

variable {Ω : Type} (path : Ω → Finset B.Location) (labels : Ω → B.Location → Stamp)

noncomputable def draw (ω : Ω) : Pulse P X Z :=
  Plan.draw (B.table.path path) (fun w => B.table.expand (labels w)) ω

theorem occurs (ω : Ω) (e : B.Location) :
    let pos := B.table.place e
    B.draw path labels ω pos.1 pos.2 = if e ∈ path ω then labels ω e else 0 :=
  Reservation.occurs _ _ _ _ _

noncomputable def contacts := Bell.base (B.R.series (Fintype.card P)) B.table

theorem effective_of_mark {V : Type} [Fintype V] [DecidableEq V] (A : Plan V)
    (p : Ω → Finset (V × Beat)) (l : Ω → V → Beat → Stamp) (ω : Ω) (v : V)
    (h : A.values (Plan.draw p l ω) v ≠ 0) : v ∈ A.effective p l ω :=
  mem_filter.mpr ⟨mem_univ _, Or.inr h⟩

theorem seen (ω : Ω) (v : Node P X Z)
    (h : (B.R.series _).values (B.draw path labels ω) v ≠ 0) :
    ∃ i ∈ path ω, B.contacts.toRel i v := by
  obtain ⟨l, hl, he⟩ := (B.R.series _).hit (B.table.path path)
    (fun w => B.table.expand (labels w)) ω v (effective_of_mark _ _ _ _ _ h)
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  exact ⟨x, hx, hl⟩

variable {r : ℝ} {ρ : B.Location → ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ rate r) (hr : 0 ≤ r) (hu : r ≤ 1)

include pos bound hr hu

theorem pay {Q : Type} [Fintype Q] [DecidableEq Q] (A : Checks P Q)
    (e : Checks.Site P Q ↪ Node P X Z) (g : Ω → Checks.Site P Q → F2)
    (h : ∀ ω j, g ω j ≠ 0 → (B.R.series _).values (B.draw path labels ω) (e j) ≠ 0) :
    Charges path ρ univ (fun ω => F2.support (A.residual plus (g ω))) (Charges.sideRate r) := by
  have b : Charges.sideRate r ≤ 1 := (Charges.side_le hr hu).trans hu
  have a : 0 ≤ Charges.sideRate r := sq_nonneg _
  have c : loss (Charges.sideRate r) ≤ 1 := by unfold loss; nlinarith
  intro U
  refine (narrow B.contacts e).transfer path pos (sq_nonneg _) c bound ?_
    (A.distributed plus g a b U)
  intro ω j hj
  obtain ⟨i, hi, hit⟩ := B.seen path labels ω (e j) (h ω j (F2.mem_support.mp hj))
  exact Contact.sees _ path hi hit

theorem charges : Charges path ρ univ
    (fun ω => support (B.residual plus (B.draw path labels ω))) r := by
  refine Charges.either pos hr hu
    (B.pay (!plus) path labels pos bound hr hu B.x frameX
      (fun ω => B.R.xHistory (B.draw path labels ω)) ?_)
    (B.pay plus path labels pos bound hr hu B.z frameZ
      (fun ω => B.R.zHistory (B.draw path labels ω)) ?_)
  · exact fun _ _ ne he => ne (congrArg Prod.fst he)
  exact fun _ _ ne he => ne (congrArg Prod.snd he)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
