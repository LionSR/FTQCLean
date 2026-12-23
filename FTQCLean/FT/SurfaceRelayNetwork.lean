/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRelayWitness

/-!
# A joint physical draw for the full adaptive program

Instruction addresses include the register, every candidate and
all sibling waits. Every raw source has its own encoder and growth
locations. A single event controls all possible frame handoffs and
the full retry forest, without testing any physical packet.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency (steps)
open Sweep.Latency.Concurrent (group supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q rate small)

abbrev RowIndex (K r n k : ℕ) := Fin (steps n (Timing.ticks K r) k)
abbrev PortIndex (K r n k : ℕ) := RowIndex K r n k ⊕ Fin (8 * k) × Tree.Ports r
abbrev Seeds (r k : ℕ) := Fin (8 * k) × Tree.Seeds r
abbrev Index (K r n k : ℕ) := Ledger.Index K (PortIndex K r n k) (Seeds r k)
abbrev Location (K r n k : ℕ) := Ledger.Space K (PortIndex K r n k) (Seeds r k)
abbrev FaultLabels (Ω : Type) (K r n k : ℕ) :=
  Ledger.Labels Ω K (PortIndex K r n k) (Seeds r k)

noncomputable instance locationFinite (K r n k : ℕ) : Fintype (Location K r n k) := by
  letI : Fintype (PortIndex K r n k) := inferInstance
  letI : Fintype (Seeds r k) := inferInstance
  unfold Location
  infer_instance

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def ends (ω : Ω) : Index K r n k → EndDraw (K + 1) :=
  Ledger.ends path L ω

noncomputable def row (ω : Ω) (i : RowIndex K r n k) :=
  Ledger.row path L ω (.inl i)

noncomputable def panel (ω : Ω) (j : Fin (8 * k)) (a : Tree.Ports r) :=
  Ledger.row path L ω (.inr (j, a))

noncomputable def leaves (ω : Ω) (j : Fin (8 * k)) :=
  Ledger.factoryLeaf path L ω ∘ Layout.fix j

noncomputable def root (ω : Ω) (j : Fin (8 * k)) :=
  Tree.sample r (panel path L ω j) (leaves path L ω j)

abbrev Roots (K k : ℕ) := Fin (8 * k) → Packet (K + 1)

noncomputable def roots (ω : Ω) : Draw (Roots K k) := Draw.all (root path L ω)

def BadSeeds (ω : Ω) := ∃ j, Tree.Bad r (leaves path L ω j)

def Bad (ω : Ω) := Ledger.BadRows path L ω ∨ BadSeeds path L ω

theorem valid {ω : Ω} (ok : ¬ Bad path L ω) (i : RowIndex K r n k) :
    (row path L ω i).Valid (ends path L ω) :=
  Ledger.valid path L (not_or.mp ok).1 _

theorem root_good {ω : Ω} (ok : ¬ Bad path L ω) (j : Fin (8 * k)) :
    (root path L ω j).Ensures (Packet.Good (ends path L ω)) :=
  Tree.good _ _ _ (fun _ => Ledger.valid path L (not_or.mp ok).1 _)
    (fun _ => Ledger.leaf_frame path L ω _) (fun h => (not_or.mp ok).2 ⟨j, h⟩)

theorem all_good {ω : Ω} (ok : ¬ Bad path L ω) :
    (roots path L ω).Ensures (fun R => ∀ j, Packet.Good (ends path L ω) (R j)) :=
  Draw.ensures_all (P := fun _ => Packet.Good (ends path L ω)) (root_good path L ok)

noncomputable def checks (K r n k : ℕ) :=
  8 * k + Fintype.card (Ledger.Choice K (PortIndex K r n k) (Seeds r k))

noncomputable def budget (K r n k : ℕ) :=
  checks K r n k * (cost q (K + 2) + supplyCost q K r)

variable {ρ : Location K r n k → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)
include hρ hp

theorem seeds_bound :
    Witnessed path ρ univ (BadSeeds path L) (((8 * k : ℕ) : ℝ) * supplyCost q K r) := by
  have w := Witnessed.biUnion hρ univ fun j : Fin (8 * k) => fun _ =>
    Tree.witnessed (r := r) path L hρ hp (Layout.fix j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  exact w.mono (subset_univ _) (fun _ ⟨j, hj⟩ => ⟨j, mem_univ _, hj⟩) le_rfl

theorem witnessed : Witnessed path ρ univ (Bad path L) (budget K r n k) := by
  have x := Ledger.rows_bound path L hρ hp
  have y := seeds_bound path L hρ hp
  refine (x.or hρ y).mono (subset_univ _) (fun _ h => h) ?_
  rw [budget, checks, Nat.cast_add, add_mul, add_comm (((8 * k : ℕ) : ℝ) * _)]
  have hq : 0 ≤ q := by unfold q; positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (supplyCost_nonneg K r hq small))
      (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Tree.cost_nonneg K))
      (by positivity))

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
