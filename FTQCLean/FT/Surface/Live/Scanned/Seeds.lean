/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Rows

/-!
# The charged child experiments use the original physical sites

Any extra comparison address lies at a surgery port. It cannot touch
an encoder, a strip or a terminal in a leaf. Consequently every tree
of retries uses its original, preassigned disjoint child regions.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

open Sweep.Latency.Concurrent.Live (rate)
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)

variable [Fintype A] (path : Ω → Finset (All K A B)) (L : Marks Ω K A B)

theorem seeds_eq (j : B) :
    seedPath (reduced path) j = seedPath (original path) j := by
  funext ω
  ext x
  simp only [seedPath, mem_restrict]
  constructor
  · intro hx
    rcases classify path ω _ hx with h|⟨_, _, _, h⟩
    · exact mem_toLeft.mpr h
    · cases x with
      | inl z => cases Sum.inl.inj h
      | inr z => contradiction
  · exact fun hx => mem_union_left _ hx

theorem leaf_eq (ω : Ω) (j : B) :
    factoryLeaf (reduced path) (labels path L) ω j =
      factoryLeaf (original path) (labels path L) ω j := by
  rw [factoryLeaf, seeds_eq, factoryLeaf]

theorem restrict_eq [Fintype B] :
    restrict (Layout.left _ _) path = original path := by
  funext ω
  ext l
  simp only [mem_restrict, original, mem_toLeft]
  rfl

theorem lift_original [Fintype B] {ρ : All K A B → ℝ} {E : Ω → Prop} {b : ℝ}
    (w : Witnessed (original path) (ρ ∘ Layout.left _ _) univ E b) :
    Witnessed path ρ univ E b := by
  rw [← restrict_eq path] at w
  exact (lift (Layout.left _ _) w).mono (subset_univ _) (fun _ h => h) le_rfl

end Wiring

open Wiring
open Sweep.Latency.Concurrent.Live (rate)
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Relay (PortIndex Seeds)

abbrev Expanded (K r n k : ℕ) := All K (PortIndex K r n k) (Seeds r k)
abbrev Values (Ω : Type) (K r n k : ℕ) := Ω → Expanded K r n k → Stamp

variable {Ω : Type} {K r n k : ℕ} (path : Ω → Finset (Expanded K r n k))
    (L : Values Ω K r n k) {ρ : Expanded K r n k → ℝ}
    (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)

theorem leaf_bad_eq :
    Relay.BadSeeds (reduced path) (labels path L) =
      Relay.BadSeeds (original path) (labels path L) := by
  have he : factoryLeaf (reduced path) (labels path L) =
      factoryLeaf (original path) (labels path L) :=
    funext fun ω => funext (leaf_eq path L ω)
  unfold Relay.BadSeeds Relay.leaves
  rw [he]

include hρ hp

theorem seeds_bound :
    Witnessed path ρ univ (Relay.BadSeeds (reduced path) (labels path L))
      (((8 * k : ℕ) : ℝ) * supplyCost q K r) := by
  rw [leaf_bad_eq]
  apply lift_original path
  exact Relay.seeds_bound (original path) (labels path L)
    (fun _ => hρ _) (fun _ => hp _)

theorem witnessed (h : Admitted path) :
    Witnessed path ρ univ (Relay.Bad (reduced path) (labels path L))
      (Relay.budget K r n k) := by
  have x := rows_bound path L h hρ hp
  have y := seeds_bound path L hρ hp
  refine (x.or hρ y).mono (subset_univ _) (fun _ b => b) ?_
  rw [Relay.budget, Relay.checks, Nat.cast_add, add_mul,
    add_comm (((8 * k : ℕ) : ℝ) * _)]
  have hq : 0 ≤ q := by unfold q; positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (supplyCost_nonneg K r hq small))
      (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Relay.Tree.cost_nonneg K))
      (by positivity))

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
