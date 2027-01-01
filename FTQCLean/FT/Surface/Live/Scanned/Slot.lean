/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Seeds

/-!
# The physical address type

Each scan event has its own port and a single pair of Pauli labels.
The former projective locations have no inhabitant in this alphabet.
Padding only embeds a set of locations. It never samples a new path.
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

noncomputable instance slotFinite (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype (Slot K A B) := by
  classical
  unfold Slot
  infer_instance

noncomputable instance slotEq (K : ℕ) (A B : Type) : DecidableEq (Slot K A B) :=
  Classical.decEq _

def forget : Slot K A B ↪ All K A B := ⟨Subtype.val, Subtype.val_injective⟩

def scan (a : A) : Event K ↪ Slot K A B where
  toFun e := ⟨fresh a e, fun _ _ h => by contradiction⟩
  inj' := fun _ _ h => (fresh a).injective (congrArg Subtype.val h)

theorem distinct {a a' : A} {e e' : Event K}
    (h : scan (B := B) a e = scan a' e') : a = a' ∧ e = e' :=
  Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val h))

theorem excluded (u : Slot K A B) (a : A) (o : Op K) :
    forget u ≠ Sum.inl (oldLink a o) := u.property a o

variable (path : Ω → Finset (Slot K A B)) (L : Ω → Slot K A B → Stamp)

def padded (ω : Ω) := (path ω).map forget

noncomputable def expand (ω : Ω) : All K A B → Stamp := Function.extend forget (L ω) 0

theorem expand_at (ω : Ω) (u : Slot K A B) : expand L ω (forget u) = L ω u :=
  forget.injective.extend_apply _ _ _

theorem admitted : Admitted (padded path) := by
  intro ω x h
  obtain ⟨u, _, rfl⟩ := mem_map.mp h
  exact u.property

theorem scan_at (ω : Ω) (a : A) (e : Event K) :
    let p := (Merged.table (K + 1) (K + 1)).place e
    circuit (padded path) (expand L) ω a p.1 p.2 =
      if scan a e ∈ path ω then L ω (scan a e) else 0 := by
  refine Eq.trans (occurs (padded path) (expand L) ω a e) ?_
  change (if forget (scan a e) ∈ (path ω).map forget then expand L ω (forget (scan a e))
    else 0) = _
  simp [expand_at]

variable [Fintype Ω] [Fintype A] [Fintype B]

theorem stochastic {μ : Ω → ℝ} {p : Slot K A B → ℝ} {q : ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) p)
    (hq : 0 ≤ q) (hp : ∀ e, p e ≤ q) :
    IsLocalStochastic (fiberWeight (padded path) μ) (fun _ => q) where
  nonneg _ := sum_nonneg fun ω _ => hμ ω
  sum_eq_one := by
    have a := sum_fiberWeight_filter (padded path) μ (fun _ => True)
    have b := sum_fiberWeight_filter path μ (fun _ => True)
    have h₁ : ∑ S, fiberWeight (padded path) μ S = ∑ ω, μ ω := by simpa using a
    have h₂ : ∑ S, fiberWeight path μ S = ∑ ω, μ ω := by simpa using b
    exact h₁.trans (h₂.symm.trans noise.sum_eq_one)
  sum_superset_le S := by
    rw [sum_fiberWeight_filter]
    by_cases h : ∃ U : Finset (Slot K A B), S = U.map forget
    · obtain ⟨U, rfl⟩ := h
      have b := noise.sum_superset_le U
      rw [sum_fiberWeight_filter] at b
      simp only [padded, map_subset_map, prod_const, card_map]
      refine b.trans ?_
      rw [← prod_const]
      exact prod_le_prod₀ (fun i _ => noise.rate_nonneg i) (fun i _ => hp i)
    · have e : ∀ ω, ¬ S ⊆ padded path ω := by
        intro ω k
        obtain ⟨U, _, rfl⟩ := subset_map_iff.mp k
        exact h ⟨U, rfl⟩
      simpa [e] using pow_nonneg hq S.card

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
