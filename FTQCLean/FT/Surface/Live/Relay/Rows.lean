/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Ports

/-!
# Simultaneous safety of all active, idle and factory rows

Even when feed-forward changes the frame carried by a wire, every
possible source of that frame was reserved before the physical draw.
Taking the union over pairs of sources never conditions on outcomes.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency.Concurrent.Live (q rate)

namespace Ledger

noncomputable instance spaceEq (K : ℕ) (A B : Type) : DecidableEq (Space K A B) :=
  Classical.decEq _

abbrev Choice (K : ℕ) (A B : Type) :=
  A × Origin (Index K A B) × Origin (Index K A B)

variable {Ω A B : Type} {K : ℕ} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Labels Ω K A B)

noncomputable def ends (ω : Ω) := packets (path ω) (fun t => L.mark ω (.inr t))

noncomputable def portPath (i : A) := restrict (devicePort i) path

def portMarks (i : A) (ω : Ω) := L.mark ω ∘ devicePort i

noncomputable def row (ω : Ω) (i : A) : Row (K + 1) where
  base := Port.seed (portPath path i) (portMarks L i) (fun w => L.merge w i) ω
  last := ends path L ω (.inl i)

theorem terminal_eq (ω : Ω) (i : A) :
    Port.terminals (portPath path i) (portMarks L i) ω = ends path L ω := by
  funext r
  unfold Port.terminals ends packets
  apply congrArg packet
  funext u t
  simp only [stampAt, portPath, mem_restrict]
  rfl

noncomputable def scenario (c : Choice K A B) (ω : Ω) :=
  adjusted (row path L ω c.1).base (row path L ω c.1).last
    (residualAt (ends path L ω) c.2.1) (residualAt (ends path L ω) c.2.2)

def BadRows (ω : Ω) := ∃ c, (scenario path L c ω).Bad

theorem valid {ω : Ω} (ok : ¬ BadRows path L ω) (i : A) :
    (row path L ω i).Valid (ends path L ω) :=
  ⟨fun x y h => ok ⟨(i, x, y), h⟩, .inl i, rfl⟩

variable {ρ : Space K A B → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)
include hρ hp

theorem scenario_bound (c : Choice K A B) :
    Witnessed path ρ univ (fun ω => (scenario path L c ω).Bad) (cost q (K + 2)) := by
  let e := devicePort (K := K) (B := B) c.1
  have w := Port.one (portPath path c.1) (portMarks L c.1) (fun ω => L.merge ω c.1)
    (ρ := ρ ∘ e) (fun l => hρ _) (fun l => hp _) (.inl c.1) c.2.1 c.2.2
  refine (lift e w).mono (subset_univ _) ?_ le_rfl
  intro ω h
  simp only [Port.compare, terminal_eq]
  exact h

theorem rows_bound :
    Witnessed path ρ univ (BadRows path L) (Fintype.card (Choice K A B) * cost q (K + 2)) := by
  have w := Witnessed.biUnion hρ univ (fun c _ => scenario_bound path L hρ hp c)
  rw [sum_const, card_univ, nsmul_eq_mul] at w
  exact w.mono (subset_univ _) (fun _ ⟨c, hc⟩ => ⟨c, mem_univ _, hc⟩) le_rfl

end Ledger

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
