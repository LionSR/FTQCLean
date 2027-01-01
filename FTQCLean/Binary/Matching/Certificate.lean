/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Dual

/-!
# Checking an externally routed minimum-cost perfect matching

Edges have labels, rational weights and optional endpoints. A route gives
its starting vertex and the label and arrival vertex of every step. One
potential row per defect lower-bounds the costs of paths out of that defect.
A component colouring may separate unreachable pairs. The checker verifies
that every active edge preserves the colouring.
-/

namespace MatchingCertificate

variable {V E : Type*}

structure Graph (V E : Type*) where
  ends : E → Option (V × V)
  weight : E → ℚ

def Graph.Step (g : Graph V E) (e : E) (u v : V) : Prop :=
  g.ends e = some (u,v) ∨ g.ends e = some (v,u)

instance [DecidableEq V] (g : Graph V E) (e : E) (u v : V) : Decidable (g.Step e u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

structure Route (V E : Type*) where
  ends : V × V
  steps : List (E × V)

def Graph.cost (g : Graph V E) (steps : List (E × V)) : ℚ := (steps.map (g.weight ·.1)).sum

def Graph.follows [DecidableEq V] (g : Graph V E) (v : V) : V → List (E × V) → Bool
  | u, [] => decide (u = v)
  | u, (e,z) :: rest => decide (g.Step e u z) && g.follows v z rest

/-- A solver supplies a partition constant along edges and one rational potential row
per defect. Array or table lookup can implement the function fields. -/
structure Certificate (V E : Type*) where
  routes : List (Route V E)
  dual : Dual V
  component : V → ℕ
  potential : V → V → ℚ

def Certificate.primal (c : Certificate V E) (g : Graph V E) : ℚ :=
  (c.routes.map (fun r => g.cost r.steps)).sum

variable [DecidableEq V]

def Certificate.edgeOK (c : Certificate V E) (D : Finset V) (w : ℚ) (p : V × V) : Bool :=
  decide (c.component p.1 = c.component p.2 ∧ ∀ r ∈ D,
    c.potential r p.2 ≤ c.potential r p.1 + w ∧ c.potential r p.1 ≤ c.potential r p.2 + w)

/-- Every comparison uses exact rationals. Unused edge labels may have no endpoints. -/
def check [Fintype E] (g : Graph V E) (D : Finset V) (c : Certificate V E) : Bool :=
  decide (Covers D Route.ends c.routes ∧ c.dual.validCuts D ∧
    (∀ e, (g.ends e).all (c.edgeOK D (g.weight e)) = true) ∧
    (∀ a ∈ D, ∀ b ∈ D, a ≠ b → c.component a = c.component b →
      c.dual.bound a b ≤ c.potential a b - c.potential a a) ∧
    (∀ r ∈ c.routes, g.follows r.ends.2 r.ends.1 r.steps = true ∧
      g.cost r.steps = c.potential r.ends.1 r.ends.2 - c.potential r.ends.1 r.ends.1) ∧
    c.primal g = c.dual.objective D)

variable [Fintype E] {g : Graph V E} {D : Finset V} {c : Certificate V E}

theorem cover (ok : check g D c = true) : Covers D Route.ends c.routes :=
  (of_decide_eq_true ok).1

theorem routes_fit (ok : check g D c = true) {p : Route V E} (hp : p ∈ c.routes) :
    g.follows p.ends.2 p.ends.1 p.steps = true ∧
    g.cost p.steps = c.potential p.ends.1 p.ends.2 - c.potential p.ends.1 p.ends.1 :=
  (of_decide_eq_true ok).2.2.2.2.1 p hp

theorem edge_bound (ok : check g D c = true) {r u v e} (hr : r ∈ D) (step : g.Step e u v) :
    c.component u = c.component v ∧ c.potential r v ≤ c.potential r u + g.weight e := by
  have h := (of_decide_eq_true ok).2.2.1 e
  rcases step with k | k <;> rw [k] at h
  · obtain ⟨col,rows⟩ := of_decide_eq_true h
    exact ⟨col,(rows _ hr).1⟩
  · obtain ⟨col,rows⟩ := of_decide_eq_true h
    exact ⟨col.symm,(rows _ hr).2⟩

theorem path_bound (ok : check g D c = true) {r u v} (hr : r ∈ D) {xs : List (E × V)}
    (walk : g.follows v u xs = true) :
    c.component u = c.component v ∧ c.potential r v ≤ c.potential r u + g.cost xs := by
  induction xs generalizing u with
  | nil =>
    have eq : u = v := of_decide_eq_true walk
    simp [eq,Graph.cost]
  | cons hop xs ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp walk
    obtain ⟨a,ha⟩ := edge_bound ok hr (of_decide_eq_true step)
    obtain ⟨b,hb⟩ := ih tail
    refine ⟨a.trans b,?_⟩
    change _ ≤ _ + (g.weight hop.1 + g.cost xs)
    linarith

/-- Each proposed route has the minimum cost for its endpoints. -/
theorem shortest (ok : check g D c = true) {p : Route V E} (hp : p ∈ c.routes)
    {xs : List (E × V)} (walk : g.follows p.ends.2 p.ends.1 xs = true) :
    g.cost p.steps ≤ g.cost xs := by
  have h := (path_bound ok ((cover ok).pair hp).1 walk).2
  rw [(routes_fit ok hp).2]
  linarith

/-- Global weak duality for any full endpoint cover. This form also accepts
competitors presented in a different path representation. -/
theorem lower_bound {P : Type*} (ok : check g D c = true) (ps : List P) (ends : P → V × V)
    (charge : P → ℚ) (fit : Covers D ends ps) (bound : ∀ p ∈ ps,
      c.component (ends p).1 = c.component (ends p).2 ∧
      c.potential (ends p).1 (ends p).2 - c.potential (ends p).1 (ends p).1 ≤ charge p) :
    c.primal g ≤ (ps.map charge).sum := by
  obtain ⟨_,valid,_,pairs,_,eq⟩ := of_decide_eq_true ok
  rw [eq]
  apply (objective_le fit c.dual valid).trans
  apply List.sum_le_sum
  intro p hp
  obtain ⟨ha,hb,ne⟩ := fit.pair hp
  obtain ⟨col,le⟩ := bound p hp
  exact (pairs _ ha _ hb ne col).trans le

theorem optimal (ok : check g D c = true) (ps : List (Route V E)) (fit : Covers D Route.ends ps)
    (paths : ∀ p ∈ ps, g.follows p.ends.2 p.ends.1 p.steps = true) :
    c.primal g ≤ (ps.map fun p => g.cost p.steps).sum := by
  apply lower_bound ok ps Route.ends _ fit
  intro p hp
  obtain ⟨col,le⟩ := path_bound ok (fit.pair hp).1 (paths p hp)
  exact ⟨col,by linarith⟩

end MatchingCertificate
