/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneBoundaryOwnership
import FTQCLean.FT.Threshold.SteaneScheduleCut
import FTQCLean.Machine.Schedule

/-!
# Scheduling the boundary rows of retained ECs

The candidate edge set allows the physical branch to supply its nontrivial
rows and its spectator rows separately. Only bad-to-good edges are eligible.
Membership in the bad set is computed from the original physical fault path.
-/

open Finset ExRecWiring
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.Wiring.Schedule

variable {E : Type*} [DecidableEq E] {n : ℕ} (s : Schedule E n)

private def eligible (B : Finset (Fin n)) : Link n → Bool
  | .shared p j _ => decide (p ∈ B ∧ j ∉ B)
  | _ => false

/-- Gate-time intervals for the actual retained ECs whose rows change placement. -/
def boundaries (Φ : Finset (Site E n)) (edges : Finset E) : Intervals E n where
  selected := edges.filter fun e => eligible (bad s.wire Φ) (s.wire e)
  source e := ((s.wire e).source.map Fin.val).getD n
  target e := ((s.wire e).target.map Fin.val).getD n
  ordered e he := by
    obtain ⟨_, he⟩ := mem_filter.mp he
    cases h : s.wire e with
    | shared p j later => exact later
    | initial | terminal => simp [h, eligible] at he
  bounded e he := by
    obtain ⟨_, he⟩ := mem_filter.mp he
    cases h : s.wire e with
    | shared p j _ => exact j.isLt
    | initial | terminal => simp [h, eligible] at he

theorem boundary_endpoints {Φ : Finset (Site E n)} {edges : Finset E} {e : E}
    (he : e ∈ (s.boundaries Φ edges).selected) :
    ∃ (p j : Fin n) (later : p < j), s.wire e = .shared p j later ∧
      p ∈ bad s.wire Φ ∧ j ∉ bad s.wire Φ ∧
      (s.boundaries Φ edges).source e = p.val ∧ (s.boundaries Φ edges).target e = j.val ∧
      e ∈ (s.ports p).outputs ∧ e ∈ (s.ports j).inputs ∧
      ∀ a : Address, owner s.wire (bad s.wire Φ) (.inl (e,a) : Site E n) = p := by
  obtain ⟨_, he⟩ := mem_filter.mp he
  cases h : s.wire e with
  | initial | terminal => simp [h, eligible] at he
  | shared p j lt =>
    obtain ⟨hp, hj⟩ : p ∈ bad s.wire Φ ∧ j ∉ bad s.wire Φ := by simpa [eligible, h] using he
    exact ⟨p, j, lt, rfl, hp, hj, by simp [boundaries, h, Link.source],
      by simp [boundaries, h, Link.target], (s.output_iff p e).mpr (by simp [h, Link.source]),
      (s.input_iff j e).mpr (by simp [h, Link.target]), fun a => by simp [owner, h, Link.owner, hj]⟩

theorem no_good_source {Φ : Finset (Site E n)} (edges : Finset E) {i : Fin n}
    (hi : i ∉ bad s.wire Φ) : (s.boundaries Φ edges).outgoing i.val = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨mem, time⟩ := mem_filter.mp he
  obtain ⟨p, _, _, _, hp, _, src, _⟩ := s.boundary_endpoints mem
  exact hi (Fin.ext (src.symm.trans time) ▸ hp)

/-- After transport every unflagged site retains its specified bare gate. -/
theorem unflagged_gate {M : Type*} [Monoid M] {Φ : Finset (Site E n)} {edges : Finset E}
    {D : E → M} {G : Fin n → M} (h : (s.boundaries Φ edges).Compatible D G)
    {i : Fin n} (hi : i ∉ bad s.wire Φ) : h.give i.val * G i = G i := by
  rw [h.give_empty (s.no_good_source edges hi), one_mul]

/-- A support criterion for an arbitrary number of data, syndrome and memory registers.
Both sets of disjointness tests are on the entire joint register. References can
be entangled with any active register. -/
theorem joint_compatible {Q : Type*} [Fintype Q] [DecidableEq Q] {X : Q → Type*}
    [∀ q, Fintype (X q)] [∀ q, DecidableEq (X q)] (Φ : Finset (Site E n)) (edges : Finset E)
    (D : E → Matrix (∀ q, X q) (∀ q, X q) ℂ) (G : Fin n → Matrix (∀ q, X q) (∀ q, X q) ℂ)
    (wireSupport : E → Finset Q) (gateSupport : Fin n → Finset Q)
    (wireLocal : ∀ e, ManyBody.IsSupportedOn (D e) (wireSupport e))
    (gateLocal : ∀ i, ManyBody.IsSupportedOn (G i) (gateSupport i))
    (separate : ∀ k, ((s.boundaries Φ edges).pending k : Set E).Pairwise
      (fun e f => Disjoint (wireSupport e) (wireSupport f)))
    (passes : ∀ i e, e ∈ (s.boundaries Φ edges).through i.val →
      Disjoint (gateSupport i) (wireSupport e)) : (s.boundaries Φ edges).Compatible D G where
  together k _ he _ hf ne := (wireLocal _).commute_of_disjoint (wireLocal _) (separate k he hf ne)
  passes i e he := (gateLocal i).commute_of_disjoint (wireLocal e) (passes i e he)

end Steane713.Syndrome.Wiring.Schedule
