/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Point

/-!
# Two comparisons across the change of local dimension
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable [DecidableEq J] [DecidableEq O]

/-- Comparison with the ideal computation uses the compressed map.
The terminal is compared on the large alphabet so that leakage through
the handoff remains in the same execution. -/
structure Probe (a : Adapter Q T) (u : Net G J C B) (v : Net G J B B) (D : Device Q B F)
    (x : Wire C Q) (f : Wire F Q → O) (g : Wire B Q → O) (ideal : O → ℝ)
    (first last : Finset J → Prop) : Prop where
  compare : ∀ E, first E → ∀ L ∈ u.full (G.intact J) (fun j => decide (j ∈ E)),
    L 1 x x = 1 → ∀ z, (L (D.adjoint.map (test f z)) x x).re = ideal z
  read : ∀ E, last E →
    ∀ L ∈ (u.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ E)),
    ∀ M ∈ (v.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ E)),
      M 1 = 1 → ∀ z, L (M (test (g ∘ a.output) z)) =
        L ((a.unpack _).adjoint.map (D.adjoint.map (test f z)))

variable {a : Adapter Q (words E T)} {u : Net G J C B} {d' : Net G J B B} {D : Device Q B F}
    {x : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

theorem Probe.digits (h : Probe a u d' D x f g ideal first last)
    (p : InputMap.Plan T (grid C E)) (y : Wire (grid C E) T)
    (hy : InputMap.value p y = a.load x) :
    Trial ((a.expand u).primeInputs p) ((a.expand d').primeInputs none) (repack a D)
      y (f ∘ a.read) (g ∘ a.read) ideal first last := by
  constructor
  · intro E he X hx
    obtain ⟨M, hM, _, hm, h₁⟩ := lifted a u _ p y x hy hx
    rw [repack_born]
    funext z
    have hc := h.compare E he _ hm h₁ z
    rw [a.lowerPull_apply, a.pack_pull] at hc
    exact (extract_at a D x f y hM z).trans hc
  intro E he X Y hx hy'
  obtain ⟨M, hM, hm, _⟩ := lifted a u _ p y x hy hx
  obtain ⟨hn, h₁⟩ := later a d' _ hy'
  rw [← KrausFamily.map_comp, matched_outcome a x g y (matched_extend a x y hM Y),
    gather_chain, repack_born]
  funext z
  rw [Point.outcome, LinearMap.comp_apply, h.read E he _ hm _ hn h₁, extract_at a D x f y hM]

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
