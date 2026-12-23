/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Turns
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFeedbackCircuit

/-!
# Isolating addressed primitive gates

A selected one-, two- or three-port gate runs concurrently with
independent idle occurrences on the entire complement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] {L : Layout (fieldPorts p) X}

abbrev Unused (e : L.ports ↪ I) := {i : I // i ∉ Set.range e}

local instance decRange (e : L.ports ↪ I) : DecidablePred (· ∈ Set.range e) :=
  fun i => inferInstanceAs (Decidable (∃ x, e x = i))

def joinPorts (e : L.ports ↪ I) : L.ports ⊕ Unused e ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

omit [DecidableEq I] in
theorem unused (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    Nonempty (Unused e) := by
  by_contra hn
  apply h.not_ge
  apply Fintype.card_le_of_surjective e
  intro i
  exact by_contra fun hi => hn ⟨⟨i, hi⟩⟩

def focus (e : L.ports ↪ I) : Wiring (Wₚ I) (L.pair (Wₚ (Unused e))) where
  ports := joinPorts e
  basis := (Equiv.arrowCongr (joinPorts e).symm (Equiv.refl κ)).trans
    (L.pair (Wₚ (Unused e))).unpack
  law x i := (congrFun ((L.pair (Wₚ (Unused e))).unpack.symm_apply_apply
    (fun j => x (joinPorts e j))) i).symm

theorem focus_basis (e : L.ports ↪ I) (x : I → κ) :
    (focus e).basis x = (L.unpack fun i => x (e i), fun i => x i.val) := rfl

def addressed (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    Program G₁ (Wₚ I) (Wₚ I) :=
  letI := unused e h
  (u.par (hold (Wₚ (Unused e))) (hu.trans (hold_time _).symm)).route (focus e) (focus e)

theorem fwd [DecidableEq X] (u : Equiv.Perm X) (x y : X) :
    forwardMatrix u x y = if x = u y then 1 else 0 := by
  simp only [forward_entry, u.symm_apply_eq]

theorem addressed_exact [DecidableEq X] (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I)
    (a : Equiv.Perm X) (b : Equiv.Perm (I → κ)) (ha : u.Exact (forwardMatrix a))
    (hb : ∀ x, (focus e).basis (b x) =
      (a ((focus e).basis x).1, ((focus e).basis x).2)) :
    (addressed u hu e h).Exact (forwardMatrix b) := by
  have := unused e h
  intro T ht
  obtain ⟨A, he, rfl⟩ := Program.route_act ht
  rw [ha.par (hold_exact _) _ _ he]
  ext x y
  have iffxy := (show (focus e).basis x = (focus e).basis (b y) ↔ x = b y from
    (focus e).basis.injective.eq_iff)
  rw [hb, Prod.ext_iff] at iffxy
  simp [Matrix.kroneckerMap_apply, fwd, Matrix.one_apply, ← iffxy, ite_and]
  split_ifs <;> rfl

end

end FTQCLean.AharonovBenOr.PolynomialMachine
