/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.CompressBoth
import FTQCLean.FT.AharonovBenOr.Network.Channel.PullTest
import FTQCLean.FT.AharonovBenOr.Network.Channel.Response

/-!
# Sparse linear terms and exact total mass

Every sparse response is a complex multiple of the ideal pullback
on the comparison subspace. The scalar is the tested total mass.
For a channel it is one. For a term annihilating identity it is zero.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {a : J → Labels m r} {u : Net G J A B}
  {T : Pull Q (region S r A) (region S r B)}

theorem Book.LocalRule.cross_sparse (h : P.LocalRule c.cut k) (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ (P.compile r u).response (flatten m r a)) :
    (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) ∈
      cross (u.path (fun _ => false)) := by
  refine cross_enclose _ _ ?_ ((Net.response_le _ _) ht)
  intro M hm i j
  have he : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact he ▸ h.recursive r u a M hm i j

theorem Book.LocalRule.pure_response (h : P.LocalRule c.cut k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : T ∈ (P.compile r u).response (flatten m r a)) :
    ∃ z : ℂ, (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • u.ideal.adjoint.map :=
  cross_pure u.ideal u.ideal_tp c.letter u.ideal_mem (u.simple_thin hu) (h.cross_sparse ha ht)

variable {v : Net G J start B} {L : Pull Q (region S r start) (region S r B)}

theorem closed_identity (Q : Ports) : (1 : Act Q start start).trace = 1 := by
  let : Unique (Wire start Q) :=
    ⟨⟨fun i => Empty.elim i⟩, fun _ => funext fun i => Empty.elim i⟩
  rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]

theorem Book.LocalRule.pure_mass (h : P.LocalRule c.cut k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hl : L ∈ (P.compile r v).response (flatten m r a))
    (M : Act Q B B) :
    (L ((c.unpack r B).adjoint.map M)).trace =
      (L 1).trace * (v.ideal.adjoint.map M).trace := by
  obtain ⟨z, hz⟩ := h.pure_response hv ha hl
  have he (N : Act Q B B) :
      (L ((c.unpack r B).adjoint.map N)).trace = z * (v.ideal.adjoint.map N).trace := by
    have hs := LinearMap.congr_fun hz N
    rw [← closed_trace c r, ← smul_eq_mul, ← Matrix.trace_smul]
    exact congrArg Matrix.trace hs
  have hh := he 1
  rw [pull_one _ (c.unpack_tp r B), pull_one _ v.ideal_tp, closed_identity, mul_one] at hh
  rw [hh, he]

open SupportedChannel

theorem Book.LocalRule.pure_test [DecidableEq O] (h : P.LocalRule c.cut k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hl : L ∈ (P.compile r v).response (flatten m r a))
    (f : Wire B Q → O) (o : O) :
    (L (test (f ∘ c.outcome r B) o)).trace = (L 1).trace * mass f (v.ideal.map 1) o := by
  rw [← c.outcome_test, h.pure_mass hv ha hl, trace_dual]

end

end FTQCLean.AharonovBenOr.LevelReduction
