/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.ExtendBlocks

/-!
# Measured output on the visible wires

The comparison is an equality of actual Born laws at each physical
record. No part of the comparison circuit is present in that law.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable [DecidableEq O]

def project (i : A → B) (f : Wire A Q → O) (x : Wire B Q) : O := f (x ∘ i)

theorem Link.born {o : B → D} {L : Device Q A B} {R : Device Q A D} (h : Link id o L R)
    (f : Wire B Q → O) (ρ : Act Q A A) :
    SupportedChannel.born (project o f) (R.map ρ) = SupportedChannel.born f (L.map ρ) := by
  funext t
  have he : SupportedChannel.test (project o f) t = expose o (SupportedChannel.test f t) := by
    rw [SupportedChannel.test, SupportedChannel.test, expose_diagonal]
    rfl
  rw [SupportedChannel.born, SupportedChannel.born, ← SupportedChannel.trace_test,
    ← SupportedChannel.trace_test, Matrix.trace_mul_comm _ (R.map ρ),
    Matrix.trace_mul_comm _ (L.map ρ), R.trace_map_mul, L.trace_map_mul, he, h, expose_id]

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
  {o : B → D} {u : Net G J start B} {v : Net G J start D}

theorem Extension.expected (h : Extension id o u v) (f : Wire B Q → O) :
    v.expected (project o f) = u.expected f :=
  (h.run (fun _ => false) (G.intact J)).born f 1

theorem Extension.output (h : Extension id o u v) (P : Book G S m) (c : Coding Q S)
    (r : ℕ) (f : Wire B Q → O) (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    P.output c r v (project o f) a d = P.output c r u f a d := by
  have he := (h.compile P r).run (flatten m r a) d
  rw [regionMap_id] at he
  have hf : project o f ∘ c.outcome r D = project (regionMap S r o) (f ∘ c.outcome r B) := by
    funext x
    change _ = f (c.outcome r B (x ∘ regionMap S r o))
    rw [c.outcome_regionMap]
    rfl
  rw [Book.output, Book.output, hf]
  exact he.born _ 1

theorem Book.LocalRule.output_of_extension (h : P.LocalRule c.cut k)
    (e : Extension id o u v) (hp : v.Simple) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  rw [← e.output, h.output_eq v hp (project o f) a d ha, e.expected]

end

end FTQCLean.AharonovBenOr.LevelReduction
