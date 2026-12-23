/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumResponse
import FTQCLean.FT.AharonovBenOr.Computation.Book.VisibleChannel

/-!
# Exact output for arbitrary local replacements on good paths
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

variable [Finite O] [DecidableEq O] {h : J → Bool}

theorem Observes.replaced (hw : Observes w u h D g)
    (d : Hardware G J) (z : O) :
    ((w.finish u).run h d).adjoint.map (test g z) = (u.run h d).adjoint.map (D z) := by
  have hf := cross_pull (u.run h d) (u.run_mem h d)
  rcases w with ⟨_ | t, e⟩
  · exact hw.pull_complete (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hf z
  change ((t.run h d).comp (u.run h d)).adjoint.map (test g z) = _
  rw [pull_comp]
  exact hw.pull_complete (cross_pull (t.run h d) (t.run_mem h d)) (pull_one _ (t.run_tp h d)) hf z

variable [Nonempty S] {C : Companion G}

theorem Corrects.sparse_replaced [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {u : Net G J start B} (hu : Completed C u) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) (d : Hardware G (sites m r J)) :
    let w := (Terminal.root G e).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((w.finish b).run (flatten m r a) d).map 1) = u.expected f := by
  intro w b
  have hw := sparse_observation hc hr hk hp hd u e f ha
  have he := hc.replaced_channel hr (by omega : ρ ≤ q) hp hu ha d
  funext z
  rw [born, Net.expected, born, ← he, decodedRun, KrausFamily.map_comp,
    KrausFamily.map_comp, repeated_closed, ← KrausFamily.map_comp, trace_dual,
    trace_dual, pull_comp, hw.replaced]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
