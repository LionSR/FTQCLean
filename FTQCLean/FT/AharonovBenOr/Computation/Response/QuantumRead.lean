/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.FilteredTest
import FTQCLean.FT.AharonovBenOr.Computation.Response.InitialFit
import FTQCLean.FT.AharonovBenOr.Network.Read.Joint

/-!
# A quantum observable and its physically decoded classical result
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

structure Observes (w : Terminal G J B) (u : Net G J A B) (a : J → Bool)
    (D : O → Act Q B B) (g : Wire B Q → O) : Prop where
  resolves : ∀ [Fintype O], ∑ z, D z = 1
  ready : (∀ z, StableTest (u.path a) (D z)) ∨ ∀ j, a j = false
  report : ∀ z x, Populated (w.emerge a (filtered (D z) (u.path a))) x →
    ∀ y, Off (a ∘ w.marks) x y → g y = z

theorem initial_test [DecidableEq O] (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Bool} (ha : ∀ j, a j = false) :
    Observes (Terminal.root G e) u a (test f) f := by
  refine ⟨?_, Or.inr ha, (Terminal.initial u e f ha).report⟩
  intro _
  simpa only [Matrix.mul_one] using test_resolution f (1 : Act Q B B)

theorem Observes.step [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {a : J × Fin m → Bool} (hu : Observes w u (Book.promote k a) D g) :
    Observes (w.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := ready_fit hp a u D hu.ready
  refine ⟨?_, Or.inl (fun z => hc.stable_test hr hk e (he z)), ?_⟩
  · intro _
    rw [← map_sum, hu.resolves, pull_one _ (hr.compare_tp _)]
  intro z x hx y hy
  have hf := hc.filter_fit hr (by omega : ρ ≤ q) e (he z)
  obtain ⟨b, hb, ho⟩ := read_panel (v := w) hp hd hf hx hy
  exact hu.report z b hb _ ho

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
