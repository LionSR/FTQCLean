/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Follow

/-!
# Trace preservation at an independent quantum output or a measured terminal cut
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) [DecidableEq J] [Fintype J] [Nonempty S]
    (u : Net G J C (grid Q S)) (hg : G.Bounded w) (hu : u.events.Nodup)
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

theorem supported (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    {K : Device Q (side (grid z.pins S) C) B}
    (hk : (run z u v).Supports ((menu G x).intact _) h K) :
    (chosenRun u x b v).Supports (G.intact J) (fun j => decide (j ∈ project z u hg hu F))
      (K.comp (feed C (z.coding S b))) := by
  refine ⟨hk.tp.comp (feed_tp _ _), ?_⟩
  have he : (K.comp (feed C (z.coding S b))).adjoint.map =
      (feed C (z.coding S b)).adjoint.map.comp K.adjoint.map :=
    LinearMap.ext (pull_comp _ _)
  rw [he, feed_pull]
  exact run_full z u hg hu b hd v hk.mem

def finished (v : Net G J (grid Q S) B) (a : Net G J B R) :=
  (run z u v).thenDo (continueOn z S a)

theorem measured (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    (a : Net G J B R) {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).Accounts ((menu G x).intact _) h K) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts
      (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) M ∧
        ∀ ρ, M.map ρ = K.map ((feed C (z.coding S b)).map ρ) := by
  obtain ⟨X, Y, hx, hy, rfl⟩ := hk.stages
  have hy' : a.Supports (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) Y :=
    ⟨hy.tp, follow z u hg hu hd a hy.mem⟩
  refine ⟨_, (supported z u hg hu b hd v hx).seq hy', fun ρ => ?_⟩
  rw [KrausFamily.map_comp, KrausFamily.map_comp, KrausFamily.map_comp]

theorem measured_basis (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B)
    (a : Net G J B R) {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).Accounts ((menu G x).intact _) h K) (y : Wire C Q) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts
      (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) M ∧
        M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  obtain ⟨M, hm, he⟩ := measured z u hg hu b hd v a hk
  exact ⟨M, hm, (he _).trans (congrArg K.map (feed_density _ _))⟩

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
