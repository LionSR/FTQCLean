/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Fold

/-!
# Observable guarantee for all slices of the decoder

A correction that is globally optimal for one record can be used
at that record in an auxiliary minimum-weight decoder. This permits
reuse of the cluster-halving theorem without an assumption about ties
or an assertion of minimum weight on bad inputs.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

theorem Optimal.realize {y : J → F2} {g : V → F2} (opt : Optimal P y g) :
    ∃ D : Decoder P, D.IsMinWeight ∧ D.decode y = g := by
  classical
  let D : Decoder P := ⟨fun r => if r = y then g else P.minWeightDecoder.decode r⟩
  refine ⟨D, ⟨?_, ?_⟩, by simp [D]⟩
  · intro f
    by_cases h : P.H *ᵥ f = y
    · simp [D, h, opt.1]
    simpa [D, h] using P.isMinWeight_minWeightDecoder.1 f
  intro f e he
  by_cases h : P.H *ᵥ f = y
  · simpa [D, h] using opt.2 e (he.trans h)
  simpa [D, h] using P.isMinWeight_minWeightDecoder.2 f e he

variable [DecidableEq V] {b d : ℕ} {f : V → F2}

theorem Dense.weaken (h : Dense P b f) (le : d ≤ b) : Dense P d f := by
  obtain ⟨C, hc, rest⟩ := h
  exact ⟨C, le.trans hc, rest⟩

namespace Band

variable (B : Band P)

noncomputable def decoder (b : ℕ) : Decoder P := ⟨B.decode b⟩

theorem correct (dist : P.DistGE d) (look : d ≤ b) (sparse : ¬ Dense P d f) :
    P.H *ᵥ B.decode b (P.H *ᵥ f) = P.H *ᵥ f ∧
      P.L *ᵥ (f + B.decode b (P.H *ᵥ f)) = 0 := by
  have opt := B.optimal (b := b) (f := f) (fun h => sparse (h.weaken look))
  refine ⟨opt.1, ?_⟩
  obtain ⟨D, good, e⟩ := opt.realize
  rw [← e]
  by_contra bad
  obtain ⟨C, size, conn, half⟩ := good.isClusterHalving.exists_halfFaulty_cluster_of_fail dist bad
  exact sparse ⟨C, size, conn, by omega⟩

end Band

end SurfaceComputation.Window
