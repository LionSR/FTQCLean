/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Channel
import FTQCLean.FT.Noise.Models.SharedBath

/-!
# A single persistent environment through repeated extraction

Only the final bath index is resolved to form the channel. The support
proof tests individual matrix blocks, but all sums over intermediate
bath states are performed before taking a norm. This lets the same
process estimates handle finite quantum memory across all rounds.
-/

open Finset Matrix PersistentEnv AmplitudeMasks PermutationCat.Syndrome
open scoped Kronecker

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V L E Y X : Type} {r T : ℕ} {η : ℝ}
  [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

/-- A linear constraint on every time-ordered system trajectory
extends to the blocks of the joint system-environment evolution. -/
theorem envBlock_evolve
    (U : Fin T → Matrix (X × E) (X × E) ℂ) (A : Fin T → Matrix X X ℂ → Prop)
    (hu : ∀ t i j, A t (envBlock (U t) i j))
    {S : Submodule ℂ (Matrix X X ℂ)} (B C : Matrix X X ℂ)
    (h : ∀ M, (∀ t, A t (M t)) → B * evolve M * C ∈ S) (i j : E) :
    B * envBlock (evolve U) i j * C ∈ S := by
  induction T generalizing C i j with
  | zero =>
    have h' := h (fun _ => 1) (fun t => Fin.elim0 t)
    simp only [evolve, List.ofFn_zero, List.reverse_nil, List.prod_nil] at h' ⊢
    rw [← one_kronecker_one, envBlock_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    exact S.smul_mem _ h'
  | succ T ih =>
    rw [evolve_succ, envBlock_mul, Matrix.mul_sum, Finset.sum_mul]
    refine S.sum_mem fun k _ => ?_
    simp only [Matrix.mul_assoc]
    have hx := ih (fun t => U t.succ) (fun t => A t.succ) (fun t => hu t.succ)
      (envBlock (U 0) k j * C) (fun M hM => ?_) i k
    · simpa only [Matrix.mul_assoc] using hx
    · have he := h (Fin.cons (envBlock (U 0) k j) M) (by
        intro t
        cases t using Fin.cases with
        | zero => exact hu 0 k j
        | succ t => exact hM t)
      simpa only [evolve_succ, Fin.cons_zero, Fin.cons_succ, Matrix.mul_assoc] using he

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [Fintype L] [DecidableEq L] [Fintype Y]
  {C : CSSCode Q} {D : Design C J K V r}

namespace Process

/-- A process assembled from repeated instruments on data and a common
bath. The decoder sees the measured history alone. The bath starts
in any fixed normalized vector independent of the input and reference. -/
def ofMemory (ξ : E → ℂ) (hξ : star ξ ⬝ᵥ ξ = 1)
    (mark : Fin T × L → Site J K Q V r T)
    (read : (Fin T → Y) → Record J K V r T)
    (row : Fin T → (L → Mode) → Y → Joint Q E)
    (hs : ∀ t y, Expands (fun a => row t a y) η)
    (hp : ∀ t a v, MassBound (a = fun _ => .actual)
      (mass fun y => row t a y *ᵥ v) (star v ⬝ᵥ v))
    (hv : ∀ F y t i j, ((read y).round (F.image mark) t).allows D.p D.a D.b
      (envBlock (row t (fun l => pattern univ F (t, l)) (y t)) i j)) :
    Process D T (Fin T × L) ((Fin T → Y) × E) η where
  mark := mark
  read y := read y.1
  branch a y := exit ξ y.2 (evolve fun t => row t (fun i => a (t, i)) (y.1 t))
  split y l a ha :=
    (evolve_split (fun t m => row t m (y.1 t)) (fun t => hs t _) l a ha).map (exit ξ y.2)
  probability a v := by
    have h := series_bound row hp a (enter ξ v)
    rw [enter_norm hξ] at h
    exact (MassBound.of_eq (exit_mass ξ (fun y : Fin T → Y =>
      evolve (fun t => row t (fun i => a (t, i)) (y t))) v)).trans h
  valid F y s := by
    rw [exit_apply, Matrix.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply Submodule.smul_mem
    exact envBlock_evolve _ (fun t => ((read y.1).round (F.image mark) t).allows D.p D.a D.b)
      (hv F y.1) _ _ (fun _ h => D.response h s) _ _

end Process

end

end PermutationCat.Quantum
