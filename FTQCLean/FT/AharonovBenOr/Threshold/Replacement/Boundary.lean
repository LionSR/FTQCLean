/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Clock
import FTQCLean.FT.AharonovBenOr.Network.Response.Masked

/-!
# A complete channel on each side of a cut

The span alone allows trace to be exchanged between the prefix and
the voter. At a sequential cut require both stages to be trace
preserving. The cut sits outside a parallel layer so no factorization
between the gates in a layer is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Net

variable {M : Device Q A B} {N : Device Q B C} {u : Net G J A B} {v : Net G J B C}
    {h k : J → Bool} {d e : Hardware G J}

structure Supports (d : Hardware G J) (h : J → Bool) (u : Net G J A B)
    (M : Device Q A B) : Prop where
  tp : M.IsTP
  mem : M.adjoint.map ∈ u.full d h

def Separate (d : Hardware G J) (h : J → Bool) :
    {A B : Ports} → Net G J A B → Device Q A B → Prop
  | _, _, .thenDo u v, M => ∃ X Y, Supports d h u X ∧ Supports d h v Y ∧ M = Y.comp X
  | _, _, .gate _ _, _ => True
  | _, _, .both _ _, _ => True
  | _, _, .wires _ _ _, _ => True

structure Accounts (d : Hardware G J) (h : J → Bool) (u : Net G J A B)
    (M : Device Q A B) : Prop extends Supports d h u M where
  stages : u.Separate d h M

theorem Supports.seq (hu : u.Supports d h M) (hv : v.Supports d h N) :
    (u.thenDo v).Accounts d h (N.comp M) := by
  have he : (N.comp M).adjoint.map = M.adjoint.map.comp N.adjoint.map :=
    LinearMap.ext (pull_comp _ _)
  exact ⟨⟨hv.tp.comp hu.tp, he.symm ▸ full_seq hu.mem hv.mem⟩, M, N, hu, hv, rfl⟩

theorem Supports.widen (hu : u.Supports d h M)
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map) :
    u.Supports e k M := ⟨hu.tp, full_widen hl he _ hu.mem⟩

theorem Accounts.widen (hu : u.Accounts d h M)
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map) :
    u.Accounts e k M := by
  refine ⟨hu.toSupports.widen hl he, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, Y, hx, hy, rfl⟩ := hu.stages
    exact ⟨X, Y, hx.widen hl he, hy.widen hl he, rfl⟩
  | _ => exact True.intro

theorem full_index {I : Type} (u : Net G J A B) (e : J → I) (a : I → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (e j) = b j) :
    (u.index e).full (G.intact _) a = u.full (G.intact _) b := by
  induction u with
  | gate j g => rw [index, full, full, he j (by simp [events])]; rfl
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, full, full, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, full, full, ih he]

theorem index_accounts (u : Net G J A B) (i : J → O) (a : O → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (i j) = b j)
    (hu : (u.index i).Accounts (G.intact O) a M) : u.Accounts (G.intact J) b M := by
  refine ⟨⟨hu.tp, by rw [← full_index u i a b he]; exact hu.mem⟩, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, Y, hx, hy, rfl⟩ := hu.stages
    refine ⟨X, Y, ⟨hx.tp, ?_⟩, ⟨hy.tp, ?_⟩, rfl⟩
    · rw [← full_index u i a b (fun j hj => he j (by simp [events, hj]))]
      exact hx.mem
    rw [← full_index v i a b (fun j hj => he j (by simp [events, hj]))]
    exact hy.mem
  | _ => exact True.intro

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
