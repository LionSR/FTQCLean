/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Readout

/-!
# Preserving joint faults when one letter occupies several wires

Grouping the entire pullback handles arbitrary correlations across
struck registers. The same permutation respects every temporal cut.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {L : Alphabet (words S Q)}

def gather : Pull Q (grid A S) (grid B S) →ₗ[ℂ] Pull (words S Q) A B where
  toFun M := (rebase (collect A S Q).symm (collect A S Q).symm).comp
    (M.comp (rebase (collect B S Q) (collect B S Q)))
  map_add' _ _ := by simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem gather_apply (M : Pull Q (grid A S) (grid B S)) (X : Act (words S Q) B B) :
    gather M X = blocks (M (X.submatrix (collect B S Q) (collect B S Q))) := rfl

theorem gather_pull (M : Device Q (grid A S) (grid B S)) :
    gather M.adjoint.map = (regroup M).adjoint.map := by
  apply LinearMap.ext
  intro X
  exact (pull_reindex M (collect A S Q).symm (collect B S Q).symm
    (X.submatrix (collect B S Q) (collect B S Q))).symm

theorem gather_both (M : Pull Q (grid A S) (grid B S)) (N : Pull Q (grid C S) (grid D S)) :
    gather (realign (splitGrid A C S) (splitGrid B D S) (pullPair M N)) =
      pullPair (gather M) (gather N) := by
  apply pull_ext
  intro X Y
  let U := X.submatrix (collect B S Q) (collect B S Q)
  let V := Y.submatrix (collect D S Q) (collect D S Q)
  rw [gather_apply]
  change blocks (realign _ (splitGrid B D S) (pullPair M N)
    (rename (splitGrid B D S) (splitGrid B D S) (beside U V))) = _
  rw [realign_eq, pullPair_apply, pullPair_apply]
  rfl

namespace Net

theorem unroll_full (h : J → Bool) (u : Net L J A B) :
    u.unroll.full (L.unroll.intact J) h ≤ (u.full (L.intact J) h).comap gather := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else Submodule.span ℂ {(L.unroll.gate g).adjoint.map}) ≤
      (if h j then (⊤ : PullSpace (words S Q) (L.input g) (L.output g))
        else Submodule.span ℂ {(L.gate g).adjoint.map}).comap gather
    split
    · simp only [Submodule.comap_top]
      exact le_refl (⊤ : PullSpace Q (grid (L.input g) S) (grid (L.output g) S))
    apply Submodule.span_le.mpr
    rintro _ rfl
    change gather (L.unroll.gate g).adjoint.map ∈ Submodule.span ℂ {(L.gate g).adjoint.map}
    exact Submodule.subset_span (Set.mem_singleton_iff.mpr
      (gather_pull (A := L.input g) (B := L.output g) (L.unroll.gate g)))
  | thenDo u v hu hv =>
    exact paired_le fun M hm N hn =>
      full_seq (L := gather M) (R := gather N) (hu hm) (hv hn)
  | both u v hu hv =>
    apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun M hm N hn => ?_
    simp only [Submodule.mem_comap]
    change gather (realign _ _ (pullPair M N)) ∈ (u.both v).full (L.intact J) h
    rw [gather_both]
    exact full_both (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact full_wires i o (L := gather M) (hu hm)

theorem unroll_supports {h : J → Bool} {u : Net L J A B}
    {M : Device Q (grid A S) (grid B S)} (hu : u.unroll.Supports (L.unroll.intact J) h M) :
    u.Supports (L.intact J) h (regroup M) :=
  ⟨hu.tp.reindex _ _, by rw [← gather_pull]; exact unroll_full _ _ hu.mem⟩

theorem unroll_accounts {h : J → Bool} {u : Net L J A B}
    {M : Device Q (grid A S) (grid B S)} (hu : u.unroll.Accounts (L.unroll.intact J) h M) :
    u.Accounts (L.intact J) h (regroup M) := by
  refine ⟨unroll_supports hu.toSupports, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, Y, hx, hy, rfl⟩ := hu.stages
    exact ⟨_, _, unroll_supports hx, unroll_supports hy, regroup_comp Y X⟩
  | _ => exact True.intro

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
