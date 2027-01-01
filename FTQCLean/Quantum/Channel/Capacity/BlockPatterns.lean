/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.FlaggedMixtureConverse
import FTQCLean.Quantum.Channel.Capacity.IdentityBranch
import FTQCLean.Quantum.Code.ErasureRecovery

/-!
# Independent repetitions of a channel with an identity branch

The support of a fault pattern is a set of whole registers. On every
affected register the residual channel is arbitrary. The expansion
is an equality of maps on entangled inputs, with no flags appended.
-/

open Matrix Finset KrausFamily

namespace Capacity

variable {ι κ m : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype m] [DecidableEq m] {K : KrausFamily m m} {p : ℝ}

/-- Grouping the qubits in each row into a single symbol. -/
def groupRows (ι : Type) (e : (κ → F2) ≃ m) : (ι × κ → F2) ≃ (ι → m) :=
  (Equiv.curry ι κ F2).trans (Equiv.piCongrRight fun _ => e)

omit [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem supported_groupRows {A : Matrix (ι → m) (ι → m) ℂ} {E : Finset ι}
    (ha : IsSupportedOn (X := fun _ : ι => m) A E) (e : (κ → F2) ≃ m) :
    IsSupportedOn (X := fun _ : ι × κ => F2)
      (A.submatrix (groupRows ι e) (groupRows ι e)) (E ×ˢ univ) := by
  constructor
  · rintro x y ⟨⟨i, j⟩, hij, hne⟩
    refine ha.1 _ _ ⟨i, by simpa using hij, fun he => hne ?_⟩
    exact congrFun (e.injective he) j
  intro x y z w hx hy hxy hzw
  refine ha.2 _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · exact congrArg e (funext fun j => hx (i, j) (by simp [hi]))
  · exact congrArg e (funext fun j => hy (i, j) (by simp [hi]))
  · exact congrArg e (funext fun j => hxy (i, j) (by simp [hi]))
  exact congrArg e (funext fun j => hzw (i, j) (by simp [hi]))

omit [Fintype m] in
theorem pattern_support (L : KrausFamily m m) (E : Finset ι)
    (i : (patternChannel L (idFamily m) E).Index) :
    IsSupportedOn (X := fun _ : ι => m) ((patternChannel L (idFamily m) E).op i) E := by
  let T (j : ι) := if j ∈ E then L else idFamily m
  let B : ι → Matrix m m ℂ := fun j => (T j).op (i j)
  have h (j : ι) (hj : j ∉ E) : B j = 1 := by
    have he : T j = idFamily m := ite_eq_right hj
    have h₀ : ∀ k, (T j).op k = 1 := by rw [he]; exact fun _ => rfl
    exact h₀ _
  change IsSupportedOn (X := fun _ : ι => m) (piKron B) E
  have he : (fun j => if j ∈ E then B j else (1 : Matrix m m ℂ)) = B := by
    funext j
    by_cases hj : j ∈ E <;> simp [hj, h]
  exact he ▸ isSupportedOn_piKron_ite E B

theorem pattern_isTP (hk : K.IsTP) (E : Finset ι) : (patternChannel K (idFamily m) E).IsTP := by
  apply isTP_pi
  intro i
  split
  · exact hk
  exact isTP_idFamily

/-- Expand the unknown faults after bundling each row. The residual
channel can be chosen before the number of independent rows. -/
theorem IdentityBranch.patterns [Nonempty m] (hk : K.IsTP) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : IdentityBranch K.map (1 - p)) :
    ∃ L : KrausFamily m m, L.IsTP ∧
      ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (e : (κ → F2) ≃ m),
        ((KrausFamily.pi fun _ : ι => K).reindex (groupRows ι e) (groupRows ι e)).map =
          ∑ E : Finset ι, (erasureWeight p E : ℂ) •
            ((patternChannel L (idFamily m) E).reindex (groupRows ι e) (groupRows ι e)).map := by
  obtain ⟨_, L, hl, he⟩ := h.exists_residual hk
  rw [sub_sub_cancel] at he
  have hmap : K.map = (mix2 p L (idFamily m)).map := by
    rw [he, add_comm]
    refine LinearMap.ext fun ρ => ?_
    rw [map_mix2 hp hp', map_idFamily]
    rfl
  refine ⟨L, hl, ?_⟩
  intro ι κ _ _ _ _ e
  have hh : (KrausFamily.pi fun _ : ι => K).map =
      (KrausFamily.pi fun _ : ι => mix2 p L (idFamily m)).map :=
    KrausFamily.map_pi_congr fun _ => hmap
  ext ρ x y
  simp only [map_reindex_eq, hh, map_pi_mix2 hp hp', LinearMap.sum_apply, LinearMap.smul_apply,
    submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

end Capacity
