/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Buffered

/-!
# Tiling an open array by independent inner tests

Each block uses only trigger starts whose entire window lies in that
block. All other triggers can hit only its pessimistically erased ends.
The resulting sparse code also tolerates erasure of the two ends of
the entire array.
-/

open Finset PatternLoss GallagerOuter

namespace HazardLoss.Line

variable {γ : Type} [Fintype γ] {n m w r : ℕ} {p R δ : ℝ}

private theorem row_fits (h : Fintype.card γ * m ≤ n) (i : γ) :
    (Fintype.equivFin γ i).val * m + m ≤ n := by
  have h' := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Fintype.equivFin γ i).isLt)
  rw [Nat.succ_mul] at h'
  exact h'.trans h

/-- Consecutive rows with stride m, keeping only the starts of full windows.
For w=1 this places the physical sites. -/
noncomputable def rowStarts (h : Fintype.card γ * m ≤ n) (hw : 0 < w) :
    γ × Fin (m + 1 - w) ↪ Fin (n + 1 - w) where
  toFun a := ⟨(Fintype.equivFin γ a.1).val * m + a.2.val, by
    have := row_fits h a.1
    omega⟩
  inj' := by
    have sep {i j : γ} (hij : Fintype.equivFin γ i < Fintype.equivFin γ j)
        (a b : Fin (m + 1 - w)) :
        (Fintype.equivFin γ i).val * m + a.val < (Fintype.equivFin γ j).val * m + b.val := by
      have h' := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
      rw [Nat.succ_mul] at h'
      omega
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hh := congrArg Fin.val he
    dsimp only at hh
    rcases lt_trichotomy (Fintype.equivFin γ i) (Fintype.equivFin γ j) with hl | he | hg
    · exact absurd hh (sep hl a b).ne
    · obtain rfl := (Fintype.equivFin γ).injective he
      exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hh))
    exact absurd hh.symm (sep hg b a).ne

/-- Cross-boundary triggers are absorbed by the pessimistic flags.
Even the physical array can have both ends erased. -/
theorem row_buffered (h : Fintype.card γ * m ≤ n) (hw : 0 < w)
    (A : Finset (Fin (n + 1 - w))) (i : γ) :
    (univ.filter fun j : Fin m => rowStarts h (by decide : 0 < 1) (i, j) ∈ buffered n w A) ⊆
      buffered m w (univ.filter fun j => rowStarts h hw (i, j) ∈ A) := by
  intro j hj
  refine mem_union.mpr (or_iff_not_imp_right.mpr fun hn => ?_)
  have hmid := mem_interior.mp (not_not.mp (mt mem_compl.mpr hn))
  have hfit := row_fits h i
  let z := (Fintype.equivFin γ i).val * m
  have hval : (rowStarts h (by decide : 0 < 1) (i, j)).val = z + j.val := rfl
  change z + m ≤ n at hfit
  obtain h' | h' := mem_union.mp (mem_filter.mp hj).2
  · obtain ⟨a, ha, hwin⟩ := (mem_lost _).mp h'
    rw [mem_window, hval] at hwin
    let k : Fin (m + 1 - w) := ⟨a.val - z, by omega⟩
    have hk : k.val = a.val - z := rfl
    have he : rowStarts h hw (i, k) = a := by
      apply Fin.ext
      change z + k.val = a.val
      omega
    exact (mem_lost _).mpr ⟨k, mem_filter.mpr ⟨mem_univ _, he.symm ▸ ha⟩,
      mem_window.mpr (by omega)⟩
  exact absurd (mem_interior.mpr (by rw [hval]; omega)) (mem_compl.mp h')

/-- A single reliable inner block gives sparse codes for every sufficiently
large physical length. The rate cost beyond the inner block is at most 28/r. -/
theorem sparse_of_inner (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 14 ≤ r) (hm : 0 < m) (hδ : 28 < δ * r)
    {T : StabCode (Fin m)} (hk : (R + δ) * m ≤ T.numLogical)
    (he : erasureFailure (buffered m w) T (faultWeight fun _ => p) ≤ blockBudget r) :
    SparseRate (fun n => buffered n w) (fun _ => faultWeight fun _ => p)
      (2 * r * m) (fun n => Real.sqrt n) R := by
  refine sparse_rate_of_blocks hr hm _ _ (fun _ _ => hp) (fun _ _ => hp')
    (buffered m w) ?_ (outer_rate_margin hr hm hδ hk)
  intro n t hfit
  have h : Fintype.card (Sites r t) * m ≤ n := by
    rwa [card_sites, Nat.mul_right_comm]
  exact ⟨rowStarts h (by decide : 0 < 1), rowStarts h hw, row_buffered h hw, fun _ => he⟩

end HazardLoss.Line
