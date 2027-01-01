/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Merge

/-!
# Patch Z frame for X readout of the open ZZ seam

The prefix of the bridge bits starts at zero at the first seam row.
Its discrete difference across each bridge is that bridge's outcome.
Applying this prefix on both facing patch columns removes the
basis-dependent phase introduced by the physical split.
-/

open Finset Matrix

namespace LatticeSurgery.Seam.Split

variable {m : ℕ}

/-- Prefix before row r, with value zero at the first open end. -/
def prefixParity (t : Fin m → F2) (r : Row m) : F2 := ∑ i with i.val < r.val, t i

@[simp] theorem prefix_zero (t : Fin m → F2) : prefixParity t 0 = 0 := by simp [prefixParity]

/-- The prefix parity is additive. -/
theorem prefixParity_add (t u : Fin m → F2) :
    prefixParity (t + u) = prefixParity t + prefixParity u := by
  funext r
  simp [prefixParity, sum_add_distrib]

theorem prefix_step (t : Fin m → F2) (i : Fin m) :
    prefixParity t i.succ = prefixParity t i.castSucc + t i := by
  have h : univ.filter (fun j : Fin m => j.val < i.succ.val) =
      insert i (univ.filter fun j : Fin m => j.val < i.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_succ,Fin.ext_iff]
    omega
  unfold prefixParity
  rw [h,sum_insert (by simp)]
  exact add_comm ..

theorem gradient (t : Fin m → F2) : openRepCheck m *ᵥ prefixParity t = t := by
  funext i
  rw [openRepCheck_mulVec_apply,prefix_step,← add_assoc,F2.add_self,zero_add]

private def weighted (t : Fin m → F2) (q : Data m) : F2 :=
  ∑ r, prefixParity t r * surfaceMergeHZ m (.inr r) q

/-- Binary mask of the physical Z corrections on the two outgoing patches. -/
def frameMask (t : Fin m → F2) (q : Patches m) : F2 := weighted t (.inl q)

def frame (t : Fin m → F2) : Pauli (Patches m) := Pauli.ofZ (frameMask t)

/-- The same prefix is applied to the two facing columns; the dual
qubits and every other column are untouched. -/
theorem frame_geometry (t : Fin m → F2) : frameMask t =
    Sum.elim (Sum.elim (fun p => if p.2 = Fin.last m then prefixParity t p.1 else 0) (fun _ => 0))
      (Sum.elim (fun p => if p.2 = 0 then prefixParity t p.1 else 0) (fun _ => 0)) := by
  funext q
  rcases q with (⟨r,c⟩|u)|(⟨r,c⟩|u) <;>
    simp [frameMask,weighted,surfaceMergeHZ,ite_and,mul_ite]

/-- The frame mask of the split is additive in the bridge word (DKLP §6.3). -/
theorem frameMask_add (t u : Fin m → F2) : frameMask (t + u) = frameMask t + frameMask u := by
  rw [frame_geometry, frame_geometry, frame_geometry]
  funext q
  rcases q with (q | q) | (q | q) <;> simp [prefixParity, Finset.sum_add_distrib] <;>
    split_ifs <;> simp

private theorem weighted_cols (t : Fin m → F2) :
    weighted t = Sum.elim (frameMask t) t := by
  funext q
  cases q with
  | inl q => rfl
  | inr i =>
    calc
      _ = (openRepCheck m *ᵥ prefixParity t) i := sum_congr rfl fun _ _ => mul_comm ..
      _ = t i := congrFun (gradient t) i

/-- Discrete summation by parts on this actual seam. -/
theorem record_dot (t : Fin m → F2) (x : Patches m → F2) (g : Fin m → F2) :
    prefixParity t ⬝ᵥ syndrome (Sum.elim x g) = frameMask t ⬝ᵥ x + t ⬝ᵥ g := by
  rw [← sumElim_dotProduct_sumElim,← weighted_cols]
  simp only [syndrome,weighted,dotProduct,Matrix.row_apply,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

/-- At a former boundary X row the removed bridge contributes the
measured sign t_i. Interior X rows have no bridge contribution. -/
def xSign (t : Fin m → F2) : SurfaceMergeXCheck m → F2
  | .inl (i,c) => if c = Fin.last m then t i else 0
  | .inr (i,c) => if c = 0 then t i else 0

theorem syndrome_X_zero (r : SurfaceMergeXCheck m) :
    syndrome ((surfaceMergeHX m).row r) = 0 := by
  funext j
  have h := congrFun (congrFun (surfaceMerge_css m) r) (.inr j)
  change (surfaceMergeHX m).row r ⬝ᵥ (surfaceMergeHZ m).row (.inr j) = 0 at h
  exact (dotProduct_comm ..).trans h

theorem frame_X (t : Fin m → F2) (r : SurfaceMergeXCheck m) :
    frameMask t ⬝ᵥ ((surfaceMergeHX m).row r ∘ Sum.inl) = xSign t r := by
  let u := (surfaceMergeHX m).row r
  have hu : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by funext q; cases q <;> rfl
  have eq := record_dot t (u ∘ Sum.inl) (u ∘ Sum.inr)
  rw [hu,syndrome_X_zero, dotProduct_zero] at eq
  have ht : t ⬝ᵥ (u ∘ Sum.inr) = xSign t r := by
    rcases r with ⟨i,c⟩|⟨i,c⟩ <;> simp [xSign,u,dotProduct,surfaceMergeHX,ite_and,mul_ite]
  exact (CharTwo.add_eq_zero.mp eq.symm).trans ht

end LatticeSurgery.Seam.Split
