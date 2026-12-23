/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeFaultInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.AdjacentVerification

/-!
# Fault containment by a final fresh dit comparison

The shared phase probe can propagate a dit shift to a suffix of the cat
wires. A fresh adjacent comparison after the phase probe tests the resulting
candidate before use. The result concerns one probe-output Weyl fault, with
all remaining locations ideal. A separate result covers a single terminal
verifier report fault.
-/

open Matrix QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Probe.Fault

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

section Reference

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Exact unnormalized mixed-state branch after the physical probe fault,
including an arbitrary live reference. -/
theorem reference_map (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p) (q : (schedule p pre post e z).Index)
    (ρ : Matrix (Data I p × R) (Data I p × R) ℂ) :
    ((KrausFamily.single (physicalBranch p pre post e z q)).tensorRight R).map ρ =
      let B := branch p post.toFinset e z (outcome p pre post e z q) ⊗ₖ (1 : Matrix R R ℂ)
      B * ρ * Bᴴ := by
  rw [physicalBranch_eq p pre post hn ha, Equality.single_refMap]

/-- The corrected order. The phase probe is followed by new dit
comparison registers, on the same candidate basis. -/
theorem reference_after_comparisons (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p) (q : (schedule p pre post e z).Index)
    (edges : Equality.Addresses I K) (ks : List K) (hk : ks.Nodup) (hka : ∀ k, k ∈ ks)
    (d : (Equality.schedule p edges ks).Index) (ρ : Matrix (Data I p × R) (Data I p × R) ℂ) :
    ((KrausFamily.single (Equality.physicalBranch p edges ks d)).tensorRight R).map
      (((KrausFamily.single (physicalBranch p pre post e z q)).tensorRight R).map ρ) =
      let A := (Equality.branch p edges (Equality.outcome p edges ks d) *
        branch p post.toFinset e z (outcome p pre post e z q)) ⊗ₖ (1 : Matrix R R ℂ)
      A * ρ * Aᴴ := by
  rw [Equality.physicalBranch_eq p edges ks hk hka, physicalBranch_eq p pre post hn ha,
    Equality.single_refMap, Equality.single_refMap]
  dsimp only
  have hprod :
      (Equality.branch p edges (Equality.outcome p edges ks d) *
        branch p post.toFinset e z (outcome p pre post e z q)) ⊗ₖ (1 : Matrix R R ℂ) =
        (Equality.branch p edges (Equality.outcome p edges ks d) ⊗ₖ (1 : Matrix R R ℂ)) *
          (branch p post.toFinset e z (outcome p pre post e z q) ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul
      (Equality.branch p edges (Equality.outcome p edges ks d))
      (branch p post.toFinset e z (outcome p pre post e z q)) (1 : Matrix R R ℂ) 1
  rw [hprod, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Reference

section Cat

variable {J : Type} [Fintype J] [DecidableEq J]

/-- An accepted shared-probe branch can return a shifted cat even
when the input is the clean cat. A nonzero probe phase instead changes
the report on this input. -/
theorem zero_cat (S : Finset (Site J)) (e z : ZMod p) :
    branch p S e z 0 *ᵥ catKet p =
      if z = 0 then (fun y => catKet p (unshift p S e y)) else 0 := by
  funext y
  rw [branch_mulVec, Probe.branch_on_sector p (0 - z) 0 _ (Probe.clean_cat_sector p)]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, zero_sub, neg_eq_zero]
  split_ifs <;> rfl

theorem physical_zero_cat (pre post : List (Site J)) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p) :
    physicalBranch p pre post e z (selected p pre post e z 0) *ᵥ catKet p =
      if z = 0 then (fun y => catKet p (unshift p post.toFinset e y)) else 0 := by
  rw [selectedBranch_eq p pre post hn ha, zero_cat]

private theorem support_constant (x : Word J p) (h : onSupport p Finset.univ x) (i : Site J) :
    x i = x none := by
  cases i with
  | none => rfl
  | some j => simpa only [Finset.mem_univ, ite_true] using h j

theorem shifted_cat_zero_on_constant (S : Finset (Site J)) (e : ZMod p) (he : e ≠ 0)
    {i j : Site J} (hi : i ∈ S) (hj : j ∉ S) (y : Word J p) (hy : onSupport p Finset.univ y) :
    catKet p (unshift p S e y) = 0 := by
  have hn : ¬ onSupport p Finset.univ (unshift p S e y) := by
    intro h
    have hq := (support_constant p _ h i).trans (support_constant p _ h j).symm
    simp only [unshift, hi, ite_true, hj, ite_false, sub_zero,
      support_constant p y hy i, support_constant p y hy j] at hq
    exact he (sub_eq_self.mp hq)
  simp only [catKet, partialCat, ite_eq_right hn]

end Cat

section Adjacent

variable {n : ℕ}

/-- A fresh adjacent comparison rejects a nonzero proper suffix shift
from the faulty shared phase probe. This assumes the following
comparison schedule is ideal. -/
theorem corrected_zero_cat (pre post : List (Site (Fin n))) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) {e : ZMod p} (he : e ≠ 0) (z : ZMod p)
    (hp : pre ≠ []) (hq : post ≠ []) (ks : List (Fin n)) (hk : ks.Nodup)
    (hka : ∀ k, k ∈ ks) :
    (Equality.physicalBranch p (Equality.adjacent n) ks
        (Equality.selected p (Equality.adjacent n) ks 0) *
      physicalBranch p pre post e z (selected p pre post e z 0)) *ᵥ catKet p = 0 := by
  rw [← Matrix.mulVec_mulVec, physical_zero_cat p pre post hn ha,
    Equality.selectedBranch_eq p _ ks hk hka]
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hq
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hp
    have hj' : j ∉ post := fun hj' => (List.nodup_append.mp hn).2.2 j hj j hj' rfl
    funext y
    rw [Equality.branch_mulVec]
    by_cases hy : Equality.diff p (Equality.adjacent n) y = 0
    · rw [ite_eq_left hy]
      exact shifted_cat_zero_on_constant p _ e he (by simpa using hi) (by simpa using hj') y
        ((Equality.adjacent_zero_iff p y).mp hy)
    · rw [ite_eq_right hy]
      rfl
  · rw [ite_eq_right hz, Matrix.mulVec_zero]

end Adjacent

end FTQCLean.AharonovBenOr.Cat.Probe.Fault

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

/-- A single terminal report fault changes exactly the dit reported by
the specified fresh verifier and performs no candidate operation. -/
def reportShift (k : K) (e : ZMod p) : Equiv.Perm (Record K p) where
  toFun r := Function.update r k (r k + e)
  invFun r := Function.update r k (r k - e)
  left_inv r := by
    funext j
    by_cases h : j = k
    · subst j
      simp
    · simp [h, Function.update_of_ne]
  right_inv r := by
    funext j
    by_cases h : j = k
    · subst j
      simp
    · simp [h, Function.update_of_ne]

/-- The exact physical branch at a reported value when one terminal
dit has been classically misreported. -/
noncomputable def misreportedBranch (edges : Addresses I K) (ks : List K) (k : K)
    (e : ZMod p) (reported : Record K p) : Matrix (Candidate I p) (Candidate I p) ℂ :=
  physicalBranch p edges ks ((outcomeEquiv p edges ks).symm ((reportShift p k e).symm reported))

theorem misreportedBranch_eq (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (ha : ∀ k, k ∈ ks) (k : K) (e : ZMod p) (reported : Record K p) :
    misreportedBranch p edges ks k e reported =
      branch p edges ((reportShift p k e).symm reported) := by
  unfold misreportedBranch
  rw [physicalBranch_eq p edges ks hn ha]
  exact congrArg (branch p edges) ((outcomeEquiv p edges ks).apply_symm_apply _)

/-- Even for a live reference, a single terminal report fault merely
changes the chosen equality fiber. -/
theorem misreportedReference_map {R : Type} [Fintype R] [DecidableEq R]
    (edges : Addresses I K) (ks : List K) (hn : ks.Nodup) (ha : ∀ k, k ∈ ks)
    (k : K) (e : ZMod p) (reported : Record K p)
    (ρ : Matrix (Candidate I p × R) (Candidate I p × R) ℂ) :
    ((KrausFamily.single (misreportedBranch p edges ks k e reported)).tensorRight R).map ρ =
      let B := branch p edges ((reportShift p k e).symm reported) ⊗ₖ (1 : Matrix R R ℂ)
      B * ρ * Bᴴ := by
  rw [misreportedBranch_eq p edges ks hn ha, single_refMap]

end FTQCLean.AharonovBenOr.Cat.Equality
