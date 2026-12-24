/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.CheckBits
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PhaseProbe

/-!
# Verification of a cat state

Dit comparisons and phase checks combined, and the containment of a verifier fault by a last fresh
comparison.
-/

/-!
## Combining dit-equality and phase checks of the cat

The equality checks read adjacent differences in the computational basis.
The phase check is the common-shift probe on exactly the same candidate
basis. These statements concern ideal verifiers and faults already
present on their incoming candidate.
-/

section

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

omit [DecidableEq K] in
theorem branch_mulVec (edges : Addresses I K) (r : Record K p)
    (φ : Candidate I p → ℂ) (y : Candidate I p) :
    (branch p edges r *ᵥ φ) y = if diff p edges y = r then φ y else 0 := by
  rw [branch, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul]

omit [DecidableEq K] in
/-- Common shifts preserve every pairwise difference. Consequently
the phases of that shift and the equality records can be checked in
either order, on the same candidate basis. -/
theorem branch_commutes_phase (edges : Addresses I K) (r : Record K p) (s : ZMod p) :
    branch p edges r * Probe.branch p s = Probe.branch p s * branch p edges r := by
  ext y x
  rw [branch, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have off (hd : diff p edges y ≠ diff p edges x) : Probe.branch p s y x = 0 := by
    have hnone (a : ZMod p) : Probe.backShift p a y ≠ x := by
      intro h
      apply hd
      rw [← h]
      funext k
      simp only [diff, Probe.backShift]
      ring
    simp only [Probe.branch, ite_eq_right (hnone _), Finset.sum_const_zero, mul_zero]
  by_cases hy : diff p edges y = r <;> by_cases hx : diff p edges x = r
  · simp [hy, hx]
  · simp [hy, hx, off (fun h => hx (h.symm.trans hy))]
  · simp [hy, hx, off (fun h => hy (h.trans hx))]
  · simp [hy, hx]

section Reference

variable {R : Type} [Fintype R] [DecidableEq R]

theorem single_refMap (A : Matrix (Candidate I p) (Candidate I p) ℂ)
    (ρ : Matrix (Candidate I p × R) (Candidate I p × R) ℂ) :
    ((KrausFamily.single A).tensorRight R).map ρ =
      (A ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  change (∑ _ : Unit × Unit, (A ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
    (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) = _
  simp

/-- The fixed physical record retains exactly the joint matrix entries
within its matching fiber. Its trace is the unnormalized branch weight. -/
theorem reference_map (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (q : (schedule p edges ks).Index)
    (ρ : Matrix (Candidate I p × R) (Candidate I p × R) ℂ) (a b : Candidate I p × R) :
    (((KrausFamily.single (physicalBranch p edges ks q)).tensorRight R).map ρ) a b =
      if diff p edges a.1 = outcome p edges ks q ∧ diff p edges b.1 = outcome p edges ks q
      then ρ a b else 0 := by
  rw [physicalBranch_eq p edges ks hn hall, single_refMap]
  let r := outcome p edges ks q
  have hd : branch p edges r ⊗ₖ (1 : Matrix R R ℂ) =
      Matrix.diagonal (fun u : Candidate I p × R => if diff p edges u.1 = r then 1 else 0) := by
    rw [branch, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp only [mul_one]
  rw [hd, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if diff p edges a.1 = r then 1 else 0) * ρ a b *
    star (if diff p edges b.1 = r then 1 else 0) = _
  by_cases ha : diff p edges a.1 = r <;> by_cases hb : diff p edges b.1 = r <;>
    simp [ha, hb, r]

/-- The unnormalized update when the physical equality schedule is
followed by the physical phase probe. The intermediate candidate
basis and live reference are shared by both stages. -/
theorem composed_reference_map (edges : Addresses I K)
    (ks : List K) (hkn : ks.Nodup) (hka : ∀ k, k ∈ ks)
    (is : List I) (hin : is.Nodup) (hia : ∀ i, i ∈ is)
    (qd : (schedule p edges ks).Index) (qp : (Probe.schedule p is).Index)
    (ρ : Matrix (Candidate I p × R) (Candidate I p × R) ℂ) :
    ((KrausFamily.single (Probe.physicalBranch p is qp)).tensorRight R).map
      (((KrausFamily.single (physicalBranch p edges ks qd)).tensorRight R).map ρ) =
      let A := (Probe.branch p (Probe.outcome p is qp) *
        branch p edges (outcome p edges ks qd)) ⊗ₖ (1 : Matrix R R ℂ)
      A * ρ * Aᴴ := by
  rw [Probe.physicalBranch_eq p is hin hia, physicalBranch_eq p edges ks hkn hka,
    single_refMap, single_refMap]
  dsimp only
  have hprod :
      (Probe.branch p (Probe.outcome p is qp) * branch p edges (outcome p edges ks qd)) ⊗ₖ
        (1 : Matrix R R ℂ) =
      (Probe.branch p (Probe.outcome p is qp) ⊗ₖ (1 : Matrix R R ℂ)) *
        (branch p edges (outcome p edges ks qd) ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul
      (Probe.branch p (Probe.outcome p is qp)) (branch p edges (outcome p edges ks qd))
      (1 : Matrix R R ℂ) 1
  rw [hprod, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Reference

section Adjacent

variable {n : ℕ}

/-- Compare consecutive candidate sites in the order root, leaf zero,
leaf one, and so on. Every adjacent pair has its own fresh verifier. -/
def adjacent (n : ℕ) (i : Fin n) : Cat.Site (Fin n) × Cat.Site (Fin n) :=
  (if i.val = 0 then none else some ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩, some i)

theorem adjacent_zero_iff (y : Word (Fin n) p) :
    diff p (adjacent n) y = 0 ↔ onSupport p Finset.univ y := by
  simp only [onSupport, Finset.mem_univ, ite_true]
  constructor
  · intro h
    have chain (j : ℕ) (hj : j < n) : y (some ⟨j, hj⟩) = y none := by
      induction j with
      | zero =>
        have hz := congrFun h (⟨0, hj⟩ : Fin n)
        exact sub_eq_zero.mp (by simpa [diff, adjacent] using hz)
      | succ j ih =>
        have hz := congrFun h (⟨j + 1, hj⟩ : Fin n)
        have hprev : y (some ⟨j+1, hj⟩) = y (some ⟨j, by omega⟩) := by
          apply sub_eq_zero.mp
          simpa [diff, adjacent] using hz
        exact hprev.trans (ih (by omega))
    exact fun i => chain i.val i.isLt
  · intro h
    funext i
    change y (some i) - y (if i.val = 0 then none else
      some ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) = 0
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, h i, sub_self]
    · rw [ite_eq_right hi, h i, h _, sub_self]

/-- Both native stages accepted, with original candidate basis and no
postselection normalization. -/
noncomputable def accepting : Matrix (Word (Fin n) p) (Word (Fin n) p) ℂ :=
  Probe.branch p 0 * branch p (adjacent n) 0

theorem adjacent_accepts_phase_state (s : Cat.Site (Fin n)) (z : ZMod p) :
    branch p (adjacent n) 0 *ᵥ shiftedCat p s z = shiftedCat p s z := by
  funext y
  rw [branch_mulVec]
  simp only [adjacent_zero_iff]
  by_cases h : onSupport p Finset.univ y
  · rw [ite_eq_left h]
  · simp [h, shiftedCat, catKet, partialCat]

theorem accepting_clean :
    accepting (n := n) p *ᵥ catKet p = catKet p := by
  rw [accepting, ← Matrix.mulVec_mulVec, ← shiftedCat_zero p (none : Cat.Site (Fin n)),
    adjacent_accepts_phase_state, shiftedCat_zero]
  funext y
  rw [Probe.branch_on_sector p 0 0 _ (Probe.clean_cat_sector p), neg_zero, ite_eq_left rfl]

/-- A nonzero incoming single-wire phase survives the equality check
but is rejected by the physical phase report zero. -/
theorem accepting_phase (s : Cat.Site (Fin n)) {z : ZMod p} (hz : z ≠ 0) :
    accepting p *ᵥ shiftedCat p s z = 0 := by
  rw [accepting, ← Matrix.mulVec_mulVec, adjacent_accepts_phase_state]
  funext y
  rw [Probe.branch_on_sector p 0 z _ (Probe.phase_cat_sector p s z)]
  exact ite_eq_right (by simpa [eq_comm] using hz)

private theorem shifted_outside (hn : 0 < n) (s : Cat.Site (Fin n)) {e : ZMod p} (he : e ≠ 0)
    (y : Word (Fin n) p) (hy : onSupport p Finset.univ y) :
    ¬ onSupport p Finset.univ (Function.update y s (y s - e)) := by
  simp only [onSupport, Finset.mem_univ, ite_true] at hy ⊢
  intro h
  cases s with
  | none =>
    have h0 := h ⟨0, hn⟩
    simp only [Function.update_of_ne (by simp : (some (⟨0, hn⟩ : Fin n)) ≠ none),
      Function.update_self, hy] at h0
    exact he (by simpa using h0.symm)
  | some i =>
    have hi := h i
    simp only [Function.update_of_ne (by simp : (none : Cat.Site (Fin n)) ≠ some i),
      Function.update_self, hy] at hi
    exact he (by simpa using hi)

/-- Any nonzero shift of one original candidate wire is rejected by
the adjacent comparison stage. An additional phase on any wire does
not alter that support test. -/
theorem adjacent_rejects_shift (hn : 0 < n) (s t : Cat.Site (Fin n)) {e : ZMod p} (he : e ≠ 0)
    (z : ZMod p) :
    branch p (adjacent n) 0 *ᵥ Probe.ditFault p s e (shiftedCat p t z) = 0 := by
  funext y
  rw [branch_mulVec]
  simp only [adjacent_zero_iff]
  by_cases hy : onSupport p Finset.univ y
  · simp [hy, Probe.ditFault, shiftedCat, catKet, partialCat, shifted_outside p hn s he y hy]
  · rw [ite_eq_right hy]
    rfl

theorem accepting_shift (hn : 0 < n) (s t : Cat.Site (Fin n)) {e : ZMod p} (he : e ≠ 0)
    (z : ZMod p) :
    accepting p *ᵥ Probe.ditFault p s e (shiftedCat p t z) = 0 := by
  rw [accepting, ← Matrix.mulVec_mulVec, adjacent_rejects_shift p hn s t he z, Matrix.mulVec_zero]

/-- The actual paired accepting branch equals the tested operator. Both
schedules use the same computational candidate coordinates. -/
theorem physical_accepting (ks : List (Fin n)) (hkn : ks.Nodup) (hka : ∀ k, k ∈ ks)
    (is : List (Cat.Site (Fin n))) (hin : is.Nodup) (hia : ∀ i, i ∈ is)
    (qd : (schedule p (adjacent n) ks).Index) (qp : (Probe.schedule p is).Index)
    (hd : outcome p (adjacent n) ks qd = 0) (hp : Probe.outcome p is qp = 0) :
    Probe.physicalBranch p is qp * physicalBranch p (adjacent n) ks qd = accepting p := by
  rw [Probe.physicalBranch_eq p is hin hia, physicalBranch_eq p (adjacent n) ks hkn hka, hd, hp]
  rfl

/-- With no leaves, the single-wire cat is uniform on that wire.
A dit shift already fixes this state, explaining the two-wire
hypothesis of the rejection theorem. -/
theorem one_wire_shift_eq_cat (s : Cat.Site (Fin 0)) (e : ZMod p) :
    Probe.ditFault p s e (catKet p) = catKet p := by
  have h (A : Finset (Fin 0)) (x : Word (Fin 0) p) : onSupport p A x := fun i => Fin.elim0 i
  funext x
  simp [Probe.ditFault, catKet, partialCat, h]

end Adjacent

end FTQCLean.AharonovBenOr.Cat.Equality

end

/-!
## Fault containment by a final fresh dit comparison

The shared phase probe can propagate a dit shift to a suffix of the cat
wires. A fresh adjacent comparison after the phase probe tests the resulting
candidate before use. The result concerns one probe-output Weyl fault, with
all remaining locations ideal. A separate result covers a single terminal
verifier report fault.
-/

section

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

end

/-!
## Constant-word verification before the syndrome Fourier

The accepted operation is the diagonal equality projector. A coherent
difference record realizes this projector at its zero record without
revealing the common word coordinate. This is a specification at the
verification cut, not the paper's noisy comparator circuit.
-/

section

open Matrix BigOperators
open QuditPauli
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]

/-- Words on which every pair of legs agrees. -/
def CatConstant (x : I → ZMod p) : Prop :=
  ∀ i j, x i = x j

omit [Fintype I] in
theorem catConstant_shiftLine (u : I → ZMod p) (a : ZMod p) :
    CatConstant p (catShiftLine p u a) ↔ CatConstant p u := by
  constructor
  · intro h i j
    exact add_left_cancel (h i j)
  · intro h i j
    exact congrArg (a + ·) (h i j)

/-- Comparison tape against a distinguished leg. The tape depends only
on differences, not on the common coordinate of the input word. -/
def catCompareWord (j : I) (x : I → ZMod p) : I → ZMod p :=
  fun i => x i - x j

omit [Fintype I] in
theorem catCompareWord_eq_zero_iff (j : I) (x : I → ZMod p) :
    catCompareWord p j x = 0 ↔ CatConstant p x := by
  constructor
  · intro h i k
    have h' (l : I) : x l = x j := sub_eq_zero.mp (congrFun h l)
    exact (h' i).trans (h' k).symm
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i j)

/-- The reversible equality-record operation, including the old scratch
word. Specializing that word to zero gives the fresh tape implementation. -/
def catComparePerm (j : I) :
    ((I → ZMod p) × (I → ZMod p)) ≃ ((I → ZMod p) × (I → ZMod p)) where
  toFun x := (x.1, x.2 + catCompareWord p j x.1)
  invFun x := (x.1, x.2 - catCompareWord p j x.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- The selected tape slice of coherent comparison on an arbitrary cat
vector. Taking a slice for analysis does not measure the word itself. -/
noncomputable def catCompareLeaf [DecidableEq I] (j : I)
    (r : I → ZMod p) (ψ : (I → ZMod p) → ℂ) : (I → ZMod p) → ℂ :=
  fun x => ((forwardMatrix (catComparePerm p j)) *ᵥ
    (fun z => if z.2 = 0 then ψ z.1 else 0)) (x, r)

theorem catCompareLeaf_apply [DecidableEq I] (j : I)
    (r : I → ZMod p) (ψ : (I → ZMod p) → ℂ) (x : I → ZMod p) :
    catCompareLeaf p j r ψ x = if r = catCompareWord p j x then ψ x else 0 := by
  rw [catCompareLeaf, forwardMatrix_mulVec]
  change (if r - catCompareWord p j x = 0 then ψ x else 0) = _
  simp only [sub_eq_zero]

omit [Fintype I] in
theorem catCompareWord_shiftLine (j : I) (u : I → ZMod p) (a : ZMod p) :
    catCompareWord p j (catShiftLine p u a) = catCompareWord p j u := by
  funext i
  change (a + u i) - (a + u j) = u i - u j
  abel

/-- Each translated constant line has only one coherent equality tape.
This also gives the nonzero (rejected) tape branches without separating
components of the cat along its constant coordinate. -/
theorem catCompareLeaf_preFourierSyndromeCat [DecidableEq I] (j : I)
    (r u v : I → ZMod p) :
    catCompareLeaf p j r (preFourierSyndromeCat p u v) =
      if r = catCompareWord p j u then preFourierSyndromeCat p u v else 0 := by
  classical
  funext x
  rw [catCompareLeaf_apply]
  by_cases hx : ∃ t : ZMod p, x = catShiftLine p u t
  · obtain ⟨t, ht⟩ := hx
    simp only [ht, catCompareWord_shiftLine]
    split <;> rfl
  · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := fun h => hx ⟨a, h⟩
    have hz : preFourierSyndromeCat p u v x = 0 := by
      simp [preFourierSyndromeCat, hnot]
    by_cases hr : r = catCompareWord p j u <;> simp [hr, hz]

/-- Summing the raw comparison slices recovers the input vector. This is
a coherent amplitude identity, not an instruction to erase the tape
from a mixed record by adding amplitudes. -/
theorem sum_catCompareLeaf [DecidableEq I] (j : I) (ψ : (I → ZMod p) → ℂ) :
    ∑ r : I → ZMod p, catCompareLeaf p j r ψ = ψ := by
  classical
  funext x
  simp [Finset.sum_apply, catCompareLeaf_apply]

/-- Comparison retains the full cross Gram when its report is kept as
part of the output. In particular the accepted branch does not model
the complete trace-preserving comparison by itself. -/
theorem sum_catCompareLeaf_cross [DecidableEq I] (j : I)
    (ψ φ : (I → ZMod p) → ℂ) :
    (∑ r : I → ZMod p, ∑ x : I → ZMod p,
      star (catCompareLeaf p j r ψ x) * catCompareLeaf p j r φ x) =
        ∑ x : I → ZMod p, star (ψ x) * φ x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [catCompareLeaf_apply]
  calc
    _ = ∑ r : I → ZMod p, if r = catCompareWord p j x then star (ψ x) * φ x else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = catCompareWord p j x <;> simp [hr]
    _ = _ := by simp

open scoped Classical in
/-- The basis-diagonal accepted projection at the verification cut. -/
noncomputable def catAccept (ψ : (I → ZMod p) → ℂ) : (I → ZMod p) → ℂ :=
  fun x => if CatConstant p x then ψ x else 0

theorem catCompareLeaf_zero [DecidableEq I] (j : I) (ψ : (I → ZMod p) → ℂ) :
    catCompareLeaf p j 0 ψ = catAccept p ψ := by
  funext x
  rw [catCompareLeaf_apply, catAccept]
  have h : (0 : I → ZMod p) = catCompareWord p j x ↔ CatConstant p x :=
    (eq_comm (a := (0 : I → ZMod p))).trans (catCompareWord_eq_zero_iff p j x)
  by_cases hc : CatConstant p x
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt h.mp hc), ite_eq_right hc]

omit [Fintype I] [Fact (Nat.Prime p)] in
theorem catAccept_idem (ψ : (I → ZMod p) → ℂ) :
    catAccept p (catAccept p ψ) = catAccept p ψ := by
  funext x
  by_cases hx : CatConstant p x <;> simp [catAccept, hx]

omit [Fintype I] [Fact (Nat.Prime p)] in
theorem catAccept_smul (c : ℂ) (ψ : (I → ZMod p) → ℂ) :
    catAccept p (c • ψ) = c • catAccept p ψ := by
  funext x
  by_cases hx : CatConstant p x <;> simp [catAccept, hx]

open scoped Classical in
/-- The accepted cut either passes the entire Pauli history or kills it.
It never separates different values of the original cat coordinate. -/
theorem catAccept_preFourierSyndromeCat (u v : I → ZMod p) :
    catAccept p (preFourierSyndromeCat p u v) =
      if CatConstant p u then preFourierSyndromeCat p u v else 0 := by
  classical
  by_cases hu : CatConstant p u
  · rw [ite_eq_left hu]
    funext x
    by_cases hx : CatConstant p x
    · simp [catAccept, hx]
    · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := by
        intro he
        apply hx
        rw [he]
        exact (catConstant_shiftLine p u a).mpr hu
      simp [catAccept, hx, preFourierSyndromeCat, hnot]
  · rw [ite_eq_right hu]
    funext x
    by_cases hx : CatConstant p x
    · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := by
        intro he
        apply hu
        apply (catConstant_shiftLine p u a).mp
        rwa [← he]
      simp [catAccept, hx, preFourierSyndromeCat, hnot]
    · simp [catAccept, hx]

/-- A common translation is not rejected. Reindexing the constant-line
sum gives the exact phase from evaluating the fault on the old word. -/
theorem preFourierSyndromeCat_commonShift (c : ZMod p) (v : I → ZMod p) :
    preFourierSyndromeCat p (fun _ : I => c) v =
      phaseChar p (-c * ∑ i : I, v i) • preFourierSyndromeCat p 0 v := by
  classical
  funext x
  simp only [preFourierSyndromeCat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (-c))]
  apply Finset.sum_congr rfl
  intro a _
  have hx :
      catShiftLine p (fun _ : I => c) ((Equiv.addRight (-c)) a) =
        catShiftLine p (0 : I → ZMod p) a := by
    funext i
    change a + -c + c = a + 0
    simp [add_assoc]
  rw [hx, mul_ite, mul_zero]
  congr 1
  rw [show (∑ i : I, v i) * ((Equiv.addRight (-c)) a) =
      (-c * ∑ i : I, v i) + (∑ i : I, v i) * a by
    change _ * (a + -c) = _
    ring, AddChar.map_add_eq_mul]
  have hsum : (∑ i : I, -c * v i) = -c * ∑ i : I, v i := by
    rw [Finset.mul_sum]
  rw [hsum]
  ring

/-- Raw zero comparison for a common shift, retaining the relative
phase between accepted Pauli histories. -/
theorem catCompareLeaf_commonShift [DecidableEq I] (j : I) (c : ZMod p)
    (v : I → ZMod p) :
    catCompareLeaf p j 0 (preFourierSyndromeCat p (fun _ : I => c) v) =
      phaseChar p (-c * ∑ i : I, v i) • preFourierSyndromeCat p 0 v := by
  rw [catCompareLeaf_zero, catAccept_preFourierSyndromeCat,
    ite_eq_left (show CatConstant p (fun _ : I => c) from fun _ _ => rfl),
    preFourierSyndromeCat_commonShift]

/-- Uniform translations remain an exact scalar through the physical
Fourier, with the original phase fault still shifting its syndrome. -/
theorem catWordFourier_mulVec_accepted_commonShift [DecidableEq I] (j : I)
    (c : ZMod p) (v : I → ZMod p) :
    catWordFourier p *ᵥ
        catCompareLeaf p j 0 (preFourierSyndromeCat p (fun _ : I => c) v) =
      phaseChar p (-c * ∑ i : I, v i) •
        (catWordFourier p *ᵥ preFourierSyndromeCat p 0 v) := by
  rw [catCompareLeaf_commonShift, Matrix.mulVec_smul]

/-- At the zero comparison tape a nonuniform translation has no
amplitude at any subsequent Fourier word, not just at a valid report. -/
theorem catWordFourier_mulVec_rejected [DecidableEq I] (j : I)
    (u v : I → ZMod p) (hu : ¬CatConstant p u) :
    catWordFourier p *ᵥ catCompareLeaf p j 0 (preFourierSyndromeCat p u v) = 0 := by
  rw [catCompareLeaf_zero, catAccept_preFourierSyndromeCat, ite_eq_right hu,
    Matrix.mulVec_zero]

end FTQCLean.AharonovBenOr

end
