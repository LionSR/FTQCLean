/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeVerification

/-!
# Combining dit-equality and phase checks of the cat

The equality checks read adjacent differences in the computational basis.
The phase check is the common-shift probe on exactly the same candidate
basis. These statements concern ideal verifiers and faults already
present on their incoming candidate.
-/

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
