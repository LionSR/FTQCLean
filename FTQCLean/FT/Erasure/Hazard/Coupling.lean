/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.DisjointPairing
import FTQCLean.FT.Erasure.Hazard.Overlapping
import FTQCLean.FT.Noise.TailBounds.DisjointCoupling

/-!
# A disjoint pairing for overlapping physical hazards

Two triggers conflict across copies if they would erase a common atom.
Shearer's local product condition on this graph suffices for a coupling
whose two physical loss sets are disjoint. We also bound conditional
loss probabilities for the rank comparison.
-/

open Finset ShearerMeasure

namespace HazardLoss

variable {ι β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β]
  (H : β → Finset ι) {p : β → ℝ}

/-- Local sufficient condition on the trigger rates. -/
def Admissible (p : β → ℝ) : Prop := ∃ x, Criterion (conflicts H) p x

theorem Admissible.of_degree {B d : ℕ} (hB : ∀ j, (H j).card ≤ B)
    (hd : ∀ i, (incident H i).card ≤ d + 1) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hp : ∀ j, 0 ≤ p j)
    (hpx : ∀ j, p j ≤ x * (1 - x) ^ (B * d)) : Admissible H p :=
  ⟨_, Criterion.of_degree _ _ (card_conflicts_le H hB hd) hx hx' hp hpx⟩

variable {H}

theorem Admissible.nonneg (h : Admissible H p) (j : β) : 0 ≤ p j := by
  obtain ⟨_, hx⟩ := h
  exact hx.nonneg j

theorem Admissible.le_one (h : Admissible H p) (j : β) : p j ≤ 1 := by
  obtain ⟨_, hx⟩ := h
  exact (hx.root j).trans (prod_le_one₀ (fun i _ => sub_nonneg.2 (hx.upper i))
    (fun i _ => sub_le_self _ (hx.lower i)))

/-- The two copies erase disjoint sets of atoms. This does not require
the simultaneously active triggers *within* one copy to be disjoint. -/
def pairing (W : FaultCoupling.Law (conflicts H) p) :
    ErasurePairing (lost H) (faultWeight p) where
  mass := W.mass
  nonneg := W.nonneg
  left := W.left
  right := W.right
  disjoint A C h := by
    apply disjoint_left.2
    intro i ha hc
    obtain ⟨j, hj, hj'⟩ := (mem_lost H).1 ha
    obtain ⟨k, hk, hk'⟩ := (mem_lost H).1 hc
    have he : k ∈ conflicts H j := (mem_touching H).2 ⟨i, hj', hk'⟩
    exact disjoint_left.1 (W.disjoint h) (mem_biUnion.2 ⟨j, hj, he⟩) hk

theorem Admissible.paired (h : Admissible H p) :
    Nonempty (ErasurePairing (lost H) (faultWeight p)) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨W⟩ := FaultCoupling.exists_law _ p (conflicts_symm H) hx
  exact ⟨pairing W⟩

theorem loss_le_incident (H : β → Finset ι) (i : ι) {w : Finset β → ℝ}
    (hw : ∀ A, 0 ≤ w A) :
    ∑ A with i ∈ lost H A, w A ≤ ∑ j ∈ incident H i, ∑ A with j ∈ A, w A := by
  simp_rw [sum_filter]
  rw [sum_comm (s := incident H i)]
  refine sum_le_sum fun A _ => ?_
  have h (j : β) (_ : j ∈ incident H i) : 0 ≤ if j ∈ A then w A else 0 := by
    split <;> simp [hw]
  split
  · rename_i hi
    obtain ⟨j, hj, hj'⟩ := (mem_lost H).1 hi
    exact (ite_eq_left hj).symm.trans_le (single_le_sum h ((mem_incident H).2 hj'))
  exact sum_nonneg h

/-- Local conditional bound. Trigger j needs all its conflicting
neighbors to survive in the other copy. The bound v pays this product
of survival probabilities once. -/
theorem Admissible.exists_pairing_le (h : Admissible H p) {v : β → ℝ}
    (hv : ∀ j, 0 ≤ v j)
    (hpv : ∀ j, p j ≤ v j * ∏ k ∈ conflicts H j, (1 - p k))
    {η : ℝ} (hη : ∀ i, ∑ j ∈ incident H i, v j ≤ η) :
    ∃ Q : ErasurePairing (lost H) (faultWeight p), Q.MarginalLE η := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨W⟩ := FaultCoupling.exists_law _ p (conflicts_symm H) hx
  have h : Admissible H p := ⟨x, hx⟩
  refine ⟨pairing W, fun C i => ?_⟩
  have hC := faultWeight_nonneg h.nonneg h.le_one C
  refine (loss_le_incident H i (fun A => W.nonneg A C)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hη i) hC)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  simpa only [singleton_subset_iff] using W.joint_le h.nonneg h.le_one {j} C (hv j)
    (by simpa only [prod_singleton, singleton_biUnion] using hpv j)

variable (H)

/-- A closed estimate for uniform triggers. With b sites per trigger
and at most d+1 triggers at each site, the exponent uses bd+1,
counting each trigger's own survival only once. -/
theorem paired_uniform {B d : ℕ} (hB : ∀ j, (H j).card ≤ B)
    (hd : ∀ i, (incident H i).card ≤ d + 1) {x u : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hu : 0 ≤ u) (hux : u ≤ x * (1 - x) ^ (B * d)) :
    ∃ Q : ErasurePairing (lost H) (faultWeight (fun _ => u)),
      Q.MarginalLE (((d + 1 : ℕ) : ℝ) * (u / (1 - u) ^ (B * d + 1))) := by
  have h := Admissible.of_degree H hB hd hx hx' (fun _ => hu) (fun _ => hux)
  have hq : 0 < 1 - u := by
    have hx₁ : (1 - x) ^ (B * d) ≤ 1 := pow_le_one₀ (by linarith) (sub_le_self 1 hx)
    linarith only [mul_le_mul_of_nonneg_left hx₁ hx, hx', hux]
  let v := u / (1 - u) ^ (B * d + 1)
  have hv : 0 ≤ v := div_nonneg hu (pow_nonneg hq.le _)
  refine h.exists_pairing_le (fun _ => hv) ?_ ?_
  · intro j
    rw [prod_const]
    have he : u = v * (1 - u) ^ (B * d + 1) := (div_mul_cancel₀ _ (by positivity)).symm
    exact he.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le
      (sub_le_self 1 hu) (card_conflicts_le H hB hd j)) hv)
  intro i
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hd i)) hv

end HazardLoss
