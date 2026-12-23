/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ExchangeLinear

/-!
# The exchange operation on two simultaneous transitions

Cross the middle registers so each original transition sits beside
its own spare. The identity holds for arbitrary linear maps and hence
also for correlated linear combinations of simultaneous faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Switch

abbrev twin (A : Ports) := side A A

def lhsW (x : Wire (twin (side A B)) Q) : Wire (twin A) Q :=
  Sum.elim (fun i => x (.inl (.inl i))) (fun i => x (.inr (.inl i)))

def rhsW (x : Wire (twin (side A B)) Q) : Wire (twin B) Q :=
  Sum.elim (fun i => x (.inl (.inr i))) (fun i => x (.inr (.inr i)))

def across : Act Q (twin A) (twin A) →ₗ[ℂ] Act Q (twin B) (twin B) →ₗ[ℂ]
    Act Q (twin (side A B)) (twin (side A B)) where
  toFun M :=
    { toFun := fun N => Matrix.of (fun i j => M (lhsW i) (lhsW j) * N (rhsW i) (rhsW j))
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

theorem across_beside (M X : Act Q A A) (N Y : Act Q B B) :
    across (beside M X) (beside N Y) = beside (beside M N) (beside X Y) := by
  ext i j
  exact mul_mul_mul_comm _ _ _ _

theorem across_pair (L R : Pull Q A B) (U V : Pull Q C D)
    (X : Act Q (twin B) (twin B)) (Y : Act Q (twin D) (twin D)) :
    pullPair (pullPair L U) (pullPair R V) (across X Y) =
      across (pullPair L R X) (pullPair U V Y) := by
  rw [Matrix.matrix_eq_sum_single X, Matrix.matrix_eq_sum_single Y]
  simp only [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => ?_
  rw [side_single, side_single, across_beside, pullPair_apply, pullPair_apply,
    pullPair_apply, pullPair_apply, pullPair_apply, across_beside]

def stripe (b : B → Bool) (d : D → Bool) : side B D → Bool := Sum.elim b d

theorem across_send (b : B → Bool) (d : D → Bool) (X : Act Q B B) (Y : Act Q D D) :
    send (stripe b d) (beside X Y) = across (send b X) (send d Y) := by
  ext i j
  have he :
      (1 : Act Q (side B D) (side B D)) (route (stripe b d) Q i).2
        (route (stripe b d) Q j).2 =
      (1 : Act Q B B) (route b Q (lhsW i)).2 (route b Q (lhsW j)).2 *
        (1 : Act Q D D) (route d Q (rhsW i)).2 (route d Q (rhsW j)).2 := by
    have hid : (1 : Act Q (side B D) (side B D)) =
        beside (1 : Act Q B B) (1 : Act Q D D) := by
      ext u v
      simp only [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      simp only [← (split B D Q).injective.eq_iff, Prod.ext_iff, ite_and]
      split_ifs <;> simp
    rw [hid]
    rfl
  simp only [send, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, he]
  exact mul_mul_mul_comm _ _ _ _

theorem splice_both (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (x : Wire (side A C) Q) (L R : Pull Q A B) (U V : Pull Q C D) :
    splice (stripe a c) (stripe b d) x (pullPair L U) (pullPair R V) =
      pullPair (splice a b (split A C Q x).1 L R) (splice c d (split A C Q x).2 U V) := by
  apply pull_ext
  intro X Y
  rw [splice_apply, across_send, across_pair, pullPair_apply, splice_apply, splice_apply]
  rfl

end Switch

end

end FTQCLean.AharonovBenOr.LevelReduction
