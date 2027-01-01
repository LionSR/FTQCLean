/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.SiteLaw
import FTQCLean.Machine.Transport.Network.WireNetwork

/-!
# Drawing the individual dephasing masks on a trajectory

The trajectory is fixed by the operations, independent of the hidden
masks. We may draw the masks first, then average the conditional phase
laws with all the measurement statistics still inside the average.
-/

open Finset AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.SiteLaw.Split

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {ν : Conf A → PhaseNoise A} {q : SiteLaw A}
  (K : q.Split ν params) (c : Conf A) (σ : List (Op A))

local notation "Layers" => List (MaskedLayer A)

/-- Independent sampling of masks. Only the configuration is passed
to the next step in the schedule. -/
noncomputable def draw (K : q.Split ν params) (c : Conf A) :
    List (Op A) → (Layers → ℝ) → ℝ
  | [], F => F []
  | o :: r, F =>
    ∑ j, q.masks c o j * K.draw ((Machine params A).next c o) r
      (fun R => F (K.layer c o j :: R))

theorem draw_mul (x : ℝ) (F : Layers → ℝ) :
    K.draw c σ (fun L => x * F L) = x * K.draw c σ F := by
  induction σ generalizing c F with
  | nil => rfl
  | cons o r ih =>
    rw [draw, draw, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm]
    exact congrArg (_ * ·) (ih _ _)

private theorem draw_sum {I : Type} [Fintype I] (w : I → ℝ) (F : I → Layers → ℝ) :
    K.draw c σ (fun L => ∑ i, w i * F i L) = ∑ i, w i * K.draw c σ (F i) := by
  induction σ generalizing c F with
  | nil => rfl
  | cons o r ih =>
    simp only [draw, Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun j _ => ?_
    rw [ih ((Machine params A).next c o) (fun i L => F i (K.layer c o j :: L)),
      Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem disintegrate (F : FlatCircuit A → ℝ) :
    evolve ν params c σ F = K.draw c σ (fun L => mix L F) := by
  induction σ generalizing c F with
  | nil => rfl
  | cons o r ih =>
    rw [evolve, draw]
    let E : FlatCircuit A := (Machine params A).emit c o
    let d : Conf A := (Machine params A).next c o
    let H := fun (x : A → F2) (L : Layers) => mix L (fun m => F (E ++ kick x :: m))
    have he (j : A → F2) :
        K.draw d r (fun L => mix (K.layer c o j :: L) F) =
          ∑ x, (K.layer c o j).weight x * K.draw d r (H x) := by
      rw [← draw_sum]
      congr 1
      ext L
      simp only [mix, smul_eq_mul, K.emits, H, E]
    change _ = ∑ j, _ * K.draw d r (fun L => mix (K.layer c o j :: L) F)
    simp_rw [he, Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset (A → F2))) (t := (univ : Finset (A → F2)))]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [← K.marginal c o x, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    exact congrArg (_ * ·) (congrArg (_ * ·) (ih _ _))

theorem draw_le_aligned (F G : Layers → ℝ) (h : ∀ R, Aligned params c σ R → F R ≤ G R) :
    K.draw c σ F ≤ K.draw c σ G := by
  induction σ generalizing c F G with
  | nil => exact h [] rfl
  | cons o r ih =>
    rw [draw, draw]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ _ _ fun R ha => h _ ?_)
      (q.masks_nonneg _ _ _)
    rw [Aligned, List.map_cons, K.emits]
    exact congrArg (List.cons ((Machine params A).emit c o : FlatCircuit A)) ha

end AtomArray.Transport.PhaseNoise.SiteLaw.Split
