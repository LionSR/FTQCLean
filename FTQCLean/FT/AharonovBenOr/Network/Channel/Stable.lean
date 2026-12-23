/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Diamond

/-!
# Neutrality of reference wires and routing for the diamond bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}


variable {q a b : ℝ}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L : Process X Y}

theorem Diamond.reference (h : Diamond L q) (W : Type) [Fintype W] [DecidableEq W] :
    Diamond (tensorMapIdLM (δ := W) L) q := by
  intro R _ _ M
  let i := Equiv.prodAssoc X W R
  let o := Equiv.prodAssoc Y W R
  have he : tensorMapIdLM (tensorMapIdLM L) M =
      (tensorMapIdLM L (M.submatrix i.symm i.symm)).submatrix o o := by
    ext x y
    rfl
  rw [he, norm_ports]
  have hh := h (W × R) (M.submatrix i.symm i.symm)
  rwa [norm_ports] at hh

theorem Diamond.transport (e : Y ≃ X) : Diamond (rebase e e) 1 := by
  intro R _ _ M
  let i := Equiv.prodCongr e (Equiv.refl R)
  have he : tensorMapIdLM (rebase e e) M = M.submatrix i i := by
    ext x y
    rfl
  rw [he, norm_ports, one_mul]

theorem Diamond.route [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    (h : Diamond L q) (e : W ≃ X) (d : Z ≃ Y) (hq : 0 ≤ q) :
    Diamond ((rebase d d).comp (L.comp (rebase e.symm e.symm))) q := by
  have hh := (Diamond.transport d).comp (h.comp (Diamond.transport e.symm) hq) zero_le_one
  rwa [mul_one, one_mul] at hh

theorem Diamond.realign_wires {L : Pull Q A B} (h : Diamond L q)
    (i : C ≃ A) (o : D ≃ B) (hq : 0 ≤ q) : Diamond (realign i o L) q :=
  h.route (move Q o) (move Q i) hq

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem exchange (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    rebase (Equiv.prodComm Y X) (Equiv.prodComm Y X) (M ⊗ₖ N) = N ⊗ₖ M := by
  ext x y
  exact mul_comm _ _

theorem Diamond.both {L : Pull Q B A} {H : Pull Q D C} (h : Diamond L a)
    (g : Diamond H b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Diamond (pullPair L H) (a * b) := by
  let u := Equiv.prodComm (Wire A Q) (Wire C Q)
  let v := Equiv.prodComm (Wire A Q) (Wire D Q)
  let d := split A C Q
  let e := split B D Q
  have ht := (h.reference (Wire D Q)).comp
    ((g.reference (Wire A Q)).route u v hb) ha
  have hh := ht.route d e (mul_nonneg ha hb)
  convert hh using 1
  apply pull_ext
  intro M N
  rw [pullPair_apply]
  have hm : rebase d.symm d.symm (beside M N) = M ⊗ₖ N := by
    ext x y
    change (M ⊗ₖ N) (d (d.symm x)) (d (d.symm y)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, hm, u, v, Equiv.prodComm_symm, exchange,
    tensorMapIdLM_apply, tensorMapId_kronecker]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
