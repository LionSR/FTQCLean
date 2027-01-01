/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CodeTransfer
import FTQCLean.Machine.Transport.Dephasing.MaskedTransfer

/-!
# How many independent checks must reach the output?

An observable on the output data can be dressed with any diagonal
ancilla operator. Its path can start at any diagonal operator on the
whole array. For each fixed pattern of complete dephasings, the possible
data labels form a subspace. Every missing independent stabilizer costs
a factor two in the probability of passing the reference test.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily Module

namespace AtomArray.Transport.MaskedLayer

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {M : B → Pauli δ}

/-- Individual output labels consistent with all masks, an initially
diagonal label and a final ancilla readout in the computational basis. -/
def visible (L : List (MaskedLayer A)) (f : δ ↪ A) : Submodule F2 (Symp δ F2) where
  carrier := {p | ∃ u w, Symp.x u = 0 ∧ Trail L u w ∧ w ∈ diagonalOff f ∧ onData f w = p}
  zero_mem' := ⟨0, 0, map_zero _, trail_zero _, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, w, hu, h, hw, rfl⟩ ⟨v, z, hv, h', hz, rfl⟩
    exact ⟨u + v, w + z, by rw [map_add, hu, hv, zero_add], h.add h',
      Submodule.add_mem _ hw hz, map_add _ _ _⟩
  smul_mem' := by
    intro a p h
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [zero_smul]
      exact ⟨0, 0, map_zero _, trail_zero _, Submodule.zero_mem _, map_zero _⟩
    · rwa [one_smul]

private theorem invisible (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) {P : Pauli δ} (hp : P.toSymp ∉ visible L f) :
    mix L (fun m => ((corrected m g f a F).transfer (toMatrix P) (toMatrix 1)).re) = 0 := by
  apply transfer_eq_zero L g f a F (W := {P.toSymp}) rfl
  rw [GenPauli.toSymp_one]
  rintro ⟨u, ⟨⟨w, ⟨hw, hP⟩, h⟩, hu⟩, he⟩
  apply hp
  refine ⟨u, w, funext fun i => ?_, h, hw, hP⟩
  by_cases hi : i ∈ univ.map g
  · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    have hz := congrArg Symp.x he
    rw [map_zero] at hz
    exact congrFun hz j
  exact hu i hi

/-- Output stabilizer directions admitted by the masked circuit. -/
def checks (L : List (MaskedLayer A)) (f : δ ↪ A) (C : StabCode δ) :
    Submodule F2 (Symp δ F2) := C.hat ⊓ visible L f

/-- **Missing checks converse.** A statement for the actual circuit,
including hidden phase words and arbitrary postprocessing of the record. -/
theorem surviving_checks (L : List (MaskedLayer A)) (hM : C.IsGeneratedBy M)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    2 ^ C.rank * mix L (wordScore M g f a s F) ≤ 2 ^ finrank F2 (checks L f C) := by
  classical
  let H := fun w b => F w b * syndromeRep M (s w b)
  let G := fun (P : C) (m : FlatCircuit A) =>
    ((corrected m g f a H).transfer (toMatrix P.val) (toMatrix 1)).re
  let D : ℝ := Fintype.card (δ → F2)
  let S := wordScore M g f a s F
  have hD : 0 < D := by unfold D; positivity
  have hs : 2 ^ C.rank * D * mix L S ≤ ∑ P, mix L (G P) := by
    have he : mix L (fun m => 2 ^ C.rank * D * S m) = 2 ^ C.rank * D * mix L S :=
      mix_map L (LinearMap.mul ℝ ℝ (2 ^ C.rank * D)) S
    rw [← he, ← mix_sum]
    exact mix_le _ _ _ fun m _ => hM.code_transfer (dataFamily m g f a univ)
      (fun i => s (List.ofFn i.1.val) i.2) (fun i => F (List.ofFn i.1.val) i.2)
  have hb (P : C) : mix L (G P) ≤ D := by
    refine (mix_le L (G P) (fun _ => D) (fun m hm => ?_)).trans_eq (mix_const L D)
    exact (Complex.re_le_norm _).trans (((dataFamily_isTP hm g f a).unframe _).norm_transfer_le
      (toMatrix_mem_unitaryGroup _) (toMatrix_mem_unitaryGroup _))
  let T := univ.filter fun P : C => P.val.toSymp ∈ visible L f
  let U := checks L f C
  let j : T → U := fun P =>
    ⟨P.val.val.toSymp, StabCode.toSymp_mem_hat P.val.property, (mem_filter.mp P.property).2⟩
  have hj : Function.Injective j := fun P Q he => Subtype.ext (Subtype.ext
    (C.eq_of_toSymp_eq P.val.property Q.val.property (congrArg Subtype.val he)))
  have hc := Fintype.card_le_of_injective j hj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := F2), ZMod.card] at hc
  have hz : ∑ P, mix L (G P) = ∑ P ∈ T, mix L (G P) := by
    refine (sum_subset (subset_univ _) fun P hP h => ?_).symm
    exact invisible L g f a H (fun hp => h (mem_filter.mpr ⟨hP, hp⟩))
  apply le_of_mul_le_mul_right _ hD
  rw [mul_right_comm]
  rw [hz] at hs
  refine hs.trans ((sum_le_sum fun P _ => hb P).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD.le

end AtomArray.Transport.MaskedLayer
