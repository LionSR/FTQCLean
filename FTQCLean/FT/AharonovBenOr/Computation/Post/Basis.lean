/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Adversary
import FTQCLean.FT.AharonovBenOr.Network.Response.ActiveExpansion

/-!
# Matrix-unit errors from physical post-gate faults

A struck gate may have fresh or discarded ports and need not be unitary.
Trace preservation suffices for its Kraus operators followed by matrix
units to span the entire replacement space.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def postBasis (u : Net G J A B) (h : J → Bool) : Set (Act Q B A) :=
  {M | ∃ (L : B → Mat Q Q) (j : u.ideal.Index),
    (∀ i, u.struck h i = false → L i = 1) ∧ M = bank L * u.ideal.op j}

theorem post_all (K : Device Q A B) (ht : K.IsTP) (M : Act Q B A)
    {W : Space Q B A}
    (h : ∀ (L : B → Mat Q Q) (j : K.Index), bank L * K.op j ∈ W) : M ∈ W := by
  have he : M = ∑ j, M * (K.op j)ᴴ * K.op j := by
    simp_rw [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, ← KrausFamily.effect,
      KrausFamily.isTP_iff_effect_eq_one.mp ht, Matrix.mul_one]
  rw [he]
  refine W.sum_mem fun j _ => ?_
  generalize M * (K.op j)ᴴ = P
  rw [Matrix.matrix_eq_sum_single P, Matrix.sum_mul]
  refine W.sum_mem fun x _ => ?_
  rw [Matrix.sum_mul]
  refine W.sum_mem fun y _ => ?_
  have hs : Matrix.single x y (P x y) = P x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, Matrix.smul_mul, ← bank_single]
  exact W.smul_mem _ (h _ j)

theorem post_gate (j : J) (g : G.Symbol) (h : J → Bool) :
    (Net.gate (G := G) j g).path h ≤
      Submodule.span ℂ (postBasis (Net.gate (G := G) j g) h) := by
  let u := Net.gate (G := G) j g
  by_cases e : h j = true
  · intro M _
    refine post_all u.ideal u.ideal_tp M (fun L i => Submodule.subset_span ?_)
    exact ⟨L, i, fun _ a => False.elim (Bool.noConfusion (e.symm.trans a)), rfl⟩
  rw [Net.path, ite_eq_right e]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨fun _ => 1, i, fun _ _ => rfl, by rw [bank_one, Matrix.one_mul]; rfl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
