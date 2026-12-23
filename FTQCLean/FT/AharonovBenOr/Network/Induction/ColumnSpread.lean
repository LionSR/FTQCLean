/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSupport

/-!
# Spread for semitransversal isometries

Convert any changed physical columns to a joint outgoing error.
This argument applies to arbitrary operators at the marked gates.
For an input error on the very same columns it charges their union
just once. The logical alphabet and site set can have different sizes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {ℓ n : ℕ} {c : Coding Q S}

theorem weave_before (R : A → S → Mat Q Q) (E : Mat (words S Q) Q) :
    insertErrors E R = blocks (weave (fun i => bank (fun a => R a i))) * cleanBank E A := by
  rw [weave_rows]
  exact (bank_mul (fun a => (show Mat (words S Q) (words S Q) from bank (R a)))
    (fun _ => E)).symm

theorem weave_after (E : Mat (words S Q) Q) {s : Finset S}
    (hs : s.card ≤ n) (M : S → Act Q B B) (hm : ∀ i ∉ s, M i = 1) :
    blocks (weave M) * cleanBank E B ∈ columnErrors E B n := by
  obtain ⟨a, R, hr, he⟩ := weave_expansion M s hm
  have hh : blocks (weave M) =
      ∑ z, a z • blocks (weave (fun i => bank (R z i))) := by
    rw [he]
    ext x y
    simp only [blocks, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [hh, Matrix.sum_mul]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [Matrix.smul_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨s, fun b i => R z i b, hs, fun b i hi => hr z i hi b, ?_⟩)
  exact (weave_before _ _).symm

theorem SiteCode.sent {V : Act Q B A} {U : Space Q B A} (hc : SiteCode c ℓ) (hv : V ∈ U)
    {M : InputCols Q S B} (hm : M ∈ columnErrors c.encode B ℓ) :
    M * V ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun (T : InputCols Q S B) _ => T * V ∈ W)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, R, hs, hr, rfl⟩
    exact Submodule.subset_span ⟨_, _, fun b => (hc _).mpr (Submodule.subset_span
      ⟨s, R b, hs, hr b, rfl⟩), hv, rfl⟩
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

structure Encodes (c : Coding Q S) (L : S → Act Q B A) (V : Act Q B A) : Prop where
  gram : ∀ i, (L i)ᴴ * L i = 1
  clean : blocks (weave L) * cleanBank c.encode A = cleanBank c.encode B * V

namespace Encodes

variable {L : S → Act Q B A} {V : Act Q B A} {U : Space Q B A}

theorem factor (h : Encodes c L V) (M : S → Act Q B A) {s : Finset S}
    (hs : s.card ≤ n) (hm : ∀ i ∉ s, M i = L i) :
    ∃ T ∈ columnErrors c.encode B n, blocks (weave M) * cleanBank c.encode A = T * V := by
  let D := fun i => if i ∈ s then M i * (L i)ᴴ else 1
  have hx : weave M = weave D * weave L := by
    rw [weave_mul]
    apply congrArg weave
    funext i
    by_cases hi : i ∈ s
    · rw [show D i = _ from ite_eq_left hi, Matrix.mul_assoc, h.gram, Matrix.mul_one]
    rw [show D i = 1 from ite_eq_right hi, Matrix.one_mul, hm i hi]
  rw [hx, blocks_mul, Matrix.mul_assoc, h.clean]
  exact ⟨_, weave_after _ hs D (fun _ hi => ite_eq_right hi), (Matrix.mul_assoc _ _ _).symm⟩

theorem spread (h : Encodes c L V) (hc : SiteCode c ℓ) (hv : V ∈ U)
    (M : S → Act Q B A) {s : Finset S} (hm : ∀ i ∉ s, M i = L i)
    (hs : s.card + n ≤ ℓ) {Y : InputCols Q S A} (hy : Y ∈ columnErrors c.encode A n) :
    blocks (weave M) * Y ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun (T : InputCols Q S A) _ => blocks (weave M) * T ∈ W)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨t, R, ht, hr, rfl⟩
    rw [weave_before, ← Matrix.mul_assoc, ← blocks_mul, weave_mul]
    have hu : (s ∪ t).card ≤ ℓ :=
      (card_union_le _ _).trans ((Nat.add_le_add_left ht _).trans hs)
    obtain ⟨D, hd, he⟩ := h.factor (fun i => M i * bank (fun a => R a i)) hu (by
      intro i hi
      have h₁ : i ∉ s := fun h => hi (mem_union_left _ h)
      have h₂ : i ∉ t := fun h => hi (mem_union_right _ h)
      rw [show (fun a => R a i) = fun _ => 1 from funext (fun a => hr a i h₂),
        bank_one, Matrix.mul_one, hm _ h₁])
    rw [he]
    exact hc.sent hv hd
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem a hm

end Encodes

end

end FTQCLean.AharonovBenOr.LevelReduction
