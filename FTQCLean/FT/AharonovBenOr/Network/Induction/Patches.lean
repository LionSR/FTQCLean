/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Marginal
import FTQCLean.FT.AharonovBenOr.Network.Induction.PhysicalChecks

/-!
# From small physical deviations to block-supported operators

The damaged set can vary by output block. The complement keeps
all other physical wires and the entire logical input reference.
A joint error on these sites is expanded into products of local
matrix units only after the partial-trace argument.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

abbrev BadPart (Q : Ports) (s : Finset S) := (i : s) → Q
abbrev GoodPart (Q : Ports) (s : Finset S) := (i : {j : S // j ∉ s}) → Q

def apart (Q : Ports) (s : Finset S) :
    words S Q ≃ BadPart Q s × GoodPart Q s :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Q)

def apartAll (Q : Ports) (s : B → Finset S) :
    Wire B (words S Q) ≃ (∀ i, BadPart Q (s i)) × (∀ i, GoodPart Q (s i)) where
  toFun x := (fun i => (apart Q (s i) (x i)).1, fun i => (apart Q (s i) (x i)).2)
  invFun x i := (apart Q (s i)).symm (x.1 i, x.2 i)
  left_inv x := by funext i; simp
  right_inv x := by simp

theorem patch_mul {I Y D C Z : Type} [DecidableEq D] [Fintype Z]
    (e : Y ≃ D × C) (d b : D) (M : Matrix Y Z ℂ) (T : Matrix Z I ℂ) :
    patch e d b (M * T) = patch e d b M * T := by
  ext x a
  by_cases h : (e x).1 = d <;> simp [Matrix.mul_apply, patch, h]

theorem patch_bank (s : B → Finset S) (d b : ∀ i, BadPart Q (s i)) (E : Mat (words S Q) Q) :
    patch (apartAll Q s) d b (bank (fun _ : B => E)) =
      bank (fun i => patch (apart Q (s i)) (d i) (b i) E) := by
  ext x a
  simp only [bank, Matrix.piKron_apply, patch, Fintype.prod_ite_zero, ← funext_iff]
  rfl

/-- All matrix units on up to ℓ sites are correctable. -/
def Covers (c : Coding Q S) (ℓ : ℕ) :=
  ∀ s : Finset S, s.card ≤ ℓ → ∀ d b, c.cut.write (patch (apart Q s) d b c.encode)

variable {c : Coding Q S} {ℓ : ℕ}

theorem Covers.all (hc : Covers c ℓ) {s : B → Finset S} (hs : ∀ i, (s i).card ≤ ℓ)
    (d b : ∀ i, BadPart Q (s i)) {U : Space Q B A} {T : Act Q B A} (ht : T ∈ U) :
    patch (apartAll Q s) d b (bank (fun _ : B => c.encode) * T) ∈ c.cut.sent U := by
  rw [patch_mul, patch_bank]
  exact Submodule.subset_span ⟨_, T, fun i => hc _ (hs i) _ _, ht, rfl⟩

/-- A physical channel deviates from the encoded ideal on at most
ℓ sites of each output. Both channels act on the logical input. -/
def Deviated (ℓ : ℕ) (K J : KrausFamily (Wire A Q) (Wire B (words S Q))) : Prop :=
  ∃ s : B → Finset S, (∀ i, (s i).card ≤ ℓ) ∧ SameOutside (apartAll Q s) K J

def idealOutput (c : Coding Q S) (V : Device Q A B) :
    KrausFamily (Wire A Q) (Wire B (words S Q)) :=
  (KrausFamily.single (bank (fun _ : B => c.encode))).comp V

theorem Covers.support (hc : Covers c ℓ) {K : KrausFamily (Wire A Q) (Wire B (words S Q))}
    {V : Device Q A B} (h : Deviated ℓ K (idealOutput c V)) (i : K.Index) :
    K.op i ∈ c.cut.sent (Submodule.span ℂ (Set.range V.op)) := by
  obtain ⟨s, hs, he⟩ := h
  exact marginal_support _ he (fun d b j =>
    hc.all (U := Submodule.span ℂ (Set.range V.op)) hs d b
      (Submodule.subset_span ⟨j.2, rfl⟩)) i

end

end FTQCLean.AharonovBenOr.LevelReduction
