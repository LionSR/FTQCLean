/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnErrors
import FTQCLean.FT.AharonovBenOr.Network.Induction.SiteErrors

/-!
# Incoming and outgoing support on common physical columns

Each generator permits arbitrary joint positions but uses a
product of one-site operators. Membership is a coherent span.
The column set may vary with the summand.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

abbrev InputCols (Q S A : Ports) := Matrix (Wire A (words S Q)) (Wire A Q) ℂ

def insertErrors (E : Mat (words S Q) Q) (R : A → S → Mat Q Q) : InputCols Q S A :=
  bank (fun a => (show Mat (words S Q) (words S Q) from bank (R a)) * E)

def cleanBank (E : Mat (words S Q) Q) (A : Ports) := bank (fun _ : A => E)

def columnErrors (E : Mat (words S Q) Q) (A : Ports) (n : ℕ) : Submodule ℂ (InputCols Q S A) :=
  Submodule.span ℂ {V | ∃ (s : Finset S) (R : A → S → Mat Q Q),
    s.card ≤ n ∧ (∀ a i, i ∉ s → R a i = 1) ∧ V = insertErrors E R}

def siteImages (E : Mat (words S Q) Q) (n : ℕ) : Submodule ℂ (Mat (words S Q) Q) :=
  Submodule.span ℂ {V | ∃ (s : Finset S) (R : S → Mat Q Q),
    s.card ≤ n ∧ (∀ i, i ∉ s → R i = 1) ∧ V =
      (show Mat (words S Q) (words S Q) from bank R) * E}

def SiteCode (c : Coding Q S) (n : ℕ) : Prop :=
  ∀ R, c.cut.write R ↔ R ∈ siteImages c.encode n

theorem product_support {s : Finset S} {R : S → Mat Q Q} (h : ∀ i, i ∉ s → R i = 1) :
    Matrix.IsSupportedOn (X := fun _ : S => Q) (bank R) s := by
  have he : (fun i => if i ∈ s then R i else 1) = R := by
    funext i
    by_cases hi : i ∈ s
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (h i hi).symm
  have hs := Matrix.isSupportedOn_piKron_ite (X := fun _ : S => Q) s R
  rwa [he] at hs

theorem site_images_local (E : Mat (words S Q) Q) (n : ℕ)
    {s : Finset S} (hs : s.card ≤ n) {R : Mat (words S Q) (words S Q)}
    (hr : Matrix.IsSupportedOn (X := fun _ : S => Q) R s) : R * E ∈ siteImages E n := by
  change R ∈ Subalgebra.toSubmodule
    (supportedOperators (fun _ : S => Q) s).toSubalgebra at hr
  rw [supportedOperators_eq_span_piKron] at hr
  let U := siteImages E n
  refine Submodule.span_induction (p := fun (T : Mat (words S Q) (words S Q)) _ => T * E ∈ U)
    ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨M, rfl⟩
    exact Submodule.subset_span ⟨s, _, hs, fun _ hi => ite_eq_right hi, rfl⟩
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact U.add_mem hm hn
  · intro a M _ hm
    exact (congrArg (fun X => X ∈ U)
      (Matrix.smul_mul a (show Mat (words S Q) (words S Q) from M) E)).mpr (U.smul_mem a hm)

theorem insert_initial (E : Mat (words S Q) Q) (A : Ports) :
    cleanBank E A = insertErrors E (fun _ : A => fun _ => 1) := by
  unfold cleanBank insertErrors
  apply congrArg bank
  funext a
  have h : (show Mat (words S Q) (words S Q) from bank (fun _ : S => (1 : Mat Q Q))) = 1 :=
    bank_one
  rw [h, Matrix.one_mul]

theorem cleanBank_mem (E : Mat (words S Q) Q) (A : Ports) (n : ℕ) :
    cleanBank E A ∈ columnErrors E A n :=
  Submodule.subset_span ⟨∅, _, by simp, fun _ _ _ => rfl, insert_initial E A⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
