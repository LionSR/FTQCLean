/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CSSCleaning

/-!
# Asymmetric Singleton bound for arbitrary binary CSS codes

A dimension argument also covering degenerate codes. When a region
grows by one qubit, the number of independent logical X classes it
supports can grow by at most one. Starting with an X-correctable
region and ending just short of a Z-correctable complement forces
at least `k` new qubits. This yields `k + d_X + d_Z ≤ n + 2`.

The proof uses the CSS cleaning identity from `CSSCleaning`.
The inequality is the asymmetric quantum Singleton bound,
specialized here to CSS stabilizers.
-/

open Finset LinearCode Module

namespace CSSCode

variable {ι : Type*} [Fintype ι] (C : CSSCode ι)

/-- Expanding the support region by one site adds at most one
independent logical X class. -/
theorem xCount_add_card_le {A B : Finset ι} (h : A ⊆ B) :
    C.xCount B + A.card ≤ C.xCount A + B.card := by
  let T := C.C_Z.dual ⊓ supp (B : Set ι)
  have hs : (supp (A : Set ι) : LinearCode F2 ι) ≤ supp (B : Set ι) :=
    fun _ hv i hi => hv i (fun ha => hi (h ha))
  have hsup := Submodule.finrank_mono
    (show T ⊔ supp (A : Set ι) ≤ supp (B : Set ι) from sup_le inf_le_right hs)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq T (supp (A : Set ι))
  have he : T ⊓ supp (A : Set ι) = C.C_Z.dual ⊓ supp (A : Set ι) := by
    rw [show T = C.C_Z.dual ⊓ supp (B : Set ι) from rfl, inf_assoc, inf_eq_right.mpr hs]
  have hstab := Submodule.finrank_mono (inf_le_inf_left C.C_X hs)
  have hsub := Submodule.finrank_mono (inf_le_inf_right (supp (B : Set ι)) C.orth)
  rw [finrank_supp] at hsup
  rw [finrank_supp, he] at hdim
  unfold T at hsup hdim
  unfold xCount
  omega

/-- **Asymmetric quantum Singleton bound** for any positive-dimensional
binary CSS code. No purity assumption on the stabilizers is needed. -/
theorem asymmetric_singleton {a b : ℕ} (hk : 0 < C.toStabCode.numLogical)
    (hx : C.XDistGE a) (hz : C.ZDistGE b) :
    C.toStabCode.numLogical + a + b ≤ Fintype.card ι + 2 := by
  classical
  have strengthen : ∀ (P : CSSCode ι) (d : ℕ), P.XDistGE d → P.XDistGE (max d 1) := by
    intro P d hd x h h'
    rcases lt_max_iff.mp h' with h' | h'
    · exact hd _ h h'
    · have h0 := hammingNorm_eq_zero.mp (Nat.lt_one_iff.mp h')
      exact h0.symm ▸ P.C_X.zero_mem
  have hx' := strengthen C a hx
  have hz' : C.ZDistGE (max b 1) := strengthen C.dual b hz
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := min (a - 1) (Fintype.card ι)) (by simp)
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (s := Aᶜ)
    (n := min (b - 1) Aᶜ.card) (min_le_right _ _)
  have h1 := (C.xCount_eq_zero_iff A).mpr (C.dual_inf_supp_le_of_xDistGE hx' (by omega))
  have h2 := (C.zCount_eq_zero_iff B).mpr (C.dual_inf_supp_le_of_zDistGE hz' (by omega))
  have h3 := C.xCount_compl_of_zCount_eq_zero h2
  have hAB : A ⊆ Bᶜ := by simpa using compl_le_compl hB
  have h4 := C.xCount_add_card_le hAB
  have hAc := card_add_card_compl A
  have hBc' := card_add_card_compl B
  omega

end CSSCode
