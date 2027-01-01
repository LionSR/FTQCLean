/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Correctable

/-!
# The partition bound `k ≤ |C|`

If the qubits of a stabilizer code are covered by three regions `A`, `B`, `C` with `A` and `B`
correctable, then the number of encoded qubits is at most the number of qubits of `C`. Bravyi,
Poulin and Terhal prove this with the entropic form of the error-correction condition; for a
stabilizer code it is a dimension count: since `A` is correctable, `2 k` independent logical
operators are supported on the complement of `A`, and since `B` is correctable, none of them
survives on `B` alone, so they are told apart by their restrictions to `C`.

Source: S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in
2D systems*, Phys. Rev. Lett. 104, 050503 (2010), arXiv:0909.5200 (cited as BPT), Eqs. (9)-(12)
and Fig. 1.

## Main statements

* `StabCode.numLogical_add_card_add_card_le`: for disjoint correctable regions `A` and `B`,
  `k + |A| + |B| ≤ n`.
* `StabCode.numLogical_le_card_of_cover`: if `A ∪ B ∪ C` is the whole system and `A`, `B` are
  correctable, then `k ≤ |C|` (BPT, Eq. (12)).
-/

open Module Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- For disjoint correctable regions `A` and `B` of a stabilizer code on `n` qubits encoding `k`
qubits, `k + |A| + |B| ≤ n` (the stabilizer form of BPT, Eqs. (9)-(12), with `C` the rest). -/
theorem numLogical_add_card_add_card_le {S : StabCode ι} {A B : Finset ι}
    (hA : S.IsCorrectable (A : Set ι)) (hB : S.IsCorrectable (B : Set ι)) (hAB : Disjoint A B) :
    S.numLogical + A.card + B.card ≤ Fintype.card ι := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Submodule F2 (Symp ι F2),
      X = dual S.hat ⊓ supported ((Aᶜ : Finset ι) : Set ι) := ⟨_, rfl⟩
  have hBA : (B : Set ι) ⊆ ((Aᶜ : Finset ι) : Set ι) := by
    rw [Finset.coe_compl]
    exact Set.subset_compl_iff_disjoint_left.2 (Finset.disjoint_coe.2 hAB)
  have hX₁ : finrank F2 X =
      finrank F2 (S.hat ⊓ supported ((Aᶜ : Finset ι) : Set ι) : Submodule F2 (Symp ι F2)) +
        2 * S.numLogical := by
    have h₁ := S.logicalDim_add ((Aᶜ : Finset ι) : Set ι)
    rw [hA.logicalDim_compl] at h₁
    rw [hX]
    omega
  have hsup : X ⊔ supported (B : Set ι) ≤ supported ((Aᶜ : Finset ι) : Set ι) :=
    sup_le (hX ▸ inf_le_right) (supported_mono hBA)
  have hinf : X ⊓ supported (B : Set ι) ≤ S.hat ⊓ supported ((Aᶜ : Finset ι) : Set ι) := by
    rw [hX]
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Submodule.mem_inf.1 hv
    obtain ⟨hv₃, hv₄⟩ := Submodule.mem_inf.1 hv₁
    exact Submodule.mem_inf.2 ⟨hB (Submodule.mem_inf.2 ⟨hv₃, hv₂⟩), hv₄⟩
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq X (supported (B : Set ι))
  have h₃ := Submodule.finrank_mono hsup
  have h₄ := Submodule.finrank_mono hinf
  have h₅ := Finset.card_add_card_compl A
  rw [finrank_supported] at h₂ h₃
  omega

/-- **The partition bound** (BPT, Eq. (12)). If the qubits of a stabilizer code are covered by
regions `A`, `B` and `C` with `A` and `B` correctable, then the number `k` of encoded qubits is
at most the number of qubits of `C`. -/
theorem numLogical_le_card_of_cover {S : StabCode ι} {A B C : Finset ι}
    (hA : S.IsCorrectable (A : Set ι)) (hB : S.IsCorrectable (B : Set ι))
    (hcover : A ∪ B ∪ C = Finset.univ) : S.numLogical ≤ C.card := by
  have hB' : S.IsCorrectable ((B \ A : Finset ι) : Set ι) :=
    hB.mono (by rw [Finset.coe_sdiff]; exact Set.sdiff_subset)
  have h₁ := numLogical_add_card_add_card_le hA hB' Finset.disjoint_sdiff
  have h₂ : (A ∪ B).card = A.card + (B \ A).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have h₃ := Finset.card_union_le (A ∪ B) C
  rw [hcover, Finset.card_univ] at h₃
  omega

end StabCode
