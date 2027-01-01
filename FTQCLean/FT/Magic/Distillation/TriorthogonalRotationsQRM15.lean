/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.TriorthogonalRotations
import FTQCLean.Codes.Quantum.Transversal.ReedMuller

/-!
# Litinski's matrix `M_{15-to-1}` is the 15-qubit Reed-Muller code

Litinski, *Magic state distillation: not as costly as you think*, arXiv:1808.02892v3, eq.
`15to1matrix`, says that rows 0–3 of `M_{15-to-1}` are the `X`-stabilizers of the `[[15, 1, 3]]`
code and row 4 its logical `X`. This file identifies the columns of `TriorthogonalRotations.m15`
with the qubits of `QRM15` (the nonzero vectors of `F₂⁴`) and proves both claims.

* `TriorthogonalRotations.m15Equiv`: column `j` is the qubit `(m15 0 j, …, m15 3 j)`.
* `span_m15_stabilizerRows_eq_C_X`: rows 0–3 span `QRM15.C_X`.
* `m15_logicalRow_mem_dual_C_Z`, `m15_logicalRow_not_mem_C_X`: row 4 commutes with every
  `Z`-stabilizer and is not an `X`-stabilizer.
-/

namespace TriorthogonalRotations

open Finset

/-- The qubit of `QRM15` labelling column `j` of `M_{15-to-1}`: the nonzero vector formed by the
four stabilizer rows (Litinski, arXiv:1808.02892v3, eq. `15to1matrix`). -/
def m15Col (j : Fin 15) : {x : Fin 4 → ZMod 2 // x ≠ 0} :=
  ⟨fun a => m15 a.castSucc j, by
    have h : ∀ j : Fin 15, (fun a : Fin 4 => m15 a.castSucc j) ≠ 0 := by decide
    exact h j⟩

/-- The columns of `M_{15-to-1}` are the fifteen distinct nonzero vectors of `F₂⁴` (Litinski,
arXiv:1808.02892v3, eq. `15to1matrix`). -/
theorem m15Col_bijective : Function.Bijective m15Col := by
  have hinj : Function.Injective m15Col := by
    have h : ∀ i j : Fin 15, (fun a : Fin 4 => m15 a.castSucc i) =
        (fun a : Fin 4 => m15 a.castSucc j) → i = j := by decide
    exact fun i j hij => h i j (congrArg Subtype.val hij)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [Fintype.card_fin, QRM15.card]

/-- The identification of the columns of `M_{15-to-1}` with the qubits of `QRM15` (Litinski,
arXiv:1808.02892v3, eq. `15to1matrix`). -/
noncomputable def m15Equiv : Fin 15 ≃ {x : Fin 4 → ZMod 2 // x ≠ 0} :=
  Equiv.ofBijective m15Col m15Col_bijective

/-- Row `a ≤ 3` of `M_{15-to-1}`, read on the qubits of `QRM15`, is the coordinate function
`x ↦ x_a`, the punctured monomial of `{a}` (Litinski, arXiv:1808.02892v3, eq. `15to1matrix`). -/
theorem m15_stabilizerRow_eq (a : Fin 4) :
    (fun x => m15 a.castSucc (m15Equiv.symm x)) = puncturedMonomial {a} := by
  funext x
  obtain ⟨j, rfl⟩ := m15Equiv.surjective x
  rw [Equiv.symm_apply_apply]
  simp [m15Equiv, m15Col]

/-- **Rows 0–3 of `M_{15-to-1}` are the `X`-stabilizers of `QRM15`** (Litinski,
arXiv:1808.02892v3, eq. `15to1matrix`): read on the qubits of `QRM15`, they span `QRM15.C_X`. -/
theorem span_m15_stabilizerRows_eq_C_X :
    Submodule.span (ZMod 2) (Set.range fun a : Fin 4 => fun x => m15 a.castSucc (m15Equiv.symm x))
      = QRM15.C_X := by
  change _ = puncturedReedMullerEven 1 4
  rw [puncturedReedMullerEven]
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, m15_stabilizerRow_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨{a}, by simp, rfl⟩
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h2 h1)
    exact ⟨a, rfl⟩

/-- Row 4 of `M_{15-to-1}` is the all-ones word plus the sum of rows 0–3 (checked entrywise;
Litinski, arXiv:1808.02892v3, eq. `15to1matrix`). -/
theorem m15_logicalRow_eq (j : Fin 15) :
    m15 4 j = 1 + (m15 0 j + m15 1 j + m15 2 j + m15 3 j) := by
  revert j; decide

/-- **Row 4 of `M_{15-to-1}` commutes with every `Z`-stabilizer of `QRM15`** (Litinski,
arXiv:1808.02892v3, eq. `15to1matrix`: it is a logical `X`). -/
theorem m15_logicalRow_mem_dual_C_Z :
    (fun x => m15 4 (m15Equiv.symm x)) ∈ QRM15.C_Z.dual := by
  rw [QRM15.dual_C_Z_eq_puncturedReedMuller_one]
  refine mem_puncturedReedMuller_iff_mem_even_or_one_add.2 (Or.inr ⟨puncturedMonomial {0} +
    puncturedMonomial {1} + puncturedMonomial {2} + puncturedMonomial {3}, ?_, ?_⟩)
  · change _ ∈ QRM15.C_X
    rw [← span_m15_stabilizerRows_eq_C_X]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.subset_span ⟨_, m15_stabilizerRow_eq _⟩
  · funext x
    rw [m15_logicalRow_eq]
    simp only [Pi.add_apply, Pi.one_apply, ← m15_stabilizerRow_eq]
    rfl

/-- **Row 4 of `M_{15-to-1}` is not an `X`-stabilizer of `QRM15`**: its weight is `7`, and every
`X`-stabilizer has weight divisible by `8` (Litinski, arXiv:1808.02892v3, eq. `15to1matrix`). -/
theorem m15_logicalRow_not_mem_C_X :
    (fun x => m15 4 (m15Equiv.symm x)) ∉ QRM15.C_X := by
  intro h
  have h8 := QRM15.eight_dvd_hammingNorm_C_X _ h
  have hw : hammingNorm (fun x => m15 4 (m15Equiv.symm x)) = hammingNorm (m15 4) := by
    simp only [hammingNorm]
    exact Finset.card_bij (fun x _ => m15Equiv.symm x) (by simp) (by simp)
      (fun j hj => ⟨m15Equiv j, by simpa using hj, by simp⟩)
  have h7 : hammingNorm (m15 4) = 7 := by decide
  omega

end TriorthogonalRotations
