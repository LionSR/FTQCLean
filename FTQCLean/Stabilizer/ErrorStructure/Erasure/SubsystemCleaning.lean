/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CSSCleaning
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting
import FTQCLean.Stabilizer.CodeFamilies.Subsystem

/-!
# Cleaning for subsystem codes: bare and dressed logical operators

For a subsystem code with gauge classes `G` and stabilizer classes `S = G ∩ G^⊥`, the *bare*
logical operators are the dual of `G` modulo `S`, and the *dressed* logical operators the dual of
`S` modulo `G`; each quotient has dimension `2 k`. For a region `A` let

* `bareCount A`: the dimension of the bare logical operators supported on `A`, modulo the
  stabilizers supported on `A`;
* `dressedCount A`: the dimension of the dressed logical operators supported on `A`, modulo the
  gauge operators supported on `A`.

**Theorem** (Bravyi, `SubsystemCode.bareCount_add_dressedCount_compl`). For complementary regions,
`bareCount A + dressedCount Aᶜ = 2 k`.

Consequences:
* if no nontrivial dressed logical operator is supported on `A` (in particular if `|A|` is below the
  dressed distance), every bare logical operator can be moved off `A` by a stabilizer
  (`SubsystemCode.exists_bare_clean`);
* if no nontrivial bare logical operator is supported on `A`, every dressed logical operator can be
  moved off `A` by a gauge operator (`SubsystemCode.exists_dressed_clean`).

The linear algebra is one formula (`Symp.finrank_dual_inf_supported_add`): for any subspace `V`,
`dim (V^⊥ ∩ P(A)) + dim V + 2 |Aᶜ| = 2 n + dim (V ∩ P(Aᶜ))`, `P(A)` the vectors supported on `A`.
For stabilizer codes (`G = S`) it gives back `StabCode.logicalCount_add_logicalCount_compl`.

Source: S. Bravyi, *Subsystem codes with spatially local generators*, Phys. Rev. A 83, 012320
(2011), arXiv:1008.1029, Lemma 2.
-/

open Module

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `dim (V^⊥ ∩ P(A)) + dim V + 2 |Aᶜ| = 2 n + dim (V ∩ P(Aᶜ))`. -/
theorem finrank_dual_inf_supported_add (V : Submodule F2 (Symp ι F2)) (A : Finset ι) :
    finrank F2 (dual V ⊓ supported (A : Set ι) : Submodule F2 (Symp ι F2)) + finrank F2 V +
      2 * Aᶜ.card =
    2 * Fintype.card ι +
      finrank F2 (V ⊓ supported ((Aᶜ : Finset ι) : Set ι) : Submodule F2 (Symp ι F2)) := by
  have h1 := finrank_add_finrank_dual
    (dual V ⊓ supported (A : Set ι) : Submodule F2 (Symp ι F2))
  rw [dual_inf, dual_dual, dual_supported_eq, ← Finset.coe_compl] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V
    (supported ((Aᶜ : Finset ι) : Set ι) : Submodule F2 (Symp ι F2))
  rw [finrank_supported] at h2
  omega

/-- **Cleaning in the symplectic space.** If every vector of `H^⊥` supported on `A` lies in
`W`, every vector of `W^⊥` is, up to `H`, supported on `Aᶜ`: the dual of `H^⊥ ∩ P(A)` is
`H + P(Aᶜ)`. This is the cleaning step for both the stabilizer and the subsystem case. -/
theorem exists_clean {W H : Submodule F2 (Symp ι F2)} {A : Finset ι}
    (hA : dual H ⊓ supported (A : Set ι) ≤ W) {v : Symp ι F2} (hv : v ∈ dual W) :
    ∃ u ∈ H, v + u ∈ supported ((Aᶜ : Finset ι) : Set ι) := by
  have h := dual_le_dual hA hv
  rw [dual_inf, dual_dual, dual_supported_eq, ← Finset.coe_compl] at h
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 h
  exact ⟨-u, neg_mem hu, by rwa [add_right_comm, add_neg_cancel, zero_add]⟩

end Symp

namespace SubsystemCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : SubsystemCode ι)

/-- The bare logical operators supported on `A`, modulo the stabilizers supported on `A`. -/
noncomputable def bareCount (A : Finset ι) : ℕ :=
  finrank F2 (Symp.dual C.gaugeHat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2)) -
    finrank F2 (C.stab.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2))

/-- The dressed logical operators supported on `A`, modulo the gauge operators supported on `A`. -/
noncomputable def dressedCount (A : Finset ι) : ℕ :=
  finrank F2 (Symp.dual C.stab.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2)) -
    finrank F2 (C.gaugeHat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2))

/-- **Bravyi.** The bare logical operators supported on a region and the dressed logical operators
supported on its complement together number `2 k`. -/
theorem bareCount_add_dressedCount_compl (A : Finset ι) :
    C.bareCount A + C.dressedCount Aᶜ = 2 * C.numLogical := by
  have e1 := Symp.finrank_dual_inf_supported_add C.gaugeHat A
  have e2 := Symp.finrank_dual_inf_supported_add C.stab.hat Aᶜ
  rw [compl_compl] at e2
  have m1 := Submodule.finrank_mono (inf_le_inf_right (Symp.supported (A : Set ι))
    C.hat_le_dual_gaugeHat)
  have m2 := Submodule.finrank_mono (inf_le_inf_right (Symp.supported ((Aᶜ : Finset ι) : Set ι))
    C.gaugeHat_le_dual_hat)
  have hG := C.finrank_gaugeHat
  have hn := C.rank_add_numGauge_add_numLogical
  have hc : A.card + Aᶜ.card = Fintype.card ι := Finset.card_add_card_compl A
  rw [StabCode.rank] at hG hn
  unfold bareCount dressedCount
  omega

omit [DecidableEq ι] in
/-- No nontrivial dressed logical operator is supported on `A` exactly when `dressedCount A = 0`.
-/
theorem dressedCount_eq_zero_iff (A : Finset ι) :
    C.dressedCount A = 0 ↔
      Symp.dual C.stab.hat ⊓ Symp.supported (A : Set ι) ≤ C.gaugeHat :=
  Submodule.finrank_inf_sub_finrank_inf_eq_zero_iff C.gaugeHat_le_dual_hat _

omit [DecidableEq ι] in
/-- No nontrivial bare logical operator is supported on `A` exactly when `bareCount A = 0`. -/
theorem bareCount_eq_zero_iff (A : Finset ι) :
    C.bareCount A = 0 ↔
      Symp.dual C.gaugeHat ⊓ Symp.supported (A : Set ι) ≤ C.stab.hat :=
  Submodule.finrank_inf_sub_finrank_inf_eq_zero_iff C.hat_le_dual_gaugeHat _

/-- If no nontrivial dressed logical operator is supported on `A`, all `2 k` bare logical
operators are supported on `Aᶜ`. -/
theorem bareCount_compl_of_dressedCount_eq_zero {A : Finset ι} (hA : C.dressedCount A = 0) :
    C.bareCount Aᶜ = 2 * C.numLogical := by
  have := C.bareCount_add_dressedCount_compl Aᶜ
  rw [compl_compl, hA] at this
  omega

/-- If no nontrivial bare logical operator is supported on `A`, all `2 k` dressed logical
operators are supported on `Aᶜ`. -/
theorem dressedCount_compl_of_bareCount_eq_zero {A : Finset ι} (hA : C.bareCount A = 0) :
    C.dressedCount Aᶜ = 2 * C.numLogical := by
  have := C.bareCount_add_dressedCount_compl A
  rw [hA] at this
  omega

/-- **Cleaning bare logical operators.** If no nontrivial dressed logical operator is supported on
`A`, every bare logical operator is equivalent, up to a stabilizer, to one supported on `Aᶜ`. -/
theorem exists_bare_clean {A : Finset ι}
    (hA : Symp.dual C.stab.hat ⊓ Symp.supported (A : Set ι) ≤ C.gaugeHat)
    {v : Symp ι F2} (hv : v ∈ Symp.dual C.gaugeHat) :
    ∃ u ∈ C.stab.hat, v + u ∈ Symp.supported ((Aᶜ : Finset ι) : Set ι) :=
  Symp.exists_clean hA hv

/-- **Cleaning dressed logical operators.** If no nontrivial bare logical operator is supported on
`A`, every dressed logical operator is equivalent, up to a gauge operator, to one supported on
`Aᶜ`. -/
theorem exists_dressed_clean {A : Finset ι}
    (hA : Symp.dual C.gaugeHat ⊓ Symp.supported (A : Set ι) ≤ C.stab.hat)
    {v : Symp ι F2} (hv : v ∈ Symp.dual C.stab.hat) :
    ∃ u ∈ C.gaugeHat, v + u ∈ Symp.supported ((Aᶜ : Finset ι) : Set ι) :=
  Symp.exists_clean hA hv

omit [DecidableEq ι] in
/-- A region of fewer qubits than the dressed distance supports no nontrivial dressed logical
operator. -/
theorem dual_hat_inf_supported_le_of_card_lt {d : ℕ} (hd : C.DressedDistGE d) {A : Finset ι}
    (hA : A.card < d) :
    Symp.dual C.stab.hat ⊓ Symp.supported (A : Set ι) ≤ C.gaugeHat := by
  intro v ⟨hvD, hvA⟩
  refine (dressedDistGE_iff_symp.mp hd) v hvD (lt_of_le_of_lt ?_ hA)
  rw [Symp.weight]
  exact Finset.card_le_card (Finset.coe_subset.mp (Symp.mem_supported_iff.mp hvA))

/-- **Bare logical operators avoid small regions.** Every bare logical operator can be moved off
any region of fewer qubits than the dressed distance by a stabilizer. -/
theorem exists_bare_clean_of_card_lt {d : ℕ} (hd : C.DressedDistGE d) {A : Finset ι}
    (hA : A.card < d) {v : Symp ι F2} (hv : v ∈ Symp.dual C.gaugeHat) :
    ∃ u ∈ C.stab.hat, v + u ∈ Symp.supported ((Aᶜ : Finset ι) : Set ι) :=
  C.exists_bare_clean (C.dual_hat_inf_supported_le_of_card_lt hd hA) hv

end SubsystemCode
