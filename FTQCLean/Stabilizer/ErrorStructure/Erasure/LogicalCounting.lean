/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss
import FTQCLean.Stabilizer.CodeFamilies.EAQECC

/-!
# Counting the logical operators supported on a region

For a stabilizer code `S` on `ι` and a region `A`, let `g(A)` (`StabCode.logicalCount`) be the
number of independent logical operators supported on `A`: the dimension of the dual vectors of
`S.hat` supported on `A`, modulo the stabilizers supported on `A`.

**Theorem** (`StabCode.logicalCount_add_logicalCount_compl`). For complementary regions,
`g(A) + g(Aᶜ) = 2 k`.

So the `2 k` logical operators (`X̄` and `Z̄` for each logical qubit) split between any region
and its complement. In particular:

* `A` is correctable exactly when `g(A) = 0` (`StabCode.logicalCount_eq_zero_iff`);
* **cleaning:** if `A` is correctable, every logical operator has a representative supported on
  `Aᶜ`, `g(Aᶜ) = 2 k` (`StabCode.logicalCount_compl_of_correctsErasure`,
  `StabCode.exists_clean_of_correctsErasure`);
* a region and its complement cannot both be correctable unless `k = 0`
  (`StabCode.numLogical_eq_zero_of_correctsErasure_compl`);
* `g(A) ≤ 2 |A|` (`StabCode.logicalCount_le`), so a correctable region has a complement of at
  least `k` qubits (`StabCode.numLogical_le_card_compl_of_correctsErasure`).

The proof: the symplectic complement of `N ∩ P(A)` (`N` the dual of `S.hat`, `P(A)` the vectors
supported on `A`) is `S.hat + P(Aᶜ)`, so `dim (N ∩ P(A)) = 2 n - dim S.hat - 2 |Aᶜ| +
dim (S.hat ∩ P(Aᶜ))`; adding the same formula for `Aᶜ` gives `2 n - 2 dim S.hat = 2 k`.

Source: B. Yoshida and I. Chuang, *Framework for classifying logical operators in stabilizer
codes*, Phys. Rev. A 81, 052302 (2010), arXiv:1002.0085, Theorem 1; S. Bravyi and B. Terhal,
New J. Phys. 11, 043029 (2009), arXiv:0810.1983, Lemma 2 (cleaning).
-/

open Module

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of independent logical operators supported on the region `A`: the dimension of
the dual vectors of `S.hat` supported on `A` modulo the stabilizers supported on `A`. -/
noncomputable def logicalCount (S : StabCode ι) (A : Finset ι) : ℕ :=
  finrank F2 (Symp.dual S.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2)) -
    finrank F2 (S.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2))

variable (S : StabCode ι)

omit [DecidableEq ι] in
theorem hat_inf_le_dual_inf (A : Finset ι) :
    S.hat ⊓ Symp.supported (A : Set ι) ≤ Symp.dual S.hat ⊓ Symp.supported (A : Set ι) :=
  inf_le_inf_right _ S.hat_le_dual

/-- The dimension of the dual vectors supported on `A`, in terms of the stabilizers supported on
the complement. -/
theorem finrank_dual_inf_supported (A : Finset ι) :
    finrank F2 (Symp.dual S.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2)) +
      finrank F2 S.hat + 2 * Aᶜ.card =
    2 * Fintype.card ι +
      finrank F2 (S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι) :
        Submodule F2 (Symp ι F2)) := by
  have h1 := Symp.finrank_add_finrank_dual
    (Symp.dual S.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2))
  rw [Symp.dual_inf, Symp.dual_dual, Symp.dual_supported_eq, ← Finset.coe_compl] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S.hat
    (Symp.supported ((Aᶜ : Finset ι) : Set ι) : Submodule F2 (Symp ι F2))
  rw [Symp.finrank_supported] at h2
  omega

/-- **Yoshida–Chuang.** The logical operators supported on a region and on its complement
together number `2 k`. -/
theorem logicalCount_add_logicalCount_compl (A : Finset ι) :
    S.logicalCount A + S.logicalCount Aᶜ = 2 * S.numLogical := by
  have hA := S.finrank_dual_inf_supported A
  have hB := S.finrank_dual_inf_supported Aᶜ
  rw [compl_compl] at hB
  have mA := Submodule.finrank_mono (S.hat_inf_le_dual_inf A)
  have mB := Submodule.finrank_mono (S.hat_inf_le_dual_inf Aᶜ)
  have hc : A.card + Aᶜ.card = Fintype.card ι := Finset.card_add_card_compl A
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  unfold logicalCount
  omega

omit [DecidableEq ι] in
/-- A region is correctable exactly when no logical operator is supported on it. -/
theorem logicalCount_eq_zero_iff (A : Finset ι) :
    S.logicalCount A = 0 ↔ S.CorrectsErasure A := by
  rw [correctsErasure_iff_symp, logicalCount, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_le (S.hat_inf_le_dual_inf A) h
    rw [← heq]
    exact inf_le_left
  · intro h
    refine Submodule.finrank_mono fun v hv => ⟨h hv, hv.2⟩

omit [DecidableEq ι] in
/-- At most `2 |A|` independent logical operators are supported on `A`. -/
theorem logicalCount_le (A : Finset ι) : S.logicalCount A ≤ 2 * A.card := by
  have h := Submodule.finrank_mono
    (inf_le_right : Symp.dual S.hat ⊓ Symp.supported (A : Set ι) ≤ Symp.supported (A : Set ι))
  rw [Symp.finrank_supported] at h
  unfold logicalCount
  omega

omit [DecidableEq ι] in
/-- At most `2 k` independent logical operators are supported on any region. -/
theorem logicalCount_le_two_mul_numLogical (A : Finset ι) :
    S.logicalCount A ≤ 2 * S.numLogical := by
  classical
  have := S.logicalCount_add_logicalCount_compl A
  omega

/-- **Cleaning.** If `A` is correctable, all `2 k` logical operators are supported on `Aᶜ`. -/
theorem logicalCount_compl_of_correctsErasure {A : Finset ι} (hA : S.CorrectsErasure A) :
    S.logicalCount Aᶜ = 2 * S.numLogical := by
  have := S.logicalCount_add_logicalCount_compl A
  rw [(S.logicalCount_eq_zero_iff A).mpr hA] at this
  omega

/-- **Cleaning, representatives.** If `A` is correctable, every logical operator is equivalent,
up to a stabilizer, to one supported on `Aᶜ`. -/
theorem exists_clean_of_correctsErasure {A : Finset ι} (hA : S.CorrectsErasure A)
    {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat) :
    ∃ u ∈ S.hat, v + u ∈ Symp.supported ((Aᶜ : Finset ι) : Set ι) := by
  -- the dual vectors are the dual vectors supported on `Aᶜ` plus the stabilizers
  have hle : (Symp.dual S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι)) ⊔ S.hat ≤
      Symp.dual S.hat := sup_le inf_le_left S.hat_le_dual
  have hdim : finrank F2 (Symp.dual S.hat) ≤
      finrank F2 ((Symp.dual S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι)) ⊔ S.hat :
        Submodule F2 (Symp ι F2)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Symp.dual S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι)) S.hat
    have h2 : (Symp.dual S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι)) ⊓ S.hat =
        S.hat ⊓ Symp.supported ((Aᶜ : Finset ι) : Set ι) := by
      rw [inf_comm, ← inf_assoc, inf_eq_left.mpr S.hat_le_dual]
    rw [h2] at h1
    have h3 := S.logicalCount_compl_of_correctsErasure hA
    have h4 := Submodule.finrank_mono (S.hat_inf_le_dual_inf Aᶜ)
    have h5 := finrank_dual_hat S
    have h6 := S.rank_add_numLogical
    rw [rank] at h6
    unfold logicalCount at h3
    omega
  have hWN := Submodule.eq_of_le_of_finrank_le hle hdim
  rw [← hWN] at hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨z, hz, ?_⟩
  have hzz : z + z = 0 := funext fun j => CharTwo.add_self_eq_zero (z j)
  rw [add_assoc, hzz, add_zero]
  exact hy.2

/-- A region and its complement cannot both be correctable unless the code encodes nothing. -/
theorem numLogical_eq_zero_of_correctsErasure_compl {A : Finset ι} (hA : S.CorrectsErasure A)
    (hB : S.CorrectsErasure Aᶜ) : S.numLogical = 0 := by
  have := S.logicalCount_add_logicalCount_compl A
  rw [(S.logicalCount_eq_zero_iff A).mpr hA, (S.logicalCount_eq_zero_iff Aᶜ).mpr hB] at this
  omega

/-- If `A` is correctable, its complement has at least `k` qubits. -/
theorem numLogical_le_card_compl_of_correctsErasure {A : Finset ι} (hA : S.CorrectsErasure A) :
    S.numLogical ≤ Aᶜ.card := by
  have h1 := S.logicalCount_compl_of_correctsErasure hA
  have h2 := S.logicalCount_le Aᶜ
  omega

end StabCode
