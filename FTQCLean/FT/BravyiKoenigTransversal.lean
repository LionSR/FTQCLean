/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.BravyiKoenig

/-!
# Transversal gates of short codes are Clifford

A transversal gate `⨂ᵢ uᵢ` (a product of single-qubit unitaries) maps every operator supported on
a set `S` to one supported on `S`: it is locality preserving with the trivial enlargement
(`BravyiKoenig.isLocal_piKron`). The Bravyi–König argument then needs only a partition of the
qubits into correctable pieces, and counting gives the following (Pastawski–Yoshida):

* `BravyiKoenig.logicalLevel_one_transversal`: if the qubits split into two sets with fewer
  qubits than the distance — in particular if `n ≤ 2 (d - 1)`
  (`BravyiKoenig.logicalLevel_one_transversal_of_card_le`) — every transversal logical gate
  acts on the code as a logical Pauli operator up to phase.
* `BravyiKoenig.logicalLevel_two_transversal`: if the qubits split into three such sets — in
  particular if `n ≤ 3 (d - 1)` (`BravyiKoenig.logicalLevel_two_transversal_of_card_le`) —
  every transversal logical gate acts on the code as a logical Clifford gate.

For instance the `[[5, 1, 3]]` code has no transversal non-Clifford gate, while the
`[[15, 1, 3]]` Reed–Muller code, with its transversal `T`, has `15 > 3 · 2`.

Source: F. Pastawski and B. Yoshida, *Fault-tolerant logical gates in quantum error-correcting
codes*, Phys. Rev. A 91, 012305 (2015), arXiv:1408.1720, Theorem 2 and its corollaries;
S. Bravyi and R. König, Phys. Rev. Lett. 110, 170503 (2013).
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal gates preserve supports.** Conjugation by a product `⨂ᵢ uᵢ` of single-qubit
unitaries maps every operator supported on `S` to one supported on `S`. -/
theorem isSupportedOn_piKron_conj (u : ι → Matrix F2 F2 ℂ) (hu : ∀ i, u i * (u i)ᴴ = 1)
    {A : Op ι} {S : Finset ι} (hA : ManyBody.IsSupportedOn A S) :
    ManyBody.IsSupportedOn (piKronecker u * A * (piKronecker u)ᴴ) S := by
  set R : Op ι := piKronecker fun i => if i ∈ S then u i else 1
  set C : Op ι := piKronecker fun i => if i ∈ Finset.univ \ S then u i else 1
  have hRC : piKronecker u = R * C := by
    rw [piKronecker_mul]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hR : ManyBody.IsSupportedOn R S := ManyBody.isSupportedOn_piKronecker_ite S u
  have hC : ManyBody.IsSupportedOn C (Finset.univ \ S) := ManyBody.isSupportedOn_piKronecker_ite _ u
  have hcomm : C * A = A * C := hC.commute_of_disjoint hA Finset.sdiff_disjoint
  have hCC : C * Cᴴ = 1 := by
    rw [conjTranspose_piKronecker, piKronecker_mul, ← piKronecker_one]
    congr 1
    funext i
    by_cases hi : i ∈ Finset.univ \ S
    · simp only [hi, ite_true, hu]
    · simp only [hi, ite_false, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hRC, Matrix.conjTranspose_mul]
  have h : R * C * A * (Cᴴ * Rᴴ) = R * A * Rᴴ :=
    calc R * C * A * (Cᴴ * Rᴴ) = R * (C * A) * Cᴴ * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * (A * C) * Cᴴ * Rᴴ := by rw [hcomm]
      _ = R * A * (C * Cᴴ) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * A * Rᴴ := by rw [hCC, Matrix.mul_one]
  rw [h]
  exact (hR.mul hA).mul hR.conjTranspose

/-- A transversal gate is locality preserving with the trivial enlargement. -/
theorem isLocal_piKron (u : ι → Matrix F2 F2 ℂ) (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) : IsLocal (piKronecker u) id := by
  refine ⟨fun S => subset_rfl, fun S A hA => isSupportedOn_piKron_conj u hu hA,
    fun S A hA => ?_⟩
  have h := isSupportedOn_piKron_conj (fun i => (u i)ᴴ)
    (fun i => by rw [Matrix.conjTranspose_conjTranspose, hu']) hA
  rwa [← conjTranspose_piKronecker, Matrix.conjTranspose_conjTranspose] at h

section Stabilizer

variable {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}

/-- **Transversal gates of codes covered by two correctable sets are logical Paulis.** -/
theorem logicalLevel_one_transversal (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u)) {d : ℕ}
    (hd : S.DistGE d) (A B : Finset ι) (hAB : A ∪ B = Finset.univ) (hA : A.card < d)
    (hB : B.card < d) : LogicalLevel S.codeSpace (logicalPaulis S) 1 (piKronecker u) := by
  refine logicalLevel_one_of_correctsErasure hUl (isLocal_piKron u hu hu') monotone_id A
    (StabCode.correctsErasure_of_card_lt hd hA) (StabCode.correctsErasure_of_card_lt hd ?_)
  refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hB
  have hi' : i ∈ A ∪ B := hAB ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hi' with h | h
  · exact absurd h (Finset.mem_sdiff.mp hi).2
  · exact h

/-- **Transversal gates of codes covered by three correctable sets are logical Cliffords.** -/
theorem logicalLevel_two_transversal (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u)) {d : ℕ}
    (hd : S.DistGE d) (A B C : Finset ι) (hABC : A ∪ B ∪ C = Finset.univ) (hA : A.card < d)
    (hB : B.card < d) (hC : C.card < d) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 (piKronecker u) := by
  refine logicalLevel_two_of_distGE hUl (isLocal_piKron u hu hu') monotone_id hd A B hA hB ?_
  refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hC
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
  have hi' : i ∈ A ∪ B ∪ C := hABC ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hi' with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact absurd h (Finset.mem_sdiff.mp h1).2
    · exact absurd h (Finset.mem_sdiff.mp h2).2
  · exact h

/-- The qubits with index in `[a, b)` under a numbering. -/
def block (e : ι ≃ Fin (Fintype.card ι)) (a b : ℕ) : Finset ι :=
  Finset.univ.filter fun i => a ≤ (e i).val ∧ (e i).val < b

omit [DecidableEq ι] in
theorem card_block_le (e : ι ≃ Fin (Fintype.card ι)) (a b : ℕ) : (block e a b).card ≤ b - a := by
  have h : ((block e a b).image fun i => (e i).val) ⊆ Finset.Ico a b := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Ico.mpr hi
  rw [← Finset.card_image_of_injective _ fun i j h => e.injective (Fin.ext h)]
  exact (Finset.card_le_card h).trans (Nat.card_Ico a b).le

/-- **Pastawski–Yoshida: transversal gates of `[[n, k, d]]` codes with `n ≤ 3 (d - 1)` are
logical Cliffords.** -/
theorem logicalLevel_two_transversal_of_card_le (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u)) {d : ℕ}
    (hd : S.DistGE d) (hd0 : 0 < d) (hn : Fintype.card ι ≤ 3 * (d - 1)) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 (piKronecker u) := by
  set e := Fintype.equivFin ι
  refine logicalLevel_two_transversal hu hu' hUl hd (block e 0 (d - 1))
    (block e (d - 1) (2 * (d - 1))) (block e (2 * (d - 1)) (3 * (d - 1))) ?_
    ((card_block_le e _ _).trans_lt (by omega)) ((card_block_le e _ _).trans_lt (by omega))
    ((card_block_le e _ _).trans_lt (by omega))
  refine Finset.eq_univ_of_forall fun i => ?_
  have hi := (e i).isLt
  simp only [block, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **Transversal gates of `[[n, k, d]]` codes with `n ≤ 2 (d - 1)` are logical Paulis.** -/
theorem logicalLevel_one_transversal_of_card_le (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKronecker u)) {d : ℕ}
    (hd : S.DistGE d) (hd0 : 0 < d) (hn : Fintype.card ι ≤ 2 * (d - 1)) :
    LogicalLevel S.codeSpace (logicalPaulis S) 1 (piKronecker u) := by
  set e := Fintype.equivFin ι
  refine logicalLevel_one_transversal hu hu' hUl hd (block e 0 (d - 1))
    (block e (d - 1) (2 * (d - 1))) ?_ ((card_block_le e _ _).trans_lt (by omega))
    ((card_block_le e _ _).trans_lt (by omega))
  refine Finset.eq_univ_of_forall fun i => ?_
  have hi := (e i).isLt
  simp only [block, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

end Stabilizer

end BravyiKoenig
