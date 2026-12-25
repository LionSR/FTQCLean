/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS

/-!
# Information sets of a CSS code

A state is encoded in a CSS code without fault tolerance as follows: put some qubits `KX` in `|0⟩`,
some qubits `KZ` in `|+⟩` and the logical state on the others, and measure the checks. This gives
the encoded state, up to a Pauli operator, if `KX` and `KZ` are disjoint, every `X`-type stabilizer
is determined by its values on `KX` and every `Z`-type stabilizer by its values on `KZ`, and these
values are arbitrary. This file proves that such sets exist.

* `LinearCode.exists_infoSet`: if the values on `U` determine the codewords, `U` contains an
  information set. `LinearCode.card_infoSet`: its size is the dimension of the code.
* `CSSCode.exists_infoSets`: the sets `KX` and `KZ`.

Gottesman's text describes the encoding for the standard form of a stabilizer code after some
Hadamard gates, where all the other qubits are in `|0⟩`. For the CSS code itself both states are
needed: a check which measures a logical operator on qubits in `|0⟩` would destroy the state.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5 (the encoding of ancillas by the measurement of the checks).
-/

open Finset Matrix

namespace LinearCode

variable {K ι : Type*} [Field K]

/-- **A set that determines the codewords contains an information set**: the values of a codeword on
`I` determine it and are arbitrary. -/
theorem exists_infoSet (V : LinearCode K ι) (U : Finset ι)
    (hU : ∀ v ∈ V, (∀ i ∈ U, v i = 0) → v = 0) :
    ∃ I ⊆ U, (∀ v ∈ V, (∀ i ∈ I, v i = 0) → v = 0) ∧
      ∀ y : ι → K, ∃ v ∈ V, ∀ i ∈ I, v i = y i := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : ∃ i ∈ U, ∀ v ∈ V, (∀ j ∈ U.erase i, v j = 0) → v = 0
    · obtain ⟨i, hi, h⟩ := h
      obtain ⟨I, hI, h'⟩ := ih _ (erase_ssubset hi) h
      exact ⟨I, hI.trans (erase_subset _ _), h'⟩
    · push Not at h
      choose! v hv hv0 hne using h
      have hvi : ∀ i ∈ U, v i i ≠ 0 := fun i hi h0 => hne i hi <| hU _ (hv i hi) fun j hj => by
        by_cases hji : j = i
        · exact hji ▸ h0
        · exact hv0 i hi j (mem_erase.2 ⟨hji, hj⟩)
      refine ⟨U, Subset.rfl, hU, fun y => ⟨∑ i ∈ U, (y i * (v i i)⁻¹) • v i,
        V.sum_mem fun i hi => V.smul_mem _ (hv i hi), fun j hj => ?_⟩⟩
      rw [Finset.sum_apply, sum_eq_single_of_mem j hj fun i hi hij => by
        rw [Pi.smul_apply, hv0 i hi j (mem_erase.2 ⟨hij.symm, hj⟩), smul_zero]]
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (hvi j hj), mul_one]

/-- The size of an information set is the dimension of the code. -/
theorem card_infoSet {V : LinearCode K ι} {I : Finset ι}
    (h0 : ∀ v ∈ V, (∀ i ∈ I, v i = 0) → v = 0) (h1 : ∀ y : ι → K, ∃ v ∈ V, ∀ i ∈ I, v i = y i) :
    #I = Module.finrank K V := by
  classical
  let f : V →ₗ[K] (I → K) := (LinearMap.funLeft K K ((↑) : I → ι)).comp V.subtype
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun v hv => Subtype.ext (h0 v v.property fun i hi => congrFun hv ⟨i, hi⟩)
    · intro y
      obtain ⟨v, hv, h⟩ := h1 fun i => if hi : i ∈ I then y ⟨i, hi⟩ else 0
      refine ⟨⟨v, hv⟩, funext fun i => (h i i.property).trans ?_⟩
      rw [dite_eq_left i.property]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

end LinearCode

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **Disjoint information sets of the two stabilizer codes of a CSS code.** -/
theorem exists_infoSets (C : CSSCode ι) :
    ∃ KX KZ : Finset ι, Disjoint KX KZ ∧
      ((∀ x ∈ C.C_X, (∀ i ∈ KX, x i = 0) → x = 0) ∧
        ∀ y : ι → F2, ∃ x ∈ C.C_X, ∀ i ∈ KX, x i = y i) ∧
      (∀ z ∈ C.C_Z, (∀ i ∈ KZ, z i = 0) → z = 0) ∧
        ∀ y : ι → F2, ∃ z ∈ C.C_Z, ∀ i ∈ KZ, z i = y i := by
  classical
  obtain ⟨KX, -, hX0, hX1⟩ := LinearCode.exists_infoSet C.C_X univ
    fun x _ h => funext fun i => h i (mem_univ i)
  obtain ⟨KZ, hKZ, hZ⟩ := LinearCode.exists_infoSet C.C_Z KXᶜ fun z hz h => by
    funext i
    by_cases hi : i ∈ KX
    · obtain ⟨x, hx, hxi⟩ := hX1 (Pi.single i 1)
      have h2 := LinearCode.mem_dual.1 (C.orth hx) z hz
      rw [dotProduct, sum_eq_single i (fun j _ hj => ?_) fun h => absurd (mem_univ i) h,
        hxi i hi, Pi.single_eq_same] at h2
      · simpa using h2
      · by_cases hjK : j ∈ KX
        · rw [hxi j hjK, Pi.single_eq_of_ne hj]
          simp
        · rw [h j (mem_compl.2 hjK)]
          simp
    · exact h i (mem_compl.2 hi)
  exact ⟨KX, KZ, disjoint_left.2 fun i hi hi' => mem_compl.1 (hKZ hi') hi, ⟨hX0, hX1⟩, hZ⟩

end CSSCode
