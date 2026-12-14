/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.Stabilizer.Syndrome
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.CompleteLattice.Basic

/-!
# Syndrome sectors

For a family `M : κ → Pauli ι` and a vector `s` of `F2 ^ κ` the *syndrome space* is the space of
the states on which `M i` acts as the sign `(-1) ^ s i` for every `i`. The syndrome space of `0`
is the space fixed by the family. A Pauli operator `E` maps the syndrome space of `s` onto that
of `s + syndrome M E`. For commuting Hermitian operators the syndrome spaces are pairwise
orthogonal and span the whole space; when `M` is a basis of a stabilizer `S` each of them has
the dimension of the code space, and the syndrome space of `syndrome M E` is the code space of
the conjugate stabilizer `S.conj E`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (eqs. (3.15)-(3.16)), p. 49, Section 3.4.1 (the decomposition of the Hilbert
space by error syndromes), p. 52, and Proposition 3.10, p. 53.

## Main definitions

* `Pauli.syndromeSpace M s`: the simultaneous eigenspace of the family `M` with signs `s`.

## Main statements

* `Pauli.map_syndromeSpace`: a Pauli operator shifts the syndrome spaces by its syndrome.
* `Pauli.iSup_syndromeSpace`, `Pauli.iSupIndep_syndromeSpace`,
  `Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace`: the orthogonal decomposition of the
  whole space.
* `StabCode.codeSpace_conj`: the code space of `S.conj E` is the image of the code space of
  `S` under `E`.
* `StabCode.IsBasis.finrank_syndromeSpace`: every syndrome space has dimension `2 ^ k`.
* `StabCode.forall_mulVec_eq_iff`: two Pauli operators act in the same way on the code space
  exactly when they differ by an element of the stabilizer (Proposition 3.10).
-/

open Matrix Module

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The syndrome space of `s` for the family `M`: the states on which each `M i` acts as the
sign `(-1) ^ s i` (Gottesman, Section 3.4.1, p. 52). -/
def syndromeSpace (M : κ → Pauli ι) (s : κ → F2) : QCode (ι → F2) where
  carrier := {ψ | ∀ i, toMatrix (M i) *ᵥ ψ = (-1 : ℂ) ^ (s i).val • ψ}
  add_mem' := by
    intro a b ha hb i
    rw [Matrix.mulVec_add, ha i, hb i, smul_add]
  zero_mem' := fun i => by rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := by
    intro c a ha i
    rw [Matrix.mulVec_smul, ha i, smul_comm]

theorem mem_syndromeSpace {M : κ → Pauli ι} {s : κ → F2} {ψ : (ι → F2) → ℂ} :
    ψ ∈ syndromeSpace M s ↔ ∀ i, toMatrix (M i) *ᵥ ψ = (-1 : ℂ) ^ (s i).val • ψ :=
  Iff.rfl

/-- The syndrome space of zero is the space fixed by the family. -/
theorem syndromeSpace_zero (M : κ → Pauli ι) : syndromeSpace M 0 = fixedSpace (Set.range M) := by
  ext ψ
  rw [mem_syndromeSpace, mem_fixedSpace, Set.forall_mem_range]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, ZMod.val_zero, pow_zero, one_smul]

/-- A Pauli operator `E` maps the syndrome space of `s` into that of `s + syndrome M E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem toMatrix_mulVec_mem_syndromeSpace {M : κ → Pauli ι} {s : κ → F2} (E : Pauli ι)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace M s) :
    toMatrix E *ᵥ ψ ∈ syndromeSpace M (s + syndrome M E) := by
  intro i
  rw [Matrix.mulVec_mulVec, GenPauli.toMatrix_mul_comm, ← syndrome_apply, phaseChar_toPhase,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hψ i, Matrix.mulVec_smul, smul_smul, Pi.add_apply]
  refine congrArg (· • _) ?_
  rw [← phaseChar_toPhase, ← phaseChar_toPhase, ← phaseChar_toPhase, map_add,
    AddChar.map_add_eq_mul, mul_comm]

/-- A Pauli operator `E` maps the syndrome space of `s` onto that of `s + syndrome M E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem map_syndromeSpace (M : κ → Pauli ι) (s : κ → F2) (E : Pauli ι) :
    (syndromeSpace M s).map (toMatrix E).mulVecLin = syndromeSpace M (s + syndrome M E) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun ψ hψ => by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact toMatrix_mulVec_mem_syndromeSpace E hψ) fun ψ hψ => ?_
  refine Submodule.mem_map.2 ⟨toMatrix E⁻¹ *ᵥ ψ, ?_, ?_⟩
  · have hmem := toMatrix_mulVec_mem_syndromeSpace E⁻¹ hψ
    rwa [syndrome_inv, add_assoc, F2.vec_add_self, add_zero] at hmem
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mulVec]

/-- Syndrome spaces of different syndromes for Hermitian operators are orthogonal
(Gottesman, Section 3.4.1, p. 52). -/
theorem star_dotProduct_eq_zero_of_mem_syndromeSpace {M : κ → Pauli ι}
    (hH : ∀ i, (M i).IsHermitian) {s s' : κ → F2} (h : s ≠ s') {ψ φ : (ι → F2) → ℂ}
    (hψ : ψ ∈ syndromeSpace M s) (hφ : φ ∈ syndromeSpace M s') : star ψ ⬝ᵥ φ = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have heq : (-1 : ℂ) ^ (s i).val * (star ψ ⬝ᵥ φ) = (-1 : ℂ) ^ (s' i).val * (star ψ ⬝ᵥ φ) := by
    calc (-1 : ℂ) ^ (s i).val * (star ψ ⬝ᵥ φ)
        = star ((-1 : ℂ) ^ (s i).val • ψ) ⬝ᵥ φ := by
          rw [star_smul, smul_dotProduct, smul_eq_mul, star_pow, star_neg, star_one]
      _ = star ((toMatrix (M i))ᴴ *ᵥ ψ) ⬝ᵥ φ := by
          rw [(isHermitian_toMatrix_iff.2 (hH i)).eq, hψ i]
      _ = star ψ ⬝ᵥ (toMatrix (M i) *ᵥ φ) := (Matrix.star_dotProduct_mulVec _ _ _).symm
      _ = (-1 : ℂ) ^ (s' i).val * (star ψ ⬝ᵥ φ) := by
          rw [hφ i, dotProduct_smul, smul_eq_mul]
  have hne : (-1 : ℂ) ^ (s i).val ≠ (-1 : ℂ) ^ (s' i).val := by
    rw [← phaseChar_toPhase, ← phaseChar_toPhase]
    exact fun h' => hi (F2.toPhase_injective (phaseChar_injective h'))
  by_contra h0
  exact hne (mul_right_cancel₀ h0 heq)

/-- The syndrome spaces of a family are independent (Gottesman, Section 3.4.1, p. 52). -/
theorem iSupIndep_syndromeSpace (M : κ → Pauli ι) : iSupIndep (syndromeSpace M) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ _ _ s hs
    exact absurd hs (Finset.notMem_empty s)
  | insert a t ha ih =>
    intro f hf hsum
    have ht : ∀ s ∈ t, f s = 0 := by
      intro s hs
      have hne : s ≠ a := fun h => ha (h ▸ hs)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      let c : (κ → F2) → ℂ := fun r => (-1 : ℂ) ^ (r i).val - (-1 : ℂ) ^ (a i).val
      have hc_mem : ∀ r ∈ t, c r • f r ∈ syndromeSpace M r :=
        fun r hr => (syndromeSpace M r).smul_mem _ (hf r (Finset.mem_insert_of_mem hr))
      have hc_sum : ∑ r ∈ t, c r • f r = 0 := by
        calc ∑ r ∈ t, c r • f r
            = c a • f a + ∑ r ∈ t, c r • f r := by simp [c]
          _ = ∑ r ∈ insert a t, c r • f r := by rw [Finset.sum_insert ha]
          _ = ∑ r ∈ insert a t, (toMatrix (M i) *ᵥ f r - (-1 : ℂ) ^ (a i).val • f r) :=
              Finset.sum_congr rfl fun r hr => by rw [hf r hr i, sub_smul]
          _ = (toMatrix (M i)).mulVecLin (∑ r ∈ insert a t, f r) -
                (-1 : ℂ) ^ (a i).val • (∑ r ∈ insert a t, f r) := by
              rw [Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
              rfl
          _ = 0 := by rw [hsum, map_zero, smul_zero, sub_zero]
      have hcs0 : c s • f s = 0 := ih (fun r => c r • f r) hc_mem hc_sum s hs
      have hcs : c s ≠ 0 := by
        refine sub_ne_zero.2 ?_
        rw [← phaseChar_toPhase, ← phaseChar_toPhase]
        exact fun h' => hi (F2.toPhase_injective (phaseChar_injective h'))
      exact (smul_eq_zero.1 hcs0).resolve_left hcs
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hst
    · rw [Finset.sum_insert ha, Finset.sum_eq_zero ht, add_zero] at hsum
      exact hsum
    · exact ht s hst

/-- The syndrome spaces of a finite family of commuting Hermitian Pauli operators span the
whole space (Gottesman, Section 3.4.1, p. 52). -/
theorem iSup_syndromeSpace [Finite κ] {M : κ → Pauli ι} (hH : ∀ i, (M i).IsHermitian)
    (hc : ∀ i j, Commute (M i) (M j)) : ⨆ s, syndromeSpace M s = ⊤ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let p : κ → F2 → Matrix (ι → F2) (ι → F2) ℂ :=
    fun j b => (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • toMatrix (M j))
  have hp_sum : ∀ j, p j 0 + p j 1 = 1 := fun j => by
    dsimp only [p]
    rw [ZMod.val_zero, show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, neg_one_smul,
      ← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hMp : ∀ j b, toMatrix (M j) * p j b = (-1 : ℂ) ^ b.val • p j b := fun j b => by
    dsimp only [p]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      toMatrix_mul_self_of_isHermitian (hH j), smul_comm ((-1 : ℂ) ^ b.val)]
    congr 1
    have hsq : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [smul_add, smul_smul, hsq, one_smul, add_comm]
  have hMp_comm : ∀ i j b, toMatrix (M i) * p j b = p j b * toMatrix (M i) := fun i j b => by
    dsimp only [p]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      (GenPauli.toMatrix_commute phaseChar (hc i j)).eq]
  let Q (t : Finset κ) (s : κ → F2) : QCode (ι → F2) :=
    { carrier := {φ | ∀ i ∈ t, toMatrix (M i) *ᵥ φ = (-1 : ℂ) ^ (s i).val • φ}
      add_mem' := fun {a b} ha hb i hi => by rw [Matrix.mulVec_add, ha i hi, hb i hi, smul_add]
      zero_mem' := fun i _ => by rw [Matrix.mulVec_zero, smul_zero]
      smul_mem' := fun c {a} ha i hi => by rw [Matrix.mulVec_smul, ha i hi, smul_comm] }
  have hmain : ∀ t : Finset κ, ⨆ s, Q t s = ⊤ := by
    intro t
    induction t using Finset.induction with
    | empty =>
      refine eq_top_iff.2 fun φ _ => Submodule.mem_iSup_of_mem 0 ?_
      intro i hi
      exact absurd hi (Finset.notMem_empty i)
    | insert j t hj ih =>
      rw [eq_top_iff, ← ih]
      refine iSup_le fun s φ hφ => ?_
      have hp_mem : ∀ b : F2, p j b *ᵥ φ ∈ Q (insert j t) (Function.update s j b) := by
        intro b i hi
        rcases Finset.mem_insert.1 hi with rfl | hit
        · rw [Function.update_self, Matrix.mulVec_mulVec, hMp _ b, Matrix.smul_mulVec]
        · have hij : i ≠ j := fun h => hj (h ▸ hit)
          rw [Function.update_of_ne hij, Matrix.mulVec_mulVec, hMp_comm i j b,
            ← Matrix.mulVec_mulVec, hφ i hit, Matrix.mulVec_smul]
      have hdecomp : φ = p j 0 *ᵥ φ + p j 1 *ᵥ φ := by
        rw [← Matrix.add_mulVec, hp_sum j, Matrix.one_mulVec]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem (Function.update s j 0) (hp_mem 0))
        (Submodule.mem_iSup_of_mem (Function.update s j 1) (hp_mem 1))
  have hQ_univ : ∀ s, Q Finset.univ s = syndromeSpace M s := fun s => by
    ext φ
    simp [Q, mem_syndromeSpace]
  simpa only [hQ_univ] using hmain Finset.univ

end Pauli

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- The syndrome space of zero for generators of a stabilizer is its code space. -/
theorem IsGeneratedBy.syndromeSpace_zero {M : κ → Pauli ι} (h : S.IsGeneratedBy M) :
    syndromeSpace M 0 = S.codeSpace := by
  rw [Pauli.syndromeSpace_zero, h.codeSpace_eq]

/-- The code space of the conjugate `S.conj E` is the image of the code space of `S` under `E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem codeSpace_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).codeSpace = S.codeSpace.map (toMatrix E).mulVecLin := by
  ext ψ
  rw [mem_codeSpace, Submodule.mem_map]
  constructor
  · intro hψ
    refine ⟨toMatrix E⁻¹ *ᵥ ψ, fun Q hQ => ?_, ?_⟩
    · have hEQ : E * Q * E⁻¹ ∈ S.conj E := mem_conj.2 (by simpa [mul_assoc] using hQ)
      calc toMatrix Q *ᵥ (toMatrix E⁻¹ *ᵥ ψ)
          = toMatrix E⁻¹ *ᵥ (toMatrix (E * Q * E⁻¹) *ᵥ ψ) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
            simp [mul_assoc]
        _ = toMatrix E⁻¹ *ᵥ ψ := by rw [hψ _ hEQ]
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
        Matrix.one_mulVec]
  · rintro ⟨φ, hφ, rfl⟩ P hP
    rw [Matrix.mulVecLin_apply]
    calc toMatrix P *ᵥ (toMatrix E *ᵥ φ)
        = toMatrix E *ᵥ (toMatrix (E⁻¹ * P * E) *ᵥ φ) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
          simp [mul_assoc]
      _ = toMatrix E *ᵥ φ := by rw [hφ _ (mem_conj.1 hP)]

/-- The elements of the normalizer map the code space onto itself. -/
theorem map_codeSpace_of_mem_normalizer {N : Pauli ι} (hN : N ∈ S.normalizer) :
    S.codeSpace.map (toMatrix N).mulVecLin = S.codeSpace := by
  rw [← codeSpace_conj, conj_eq_self_iff.2 hN]

/-- The elements of the normalizer preserve the code space. -/
theorem toMatrix_mulVec_mem_codeSpace {N : Pauli ι} (hN : N ∈ S.normalizer)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) : toMatrix N *ᵥ ψ ∈ S.codeSpace := by
  rw [← map_codeSpace_of_mem_normalizer hN]
  exact Submodule.mem_map_of_mem hψ

/-- The syndrome space of the syndrome of `E` is the code space of the conjugate `S.conj E`. -/
theorem IsGeneratedBy.syndromeSpace_syndrome {M : κ → Pauli ι} (h : S.IsGeneratedBy M)
    (E : Pauli ι) : syndromeSpace M (syndrome M E) = (S.conj E).codeSpace := by
  rw [codeSpace_conj, ← h.syndromeSpace_zero, map_syndromeSpace, zero_add]

/-- For a basis of a stabilizer every syndrome space has the dimension `2 ^ k` of the code
space (Gottesman, Section 3.4.1, p. 52). -/
theorem IsBasis.finrank_syndromeSpace {M : κ → Pauli ι} (h : S.IsBasis M) (s : κ → F2) :
    finrank ℂ (syndromeSpace M s) = 2 ^ S.numLogical := by
  obtain ⟨E, rfl⟩ := h.exists_syndrome_eq s
  rw [h.isGeneratedBy.syndromeSpace_syndrome, finrank_codeSpace, numLogical_conj]

/-- Two Pauli operators act in the same way on the code space exactly when they differ by an
element of the stabilizer
(Gottesman, Proposition 3.10, p. 53; the operators need not be in the normalizer). -/
theorem forall_mulVec_eq_iff {P Q : Pauli ι} :
    (∀ ψ ∈ S.codeSpace, toMatrix P *ᵥ ψ = toMatrix Q *ᵥ ψ) ↔ P⁻¹ * Q ∈ S := by
  rw [← mem_toSubgroup, ← S.pauliStabilizer_codeSpace, QCode.mem_pauliStabilizer]
  refine forall₂_congr fun ψ _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [map_mul, ← Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel,
      map_one, Matrix.one_mulVec]
  · calc toMatrix P *ᵥ ψ = toMatrix P *ᵥ (toMatrix (P⁻¹ * Q) *ᵥ ψ) := by rw [h]
      _ = toMatrix Q *ᵥ ψ := by
        rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel_left]

end StabCode
