/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Syndrome
import Mathlib.Data.ENat.Lattice

/-!
# Detection, correction and distance of a stabilizer, combinatorially

For a stabilizer `S` the Pauli operators that the code cannot detect are those of the
normalizer `N(S)` whose class is not in `S.hat`. This file states the resulting conditions on
sets of Pauli operators, the distance, and degeneracy, without any Hilbert space; the
equivalence with the conditions of the general theory of quantum codes is
`StabCode.detects_codeSpace_iff`, `StabCode.corrects_codeSpace_iff` and
`StabCode.distGE_codeSpace_iff` in `FTQCLean.Stabilizer.Hilbert.Detection`.

The distance is an element of `ℕ∞`. It is `⊤` exactly when the stabilizer encodes no qubit,
since then `N(S)` is `S` up to phases and no operator is undetectable.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Sections 3.3 and 3.4 (Theorems 3.4 and 3.5, Definition 3.9, Theorem 3.12), pp. 50-53.

## Main definitions

* `StabCode.DetectsPaulis S 𝓔`, `StabCode.CorrectsPaulis S 𝓔`: the conditions of Theorems 3.4
  and 3.5 on a set of Pauli operators.
* `StabCode.DistGE S d`: every element of `N(S)` of weight less than `d` is in `S` up to phase.
* `StabCode.distance S`: the least weight of an element of `N(S)` outside `S` up to phase.
* `StabCode.IsDegenerate S`: some nonidentity element of `S` has weight less than the distance
  (Definition 3.9); `StabCode.IsDegenerateFor S t`: some nonidentity element of `S` has weight
  at most `2 * t`.

## Main statements

* `StabCode.le_distance_iff`: `d ≤ S.distance` exactly when `S.DistGE d`.
* `StabCode.distance_eq_top_iff`: the distance is `⊤` exactly when `k = 0`.
* `StabCode.distGE_iff_correctsPaulis`: distance at least `2 t + 1` means that the Pauli
  operators of weight at most `t` are correctable.
* `StabCode.CorrectsPaulis.syndrome_eq_iff`: two errors of a correctable set have the same
  syndrome exactly when they differ by an element of the stabilizer up to phase
  (Theorem 3.12, corrected).
-/

/-- A symplectic vector of weight at most `2 * t` is `-a + b` for two vectors `a` and `b` of
weight at most `t`: restrict it to a set of at most `t` sites of its support and to the
complement of that set. -/
theorem Symp.exists_neg_add_eq_of_weight_le {ι K : Type*} [Fintype ι] [Ring K] [DecidableEq K]
    {v : Symp ι K} {t : ℕ} (hv : Symp.weight v ≤ 2 * t) :
    ∃ a b : Symp ι K, Symp.weight a ≤ t ∧ Symp.weight b ≤ t ∧ -a + b = v := by
  classical
  obtain ⟨s, hs, hcard⟩ :=
    Finset.exists_subset_card_eq (min_le_right t (Symp.support v).card)
  refine ⟨-Symp.restrict (s : Set ι) v, v - Symp.restrict (s : Set ι) v, ?_, ?_, by abel⟩
  · rw [Symp.weight_neg, Symp.weight]
    refine (Finset.card_le_card fun i hi => ?_).trans (hcard.le.trans (min_le_left _ _))
    by_contra his
    have hi' := Symp.mem_support.1 hi
    simp [show i ∉ (s : Set ι) from his] at hi'
  · rw [Symp.weight]
    refine (Finset.card_le_card (t := Symp.support v \ s) fun i hi => ?_).trans ?_
    · have hi' := Symp.mem_support.1 hi
      rw [Finset.mem_sdiff]
      by_cases his : i ∈ s
      · simp [show i ∈ (s : Set ι) from his] at hi'
      · refine ⟨Symp.mem_support.2 ?_, his⟩
        simpa [show i ∉ (s : Set ι) from his] using hi'
    · rw [Finset.card_sdiff_of_subset hs, hcard]
      rw [Symp.weight] at hv
      omega

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι]

/-- An operator of weight at most `2 * t` is, up to a phase, `E⁻¹ * F` for two operators of
weight at most `t`, and the class of `E⁻¹ * F` is that of the operator. -/
theorem exists_inv_mul_toSymp_eq {P : Pauli ι} {t : ℕ} (hP : P.weight ≤ 2 * t) :
    ∃ E F : Pauli ι, E.weight ≤ t ∧ F.weight ≤ t ∧ (E⁻¹ * F).toSymp = P.toSymp := by
  obtain ⟨a, b, ha, hb, hab⟩ := Symp.exists_neg_add_eq_of_weight_le (GenPauli.weight_def P ▸ hP)
  refine ⟨GenPauli.ofSymp a, GenPauli.ofSymp b, ?_, ?_, ?_⟩
  · rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
  · rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
  · rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp, hab]

/-- The weight of `E⁻¹ * F` is at most the sum of the weights. -/
theorem weight_inv_mul_le (E F : Pauli ι) : (E⁻¹ * F).weight ≤ E.weight + F.weight := by
  simpa using GenPauli.weight_mul_le E⁻¹ F

/-- The stabilizer `S` detects the set `𝓔` of Pauli operators: every member of `𝓔` that lies in
the normalizer `N(S)` is an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). -/
def DetectsPaulis (S : StabCode ι) (𝓔 : Set (Pauli ι)) : Prop :=
  ∀ E ∈ 𝓔, E ∈ S.normalizer → E.toSymp ∈ S.hat

/-- The stabilizer `S` corrects the set `𝓔` of Pauli operators: for `E`, `F` in `𝓔` the
operator `E⁻¹ * F`, if it lies in the normalizer `N(S)`, is an element of `S` up to phase
(Gottesman, Theorem 3.5, p. 51). -/
def CorrectsPaulis (S : StabCode ι) (𝓔 : Set (Pauli ι)) : Prop :=
  ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, E⁻¹ * F ∈ S.normalizer → (E⁻¹ * F).toSymp ∈ S.hat

theorem DetectsPaulis.mono {S : StabCode ι} {𝓔 𝓕 : Set (Pauli ι)} (h : S.DetectsPaulis 𝓕)
    (hs : 𝓔 ⊆ 𝓕) : S.DetectsPaulis 𝓔 :=
  fun E hE => h E (hs hE)

theorem CorrectsPaulis.mono {S : StabCode ι} {𝓔 𝓕 : Set (Pauli ι)} (h : S.CorrectsPaulis 𝓕)
    (hs : 𝓔 ⊆ 𝓕) : S.CorrectsPaulis 𝓔 :=
  fun E hE F hF => h E (hs hE) F (hs hF)

/-- Correcting a set of Pauli operators is detecting the products `E⁻¹ * F` of its members. -/
theorem correctsPaulis_iff_detectsPaulis {S : StabCode ι} {𝓔 : Set (Pauli ι)} :
    S.CorrectsPaulis 𝓔 ↔ S.DetectsPaulis {G | ∃ E ∈ 𝓔, ∃ F ∈ 𝓔, G = E⁻¹ * F} := by
  constructor
  · rintro h _ ⟨E, hE, F, hF, rfl⟩
    exact h E hE F hF
  · intro h E hE F hF
    exact h _ ⟨E, hE, F, hF, rfl⟩

/-- Two errors of a set that a stabilizer corrects have the same syndrome exactly when they
differ by an element of the stabilizer up to phase, and then they act in the same way on the
code (Gottesman, Theorem 3.12, p. 53).

**Book erratum:** the book states that a stabilizer code is nondegenerate (Definition 3.9)
exactly when the errors of every correctable set have distinct syndromes. This fails for the
five-qubit code, which is nondegenerate, and the correctable set made of the identity and one
of its generators. The statement here is what the argument proves; for errors of weight at most
`t` and distance at least `2 t + 1` it gives `syndrome_injOn_of_not_isDegenerateFor`. -/
theorem CorrectsPaulis.syndrome_eq_iff {S : StabCode ι} {M : κ → Pauli ι} {𝓔 : Set (Pauli ι)}
    (h : S.CorrectsPaulis 𝓔) (hM : S.IsGeneratedBy M) {E F : Pauli ι} (hE : E ∈ 𝓔)
    (hF : F ∈ 𝓔) : syndrome M E = syndrome M F ↔ (E⁻¹ * F).toSymp ∈ S.hat := by
  rw [hM.syndrome_eq_iff]
  exact ⟨h E hE F hF, mem_normalizer_of_toSymp_mem_hat⟩

/-! ### Distance -/

/-- The stabilizer `S` has distance at least `d`: every element of the normalizer `N(S)` of
weight less than `d` is an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). -/
def DistGE (S : StabCode ι) (d : ℕ) : Prop :=
  ∀ P ∈ S.normalizer, P.weight < d → P.toSymp ∈ S.hat

/-- The distance of a stabilizer: the least weight of an element of the normalizer `N(S)` that
is not an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). It is `⊤` when there is
no such element, that is, when the stabilizer encodes no qubit.

**Book ambiguity:** for a stabilizer state (`k = 0`) the set `N(S) \ S` of the book consists of
phases times elements of `S` only, and the book does not say what the distance is. Here it is
`⊤`, in agreement with `QCode.distance` for codes of dimension one. -/
noncomputable def distance (S : StabCode ι) : ℕ∞ :=
  ⨅ v : {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ v ∉ S.hat}, (Symp.weight v.val : ℕ∞)

/-- The distance condition in the symplectic space. -/
theorem distGE_iff_symp {S : StabCode ι} {d : ℕ} :
    S.DistGE d ↔ ∀ v ∈ Symp.dual S.hat, Symp.weight v < d → v ∈ S.hat := by
  constructor
  · intro h v hv hw
    have h1 := h (GenPauli.ofSymp v)
      (mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp])
    rwa [GenPauli.toSymp_ofSymp] at h1
  · intro h P hP hw
    exact h _ (mem_normalizer_iff_toSymp.1 hP) hw

/-- `d ≤ S.distance` exactly when `S` has distance at least `d`. -/
theorem le_distance_iff {S : StabCode ι} {d : ℕ} : (d : ℕ∞) ≤ S.distance ↔ S.DistGE d := by
  rw [distance, le_iInf_iff, distGE_iff_symp]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

theorem DistGE.anti {S : StabCode ι} {d e : ℕ} (h : S.DistGE e) (hde : d ≤ e) : S.DistGE d :=
  fun P hP hw => h P hP (lt_of_lt_of_le hw hde)

@[simp] theorem distGE_zero (S : StabCode ι) : S.DistGE 0 :=
  fun _ _ hw => absurd hw (Nat.not_lt_zero _)

/-- Every stabilizer has distance at least one. -/
theorem distGE_one (S : StabCode ι) : S.DistGE 1 := by
  intro P _ hw
  have h0 : P.toSymp = 0 := by
    have h1 := GenPauli.weight_eq_zero.1 (Nat.lt_one_iff.1 hw)
    rw [h1, GenPauli.toSymp_scalar]
  rw [h0]
  exact zero_mem _

/-- An element of the normalizer of weight less than the distance is an element of the
stabilizer up to a phase. -/
theorem DistGE.exists_scalar_mul_mem {S : StabCode ι} {d : ℕ} (h : S.DistGE d) {P : Pauli ι}
    (hP : P ∈ S.normalizer) (hw : P.weight < d) : ∃ a : ZMod 4, GenPauli.scalar a * P ∈ S :=
  toSymp_mem_hat_iff.1 (h P hP hw)

/-- Distance at least `d + 1` means that the Pauli operators of weight at most `d` are
detected (Gottesman, Theorem 3.4, p. 50). -/
theorem distGE_succ_iff_detectsPaulis {S : StabCode ι} {d : ℕ} :
    S.DistGE (d + 1) ↔ S.DetectsPaulis {P | P.weight ≤ d} :=
  forall_congr' fun _ => ⟨fun h hw hP => h hP (Nat.lt_succ_of_le hw),
    fun h hP hw => h (Nat.le_of_lt_succ hw) hP⟩

/-- A stabilizer has distance at least `2 t + 1` exactly when it corrects the Pauli operators
of weight at most `t` (Gottesman, Theorem 3.5, p. 51, with Theorem 2.7). -/
theorem distGE_iff_correctsPaulis {S : StabCode ι} {t : ℕ} :
    S.DistGE (2 * t + 1) ↔ S.CorrectsPaulis {P | P.weight ≤ t} := by
  constructor
  · intro h E hE F hF hN
    exact h _ hN (Nat.lt_succ_of_le ((weight_inv_mul_le E F).trans
      ((Nat.add_le_add hE hF).trans (by omega))))
  · intro h P hP hw
    obtain ⟨E, F, hE, hF, hEF⟩ := exists_inv_mul_toSymp_eq (Nat.le_of_lt_succ hw)
    rw [← hEF]
    exact h E hE F hF ((mem_normalizer_congr hEF).2 hP)

/-- The distance of a stabilizer is `⊤` exactly when it encodes no qubit
(Gottesman, Theorem 3.4, p. 50). -/
theorem distance_eq_top_iff {S : StabCode ι} : S.distance = ⊤ ↔ S.numLogical = 0 := by
  rw [distance, ENat.iInf_natCast_eq_top, numLogical_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm (fun v hv => by_contra fun hn => h.false ⟨v, hv, hn⟩) S.hat_le_dual
  · intro h
    exact ⟨fun v => v.property.2 (h.le v.property.1)⟩

/-- A stabilizer that encodes at least one qubit has an element of the dual of its classes that
is not one of its classes. -/
theorem nonempty_of_numLogical_ne_zero {S : StabCode ι} (h : S.numLogical ≠ 0) :
    Nonempty {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ v ∉ S.hat} := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  exact h (distance_eq_top_iff.1 (ENat.iInf_natCast_eq_top.2 hne))

/-- A stabilizer that encodes at least one qubit has distance at most the number of qubits
(Gottesman, Theorem 3.4, p. 50). -/
theorem distance_le_card {S : StabCode ι} (h : S.numLogical ≠ 0) :
    S.distance ≤ Fintype.card ι := by
  obtain ⟨v⟩ := nonempty_of_numLogical_ne_zero h
  exact (iInf_le _ v).trans (Nat.cast_le.2 (Symp.weight_le_card _))

/-- For a stabilizer that encodes at least one qubit the distance is the weight of some element
of the normalizer that is not in the stabilizer up to phase (Gottesman, Theorem 3.4, p. 50). -/
theorem exists_weight_eq_distance {S : StabCode ι} (h : S.numLogical ≠ 0) :
    ∃ P ∈ S.normalizer, P.toSymp ∉ S.hat ∧ (P.weight : ℕ∞) = S.distance := by
  have := nonempty_of_numLogical_ne_zero h
  obtain ⟨v, hv⟩ := ciInf_mem fun v : {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ v ∉ S.hat} =>
    (Symp.weight v.val : ℕ∞)
  refine ⟨GenPauli.ofSymp v.val, ?_, ?_, ?_⟩
  · rw [mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    exact v.property.1
  · rw [GenPauli.toSymp_ofSymp]
    exact v.property.2
  · rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp, distance, ← hv]

/-- Conjugation by a Pauli operator does not change the distance. -/
@[simp] theorem distance_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).distance = S.distance := by
  rw [distance, distance, hat_conj]

/-! ### Degeneracy -/

/-- A stabilizer is degenerate when it has a nonidentity element of weight less than the
distance (Gottesman, Definition 3.9, p. 52).

**Book ambiguity:** for `k = 0` the distance is `⊤` here, and every stabilizer other than the
trivial one is degenerate in this sense. -/
def IsDegenerate (S : StabCode ι) : Prop :=
  ∃ P ∈ S, P ≠ 1 ∧ (P.weight : ℕ∞) < S.distance

/-- A stabilizer is degenerate for errors of weight at most `t` when it has a nonidentity
element of weight at most `2 * t`: two different errors of weight at most `t` then act in the
same way on the code (Gottesman, Proposition 3.6, p. 51, for the errors of weight at most `t`). -/
def IsDegenerateFor (S : StabCode ι) (t : ℕ) : Prop :=
  ∃ P ∈ S, P ≠ 1 ∧ P.weight ≤ 2 * t

/-- A stabilizer is degenerate for errors of weight at most `t` exactly when two Pauli
operators of weight at most `t` with different classes differ by an element of the stabilizer
up to phase (Gottesman, Proposition 3.6, p. 51). -/
theorem isDegenerateFor_iff {S : StabCode ι} {t : ℕ} :
    S.IsDegenerateFor t ↔ ∃ E F : Pauli ι, E.weight ≤ t ∧ F.weight ≤ t ∧
      E.toSymp ≠ F.toSymp ∧ (E⁻¹ * F).toSymp ∈ S.hat := by
  constructor
  · rintro ⟨P, hP, h1, hw⟩
    obtain ⟨E, F, hE, hF, hEF⟩ := exists_inv_mul_toSymp_eq hw
    refine ⟨E, F, hE, hF, fun he => h1 (S.eq_one_of_toSymp_eq_zero hP ?_), hEF ▸ toSymp_mem_hat hP⟩
    rw [← hEF, GenPauli.toSymp_mul, GenPauli.toSymp_inv, he, neg_add_cancel]
  · rintro ⟨E, F, hE, hF, hne, hm⟩
    obtain ⟨P, hP, hPEF⟩ := mem_hat.1 hm
    refine ⟨P, hP, fun h1 => hne ?_, ?_⟩
    · rw [h1, GenPauli.toSymp_one, GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hPEF
      exact neg_add_eq_zero.1 hPEF.symm
    · rw [GenPauli.weight_congr hPEF]
      exact (weight_inv_mul_le E F).trans (by omega)

/-- A stabilizer of distance at least `2 t + 1` that is degenerate for errors of weight at
most `t` is degenerate. -/
theorem IsDegenerateFor.isDegenerate {S : StabCode ι} {t : ℕ} (h : S.IsDegenerateFor t)
    (hd : S.DistGE (2 * t + 1)) : S.IsDegenerate := by
  obtain ⟨P, hP, h1, hw⟩ := h
  refine ⟨P, hP, h1, lt_of_lt_of_le ?_ (le_distance_iff.2 hd)⟩
  exact Nat.cast_lt.2 (Nat.lt_succ_of_le hw)

/-- For a stabilizer of distance at least `2 t + 1` that is not degenerate for errors of weight
at most `t`, Pauli operators of weight at most `t` with the same syndrome have the same class
(Gottesman, Theorem 3.12, p. 53, in the form used for the quantum Hamming bound). -/
theorem syndrome_injOn_of_not_isDegenerateFor {S : StabCode ι} {M : κ → Pauli ι} {t : ℕ}
    (hM : S.IsGeneratedBy M) (hd : S.DistGE (2 * t + 1)) (hn : ¬ S.IsDegenerateFor t)
    {E F : Pauli ι} (hE : E.weight ≤ t) (hF : F.weight ≤ t)
    (h : syndrome M E = syndrome M F) : E.toSymp = F.toSymp := by
  have hm := ((distGE_iff_correctsPaulis.1 hd).syndrome_eq_iff hM hE hF).1 h
  by_contra hne
  exact hn (isDegenerateFor_iff.2 ⟨E, F, hE, hF, hne, hm⟩)

end StabCode
