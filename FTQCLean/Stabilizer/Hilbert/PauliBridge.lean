/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Pauli.Weight
import FTQCLean.Quantum.Code.Distance
/-!
# Pauli matrices as local operators

The matrix of an element of a Pauli group is supported, as an operator on the register, on the
support of the element, and its weight as an operator is the weight of the element. The
matrices of the elements supported on a set of sites span the operators supported on that set,
and those of the elements of weight at most `t` span the errors on at most `t` sites. Hence a
code on qubits corrects all errors on `t` qubits as soon as it corrects the Pauli operators of
weight at most `t`, and its distance can be read on the Pauli operators.

The statements about supports hold for the representation of any Pauli group `GenPauli ι φ` by
a character of its phases; they are stated in that generality and specialised to qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Definition 1.9 and Corollary 2.5 with the remark after it, pp. 18 and 33-34, and
Section 3.2, p. 45.

## Main statements

* `GenPauli.isSupportedOn_toMatrix_iff`: the matrix of `P` is supported on `T` exactly when
  the support of `P` is contained in `T`.
* `GenPauli.opWeight_toMatrix`: the two notions of weight agree.
* `GenPauli.span_toMatrix_weight_le`: the matrices of the elements of weight at most `t` span
  the errors on at most `t` sites.
* `QCode.corrects_siteErrors_iff_pauli`: Corollary 2.5 for Pauli errors.
* `QCode.distGE_iff_pauli`: the distance of a code on qubits is decided by Pauli operators.
-/

open Matrix

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] {φ : K →+ A}

/-- The matrix of an element of a Pauli group is supported on the support of the element
(Gottesman, Definition 1.9, p. 18, and Section 3.2, p. 45). -/
theorem isSupportedOn_toMatrix (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    ManyBody.IsSupportedOn (X := fun _ : ι => K) (toMatrix χ P) P.support := by
  refine ⟨fun t s ⟨v, hv, hne⟩ => ?_, fun t s t' s' h1 h2 h3 h4 => ?_⟩
  · have hvx : P.x v = 0 := (by simpa [mem_support] using hv : P.x v = 0 ∧ P.z v = 0).1
    rw [toMatrix_apply, ite_eq_right]
    intro h
    exact hne (by simpa [hvx] using congrFun h v)
  · have hiff : t = s + P.x ↔ t' = s' + P.x := by
      simp only [funext_iff, Pi.add_apply]
      refine forall_congr' fun v => ?_
      by_cases hv : v ∈ P.support
      · rw [h1 v hv, h2 v hv]
      · have hvx : P.x v = 0 := (by simpa [mem_support] using hv : P.x v = 0 ∧ P.z v = 0).1
        simp [hvx, h3 v hv, h4 v hv]
    have hdot : P.z ⬝ᵥ s = P.z ⬝ᵥ s' := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ P.support
      · rw [h2 v hv]
      · have hvz : P.z v = 0 := (by simpa [mem_support] using hv : P.x v = 0 ∧ P.z v = 0).2
        simp [hvz]
    simp only [toMatrix_apply, hiff, hdot]

/-- The matrix of an element of a Pauli group is supported on a set of sites exactly when the
support of the element is contained in it (Gottesman, Definition 1.9, p. 18). -/
theorem isSupportedOn_toMatrix_iff (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (P : GenPauli ι φ) (T : Finset ι) :
    ManyBody.IsSupportedOn (X := fun _ : ι => K) (toMatrix χ P) T ↔ P.support ⊆ T := by
  refine ⟨fun hM => ?_, fun h => (isSupportedOn_toMatrix χ P).mono h⟩
  have hPx : ∀ v ∉ T, P.x v = 0 := fun v hv => by
    by_contra hxv
    have h0 := hM.apply_eq_zero hv (σ := P.x) (τ := 0) hxv
    rw [toMatrix_apply, ite_eq_left (zero_add _).symm] at h0
    exact mul_ne_zero (addChar_ne_zero _ _) (addChar_ne_zero _ _) h0
  intro i hi
  by_contra hiT
  have hz : P.z i ≠ 0 := (mem_support.mp hi).resolve_left (not_not.mpr (hPx i hiT))
  apply hψ hz
  ext a
  have heq := hM.2 P.x 0 (Pi.single i a + P.x) (Pi.single i a)
    (fun v hv => by
      have hvi : v ≠ i := fun h => hiT (h ▸ hv)
      simp [hvi])
    (fun v hv => by
      have hvi : v ≠ i := fun h => hiT (h ▸ hv)
      simp [hvi])
    (fun v hv => by simp [hPx v hv])
    (fun v hv => by simp [hPx v hv])
  rw [toMatrix_apply, toMatrix_apply, ite_eq_left (zero_add _).symm, ite_eq_left rfl,
    dotProduct_zero, map_zero, AddChar.map_zero_eq_one, mul_one, dotProduct_single] at heq
  have h1 : χ (φ (P.z i * a)) = 1 :=
    (mul_eq_left₀ (addChar_ne_zero χ P.phase)).mp heq.symm
  simpa [AddChar.mulShift_apply] using h1

/-- The weight of the matrix of an element of a Pauli group, as an operator on the register,
is the weight of the element (Gottesman, Definition 1.9, p. 18). -/
theorem opWeight_toMatrix (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    (P : GenPauli ι φ) :
    Matrix.opWeight (X := fun _ : ι => K) (toMatrix χ P) = P.weight := by
  have hsupp : Matrix.opSupport (X := fun _ : ι => K) (toMatrix χ P) = P.support :=
    Finset.Subset.antisymm
      (Matrix.opSupport_subset_iff.mpr (isSupportedOn_toMatrix χ P))
      ((isSupportedOn_toMatrix_iff χ hψ P _).mp (Matrix.isSupportedOn_opSupport _))
  rw [Matrix.opWeight, hsupp, weight_eq_card_support]

private theorem trace_toMatrix_mul_eq_zero_of_not_subset (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) {P : GenPauli ι φ} {T : Finset ι}
    (hP : ¬ P.support ⊆ T) {M : Matrix (ι → K) (ι → K) ℂ}
    (hM : ManyBody.IsSupportedOn (X := fun _ : ι => K) M T) :
    (toMatrix χ P * M).trace = 0 := by
  have htr : (toMatrix χ P * M).trace =
      χ P.phase * ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) := by
    rw [Matrix.trace, Finset.mul_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [toMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_assoc]
  rw [htr]
  by_cases hx : ∀ v ∉ T, P.x v = 0
  · obtain ⟨i, hiP, hiT⟩ := Finset.not_subset.mp hP
    have hz : P.z i ≠ 0 := (mem_support.mp hiP).resolve_left (not_not.mpr (hx i hiT))
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ hz)
    simp only [AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply] at ha
    have hsum : ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) = 0 := by
      have hS : χ (φ (P.z i * a)) * ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) =
          ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) := by
        rw [Finset.mul_sum]
        let e : (ι → K) ≃ (ι → K) :=
          { toFun := fun s => s + Pi.single i a
            invFun := fun s => s - Pi.single i a
            left_inv := fun s => add_sub_cancel_right s _
            right_inv := fun s => sub_add_cancel s _ }
        refine Fintype.sum_equiv e _ _ fun s => ?_
        have hMeq : M (s + Pi.single i a) (s + Pi.single i a + P.x) = M s (s + P.x) :=
          hM.2 _ _ _ _
            (fun v hv => by
              have hvi : v ≠ i := fun h => hiT (h ▸ hv)
              simp [hvi])
            (fun v hv => by
              have hvi : v ≠ i := fun h => hiT (h ▸ hv)
              simp [hvi])
            (fun v hv => by simp [hx v hv])
            (fun v hv => by simp [hx v hv])
        dsimp only [e, Equiv.coe_fn_mk]
        rw [hMeq, dotProduct_add, dotProduct_single, map_add, AddChar.map_add_eq_mul]
        ring
      have hmul : (χ (φ (P.z i * a)) - 1) *
          ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) = 0 := by
        rw [sub_mul, one_mul, hS, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha)
    rw [hsum, mul_zero]
  · push Not at hx
    obtain ⟨j, hjT, hjx⟩ := hx
    have hsum : ∑ s : ι → K, χ (φ (P.z ⬝ᵥ s)) * M s (s + P.x) = 0 :=
      Finset.sum_eq_zero fun s _ => by
        have hne : s j ≠ (s + P.x) j := fun h => hjx (by simpa using h.symm)
        rw [hM.apply_eq_zero hjT hne, mul_zero]
    rw [hsum, mul_zero]

/-- The matrices of the elements of a Pauli group supported on a set `T` of sites span the
operators supported on `T` (Gottesman, Corollary 2.5, p. 33). -/
theorem span_toMatrix_support_subset [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (T : Finset ι) :
    Submodule.span ℂ ((fun P : GenPauli ι φ => toMatrix χ P) '' {P | P.support ⊆ T}) =
      Subalgebra.toSubmodule (ManyBody.supportedOperators (fun _ : ι => K) T).toSubalgebra := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun M hM => ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact (isSupportedOn_toMatrix χ P).mono hP
  · rw [eq_sum_trace_smul_toMatrix (φ := φ) χ hψ M]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : Symp.support v ⊆ T
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ofSymp v, ?_, rfl⟩)
      simpa [support_def] using hv
    · have hinv : ¬ ((ofSymp v : GenPauli ι φ)⁻¹).support ⊆ T := by
        simpa [support_def] using hv
      rw [conjTranspose_toMatrix,
        trace_toMatrix_mul_eq_zero_of_not_subset χ hψ hinv hM, mul_zero, zero_smul]
      exact Submodule.zero_mem _

/-- The matrices of the elements of a Pauli group of weight at most `t` span the errors on at
most `t` sites (Gottesman, Corollary 2.5 and the remark after it, pp. 33-34). -/
theorem span_toMatrix_weight_le [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (t : ℕ) :
    Submodule.span ℂ ((fun P : GenPauli ι φ => toMatrix χ P) '' {P | P.weight ≤ t}) =
      ManyBody.weightAtMostOperators (fun _ : ι => K) t := by
  unfold ManyBody.weightAtMostOperators
  simp_rw [← span_toMatrix_support_subset (φ := φ) χ hψ, ← Submodule.span_iUnion,
    ← Set.image_iUnion]
  refine congrArg (Submodule.span ℂ) (congrArg _ ?_)
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, weight_eq_card_support]
  exact ⟨fun h => ⟨P.support, h, Finset.Subset.rfl⟩,
    fun ⟨_, hS, hsub⟩ => (Finset.card_le_card hsub).trans hS⟩

end GenPauli

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a Pauli operator on qubits is supported on the support of the operator. -/
theorem isSupportedOn_toMatrix (P : Pauli ι) :
    ManyBody.IsSupportedOn (X := fun _ : ι => F2) (toMatrix P) P.support :=
  GenPauli.isSupportedOn_toMatrix phaseChar P

/-- The weight of a Pauli matrix on qubits is the weight of the Pauli operator. -/
theorem opWeight_toMatrix (P : Pauli ι) :
    Matrix.opWeight (X := fun _ : ι => F2) (toMatrix P) = P.weight :=
  GenPauli.opWeight_toMatrix phaseChar isPrimitive_phaseChar_toPhase P

/-- A Pauli matrix of weight at most `t` is an error on at most `t` qubits. -/
theorem toMatrix_mem_siteErrors {P : Pauli ι} {t : ℕ} (h : P.weight ≤ t) :
    toMatrix P ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) t :=
  (isSupportedOn_toMatrix P).mem_weightAtMostOperators h

/-- The Pauli matrices of weight at most `t` span the errors on at most `t` qubits (Gottesman,
Corollary 2.5 and the remark after it, pp. 33-34). -/
theorem span_toMatrix_weight_le (t : ℕ) :
    Submodule.span ℂ (toMatrix '' {P : Pauli ι | P.weight ≤ t}) =
      ManyBody.weightAtMostOperators (fun _ : ι => F2) t :=
  GenPauli.span_toMatrix_weight_le phaseChar isPrimitive_phaseChar_toPhase t

end Pauli

namespace QCode

section GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] [Finite A] {φ : K →+ A} (χ : AddChar A ℂ)

/-- A code on registers over `K` corrects all errors on at most `t` registers exactly when it
corrects the Pauli operators of weight at most `t` (Gottesman, Corollary 2.5, p. 33, in the form
of the remark after it). -/
theorem corrects_siteErrors_iff_genPauli (hχ : (χ.compAddMonoidHom φ).IsPrimitive)
    {Q : QCode (ι → K)} {t : ℕ} :
    Corrects Q (ManyBody.weightAtMostOperators (fun _ : ι => K) t :
        Set (Matrix (ι → K) (ι → K) ℂ)) ↔
      Corrects Q (GenPauli.toMatrix χ '' {P : GenPauli ι φ | P.weight ≤ t}) := by
  rw [← GenPauli.span_toMatrix_weight_le χ hχ, corrects_span_iff]

/-- A code on registers over `K` has distance at least `d` exactly when every Pauli operator of
weight less than `d` is detectable. -/
theorem distGE_iff_genPauli (hχ : (χ.compAddMonoidHom φ).IsPrimitive) {Q : QCode (ι → K)}
    {d : ℕ} :
    DistGE (X := fun _ : ι => K) Q d ↔
      ∀ P : GenPauli ι φ, P.weight < d → GenPauli.toMatrix χ P ∈ detectable Q := by
  cases d with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => distGE_zero Q⟩
  | succ d =>
    rw [distGE_succ_iff_siteErrors_le, ← GenPauli.span_toMatrix_weight_le χ hχ,
      Submodule.span_le, Set.image_subset_iff]
    simp only [Nat.lt_succ_iff]
    rfl

end GenPauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code on qubits corrects all errors on at most `t` qubits exactly when it corrects the
Pauli operators of weight at most `t`
(Gottesman, Corollary 2.5, p. 33, in the form of the remark after it). -/
theorem corrects_siteErrors_iff_pauli {Q : QCode (ι → F2)} {t : ℕ} :
    Corrects Q (ManyBody.weightAtMostOperators (fun _ : ι => F2) t :
        Set (Matrix (ι → F2) (ι → F2) ℂ)) ↔
      Corrects Q (Pauli.toMatrix '' {P : Pauli ι | P.weight ≤ t}) :=
  corrects_siteErrors_iff_genPauli Pauli.phaseChar Pauli.isPrimitive_phaseChar_toPhase

/-- A code on qubits has distance at least `2 t + 1` exactly when it corrects the Pauli
operators of weight at most `t`. -/
theorem distGE_iff_corrects_pauli {Q : QCode (ι → F2)} {t : ℕ} :
    DistGE (X := fun _ : ι => F2) Q (2 * t + 1) ↔
      Corrects Q (Pauli.toMatrix '' {P : Pauli ι | P.weight ≤ t}) := by
  rw [distGE_iff_corrects_siteErrors, corrects_siteErrors_iff_pauli]

/-- A code on qubits has distance at least `d + 1` exactly when every Pauli operator of weight
at most `d` is detectable. -/
theorem distGE_succ_iff_pauli {Q : QCode (ι → F2)} {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q (d + 1) ↔
      ∀ P : Pauli ι, P.weight ≤ d → Pauli.toMatrix P ∈ detectable Q := by
  simp only [← Nat.lt_succ_iff]
  exact distGE_iff_genPauli Pauli.phaseChar Pauli.isPrimitive_phaseChar_toPhase

/-- A code on qubits has distance at least `d` exactly when every Pauli operator of weight less
than `d` is detectable. -/
theorem distGE_iff_pauli {Q : QCode (ι → F2)} {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q d ↔
      ∀ P : Pauli ι, P.weight < d → Pauli.toMatrix P ∈ detectable Q :=
  distGE_iff_genPauli Pauli.phaseChar Pauli.isPrimitive_phaseChar_toPhase

end QCode
