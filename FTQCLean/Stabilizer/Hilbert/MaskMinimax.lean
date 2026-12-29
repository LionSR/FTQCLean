/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.RobustDecoding
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Exact error under random fault masks

Each bad location set `T` permits an arbitrary channel supported on
`F T`. The number and shape of the footprints need not be uniform.
Any collection of bounds `b A` on the probability of containing `A`
is allowed, including inhomogeneous local stochastic rates.

Specializing to `F = id`, the packing uses physical Pauli errors
directly. More generally one can label an error by a mask that
can generate it, even if there are several such masks.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity FinitePacking QCode

namespace StabCode

variable {ι B I κ : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {D : KrausFamily (ι → F2) B}
    {V : Encoder S.codeSpace B} {U : I → Pauli ι}
    [DecidableEq κ] {C : I → Finset κ} {b : Finset κ → ℝ}
    {F : Finset κ → Finset ι} {r : ℝ}

/-- The column indexed by `A` counts rows whose masks include `A`. -/
noncomputable def maskCharge (C : I → Finset κ) (i : I) (A : Finset κ) : ℝ :=
  if A ⊆ C i then 1 else 0

theorem maskCharge_nonneg (C : I → Finset κ) (i : I) (A : Finset κ) :
    0 ≤ maskCharge C i A := by unfold maskCharge; split <;> norm_num

theorem maskCharge_budget (hc : ∃ i, C i = ∅) (hb : ∀ A, 0 ≤ b A) (he : b ∅ = 1) :
    Budget (maskCharge C) b := by
  obtain ⟨i, hi⟩ := hc
  exact ⟨maskCharge_nonneg _, hb, ∅, i, he, fun _ => by simp [maskCharge],
    fun A hA => by simp [maskCharge, hi, hA]⟩

theorem packs_maskCharge_iff [Fintype I] {w : I → ℝ} :
    Packs (maskCharge C) b w ↔
    (∀ i, 0 ≤ w i) ∧ ∀ A, ∑ i with A ⊆ C i, w i ≤ b A := by
  simp only [Packs, maskCharge, mul_ite, mul_one, mul_zero, sum_filter]

/-- Arbitrary quantum faults on a random footprint, hidden from
the decoder. Even two samples with the same footprint may have
unrelated channels. -/
def HandlesMasks (V : Encoder S.codeSpace B) (F : Finset κ → Finset ι)
    (b : Finset κ → ℝ) (D : KrausFamily (ι → F2) B) (r : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (T : Ω → Finset κ) (v : Ω → ℝ),
    (∀ a, 0 ≤ v a) → ∑ a, v a = 1 → (∀ A, ∑ a with A ⊆ T a, v a ≤ b A) →
    ∀ K : Ω → KrausFamily (ι → F2) (ι → F2), (∀ a, (K a).IsTP) →
      (∀ a k, ((K a).op k).IsSupportedOn (F (T a))) →
      diamondNorm (LinearMap.id -
        (D.comp (weightedSum v fun a =>
          (K a).comp (KrausFamily.single V.toMatrix))).map) / 2 ≤ r

theorem Withstands.handlesMasks (hd : Withstands V U (maskCharge C) b D r)
    (h : ∀ T (P : Pauli ι), P.support ⊆ F T → ∃ i, U i = P ∧ C i ⊆ T) :
    HandlesMasks V F b D r := by
  intro Ω _ T v hv ht hm K hk hs
  refine hd (maskCharge T) v (maskCharge_nonneg _) (packs_maskCharge_iff.mpr ⟨hv, hm⟩)
    ht _ (fun a => (hk a).comp (isTP_iff_effect_eq_one.mpr
      ((effect_single _).trans V.isometry))) fun a k => ?_
  change (K a).op k.1 * V.toMatrix ∈ _
  have he : (K a).op k.1 ∈ Subalgebra.toSubmodule
      (supportedOperators (fun _ : ι => F2) (F (T a))).toSubalgebra := hs a k.1
  rw [← GenPauli.span_toMatrix_support_subset phaseChar isPrimitive_phaseChar_toPhase] at he
  generalize (K a).op k.1 = E at he ⊢
  induction he using Submodule.span_induction with
  | mem E he =>
    obtain ⟨P, hp, rfl⟩ := he
    obtain ⟨i, rfl, hi⟩ := h (T a) P hp
    refine Submodule.subset_span ⟨i, fun A => ?_, rfl⟩
    by_cases hA : A ⊆ C i
    · simp [maskCharge, hA, hA.trans hi]
    · rw [maskCharge, ite_eq_right hA]
      exact maskCharge_nonneg _ _ _
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- A law on physical Pauli labels is a special case of the mask
model. This direction needs only soundness of the labeling. -/
theorem HandlesMasks.pauli [Fintype I] (hd : HandlesMasks V F b D r)
    (hu : ∀ i, (U i).support ⊆ F (C i)) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (hm : ∀ A, ∑ i with A ⊆ C i, w i ≤ b A) :
    diamondNorm (LinearMap.id -
      (D.comp (mixture w fun i => toMatrix (U i) * V.toMatrix)).map) / 2 ≤ r := by
  have hi (i) : (KrausFamily.single (toMatrix (U i))).IsTP :=
    isTP_iff_effect_eq_one.mpr ((effect_single _).trans (toMatrix_mem_unitaryGroup _).1)
  have h := hd C w hw ht hm (fun i => KrausFamily.single (toMatrix (U i))) hi
    fun i _ => (Pauli.isSupportedOn_toMatrix (U i)).mono (hu i)
  rw [map_comp_weightedSum hw] at h
  rw [map_comp_mixture hw]
  refine le_trans (le_of_eq ?_) h
  congr 3
  refine sum_congr rfl fun i _ => ?_
  congr 1
  apply LinearMap.ext
  intro X
  simp only [map_comp, KrausFamily.map_single, conjTranspose_mul, Matrix.mul_assoc]

/-- The natural entry point when samples are just the bad location sets. -/
theorem HandlesMasks.localStochastic [Fintype κ] {p : κ → ℝ}
    (hd : HandlesMasks V F (fun A => ∏ i ∈ A, p i) D r)
    {v : Finset κ → ℝ} (hv : IsLocalStochastic v p)
    {K : Finset κ → KrausFamily (ι → F2) (ι → F2)} (hk : ∀ T, (K T).IsTP)
    (hs : ∀ T k, ((K T).op k).IsSupportedOn (F T)) :
    diamondNorm (LinearMap.id -
      (D.comp (weightedSum v fun T => (K T).comp (KrausFamily.single V.toMatrix))).map) / 2 ≤ r :=
  hd id v hv.nonneg hv.sum_eq_one hv.sum_superset_le K hk hs

/-- A witness law forces the converse for every universal mask decoder.
In particular, the common bound of a primal and dual certificate is
the optimum in *both* metrics. -/
theorem HandlesMasks.converse [Fintype I] [Nonempty B] {s : ℝ}
    (hd : HandlesMasks V F b D r) (hD : D.IsTP)
    (hu : ∀ i, (U i).support ⊆ F (C i)) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (hm : ∀ A, ∑ i with A ⊆ C i, w i ≤ b A)
    (hf : Forces V U w s) : s ≤ r :=
  (hf _ hD).trans ((one_sub_entFidelity_le_half_diamondNorm (hD.comp
    (isTP_mixture (U := fun i => toMatrix (U i) * V.toMatrix)
      hw ht fun _ => error_isometry V _))).trans (hd.pauli hu hw ht hm))

open scoped Classical in
/-- **Exact random-mask minimax theorem.** A labeling is complete
if the Paulis on the affected sites are exactly the actions of
labels whose masks are contained in the realized mask. A physical
Pauli may have several explanations. -/
theorem minimax_masks [Fintype I] [Fintype κ] [Nonempty B] (V : Encoder S.codeSpace B)
    (h : ∀ T (P : Pauli ι), P.support ⊆ F T ↔ ∃ i, U i = P ∧ C i ⊆ T)
    (hb : ∀ A, 0 ≤ b A) (he : b ∅ = 1) :
    ∃ p z w, ∃ D : KrausFamily (ι → F2) B,
      Packs (demand (S.Rivals U) (maskCharge C)) b p ∧
      Covers (demand (S.Rivals U) (maskCharge C)) z ∧
      ∑ L, p L = ∑ A, z A * b A ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ A, ∑ i with A ⊆ C i, w i ≤ b A) ∧
      (∀ i, (U i).support ⊆ F (C i)) ∧ D.IsTP ∧
      Forces V U w (∑ L, p L) ∧ HandlesMasks V F b D (∑ L, p L) := by
  obtain ⟨i, _, hi⟩ := (h ∅ 1).mp (by simp [GenPauli.support_def])
  obtain ⟨p, z, w, D, hp, hz, he', hw, ht, hd, hf, hr⟩ :=
    minimax V U (maskCharge_budget ⟨i, subset_empty.mp hi⟩ hb he)
  exact ⟨p, z, w, D, hp, hz, he', hw.1, ht, (packs_maskCharge_iff.mp hw).2,
    fun i => (h _ _).mpr ⟨i, rfl, le_rfl⟩, hd, hf,
    hr.handlesMasks fun T P => (h T P).mp⟩

open scoped Classical in
/-- **Local stochastic noise on the physical register.** No extra
labels are needed. Charge a Pauli precisely at the subsets of its
support. The primal variable lives on lists of physical Paulis,
and the dual variable on subsets of qubits. -/
theorem minimax_local [Nonempty B] (V : Encoder S.codeSpace B) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    let b := fun A : Finset ι => ∏ i ∈ A, p i
    let M := demand (S.Rivals (id : Pauli ι → Pauli ι)) (maskCharge GenPauli.support)
    ∃ x z w, ∃ D : KrausFamily (ι → F2) B,
      Packs M b x ∧ Covers M z ∧ ∑ L, x L = ∑ A, z A * b A ∧
      (∀ P, 0 ≤ w P) ∧ ∑ P, w P = 1 ∧ (∀ A, ∑ P : Pauli ι with A ⊆ P.support, w P ≤ b A) ∧
      D.IsTP ∧ Forces V id w (∑ L, x L) ∧ HandlesMasks V id b D (∑ L, x L) := by
  intro b M
  obtain ⟨x, z, w, D, hx, hz, he, hw, ht, hm, _, hd, hf, hr⟩ :=
    minimax_masks (U := id) (C := GenPauli.support) (F := id) (b := b) V
      (by intro T P; simp) (fun _ => prod_nonneg fun i _ => hp i) (by simp [b])
  exact ⟨x, z, w, D, hx, hz, he, hw, ht, hm, hd, hf, hr⟩

end StabCode
