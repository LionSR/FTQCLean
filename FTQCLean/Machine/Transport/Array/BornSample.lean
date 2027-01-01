/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.CausalExperiment
import FTQCLean.Machine.Transport.CodeTests.Resolution

/-!
# Conditional sampling of quantum branches

A rectangular amplitude matrix can represent a pure input with any
untouched reference. Its squared Frobenius norm is the unnormalized
mass of the history. Completeness of the local instrument conserves
this mass. Zero-mass children need no continuation hypothesis.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

/-- Completeness on a system entangled with an arbitrary reference. -/
theorem KrausFamily.IsTP.sum_frobenius_sq_mul {α β ι : Type} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq α] {L : KrausFamily α β} (h : L.IsTP) (X : Matrix α ι ℂ) :
    (∑ i, ‖L.op i * X‖ ^ 2) = ‖X‖ ^ 2 := by
  have htr {γ : Type} [Fintype γ] (Y : Matrix γ ι ℂ) :
      (‖Y‖ ^ 2 : ℝ) = ((Y * Yᴴ).trace).re := by
    have hz : (‖Y‖ : ℂ) ^ 2 = (Y * Yᴴ).trace := frobenius_norm_sq_eq_trace Y
    rw [← hz, ← Complex.ofReal_pow, Complex.ofReal_re]
  have he := L.trace_map_eq_trace_effect_mul (X * Xᴴ)
  rw [KrausFamily.isTP_iff_effect_eq_one.mp h, Matrix.one_mul, KrausFamily.map_apply,
    Matrix.trace_sum] at he
  rw [htr X, ← he, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [htr (L.op i * X), conjTranspose_mul]
  simp only [Matrix.mul_assoc]

namespace AtomArray.Transport

variable {A δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

/-- Resolve discard into all individual computational outcomes. -/
noncomputable def outsideReadout (f : δ ↪ A) : KrausFamily (A → F2) (δ → F2) :=
  ⟨Outside f, fun a => (initAncilla f (pad f a))ᴴ⟩

theorem outsideReadout_tp (f : δ ↪ A) : (outsideReadout f).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  simpa only [outsideReadout, conjTranspose_conjTranspose] using! resolve_identity f

omit [DecidableEq δ] in
theorem outsideReadout_col (f : δ ↪ A) (a : Outside f)
    (X : Matrix (A → F2) I ℂ) (x : I) :
    ((outsideReadout f).op a * X).col x = postselect f (pad f a) (X.col x) := by
  change ((initAncilla f (pad f a))ᴴ * X).col x = _
  rw [initAncilla, conjTranspose_submatrix, conjTranspose_one]
  have h := submatrix_mul (1 : Matrix (A → F2) (A → F2) ℂ) X
    (fill f (pad f a)) id id Function.bijective_id
  rw [Matrix.one_mul, submatrix_id_id] at h
  rw [← h]
  rfl

namespace PhaseNoise.Trial

variable {Ω : Type} {params : Params} {κ : JointLaw A}
  {K : κ.Records params} {u : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω}

private theorem restrict_sum [Fintype I] (p : I → Prop) [DecidablePred p]
    (a : I → ℝ) (h : ∀ i, ¬ p i → a i = 0) :
    (∑ i : Subtype p, a i.val) = ∑ i, a i := by
  have hh := Fintype.sum_subtype_add_sum_subtype p a
  rwa [sum_eq_zero (s := (univ : Finset {i // ¬p i})) (fun i _ => h i.val i.property),
    add_zero] at hh

/-- Conditional Born sampling for any completely resolved instrument.
The child scores `a i` here include the mass of their output states. -/
theorem born [Fintype I] (w a : I → ℝ) {m : ℝ} (hm : 0 < m)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = m) (hz : ∀ i, w i = 0 → a i = 0)
    (hh : ∀ i, 0 < w i → Trial K u H V c P (a i / w i)) :
    Trial K u H V c P ((∑ i, a i) / m) := by
  classical
  let p := fun i => 0 < w i
  let q (i : Subtype p) := w i.val / m
  have hzero (i : I) (hi : ¬p i) : w i = 0 := le_antisymm (not_lt.mp hi) (hw i)
  have hn (i) : 0 ≤ q i := div_nonneg (hw _) hm.le
  have ht : ∑ i, q i = 1 := by
    unfold q
    rw [← sum_div, restrict_sum p w hzero, hs, div_self hm.ne']
  have he : (∑ i, a i) / m = ∑ i : Subtype p, q i * (a i.val / w i.val) := by
    rw [← restrict_sum p a (fun i hi => hz i (hzero i hi)), sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hp : 0 < w i.val := i.property
    unfold q
    field_simp
  rw [he]
  exact .sample q hn ht fun i => hh i.val i.property

theorem weaken {Q : LeafRule A Ω} {v : ℝ} (h : Trial K u H V c P v)
    (imp : ∀ ω σ R, P ω σ R → Q ω σ R) : Trial K u H V c Q v := by
  induction h generalizing Q with
  | stop ω hp => exact .stop ω (imp _ _ _ hp)
  | sample p hn ht _ ih => exact .sample p hn ht fun i => ih i imp
  | act hv hm _ ih => exact .act hv hm fun j => ih j fun _ _ _ hp => imp _ _ _ hp

end PhaseNoise.Trial

end AtomArray.Transport
