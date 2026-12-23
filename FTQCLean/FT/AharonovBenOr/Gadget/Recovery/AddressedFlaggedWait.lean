/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FaultLocations
import FTQCLean.FT.Location.FlaggedWaitDeviation
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# A signed noise bound at an addressed Aharonov--Ben-Or recovery wait

The local jump labels in this result describe one supplied physical wait
instrument. They need not be observable syndrome labels; if hidden, a
later coarsening is separate. This does not assign a noise model to other
gate locations or discharge the recursive good-path obligations.
-/

open Matrix Finset
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open FTQCLean.FlaggedWaitDeviation FTQCLean.KrausRecordTraceNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R : Type} [Finite R] [DecidableEq R] {n u : ℕ}

local notation "Site" => PrivateReports.Site I p
local notation "Config" => (Site → ZMod p)

noncomputable local instance waitSpectatorDecidableEq (s : Site) :
    DecidableEq ({t : Site // t ≠ s} → ZMod p) :=
  Classical.decEq _

/-- The retained work register omits exactly the addressed waiting site. -/
def waitSplit (s : Site) : Config ≃ ({t : Site // t ≠ s} → ZMod p) × ZMod p where
  toFun x := (fun t => x t, x s)
  invFun x t := if h : t = s then x.2 else x.1 ⟨t, h⟩
  left_inv x := by
    funext t
    by_cases h : t = s
    · subst t
      simp
    · simp [h]
  right_inv x := by
    apply Prod.ext
    · funext t
      simp [t.property]
    · simp

/-- Finite coordinates with the original reference and all untouched
sites on the left, and only the waiting site on the right. -/
def waitCoordinates (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config) :
    Fin u ≃ (R × ({t : Site // t ≠ s} → ZMod p)) × Fin n :=
  e.trans (((Equiv.prodCongr (Equiv.refl R) (waitSplit s)).trans
    (Equiv.prodAssoc R ({t : Site // t ≠ s} → ZMod p) (ZMod p)).symm).trans
      (Equiv.prodCongr (Equiv.refl _) d.symm))

/-- The gate placement acts at the actual site of the scheduled recovery
wait, not on a surrogate logical wire or an independently sampled record. -/
noncomputable def waitLocalOp (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin u) (Fin u) ℂ :=
  (((1 : Matrix R R ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : Site => ZMod p) s (A.submatrix d.symm d.symm)).submatrix e e)

omit [Finite R] in
/-- Entrywise agreement between native one-site placement and the
reference-factored operator used in the norm proof. -/
theorem waitLocalOp_eq_referenced (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (A : Matrix (Fin n) (Fin n) ℂ) :
    waitLocalOp s d e A = referenced (waitCoordinates s d e) (waitCoordinates s d e) A := by
  ext i j
  rw [referenced_apply]
  change ((1 : Matrix R R ℂ) (e i).1 (e j).1) *
      ManyBody.placeAt (X := fun _ : Site => ZMod p) s (A.submatrix d.symm d.symm)
        (e i).2 (e j).2 =
    if ((waitCoordinates s d e i).1 = (waitCoordinates s d e j).1) then
      A (waitCoordinates s d e i).2 (waitCoordinates s d e j).2 else 0
  rw [ManyBody.placeAt_apply, Matrix.one_apply]
  let f (k : Fin u) (t : {t : Site // t ≠ s}) := (e k).2 t
  have h : f i = f j ↔ ∀ t, t ≠ s → (e i).2 t = (e j).2 t :=
    ⟨fun h t ht => congrFun h ⟨t, ht⟩, fun h => funext fun t => h t t.property⟩
  let z := A (d.symm ((e i).2 s)) (d.symm ((e j).2 s))
  change (if (e i).1 = (e j).1 then (1 : ℂ) else 0) *
      (if ∀ t, t ≠ s → (e i).2 t = (e j).2 t then z else 0) =
    if ((e i).1, f i) = ((e j).1, f j) then z else 0
  simp only [Prod.mk.injEq, h]
  by_cases hr : (e i).1 = (e j).1 <;> simp [hr]

omit [Finite R] in
/-- The ideal operator of this same occurrence is the identity when the
external reference and native address basis are kept. -/
theorem waitLocalOp_ideal (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config) :
    waitLocalOp s d e 1 =
      ((1 : Matrix R R ℂ) ⊗ₖ ((waitGate s).op : Matrix Config Config ℂ)).submatrix e e := by
  rw [waitLocalOp_eq_referenced, referenced_one]
  change _ = ((1 : Matrix R R ℂ) ⊗ₖ (1 : Matrix Config Config ℂ)).submatrix e e
  rw [one_kronecker_one, submatrix_one_equiv]

variable {O : Type} [Fintype O]

/-- At the scheduled wait, evaluate the bounded jump model on the physical
dit before adjoining the spectator register and external reference. All
actual jump labels and the signed no-jump block contribute to the bound. -/
theorem addressed_wait_deviation_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    traceNorm (X - waitLocalOp s d e (mainWait L) * X * (waitLocalOp s d e (mainWait L))ᴴ) +
      (∑ o, traceNorm (waitLocalOp s d e (L o) * X * (waitLocalOp s d e (L o))ᴴ)) ≤
      2 * r * traceNorm X := by
  simpa only [waitLocalOp_eq_referenced] using
    referenced_wait_hermitian_bound (waitCoordinates s d e) L hr₀ hr₁ hL X hX

/-- The actual superoperator at a single addressed wait minus the ideal
identity operation, with latent jump labels summed exactly once. -/
noncomputable def addressedWaitDifference (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin u) (Fin u) ℂ) : Matrix (Fin u) (Fin u) ℂ :=
  waitLocalOp s d e (mainWait L) * X * (waitLocalOp s d e (mainWait L))ᴴ +
    (∑ o, waitLocalOp s d e (L o) * X * (waitLocalOp s d e (L o))ᴴ) - X

/-- When the environment does not expose jump flags, summing them out
still gives a linear signed bound for the actual physical superoperator. -/
theorem addressed_wait_hidden_deviation_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    traceNorm (addressedWaitDifference s d e L X) ≤ 2 * r * traceNorm X :=
  (forget_jump_norm_le _ X _).trans (addressed_wait_deviation_le s d e L hr₀ hr₁ hL X hX)

omit [Finite R] in
theorem addressedWaitDifference_isHermitian (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    (addressedWaitDifference s d e L X).IsHermitian := by
  change (addressedWaitDifference s d e L X)ᴴ = _
  simp only [addressedWaitDifference, conjTranspose_sub, conjTranspose_add, conjTranspose_sum,
    conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

variable {H T : Type} [Fintype H] [Fintype T] {v w : ℕ}

/-- On one marked physical wait, compose the signed difference with the
actual complete prefix and history-selected complete continuation. Keep
both classical records after composition; no independence is used. -/
theorem addressed_wait_one_faultPath_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (P : H → Matrix (Fin u) (Fin v) ℂ) (hP : ∑ h, (P h)ᴴ * P h = 1)
    (Q : H → T → Matrix (Fin w) (Fin u) ℂ) (hQ : ∀ h, ∑ t, (Q h t)ᴴ * Q h t = 1)
    (X : Matrix (Fin v) (Fin v) ℂ) (hX : X.IsHermitian) :
    (∑ h, ∑ t, traceNorm (Q h t * addressedWaitDifference s d e L (P h * X * (P h)ᴴ) *
      (Q h t)ᴴ)) ≤ 2 * r * traceNorm X := by
  let Y (h : H) := P h * X * (P h)ᴴ
  have hY (h : H) : (Y h).IsHermitian := outcome_isHermitian P X hX h
  have hlocal (h : H) : (∑ t, traceNorm (Q h t * addressedWaitDifference s d e L (Y h) *
      (Q h t)ᴴ)) ≤ 2 * r * traceNorm (Y h) :=
    (sum_outcome_traceNorm_le (Q h) (hQ h) _
      (addressedWaitDifference_isHermitian s d e L (Y h) (hY h))).trans
      (addressed_wait_hidden_deviation_le s d e L hr₀ hr₁ hL (Y h) (hY h))
  calc
    _ ≤ ∑ h, 2 * r * traceNorm (Y h) := sum_le_sum fun h _ => hlocal h
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_outcome_traceNorm_le P hP X hX) (by positivity)

end FTQCLean.AharonovBenOr.RecoveryFaultLocations
