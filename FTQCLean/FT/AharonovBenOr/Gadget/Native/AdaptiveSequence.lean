/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LeadingRectangle

/-!
# An adaptive sequence of native leading-correction rectangles

Only one physical draw is made. Later replacements may depend on all
earlier Kraus and work labels. The location sets are fixed by the clock,
so neither their cardinality nor the output support can depend on the
particular coherent decomposition of an incoming error. No intermediate
re-encoding or destructive decoding is inserted.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

/-- Serial execution with a dependent outcome alphabet. -/
def follow {X : Type} [Fintype X] (K : KrausFamily X X)
    (L : K.Index → KrausFamily X X) : KrausFamily X X :=
  ⟨Σ a, (L a).Index, fun i => (L i.1).op i.2 * K.op i.1⟩

theorem follow_tp {X : Type} [Fintype X] [DecidableEq X] (K : KrausFamily X X)
    (L : K.Index → KrausFamily X X) (hK : K.IsTP) (hL : ∀ a, (L a).IsTP) :
    (follow K L).IsTP :=
  recordedOperator_complete K.op (fun a => (L a).op) hK hL

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

/-- The controller picks one collection of physical replacements,
then branches on the actual records of the executed rectangle. -/
def Controller : (t : ℕ) → (Fin t → f.Clock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ d : f.Devices w, (f.rectangle (c 0) F d).Index →
      Controller t (fun i => c i.succ) F

def fixed : {t : ℕ} → (c : Fin t → f.Clock w ↪ A) → (F : Finset A) →
    (Fin t → f.Devices w) → f.Controller t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, d =>
    ⟨d 0, fun _ => fixed (fun i => c i.succ) F (fun i => d i.succ)⟩

def sequence : {t : ℕ} → (c : Fin t → f.Clock w ↪ A) → (F : Finset A) →
    f.Controller t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, d => follow (f.rectangle (c 0) F d.1)
      (fun a => sequence (fun i => c i.succ) F (d.2 a))

variable (c : Fin t → f.Clock w ↪ A) (F : Finset A) (d : f.Controller t c F)

theorem sequence_tp : (f.sequence c F d).IsTP := by
  induction t with
  | zero =>
    rw [sequence, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | succ t ih =>
    rw [sequence]
    exact follow_tp _ _ (f.rectangle_tp _ _ _) (fun _ => ih _ _)

/-- The output columns of the current prefix. At each successful
correction the old support is consumed, not simply carried forward. -/
def outgoing : {t : ℕ} → (Fin t → f.Clock w ↪ A) → Finset A → Finset I → Finset I
  | 0, _, _, D => D
  | _ + 1, c, F, _ => outgoing (fun i => c i.succ) F (pairedResidual (c 0) F)

def Good : Prop := ∀ i, (localDraw (c i) F).card ≤ f.budget

theorem outgoing_card {D : Finset I} (hd : D.card ≤ f.budget) (h : f.Good c F) :
    (f.outgoing c F D).card ≤ f.budget := by
  induction t generalizing D with
  | zero => exact hd
  | succ t ih =>
    rw [outgoing]
    exact ih _ ((pairedResidual_le_draw (c 0) F).trans (h 0)) fun i => h i.succ

/-- Live output of an arbitrary adaptive sequence. The conclusion
holds *before* taking norms, on a coherent sum in the incoming span. -/
theorem sequence_span [Finite R] (a : (f.sequence c F d).Index)
    {D : Finset I} (hd : D.card ≤ f.budget) (h : f.Good c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair ((f.sequence c F d).op a) u ∈
      pairSpan (f.outgoing c F D) (f.code (sumLabels^[t] ψ)) := by
  induction t generalizing D ψ u with
  | zero =>
    have he : onPair ((f.sequence c F d).op a) u = u := by
      funext y
      change ((1 : Matrix W W ℂ).mulVec (fun x => u (y.1, x))) y.2 = _
      rw [one_mulVec]
    rw [he]
    exact hu
  | succ t ih =>
    let K := f.rectangle (c 0) F d.1
    let L := fun a : K.Index => f.sequence (fun i => c i.succ) F (d.2 a)
    change onPair ((L a.1).op a.2 * K.op a.1) u ∈ _
    rw [onPair_mul, outgoing, Function.iterate_succ_apply]
    exact ih (fun i => c i.succ) (d.2 a.1) a.2
      ((pairedResidual_le_draw _ _).trans (h 0)) (fun i => h i.succ) _
      (f.rectangle_span (c 0) F d.1 a.1 hd (h 0) ψ hu)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
