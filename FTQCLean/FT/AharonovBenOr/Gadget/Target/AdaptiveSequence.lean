/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Rectangle

/-!
# Repeated supplied SUMs, without intermediate ideal resets

Each branch of the controller receives the full physical record.
The amplitudes can change their error supports between terms and
between rounds. Previous marks never enter the fresh error count.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

def Program : (t : ℕ) → (Fin t → f.SuppliedClock w G ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ d : f.Workshop w G, (f.issued (c 0) F d).Index →
      Program t (fun i => c i.succ) F

def program : {t : ℕ} → (c : Fin t → f.SuppliedClock w G ↪ A) → (F : Finset A) →
    (Fin t → f.Workshop w G) → f.Program t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, d =>
    ⟨d 0, fun _ => program (fun i => c i.succ) F (fun i => d i.succ)⟩

def execute : {t : ℕ} → (c : Fin t → f.SuppliedClock w G ↪ A) → (F : Finset A) →
    f.Program t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, d => follow (f.issued (c 0) F d.1)
      (fun a => execute (fun i => c i.succ) F (d.2 a))

variable (c : Fin t → f.SuppliedClock w G ↪ A) (F : Finset A) (d : f.Program t c F)

theorem execute_tp : (f.execute c F d).IsTP := by
  induction t with
  | zero =>
    rw [execute, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | succ t ih =>
    rw [execute]
    exact follow_tp _ _ (f.issued_tp _ _ _) (fun _ => ih _ _)

def Within : Prop := ∀ i, (hits (c i) F).card ≤ f.budget ∧ f.NoDouble (c i) F

theorem execute_tier [Finite R] (a : (f.execute c F d).Index) (h : f.Within c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair ((f.execute c F d).op a) u ∈
      tier f.budget (f.code (sumLabels^[t] ψ)) := by
  induction t generalizing ψ u with
  | zero =>
    have he : onPair ((f.execute c F d).op a) u = u := by
      funext y
      change ((1 : Matrix W W ℂ).mulVec (fun x => u (y.1, x))) y.2 = _
      rw [one_mulVec]
    rw [he]
    exact hu
  | succ t ih =>
    let K := f.issued (c 0) F d.1
    let L := fun a : K.Index => f.execute (fun i => c i.succ) F (d.2 a)
    change onPair ((L a.1).op a.2 * K.op a.1) u ∈ _
    rw [onPair_mul, Function.iterate_succ_apply]
    apply ih (fun i => c i.succ) (d.2 a.1) a.2 (fun i => h i.succ)
    have hv := f.issued_tier (c 0) F d.1 a.1 (h 0).1 (h 0).2 ψ hu
    have hm : tier (hits (c 0) F).card (f.code (sumLabels ψ)) ≤
        tier f.budget (f.code (sumLabels ψ)) := by
      unfold tier
      refine iSup_le ?_
      intro D u hu
      exact mem_tier (D.property.trans (h 0).1) hu
    exact hm hv

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
