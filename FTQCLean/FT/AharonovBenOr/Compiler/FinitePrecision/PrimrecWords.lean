/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecArithmetic

/-!
# Effective generation of the candidate tables
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

theorem cross_rec {f : Word Γ → Word Γ → Word Γ} (hf : Primrec₂ f) :
    Primrec₂ (cross f) := by
  apply Primrec₂.mk
  have h : Primrec₂ fun (p : Table Γ × Table Γ) u => p.2.map (f u) := by
    apply Primrec₂.mk
    refine Primrec.list_map (snd.comp fst) ?_
    apply Primrec₂.mk
    exact hf.comp (snd.comp fst) snd
  exact Primrec.list_flatMap fst h

theorem chain_rec : Primrec₂ (@chain Γ) :=
  cross_rec Primrec.list_append

theorem powers_rec (n : ℕ) : Primrec (fun t : Table Γ => powers t n) := by
  induction n with
  | zero => exact Primrec.const _
  | succ _ ih => exact chain_rec.comp Primrec.id ih

theorem lookup_rec : Primrec₂ (@lookup Γ) := by
  apply Primrec₂.mk
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp fst snd) (Primrec.const [])

theorem cascade_rec {s : α → List (Table Γ)} {j : α → ℕ} (hs : Primrec s)
    (hj : Primrec j) (n : ℕ) :
    Primrec fun a => cascade (lookup (s a)) (j a) n := by
  induction n with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact chain_rec.comp (lookup_rec.comp hs (nat_add.comp hj (Primrec.const n))) ih

variable [Finite Γ]

theorem invert_rec (rev : Γ → Γ) : Primrec (invert rev) := by
  refine Primrec.list_map Primrec.list_reverse ?_
  apply Primrec₂.mk
  exact (Primrec.dom_finite rev).comp snd

theorem loop_rec (rev : Γ → Γ) : Primrec₂ (loopWord rev) := by
  apply Primrec₂.mk
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp fst snd)
    ((invert_rec rev).comp fst)) ((invert_rec rev).comp snd)

theorem loops_rec (rev : Γ → Γ) (m : ℕ) : Primrec (loops rev m) :=
  (powers_rec m).comp ((cross_rec (loop_rec rev)).comp Primrec.id Primrec.id)

theorem trials_rec (q : Data Γ d) : Primrec₂ q.trials := by
  apply Primrec₂.mk
  exact (loops_rec q.rev (d - 1)).comp (cascade_rec snd
    (nat_div.comp fst (Primrec.const 2)) (3 * q.b))

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective
