/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecProduct
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecWords

/-!
# Effective approximate tests and retention of one word per key
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

theorem pick_rec {f : α → Word Γ → Bool} (hf : Primrec₂ f)
    {l : α → Table Γ} (hl : Primrec l) : Primrec fun a => pick (f a) (l a) := by
  let h (a : α) (p : Word Γ × Word Γ) := if f a p.1 then p.1 else p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (hf.comp fst (fst.comp snd)) (Primrec.const true))
      (fst.comp snd) (snd.comp snd)
  apply (hl.list_foldr (Primrec.const []) hh).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, h, pick, ih]

variable {x : α → Input Γ d} (q : Data Γ d)

theorem select_rec (hx : Encoded x) (b : ℕ) {k : α → ℕ} {Y : α → Grid d}
    {l : α → Table Γ} (hk : Primrec k) (hY : Primrec Y) (hl : Primrec l) :
    Primrec fun a => select (x a) b (k a) (Y a) (l a) := by
  unfold select
  refine pick_rec ?_ hl
  apply Primrec₂.mk
  exact (grid_close 7).comp (evaluate_rec (hx.pull fst) b (hk.comp fst) snd)
    (hY.comp fst)

theorem retain_rec (hx : Encoded x) {n : α → ℕ} {l : α → Table Γ}
    (hn : Primrec n) (hl : Primrec l) :
    Primrec fun a => q.retain (x a) (n a) (l a) := by
  unfold Data.retain
  have hk := nat_add.comp hn (Primrec.const (2 * q.b))
  refine Primrec.list_map (Primrec.const q.keys) ?_
  apply Primrec₂.mk
  exact select_rec (hx.pull fst) q.b (hk.comp fst)
    (grid_add.comp snd ((grid_diag d).comp (pow.comp (Primrec.const 2) (hk.comp fst))))
    (hl.comp fst)

theorem next_rec [Finite Γ] (hx : Encoded x) {n : α → ℕ} {s : α → List (Table Γ)}
    (hn : Primrec n) (hs : Primrec s) :
    Primrec fun a => q.next (x a) (n a) (s a) :=
  Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const (12 * q.b))) (Primrec.const q.base)
    (retain_rec q hx hn ((trials_rec q).comp hn hs))

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective
