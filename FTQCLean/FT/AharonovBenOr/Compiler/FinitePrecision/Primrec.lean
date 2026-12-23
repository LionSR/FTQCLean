/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecSelect

/-!
# Primitive recursion for the full search program
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

variable [Finite Γ] (q : Data Γ d)
  {x : α → Input Γ d} {y : α → ℕ → Grid d} {k : α → ℕ}

theorem tables_rec (hx : Encoded x) (hk : Primrec k) :
    Primrec fun a => q.tables (x a) (k a) := by
  let h (a : α) (p : ℕ × List (Table Γ)) := p.2 ++ [q.next (x a) p.1 p.2]
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp
      (next_rec q (hx.pull fst) (fst.comp snd) (snd.comp snd)) (Primrec.const []))
  apply (Primrec.nat_rec' hk (Primrec.const []) hh).of_eq
  intro a
  induction k a with
  | zero => rfl
  | succ n ih =>
    simp only [h, Data.tables, ih]

theorem advance_rec (hx : Encoded x) (hy : Primrec₂ y)
    {w : α → Word Γ} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun a => q.advance (x a) (y a) (k a) (w a) := by
  have hn := nat_add.comp hk (Primrec.const q.b)
  have ht := next_rec q hx hk (tables_rec q hx hk)
  unfold Data.advance
  refine select_rec hx q.b hn (hy.comp Primrec.id hn) (Primrec.list_map ht ?_)
  apply Primrec₂.mk
  exact Primrec.list_append.comp snd (hw.comp fst)

theorem compile_rec (hx : Encoded x) (hy : Primrec₂ y) (hk : Primrec k) :
    Primrec fun a => q.compile (x a) (y a) (k a) := by
  let h (a : α) (p : ℕ × Word Γ) := q.advance (x a) (y a) (p.1 + 1) p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply advance_rec q (hx.pull fst) _ (nat_add.comp (fst.comp snd) (Primrec.const 1))
      (snd.comp snd)
    apply Primrec₂.mk
    exact hy.comp (fst.comp fst) snd
  have hz := advance_rec q hx hy (Primrec.const 0) (Primrec.const [])
  apply (Primrec.nat_rec' hk hz hh).of_eq
  intro a
  induction k a with
  | zero => rfl
  | succ n ih =>
    simp only [h, Data.compile, ih]

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective
