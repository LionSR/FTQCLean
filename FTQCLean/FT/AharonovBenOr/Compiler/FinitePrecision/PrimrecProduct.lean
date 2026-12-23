/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.PrimrecGrid

/-!
# Effective access to descriptions, products and comparisons
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

def Encoded (x : α → Input Γ d) : Prop :=
  Primrec fun p : α × ℕ × Γ => x p.1 p.2.1 p.2.2

theorem Encoded.read {x : α → Input Γ d} (hx : Encoded x)
    {f : β → α} {n : β → ℕ} {i : β → Γ} (hf : Primrec f) (hn : Primrec n)
    (hi : Primrec i) : Primrec fun a => x (f a) (n a) (i a) :=
  Primrec.comp hx (hf.pair (hn.pair hi))

theorem Encoded.pull {x : α → Input Γ d} (hx : Encoded x)
    {f : β → α} (hf : Primrec f) : Encoded fun a => x (f a) :=
  hx.read (hf.comp fst) (fst.comp snd) (snd.comp snd)

theorem product_rec {g : α → Γ → Grid d} (hg : Primrec₂ g)
    {w : α → Word Γ} (hw : Primrec w) : Primrec fun a => product (g a) (w a) := by
  let h (a : α) (p : Γ × Grid d) := Grid.times (g a p.1) p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact grid_times.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)
  apply (hw.list_foldr (Primrec.const (Grid.diag d 1)) hh).of_eq
  intro a
  induction w a with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, h, product, ih]

theorem evaluate_rec {x : α → Input Γ d} (hx : Encoded x) (b : ℕ)
    {k : α → ℕ} {w : α → Word Γ} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun a => evaluate (x a) b (k a) (w a) := by
  have hl := Primrec.list_length.comp hw
  have hs : Primrec fun a => bits b (k a) (w a).length :=
    nat_add.comp (nat_add.comp hk (Primrec.const b)) hl
  have hg : Primrec₂ fun a i => x a (bits b (k a) (w a).length) i := by
    apply Primrec₂.mk
    exact hx.read fst (hs.comp fst) snd
  exact grid_cut (pow.comp (Primrec.const 2) hk)
    (pow.comp (Primrec.const 2) (nat_mul.comp hs hl)) (product_rec hg hw)

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective
