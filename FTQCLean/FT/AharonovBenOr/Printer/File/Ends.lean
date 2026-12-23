/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Panel
import FTQCLean.FT.AharonovBenOr.Printer.File.Rectangles
import FTQCLean.FT.AharonovBenOr.Printer.File.Count
import FTQCLean.FT.AharonovBenOr.Network.Basis.Circuit

/-!
# Printing the loaders, the reader tail and their serial connection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def panelFile (R : Reader G S m) (n : ℕ) :=
  repeatFile n (normalize (encode R.body))

theorem panel_file (R : Reader G S m) [Nonempty A] (e : A ↪ J)
    {x : A → ℕ} (h : Numbering (A := A) x) :
    Spells (R.panel e).net (blocksOf S x) (blocksOf S x) (panelFile R (Fintype.card A)) :=
  (ordered_file R.body).tiles (Tiling.panel R.body (fun i => Prod.mk (e i))) h
    (h.blocks _) (h.blocks _)

def tailFile (v : Terminal G J B) (y : B → ℕ) (l : List (Token G.Symbol)) : Prop :=
  match v.body with
  | none => l = []
  | some w => Spells w y y l

def endFile (P : Book G S m) (R : Reader G S m) (n : ℕ) (l : List (Token G.Symbol)) :=
  if l.isEmpty then panelFile R n else growFile P l ++ panelFile R n ++ [serial]

def finishFile (l r : List (Token E)) := if r.isEmpty then l else l ++ r ++ [serial]

variable {v : Terminal G J B} {y : B → ℕ} {l : List (Token G.Symbol)}

theorem tailFile.more [Nonempty B] (h : tailFile v y l)
    (P : Book G S m) (R : Reader G S m) (hy : Numbering (A := B) y) :
    tailFile (v.expand P R) (blocksOf S y) (endFile P R (Fintype.card B) l) := by
  rcases v with ⟨_ | w, e⟩
  · change l = [] at h
    subst l
    exact panel_file R e hy
  change Spells w y y l at h
  rw [endFile, h.nonempty, ite_eq_right (by decide : ¬ false = true)]
  exact (grow_file P h).seq (panel_file R e hy)

theorem tailFile.close {u : Net G J A B} {x a} (h : tailFile v y l) (hu : Spells u x y a) :
    Spells (v.finish u) x y (finishFile a l) := by
  rcases v with ⟨_ | w, e⟩
  · change l = [] at h
    subst l
    exact hu
  change Spells w y y l at h
  rw [finishFile, h.nonempty, ite_eq_right (by decide : ¬ false = true)]
  exact hu.seq h

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
