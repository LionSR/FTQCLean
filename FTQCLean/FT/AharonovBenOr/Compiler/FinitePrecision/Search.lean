/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Grid

/-!
# Finite search and precision-indexed tables

The program receives fixed finite data, names of the elementary
gates and a target name. The stored tables depend only on the
gates. Each entry is a word over the original finite alphabet.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

structure Data (Γ : Type) (d : ℕ) where
  b : ℕ
  rev : Γ → Γ
  base : Table Γ
  keys : List (Grid d)

abbrev Input (Γ : Type) (d : ℕ) := ℕ → Γ → Grid d

def pick (test : Word Γ → Bool) : Table Γ → Word Γ
  | [] => []
  | w :: l => if test w then w else pick test l

def select (x : Input Γ d) (b k : ℕ) (Y : Grid d) (l : Table Γ) : Word Γ :=
  pick (fun w => Grid.close 7 (evaluate x b k w) Y) l

def lookup (s : List (Table Γ)) (i : ℕ) : Table Γ := s[i]?.getD []

namespace Data

variable (q : Data Γ d) (x : Input Γ d)

def trials (n : ℕ) (past : List (Table Γ)) : Table Γ :=
  loops q.rev (d - 1) (cascade (lookup past) (n / 2) (3 * q.b))

def retain (n : ℕ) (l : Table Γ) : Table Γ :=
  let k := n + 2 * q.b
  q.keys.map fun offset => select x q.b k (offset + Grid.diag d (2 ^ k)) l

def next (n : ℕ) (past : List (Table Γ)) : Table Γ :=
  if n < 12 * q.b then q.base else q.retain x n (q.trials n past)

def tables : ℕ → List (Table Γ)
  | 0 => []
  | n + 1 =>
    let s := tables n
    s ++ [q.next x n s]

def table (n : ℕ) : Table Γ := q.next x n (q.tables x n)

def advance (y : ℕ → Grid d) (n : ℕ) (w : Word Γ) : Word Γ :=
  select x q.b (n + q.b) (y (n + q.b)) ((q.table x n).map (· ++ w))

def compile (y : ℕ → Grid d) : ℕ → Word Γ
  | 0 => q.advance x y 0 []
  | n + 1 => q.advance x y (n + 1) (compile y n)

end Data

end FTQCLean.AharonovBenOr.FinitePrecision
