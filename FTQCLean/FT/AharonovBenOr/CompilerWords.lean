/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic

/-!
# Word operations for the finite-precision compiler

All lists consist of gate names. Each generation step uses only
finite list traversal and the fixed table of inverse names.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

abbrev Word (Γ : Type) := List Γ
abbrev Table (Γ : Type) := List (List Γ)

def invert (rev : Γ → Γ) (w : Word Γ) := w.reverse.map rev

def loopWord (rev : Γ → Γ) (u v : Word Γ) :=
  u ++ v ++ invert rev u ++ invert rev v

def cross (f : Word Γ → Word Γ → Word Γ) (l r : Table Γ) :=
  l.flatMap fun u => r.map (f u)

def chain (l r : Table Γ) := cross (· ++ ·) l r

def powers (l : Table Γ) : ℕ → Table Γ
  | 0 => [[]]
  | n + 1 => chain l (powers l n)

def loops (rev : Γ → Γ) (m : ℕ) (l : Table Γ) :=
  powers (cross (loopWord rev) l l) m

def cascade (tables : ℕ → Table Γ) (j : ℕ) : ℕ → Table Γ
  | 0 => [[]]
  | n + 1 => chain (tables (j + n)) (cascade tables j n)

theorem mem_cross {f : Word Γ → Word Γ → Word Γ} {l r : Table Γ} {u v : Word Γ}
    (hu : u ∈ l) (hv : v ∈ r) : f u v ∈ cross f l r :=
  List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem mem_chain {l r : Table Γ} {u v : Word Γ}
    (hu : u ∈ l) (hv : v ∈ r) : u ++ v ∈ chain l r :=
  mem_cross hu hv

theorem mem_power {t : Table Γ} {w : Fin m → Word Γ} (h : ∀ i, w i ∈ t) :
    (List.ofFn w).flatten ∈ powers t m := by
  induction m with
  | zero => simp [powers]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, powers]
    exact mem_chain (h 0) (ih fun i => h i.succ)

end FTQCLean.AharonovBenOr.FinitePrecision
