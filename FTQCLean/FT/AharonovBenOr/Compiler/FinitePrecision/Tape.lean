/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Search

/-!
# A finite input convention for the compiler

An input consists of the requested number of bits and two
finite lists of dyadic grids. Missing records read as zero.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

abbrev Tape (m d : ℕ) := ℕ × List (Fin m → Grid d) × List (Grid d)

def Tape.x (p : Tape m d) : Input (Fin m) d := fun i => p.2.1[i]?.getD 0

def Tape.y (p : Tape m d) : ℕ → Grid d := fun i => p.2.2[i]?.getD 0

def machine (q : Data (Fin m) d) (p : Tape m d) : Word (Fin m) :=
  q.compile (Tape.x p) (Tape.y p) p.1

def packet (x : Input (Fin m) d) (y : ℕ → Grid d) (k r : ℕ) : Tape m d :=
  (k, List.ofFn (fun i : Fin (r + 1) => x i), List.ofFn (fun i : Fin (r + 1) => y i))

theorem packet_x (x : Input (Fin m) d) (y : ℕ → Grid d) (k : ℕ) (hi : j ≤ n) :
    Tape.x (packet x y k n) j = x j := by
  simp only [List.getElem_ofFn, Option.getD_some, Tape.x, packet,
    List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi :
      j < (List.ofFn (fun i : Fin (n + 1) => x i)).length)]

theorem packet_y (x : Input (Fin m) d) (y : ℕ → Grid d) (k : ℕ) (hi : j ≤ n) :
    Tape.y (packet x y k n) j = y j := by
  simp only [List.getElem_ofFn, Option.getD_some, Tape.y, packet,
    List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi :
      j < (List.ofFn (fun i : Fin (n + 1) => y i)).length)]

end FTQCLean.AharonovBenOr.FinitePrecision
