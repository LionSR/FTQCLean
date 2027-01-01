/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Choice

/-!
# A bounded frontier of relative costs

After each observation commit one Pauli frame increment. Index the
other possible current frames by their difference from the committed
one. Only a bounded nonnegative score survives for each difference.
A new data error can move to any frame in one step. Consequently no
two new scores differ by more than one data word and one check word.
The bound holds on arbitrary inputs and has no duration parameter.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q]

abbrev Table (P Q : Type) [Fintype P] [Fintype Q] :=
  Word P → Fin (Fintype.card P + Fintype.card Q + 1)

def values (s : Table P Q) (x : Word P) : ℕ := (s x).val

theorem weight_le (x : Word P) : hammingNorm x ≤ Fintype.card P := by
  classical
  exact card_le_univ _

/-- The table contains no predecessor pointers and no alternative paths. -/
noncomputable def center (Q : Type) [Fintype Q] (c : Word P → ℕ) : Table P Q :=
  fun x => ⟨min (c (pick c + x) - c (pick c)) (Fintype.card P + Fintype.card Q),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

def Bounded (Q : Type) [Fintype Q] (c : Word P → ℕ) : Prop :=
  ∀ x y, c x ≤ c y + Fintype.card P + Fintype.card Q

theorem centered {c : Word P → ℕ} (h : Bounded Q c) (x : Word P) :
    c (pick c + x) = c (pick c) + values (center Q c) x := by
  have := h (pick c + x) (pick c)
  have := best c (pick c + x)
  simp only [values, center]
  omega

theorem zero_score (c : Word P → ℕ) :
    values (center Q c) 0 = 0 := by
  simp [values, center]

variable (H : Matrix Q P F2)

def start (known : Bool) (y : Word Q) (x : Word P) :=
  (if known then hammingNorm x else 0) + hammingNorm (y + H *ᵥ x)

theorem start_bound (known : Bool) (y : Word Q) : Bounded Q (start H known y) := by
  intro x z
  have hx := weight_le x
  have hy := weight_le (y + H *ᵥ x)
  unfold start
  split <;> omega

noncomputable def extend (c : Word P → ℕ) (y : Word Q) (x : Word P) : ℕ :=
  let step := fun z => c z + hammingNorm (x + z)
  step (pick step) + hammingNorm (y + H *ᵥ x)

theorem extend_le (c : Word P → ℕ) (y : Word Q) (x z : Word P) :
    extend H c y x ≤ c z + hammingNorm (x + z) + hammingNorm (y + H *ᵥ x) :=
  Nat.add_le_add_right (best (fun u => c u + hammingNorm (x + u)) z) _

theorem extend_eq (c : Word P → ℕ) (y : Word Q) (x : Word P) :
    ∃ z, extend H c y x = c z + hammingNorm (x + z) + hammingNorm (y + H *ᵥ x) :=
  ⟨pick (fun u => c u + hammingNorm (x + u)), rfl⟩

theorem extend_bound (c : Word P → ℕ) (y : Word Q) : Bounded Q (extend H c y) := by
  intro x z
  obtain ⟨u, hu⟩ := extend_eq H c y z
  have := extend_le H c y x u
  have := weight_le (x + u)
  have := weight_le (y + H *ᵥ x)
  omega

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
