/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Address

/-!
# Computing both selector addresses from a single encoded bank offset
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

def bankOrder (Q S : Ports) (r : ℕ) (p : A → ℕ) :=
  regionOrder S r (entries (A := A) Q p) ∘ Seam.columns Q S r A

theorem bank_order (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    Numbering (A := grid Q (region S r A)) (bankOrder (A := A) Q S r p) :=
  ((column_order hp (natural_order Q)).region S r).along (Seam.columns Q S r A)

def swapDigit (q h c j : ℕ) :=
  (j / h / q * h + j % h) * (c + q) + (c + j / h % q)

theorem split_digit {i j : ℕ} (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

theorem bank_slot (Q S : Ports) (r : ℕ) (p : A → ℕ) (c : ℕ)
    (i : grid Q (region S r A)) :
    swapDigit (Fintype.card Q) (Fintype.card S ^ r) c (bankOrder (A := A) Q S r p i) =
      regionOrder S r p i.2 * (c + Fintype.card Q) + (c + position Q i.1) := by
  rcases i with ⟨a, y⟩
  obtain ⟨ho, hs⟩ := column_slot Q S r a y
  change swapDigit _ _ c (regionOrder S r (entries (A := A) Q p)
    (Seam.columns Q S r A (a, y))) = regionOrder S r p y * _ + _
  rw [region_rank, ho, hs, region_rank S r p]
  let j := p (origin S r y)
  obtain ⟨hv, hw⟩ := split_digit (i := j * Fintype.card Q + position Q a) (slot_lt S r y)
  obtain ⟨he, hf⟩ := split_digit (i := j) ((natural_order Q).lt a)
  change swapDigit _ _ c ((j * Fintype.card Q + position Q a) * Fintype.card S ^ r +
    slot S r y) = _
  rw [swapDigit, hv, hw, he, hf]

theorem swap_fast (q c : ℕ) :
    Fast₂ unary unary unary (fun h j => swapDigit q h c j) := by
  have a := divide_fast.comp Fast.snd Fast.fst
  have b := Fast₂.mul.comp (divide_fast.comp a (Fast.const q)) Fast.fst
  have d := Fast₂.add.comp b (remain_fast.comp Fast.snd Fast.fst)
  exact Fast₂.add.comp (Fast₂.mul.comp d (Fast.const (c + q)))
    (Fast₂.add.comp (Fast.const c) (remain_fast.comp a (Fast.const q)))

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
