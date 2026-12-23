/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ShiftBlank

/-!
# Parallel timed controls with one paid pair per repeated input symbol
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

def interleave (S : Ports) : side S S ≃ grid S two where
  toFun := Sum.elim (fun i => (i, none)) (fun i => (i, some ()))
  invFun x := match x.2 with
    | none => .inl x.1
    | some _ => .inr x.1
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, _ | _⟩ <;> rfl

def row (D : Control G) (S : Ports) [Nonempty S] :
    Script G (side S S) (side S S) :=
  (parallelRecovery D.circuit S).wires (interleave S) (interleave S)

theorem row_timed (D : Control G) (S : Ports) [Nonempty S] : (D.row S).Timed :=
  parallel_timed D.timed S

def part (M : Act Q (side S S) (side S S)) (z x : Wire S Q) : Act Q S S :=
  Matrix.of fun i j => M ((split S S Q).symm (z, i)) ((split S S Q).symm (x, j))

theorem interleave_word (x y : Wire S Q) :
    move Q (interleave S) ((split S S Q).symm (x, y)) =
      (collect S two Q).symm (fun i => doublet (x i) (y i)) := by
  funext u
  rcases u with ⟨i, _ | _⟩ <;> rfl

theorem row_part [Nonempty S] {M : Act Q (side S S) (side S S)}
    (hm : Branch (D.row S) n M) (z x : Wire S Q) :
    ∃ (s : Finset S) (K : S → Mat Q Q), s.card ≤ n ∧
      (∀ i ∉ s, ∃ u : ℂ, K i = u • (D.shift (x i)).val) ∧ part M z x = bank K := by
  obtain ⟨N, hn, rfl⟩ := hm
  obtain ⟨v, H, rfl, hh, he⟩ := (parallel_runs D.circuit S).split hn
  refine ⟨_, fun i => slice (H i) (z i) (x i), charged_sites v, ?_, ?_⟩
  · intro i hi
    have h0 : v i = 0 := by simpa using hi
    exact D.clean_slice (h0 ▸ hh i) _ _
  ext i j
  change N (move Q (interleave S) ((split S S Q).symm (z, i)))
    (move Q (interleave S) ((split S S Q).symm (x, j))) = _
  rw [interleave_word, interleave_word]
  exact congrArg (fun T : Act (words two Q) S S =>
    T (fun k => doublet (z k) (i k)) (fun k => doublet (x k) (j k))) he

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
