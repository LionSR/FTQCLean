/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Menus

/-!
# Ordered files on either side of the raw classical switch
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

open Launch

variable (x : Q) [Nonempty A] {p : A → ℕ}

def entries (Q : Ports) (p : A → ℕ) :=
  byColumn (S := A) (A := Q) p (position Q)

theorem input_script (G : Alphabet Q) (J : Type) (hp : Numbering (A := A) p) :
    Spells (first G J x A) (position start) (entries (A := A) Q p)
      (inputFile G x (Fintype.card A)) := by
  have h := spread_file A (Spells.gate (G := symbols G x) () (Sum.inr false)) hp
  have hs := (h.wires (emptyGrid A) (Equiv.refl _)).index (Sum.inl : _ → Launch.Labels A J)
  have he : byColumn (S := A) (A := start) p (position start) ∘ emptyGrid A =
      position start := by funext i; exact Empty.elim i
  change Spells (first G J x A) (byColumn (S := A) (A := start) p (position start) ∘
    emptyGrid A) (entries (A := A) Q p) (inputFile G x (Fintype.card A)) at hs
  rwa [he] at hs

theorem use_script {u : Net G J A B} {b l} (h : Spells u p b l) :
    Spells (rest x u) (entries (A := A) Q p) b (useFile G x (Fintype.card A) l) := by
  have hr := spread_file A (Spells.gate (G := symbols G x) () (Sum.inr true)) h.numbered.1
  have hs := hr.wires (Equiv.refl _) (readOrder A)
  have he : byColumn (S := A) (A := one) p (position one) ∘ readOrder A = p :=
    column_one (S := A) p
  change Spells (measure G x A) (entries (A := A) Q p)
    (byColumn (S := A) (A := one) p (position one) ∘ readOrder A) _ at hs
  rw [he] at hs
  exact (hs.index (Sum.inr ∘ Sum.inl)).seq
    (((source G x).script h).index (Sum.inr ∘ Sum.inr))

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
