/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Choice

/-!
# Rectangular input panels with different files for each digit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open InputMap

theorem collect [Nonempty X] {u : Net G I B F} {v : Net G J C U} {x : B → ℕ} {y : F → ℕ}
    (Z : Implementation (alphabet G) H m) (π : X → B → Q → Q)
    {z : A → ℕ} {f : A → X} {a k : ℕ} {i : C → A × B} {o : U → A × F}
    (g : Tiling u A univ v i o) (hy : Numbering (A := F) y) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f a k)
    {l : X → List (Token H.Symbol)}
    (hh : ∀ j, ∃ p : CircuitCode.Wiring H, p.Parses (l j) ∧
      Describes (Z.expand (u.primeInputs (some (π j)))) x y p) :
    let P := addressedInput (fun j => π (f j)) i
    ∃ p : CircuitCode.Wiring H, p.Parses (registerFile l a k) ∧
      Describes (Z.expand (v.primeInputs P))
        (productOrder (A := A) (B := B) z x ∘ i)
        (productOrder (A := A) (B := F) z y ∘ o) p := by
  intro P
  choose R hp hd using hh
  have htick (j : X) : (R j).ticks = u.ticks * t := by
    rw [(hd j).ticks, ht.ticks_expand, Net.prime_ticks]
  obtain ⟨p, hp, hb⟩ := register_parses hp (fun j => (hd j).inputs)
    (fun j => (hd j).outputs) htick hf.columns hf.copies
  rw [← hf.width] at hb
  refine ⟨p, hp, g.addressed Z _ ?_ hy hz ht hb⟩
  intro j
  rw [hf.digit]
  exact hd _

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
