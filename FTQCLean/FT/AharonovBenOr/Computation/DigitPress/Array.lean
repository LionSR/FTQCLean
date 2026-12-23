/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Blocks
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Realization
import FTQCLean.FT.AharonovBenOr.Computation.Press.Copies
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Loader

/-!
# Addressed raw inputs for the full bank of variable-length relays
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

open Selector Stored Press

variable (G : Alphabet Q) (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

def array (t n k : ℕ) :=
  registerFile (fun j => relayFile G x g (fun i y => g.embed (a.embed y j) i) t) n k

theorem array_fast {D : Type} {c : D → Bits} {j n k : D → ℕ}
    (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits)
    (hj : Fast c unary j) (hn : Fast c unary n) (hk : Fast c unary k) :
    Fast c (file b) (fun d => array G x g a (j d) (n d) (k d)) :=
  register b (l := fun i d =>
    relayFile G x g (fun v y => g.embed (a.embed y i) v) (j d))
    (fun _ => (relay_fast _ _ _ _ b).comp hj) hn hk

theorem array_script {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}
    (hc : Z.Fits d w) (ht : 0 < t) (S : Ports) [Nonempty S] {p : S → ℕ} {f : S → X}
    (hp : Numbering (A := S) p) (hf : Tags X p f n k) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (storeOn G (z.net S))
        (some (fun i y => g.embed (a.embed y (f i.1.2)) i.2))
        (Press.byColumn (S := S) (A := z.pins) p b) p (array G x g a t n k) := by
  intro z
  obtain ⟨he, b, hb, hh⟩ := realize_script G x g ht
  have hr := rack_columns z.circuit (S := S) (fun i => label S z.names i)
  have hl := (controls G x).tile (hr.wires (Equiv.refl _) (Launch.readOrder S))
  have hg := (digits g (menu G x)).tiles hl
  let l := fun j : X => relayFile G x g (fun i y => g.embed (a.embed y j) i) t
  have hs := collect Z (fetchDigit (S := z.pins) g a) hg
    ((natural_order one).blocks E) hc hp hf
    (x := CircuitCode.blocksOf E b) (l := fun i => expandFile Z (l i))
    (fun i => (expand_file Z (hh (fun e y => g.embed (a.embed y i) e))).parses)
  obtain ⟨p', hp', hd⟩ := hs
  erw [product_blocks (C := grid z.pins S) (X := S) (A := z.pins) E p b Prod.swap,
    product_blocks (C := S) (X := S) (A := one) E p (position one)
      (Prod.swap ∘ Launch.readOrder S)] at hd
  have ho : productOrder (A := S) (B := one) p (position one) ∘
      (Prod.swap ∘ Launch.readOrder S) = p := column_one (S := S) p
  erw [ho] at hd
  refine ⟨he, b, hb, p', ?_, hd⟩
  rw [array, expand_register]
  exact hp'

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
