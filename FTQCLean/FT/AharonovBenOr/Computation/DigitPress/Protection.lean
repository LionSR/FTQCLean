/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Pins

/-!
# Printing the packed circuit and tracking its physical input and output orders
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

open Selector Press Seam

variable (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

variable (P : Book G S m) (R : Reader G S m)
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty E]
    [DecidableEq (sites m r (J ⊕ grid B X))]
    {u : Net G J start (grid Q (grid A X))}
    {v : Net G J (grid Q (grid A X)) (grid B X)}
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    {p : A → ℕ} {y : B → ℕ} {l k : List (Token G.Symbol)}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V s}

theorem protected_script (hp : Numbering (A := A) p)
    (hc : Z.Fits d w) (hz : Vacant Z)
    (hu : Spells u (position start) (entries (A := grid A X) Q (CircuitCode.blocksOf X p)) l)
    (hv : Spells v (entries (A := grid A X) Q (CircuitCode.blocksOf X p))
      (CircuitCode.blocksOf X y) k)
    (hd : (Release.tail P R r (u.thenDo v)).body = some d') :
    let z := cold P r u (grid B X) x
    let t := (bankOut P r u (grid B X)).ticks
    ∃ i, Raw A (grid (side (grid z.pins (region S r (grid A X))) (region S r start)) E)
      p (Transit.pins E (fromPin S (grid A X) r z)) i
        (Fintype.card E * copiesPer S r t * Fintype.card X) ∧
    Numbering (A := grid (side (grid z.pins (region S r (grid A X))) (region S r start)) E) i ∧
    ∃ b : CircuitCode.Wiring V,
      b.Parses (expandFile Z (body x g a P R r t (Fintype.card A) (Fintype.card B) l k)) ∧
      Describes (Z.expand (Transit.schedule g a P u v x r d')) i
        (CircuitCode.blocksOf E (order S X r y)) b := by
  intro z t
  let _ := occupied (A := grid A X) (S := S) r
  have ha := internal_file P (hu.index (Sum.inl : J → J ⊕ grid B X)) r
  have hb := internal_file P (hv.index (Sum.inl : J → J ⊕ grid B X)) r
  have he := last_script P R hv.numbered.2 hd
  have h₁ := ha.wires (.refl _) (Seam.columns Q S r (grid A X))
  have h₂ := hb.wires (Seam.columns Q S r (grid A X)) (.refl _)
  obtain ⟨b, h, hh⟩ := connect_script x g a S r hp hc hz h₁ h₂ he
  rw [grid_card] at hh
  have hw : Fintype.card z.pins = copies t := (memory_script x _).1
  have hi := ((column_order ((hp.blocks X).region S r) h).side
    ((natural_order start).region S r)).blocks E
  refine ⟨_, raw_digits (raw_pins r z hw (CircuitCode.blocksOf X p) h), hi, ?_⟩
  obtain ⟨c, hy, hx⟩ := hh
  refine ⟨c, hy, ?_⟩
  rw [Transit.schedule, Transit.install, Net.packed, index_expand]
  exact hx.renamed _

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
