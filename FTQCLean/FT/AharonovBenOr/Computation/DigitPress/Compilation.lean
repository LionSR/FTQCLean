/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Delivery
import FTQCLean.FT.AharonovBenOr.Computation.Press.Compilation
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableAdapter

/-!
# Uniform compilation on the chosen digit-converting hardware with an actual code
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

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]

open CircuitCode.Concise

/-- All three programs, their common time bound, and the approximation
library precede the request. The number of input copies includes both
digit conversions, the relay pins and all recursive levels. -/
def Compiles (D : Transit.Backend Z g Y) (a : Adapter T (words X Q)) (V : Alphabet T) :=
  ∃ (k w d : ℕ) (L : Synthesis W (a.gates V) w d) (M : Printer V Y) (P R : Processor)
      (b : Polynomial ℕ), V.Bounded k ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B), u.Timed →
    ∀ (j : ℕ) (ε : ℝ), Precision j ε →
    let q := query (compact u) j
    let l := emit D a L k q
    let r := height w d (k * Fintype.card X) j u.events.length
    (∃ z, Installed D a L k j (compact u) z) ∧
    ∃ p : CircuitCode.Wiring Y,
      p.inputs = Fintype.card A * pins Z X E w d k q ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E ∧
      ∀ z, Installed D a L k j (compact u) z →
        Delivery M P R (bill D X k w d) u j (b.eval (u.events.length + j))
          l p z D.threshold ε

theorem compilation [Finite V.Symbol] {h : Definition20 (Target.alphabet W) W S q ℓ}
    (hz : Z.Ready h) (hf : W.letters.Finite) (hp : FinitePrecision.PolySet W.letters)
    (hd : Vacant D.compiler) (a : Adapter T (words X Q)) (hv : PolySource V) :
    Compiles D a V := by
  let _ := clockedFinite hf
  let _ : Finite (a.gates V).Symbol := inferInstanceAs (Finite V.Symbol)
  obtain ⟨k, hk⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.finite_ports hv
  obtain ⟨w, d, _, ⟨L⟩⟩ := synthesis (hv.gates a) h.universal hp
  obtain ⟨M, hm⟩ := machine W.blank g a L Z.code.book Z.code.reader D.compiler k
    (factor w d) Z.code.goodPeriod
  obtain ⟨P, R, he⟩ := terminals D a M w d k
  obtain ⟨b, hb⟩ := running_time M P R hk
  refine ⟨k, w, d, L, M, P, R, b, hk, ?_⟩
  intro J A B _ _ u ht j ε hε q l r
  obtain ⟨z, hi⟩ := install D a L k j ((compact_cost u).2.2.2.mpr ht)
  have hl : M.Halts q l := hm q
  have hs := hb J A B u j l hl
  obtain ⟨p, hx, hu, hy⟩ := hi.delivered hz hd hk ht hε hl hs he
  refine ⟨⟨z, hi⟩, p, hu, hy, fun z' hz' => ?_⟩
  obtain ⟨p', hd', _, _⟩ := hz'.delivered hz hd hk ht hε hl hs he
  rwa [hd'.table.unique hx.table] at hd'

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
