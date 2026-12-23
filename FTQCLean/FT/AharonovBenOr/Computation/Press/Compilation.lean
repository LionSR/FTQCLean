/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Realize
import FTQCLean.FT.AharonovBenOr.Printer.Request.Finish

/-!
# Polynomial bit compilation on the actual supplied computation code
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

open CircuitCode.Concise Seam

/-- All three programs, the synthesis library and a joint polynomial
time bound are fixed before the input circuit and error budget. The
printer emits the same file for all legal scheduling choices. -/
def Compiles [Nonempty S] (Z : Installation W S H) (G : Alphabet Q) :=
  ∃ (k w d : ℕ) (D : Synthesis W G w d) (M : Printer G H) (L R : Processor)
      (b : Polynomial ℕ), G.Bounded k ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B), u.Timed →
    ∀ (j : ℕ) (ε : ℝ), Precision j ε →
    let q := query (compact u) j
    let l := emit Z D k q
    (∃ z, Installed Z D k j (compact u) z) ∧
    ∃ p : CircuitCode.Wiring H,
      p.inputs = Fintype.card A * pins Z w d k q ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length ∧
      ∀ z, Installed Z D k j (compact u) z →
        Delivery M L R (bill Z k w d) u j (b.eval (u.events.length + j))
          l p z Z.device.threshold ε

theorem compilation [Nonempty S] [Finite G.Symbol]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    (hz : Z.Ready h) (hf : W.letters.Finite) (hp : FinitePrecision.PolySet W.letters)
    (hg : PolySource G) : Compiles Z G := by
  let _ := clockedFinite hf
  obtain ⟨k, hk⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.finite_ports hg
  obtain ⟨w, d, _, ⟨D⟩⟩ := synthesis hg h.universal hp
  obtain ⟨M, hm⟩ := machine W.blank D Z.code.book Z.code.reader Z.device.compiler k
    (factor w d) Z.code.goodPeriod
  obtain ⟨L, R, he⟩ := terminals Z M w d k
  obtain ⟨b, hb⟩ := running_time M L R hk
  refine ⟨k, w, d, D, M, L, R, b, hk, ?_⟩
  intro J A B _ _ u ht j ε hε q l
  obtain ⟨z, hi⟩ := install Z D k j ((compact_cost u).2.2.2.mpr ht)
  have hl : M.Halts q l := hm q
  have hs := hb J A B u j l hl
  obtain ⟨p, hd, hx, hy⟩ := hi.delivered hz hk ht hε hl hs he
  refine ⟨⟨z, hi⟩, p, hx, hy, fun z' hz' => ?_⟩
  obtain ⟨p', hd', _, _⟩ := hz'.delivered hz hk ht hε hl hs he
  rwa [hd'.table.unique hd.table] at hd'

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
