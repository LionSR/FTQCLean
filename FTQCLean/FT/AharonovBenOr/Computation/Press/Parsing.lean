/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Terminals
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Schedule

/-!
# Realizing a single parsed pin table with both actual terminal machines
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

variable {M : Printer G H} {L R : Processor} {j : ℕ}
    {z : Seam.Panel H A B} {u : Net G J A B} {l : List (Token H.Symbol)}
    {p : CircuitCode.Wiring H}

structure Linked (M : Printer G H) (L R : Processor) (u : Net G J A B)
    (j : ℕ) (z : Seam.Panel H A B) (p : CircuitCode.Wiring H)
    (a : z.pins → ℕ) (b : z.outputs → ℕ) : Prop where
  graph : Indexed z.rows.net a b p
  input : Numbering (A := z.pins) a
  output : Numbering (A := z.outputs) b
  first : ∀ x : Wire A Q,
    L.applies (T := Q) M.read (query u j) (letters x) (symbols input (x ∘ z.source))
  last : ∀ y : Wire z.outputs Q,
    R.applies (T := Q) M.read (query u j) (symbols output y) (letters (z.read y))

theorem Matches.parse [Nonempty S] {Z : Installation W S H}
    (hm : Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z l)
    (he : Ends Z M L R w d k) (ho : z.rows.net.events.Nodup) :
    ∃ p a b, p.Parses l ∧ Linked M L R u j z p a b ∧
      p.inputs = Fintype.card A * pins Z w d k (query u j) ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length := by
  let r := height w d k j u.events.length
  obtain ⟨a, e, ha, hy, hv⟩ := hm
  obtain ⟨p, hp, hn⟩ := hv.parse ho
  obtain ⟨hi, hx⟩ := hv.numbered
  obtain ⟨hl, hr⟩ := he u j
  refine ⟨p, _, _, hp, ⟨hn, hi, hx, ?_, ?_⟩, hn.inputs.trans ha.width,
    hn.outputs.trans ((Fintype.card_congr e).trans (Entrance.region_count S B r))⟩
  · intro x
    have hh := hl x
    rw [letters, ha.word (natural_order A) hi] at hh
    exact hh
  intro y
  have hh := hr (y ∘ e.symm)
  have he := symbols_move hx ((natural_order B).region S r) e (fun _ => rfl) y
  rw [hy, he]
  exact hh

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
