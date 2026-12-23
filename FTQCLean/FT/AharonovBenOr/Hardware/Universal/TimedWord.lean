/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PlacedLetter

/-!
# A clock bound for every word, including infinite target alphabets

Each letter occupies one layer regardless of which element of the
universal set was requested. The initial identity layer is also paid.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

variable (L : Layout Q X) (C : Ports) [Nonempty C] [Nonempty L.ports]
    [Fintype X] [DecidableEq X]

local notation "UX" => Matrix.unitaryGroup X ℂ

def layerCost : ℕ := (hold T L).charge + bill T C + 1

omit [Fintype X] [DecidableEq X] in
theorem layerCost_pos : 0 < layerCost T L C := Nat.succ_pos _

theorem letter (g : UX) (hg : g ∈ letters T L C) :
    ∃ P : Program T₁ L L, P.Line g.val ∧ P.time = 1 ∧
      P.Within (layerCost T L C) (layerCost T L C) := by
  obtain ⟨_, ⟨e, v, hv, rfl⟩, rfl⟩ := hg
  let u : T.letters := ⟨v, hv⟩
  let P := send T L C e u
  have hc : P.charge ≤ layerCost T L C := by
    rw [show P = send T L C e u from rfl, send_charge, layerCost]
    omega
  have ht : P.time = 1 := by
    let : Nonempty (Script.bus Q C).ports.Carrier := inferInstanceAs (Nonempty C)
    exact Program.par_time (unitary T u) (hold T (Script.bus Q C)) (hold_time T _).symm
  exact ⟨P, (send_matrix T L C e u).line, ht, P.own_charge.mono hc hc⟩

theorem word (l : List UX) (h : ∀ u ∈ l, u ∈ letters T L C) :
    ∃ P : Program T₁ L L, P.Line l.prod.val ∧ P.time = l.length + 1 ∧
      P.Within (layerCost T L C) (layerCost T L C * (l.length + 1)) := by
  induction l with
  | nil =>
    have hc : (hold T L).charge ≤ layerCost T L C := by unfold layerCost; omega
    rw [List.prod_nil, List.length_nil, zero_add, mul_one]
    exact ⟨hold T L, (hold_exact T L).line, hold_time T L, (hold T L).own_charge.mono hc hc⟩
  | cons g l ih =>
    obtain ⟨P, hp, ht, hb⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    obtain ⟨R, hr, hs, hc⟩ := letter T L C g (h _ List.mem_cons_self)
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.mul_succ]
    exact ⟨P.seq R, hp.seq hr, by rw [Program.seq_time, ht, hs], hb.seq hc⟩

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
