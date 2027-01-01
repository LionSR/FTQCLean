/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TaggedTriples
import FTQCLean.Cert.SyndromeColumns
import FTQCLean.Binary.Tricolor.TriangleProducts

/-!
# Commuting packets with four local address bits

These finite certificates are new. Regard the four bits as two
quaternary coordinates. Take multiplication by a nontrivial cube
root of unity as the second permutation. A six-point selection
and its ten-point complement both pass the tagged commutator
test, as does an eight-point selection. All tests below are
checked by the Lean kernel through the general column verifier.
-/

open Function FTQCLean.Cert FTQCLean.Cert.SyndromeColumns

namespace Symp.Checks.Packets

/-- A complete local address table, possibly with holes. -/
structure Packet (n : ℕ) where
  x : Fin n → Fin 4 → F2
  y : Fin n → Fin 4 → F2
  sep : Separate (tagged x y)
  comm : ∀ j k, form (tagged x y j) (tagged x y k) = 0

private def addr : Bool ⊕ Fin 4 → Fin 6 :=
  Sum.elim (fun b => if b then 1 else 0) (fun i => ⟨i.val + 2, by omega⟩)

private theorem certify (L : List Pair) (hc : check 6 L)
    (ht : ∀ p ∈ L, F2.ofNatBit p.1 0 = 1 ∧ F2.ofNatBit p.2 0 = 0 ∧
      F2.ofNatBit p.1 1 = 0 ∧ F2.ofNatBit p.2 1 = 1) : Nonempty (Packet L.length) := by
  let x (i : Fin L.length) (j : Fin 4) := F2.ofNatBit (L.get i).1 (j.val + 2)
  let y (i : Fin L.length) (j : Fin 4) := F2.ofNatBit (L.get i).2 (j.val + 2)
  have he (j) : tagged x y j = matrix 6 L (addr j) := by
    rcases j with b | j
    · funext i
      rcases i with i | i <;> obtain ⟨h₀, h₁, h₂, h₃⟩ := ht _ (List.get_mem L i)
      · cases b
        · exact h₀.symm
        exact h₂.symm
      cases b
      · exact h₁.symm
      exact h₃.symm
    rfl
  obtain ⟨hs, hh⟩ := check_sound hc
  refine ⟨x, y, separate_iff.mpr ?_, fun j k => by rw [he, he, hh]⟩
  intro v hv hw
  apply separate_iff.mp hs v _ hw
  rw [mem_dual_span, Set.forall_mem_range] at hv ⊢
  intro j
  have ha : ∀ j, ∃ i, addr i = j := by decide +kernel
  obtain ⟨i, rfl⟩ := ha j
  rw [← he]
  exact hv i

theorem six : Nonempty (Packet 6) :=
  certify [(9, 14), (13, 6), (21, 42), (29, 38), (37, 58), (41, 62)]
    (by decide +kernel) (by decide +kernel)

theorem eight : Nonempty (Packet 8) :=
  certify [(9, 14), (13, 6), (17, 34), (21, 42), (41, 62), (45, 54), (49, 18), (53, 26)]
    (by decide +kernel) (by decide +kernel)

theorem ten : Nonempty (Packet 10) :=
  certify [(1, 2), (9, 14), (17, 34), (21, 42), (25, 46), (29, 38), (33, 50), (45, 54),
    (49, 18), (53, 26)] (by decide +kernel) (by decide +kernel)

theorem full : Nonempty (Packet 16) :=
  certify [(1, 2), (5, 10), (9, 14), (13, 6), (17, 34), (21, 42), (25, 46), (29, 38),
    (33, 50), (37, 58), (41, 62), (45, 54), (49, 18), (53, 26), (57, 30), (61, 22)]
    (by decide +kernel) (by decide +kernel)

end Symp.Checks.Packets
