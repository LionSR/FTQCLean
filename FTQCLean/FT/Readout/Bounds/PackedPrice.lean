/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.PackedWeight
import FTQCLean.FT.Readout.Bounds.Diagonal
import FTQCLean.FT.Readout.ActiveControls
import FTQCLean.FT.Readout.Latin.Price

/-!
# Width and gate prices at maximum payload

At perfect and seven-hole lengths the weight floor applies to each
basis row. In particular integer rounding of each control group
cannot be shared among the checks. The lower bound charges for all
required copies, including when a redundant list is measured.
-/

open Finset StabCode

namespace PauliReadout

variable {n k r w c A G T q : ℕ}

/-- A cut witnessing that a row of `w` interactions needs at least
`c` control wires in `T` ticks. One wire is always required. -/
def Requires (w c T : ℕ) : Prop :=
  c ≤ 1 ∨ ∃ q, 2 ^ q + (T - (q + 1)) * (c - 1) < w

theorem Requires.mono {U : ℕ} (h : Requires w c T) (hu : U ≤ T) : Requires w c U :=
  h.imp_right fun ⟨q, hq⟩ => ⟨q, lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hu _)) _) hq⟩

/-- The necessary width only uses the growth constraints. -/
theorem Requires.le {M : Fin r → Pauli (Fin n)} {a : Fin r → ℕ} {o d : ℕ}
    {s : Schedule M a d} (h : Requires w c T) (hs : s.Pipelined o) (ht : o + d ≤ T)
    {j : Fin r} (ha : 0 < a j) (hw : w ≤ (M j).weight) : c ≤ a j := by
  rcases h.mono ht with hh | ⟨q, hq⟩
  · omega
  by_contra! he
  have hc := (hs j).cut (s.uses_le o j) (o + d) q
  rw [s.uses_sum] at hc
  have := Nat.mul_le_mul_left (o + d - (q + 1)) (show a j ≤ c - 1 by omega)
  omega

/-- Copying is charged to any chosen independent sublist. A spare
identity generator cannot subsidize a required fanout. -/
theorem Plan.packed_price (P : Plan n) (h : PackedWeight n r w)
    (hk : n - r ≤ P.S.numLogical) (ht : P.depth ≤ T) (hc : Requires w c T) :
    r * c ≤ P.controls ∧ r * (w + (c - 1)) ≤ P.gates := by
  obtain ⟨e, hb, _⟩ := P.generates.exists_basis_embedding
  have hu (j : Fin P.S.rank) : c ≤ P.a (e j) :=
    hc.le P.during.pipelined (by simpa using (Nat.le_add_right P.t P.b).trans ht)
      (P.positive _) (h.row P.distance hk hb j)
  have ha := sum_le_univ_sum_of_nonneg (s := univ.image e)
    (fun i => Nat.zero_le (P.a i - 1))
  rw [sum_image e.injective.injOn] at ha
  have hb' := (sum_le_sum (s := univ) fun j _ => Nat.sub_le_sub_right (hu j) 1).trans ha
  have hd := h.rank_eq P.distance hk
  rw [sum_const, card_univ, Fintype.card_fin, hd, smul_eq_mul] at hb'
  change r * (c - 1) ≤ P.copies at hb'
  have hw : r * w ≤ P.work := h.work P.distance hk P.generates
  have hr := P.generates.rank_le_card
  rw [Fintype.card_fin, hd] at hr
  rw [Plan.controls_count, Plan.gates_count, mul_add]
  have hi : r * c ≤ r * (c - 1) + r := by
    rw [← mul_add_one]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Joint lower bounds** on all direct plans at this payload. -/
theorem Direct.packed_price (hx : Direct n (n - r) A G T) (h : PackedWeight n r w)
    (hc : Requires w c T) : r * c ≤ A ∧ r * (w + (c - 1)) ≤ G := by
  obtain ⟨P, hk, ha, hg, ht⟩ := hx
  have hh := P.packed_price h hk ht hc
  exact ⟨hh.1.trans ha, hh.2.trans hg⟩

/-- At these lengths a diagonal sweep is an exact gate minimizer
even against unlimited control budgets. -/
theorem packed_gates (h : PackedWeight n r w) (ha : r ≤ A) :
    leastGates n (n - r) A = r * w := by
  obtain ⟨S, M, hm, hd, hk, hw⟩ := h.exists_basis
  have hx := Direct.diagonal hm.isGeneratedBy hd hk
  simp only [hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hx
  obtain ⟨⟨_, hu⟩, hl⟩ := leastGates_spec (hx.mono le_rfl ha le_rfl le_rfl)
  exact hl.antisymm (by simpa using (hu.packed_price h (.inl (le_refl 1))).2)

/-- Attaining the integer floor minimizes both resources at once. -/
theorem packed_minima (h : PackedWeight n r w) (hc : Requires w c T)
    (hx : Direct n (n - r) (r * c) (r * (w + (c - 1))) T) :
    leastControls n (n - r) T = r * c ∧ leastGatesAt n (n - r) T = r * (w + (c - 1)) := by
  obtain ⟨⟨_, ha⟩, hu⟩ := leastControls_spec hx
  obtain ⟨⟨_, hg⟩, hv⟩ := leastGatesAt_spec hx
  exact ⟨hu.antisymm (ha.packed_price h hc).1, hv.antisymm (hg.packed_price h hc).2⟩

/-- It suffices to find a cut making one additional control per
row necessary at the previous tick. -/
theorem packed_deadline (h : PackedWeight n r w) (ht : 0 < T) (hc : Requires w (c + 1) (T - 1))
    (ha : A < r * (c + 1)) (hx : Direct n (n - r) A G T) :
    leastDepth n (n - r) A = T := by
  obtain ⟨⟨_, h'⟩, hu⟩ := leastDepth_spec hx
  exact hu.antisymm (le_of_not_gt fun he => ha.not_ge
    (h'.packed_price h (hc.mono (by omega))).1)

end PauliReadout
