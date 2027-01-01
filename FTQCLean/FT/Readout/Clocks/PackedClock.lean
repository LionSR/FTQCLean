/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PackedPrice
import FTQCLean.FT.Readout.Clocks.SwitchPlan

/-!
# Exact time, width and gate budgets near a full syndrome space

All codes, including competitors with dependent checks, are compared
in the direct model. A cut on one independent row gives an integer
width floor. The construction makes this many copies in *every*
row and chooses the order of existing gates to suppress all signs.
-/

open Finset StabCode

namespace PauliReadout

variable {n r w c T b A G : ℕ}

/-- Enough room to clock the comparisons at the end while booking
an ordinary prefix. These simple sufficient inequalities are most
useful at moderate widths. -/
structure SwitchRoom (n r w c b T : ℕ) : Prop where
  positive : 0 < c
  pairs : r ≤ b * c
  clashes : 2 * n + 2 * r ^ 2 ≤ 3 * w
  space : (r + 2 * b) * c + 2 * r ^ 2 ≤ w
  time : r + Nat.clog 2 c + 2 * b ≤ T

/-- The resources for a basis with `r` rows of weight `w` and
`c` controls per row, with exactly the necessary number of copies. -/
theorem packed_direct (h : PackedWeight n r w) (hs : SwitchRoom n r w c b T)
    (hu : w ≤ throughput c T) : Direct n (n - r) (r * c) (r * (w + (c - 1))) T := by
  obtain ⟨S, M, hm, hd, hk, hw⟩ := h.exists_basis
  obtain ⟨p⟩ := SwitchSites.exists_of_clashes (M := M)
    (fun j => by rw [hw]; have := hs.space; omega) (by
      intro j k hj
      have := packed_clashes h hd hk hm hj.ne
      have := hs.clashes
      omega)
  let D := T - (Nat.clog 2 c + 2 * b)
  have hr := h.rank_ge
  have ht := hs.time
  have he : T = D + Nat.clog 2 c + 2 * b := by unfold D; omega
  have hi : r ≤ D := by unfold D; omega
  have hl (i : Fin n) : #(rows M i) ≤ D :=
    (card_le_univ _).trans (by rwa [Fintype.card_fin])
  have hc : Room p.ordinary p.allSites c (2 * b) := by
    apply Room.of_rows
    intro j
    have ha : (M j).support \ p.allSites ⊆ p.ordinary j \ p.allSites := by
      intro i hh
      obtain ⟨hi, hh⟩ := mem_sdiff.mp hh
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi, fun hf => hh (p.includes _ hf)⟩, hh⟩
    rw [Fintype.card_fin]
    refine le_trans (le_trans ?_ (le_card_sdiff _ _)) (card_le_card ha)
    rw [← GenPauli.weight_eq_card_support, hw]
    have := hs.space
    have := p.size
    omega
  have hg : (∑ j, (M j).weight) + r * c - r = r * (w + (c - 1)) := by
    have hp := hs.positive
    simp only [hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add, Nat.mul_sub,
      mul_one]
    have := Nat.mul_le_mul_left r hp
    omega
  rw [← hg, he]
  exact Direct.of_switches hm.isGeneratedBy hd hk p (by omega) hs.positive
    (Nat.le_pow_clog (by decide) _) hl (by intro j; rwa [hw, ← he]) hc hs.pairs

/-- **Complete feasibility at a deadline**, including both
integer budgets. Either inequality can be independently tight. -/
theorem packed_iff (h : PackedWeight n r w) (hs : SwitchRoom n r w c b T)
    (hu : w ≤ throughput c T) (hc : Requires w c T) :
    Direct n (n - r) A G T ↔ r * c ≤ A ∧ r * (w + (c - 1)) ≤ G :=
  ⟨fun hx => hx.packed_price h hc,
    fun hh => (packed_direct h hs hu).mono le_rfl hh.1 hh.2 le_rfl⟩

/-- A single circuit attains both deadline optima. -/
theorem packed_optimal (h : PackedWeight n r w) (hs : SwitchRoom n r w c b T)
    (hu : w ≤ throughput c T) (hc : Requires w c T) :
    leastControls n (n - r) T = r * c ∧ leastGatesAt n (n - r) T = r * (w + (c - 1)) :=
  packed_minima h hc (packed_direct h hs hu)

/-- Exact optimum depth at the given width. It is unnecessary
to choose `c` by rate inversion when the width is given. -/
theorem packed_time (h : PackedWeight n r w) (hs : SwitchRoom n r w c b T)
    (hu : w ≤ throughput c T) (hc : Requires w (c + 1) (T - 1))
    (ha : r * c ≤ A) (ha' : A < r * (c + 1)) : leastDepth n (n - r) A = T :=
  packed_deadline h (by have := hs.time; have := h.rank_ge; omega) hc ha'
    ((packed_direct h hs hu).mono le_rfl ha le_rfl le_rfl)

/-- No fanout at the minimum width. The same data-only clock
minimizes all three resources subject to that width. -/
theorem packed_serial (h : PackedWeight n r w)
    (hd : 2 * n + 2 * r ^ 2 ≤ 3 * w) (hw : 3 * r + 2 * r ^ 2 ≤ w) :
    Direct n (n - r) r (r * w) w ∧ leastDepth n (n - r) r = w ∧
      leastControls n (n - r) w = r ∧ leastGatesAt n (n - r) w = r * w := by
  have hr := h.rank_ge
  have hs : SwitchRoom n r w 1 r w :=
    ⟨by decide, by simp, hd, by rw [mul_one]; omega, by simp only [Nat.clog_one_right]; omega⟩
  have hu : w ≤ throughput 1 w := by
    simp only [throughput, Nat.clog_one_right, pow_zero, mul_one]
    omega
  have hh : Requires w (1 + 1) (w - 1) :=
    .inr ⟨0, by simp only [pow_zero, Nat.add_sub_cancel, mul_one]; omega⟩
  have ha := packed_time h hs hu hh (A := r) (by simp) (by omega)
  simpa using And.intro (packed_direct h hs hu) (And.intro ha
    (packed_optimal h hs hu (.inl le_rfl)))

end PauliReadout
