/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Tiling
import FTQCLean.Codes.Quantum.SeparatedPieces

/-!
# Syndrome shifts forced by distance and rate

Two offset tilings cover all but a fraction at most `2w²/p²` of data qubits on
average. Per tiling, removing each isolated group of fewer than `d` qubits costs
at most `R` logical Paulis, where `R` bounds shared syndrome ranks of separated cuts.
There is no dependence on the number of workspace sites.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {C : StabCode ι} {M : B → Pauli ι} {w p d R : ℕ}

/-- Interiors of tiles smaller than the code distance form separated pieces. -/
theorem pieces_trim (hinj : Function.Injective pos) (hp : 0 < p) (hw : w ≤ p)
    (hdp : (p - w) ^ 2 < d) (s : ℕ × ℕ) :
    Pieces (spacing pos) (w + 1) d (trim pos p w s) := by
  rw [trim_eq hp]
  intro i hi
  obtain ⟨t, ht, hi⟩ := mem_biUnion.mp hi
  refine ⟨sites pos (square (corner p s t) (p - w)), ?_, hi, ?_, ?_⟩
  · exact fun _ hj ↦ mem_biUnion.mpr ⟨_, ht, hj⟩
  · exact (card_sites_le hinj _).trans_lt (by rw [card_square]; exact hdp)
  · intro x hx y hy
    obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
    obtain ⟨t', _, hy⟩ := mem_biUnion.mp hy
    have hn : t ≠ t' := by rintro rfl; exact hny hy
    exact interiors_separated pos hp hw s hn x hx y hy

/-- The finite tradeoff at a chosen pitch, with exact interior area. -/
theorem shift_pitch (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hp : 0 < p) (hw : w ≤ p) (hdp : (p - w) ^ 2 < d)
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) :
    d * C.numLogical * p ^ 2 ≤
      2 * R * Fintype.card ι * (p - w) ^ 2 + 2 * d * w ^ 2 * Fintype.card ι := by
  have hb (s : ℕ × ℕ) := hM.logicalDim_pieces hd (by omega) (pieces_trim hinj hp hw hdp s) hr
  have h (s : ℕ × ℕ) :
      d * C.numLogical ≤
        (trim pos p w s).card * R + (trim pos p w (s + (w, w))).card * R +
          d * (trim pos p w s ∪ trim pos p w (s + (w, w)))ᶜ.card := by
    have hc := C.logicalDim_cover (trim pos p w s) (trim pos p w (s + (w, w)))
    nlinarith only [Nat.mul_le_mul_left d hc, hb s, hb (s + (w, w))]
  have he := sum_le_sum (s := range p ×ˢ range p) fun s _ ↦ h s
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_trim_zero pos hp, sum_trim pos hp,
    sum_const, card_product, card_range, smul_eq_mul] at he
  nlinarith only [he, Nat.mul_le_mul_left d (sum_double_gap pos hp hw)]

/-- **Dimension tradeoff for separated cuts.** At distance at least two, every
placement forces shared syndrome rank of order `kd/n` for gaps below that scale
in squared width. The statement includes zero gap. -/
theorem shift_packing (hinj : Function.Injective pos) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hr : ∀ U V, Disjoint U V → IsSeparated (spacing pos) (w + 1) U V →
      shiftRank C M U V ≤ R) :
    d * C.numLogical ≤ 2 * R * Fintype.card ι + 2 * w ^ 2 * Fintype.card ι := by
  let l := Nat.sqrt (d - 1)
  have hl : 0 < l := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ d - 1)
  have hp : 0 < l + w := by omega
  have hd' : (l + w - w) ^ 2 < d := by
    rw [Nat.add_sub_cancel, pow_two]
    exact (Nat.sqrt_le _).trans_lt (by omega)
  have h := shift_pitch hinj hM hd hp (Nat.le_add_left w l) hd' hr
  have h₁ : (l + w - w) ^ 2 ≤ (l + w) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have h₂ : d * w ^ 2 ≤ (l + w) ^ 2 * w ^ 2 := by
    by_cases hw : w = 0
    · simp [hw]
    apply Nat.mul_le_mul_right
    have he : d ≤ (l + 1) ^ 2 := by
      have : d - 1 < (l + 1) ^ 2 := Nat.lt_succ_sqrt' (d - 1)
      omega
    exact he.trans (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  nlinarith only [h, Nat.mul_le_mul_left (2 * R * Fintype.card ι) h₁,
    Nat.mul_le_mul_right (2 * Fintype.card ι) h₂]

end AtomArray.Transport
