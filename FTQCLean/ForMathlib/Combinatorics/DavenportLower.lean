/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Davenport

/-!
# Lower bounds for the Davenport constant

* `Davenport.lt_davenport`: if some sequence of length `n` has no nonempty zero-sum subsequence,
  then `n < D(G)`.
* `Davenport.not_zeroSum_of_injective`: zero-sum free sequences transport along injective
  homomorphisms, so `D(H) ≤ D(G)` for a subgroup `H ≤ G` (`Davenport.davenport_mono`).
* `Davenport.not_zeroSum_addOrderOf`: for `g` of order `n`, the sequence `g, …, g` of length
  `n - 1` is zero-sum free, so `ord(g) ≤ D(G)`.
* `Davenport.not_zeroSum_pi`: in `∏ᵢ ℤ/nᵢ`, the unit vectors `eᵢ`, each repeated `nᵢ - 1`
  times, form a zero-sum free sequence, so `D(∏ᵢ ℤ/nᵢ) ≥ 1 + ∑ᵢ (nᵢ - 1)`
  (`Davenport.davenport_pi_ge`).
-/

open Finset

namespace Davenport

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- If `ZeroSum G n` fails then `n < D(G)`. -/
theorem lt_davenport [Fintype G] {n : ℕ} (h : ¬ZeroSum G n) : n < davenport G := by
  classical
  unfold davenport
  by_contra hle
  push Not at hle
  exact h ((Nat.find_spec (⟨Fintype.card G, zeroSum_of_card_le le_rfl⟩ :
    ∃ n, ZeroSum G n)).mono hle)

/-- `ZeroSum G (D(G))`. -/
theorem zeroSum_davenport [Fintype G] : ZeroSum G (davenport G) := by
  classical
  unfold davenport
  exact Nat.find_spec (⟨Fintype.card G, zeroSum_of_card_le le_rfl⟩ : ∃ n, ZeroSum G n)

/-- `ZeroSum G n` holds exactly from `D(G)` on. -/
theorem zeroSum_iff [Fintype G] {n : ℕ} : ZeroSum G n ↔ davenport G ≤ n := by
  refine ⟨fun h => ?_, fun h => zeroSum_davenport.mono h⟩
  by_contra hlt
  push Not at hlt
  classical
  unfold davenport at hlt
  exact Nat.find_min _ hlt h

/-- Zero-sum free sequences transport along injective homomorphisms. -/
theorem not_zeroSum_of_injective (f : H →+ G) (hf : Function.Injective f) {n : ℕ}
    (h : ¬ZeroSum H n) : ¬ZeroSum G n := by
  intro hG
  apply h
  intro a
  obtain ⟨J, hJ, hs⟩ := hG (f ∘ a)
  refine ⟨J, hJ, hf ?_⟩
  rw [map_sum, map_zero]
  exact hs

/-- **Monotonicity.** `D(H) ≤ D(G)` when `H` embeds in `G`. -/
theorem davenport_mono [Fintype G] [Fintype H] (f : H →+ G) (hf : Function.Injective f) :
    davenport H ≤ davenport G := by
  rcases Nat.eq_zero_or_pos (davenport H) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have h : ¬ZeroSum H (davenport H - 1) := fun h =>
    absurd (zeroSum_iff.1 h) (by omega)
  have := lt_davenport (not_zeroSum_of_injective f hf h)
  omega

/-- For `g` of additive order `n`, the constant sequence `g` of length `n - 1` is zero-sum free. -/
theorem not_zeroSum_addOrderOf (g : G) : ¬ZeroSum G (addOrderOf g - 1) := by
  intro h
  obtain ⟨J, hJ, hs⟩ := h fun _ => g
  rw [sum_const, ← natCast_zsmul, ← Int.cast_natCast (R := ℤ) _] at hs
  rw [Int.cast_id, natCast_zsmul, addOrderOf_dvd_iff_nsmul_eq_zero.symm] at hs
  have hpos := hJ.card_pos
  have hle : #J ≤ addOrderOf g - 1 := by simpa using card_le_univ J
  have := Nat.le_of_dvd hpos hs
  omega

/-- **`ord(g) ≤ D(G)`.** -/
theorem addOrderOf_le_davenport [Fintype G] (g : G) : addOrderOf g ≤ davenport G := by
  have := lt_davenport (not_zeroSum_addOrderOf g)
  omega

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

omit [Fintype ι] in
/-- In `∏ᵢ ℤ/nᵢ`, a nonempty family of unit vectors using `eᵢ` at most `nᵢ - 1` times does not
sum to zero. -/
theorem sum_single_ne_zero_pi {J : Finset (Σ i, Fin (n i - 1))} (hJ : J.Nonempty) :
    ∑ j ∈ J, (Pi.single j.1 1 : ∀ i, ZMod (n i)) ≠ 0 := by
  classical
  intro hs
  obtain ⟨j₀, hj₀⟩ := hJ
  have h := congrFun hs j₀.1
  rw [Finset.sum_apply, Pi.zero_apply] at h
  have h' : ∑ j ∈ J, (Pi.single j.1 (1 : ZMod (n j.1)) : ∀ i, ZMod (n i)) j₀.1 =
      ∑ j ∈ J, if j₀.1 = j.1 then (1 : ZMod (n j₀.1)) else 0 := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · obtain ⟨i, k⟩ := j
      dsimp only at hj
      subst hj
      exact Pi.single_eq_same _ _
    · exact Pi.single_eq_of_ne hj _
  rw [h', sum_boole, ZMod.natCast_eq_zero_iff] at h
  have hpos : 0 < #(J.filter fun j => j₀.1 = j.1) := card_pos.2 ⟨j₀, mem_filter.2 ⟨hj₀, rfl⟩⟩
  have hle : #(J.filter fun j => j₀.1 = j.1) ≤ n j₀.1 - 1 := by
    calc #(J.filter fun j => j₀.1 = j.1)
        ≤ #((univ : Finset (Fin (n j₀.1 - 1))).map
            (Function.Embedding.sigmaMk (β := fun i => Fin (n i - 1)) j₀.1)) := by
          refine card_le_card fun x hx => ?_
          have hx := (mem_filter.1 hx).2
          obtain ⟨i, a⟩ := x
          dsimp only at hx
          subst hx
          exact mem_map_of_mem _ (mem_univ a)
      _ = n j₀.1 - 1 := by rw [card_map]; simp
  have := Nat.le_of_dvd hpos h
  omega

omit [DecidableEq ι] in
/-- **Lower bound.** `∏ᵢ ℤ/nᵢ` carries a zero-sum free sequence of length `∑ᵢ (nᵢ - 1)`. -/
theorem not_zeroSum_pi : ¬ZeroSum (∀ i, ZMod (n i)) (∑ i, (n i - 1)) := by
  classical
  intro h
  have hc : Fintype.card (Σ i, Fin (n i - 1)) = ∑ i, (n i - 1) := by simp
  let e : Fin (∑ i, (n i - 1)) ≃ Σ i, Fin (n i - 1) := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨J, hJ, hs⟩ := h fun k => Pi.single (e k).1 1
  refine sum_single_ne_zero_pi n (hJ.map (f := e.toEmbedding)) ?_
  rw [sum_map]
  exact hs

/-- **`D(∏ᵢ ℤ/nᵢ) ≥ 1 + ∑ᵢ (nᵢ - 1)`.** -/
theorem davenport_pi_ge [∀ i, NeZero (n i)] :
    ∑ i, (n i - 1) + 1 ≤ davenport (∀ i, ZMod (n i)) :=
  lt_davenport (not_zeroSum_pi n)

end Pi

end Davenport
