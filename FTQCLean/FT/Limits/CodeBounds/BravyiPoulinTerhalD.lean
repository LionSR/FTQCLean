/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes
import FTQCLean.FT.Transversal.Limits.BravyiKoenigD

/-!
# The Bravyi–Poulin–Terhal bound in `D` dimensions

**Theorem.** Let `S` be a range-`r` local stabilizer code on the grid `Fin D → Fin L` with
distance at least `d`. For every scale `s > 5 r` with `2 D r (2 s r)^(D - 1) < d`,

  `k ≤ D (D - 1) ((L / s + 1)(4 r + 1))² L^(D - 2)`.

With `s ≈ (d / r^D)^(1/(D-1))` this is the tradeoff `k d^(2/(D-1)) = O(n)` of Bravyi, Poulin and
Terhal. In one dimension it says that a local code with `d > 2 r` encodes no qubits
(`BravyiKoenig.GridD.numLogical_eq_zero_of_one_dim`). The file also proves the `D`-dimensional
Bravyi–Terhal distance bound `d ≤ r L^(D - 1)` for codes encoding at least one qubit
(`BravyiKoenig.GridD.le_of_distGE`).

## Proof

Cut the grid into cubes of side `s`. The cube interiors `region 0 0 r` and the thickened faces
`region 1 r (2 r)` are correctable (`BravyiKoenig.GridD.correctsErasure_region`), and every other
point is within `2 r` of two families of hyperplanes. By the erasure Singleton bound
(`BPT.numLogical_le_card_of_correctsErasure`), `k` is at most the number of such points, which
is counted coordinate pair by coordinate pair.

Source: S. Bravyi, D. Poulin and B. Terhal, *Tradeoffs for reliable quantum information storage
in 2D systems*, Phys. Rev. Lett. 104, 050503 (2010); the `D`-dimensional form is stated there
and in S. Bravyi, *Subsystem codes with spatially local generators*, Phys. Rev. A 83, 012320
(2011).
-/

open Finset LocalCode

namespace BravyiKoenig

namespace GridD

variable {D L : ℕ}

/-- The values within `t` of a multiple of `s` below `L`. -/
def nearVals (L s t : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => ∃ g ∈ Finset.range L, g % s = 0 ∧ ad x.val g ≤ t

theorem card_nearVals_le (s t : ℕ) :
    (nearVals L s t).card ≤ (L / s + 1) * (2 * t + 1) := by
  have hsub : nearVals L s t ⊆
      (Finset.range (L / s + 1)).biUnion fun m => ivl L (m * s - t) (m * s + t + 1) := by
    intro x hx
    simp only [nearVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx
    obtain ⟨g, hg, hgs, hxg⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨g / s, ?_, ?_⟩
    · have := Nat.div_le_div_right (c := s) hg.le
      rw [Finset.mem_range]
      omega
    · rw [mem_ivl, mul_div_eq_of_mod hgs]
      unfold ad at hxg
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ m ∈ Finset.range (L / s + 1), (ivl L (m * s - t) (m * s + t + 1)).card
      ≤ ∑ _m ∈ Finset.range (L / s + 1), (2 * t + 1) :=
        Finset.sum_le_sum fun m _ => (card_ivl_le _ _).trans (by omega)
    _ = (L / s + 1) * (2 * t + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- A box with two sides of widths at most `a` and `b` and the others of width at most `w`. -/
theorem card_piFinset_le_two (t : Fin D → Finset (Fin L)) {i j : Fin D} (hij : i ≠ j)
    {a b w : ℕ} (hi : (t i).card ≤ a) (hj : (t j).card ≤ b)
    (hk : ∀ k, k ≠ i → k ≠ j → (t k).card ≤ w) :
    (Fintype.piFinset t).card ≤ a * b * w ^ (D - 2) := by
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
  refine Nat.mul_le_mul (Nat.mul_le_mul hi hj) ?_
  calc ∏ k ∈ (Finset.univ.erase i).erase j, (t k).card
      ≤ ∏ _k ∈ (Finset.univ.erase i).erase j, w :=
        Finset.prod_le_prod fun k hk' => hk k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk'))
          (Finset.ne_of_mem_erase hk')
    _ = w ^ (D - 2) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      congr 1

/-- The points within `t` of at least two families of hyperplanes. -/
def doubleNear (L s t : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun p => 2 ≤ (nearSet L s t p).card

theorem card_doubleNear_le (s t : ℕ) :
    (doubleNear (D := D) L s t).card ≤
      D * (D - 1) * ((L / s + 1) * (2 * t + 1)) ^ 2 * L ^ (D - 2) := by
  set P : Fin D × Fin D → Finset (Fin D → Fin L) := fun ij =>
    Fintype.piFinset fun k => if k = ij.1 ∨ k = ij.2 then nearVals L s t else Finset.univ
  have hsub : doubleNear (D := D) L s t ⊆ (Finset.univ.offDiag).biUnion P := by
    intro p hp
    simp only [doubleNear, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hp
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _, hab⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro k
    split_ifs with hk
    · rcases hk with rfl | rfl
      · obtain ⟨g, hg, hgs, hpg⟩ := mem_nearSet.mp ha
        simp only [nearVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨g, hg, hgs, hpg⟩
      · obtain ⟨g, hg, hgs, hpg⟩ := mem_nearSet.mp hb
        simp only [nearVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨g, hg, hgs, hpg⟩
    · exact Finset.mem_univ _
  have hP : ∀ ij ∈ (Finset.univ : Finset (Fin D)).offDiag,
      (P ij).card ≤ ((L / s + 1) * (2 * t + 1)) * ((L / s + 1) * (2 * t + 1)) * L ^ (D - 2) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨-, -, hij⟩ := Finset.mem_offDiag.mp hij
    refine card_piFinset_le_two _ hij ?_ ?_ fun k hki hkj => ?_
    · simp only [true_or, ite_true]
      exact card_nearVals_le s t
    · simp only [or_true, ite_true]
      exact card_nearVals_le s t
    · simp only [hki, hkj, or_self, ite_false, Finset.card_univ, Fintype.card_fin, le_refl]
  calc (doubleNear (D := D) L s t).card ≤ ((Finset.univ : Finset (Fin D)).offDiag.biUnion P).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin D)).offDiag, (P ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin D)).offDiag,
          ((L / s + 1) * (2 * t + 1)) * ((L / s + 1) * (2 * t + 1)) * L ^ (D - 2) :=
        Finset.sum_le_sum hP
    _ = D * (D - 1) * ((L / s + 1) * (2 * t + 1)) ^ 2 * L ^ (D - 2) := by
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_sub_one, sq]
      ring

variable {S : StabCode (Fin D → Fin L)} {r d : ℕ}

/-- **The Bravyi–Poulin–Terhal bound in `D` dimensions.** For a range-`r` local stabilizer code
on `Fin D → Fin L` with distance at least `d`, and every scale `s > 5 r` with
`2 D r (2 s r)^(D - 1) < d`, the number of logical qubits is at most
`D (D - 1) ((L / s + 1)(4 r + 1))² L^(D - 2)`. -/
theorem numLogical_le (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r)
    (hd : S.DistGE d) {s : ℕ} (hs : 5 * r < s) (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) :
    S.numLogical ≤ D * (D - 1) * ((L / s + 1) * (4 * r + 1)) ^ 2 * L ^ (D - 2) := by
  have hsT : s ≤ 2 * s * r := by
    have := Nat.mul_le_mul_left (2 * s) hr
    omega
  have hA : S.CorrectsErasure (region L s 0 0 r) :=
    correctsErasure_region hr (by omega) (by omega) hD hloc hd hsd hsT
  have hB : S.CorrectsErasure (region L s 1 r (2 * r)) :=
    correctsErasure_region hr (by omega) (by omega) hD hloc hd hsd hsT
  have hcover : ∀ p : Fin D → Fin L, p ∈ region L s 0 0 r ∨ p ∈ region L s 1 r (2 * r) ∨
      p ∈ doubleNear L s (2 * r) := by
    intro p
    simp only [mem_region, doubleNear, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le]
    by_cases h0 : (nearSet L s r p).card ≤ 0
    · exact Or.inl h0
    · right
      by_cases h1 : (nearSet L s (2 * r) p).card ≤ 1
      · exact Or.inl ⟨by omega, h1⟩
      · exact Or.inr (by omega)
  refine (BPT.numLogical_le_card_of_correctsErasure hA hB hcover).trans ?_
  have := card_doubleNear_le (D := D) (L := L) s (2 * r)
  rwa [show 2 * (2 * r) + 1 = 4 * r + 1 by ring] at this

/-- **One-dimensional local codes encode nothing.** A range-`r` local stabilizer code on a line
with distance more than `2 r` has no logical qubits. -/
theorem numLogical_eq_zero_of_one_dim {S : StabCode (Fin 1 → Fin L)}
    (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r) (hd : S.DistGE d) (hrd : 2 * r < d) :
    S.numLogical = 0 := by
  have := numLogical_le (D := 1) le_rfl hloc hr hd (s := 5 * r + 1) (by omega) (by simpa using hrd)
  simpa using this

/-! ### The Bravyi–Terhal distance bound -/

/-- The slab `[a, a + r)` in the first coordinate. -/
def slab (hD : 1 ≤ D) (L a r : ℕ) : Finset (Fin D → Fin L) :=
  Fintype.piFinset fun i => if i = ⟨0, hD⟩ then ivl L a (a + r) else Finset.univ

theorem mem_slab {hD : 1 ≤ D} {a r : ℕ} {p : Fin D → Fin L} :
    p ∈ slab hD L a r ↔ a ≤ (p ⟨0, hD⟩).val ∧ (p ⟨0, hD⟩).val < a + r := by
  simp only [slab, Fintype.mem_piFinset]
  constructor
  · intro h
    simpa [mem_ivl] using h ⟨0, hD⟩
  · intro h i
    split_ifs with hi
    · subst hi
      exact mem_ivl.mpr h
    · exact Finset.mem_univ _

theorem card_slab_le (hD : 1 ≤ D) (a r : ℕ) : (slab hD L a r).card ≤ r * L ^ (D - 1) := by
  refine card_piFinset_le _ ⟨0, hD⟩ ?_ fun j hj => ?_
  · simp only [ite_true]
    exact (card_ivl_le _ _).trans (by omega)
  · simp only [hj, ite_false, Finset.card_univ, Fintype.card_fin, le_refl]

/-- The slabs `[(2 j + o) r, (2 j + o + 1) r)` for different `j` are separated. -/
theorem isSeparated_slab (hD : 1 ≤ D) (r o : ℕ) {j j' : ℕ} (hjj : j ≠ j') :
    IsSeparated gridDist r (slab hD L ((2 * j + o) * r) r) (slab hD L ((2 * j' + o) * r) r) := by
  intro p hp q hq
  rw [mem_slab] at hp hq
  refine le_gridDist_of_coord ⟨0, hD⟩ ?_
  unfold ad
  rcases Nat.lt_or_gt_of_ne hjj with h | h
  · have := Nat.mul_le_mul_right r (show 2 * j + o + 2 ≤ 2 * j' + o by omega)
    rw [add_mul] at this
    omega
  · have := Nat.mul_le_mul_right r (show 2 * j' + o + 2 ≤ 2 * j + o by omega)
    rw [add_mul] at this
    omega

/-- The even and the odd slabs cover the grid. -/
theorem mem_slab_cover (hD : 1 ≤ D) (hr : 1 ≤ r) (p : Fin D → Fin L) :
    p ∈ (Finset.range L).biUnion (fun j => slab hD L ((2 * j + 0) * r) r) ∨
      p ∈ (Finset.range L).biUnion (fun j => slab hD L ((2 * j + 1) * r) r) := by
  set x := (p ⟨0, hD⟩).val
  have e1 := Nat.lt_div_mul_add (a := x) (by omega : 0 < r)
  have e2 := Nat.div_mul_le_self x r
  have hxL : x / r < L := lt_of_le_of_lt (Nat.div_le_self _ _) (p ⟨0, hD⟩).isLt
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (x / r)
  · left
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), mem_slab.mpr ?_⟩
    rw [add_zero, ← hm]
    omega
  · right
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), mem_slab.mpr ?_⟩
    rw [← hm]
    omega

/-- **The Bravyi–Terhal bound in `D` dimensions.** A range-`r` local stabilizer code on
`Fin D → Fin L` encoding at least one qubit has distance at most `r L^(D - 1)`: otherwise the
slabs of thickness `r` would be correctable, hence so would the unions of the even and of the
odd slabs, which cover the grid. -/
theorem le_of_distGE (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r)
    (hd : S.DistGE d) (hk : 0 < S.numLogical) : d ≤ r * L ^ (D - 1) := by
  by_contra hlt
  push Not at hlt
  have hslab : ∀ a, S.CorrectsErasure (slab hD L a r) := fun a =>
    StabCode.correctsErasure_of_card_lt hd ((card_slab_le hD a r).trans_lt hlt)
  have hA := correctsErasure_biUnion_of_separated gridDist_self hloc hr (Finset.range L)
    (fun j => slab hD L ((2 * j + 0) * r) r) (fun _ _ => hslab _)
    (fun _ _ _ _ h => isSeparated_slab hD r 0 h)
  have hB := correctsErasure_biUnion_of_separated gridDist_self hloc hr (Finset.range L)
    (fun j => slab hD L ((2 * j + 1) * r) r) (fun _ _ => hslab _)
    (fun _ _ _ _ h => isSeparated_slab hD r 1 h)
  have := BPT.numLogical_eq_zero_of_correctsErasure_union hA hB (mem_slab_cover hD hr)
  omega

end GridD

end BravyiKoenig
