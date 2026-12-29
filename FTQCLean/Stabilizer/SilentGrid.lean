/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TaggedBlocks
import FTQCLean.Stabilizer.SilentRank
import FTQCLean.Stabilizer.TripleBoxes
import FTQCLean.Binary.TriangleProducts
import FTQCLean.Binary.TricolorTables

/-!
# Interpolating distance-three and distance-four constructions

Use a tri-colored matching for group identifiers and a complete
mapping for the positions inside each group. Three independently
paired factors certify commutation for any selection of eight-site
packets. The same two Pauli tags are shared by both levels.
-/

open Function F2.Tricolor Finset Symp.Checks Symp.Checks.Boxes

namespace StabCode

variable {n m s r b : ℕ}

/-- `2m` groups of at most `4^(s+2)` sites. Only the group
identifier requires a tri-colored matching. -/
theorem silent_grid (h : Size (2 * m) r) (hn : n ≤ 2 * m * 4 ^ (s + 2)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + 2 * (s + 2) + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + n ≤ n * 4 ^ (s + 2) := by
  let d := n / 8
  have he : d * 8 = n := Nat.div_mul_cancel hd
  have hl : d ≤ m * (2 * 4 ^ s * (2 * 4 ^ 0)) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 8)
    rw [he]
    convert hn using 1
    ring
  let e : Fin n ≃ Fin d × Cube := Fintype.equivOfCardEq (by norm_num [Cube, he])
  let p : Fin d ↪ Fin m × Fin (2 * 4 ^ s) × Fin (2 * 4 ^ 0) :=
    Classical.choice (Embedding.nonempty_of_card_le (by simpa using hl))
  obtain ⟨x, x', x'', hx⟩ := h.paired
  obtain ⟨y, y', y'', hy⟩ := F2.Triangles.paired s
  obtain ⟨z, z', z'', hz⟩ := F2.Triangles.paired 0
  have hh : F2.Triangles (word x y z p ∘ e) (word x' y' z' p ∘ e) (word x'' y'' z'' p ∘ e) :=
    ((hx.triangles.prod (hy.prod hz)).restrict (point_injective p)).restrict e.injective
  have hi := (point_injective p).comp e.injective
  obtain ⟨S, hs, ht, hb⟩ := tagged_groups hh (fun i => (point p (e i)).1)
    (fun i => (point p (e i)).2) hi (fun i j k he =>
      (hx _ _ _).mp (funext fun t => congrFun he (.inl t))) (Boxes.commute _ _ _ _ _ _ p e)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hs hb
  refine ⟨S, by omega, ht, ?_⟩
  convert hb using 1
  ring

/-- Any required length, with at most seven fixed sites added. -/
theorem silentRank_grid (h : Size (2 * m) r) (hn : n ≤ 2 * m * 4 ^ (s + 2))
    (hb : n * 4 ^ (s + 2) ≤ 2 * b + n) :
    silentRank n b ≤ r + 2 * (s + 2) + 2 + n % 8 := by
  let j := n - n % 8
  have hj : j ≤ n := Nat.sub_le _ _
  obtain ⟨S, hs, ht, hw⟩ := silent_grid h (hj.trans hn)
    (by rw [show j = 8 * (n / 8) by unfold j; omega]; exact dvd_mul_right _ _)
  have hh : #S.silentPairs ≤ b := by
    have hp : 1 ≤ 4 ^ (s + 2) := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have := (silentRank_pad (b := b) hj).trans (Nat.add_le_add_right
    ((silentRank_le ht hh).trans hs) _)
  unfold j at this
  omega

/-- A kernel-checkable family with `16^m` groups.
Each additional pair of local bits quadruples group capacity. -/
theorem silentRank_sixteen (hm : 0 < m) (hn : n ≤ 16 ^ m * 4 ^ (s + 2))
    (hb : n * 4 ^ (s + 2) ≤ 2 * b + n) :
    silentRank n b ≤ 6 * m + 2 * (s + 2) + 2 + n % 8 := by
  have hh : 2 ∣ 16 ^ m := dvd_pow (by decide) hm.ne'
  obtain ⟨a, ha⟩ := hh
  have ht := sixteen.power m
  rw [ha] at ht hn
  exact silentRank_grid ht hn hb

end StabCode
