/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.TaggedBlocks
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Rank
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TripleBoxes
import FTQCLean.Binary.Tricolor.TriangleProducts
import FTQCLean.Binary.Tricolor.Tables

/-!
# Interpolating distance-three and distance-four constructions

Use a tri-colored matching for group identifiers and a complete
mapping for the positions inside each group. Three independently
paired factors certify commutation for any selection of eight-site
packets. The same two Pauli tags are shared by both levels.
-/

open Function F2.Tricolor Finset Symp.Checks Symp.Checks.Boxes

namespace StabCode

variable {n m s r b w : ℕ}

private theorem silent_packet {A B : Type*} [Fintype B]
    {x x' x'' : Fin m × Bool → Fin r → F2} (hx : F2.Triangles x x' x'')
    (label : Fin m × Bool → A) (addr : Fin m × Bool → B)
    (hi : Injective fun i => (label i, addr i))
    (hl : ∀ i j k, x i + x' j = x'' k → label i = label j ∧ label i = label k)
    (hw : w ≤ 2 ^ (s + 2)) (hn : n ≤ 2 * m * (4 * w)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + (s + 4) + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + n ≤ n * (Fintype.card B * (4 * w)) := by
  let d := n / 8
  have he : d * 8 = n := Nat.div_mul_cancel hd
  have hu : d ≤ m * w := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 8)
    rw [he]
    convert hn using 1
    ring
  let e : Fin n ≃ Fin d × Cube := Fintype.equivOfCardEq (by norm_num [Cube, he])
  let u : Fin d ↪ Fin m × Fin w :=
    Classical.choice (Embedding.nonempty_of_card_le (by simpa using hu))
  let v : Fin w ↪ Fin (2 ^ (s + 1)) × Fin (2 ^ (0 + 1)) :=
    Classical.choice (Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      convert hw using 1
      ring))
  let p := u.trans ((Embedding.refl _).prodMap v)
  obtain ⟨y, y', y'', hy⟩ := F2.Triangles.paired_bits s
  obtain ⟨z, z', z'', hz⟩ := F2.Triangles.paired_bits 0
  have hh : F2.Triangles (word x y z p ∘ e) (word x' y' z' p ∘ e) (word x'' y'' z'' p ∘ e) :=
    ((hx.prod (hy.prod hz)).restrict (point_injective p)).restrict e.injective
  obtain ⟨S, hs, ht, hb⟩ := tagged_groups hh (fun i => label (point p (e i)).1)
    (fun i => (addr (point p (e i)).1, (u (e i).1).2, (e i).2.2)) (by
      intro i j h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃, h₄⟩ := Prod.mk.inj (hi (Prod.ext h₁ (Prod.mk.inj h₂).1))
      exact e.injective (Prod.ext (u.injective (Prod.ext h₃ (Prod.mk.inj (Prod.mk.inj h₂).2).1))
        (Prod.ext h₄ (Prod.mk.inj (Prod.mk.inj h₂).2).2)))
    (fun i j k h => hl _ _ _ (funext fun t => congrFun h (.inl t))) (Boxes.commute _ _ _ _ _ _ p e)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hs hb
  refine ⟨S, by omega, ht, ?_⟩
  convert hb using 1
  ring

/-- Balance the load to within four sites per group. Unused
addresses do not count against the vulnerable-pair budget. -/
theorem silent_balanced (h : Size (2 * m) r) (hw : w ≤ 2 ^ (s + 2))
    (hn : n ≤ 2 * m * (4 * w)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + (s + 4) + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + n ≤ n * (4 * w) := by
  obtain ⟨x, y, z, hx⟩ := h.paired
  simpa only [Fintype.card_unit, one_mul] using silent_packet hx.triangles id (fun _ => ())
    (fun _ _ he => (Prod.mk.inj he).1) (fun i j k => (hx i j k).mp) hw hn hd

/-- Up to a full binary address space per group. Odd numbers
of local bits are allowed. -/
theorem silent_grid_bits (h : Size (2 * m) r) (hn : n ≤ 2 * m * 2 ^ (s + 4)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + (s + 4) + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + n ≤ n * 2 ^ (s + 4) := by
  rw [show 2 ^ (s + 4) = 4 * 2 ^ (s + 2) by ring] at hn ⊢
  exact silent_balanced h le_rfl hn hd

/-- Even local length specialization. -/
theorem silent_grid (h : Size (2 * m) r) (hn : n ≤ 2 * m * 4 ^ (s + 2)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + 2 * (s + 2) + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + n ≤ n * 4 ^ (s + 2) := by
  rw [show 4 ^ (s + 2) = 2 ^ (2 * s + 4) by
    rw [show 2 * s + 4 = 2 * (s + 2) by omega, pow_mul, show 2 ^ 2 = 4 by decide]] at hn ⊢
  rw [show 2 * (s + 2) = 2 * s + 4 by omega]
  exact silent_grid_bits h hn hd

/-- No constraint on silent doubles. A single group packs
every multiple of eight up to `2^t` into `t+2` checks for `t ≥ 6`. -/
theorem dense_grid (hn : n ≤ 2 ^ (s + 6)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ s + 6 + 2 ∧ S.DistGE 3 := by
  obtain ⟨x, y, z, hx⟩ := F2.Triangles.paired_bits 0
  obtain ⟨S, hs, ht, _⟩ := silent_packet (s := s) hx (fun _ => ()) id
    (fun _ _ he => (Prod.mk.inj he).2) (fun _ _ _ _ => ⟨rfl, rfl⟩) le_rfl (by
      convert hn using 1
      ring) hd
  exact ⟨S, by omega, ht⟩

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
