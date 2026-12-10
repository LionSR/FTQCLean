/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceCodes
import FTQCLean.FT.BravyiKoenigCircuit

/-!
# The Bravyi–König theorem for two-dimensional local stabilizer codes

Let `S` be a stabilizer code on the `L × L` grid whose generators fit in `r × r` boxes
(`BPT.IsLocal2D L r S`) and whose distance is at least `d`. Every logical gate implemented by a
unitary that spreads operators by at most `ρ` in the `ℓ^∞` distance of the grid (for instance a
circuit of depth `D` of gates of diameter at most `r'`, with `ρ = D r'`) acts on the code as a
logical Clifford gate, as soon as `8 (5 r + 10 ρ + 1) r² < d`.

## Proof

The grid is cut by the lines `x ≡ 0` and `y ≡ 0 (mod s)` into tiles of side
`s = 5 r + 10 ρ + 1`, and covered by three regions:

* `A`, the points at distance more than `a = r` from the lines (the tile interiors);
* `B`, the points at distance at most `a' = a + 3ρ` from the lines and more than `b = a' + r`
  from the corners (the edges);
* `C`, the points at distance at most `c = b + 2ρ` from the corners.

Each region is a union of pieces that are `r`-separated and fit in squares of side at most
`s`; squares of side `2 T r` with `8 T r² < d` are correctable (`BPT.correctsErasure_square`), and
separated unions of correctable regions are correctable
(`BPT.correctsErasure_biUnion_of_separated`), so `A`, `B` and `C` are correctable. By the
triangle inequality, `ball ρ Aᶜ ∩ ball ρ (ball ρ Bᶜ) ⊆ C` (`BravyiKoenig.Grid.key_subset`),
and the two-dimensional
Bravyi–König argument (`BravyiKoenig.logicalLevel_two_of_correctsErasure`) applies.

## Main results

* `BravyiKoenig.Grid.logicalLevel_two_of_isLocal2D`: the theorem for locality-preserving
  logical unitaries.
* `BravyiKoenig.Grid.logicalLevel_two_of_circuit_isLocal2D`: the theorem for constant-depth
  circuits of local gates.
* `BravyiKoenig.Grid.rotatedSurfaceCode_logicalLevel_two`: for the rotated surface code of
  distance `2 m + 1`, every logical gate implemented by a circuit spreading operators by at most
  `ρ` is a logical Clifford gate once `352 + 320 ρ < 2 m + 1`;
  `BravyiKoenig.Grid.xzzxSurfaceCode_logicalLevel_two`: the same for the XZZX surface code.

Source: S. Bravyi and R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609; S. Bravyi, D. Poulin
and B. Terhal, Phys. Rev. Lett. 104, 050503 (2010), for the correctability of squares.
-/

open Matrix

namespace BravyiKoenig

namespace Grid

open BPT

variable {L : ℕ}

/-- The distance `|a - b|` of natural numbers. -/
def ad (a b : ℕ) : ℕ := a - b + (b - a)

theorem ad_triangle (a b c : ℕ) : ad a c ≤ ad a b + ad b c := by unfold ad; omega

theorem ad_comm (a b : ℕ) : ad a b = ad b a := by unfold ad; omega

/-- The `ℓ^∞` distance of the grid. -/
def gdist (p q : Fin L × Fin L) : ℕ := max (ad p.1.val q.1.val) (ad p.2.val q.2.val)

theorem isDist_gdist : IsDist (gdist (L := L)) where
  refl _ := by simp only [gdist, ad, Nat.sub_self, add_zero, max_self]
  symm _ _ := by simp only [gdist, ad_comm]
  triangle p q k := by
    simp only [gdist]
    have := ad_triangle p.1.val q.1.val k.1.val
    have := ad_triangle p.2.val q.2.val k.2.val
    omega

/-- The grid lines: the sites with a coordinate divisible by `s`. -/
def lines (L s : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p => p.1.val % s = 0 ∨ p.2.val % s = 0

/-- The corners: the sites with both coordinates divisible by `s`. -/
def corners (L s : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p => p.1.val % s = 0 ∧ p.2.val % s = 0

/-- The tile interiors. -/
def regA (L s a : ℕ) : Finset (Fin L × Fin L) := Finset.univ \ ball gdist a (lines L s)

/-- The edges. -/
def regB (L s a' b : ℕ) : Finset (Fin L × Fin L) :=
  ball gdist a' (lines L s) \ ball gdist b (corners L s)

/-- The corner neighbourhoods. -/
def regC (L s c : ℕ) : Finset (Fin L × Fin L) := ball gdist c (corners L s)

theorem ball_le {r r' : ℕ} (h : r ≤ r') (T : Finset (Fin L × Fin L)) :
    ball gdist r T ⊆ ball gdist r' T := fun _ hp => by
  obtain ⟨q, hq, hpq⟩ := mem_ball.mp hp
  exact mem_ball.mpr ⟨q, hq, hpq.trans h⟩

/-- **The covering inclusion**, by the triangle inequality alone. -/
theorem key_subset {s a a' b c ρ : ℕ} (ha' : a + 3 * ρ ≤ a') (hc : b + 2 * ρ ≤ c) :
    ball gdist ρ (Finset.univ \ regA L s a) ∩
        ball gdist ρ (ball gdist ρ (Finset.univ \ regB L s a' b)) ⊆ regC L s c := by
  intro p hp
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
  rw [regA, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h1
  have h1' := ball_ball isDist_gdist _ _ _ h1
  have h2' := ball_ball isDist_gdist _ _ _ h2
  obtain ⟨g, hg, hpg⟩ := mem_ball.mp h1'
  obtain ⟨q, hq, hpq⟩ := mem_ball.mp h2'
  rw [regB, Finset.mem_sdiff, Finset.mem_sdiff] at hq
  by_cases hqb : q ∈ ball gdist b (corners L s)
  · obtain ⟨k, hk, hqk⟩ := mem_ball.mp hqb
    refine mem_ball.mpr ⟨k, hk, ?_⟩
    have := isDist_gdist.triangle p q k
    omega
  · exfalso
    refine hq.2 ⟨mem_ball.mpr ⟨g, hg, ?_⟩, hqb⟩
    have := isDist_gdist.triangle q p g
    have := isDist_gdist.symm q p
    omega

/-! ### Reading off the coordinates -/

theorem mem_lines {s : ℕ} {p : Fin L × Fin L} :
    p ∈ lines L s ↔ p.1.val % s = 0 ∨ p.2.val % s = 0 := by simp [lines]

theorem mem_corners {s : ℕ} {p : Fin L × Fin L} :
    p ∈ corners L s ↔ p.1.val % s = 0 ∧ p.2.val % s = 0 := by simp [corners]

/-- A point outside `ball a lines` is more than `a` away from every vertical line. -/
theorem lt_ad_fst {s a : ℕ} {p : Fin L × Fin L} (hp : p ∉ ball gdist a (lines L s)) {x : ℕ}
    (hx : x < L) (hxs : x % s = 0) : a < ad p.1.val x := by
  by_contra h
  apply hp
  refine mem_ball.mpr ⟨(⟨x, hx⟩, p.2), mem_lines.mpr (Or.inl hxs), ?_⟩
  simp only [gdist, ad] at h ⊢
  omega

theorem lt_ad_snd {s a : ℕ} {p : Fin L × Fin L} (hp : p ∉ ball gdist a (lines L s)) {y : ℕ}
    (hy : y < L) (hys : y % s = 0) : a < ad p.2.val y := by
  by_contra h
  apply hp
  refine mem_ball.mpr ⟨(p.1, ⟨y, hy⟩), mem_lines.mpr (Or.inr hys), ?_⟩
  simp only [gdist, ad] at h ⊢
  omega

/-- A point outside `ball b corners` is more than `b` away from every corner. -/
theorem lt_max_ad {s b : ℕ} {p : Fin L × Fin L} (hp : p ∉ ball gdist b (corners L s)) {x y : ℕ}
    (hx : x < L) (hy : y < L) (hxs : x % s = 0) (hys : y % s = 0) :
    b < max (ad p.1.val x) (ad p.2.val y) := by
  by_contra h
  apply hp
  exact mem_ball.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_corners.mpr ⟨hxs, hys⟩, by
    simp only [gdist]
    omega⟩

/-- Two distinct multiples of `s` are at least `s` apart. -/
theorem sep_of_mod {s x x' : ℕ} (hx : x % s = 0) (hx' : x' % s = 0) (hne : x ≠ x') :
    x + s ≤ x' ∨ x' + s ≤ x := by
  have e1 := Nat.div_add_mod x s
  have e2 := Nat.div_add_mod x' s
  rw [hx, add_zero] at e1
  rw [hx', add_zero] at e2
  rcases Nat.lt_or_gt_of_ne (fun h : x / s = x' / s => hne (by rw [← e1, ← e2, h])) with h | h
  · left
    have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · right
    have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

/-- The tile of `x` starts at the multiple `(x / s) s` and the next one at `(x / s + 1) s`. -/
theorem tile_bounds (s x : ℕ) (hs : 0 < s) :
    (x / s) * s ≤ x ∧ x < (x / s) * s + s ∧ ((x / s) * s) % s = 0 :=
  ⟨Nat.div_mul_le_self x s, Nat.lt_div_mul_add hs, Nat.mul_mod_left _ _⟩

/-- If the tile index of `x` is less than that of `x'`, the start of the next tile lies between
them. -/
theorem tile_lt {s x x' : ℕ} (hs : 0 < s) (h : x / s < x' / s) :
    x < (x / s + 1) * s ∧ (x / s + 1) * s ≤ x' ∧ ((x / s + 1) * s) % s = 0 := by
  refine ⟨?_, ?_, Nat.mul_mod_left _ _⟩
  · have := Nat.lt_div_mul_add (a := x) hs
    rw [add_mul, one_mul]
    exact this
  · have h1 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
    exact h1.trans (Nat.div_mul_le_self x' s)

/-! ### Subsets and boxes -/

theorem correctsErasure_of_subset {S : StabCode (Fin L × Fin L)} {U V : Finset (Fin L × Fin L)}
    (hUV : U ⊆ V) (hV : S.CorrectsErasure V) : S.CorrectsErasure U := by
  rw [StabCode.correctsErasure_iff] at hV ⊢
  exact fun P hP hPU => hV P hP (hPU.trans hUV)

theorem mem_box' {x₀ x₁ y₀ y₁ : ℕ} {p : Fin L × Fin L} :
    p ∈ box L x₀ x₁ y₀ y₁ ↔ x₀ ≤ p.1.val ∧ p.1.val < x₁ ∧ y₀ ≤ p.2.val ∧ p.2.val < y₁ := by
  simp [box]

variable {S : StabCode (Fin L × Fin L)} {r d T : ℕ}

/-- A region inside a box `[x₀, x₀ + w) × [y₀, y₀ + w)` with `w ≤ 2 T r` is correctable. -/
theorem correctsErasure_of_subset_box (hloc : IsLocal2D L r S) (hd : S.DistGE d)
    (hTr : 8 * T * r ^ 2 < d) {U : Finset (Fin L × Fin L)} (x₀ y₀ w : ℕ) (hw : w ≤ 2 * T * r)
    (hU : ∀ p ∈ U, x₀ ≤ p.1.val ∧ p.1.val < x₀ + w ∧ y₀ ≤ p.2.val ∧ p.2.val < y₀ + w) :
    S.CorrectsErasure U := by
  refine correctsErasure_of_subset (fun p hp => ?_) (correctsErasure_square hloc hd hTr x₀ y₀)
  have := hU p hp
  rw [mem_box']
  omega

/-! ### The pieces -/

/-- The square of half-side `c` around a corner `g`. -/
def cornerPiece (L c : ℕ) (g : Fin L × Fin L) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p => ad p.1.val g.1.val ≤ c ∧ ad p.2.val g.2.val ≤ c

theorem mem_cornerPiece {c : ℕ} {g p : Fin L × Fin L} :
    p ∈ cornerPiece L c g ↔ ad p.1.val g.1.val ≤ c ∧ ad p.2.val g.2.val ≤ c := by
  simp [cornerPiece]

/-- The part of the edge region along the vertical line `x`, in the `l`-th row of tiles. -/
def vPiece (L s a' b x l : ℕ) : Finset (Fin L × Fin L) :=
  (regB L s a' b).filter fun p => ad p.1.val x ≤ a' ∧ p.2.val / s = l ∧ x % s = 0 ∧ x < L

/-- The part of the edge region along the horizontal line `y`, in the `k`-th column of tiles. -/
def hPiece (L s a' b y k : ℕ) : Finset (Fin L × Fin L) :=
  (regB L s a' b).filter fun p => ad p.2.val y ≤ a' ∧ p.1.val / s = k ∧ y % s = 0 ∧ y < L

theorem mem_vPiece {s a' b x l : ℕ} {p : Fin L × Fin L} :
    p ∈ vPiece L s a' b x l ↔
      p ∈ regB L s a' b ∧ ad p.1.val x ≤ a' ∧ p.2.val / s = l ∧ x % s = 0 ∧ x < L :=
  Finset.mem_filter

theorem mem_hPiece {s a' b y k : ℕ} {p : Fin L × Fin L} :
    p ∈ hPiece L s a' b y k ↔
      p ∈ regB L s a' b ∧ ad p.2.val y ≤ a' ∧ p.1.val / s = k ∧ y % s = 0 ∧ y < L :=
  Finset.mem_filter

/-- The pieces of the edge region, indexed by the direction, the line and the tile. -/
def bPiece (L s a' b : ℕ) : Bool × ℕ × ℕ → Finset (Fin L × Fin L)
  | (true, x, l) => vPiece L s a' b x l
  | (false, y, k) => hPiece L s a' b y k

theorem isSeparated_symm {r : ℕ} {U V : Finset (Fin L × Fin L)} (h : IsSeparated r U V) :
    IsSeparated r V U := fun p hp q hq => by
  have := h q hq p hp
  omega

/-- A point far from the corners and near the vertical line `x` is far from the corners of
that line. -/
theorem far_snd {s a' b : ℕ} {p : Fin L × Fin L} (hp : p ∉ ball gdist b (corners L s))
    {x y : ℕ} (hx : x < L) (hy : y < L) (hxs : x % s = 0) (hys : y % s = 0)
    (hpx : ad p.1.val x ≤ a') (hab : a' ≤ b) : b < ad p.2.val y := by
  rcases lt_max_iff.mp (lt_max_ad hp hx hy hxs hys) with h | h
  · omega
  · exact h

theorem far_fst {s a' b : ℕ} {p : Fin L × Fin L} (hp : p ∉ ball gdist b (corners L s))
    {x y : ℕ} (hx : x < L) (hy : y < L) (hxs : x % s = 0) (hys : y % s = 0)
    (hpy : ad p.2.val y ≤ a') (hab : a' ≤ b) : b < ad p.1.val x := by
  rcases lt_max_iff.mp (lt_max_ad hp hx hy hxs hys) with h | h
  · exact h
  · omega

section Sep

variable {r s a' b : ℕ} (hs : 0 < s) (hab : a' + r ≤ b) (hsa : 2 * a' + r < s)
include hs hab hsa

theorem isSeparated_vPiece {x l x' l' : ℕ} (hne : (x, l) ≠ (x', l')) :
    IsSeparated r (vPiece L s a' b x l) (vPiece L s a' b x' l') := by
  intro p hp q hq
  obtain ⟨hpB, hpx, hpl, hxs, hx⟩ := mem_vPiece.mp hp
  obtain ⟨hqB, hqx, hql, hxs', hx'⟩ := mem_vPiece.mp hq
  rw [regB, Finset.mem_sdiff] at hpB hqB
  by_cases h1 : x = x'
  · subst h1
    have hl : p.2.val / s ≠ q.2.val / s := fun h => hne (by rw [← hpl, ← hql, h])
    rcases Nat.lt_or_gt_of_ne hl with h | h
    · obtain ⟨e1, e2, e3⟩ := tile_lt hs h
      have m1 := far_snd hpB.2 hx (lt_of_le_of_lt e2 q.2.isLt) hxs e3 hpx (by omega)
      have m2 := far_snd hqB.2 hx (lt_of_le_of_lt e2 q.2.isLt) hxs e3 hqx (by omega)
      unfold ad at m1 m2
      omega
    · obtain ⟨e1, e2, e3⟩ := tile_lt hs h
      have m1 := far_snd hpB.2 hx (lt_of_le_of_lt e2 p.2.isLt) hxs e3 hpx (by omega)
      have m2 := far_snd hqB.2 hx (lt_of_le_of_lt e2 p.2.isLt) hxs e3 hqx (by omega)
      unfold ad at m1 m2
      omega
  · have := sep_of_mod hxs hxs' h1
    unfold ad at hpx hqx
    omega

theorem isSeparated_hPiece {y k y' k' : ℕ} (hne : (y, k) ≠ (y', k')) :
    IsSeparated r (hPiece L s a' b y k) (hPiece L s a' b y' k') := by
  intro p hp q hq
  obtain ⟨hpB, hpy, hpk, hys, hy⟩ := mem_hPiece.mp hp
  obtain ⟨hqB, hqy, hqk, hys', hy'⟩ := mem_hPiece.mp hq
  rw [regB, Finset.mem_sdiff] at hpB hqB
  by_cases h1 : y = y'
  · subst h1
    have hk : p.1.val / s ≠ q.1.val / s := fun h => hne (by rw [← hpk, ← hqk, h])
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · obtain ⟨e1, e2, e3⟩ := tile_lt hs h
      have m1 := far_fst hpB.2 (lt_of_le_of_lt e2 q.1.isLt) hy e3 hys hpy (by omega)
      have m2 := far_fst hqB.2 (lt_of_le_of_lt e2 q.1.isLt) hy e3 hys hqy (by omega)
      unfold ad at m1 m2
      omega
    · obtain ⟨e1, e2, e3⟩ := tile_lt hs h
      have m1 := far_fst hpB.2 (lt_of_le_of_lt e2 p.1.isLt) hy e3 hys hpy (by omega)
      have m2 := far_fst hqB.2 (lt_of_le_of_lt e2 p.1.isLt) hy e3 hys hqy (by omega)
      unfold ad at m1 m2
      omega
  · have := sep_of_mod hys hys' h1
    unfold ad at hpy hqy
    omega

omit hs hsa in
theorem isSeparated_vPiece_hPiece {x l y k : ℕ} :
    IsSeparated r (vPiece L s a' b x l) (hPiece L s a' b y k) := by
  intro p hp q hq
  obtain ⟨hpB, hpx, -, hxs, hx⟩ := mem_vPiece.mp hp
  obtain ⟨-, hqy, -, hys, hy⟩ := mem_hPiece.mp hq
  rw [regB, Finset.mem_sdiff] at hpB
  have m := far_snd hpB.2 hx hy hxs hys hpx (by omega)
  unfold ad at m hqy
  omega

end Sep

/-! ### The three regions are correctable -/

section Regions

variable (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d) (hTr : 8 * T * r ^ 2 < d)
include hloc hr hd hTr

/-- **The corner neighbourhoods are correctable.** -/
theorem correctsErasure_regC {s c : ℕ} (hsc : 2 * c + r < s) (hcT : 2 * c + 1 ≤ 2 * T * r) :
    S.CorrectsErasure (regC L s c) := by
  have hsub : regC L s c ⊆ (corners L s).biUnion (cornerPiece L c) := by
    intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_ball.mp hp
    refine Finset.mem_biUnion.mpr ⟨g, hg, mem_cornerPiece.mpr ?_⟩
    simp only [gdist, max_le_iff] at hpg
    exact hpg
  refine correctsErasure_of_subset hsub
    (correctsErasure_biUnion_of_separated hloc hr _ _ (fun g _ => ?_) ?_)
  · refine correctsErasure_of_subset_box hloc hd hTr (g.1.val - c) (g.2.val - c) (2 * c + 1)
      hcT fun p hp => ?_
    have := mem_cornerPiece.mp hp
    unfold ad at this
    omega
  · intro g hg g' hg' hne p hp q hq
    have hp' := mem_cornerPiece.mp hp
    have hq' := mem_cornerPiece.mp hq
    unfold ad at hp' hq'
    rw [mem_corners] at hg hg'
    by_cases h1 : g.1.val = g'.1.val
    · have h2 : g.2.val ≠ g'.2.val := fun h2 => hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have := sep_of_mod hg.2 hg'.2 h2
      omega
    · have := sep_of_mod hg.1 hg'.1 h1
      omega

/-- **The tile interiors are correctable.** -/
theorem correctsErasure_regA {s a : ℕ} (hs : 0 < s) (har : r ≤ 2 * a) (hsT : s ≤ 2 * T * r) :
    S.CorrectsErasure (regA L s a) := by
  set I := (regA L s a).image fun p => (p.1.val / s, p.2.val / s)
  set F : ℕ × ℕ → Finset (Fin L × Fin L) := fun t =>
    (regA L s a).filter fun p => p.1.val / s = t.1 ∧ p.2.val / s = t.2
  have hsub : regA L s a ⊆ I.biUnion F := fun p hp =>
    Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hp, by simp [F, hp]⟩
  refine correctsErasure_of_subset hsub
    (correctsErasure_biUnion_of_separated hloc hr _ F (fun t _ => ?_) ?_)
  · refine correctsErasure_of_subset_box hloc hd hTr (t.1 * s) (t.2 * s) s hsT fun p hp => ?_
    simp only [F, Finset.mem_filter] at hp
    obtain ⟨-, h1, h2⟩ := hp
    have b1 := tile_bounds s p.1.val hs
    have b2 := tile_bounds s p.2.val hs
    rw [h1] at b1
    rw [h2] at b2
    omega
  · intro t _ t' _ hne p hp q hq
    simp only [F, Finset.mem_filter, regA, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
    obtain ⟨hpA, hp1, hp2⟩ := hp
    obtain ⟨hqA, hq1, hq2⟩ := hq
    -- the gap between points of two different tiles
    have gap : ∀ (u v : Fin L × Fin L), u ∉ ball gdist a (lines L s) →
        v ∉ ball gdist a (lines L s) →
        (u.1.val / s < v.1.val / s → u.1.val + r ≤ v.1.val) ∧
          (u.2.val / s < v.2.val / s → u.2.val + r ≤ v.2.val) := by
      intro u v hu hv
      constructor
      · intro h
        obtain ⟨e1, e2, e3⟩ := tile_lt hs h
        obtain ⟨f1, -, f3⟩ := tile_bounds s v.1.val hs
        have g1 := lt_ad_fst hu (lt_of_le_of_lt e2 v.1.isLt) e3
        have g2 := lt_ad_fst hv (lt_of_le_of_lt f1 v.1.isLt) f3
        have : (u.1.val / s + 1) * s ≤ (v.1.val / s) * s :=
          Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
        simp only [ad] at g1 g2
        omega
      · intro h
        obtain ⟨e1, e2, e3⟩ := tile_lt hs h
        obtain ⟨f1, -, f3⟩ := tile_bounds s v.2.val hs
        have g1 := lt_ad_snd hu (lt_of_le_of_lt e2 v.2.isLt) e3
        have g2 := lt_ad_snd hv (lt_of_le_of_lt f1 v.2.isLt) f3
        have : (u.2.val / s + 1) * s ≤ (v.2.val / s) * s :=
          Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
        simp only [ad] at g1 g2
        omega
    have hne' : p.1.val / s ≠ q.1.val / s ∨ p.2.val / s ≠ q.2.val / s := by
      by_contra h
      push Not at h
      exact hne (Prod.ext (hp1.symm.trans (h.1.trans hq1)) (hp2.symm.trans (h.2.trans hq2)))
    rcases hne' with h | h
    · rcases Nat.lt_or_gt_of_ne h with h | h
      · exact Or.inr (Or.inl ((gap p q hpA hqA).1 h))
      · exact Or.inl ((gap q p hqA hpA).1 h)
    · rcases Nat.lt_or_gt_of_ne h with h | h
      · exact Or.inr (Or.inr (Or.inr ((gap p q hpA hqA).2 h)))
      · exact Or.inr (Or.inr (Or.inl ((gap q p hqA hpA).2 h)))

/-- **The edge region is correctable.** -/
theorem correctsErasure_regB {s a' b : ℕ} (hs : 0 < s) (hab : a' + r ≤ b)
    (hsa : 2 * a' + r < s) (hsT : s ≤ 2 * T * r) : S.CorrectsErasure (regB L s a' b) := by
  set I : Finset (Bool × ℕ × ℕ) := Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L)
  have hsub : regB L s a' b ⊆ I.biUnion (bPiece L s a' b) := by
    intro p hp
    have hp' := hp
    rw [regB, Finset.mem_sdiff] at hp'
    obtain ⟨g, hg, hpg⟩ := mem_ball.mp hp'.1
    simp only [gdist, max_le_iff] at hpg
    have d1 : p.1.val / s < L := lt_of_le_of_lt (Nat.div_le_self _ _) p.1.isLt
    have d2 : p.2.val / s < L := lt_of_le_of_lt (Nat.div_le_self _ _) p.2.isLt
    rcases mem_lines.mp hg with h | h
    · refine Finset.mem_biUnion.mpr ⟨(true, g.1.val, p.2.val / s), ?_, ?_⟩
      · simp [I, d2]
      · exact mem_vPiece.mpr ⟨hp, hpg.1, rfl, h, g.1.isLt⟩
    · refine Finset.mem_biUnion.mpr ⟨(false, g.2.val, p.1.val / s), ?_, ?_⟩
      · simp [I, d1]
      · exact mem_hPiece.mpr ⟨hp, hpg.2, rfl, h, g.2.isLt⟩
  refine correctsErasure_of_subset hsub
    (correctsErasure_biUnion_of_separated hloc hr _ _ (fun i _ => ?_) ?_)
  · obtain ⟨_ | _, x, l⟩ := i
    · refine correctsErasure_of_subset_box hloc hd hTr (l * s) (x - a') s hsT fun p hp => ?_
      obtain ⟨-, hpx, hpl, -, -⟩ := mem_hPiece.mp hp
      have b1 := tile_bounds s p.1.val hs
      rw [hpl] at b1
      unfold ad at hpx
      omega
    · refine correctsErasure_of_subset_box hloc hd hTr (x - a') (l * s) s hsT fun p hp => ?_
      obtain ⟨-, hpx, hpl, -, -⟩ := mem_vPiece.mp hp
      have b2 := tile_bounds s p.2.val hs
      rw [hpl] at b2
      unfold ad at hpx
      omega
  · rintro ⟨_ | _, x, l⟩ - ⟨_ | _, x', l'⟩ - hne
    · exact isSeparated_hPiece hs hab hsa fun h => hne (by rw [h])
    · exact isSeparated_symm (isSeparated_vPiece_hPiece hab)
    · exact isSeparated_vPiece_hPiece hab
    · exact isSeparated_vPiece hs hab hsa fun h => hne (by rw [h])

end Regions

/-! ### The theorem -/

/-- **Bravyi–König in two dimensions.** On a two-dimensional range-`r` local stabilizer code of
distance at least `d`, every logical unitary that spreads operators by at most `ρ` in the
`ℓ^∞` distance acts as a logical Clifford gate (level two of the Clifford hierarchy), provided
`8 (5 r + 10 ρ + 1) r² < d`. -/
theorem logicalLevel_two_of_isLocal2D (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d)
    {ρ : ℕ} (hdρ : 8 * (5 * r + 10 * ρ + 1) * r ^ 2 < d) {U : Op (Fin L × Fin L)}
    (hUl : IsLogical S.codeSpace U) (hU : IsLocal U (ball gdist ρ)) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 U := by
  have hsT : 5 * r + 10 * ρ + 1 ≤ 2 * (5 * r + 10 * ρ + 1) * r := by
    have := Nat.mul_le_mul_left (2 * (5 * r + 10 * ρ + 1)) hr
    omega
  refine logicalLevel_two_of_correctsErasure hUl hU (ball_monotone ρ)
    (regA L (5 * r + 10 * ρ + 1) r) (regB L (5 * r + 10 * ρ + 1) (r + 3 * ρ) (2 * r + 3 * ρ))
    (correctsErasure_regA hloc hr hd hdρ (by omega) (by omega) hsT)
    (correctsErasure_regB hloc hr hd hdρ (by omega) (by omega) (by omega) hsT)
    (correctsErasure_of_subset (key_subset (c := 2 * r + 5 * ρ) (by omega) (by omega))
      (correctsErasure_regC hloc hr hd hdρ (by omega) (by omega)))

/-- **Bravyi–König for constant-depth circuits in two dimensions.** A logical gate implemented
by a circuit of `D` layers of gates of diameter at most `r'` on a two-dimensional range-`r`
local stabilizer code of distance more than `8 (5 r + 10 D r' + 1) r²` is a logical Clifford
gate. -/
theorem logicalLevel_two_of_circuit_isLocal2D (hloc : IsLocal2D L r S) (hr : 1 ≤ r)
    (hd : S.DistGE d) {r' : ℕ} {Ls : List (List (Gate (Fin L × Fin L)))}
    (hLs : ∀ l ∈ Ls, IsLayer l ∧ HasDiam gdist r' l)
    (hdρ : 8 * (5 * r + 10 * (Ls.length * r') + 1) * r ^ 2 < d)
    (hUl : IsLogical S.codeSpace (circuitMat Ls)) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 (circuitMat Ls) :=
  logicalLevel_two_of_isLocal2D hloc hr hd hdρ hUl (isLocal_circuitMat isDist_gdist hLs)

/-- **Rotated surface code.** On the rotated surface code of distance `2 m + 1`, every logical
gate implemented by a unitary spreading operators by at most `ρ` is a logical Clifford gate as
soon as `352 + 320 ρ < 2 m + 1`. -/
theorem rotatedSurfaceCode_logicalLevel_two (m ρ : ℕ) (hm : 352 + 320 * ρ < 2 * m + 1)
    {U : Op (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hUl : IsLogical (rotatedSurfaceCode m).toStabCode.codeSpace U)
    (hU : IsLocal U (ball gdist ρ)) :
    LogicalLevel (rotatedSurfaceCode m).toStabCode.codeSpace
      (logicalPaulis (rotatedSurfaceCode m).toStabCode) 2 U := by
  refine logicalLevel_two_of_isLocal2D (d := 2 * m + 1)
    (rotatedSurfaceCode_isLocal2D m) (by norm_num)
    (StabCode.le_distance_iff.1 (rotatedSurfaceCode_distance m).ge) ?_ hUl hU
  have : 8 * (5 * 2 + 10 * ρ + 1) * 2 ^ 2 = 352 + 320 * ρ := by ring
  omega

/-- **XZZX surface code.** The same statement for the XZZX surface code of distance
`2 m + 1`. -/
theorem xzzxSurfaceCode_logicalLevel_two (m ρ : ℕ) (hm : 352 + 320 * ρ < 2 * m + 1)
    {U : Op (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hUl : IsLogical (xzzxSurfaceCode m).codeSpace U) (hU : IsLocal U (ball gdist ρ)) :
    LogicalLevel (xzzxSurfaceCode m).codeSpace (logicalPaulis (xzzxSurfaceCode m)) 2 U := by
  refine logicalLevel_two_of_isLocal2D (d := 2 * m + 1)
    (xzzxSurfaceCode_isLocal2D m) (by norm_num)
    (StabCode.le_distance_iff.1 (xzzxSurfaceCode_distance m).ge) ?_ hUl hU
  have : 8 * (5 * 2 + 10 * ρ + 1) * 2 ^ 2 = 352 + 320 * ρ := by ring
  omega

end Grid

end BravyiKoenig
