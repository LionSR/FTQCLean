/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.GridPaths
import FTQCLean.FT.NearestNeighbor.TwoLines.Tower

/-!
# The layout on the square lattice

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figures 15.2 and 15.3: a level of concatenation replaces every
qubit by a block of a fixed shape, which holds the ancillas and the qubits used for moving; the next
level treats all sites of the block alike, so that the layout repeats at every scale.

This is the layout `gridLayout` of a level of the tower of
`FTQCLean.FT.NearestNeighbor.Routed.Tower`:

* A qubit of the level `k` at the site `(X, Y)` becomes the `14 × 14` square with the corner
  `(14 X, 14 Y)`. The `49` qubits of its Steane block, data and ancillas, are at the sites of the
  square with two even coordinates (`npos`); the other sites are for routing.
* A `CNOT` of a segment joins qubits of one square or of two neighbouring squares; its path has at
  most `41` ancillas, which stay in the two squares (`div_mem_gridPath`).
* The segments of one step act on disjoint blocks of qubits in use, hence at distinct sites, and use
  disjoint squares, so they run at the same time in windows of `459` steps, as without geometry.

The noise is the class of block-local CP faults seeing the selected gate, every qubit with its own
environment, the ancillas of a path those of the moved qubit (see
`FTQCLean.FT.NearestNeighbor.Routed.Realize`); it contains the independent noise of Definitions 10.2
and 10.3.

## Main definitions

* `npos`, `ncor`, `gridLayout`: the layout of a level inside the squares of the level below.
* `ladderGrid`: two lines in the square lattice.

## Main statements

* `fits_gridLayout`, `hostsLines_gridLayout`: the layout keeps a circuit placed and contains two
  lines.
* `isSelfSimilar_gridLayout_fst`, `isSelfSimilar_gridLayout_snd`: the layout is self-similar
  (Figures 15.2 and 15.3), with `LevelLayout.IsSelfSimilar.site_tower_bounds` for `k` levels.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC LocalFrame LocalFrame.Layout Geometry

/-! ### The squares of a level -/

/-- **The positions of the compiled qubits** (Figure 15.2): the `49` qubits of the block of a qubit
at the site `(X, Y)` are at the positions `(7 X + i, 7 Y + j)`, `i, j < 7`, hence at the sites
`(14 X + 2 i, 14 Y + 2 j)`. -/
def npos {Q : Type} (site : Q → ℕ × ℕ) (x : Q × MQ) : ℕ × ℕ :=
  (7 * (site x.1).1 + mqIdx x.2 / 7, 7 * (site x.1).2 + mqIdx x.2 % 7)

/-- **The corner of the window of a compiled qubit**: the window of side `42` contains the square of
its block and the four neighbouring squares. -/
def ncor {Q : Type} (site : Q → ℕ × ℕ) (x : Q × MQ) : ℕ × ℕ :=
  (14 * ((site x.1).1 - 1), 14 * ((site x.1).2 - 1))

section Squares

variable {Q : Type}

/-- **A `CNOT` between two blocks of equal or neighbouring sites fits**: its path has at most `41`
sites, inside the window of side `42` of the target. -/
theorem fits_npos (site : Q → ℕ × ℕ) {a b : Q × MQ}
    (h : site a.1 = site b.1 ∨ GridAdj (site a.1) (site b.1)) :
    Fits (npos site) (ncor site) 42 41 a b := by
  have ha := mqIdx_lt a.2
  have hb := mqIdx_lt b.2
  have h' : (site a.1).1 = (site b.1).1 ∧ (site a.1).2 = (site b.1).2 ∨
      GridAdj (site a.1) (site b.1) := h.imp_left Prod.ext_iff.1
  unfold GridAdj at h'
  constructor
  · simp only [npos, ncor]; omega
  · simp only [npos, ncor]; omega
  · simp only [npos, ncor]; omega
  · simp only [npos, ncor]; omega
  · rw [length_gridPath]
    simp only [npos]
    omega

/-- **The path of a `CNOT` between two blocks stays in their squares**: the site of the level below
that contains a site of the path is the site of one of the two blocks. -/
theorem div_mem_gridPath (site : Q → ℕ × ℕ) {a b : Q × MQ}
    (h : site a.1 = site b.1 ∨ GridAdj (site a.1) (site b.1)) {p : ℕ × ℕ}
    (hp : p ∈ gridPath (npos site a) (npos site b)) :
    (p.1 / 14, p.2 / 14) = site a.1 ∨ (p.1 / 14, p.2 / 14) = site b.1 := by
  have ha := mqIdx_lt a.2
  have hb := mqIdx_lt b.2
  have h' : (site a.1).1 = (site b.1).1 ∧ (site a.1).2 = (site b.1).2 ∨
      GridAdj (site a.1) (site b.1) := h.imp_left Prod.ext_iff.1
  unfold GridAdj at h'
  have hm := mem_gridPath_bounds hp
  simp only [npos] at hm
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only
  omega

/-- The data qubits of a block are in its square, at distinct sites. -/
theorem npos_eq_iff (site : Q → ℕ × ℕ) {a b : Q × MQ} :
    npos site a = npos site b ↔ site a.1 = site b.1 ∧ a.2 = b.2 := by
  have ha := mqIdx_lt a.2
  have hb := mqIdx_lt b.2
  constructor
  · intro h
    simp only [npos, Prod.mk.injEq] at h
    exact ⟨Prod.ext (by omega) (by omega), mqIdx_injective (by omega)⟩
  · rintro ⟨h1, h2⟩
    simp only [npos, h1, h2]

end Squares

/-- **The layout of a level on the grid**: paths in windows of side `42`, with at most `41`
ancillas, all segments of a step at the same time. -/
def gridLayout : LevelLayout (ℕ × ℕ) 882 41 916 where
  window := 459
  start _ _ := 0
  routes s := gridRoutes (npos s) (ncor s) 882 42 41
  site s := gsite (npos s) (ncor s) 42
  start_add_le _ _ := by norm_num
  window_le := by norm_num
  lanes_le := by norm_num

/-- **The layout on the grid fits**: the paths stay in the squares of their blocks, and the squares
of blocks of distinct sites do not meet. -/
theorem fits_gridLayout : gridLayout.Fits GridAdj where
  symm := fun _ _ h => Geometry.GridAdj.symm h
  onSites _ := onSites_gridRoutes _ _ _ _
  isWalk s _ _ h := isWalk_gridRoutes (by norm_num) (fits_npos s h)
  data := by
    intro Q s a b h
    have h : ((2 * (npos s a).1, 2 * (npos s a).2) : ℕ × ℕ) =
        (2 * (npos s b).1, 2 * (npos s b).2) := h
    rw [Prod.mk.injEq] at h
    exact (npos_eq_iff s).1 (Prod.ext (by omega) (by omega))
  separated := by
    intro Q _ s k k' hk hk' hne u u' _ _ _ a a' x x' ha hx ha' hx' hm hm' h1 h2 hs
    have hs : gsite (npos s) (ncor s) 42 x = gsite (npos s) (ncor s) 42 x' := hs
    have hp := div_mem_gridPath s (hk _ ha _ hx) (gsite_of_mem_routePath hm h1)
    have hp' := div_mem_gridPath s (hk' _ ha' _ hx') (gsite_of_mem_routePath hm' h2)
    rw [hs] at hp
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact hne _ ha _ ha' (hp.symm.trans hp')
    · exact hne _ ha _ hx' (hp.symm.trans hp')
    · exact hne _ hx _ ha' (hp.symm.trans hp')
    · exact hne _ hx _ hx' (hp.symm.trans hp')

/-- An ancilla of a window of side `w` with at most `w ^ 2` ancillas is at a distance less than `w`
from the corner. -/
theorem winSite_lt {R w : ℕ} (hw : 2 * R ≤ w * w) (c : ℕ × ℕ) (l : Lane R) :
    c.1 ≤ (winSite w c l).1 ∧ (winSite w c l).1 < c.1 + w ∧
      c.2 ≤ (winSite w c l).2 ∧ (winSite w c l).2 < c.2 + w := by
  have hi : laneIdx l < w * w := by
    have := l.2.isLt
    unfold laneIdx
    split_ifs <;> omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · omega
    · exact h
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.div_lt_of_lt_mul hi) _,
    Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hw0) _⟩

/-- **One level of the layout on the square lattice**: the qubits that replace a qubit at the site
`(x, y)`, data and ancillas, are at sites `(x', y')` with `14 (x - 1) ≤ x' < 14 (x + 3)`, and
likewise for `y'`. -/
theorem site_gridLayout_bounds {Q : Type} (s : Q → ℕ × ℕ) (X : LQ (Q × MQ) 882) :
    (14 * (s X.1.1).1 ≤ (gridLayout.site s X).1 + 14 ∧
      (gridLayout.site s X).1 < 14 * (s X.1.1).1 + 42) ∧
    14 * (s X.1.1).2 ≤ (gridLayout.site s X).2 + 14 ∧
      (gridLayout.site s X).2 < 14 * (s X.1.1).2 + 42 := by
  rw [show gridLayout.site s X = gsite (npos s) (ncor s) 42 X from rfl]
  obtain ⟨⟨q, μ⟩, _ | l⟩ := X
  · have := mqIdx_lt μ
    rw [gsite_none]
    simp only [npos]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := winSite_lt (R := 882) (w := 42) (by norm_num) (ncor s (q, μ)) l
    rw [gsite_some]
    simp only [ncor] at h1 h2 h3 h4 ⊢
    omega

/-- **The layout on the square lattice is self-similar** in the first coordinate (Figures 15.2 and
15.3): the qubits that replace a qubit at `x` are at `x'` with `14 (x - 2) < x' - 1` and
`x' + 4 ≤ 14 (x + 4)`. -/
theorem isSelfSimilar_gridLayout_fst : gridLayout.IsSelfSimilar Prod.fst 14 2 4 := fun s X => by
  have := site_gridLayout_bounds s X
  omega

/-- **The layout on the square lattice is self-similar** in the second coordinate. -/
theorem isSelfSimilar_gridLayout_snd : gridLayout.IsSelfSimilar Prod.snd 14 2 4 := fun s X => by
  have := site_gridLayout_bounds s X
  omega

/-! ### Two lines in the square lattice -/

/-- **The lanes of two lines in the square lattice**: the bottom line in the row `0`, the top line
in the row `1`. -/
def ladderGrid (u : ℕ × Bool) : ℕ × ℕ :=
  (u.1, if u.2 then 1 else 0)

theorem ladderGrid_injective : Function.Injective ladderGrid := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  cases s <;> cases s' <;> simp_all [ladderGrid]

/-- **The square lattice contains two lines**: the constant of the level reduction is
`rC 41 916 = C(1363, 2) (288 (2 · 288 · 918 + 1)) ^ 2 = 21525830449131262897152`, so that the
threshold `1 / (2 rC 41 916)` is about `2.3 · 10⁻²³`. -/
theorem hostsLines_gridLayout : gridLayout.HostsLines GridAdj ladderGrid 37 where
  fits := fits_gridLayout
  inj := ladderGrid_injective
  adj _ _ h := h.gridAdj
  size_le := by norm_num [rF, rD]

end MemTower

end HilbertMB
