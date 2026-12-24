/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GridCP.Layout
import FTQCLean.FT.RoutedCP.Placed

/-!
# The self-similar tower on a square grid

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figures 15.2 and 15.3: a level of concatenation replaces every
qubit by a block of a fixed shape, which holds the ancillas and the qubits used for moving; the next
level treats all sites of the block alike, so that the layout repeats at every scale.

This is the tower of `FTQCLean.FT.RoutedCP.Tower` for the layout `gridLayout`:

* A qubit of the level `k` at the site `(X, Y)` becomes the `14 × 14` square with the corner
  `(14 X, 14 Y)`. The `49` qubits of its Steane block, data and ancillas, are at the sites of the
  square with two even coordinates (`npos`); the other sites are for routing.
* A `CNOT` of a segment joins qubits of one square or of two neighbouring squares; its path has at
  most `41` ancillas, which stay in the two squares (`div_mem_gridPath`).
* The segments of one step act on disjoint blocks of qubits in use, hence at distinct sites, and use
  disjoint squares, so they run at the same time in windows of `459` steps, as without geometry.

The self-similar form of the layout is `GSpec.exists_square_of_live`: a qubit in use on the next
level is in the square of side `14` of the site of a qubit in use on the level, so that the level
`k + j` over a site of the level `k` uses a square of side `14 ^ j`.

**Scope restriction (class of noise):** block-local CP faults seeing the selected gate, every
qubit with its own environment, the ancillas of a path those of the moved qubit (see
`FTQCLean.FT.RoutedCP.Realize`).

## Main definitions

* `GSpec`, `GSpec.Placed`: scheduled circuits on the grid, and placed ones.
* `npos`, `ncor`, `gridLayout`: the layout of a level inside the squares of the level below.
* `GSpec.next`, `gbase`, `gtower`: one level, the level `0`, the tower.
* `gD`, `gF`, `gC`, `gInj`: waits, size factor, constant of the level reduction, factor of the rate
  of an injection.

## Main statements

* `placed_gbase`, `GSpec.placed_next`: the level `0` is placed on the grid, and one level keeps a
  circuit placed.
* `GSpec.exists_square_of_live`: the qubits in use of the next level stay in the squares of the
  qubits in use of the level.
* `GSpec.profileReduces_next`: the level reduction of one level.
* `exists_advNoise_gtower`: noise of rate `p` on the level `l` is noise on the level `0` with the
  rate `(gC p) ^ (2 ^ l) / gC` at the ordinary locations and `gInj p` at the injections.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC LocalFrame LocalFrame.Layout Geometry

/-! ### The squares of a level -/

/-- **A scheduled circuit on the square grid**: a scheduled circuit with a site for every
qubit. -/
abbrev GSpec (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) : Type _ :=
  SiteSpec (ℕ × ℕ) Q Out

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

/-- The square of a data qubit is that of its block. -/
theorem div_npos (site : Q → ℕ × ℕ) (a : Q × MQ) :
    (2 * (npos site a).1 / 14, 2 * (npos site a).2 / 14) = site a.1 := by
  have ha := mqIdx_lt a.2
  simp only [npos]
  exact Prod.ext (by simp only; omega) (by simp only; omega)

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
  symm := gridAdj_symm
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

/-! ### The levels -/

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **One level of the tower on the square grid**: the Steane compilation, its `CNOT`s routed on
the grid, filled with wait locations. -/
noncomputable abbrev GSpec.next (T : GSpec Q Out) : GSpec (LQ (Q × MQ) 882) Out :=
  gridLayout.next T

/-- The paths of the level `0`: on the square of side `2 s`, all of it the window of every
qubit. -/
def baseRoutes {Q : Type} (pos : Q → ℕ × ℕ) (s : ℕ) : Routes Q (2 * s * s) (4 * s) :=
  gridRoutes pos (fun _ => (0, 0)) (2 * s * s) (2 * s) (4 * s)

/-- **The level `0`**: the circuit `A`, its qubits at the positions `pos` in a square of side `s`,
its `CNOT`s routed on the square of side `2 s`, one location at a time, filled with wait
locations. -/
noncomputable abbrev gbase {n : ℕ} (A : QSpec Q n Out) (pos : Q → ℕ × ℕ) (s : ℕ) :
    GSpec (LQ Q (2 * s * s)) Out :=
  A.routed (baseRoutes pos s) (fun j => j.val) (gsite pos (fun _ => (0, 0)) (2 * s))

/-- The side of a square that holds the qubits `Q`: `√|Q| + 1`. -/
noncomputable def sideQ (Q : Type) [Fintype Q] : ℕ :=
  Nat.sqrt (Fintype.card Q) + 1

/-- **Positions of the qubits `Q`**: an enumeration of them, read row by row in the square of side
`sideQ Q`. -/
noncomputable def posQ (Q : Type) [Fintype Q] (q : Q) : ℕ × ℕ :=
  ((Fintype.equivFin Q q).val / sideQ Q, (Fintype.equivFin Q q).val % sideQ Q)

omit [DecidableEq Q] in
/-- The square holds the qubits. -/
theorem card_lt_sideQ : Fintype.card Q < sideQ Q * sideQ Q :=
  Nat.lt_succ_sqrt _

omit [DecidableEq Q] in
/-- The positions are in the square. -/
theorem posQ_lt (q : Q) : (posQ Q q).1 < sideQ Q ∧ (posQ Q q).2 < sideQ Q :=
  ⟨Nat.div_lt_of_lt_mul ((Fintype.equivFin Q q).isLt.trans card_lt_sideQ),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

omit [DecidableEq Q] in
/-- Distinct qubits are at distinct positions. -/
theorem posQ_injective : Function.Injective (posQ Q) := by
  intro q q' h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  refine (Fintype.equivFin Q).injective (Fin.ext ?_)
  rw [← Nat.div_add_mod (Fintype.equivFin Q q).val (sideQ Q), h1, h2, Nat.div_add_mod]

omit [DecidableEq Q] in
/-- The square of the side is at most `2 U` for at most `U - 2` qubits. -/
theorem sideQ_mul_le {U : ℕ} (hU : Fintype.card Q + 2 ≤ U) : sideQ Q * sideQ Q ≤ 2 * U := by
  have h := Nat.sqrt_le (Fintype.card Q)
  unfold sideQ
  set w := Nat.sqrt (Fintype.card Q)
  have : 2 * w ≤ w * w + 1 := by nlinarith [Nat.le_or_le w 1, sq_nonneg ((w : ℤ) - 1)]
  nlinarith

/-- The qubits of the level `k` of the tower on the square grid. -/
abbrev gtowerQ (Q : Type) : ℕ → Type := rtowerQ 882 Q

/-- **The tower on the square grid**: the scheduled circuit with sites after `k` levels. -/
noncomputable abbrev gtower (T : GSpec Q Out) (k : ℕ) : GSpec (gtowerQ Q k) Out :=
  gridLayout.tower T k

/-- **A scheduled circuit placed on the square grid** (Section 15.2.2): every `CNOT` acts on
neighbours, and two distinct qubits in use at the same step are at distinct sites. -/
def GSpec.Placed (T : GSpec Q Out) : Prop :=
  SiteSpec.Placed T GridAdj

/-- **The level `0` is placed on the grid**: the qubits of `A` at distinct positions of a square of
side `s`, one location of `A` at a time. -/
theorem placed_gbase {n : ℕ} (A : QSpec Q n Out) {pos : Q → ℕ × ℕ} (hpos : Function.Injective pos)
    {s : ℕ} (hs : ∀ q, (pos q).1 < s ∧ (pos q).2 < s) : (gbase A pos s).Placed :=
  QSpec.placed_routed gridAdj_symm (onSites_gridRoutes _ _ _ _)
    (fun _ a b _ => isWalk_gridRoutes (le_of_eq (by ring)) (by
      have ha := hs a
      have hb := hs b
      constructor
      · exact Nat.zero_le _
      · simp only; omega
      · exact Nat.zero_le _
      · simp only; omega
      · rw [length_gridPath]; omega))
    (fun q q' _ hne _ _ h => hne (by
      rw [gsite_none, gsite_none, Prod.mk.injEq] at h
      exact hpos (Prod.ext (by omega) (by omega))))
    fun _ _ _ _ _ _ hne h => absurd (Fin.ext h) hne

/-- **One level keeps the circuit placed on the grid.** -/
theorem GSpec.placed_next {T : GSpec Q Out} (hS : T.spec.IsSched T.time) (hP : T.Placed) :
    T.next.Placed :=
  LevelLayout.placed_next fits_gridLayout hS hP

/-- **The qubits in use of the next level stay in the squares of the qubits in use of the level**
(the self-similar layout of Figures 15.2 and 15.3): a qubit of the next level in use after its
prefix is in the `14 × 14` square of the site of a qubit of the level in use at the corresponding
step; if it is an ancilla, this qubit is one of a location run at this step. -/
theorem GSpec.exists_square_of_live {T : GSpec Q Out} (_ : T.spec.IsSched T.time) (hP : T.Placed)
    {X : LQ (Q × MQ) 882} {t : ℕ} (hX : T.next.spec.Live T.next.time X t)
    (ht : (lanePrefix (Q × MQ) 882).length ≤ t) :
    ∃ q, T.spec.Live T.time q ((t - (lanePrefix (Q × MQ) 882).length) / 288 / 459) ∧
      ((T.next.site X).1 / 14, (T.next.site X).2 / 14) = T.site q := by
  replace hX := QSpec.live_of_live_routed hX
  obtain ⟨⟨q, μ⟩, _ | l⟩ := X
  · obtain ⟨-, hl⟩ := QSpec.live_of_live_rconv hX
    exact ⟨q, QSpec.live_of_live_pctime (fun _ => gridLayout.start_add_le _ _) hl,
      div_npos T.site (q, μ)⟩
  · rcases QSpec.lane_of_live_rconv (by simp) hX with ⟨s, hs, -⟩ | ⟨j, a, hj, hm, -, hjt⟩
    · have : s.val < (lanePrefix (Q × MQ) 882).length := s.isLt
      omega
    obtain ⟨⟨J, s⟩, rfl⟩ := T.spec.locEq.surjective j
    obtain ⟨ha, hb⟩ := QSpec.fst_mem_blk_of_compile_cx hj
    have hs : s.val < 459 := s.isLt.trans_le (QK.len_le _)
    have hτ : (t - (lanePrefix (Q × MQ) 882).length) / 288 / 459 = T.time J := by
      change (t - (lanePrefix (Q × MQ) 882).length) / 288 = _ at hjt
      rw [hjt, LevelLayout.segTime, QSpec.pctime_locEq]
      change (459 * T.time J + 0 + s.val) / 459 = T.time J
      omega
    rw [hτ]
    rcases div_mem_gridPath T.site (hP.near gridAdj_symm ha hb)
      (gsite_of_mem_routePath hm (by simp)) with h | h
    · exact ⟨a.1, QSpec.live_of_mem_blk ha, h⟩
    · exact ⟨q, QSpec.live_of_mem_blk hb, h⟩

/-! ### The level reduction -/

/-- **The number of locations a location of the routed circuit of a level stands for**, its waits
and itself: `2 · 288 · 918 + 1`. -/
def gD : ℕ := rD 41 916

/-- **The factor of the size per level**: `132192 gD + 86485`. -/
def gF : ℕ := rF 882 41 916

/-- **The constant of the level reduction on the grid**: the number of pairs of locations of the
largest extended rectangle, times the square of the largest number of locations (waits, routed gate
and itself) a location stands for, `(1363).choose 2 * (288 * gD) ^ 2`. -/
def gC : ℕ := rC 41 916

/-- **The factor of the rate of an injection on the grid**: `2 (20 · 288 · gD + 1) + 1`. -/
def gInj : ℕ := rInj 41 916

/-- The constant `gC = C(1363, 2) (288 gD) ^ 2 = 21525830449131262897152`. -/
theorem gC_eq : (gC : ℝ) = 21525830449131262897152 := by
  unfold gC rC rD
  rw [Nat.choose_two_right]
  norm_num

/-- The factor of the size per level, `gF = 69899118133`. -/
theorem gF_eq : gF = 69899118133 := rfl

/-- The factor of the rate of an injection on the grid, `gInj = 6091418883`. -/
theorem gInj_eq : gInj = 6091418883 := rfl

variable [Fintype Out] [DecidableEq Out]

/-- **One level on the grid maps the two rates by `fragStep`** (Theorem 14.6 on the grid): noise
with the rates `r` on the next level is noise on the level with the rate `gC (r false) ^ 2` at the
ordinary locations and `r true + 20 · 288 · gD r false + gC (r false) ^ 2` at the injections. -/
theorem GSpec.profileReduces_next [Nonempty Q] (T : GSpec Q Out)
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (T.next.spec.circuit.noisyViewAny T.next.spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) T.next.spec.injKind T.spec.injKind r
      (fragStep (gC : ℝ) (20 * (288 * gD)) 1 r) := by
  have h := gridLayout.profileReduces_next hS hF I hr
  rwa [show (20 * ((7 * 41 + 1) * rD 41 916 : ℕ) : ℝ) = 20 * (288 * gD) by
    unfold gD; push_cast; ring] at h

/-- **Theorem 10.4 on the grid, level reduction.** If the level `0` is a valid schedule without idle
steps and `gC p ≤ 1 / 2`, noise of rate `p` on the level `l`, wait locations and routed gates
included, is noise on the level `0` with the rate `(gC p) ^ (2 ^ l) / gC` at the ordinary locations
and `gInj p` at the injections. -/
theorem exists_advNoise_gtower [Nonempty Q] (T : GSpec Q Out) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (gC : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((gtower T l).spec.circuit.noisyViewAny (gtower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then (gInj : ℝ) * p
        else 1 / (gC : ℝ) * ((gC : ℝ) * p) ^ 2 ^ l :=
  gridLayout.exists_advNoise_tower hS hF hp0 hp l ν hν

end MemTower

end HilbertMB
