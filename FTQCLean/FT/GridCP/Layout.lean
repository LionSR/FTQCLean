/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.LocalArchitecture
import FTQCLean.FT.RoutedCP.Route

/-!
# Paths on the square grid

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figure 15.2: on a square grid the data qubits and the ancillas used
to move them alternate, and a qubit travels to its partner along the sites between the data.

* A data qubit at the position `(x, y)` is at the site `(2 x, 2 y)`; every other site is for
  routing.
* A `CNOT` from the position `a` to the position `b` moves `b` along
  `LocalFrame.Layout.gridPath`: one step to the odd row next to it, along this row, then along the
  odd column next to `a`.
* The `2 R` ancillas of a qubit are placed on the sites of a window of side `w` with a corner chosen
  per qubit (`winSite`), and a path is read as a list of ancillas (`winLane`); the paths of the grid
  are `gridRoutes`.

## Main definitions

* `winSite`, `winLane`: the site of an ancilla and the ancilla of a site.
* `gridRoutes`: the paths of the grid for given positions and windows.
* `gsite`: the sites of all qubits of the routed circuit.

## Main statements

* `gsite_of_mem_routePath`, `onSites_gridRoutes`: the ancillas of a path are at distinct sites of
  `LocalFrame.Layout.gridPath`, never at a data site.
* `isWalk_gridRoutes`: the path of a `CNOT` that fits into the window is a walk between neighbouring
  sites.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC LocalFrame LocalFrame.Layout Geometry

/-! ### Windows of ancillas -/

/-- The number of an ancilla, `0, …, 2 R - 1`. -/
def laneIdx {R : ℕ} (l : Lane R) : ℕ := 2 * l.2.val + if l.1 then 1 else 0

theorem laneIdx_injective {R : ℕ} : Function.Injective (laneIdx (R := R)) := by
  rintro ⟨d, i⟩ ⟨d', i'⟩ h
  cases d <;> cases d' <;> simp only [laneIdx, Bool.false_eq_true, ↓reduceIte] at h
  · rw [show i = i' from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show i = i' from Fin.ext (by omega)]

/-- **The site of an ancilla**: the ancillas fill the window of side `w` with the corner `c` row by
row. -/
def winSite {R : ℕ} (w : ℕ) (c : ℕ × ℕ) (l : Lane R) : ℕ × ℕ :=
  (c.1 + laneIdx l / w, c.2 + laneIdx l % w)

/-- Distinct ancillas of a window are at distinct sites. -/
theorem winSite_injective {R : ℕ} (w : ℕ) (c : ℕ × ℕ) :
    Function.Injective (winSite (R := R) w c) := by
  intro l l' h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  refine laneIdx_injective ?_
  rw [← Nat.div_add_mod (laneIdx l) w, ← Nat.div_add_mod (laneIdx l') w,
    Nat.add_left_cancel h1, Nat.add_left_cancel h2]

/-- **The ancilla at a site**, if the site is in the window. -/
def winLane (R w : ℕ) (c p : ℕ × ℕ) : Option (Lane R) :=
  if h : (c.1 ≤ p.1 ∧ c.2 ≤ p.2 ∧ p.2 < c.2 + w) ∧
      ((p.1 - c.1) * w + (p.2 - c.2)) / 2 < R then
    some (decide (((p.1 - c.1) * w + (p.2 - c.2)) % 2 = 1), ⟨_, h.2⟩)
  else none

/-- The ancilla at a site is at this site. -/
theorem winSite_of_winLane {R w : ℕ} {c p : ℕ × ℕ} {l : Lane R} (h : winLane R w c p = some l) :
    winSite w c l = p := by
  unfold winLane at h
  split_ifs at h with hp
  have ⟨⟨h1, h2, h3⟩, hR⟩ := hp
  obtain rfl := Option.some_injective _ h
  have hi : laneIdx (R := R) (decide (((p.1 - c.1) * w + (p.2 - c.2)) % 2 = 1),
      ⟨((p.1 - c.1) * w + (p.2 - c.2)) / 2, hR⟩) =
      (p.2 - c.2) + (p.1 - c.1) * w := by
    simp only [laneIdx, decide_eq_true_eq]
    split_ifs <;> omega
  unfold winSite
  rw [hi, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- Every site of a window with at most `2 R` sites has an ancilla. -/
theorem exists_winLane {R w : ℕ} {c p : ℕ × ℕ} (hR : w * w ≤ 2 * R) (h1 : c.1 ≤ p.1)
    (h1' : p.1 < c.1 + w) (h2 : c.2 ≤ p.2) (h2' : p.2 < c.2 + w) :
    ∃ l, winLane R w c p = some l := by
  have h3 : (p.1 - c.1) * w + (p.2 - c.2) < w * w := by
    have := Nat.mul_le_mul_right w (show p.1 - c.1 + 1 ≤ w by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  exact ⟨_, dite_eq_left ⟨⟨h1, h2, h2'⟩, by omega⟩⟩

/-! ### The paths of the grid -/

/-- **The paths of the square grid** (Figure 15.2): for qubits at the positions `pos`, the ancillas
of the qubit `b` in the window of side `w` with the corner `cor b`, on the sites of
`LocalFrame.Layout.gridPath`; at most `K` of them. -/
def gridRoutes {Q : Type} (pos cor : Q → ℕ × ℕ) (R w K : ℕ) : Routes Q R K where
  path a b := ((gridPath (pos a) (pos b)).filterMap (winLane R w (cor b))).take K
  nodup a b := by
    refine (List.Nodup.filterMap ?_ (nodup_gridPath _ _)).sublist (List.take_sublist _ _)
    intro p p' l hp hp'
    exact (winSite_of_winLane hp).symm.trans (winSite_of_winLane hp')
  length_le a b := List.length_take_le _ _

/-- **The sites of the qubits of the routed circuit**: `(q, none)` at twice its position, an
ancilla in the window of its owner. -/
def gsite {Q : Type} {R : ℕ} (pos cor : Q → ℕ × ℕ) (w : ℕ) (x : LQ Q R) : ℕ × ℕ :=
  x.2.elim (2 * (pos x.1).1, 2 * (pos x.1).2) (winSite w (cor x.1))

variable {Q : Type} {R : ℕ}

theorem gsite_none (pos cor : Q → ℕ × ℕ) (w : ℕ) (q : Q) :
    gsite (R := R) pos cor w (q, none) = (2 * (pos q).1, 2 * (pos q).2) :=
  rfl

theorem gsite_some (pos cor : Q → ℕ × ℕ) (w : ℕ) (q : Q) (l : Lane R) :
    gsite pos cor w (q, some l) = winSite w (cor q) l :=
  rfl

/-- **An ancilla of a path is at a site of the path.** -/
theorem gsite_of_mem_routePath {pos cor : Q → ℕ × ℕ} {w K : ℕ} {a b : Q} {x : LQ Q R}
    (hx : x ∈ routePath (gridRoutes pos cor R w K) a b) (hx2 : x.2 ≠ none) :
    gsite pos cor w x ∈ gridPath (pos a) (pos b) := by
  simp only [routePath, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨l, hl, rfl⟩
  · exact absurd rfl hx2
  obtain ⟨p, hp, hpl⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hl)
  rw [gsite_some, winSite_of_winLane hpl]
  exact hp

/-- **The paths are on distinct sites away from the data**, for any positions of the data. -/
theorem onSites_gridRoutes (pos cor : Q → ℕ × ℕ) (w K : ℕ) :
    (gridRoutes pos cor R w K).OnSites (gsite pos cor w) where
  ne_data := by
    intro a x hx hx2 q h
    have := (mem_gridPath_bounds (gsite_of_mem_routePath hx hx2)).2.2.2.2
    rw [h, gsite_none] at this
    simp only at this
    omega
  inj := by
    rintro a ⟨q, _ | l⟩ ⟨q', _ | l'⟩ - hx' h h' he
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h'
    · obtain rfl : q' = q := fst_of_mem_routePath hx'
      rw [gsite_some, gsite_some] at he
      rw [winSite_injective w _ he]

/-- **The path of a `CNOT` fits**: the window of the target contains the rectangle of the path, and
the path has at most `K` sites. -/
structure Fits (pos cor : Q → ℕ × ℕ) (w K : ℕ) (a b : Q) : Prop where
  /-- The window starts before the path. -/
  le₁ : (cor b).1 ≤ min (2 * (pos b).1) (2 * (pos a).1 + 1)
  /-- The window ends after the path. -/
  lt₁ : max (2 * (pos b).1) (2 * (pos a).1 + 1) < (cor b).1 + w
  /-- The window starts below the path. -/
  le₂ : (cor b).2 ≤ min (2 * (pos a).2) (2 * (pos b).2 + 1)
  /-- The window ends above the path. -/
  lt₂ : max (2 * (pos a).2) (2 * (pos b).2 + 1) < (cor b).2 + w
  /-- The path is short. -/
  length_le : (gridPath (pos a) (pos b)).length ≤ K

/-- **The sites of a path that fits are those of `LocalFrame.Layout.gridPath`**, in this order. -/
theorem map_winSite_path {pos cor : Q → ℕ × ℕ} {w K : ℕ} (hR : w * w ≤ 2 * R) {a b : Q}
    (h : Fits pos cor w K a b) :
    ((gridRoutes pos cor R w K).path a b).map (winSite w (cor b)) = gridPath (pos a) (pos b) := by
  have key : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, ∃ i, winLane R w (cor b) p = some i) →
      (l.filterMap (winLane R w (cor b))).map (winSite w (cor b)) = l ∧
        (l.filterMap (winLane R w (cor b))).length = l.length := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons p l ih =>
      intro hl
      obtain ⟨i, hi⟩ := hl p List.mem_cons_self
      obtain ⟨h1, h2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [List.filterMap_cons_some hi, List.map_cons, h1, winSite_of_winLane hi, List.length_cons,
        h2, List.length_cons]
      exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := key (gridPath (pos a) (pos b)) fun p hp => by
    obtain ⟨p1, p2, p3, p4, -⟩ := mem_gridPath_bounds hp
    exact exists_winLane hR (h.le₁.trans p1) (p2.trans_lt h.lt₁) (h.le₂.trans p3)
      (p4.trans_lt h.lt₂)
  change (List.take K _).map _ = _
  rw [List.take_of_length_le (h2.trans_le h.length_le), h1]

theorem gridAdj_symm (u v : ℕ × ℕ) (h : GridAdj u v) : GridAdj v u := by
  unfold GridAdj at h ⊢
  omega

/-- **The path of a `CNOT` that fits is a walk between neighbouring sites** ending next to the
control. -/
theorem isWalk_gridRoutes {pos cor : Q → ℕ × ℕ} {w K : ℕ} (hR : w * w ≤ 2 * R) {a b : Q}
    (h : Fits pos cor w K a b) :
    (gridRoutes pos cor R w K).IsWalk (gsite pos cor w) GridAdj a b := by
  have hmap : (((gridRoutes pos cor R w K).path a b).map fun l => ((b, some l) : LQ Q R)).map
      (gsite pos cor w) = gridPath (pos a) (pos b) := by
    rw [List.map_map]
    exact map_winSite_path hR h
  constructor
  · intro e he
    refine (walk_gridPath (pos a) (pos b)).rel_of_mem
      (x := (gsite pos cor w e.1, gsite pos cor w e.2)) ?_
    rw [walkSwaps_eq_zip, ← hmap, ← gsite_none (R := R) pos cor w b, ← List.map_cons,
      List.zip_map]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  · have hl : gsite pos cor w ((routePath (gridRoutes pos cor R w K) a b).getLast?.getD (b, none)) =
        (2 * (pos a).1 + 1, 2 * (pos a).2) := by
      rw [routePath, ← walkEnd_eq_getLast,
        ← walkEnd_map (gsite pos cor w), hmap, gsite_none, walkEnd_gridPath]
    rw [hl, gsite_none]
    exact Or.inr ⟨rfl, Or.inl rfl⟩

end MemTower

end HilbertMB
