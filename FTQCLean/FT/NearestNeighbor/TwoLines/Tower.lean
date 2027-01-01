/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.TwoLines.Walk
import FTQCLean.FT.NearestNeighbor.Routed.Placed

/-!
# The layout on two lines

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figure 15.3: with qubits on two lines and gates between nearest
neighbours only, concatenated protocols still work, the blocks of a level sitting side by side and
the transversal gates done by moving qubits next to each other.

This is the layout `laneLayout` of a level of the tower of
`FTQCLean.FT.NearestNeighbor.Routed.Tower`: the block of a qubit occupies `49` columns of the bottom
line (`ncol`), the paths are lanes of `147` ancillas on the top line, and a step of the level below
becomes three phases of `459` steps, a segment running in the phase of its smallest site modulo `3`
(`lphase`). The qubits of a segment occupy a window of `147` columns, and the segments of one phase
have disjoint windows.

The threshold theorems for circuits on a line (`FTQCLean.FT.NearestNeighbor.TwoLines.ParallelBook`,
`FTQCLean.FT.NearestNeighbor.TwoLines.Hamiltonian`) are stated for every layout of sites that
contains two lines (`LevelLayout.HostsLines`): the level `0` runs on the two lines, the levels above
it on all sites. The layout on two lines is one; that on the square lattice is
`hostsLines_gridLayout` (`FTQCLean.FT.NearestNeighbor.Routed.SquareLatticeLayout`).

The class of noise: block-local CP faults seeing the selected gate, every qubit with its own
environment, the lanes of a data qubit its own (see `FTQCLean.FT.NearestNeighbor.Routed.Realize`).
It contains the independent stochastic error model of Definitions 10.2 and 10.3, every location a
separate channel on its qubits, so it assumes nothing beyond the book.

## Main definitions

* `laneLayout`: the layout of a level on two lines.
* `LevelLayout.HostsLines`: a layout of sites that contains two lines.

## Main statements

* `fits_laneLayout`, `hostsLines_laneLayout`: the layout keeps a circuit placed.
* `isSelfSimilar_laneLayout`: the layout is self-similar (Figure 15.3), with
  `LevelLayout.IsSelfSimilar.site_tower_bounds` for `k` levels.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-! ### The layout -/

/-- **The columns of the compiled qubits**: the block of a qubit at the site `s` occupies the
columns `49 sIdx s, …, 49 sIdx s + 48` of the bottom line. -/
def ncol {Q : Type} (site : Q → ℕ × Bool) (x : Q × MQ) : ℕ :=
  49 * sIdx (site x.1) + mqIdx x.2

/-- **The phase of a location**: its smallest site in the numbering `sIdx`, modulo `3`. -/
def lphase {Q : Type} (site : Q → ℕ × Bool) (a : QK Q) : Fin 3 :=
  ⟨((a.qs.map fun q => sIdx (site q)).min?.getD 0) % 3, Nat.mod_lt _ (by norm_num)⟩

section Window

variable {Q : Type} {s : Q → ℕ × Bool}

/-- **The qubits of a `CNOT` between blocks of equal or neighbouring sites** are less than `147`
columns apart. -/
theorem walkDist_ncol_lt {a b : Q × MQ} (h : s a.1 = s b.1 ∨ LadderAdj (s a.1) (s b.1)) :
    walkDist (ncol s) a b + 1 ≤ 147 := by
  have ha := mqIdx_lt a.2
  have hb := mqIdx_lt b.2
  have : sIdx (s a.1) ≤ sIdx (s b.1) + 2 ∧ sIdx (s b.1) ≤ sIdx (s a.1) + 2 := by
    rcases h with h | h
    · rw [h]
      omega
    · exact h.sIdx_le
  unfold walkDist ncol
  omega

/-- **The sites of a location span at most three numbers**: if its qubits are at equal or
neighbouring sites, their numbers `sIdx` lie between their smallest value `m`, whose residue modulo
`3` is the phase of the location, and `m + 2`. -/
theorem exists_sIdx_range [DecidableEq Q] {k : QK Q}
    (hk : ∀ q ∈ k.supp, ∀ q' ∈ k.supp, s q = s q' ∨ LadderAdj (s q) (s q')) :
    ∃ m, (lphase s k).val = m % 3 ∧ (∃ q ∈ k.supp, sIdx (s q) = m) ∧
      ∀ q ∈ k.supp, m ≤ sIdx (s q) ∧ sIdx (s q) ≤ m + 2 := by
  have hne : k.qs.map (fun q => sIdx (s q)) ≠ [] := by cases k <;> simp [QK.qs]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_ne_nil hne)
  obtain ⟨hm1, hm2⟩ := List.min?_eq_some_iff.1 hm
  obtain ⟨r, hr, hrm⟩ := List.mem_map.1 hm1
  refine ⟨m, by simp [lphase, hm], ⟨r, QK.mem_qs.1 hr, hrm⟩, fun q hq =>
    ⟨hm2 _ (List.mem_map.2 ⟨q, QK.mem_qs.2 hq, rfl⟩), ?_⟩⟩
  rcases hk q hq r (QK.mem_qs.1 hr) with h | h
  · rw [h]
    omega
  · have := h.sIdx_le
    omega

end Window

/-- **The layout of a level on two lines**: the blocks side by side on the bottom line, lanes of
`147` ancillas, three phases of `459` steps. -/
def laneLayout : LevelLayout (ℕ × Bool) 147 147 2754 where
  window := 1377
  start s a := 459 * (lphase s a).val
  routes s := Routes.lane _ (ncol s) 147
  site s := lsite (ncol s)
  start_add_le s a := by have := (lphase s a).isLt; omega
  window_le := by norm_num
  lanes_le := by norm_num

/-- **The layout on two lines fits**: the qubits of a segment are in the blocks of neighbouring
sites, so that lanes of `147` ancillas suffice, and segments of one phase on disjoint sites have
sites three apart, so that their columns do not meet. -/
theorem fits_laneLayout : laneLayout.Fits LadderAdj where
  symm _ _ := LadderAdj.symm
  onSites _ := onSites_lane _
  isWalk _ _ _ h := isWalk_lane _ (walkDist_ncol_lt h)
  data := by
    intro Q s a b h
    have h : ncol s a = ncol s b := congrArg Prod.fst h
    have h1 := mqIdx_lt a.2
    have h2 := mqIdx_lt b.2
    unfold ncol at h
    exact ⟨sIdx_injective (by omega), mqIdx_injective (by omega)⟩
  separated := by
    intro Q _ s k k' hk hk' hne u u' hu hu' he a a' x x' ha hx ha' hx' hm hm' _ _ hs
    obtain ⟨m, hm₃, ⟨r, hr, hrm⟩, hw⟩ := exists_sIdx_range hk
    obtain ⟨m', hm₃', ⟨r', hr', hrm'⟩, hw'⟩ := exists_sIdx_range hk'
    have hmm : m ≠ m' := fun h => hne r hr r' hr' (sIdx_injective (by omega))
    have hc := lsite_mem_routePath_le (ncol s) hm
    have hc' := lsite_mem_routePath_le (ncol s) hm'
    have he : 459 * (lphase s k).val + u = 459 * (lphase s k').val + u' := he
    have hs : lsite (ncol s) x = lsite (ncol s) x' := hs
    rw [hs] at hc
    have h1 := hw _ ha
    have h2 := hw _ hx
    have h3 := hw' _ ha'
    have h4 := hw' _ hx'
    have := mqIdx_lt a.2
    have := mqIdx_lt x.1.2
    have := mqIdx_lt a'.2
    have := mqIdx_lt x'.1.2
    unfold ncol at hc hc'
    omega

/-- **The layout on two lines is self-similar** (Figure 15.3): the qubits that replace a qubit at
the column `x`, data and ancillas, are at columns `x'` with `98 (x - 2) < x' - 1` and
`x' + 3 ≤ 98 (x + 3)`. -/
theorem isSelfSimilar_laneLayout : laneLayout.IsSelfSimilar Prod.fst 98 2 3 := by
  rintro Q s ⟨⟨q, μ⟩, l⟩
  have h1 := mqIdx_lt μ
  have h2 : 49 * sIdx (s q) = 98 * (s q).1 + if (s q).2 then 49 else 0 := by
    unfold sIdx
    split_ifs <;> omega
  have h3 : (if (s q).2 then 49 else 0) ≤ 49 := by split_ifs <;> omega
  rcases l with _ | ⟨_ | _, i⟩
  · change 98 * (s q).1 + 2 ≤ 49 * sIdx (s q) + mqIdx μ + 2 * 98 ∧
      49 * sIdx (s q) + mqIdx μ + 3 ≤ 98 * ((s q).1 + 3)
    omega
  · have := i.isLt
    change 98 * (s q).1 + 2 ≤ 49 * sIdx (s q) + mqIdx μ - i.val + 2 * 98 ∧
      49 * sIdx (s q) + mqIdx μ - i.val + 3 ≤ 98 * ((s q).1 + 3)
    omega
  · have := i.isLt
    change 98 * (s q).1 + 2 ≤ 49 * sIdx (s q) + mqIdx μ + i.val + 2 * 98 ∧
      49 * sIdx (s q) + mqIdx μ + i.val + 3 ≤ 98 * ((s q).1 + 3)
    omega

/-! ### Layouts that contain two lines -/

/-- **A layout of sites that contains two lines**: it keeps circuits with `CNOT`s between
neighbours placed, two lines are embedded into its sites by `e`, and a level multiplies the size by
at most `2 ^ a`. -/
structure LevelLayout.HostsLines {S : Type} {R K G : ℕ} (E : LevelLayout S R K G)
    (Adj : S → S → Prop) (e : ℕ × Bool → S) (a : ℕ) : Prop where
  /-- The layout keeps a circuit placed. -/
  fits : E.Fits Adj
  /-- Distinct sites of the two lines are distinct sites. -/
  inj : Function.Injective e
  /-- Neighbours on the two lines are neighbours. -/
  adj : ∀ u v, LadderAdj u v → Adj (e u) (e v)
  /-- The size grows by at most `2 ^ a` per level. -/
  size_le : (rF R K G : ℝ) ≤ 2 ^ a

/-- **Two lines**: the constant of the level reduction is
`rC 147 2754 = C(1363, 2) (1030 (2 · 1030 · 2756 + 1)) ^ 2`, about `3.2 · 10²⁵`, so that the
threshold `1 / (2 rC 147 2754)` is about `1.6 · 10⁻²⁶`. -/
theorem hostsLines_laneLayout : laneLayout.HostsLines LadderAdj id 42 where
  fits := fits_laneLayout
  inj := Function.injective_id
  adj _ _ h := h
  size_le := by norm_num [rF, rD]

end MemTower

end HilbertMB
