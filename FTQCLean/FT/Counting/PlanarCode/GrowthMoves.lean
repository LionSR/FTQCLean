/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Planar
import FTQCLean.Clifford.Gate

/-!
# Growing a planar code from distance `L` to distance `L + 1` by boundary moves

Dennis, Kitaev, Landahl and Preskill, arXiv:quant-ph/0110143, §8.3 (Figures 13–16): a planar code
is enlarged by preparing new qubits in `Z = 1` or `X = 1` eigenstates and applying controlled-NOTs
from or onto them. A move with the new qubit `0` as target adds a plaquette check (`Z₀ ↦ Z₁ Z₂ Z₀`,
`X₁ ↦ X₁ X₀`, `X₂ ↦ X₂ X₀`; with one control, the corner move `Z₀ ↦ Z₁ Z₀`, `X₁ ↦ X₁ X₀`); a move
with the new qubit as control adds a site check (`X₀ ↦ X₁ X₂ X₀`, `Z₁ ↦ Z₁ Z₀`, `Z₂ ↦ Z₂ Z₀`;
with one target, `X₀ ↦ X₁ X₀`, `Z₁ ↦ Z₁ Z₀`). The matrix form of these moves is in
`FTQCLean.FT.Counting.PlanarCode.DKLPCodeMoves`; here they are composed into an explicit schedule on
the planar code `planarCode m n` of `FTQCLean.Codes.Quantum.Surface.Planar` (`m + 1` columns of
sites, `X` distance `m + 1`, `Z` distance `n + 1`), and the result is identified with the larger
planar code.

A controlled-NOT acts on the binary symplectic form of a Pauli operator by adding the `x` bit of
the control to the target and the `z` bit of the target to the control (`Pauli.cnotFun`). Both
actions are `runAdds`: a list of "add the bit at `r` to the bit at `w`" steps.

## The schedule

* **Column step** `planarCode m n → planarCode (m + 1) n` (`colCnots`): prepare the `n` new
  horizontal qubits `(m, b)` in `X = 1` and the `n + 1` new vertical qubits `(m + 1, i)` in
  `Z = 1`; first the `n + 1` corner moves from the old boundary column `(m, i)` onto `(m + 1, i)`
  (two-qubit plaquettes `Z_{(m,i)} Z_{(m+1,i)}`), then the `n` site moves with the new horizontal
  qubit `(m, b)` as control onto `(m + 1, b)` and `(m + 1, b + 1)` (DKLP: "a new row of site
  operators").
* **Row step** `planarCode m n → planarCode m (n + 1)` (`rowCnots`): prepare the `m + 1` new
  vertical qubits `(i, n + 1)` in `X = 1` and the `m` new horizontal qubits `(j, n)` in `Z = 1`;
  first the `m + 1` corner moves with `(i, n + 1)` as control onto `(i, n)`, then the `m`
  plaquette moves from `(j, n + 1)` and `(j + 1, n + 1)` onto `(j, n)` (DKLP: "a new row of
  plaquette operators").

Within each stage the moves commute (no qubit is both read and written), so each step acts
between two syndrome rounds.

## Main results

* `runAdds_apply`: the closed form of a list of additions in which no read bit is written.
* `foldl_cnotFun_x`, `foldl_cnotFun_z`: a sequence of controlled-NOTs acts on the `x` and `z`
  parts of a Pauli operator by `runAdds`.
* `map_span_colInitX`, `map_span_colInitZ`: **the column step.** The `X`- and `Z`-stabilizer
  spaces of `planarCode m n` (pushed onto the larger lattice) together with the single-qubit
  stabilizers of the prepared qubits are carried by the schedule exactly onto the stabilizer
  spaces of `planarCode (m + 1) n`; `colX_pushCol_xBar`, `colZ_pushCol_zBar`: the logical
  strings are carried to the logical strings.
* `map_span_rowInitX`, `map_span_rowInitZ`, `rowX_pushRow_xBar`, `rowZ_pushRow_zBar`: **the row
  step**, onto `planarCode m (n + 1)`.

Applying the column step to `planarCode m m` and the row step to `planarCode (m + 1) m` gives
`planarCode (m + 1) (m + 1)`: the distance-`(m + 1)` code is grown to distance `m + 2`
(`xDistance_planarCode`, `zDistance_planarCode`).

**Local fix (parallel rows):** DKLP §8.3 "zip" each new row in one move at a time, starting from a
two-qubit corner operator and promoting it at the end. Here the corner (two-qubit) moves of a row
are all applied first, then the three-qubit moves; the moves of a stage commute, so this is a
reordering of DKLP's moves, and the corner operators need no promotion (the row of two-qubit
operators becomes the row of boundary checks). See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Matrix

namespace PlanarGrowth

/-! ### Additions of bits and controlled-NOTs -/

section Gates

variable {ι : Type*} [DecidableEq ι]

/-- Add the bit at `r` to the bit at `w` (DKLP §8.3: a controlled-NOT adds the `x` bit of its
control to its target, and the `z` bit of its target to its control). -/
def addAt (w r : ι) (x : ι → F2) : ι → F2 := Function.update x w (x w + x r)

/-- A list of additions `(w, r)`, applied from the head (DKLP §8.3, a sequence of moves). -/
def runAdds (gs : List (ι × ι)) (x : ι → F2) : ι → F2 :=
  gs.foldl (fun y g => addAt g.1 g.2 y) x

/-- **Closed form of commuting additions** (DKLP §8.3): if no bit read by the list is written by
it, each written bit receives the sum of the bits added to it. -/
theorem runAdds_apply : ∀ (gs : List (ι × ι)), (∀ g ∈ gs, ∀ g' ∈ gs, g'.2 ≠ g.1) →
    ∀ (x : ι → F2) (q : ι),
      runAdds gs x q = x q + (gs.map fun g => if g.1 = q then x g.2 else 0).sum
  | [], _, x, q => by simp [runAdds]
  | g :: gs, h, x, q => by
    have ih := runAdds_apply gs
      (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have hread : ∀ g' ∈ gs, addAt g.1 g.2 x g'.2 = x g'.2 := fun g' hg' => by
      unfold addAt
      rw [Function.update_of_ne (h g List.mem_cons_self g' (List.mem_cons_of_mem _ hg'))]
    change runAdds gs (addAt g.1 g.2 x) q = _
    rw [ih, List.map_cons, List.sum_cons,
      List.map_congr_left (fun g' hg' => by rw [hread g' hg'])]
    by_cases hq : g.1 = q
    · subst hq
      simp [addAt, add_assoc]
    · simp [addAt, Function.update_of_ne (Ne.symm hq), hq]

/-- **Controlled-NOTs on the `x` part** (DKLP §8.3, `XI ↔ XX`): a sequence of controlled-NOTs
`(control, target)` adds the `x` bit of each control to its target. -/
theorem foldl_cnotFun_x (gs : List (ι × ι)) (P : Pauli ι) :
    (gs.foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).x = runAdds (gs.map Prod.swap) P.x := by
  induction gs generalizing P with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    rfl

/-- **Controlled-NOTs on the `z` part** (DKLP §8.3, `IZ ↔ ZZ`): a sequence of controlled-NOTs
`(control, target)` adds the `z` bit of each target to its control. -/
theorem foldl_cnotFun_z (gs : List (ι × ι)) (P : Pauli ι) :
    (gs.foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).z = runAdds gs P.z := by
  induction gs generalizing P with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rfl

/-- Controlled-NOTs leave the phase of a Pauli operator unchanged (Gottesman eq. (6.12)). -/
theorem foldl_cnotFun_phase (gs : List (ι × ι)) (P : Pauli ι) :
    (gs.foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).phase = P.phase := by
  induction gs generalizing P with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    rfl

end Gates

/-! ### Sums over a row of moves -/

/-- The moves of a row onto the site `i` from its left neighbour (DKLP §8.3). -/
theorem sum_castSucc_eq {n : ℕ} (f : Fin n → F2) (i : Fin (n + 1)) :
    ∑ b : Fin n, (if b.castSucc = i then f b else 0) =
      if h : i.val < n then f ⟨i.val, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext (by simpa [Fin.ext_iff] using e)) hb
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    intro e
    exact absurd (by rw [← e]; simp) h

/-- The moves of a row onto the site `i` from its right neighbour (DKLP §8.3). -/
theorem sum_succ_eq {n : ℕ} (f : Fin n → F2) (i : Fin (n + 1)) :
    ∑ b : Fin n, (if b.succ = i then f b else 0) =
      if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · rw [ite_eq_left_iff]
      intro e
      exact absurd (by simp [Fin.ext_iff]; omega) e
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro e
      refine absurd (Fin.ext ?_) hb
      simp [Fin.ext_iff] at e
      simp
      omega
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    intro e
    exact absurd (by rw [← e]; simp) h

/-- Close an identity of bit vectors on the planar lattice after its entries have been unfolded
into conditions on coordinates. -/
macro "grow_core" : tactic =>
  `(tactic| ((try split_ifs) <;> (try simp) <;> (try decide) <;>
    (try simp only [Fin.lt_def, Fin.val_zero] at *) <;> omega))

/-- `grow_core` after unfolding equalities of finite indices into equalities of values. -/
macro "grow_tac" : tactic => `(tactic| ((try simp [Fin.ext_iff]) <;> grow_core))

/-! ### The checks of the planar code -/

/-- The site check `(a, b)` of `planarCode m n` on a horizontal link (DKLP §3.2). -/
theorem hX_inl {m n : ℕ} (a : Fin (m + 1)) (b : Fin n) (j : Fin m) (k : Fin n) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ (a, b) (Sum.inl (j, k)) =
      if b = k ∧ (a.val = j.val ∨ a.val = j.val + 1) then 1 else 0 := by
  simp only [hgpHX_apply_inl, transpose_apply, openRepCheck, of_apply]
  split_ifs <;> tauto

/-- The site check `(a, b)` of `planarCode m n` on a vertical link (DKLP §3.2). -/
theorem hX_inr {m n : ℕ} (a : Fin (m + 1)) (b : Fin n) (i : Fin (m + 1)) (k : Fin (n + 1)) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ (a, b) (Sum.inr (i, k)) =
      if a = i ∧ (k.val = b.val ∨ k.val = b.val + 1) then 1 else 0 := by
  simp only [hgpHX_apply_inr, transpose_apply, openRepCheck, of_apply]
  split_ifs <;> tauto

/-- The plaquette check `(j, k)` of `planarCode m n` on a horizontal link (DKLP §3.2). -/
theorem hZ_inl {m n : ℕ} (j : Fin m) (k : Fin (n + 1)) (j' : Fin m) (b : Fin n) :
    hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ (j, k) (Sum.inl (j', b)) =
      if j = j' ∧ (k.val = b.val ∨ k.val = b.val + 1) then 1 else 0 := by
  simp only [hgpHZ_apply_inl, transpose_apply, openRepCheck, of_apply]
  split_ifs <;> tauto

/-- The plaquette check `(j, k)` of `planarCode m n` on a vertical link (DKLP §3.2). -/
theorem hZ_inr {m n : ℕ} (j : Fin m) (k : Fin (n + 1)) (i : Fin (m + 1)) (k' : Fin (n + 1)) :
    hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ (j, k) (Sum.inr (i, k')) =
      if k = k' ∧ (i.val = j.val ∨ i.val = j.val + 1) then 1 else 0 := by
  simp only [hgpHZ_apply_inr, transpose_apply, openRepCheck, of_apply]
  split_ifs <;> tauto

/-- A logical `X̄` of `planarCode m n` (DKLP §3.2): `X` on the vertical links `(i, 0)` of all
`m + 1` site columns, met by every plaquette check an even number of times. -/
def xBar (m n : ℕ) : RectSpacetime.Qubit m n → F2
  | .inl _ => 0
  | .inr (_, k) => if k.val = 0 then 1 else 0

/-- A logical `Z̄` of `planarCode m n` (DKLP §3.2): `Z` on the vertical links of the site column
`0`, met by every site check an even number of times. -/
def zBar (m n : ℕ) : RectSpacetime.Qubit m n → F2
  | .inl _ => 0
  | .inr (i, _) => if i.val = 0 then 1 else 0

/-! ### The column step -/

section Column

variable (m n : ℕ)

/-- **The column schedule** (DKLP §8.3), as controlled-NOTs `(control, target)` on the qubits of
`planarCode (m + 1) n`: the corner moves `(m, i) → (m + 1, i)` on the vertical links, then the
site moves with the new horizontal link `(m, b)` as control onto `(m + 1, b)` and
`(m + 1, b + 1)`. -/
def colCnots : List (RectSpacetime.Qubit (m + 1) n × RectSpacetime.Qubit (m + 1) n) :=
  List.ofFn (fun i : Fin (n + 1) =>
      ((Sum.inr ((Fin.last m).castSucc, i) : RectSpacetime.Qubit (m + 1) n), Sum.inr
          (Fin.last (m + 1), i))) ++
    (List.ofFn (fun b : Fin n =>
      ((Sum.inl (Fin.last m, b) : RectSpacetime.Qubit (m + 1) n), Sum.inr
          (Fin.last (m + 1), b.castSucc))) ++
    List.ofFn (fun b : Fin n =>
      ((Sum.inl (Fin.last m, b) : RectSpacetime.Qubit (m + 1) n), Sum.inr
          (Fin.last (m + 1), b.succ))))

/-- The `x` part of the column schedule in closed form (DKLP §8.3): the new vertical links of the
column `m + 1` receive the bit of `(m, i)` and of the new horizontal links beside them. -/
def colX (x : RectSpacetime.Qubit (m + 1) n → F2) : RectSpacetime.Qubit (m + 1) n → F2
  | .inl q => x (.inl q)
  | .inr (i, k) => x (.inr (i, k)) + if i = Fin.last (m + 1) then
      x (.inr ((Fin.last m).castSucc, k)) +
        (if h : k.val < n then x (.inl (Fin.last m, ⟨k.val, h⟩)) else 0) +
        (if h : 0 < k.val then x (.inl (Fin.last m, ⟨k.val - 1, by omega⟩)) else 0)
    else 0

/-- The `z` part of the column schedule in closed form (DKLP §8.3): the controls receive the
bits of their targets. -/
def colZ (z : RectSpacetime.Qubit (m + 1) n → F2) : RectSpacetime.Qubit (m + 1) n → F2
  | .inl (j, b) => z (.inl (j, b)) + if j = Fin.last m then
      z (.inr (Fin.last (m + 1), b.castSucc)) + z (.inr (Fin.last (m + 1), b.succ)) else 0
  | .inr (i, k) => z (.inr (i, k)) +
      if i = (Fin.last m).castSucc then z (.inr (Fin.last (m + 1), k)) else 0

theorem colCnots_x (x : RectSpacetime.Qubit (m + 1) n → F2) :
    runAdds ((colCnots m n).map Prod.swap) x = colX m n x := by
  funext q
  rw [runAdds_apply]
  · rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp [colCnots, colX, List.sum_ofFn]
    · simp only [colCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Prod.swap, Sum.inr.injEq, Prod.mk.injEq, colX]
      by_cases hi : i = Fin.last (m + 1)
      · subst hi
        simp only [true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ, sum_castSucc_eq,
          sum_succ_eq]
        ring
      · simp [hi, Ne.symm hi]
  · intro g hg g' hg'
    simp only [colCnots, List.map_append, List.mem_append, List.map_ofFn, List.mem_ofFn,
      Function.comp_def, Prod.swap] at hg hg'
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

theorem colCnots_z (z : RectSpacetime.Qubit (m + 1) n → F2) :
    runAdds (colCnots m n) z = colZ m n z := by
  funext q
  rw [runAdds_apply]
  · rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [colCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, colZ]
      by_cases hj : j = Fin.last m
      · subst hj
        simp
      · simp [hj, Ne.symm hj]
    · simp only [colCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, colZ]
      by_cases hi : i = (Fin.last m).castSucc
      · subst hi
        simp
      · simp [hi, Ne.symm hi]
  · intro g hg g' hg'
    simp only [colCnots, List.mem_append, List.mem_ofFn] at hg hg'
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

/-- The vertical and horizontal links of `planarCode m n` inside `planarCode (m + 1) n`
(DKLP §8.3: the old lattice is the left part of the new one). -/
def colEmb : RectSpacetime.Qubit m n → RectSpacetime.Qubit (m + 1) n
  | .inl (j, b) => .inl (j.castSucc, b)
  | .inr (i, k) => .inr (i.castSucc, k)

/-- A vector on the old lattice extended by zero to the new one (DKLP §8.3). -/
def pushCol (x : RectSpacetime.Qubit m n → F2) : RectSpacetime.Qubit (m + 1) n → F2
  | .inl (j, b) => if h : j.val < m then x (.inl (⟨j.val, h⟩, b)) else 0
  | .inr (i, k) => if h : i.val < m + 1 then x (.inr (⟨i.val, h⟩, k)) else 0

theorem pushCol_colEmb (x : RectSpacetime.Qubit m n → F2) (q : RectSpacetime.Qubit m n) :
    pushCol m n x (colEmb m n q) = x q := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp [pushCol, colEmb]
  · simp [pushCol, colEmb, i.isLt]

theorem pushCol_eq_zero (x : RectSpacetime.Qubit m n → F2) (q : RectSpacetime.Qubit (m + 1) n)
    (h : ∀ q', colEmb m n q' ≠ q) :
    pushCol m n x q = 0 := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp only [pushCol]
    split_ifs with hj
    · exact absurd (by simp [colEmb]) (h (.inl (⟨j.val, hj⟩, b)))
    · rfl
  · simp only [pushCol]
    split_ifs with hi
    · exact absurd (by simp [colEmb]) (h (.inr (⟨i.val, hi⟩, k)))
    · rfl

/-- **The `X` stabilizers before the column step** (DKLP §8.3): the site checks of
`planarCode m n` on the old lattice, and `X = 1` on each new horizontal link `(m, b)`. -/
def colInitX : (Fin (m + 1) × Fin n) ⊕ Fin n → RectSpacetime.Qubit (m + 1) n → F2
  | .inl v => pushCol m n (hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v)
  | .inr b => Pi.single (Sum.inl (Fin.last m, b)) 1

/-- **The `Z` stabilizers before the column step** (DKLP §8.3): the plaquette checks of
`planarCode m n` on the old lattice, and `Z = 1` on each new vertical link `(m + 1, k)`. -/
def colInitZ : (Fin m × Fin (n + 1)) ⊕ Fin (n + 1) → RectSpacetime.Qubit (m + 1) n → F2
  | .inl v => pushCol m n (hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ v)
  | .inr k => Pi.single (Sum.inr (Fin.last (m + 1), k)) 1

theorem colX_inr_new (b : Fin n) :
    colX m n (colInitX m n (.inr b)) =
      hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (Fin.last (m + 1), b) := by
  funext q
  rcases q with ⟨j, b'⟩ | ⟨i, k⟩ <;>
    simp only [colX, colInitX, hX_inl, hX_inr, Pi.single_apply] <;>
    grow_tac

theorem colX_inl_old (a : Fin (m + 1)) (ha : a ≠ Fin.last m) (b : Fin n) :
    colX m n (colInitX m n (.inl (a, b))) =
      hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (a.castSucc, b) := by
  have ha' : a.val < m := by
    have := a.isLt
    have : a.val ≠ m := fun h => ha (Fin.ext (by simp [h]))
    omega
  funext q
  rcases q with ⟨j, b'⟩ | ⟨i, k⟩ <;>
    simp only [colX, colInitX, pushCol, hX_inl, hX_inr] <;>
    grow_tac

theorem colX_inl_last (b : Fin n) :
    colX m n (colInitX m n (.inl (Fin.last m, b))) =
      hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ ((Fin.last m).castSucc, b) +
        hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (Fin.last (m + 1), b) := by
  funext q
  rcases q with ⟨j, b'⟩ | ⟨i, k⟩ <;>
    simp only [colX, colInitX, pushCol, hX_inl, hX_inr, Pi.add_apply] <;>
    grow_tac

theorem colZ_inl_old (j : Fin m) (k : Fin (n + 1)) :
    colZ m n (colInitZ m n (.inl (j, k))) =
      hgpHZ (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (j.castSucc, k) := by
  funext q
  rcases q with ⟨j', b⟩ | ⟨i, k'⟩ <;>
    simp only [colZ, colInitZ, pushCol, hZ_inl, hZ_inr] <;>
    grow_tac

theorem colZ_inr_new (k : Fin (n + 1)) :
    colZ m n (colInitZ m n (.inr k)) =
      hgpHZ (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (Fin.last m, k) := by
  funext q
  rcases q with ⟨j', b⟩ | ⟨i, k'⟩ <;>
    simp only [colZ, colInitZ, hZ_inl, hZ_inr, Pi.single_apply] <;>
    grow_tac

/-- **The logical `X̄` is carried to the logical `X̄`** (DKLP §8.3): the row of vertical links is
extended by the new link of the column `m + 1`. -/
theorem colX_pushCol_xBar : colX m n (pushCol m n (xBar m n)) = xBar (m + 1) n := by
  funext q
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp only [colX, pushCol, xBar, dite_eq_ite, ite_self]
  · simp only [colX, pushCol, xBar, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, dite_eq_ite,
      ite_self]
    grow_core

/-- **The logical `Z̄` is carried to the logical `Z̄`** (DKLP §8.3). -/
theorem colZ_pushCol_zBar : colZ m n (pushCol m n (zBar m n)) = zBar (m + 1) n := by
  funext q
  rcases q with ⟨j, b⟩ | ⟨i, k⟩ <;> simp only [colZ, pushCol, zBar] <;>
    simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, dite_eq_ite, ite_self] <;> grow_core

/-- The `x` part of the column schedule as a linear map (DKLP §8.3). -/
def colXₗ : (RectSpacetime.Qubit (m + 1) n → F2) →ₗ[F2] (RectSpacetime.Qubit (m + 1) n → F2) where
  toFun := colX m n
  map_add' x y := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [colX, Pi.add_apply]
    · simp only [colX, Pi.add_apply]
      split_ifs <;> ring
  map_smul' c x := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [colX, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [colX, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

/-- The `z` part of the column schedule as a linear map (DKLP §8.3). -/
def colZₗ : (RectSpacetime.Qubit (m + 1) n → F2) →ₗ[F2] (RectSpacetime.Qubit (m + 1) n → F2) where
  toFun := colZ m n
  map_add' x y := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩ <;> simp only [colZ, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' c x := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩ <;> simp only [colZ, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring

/-- **The column step on `X` stabilizers** (DKLP §8.3): the schedule carries the `X`-stabilizer
space of `planarCode m n` together with `X = 1` on the new horizontal links exactly onto the
`X`-stabilizer space of `planarCode (m + 1) n`. -/
theorem map_span_colInitX :
    (Submodule.span F2 (Set.range (colInitX m n))).map (colXₗ m n) =
      (planarCode (m + 1) n).C_X := by
  rw [Submodule.map_span, ← Set.range_comp]
  change _ = Submodule.span F2 (Set.range (hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ).row)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rcases v with ⟨a, b⟩ | b
    · by_cases ha : a = Fin.last m
      · subst ha
        change colX m n _ ∈ _
        rw [colX_inl_last]
        exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
      · change colX m n _ ∈ _
        rw [colX_inl_old m n a ha]
        exact Submodule.subset_span ⟨_, rfl⟩
    · change colX m n _ ∈ _
      rw [colX_inr_new]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have mem (v) : colX m n (colInitX m n v) ∈
        Submodule.span F2 (Set.range (⇑(colXₗ m n) ∘ colInitX m n)) :=
      Submodule.subset_span ⟨v, rfl⟩
    by_cases h1 : a = Fin.last (m + 1)
    · subst h1
      change hgpHX _ _ _ ∈ Submodule.span F2 _
      rw [← colX_inr_new]
      exact mem _
    · by_cases h2 : a = (Fin.last m).castSucc
      · subst h2
        have e : hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ ((Fin.last m).castSucc, b) =
            colX m n (colInitX m n (.inl (Fin.last m, b))) +
              colX m n (colInitX m n (.inr b)) := by
          rw [colX_inl_last, colX_inr_new]
          funext q
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        change hgpHX _ _ _ ∈ Submodule.span F2 _
        rw [e]
        exact add_mem (mem _) (mem _)
      · have ha : a.val < m := by
          have := a.isLt
          have e1 : a.val ≠ m + 1 := fun h => h1 (Fin.ext (by simp [h]))
          have e2 : a.val ≠ m := fun h => h2 (Fin.ext (by simp [h]))
          omega
        have hne : (⟨a.val, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
          simp [Fin.ext_iff]
          omega
        have e := colX_inl_old m n ⟨a.val, by omega⟩ hne b
        change hgpHX _ _ (a, b) ∈ Submodule.span F2 _
        rw [show a = (⟨a.val, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext rfl, ← e]
        exact mem _

/-- **The column step on `Z` stabilizers** (DKLP §8.3): the schedule carries the `Z`-stabilizer
space of `planarCode m n` together with `Z = 1` on the new vertical links exactly onto the
`Z`-stabilizer space of `planarCode (m + 1) n`. -/
theorem map_span_colInitZ :
    (Submodule.span F2 (Set.range (colInitZ m n))).map (colZₗ m n) =
      (planarCode (m + 1) n).C_Z := by
  rw [Submodule.map_span, ← Set.range_comp]
  change _ = Submodule.span F2 (Set.range (hgpHZ (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ).row)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rcases v with ⟨j, k⟩ | k
    · change colZ m n _ ∈ _
      rw [colZ_inl_old]
      exact Submodule.subset_span ⟨_, rfl⟩
    · change colZ m n _ ∈ _
      rw [colZ_inr_new]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨⟨j, k⟩, rfl⟩
    by_cases h1 : j = Fin.last m
    · subst h1
      exact Submodule.subset_span ⟨.inr k, colZ_inr_new m n k⟩
    · have hj : j.val < m := by
        have := j.isLt
        have : j.val ≠ m := fun h => h1 (Fin.ext (by simp [h]))
        omega
      refine Submodule.subset_span ⟨.inl (⟨j.val, hj⟩, k), ?_⟩
      exact (colZ_inl_old m n ⟨j.val, hj⟩ k).trans (by rfl)

/-- **The column schedule, as controlled-NOTs on Pauli operators** (DKLP §8.3): its action on the
`x` and `z` parts is `colX` and `colZ`, and the phase is unchanged. -/
theorem colCnots_pauli (P : Pauli (RectSpacetime.Qubit (m + 1) n)) :
    ((colCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).x = colX m n P.x ∧
      ((colCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).z = colZ m n P.z ∧
      ((colCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).phase = P.phase :=
  ⟨(foldl_cnotFun_x _ P).trans (colCnots_x m n _), (foldl_cnotFun_z _ P).trans
    (colCnots_z m n _), foldl_cnotFun_phase _ P⟩

end Column

/-! ### The row step -/

section Row

variable (m n : ℕ)

/-- **The row schedule** (DKLP §8.3), as controlled-NOTs `(control, target)` on the qubits of
`planarCode m (n + 1)`: the corner moves with the new vertical link `(i, n + 1)` as control onto
`(i, n)`, then the plaquette moves from `(j, n + 1)` and `(j + 1, n + 1)` onto the new horizontal
link `(j, n)`. -/
def rowCnots : List (RectSpacetime.Qubit m (n + 1) × RectSpacetime.Qubit m (n + 1)) :=
  List.ofFn (fun i : Fin (m + 1) =>
      ((Sum.inr (i, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)), Sum.inr
          (i, (Fin.last n).castSucc))) ++
    (List.ofFn (fun j : Fin m =>
      ((Sum.inr (j.castSucc, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)), Sum.inl
          (j, Fin.last n))) ++
    List.ofFn (fun j : Fin m =>
      ((Sum.inr (j.succ, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)), Sum.inl
          (j, Fin.last n))))

/-- The `x` part of the row schedule in closed form (DKLP §8.3). -/
def rowX (x : RectSpacetime.Qubit m (n + 1) → F2) : RectSpacetime.Qubit m (n + 1) → F2
  | .inl (j, b) => x (.inl (j, b)) + if b = Fin.last n then
      x (.inr (j.castSucc, Fin.last (n + 1))) + x (.inr (j.succ, Fin.last (n + 1))) else 0
  | .inr (i, k) => x (.inr (i, k)) +
      if k = (Fin.last n).castSucc then x (.inr (i, Fin.last (n + 1))) else 0

/-- The `z` part of the row schedule in closed form (DKLP §8.3). -/
def rowZ (z : RectSpacetime.Qubit m (n + 1) → F2) : RectSpacetime.Qubit m (n + 1) → F2
  | .inl q => z (.inl q)
  | .inr (i, k) => z (.inr (i, k)) + if k = Fin.last (n + 1) then
      z (.inr (i, (Fin.last n).castSucc)) +
        (if h : i.val < m then z (.inl (⟨i.val, h⟩, Fin.last n)) else 0) +
        (if h : 0 < i.val then z (.inl (⟨i.val - 1, by omega⟩, Fin.last n)) else 0)
    else 0

theorem rowCnots_x (x : RectSpacetime.Qubit m (n + 1) → F2) :
    runAdds ((rowCnots m n).map Prod.swap) x = rowX m n x := by
  funext q
  rw [runAdds_apply]
  · rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [rowCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Prod.swap, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, rowX]
      by_cases hb : b = Fin.last n
      · subst hb
        simp
      · simp [hb, Ne.symm hb]
    · simp only [rowCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Prod.swap, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, rowX]
      by_cases hk : k = (Fin.last n).castSucc
      · subst hk
        simp
      · simp [hk, Ne.symm hk]
  · intro g hg g' hg'
    simp only [rowCnots, List.map_append, List.mem_append, List.map_ofFn, List.mem_ofFn,
      Function.comp_def, Prod.swap] at hg hg'
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

theorem rowCnots_z (z : RectSpacetime.Qubit m (n + 1) → F2) :
    runAdds (rowCnots m n) z = rowZ m n z := by
  funext q
  rw [runAdds_apply]
  · rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp [rowCnots, rowZ, List.sum_ofFn]
    · simp only [rowCnots, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Sum.inr.injEq, Prod.mk.injEq, rowZ]
      by_cases hk : k = Fin.last (n + 1)
      · subst hk
        simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_castSucc_eq,
          sum_succ_eq]
        ring
      · simp [hk, Ne.symm hk]
  · intro g hg g' hg'
    simp only [rowCnots, List.mem_append, List.mem_ofFn] at hg hg'
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

/-- The links of `planarCode m n` inside `planarCode m (n + 1)` (DKLP §8.3: the old lattice is
the lower part of the new one). -/
def rowEmb : RectSpacetime.Qubit m n → RectSpacetime.Qubit m (n + 1)
  | .inl (j, b) => .inl (j, b.castSucc)
  | .inr (i, k) => .inr (i, k.castSucc)

/-- A vector on the old lattice extended by zero to the new one (DKLP §8.3). -/
def pushRow (x : RectSpacetime.Qubit m n → F2) : RectSpacetime.Qubit m (n + 1) → F2
  | .inl (j, b) => if h : b.val < n then x (.inl (j, ⟨b.val, h⟩)) else 0
  | .inr (i, k) => if h : k.val < n + 1 then x (.inr (i, ⟨k.val, h⟩)) else 0

theorem pushRow_rowEmb (x : RectSpacetime.Qubit m n → F2) (q : RectSpacetime.Qubit m n) :
    pushRow m n x (rowEmb m n q) = x q := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp [pushRow, rowEmb]
  · simp [pushRow, rowEmb, k.isLt]

theorem pushRow_eq_zero (x : RectSpacetime.Qubit m n → F2) (q : RectSpacetime.Qubit m (n + 1))
    (h : ∀ q', rowEmb m n q' ≠ q) :
    pushRow m n x q = 0 := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp only [pushRow]
    split_ifs with hb
    · exact absurd (by simp [rowEmb]) (h (.inl (j, ⟨b.val, hb⟩)))
    · rfl
  · simp only [pushRow]
    split_ifs with hk
    · exact absurd (by simp [rowEmb]) (h (.inr (i, ⟨k.val, hk⟩)))
    · rfl

/-- **The `X` stabilizers before the row step** (DKLP §8.3): the site checks of `planarCode m n`
on the old lattice, and `X = 1` on each new vertical link `(i, n + 1)`. -/
def rowInitX : (Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → RectSpacetime.Qubit m (n + 1) → F2
  | .inl v => pushRow m n (hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v)
  | .inr i => Pi.single (Sum.inr (i, Fin.last (n + 1))) 1

/-- **The `Z` stabilizers before the row step** (DKLP §8.3): the plaquette checks of
`planarCode m n` on the old lattice, and `Z = 1` on each new horizontal link `(j, n)`. -/
def rowInitZ : (Fin m × Fin (n + 1)) ⊕ Fin m → RectSpacetime.Qubit m (n + 1) → F2
  | .inl v => pushRow m n (hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ v)
  | .inr j => Pi.single (Sum.inl (j, Fin.last n)) 1

theorem rowX_inl_old (a : Fin (m + 1)) (b : Fin n) :
    rowX m n (rowInitX m n (.inl (a, b))) =
      hgpHX (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (a, b.castSucc) := by
  funext q
  rcases q with ⟨j, b'⟩ | ⟨i, k⟩ <;>
    simp only [rowX, rowInitX, pushRow, hX_inl, hX_inr] <;>
    grow_tac

theorem rowX_inr_new (i : Fin (m + 1)) :
    rowX m n (rowInitX m n (.inr i)) =
      hgpHX (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (i, Fin.last n) := by
  funext q
  rcases q with ⟨j, b'⟩ | ⟨i', k⟩ <;>
    simp only [rowX, rowInitX, hX_inl, hX_inr, Pi.single_apply] <;>
    grow_tac

theorem rowZ_inl_old (j : Fin m) (k : Fin (n + 1)) (hk : k ≠ Fin.last n) :
    rowZ m n (rowInitZ m n (.inl (j, k))) =
      hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, k.castSucc) := by
  have hk' : k.val < n := by
    have := k.isLt
    have : k.val ≠ n := fun h => hk (Fin.ext (by simp [h]))
    omega
  funext q
  rcases q with ⟨j', b⟩ | ⟨i, k'⟩ <;>
    simp only [rowZ, rowInitZ, pushRow, hZ_inl, hZ_inr] <;>
    grow_tac

theorem rowZ_inl_last (j : Fin m) :
    rowZ m n (rowInitZ m n (.inl (j, Fin.last n))) =
      hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, (Fin.last n).castSucc) +
        hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, Fin.last (n + 1)) := by
  funext q
  rcases q with ⟨j', b⟩ | ⟨i, k'⟩ <;>
    simp only [rowZ, rowInitZ, pushRow, hZ_inl, hZ_inr, Pi.add_apply] <;>
    grow_tac

theorem rowZ_inr_new (j : Fin m) :
    rowZ m n (rowInitZ m n (.inr j)) =
      hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, Fin.last (n + 1)) := by
  funext q
  rcases q with ⟨j', b⟩ | ⟨i, k'⟩ <;>
    simp only [rowZ, rowInitZ, hZ_inl, hZ_inr, Pi.single_apply] <;>
    grow_tac

/-- **The logical `X̄` is carried to the logical `X̄`** (DKLP §8.3). -/
theorem rowX_pushRow_xBar : rowX m n (pushRow m n (xBar m n)) = xBar m (n + 1) := by
  funext q
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp only [rowX, pushRow, xBar, Fin.ext_iff, Fin.val_last, dite_eq_ite, ite_self]
    grow_tac
  · simp only [rowX, pushRow, xBar, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    grow_core

/-- **The logical `Z̄` is carried to the logical `Z̄`** (DKLP §8.3): the column of vertical links
is extended by the new link of the row `n + 1`. -/
theorem rowZ_pushRow_zBar : rowZ m n (pushRow m n (zBar m n)) = zBar m (n + 1) := by
  funext q
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · simp only [rowZ, pushRow, zBar, dite_eq_ite, ite_self]
  · simp only [rowZ, pushRow, zBar, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, dite_eq_ite,
      ite_self]
    grow_core

/-- The `x` part of the row schedule as a linear map (DKLP §8.3). -/
def rowXₗ : (RectSpacetime.Qubit m (n + 1) → F2) →ₗ[F2] (RectSpacetime.Qubit m (n + 1) → F2) where
  toFun := rowX m n
  map_add' x y := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩ <;> simp only [rowX, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' c x := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩ <;> simp only [rowX, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring

/-- The `z` part of the row schedule as a linear map (DKLP §8.3). -/
def rowZₗ : (RectSpacetime.Qubit m (n + 1) → F2) →ₗ[F2] (RectSpacetime.Qubit m (n + 1) → F2) where
  toFun := rowZ m n
  map_add' x y := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [rowZ, Pi.add_apply]
    · simp only [rowZ, Pi.add_apply]
      split_ifs <;> ring
  map_smul' c x := by
    funext q
    rcases q with ⟨j, b⟩ | ⟨i, k⟩
    · simp only [rowZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [rowZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

/-- **The row step on `X` stabilizers** (DKLP §8.3): the schedule carries the `X`-stabilizer
space of `planarCode m n` together with `X = 1` on the new vertical links exactly onto the
`X`-stabilizer space of `planarCode m (n + 1)`. -/
theorem map_span_rowInitX :
    (Submodule.span F2 (Set.range (rowInitX m n))).map (rowXₗ m n) =
      (planarCode m (n + 1)).C_X := by
  rw [Submodule.map_span, ← Set.range_comp]
  change _ = Submodule.span F2 (Set.range (hgpHX (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ).row)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rcases v with ⟨a, b⟩ | i
    · change rowX m n _ ∈ _
      rw [rowX_inl_old]
      exact Submodule.subset_span ⟨_, rfl⟩
    · change rowX m n _ ∈ _
      rw [rowX_inr_new]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    by_cases hb : b = Fin.last n
    · subst hb
      exact Submodule.subset_span ⟨.inr a, rowX_inr_new m n a⟩
    · have hb' : b.val < n := by
        have := b.isLt
        have : b.val ≠ n := fun h => hb (Fin.ext (by simp [h]))
        omega
      exact Submodule.subset_span ⟨.inl (a, ⟨b.val, hb'⟩), rowX_inl_old m n a ⟨b.val, hb'⟩⟩

/-- **The row step on `Z` stabilizers** (DKLP §8.3): the schedule carries the `Z`-stabilizer
space of `planarCode m n` together with `Z = 1` on the new horizontal links exactly onto the
`Z`-stabilizer space of `planarCode m (n + 1)`. -/
theorem map_span_rowInitZ :
    (Submodule.span F2 (Set.range (rowInitZ m n))).map (rowZₗ m n) =
      (planarCode m (n + 1)).C_Z := by
  rw [Submodule.map_span, ← Set.range_comp]
  change _ = Submodule.span F2 (Set.range (hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ).row)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rcases v with ⟨j, k⟩ | j
    · by_cases hk : k = Fin.last n
      · subst hk
        change rowZ m n _ ∈ _
        rw [rowZ_inl_last]
        exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
      · change rowZ m n _ ∈ _
        rw [rowZ_inl_old m n j k hk]
        exact Submodule.subset_span ⟨_, rfl⟩
    · change rowZ m n _ ∈ _
      rw [rowZ_inr_new]
      exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨⟨j, k⟩, rfl⟩
    have mem (v) : rowZ m n (rowInitZ m n v) ∈
        Submodule.span F2 (Set.range (⇑(rowZₗ m n) ∘ rowInitZ m n)) :=
      Submodule.subset_span ⟨v, rfl⟩
    by_cases h1 : k = Fin.last (n + 1)
    · subst h1
      change hgpHZ _ _ _ ∈ Submodule.span F2 _
      rw [← rowZ_inr_new]
      exact mem _
    · by_cases h2 : k = (Fin.last n).castSucc
      · subst h2
        have e : hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, (Fin.last n).castSucc) =
            rowZ m n (rowInitZ m n (.inl (j, Fin.last n))) +
              rowZ m n (rowInitZ m n (.inr j)) := by
          rw [rowZ_inl_last, rowZ_inr_new]
          funext q
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        change hgpHZ _ _ _ ∈ Submodule.span F2 _
        rw [e]
        exact add_mem (mem _) (mem _)
      · have hk : k.val < n := by
          have := k.isLt
          have e1 : k.val ≠ n + 1 := fun h => h1 (Fin.ext (by simp [h]))
          have e2 : k.val ≠ n := fun h => h2 (Fin.ext (by simp [h]))
          omega
        have hne : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
          simp [Fin.ext_iff]
          omega
        have e := rowZ_inl_old m n j ⟨k.val, by omega⟩ hne
        change hgpHZ _ _ (j, k) ∈ Submodule.span F2 _
        rw [show k = (⟨k.val, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext rfl, ← e]
        exact mem _

/-- **The row schedule, as controlled-NOTs on Pauli operators** (DKLP §8.3): its action on the
`x` and `z` parts is `rowX` and `rowZ`, and the phase is unchanged. -/
theorem rowCnots_pauli (P : Pauli (RectSpacetime.Qubit m (n + 1))) :
    ((rowCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).x = rowX m n P.x ∧
      ((rowCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).z = rowZ m n P.z ∧
      ((rowCnots m n).foldl (fun Q g => Pauli.cnotFun g.1 g.2 Q) P).phase = P.phase :=
  ⟨(foldl_cnotFun_x _ P).trans (rowCnots_x m n _), (foldl_cnotFun_z _ P).trans
    (rowCnots_z m n _), foldl_cnotFun_phase _ P⟩

end Row

/-! ### Growth from distance `L` to `L + 1` -/

/-- **Growth of the planar code from distance `m + 1` to `m + 2`** (DKLP §8.3, Figure 16, with the
planar code of §3.2: `planarCode m m` has `L² + (L − 1)²` qubits and distance `L = m + 1`). The
column step carries `planarCode m m` with its prepared qubits onto `planarCode (m + 1) m`, and the
row step carries that code with its prepared qubits onto `planarCode (m + 1) (m + 1)`, both in the
`X` and in the `Z` stabilizers; the distance grows from `m + 1` to `m + 2`. -/
theorem grow_planarCode (m : ℕ) :
    (Submodule.span F2 (Set.range (colInitX m m))).map (colXₗ m m) =
        (planarCode (m + 1) m).C_X ∧
      (Submodule.span F2 (Set.range (colInitZ m m))).map (colZₗ m m) =
        (planarCode (m + 1) m).C_Z ∧
      (Submodule.span F2 (Set.range (rowInitX (m + 1) m))).map (rowXₗ (m + 1) m) =
        (planarCode (m + 1) (m + 1)).C_X ∧
      (Submodule.span F2 (Set.range (rowInitZ (m + 1) m))).map (rowZₗ (m + 1) m) =
        (planarCode (m + 1) (m + 1)).C_Z ∧
      (planarCode m m).toStabCode.distance = ((m + 1 : ℕ) : ℕ∞) ∧
      (planarCode (m + 1) (m + 1)).toStabCode.distance = ((m + 2 : ℕ) : ℕ∞) := by
  refine ⟨map_span_colInitX m m, map_span_colInitZ m m, map_span_rowInitX (m + 1) m,
    map_span_rowInitZ (m + 1) m, ?_, ?_⟩
  · rw [distance_planarCode, min_self]
  · rw [distance_planarCode, min_self]

end PlanarGrowth
