/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.General

/-!
# Patch rotation and the surface-code Hadamard for every patch size (Fig. 17.24)

The rotation of a surface-code patch by `90°` (§17.3.4, Fig. 17.24): an `L × L` data patch is
merged with four ancilla patches around it, alternating rough and smooth merges
(`merged1`–`merged4`, a cross), and then split along four cuts (`split1`–`split4`), leaving a
patch of the same size whose rough and smooth sides are exchanged.
`FT/Surface/LatticeSurgery/PatchRotation.lean` checks this at `L = 3`; here it is proved for every
`L ≥ 2`, round by round, with the span certificates of
`FT/Surface/LatticeSurgery/PatchRotation/General.lean`.

## Main results

* `PatchRotation.step0` … `PatchRotation.step12`: each of the thirteen rounds (four seam
  preparations, four merges, four splits and a final relabelling) is certified for every
  `L ≥ 2`, with explicit logical representatives after each round (`X0`, `Z0`, `Z1`, `X3`,
  `Z5`, `X7`, `X8`, `Z8`, `X9`, `Z9`, `X10`, `Xr`, `Zr`), each a sum of straight strings.
* `PatchRotation.spanOK_rotRounds`: the whole protocol `rotRounds L` is certified.
* `PatchRotation.rotation_allL`: **patch rotation for every `L ≥ 2`.** On every branch the
  output lies in the code of the final region, and the logical operators of the rotated patch
  (`xBarRot`, `zBarRot`) act on the output as those of the data patch (`xBarD`, `zBarD`) act
  on the input, up to frame signs; `PatchRotation.rotation_allL_nonvacuous`.
* `PatchRotation.hadamard_allL`: **the surface-code Hadamard for every `L ≥ 2`**: transversal
  `H` after the rotation exchanges the logical `X̄` and `Z̄`.
* `PatchRotation.X0_dot_Z0`, `PatchRotation.Xr_dot_Zr`: the logical operators of the data and
  of the rotated patch anticommute (they are nontrivial), and `PatchRotation.Xr_Zr_support`:
  those of the rotated patch lie in `patchDRot`, the original patch translated by half a cell
  (`PatchRotation.patchDRot_translate`).

## Not covered

The code parameters at each stage (`k = 1` and distance `≥ L`, `encodesOne_stages` in
`FT/Surface/LatticeSurgery/PatchRotation.lean`) are still checked at `L = 3` only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Hadamard and Lattice Surgery"), Fig. 17.24.
-/

open Matrix CodeDeformation

namespace PatchRotation

/-! ### Algebra of segments -/

section Segments

variable (L : ℕ)

theorem two_vec (n : ℕ) : (2 : Fin n → F2) = 0 := by funext; rfl
theorem three_vec (n : ℕ) : (3 : Fin n → F2) = 1 := by funext; rfl

/-- Normalize an identity between sums of vectors over `F2`. -/
macro "f2_ring" : tactic => `(tactic| (
  ring_nf
  try simp only [two_vec, three_vec, mul_zero, mul_one, add_zero, zero_add]
  try ring_nf))

theorem vec_vseg_split {x0 y0 y1 k j m : ℕ} (hm : m = k + j) (hy : y1 = y0 + 2 * k) :
    vec L (vseg x0 y0 m) = vec L (vseg x0 y0 k) + vec L (vseg x0 y1 j) := by
  subst hm hy
  rw [vec_add]
  refine vec_ext L fun x y _ _ _ _ => ?_
  simp only [rxor, vseg]
  rw [Bool.eq_iff_iff, xor_eq_true_iff']
  simp only [decide_eq_true_eq]
  omega

theorem vec_hseg_split {x0 x1 y0 k j m : ℕ} (hm : m = k + j) (hx : x1 = x0 + 2 * k) :
    vec L (hseg x0 y0 m) = vec L (hseg x0 y0 k) + vec L (hseg x1 y0 j) := by
  subst hm hx
  rw [vec_add]
  refine vec_ext L fun x y _ _ _ _ => ?_
  simp only [rxor, hseg]
  rw [Bool.eq_iff_iff, xor_eq_true_iff']
  simp only [decide_eq_true_eq]
  omega

theorem vec_apply_eq_zero {P : Region} {i : Fin (N L)}
    (h : P (site L i).1 (site L i).2 = false) : vec L P i = 0 := by
  rw [vec_apply, h]; rfl

theorem add_apply_eq_zero {u v : Fin (N L) → F2} {i : Fin (N L)} (hu : u i = 0) (hv : v i = 0) :
    (u + v) i = 0 := by
  rw [Pi.add_apply, hu, hv, add_zero]

theorem vec_and_of_le {R P : Region}
    (h : ∀ x y, merged4 L x y = true → isQ x y = true → P x y = true → R x y = true) :
    vec L (fun x y => R x y && P x y) = vec L P :=
  vec_ext L fun x y _ _ h4 hq => by
    cases hP : P x y
    · simp
    · simp [h x y h4 hq hP]

theorem vec_and_eq_zero {R P : Region}
    (h : ∀ x y, merged4 L x y = true → isQ x y = true → P x y = true → R x y = false) :
    vec L (fun x y => R x y && P x y) = 0 :=
  vec_eq_zero L fun x y _ _ h4 hq => by
    cases hP : P x y
    · simp
    · simp [h x y h4 hq hP]

/-- **A rectangle of checks, by its four sides.** The sum of the checks of type `t` of a
rectangle inside `R` is the sum of the parts in `R` of its four sides. -/
theorem rect_mem_span {R : Region} {t : Bool} {x0 y0 kx ky xl xr yb yt : ℕ}
    (h0 : isCheck t x0 y0 = true) (hx0 : 1 ≤ x0) (hy0 : 1 ≤ y0) (hkx : 1 ≤ kx) (hky : 1 ≤ ky)
    (hR : ∀ x y, rect x0 y0 kx ky x y = true → R x y = true ∧ merged4 L x y = true)
    (hxl : xl = x0 - 1) (hxr : xr = x0 + 2 * kx - 1) (hyb : yb = y0 - 1)
    (hyt : yt = y0 + 2 * ky - 1) {u1 u2 u3 u4 : Fin (N L) → F2}
    (h1 : vec L (fun x y => R x y && vseg xl y0 ky x y) = u1)
    (h2 : vec L (fun x y => R x y && vseg xr y0 ky x y) = u2)
    (h3 : vec L (fun x y => R x y && hseg x0 yb kx x y) = u3)
    (h4 : vec L (fun x y => R x y && hseg x0 yt kx x y) = u4) :
    u1 + u2 + u3 + u4 ∈ Submodule.span F2 {w | w ∈ gensOf L R t} := by
  subst hxl hxr hyb hyt h1 h2 h3 h4
  convert rectBd_mem_span L h0 hx0 hy0 hkx hky hR using 1
  rw [vec_add, vec_add, vec_add]
  refine vec_ext L fun x y _ _ _ _ => ?_
  simp only [rxor, rectBd]
  cases R x y
  · rfl
  · cases e1 : vseg (x0 - 1) y0 ky x y <;> cases e2 : vseg (x0 + 2 * kx - 1) y0 ky x y <;>
      cases e3 : hseg x0 (y0 - 1) kx x y <;> cases e4 : hseg x0 (y0 + 2 * ky - 1) kx x y <;>
      first | rfl | (simp only [vseg, hseg, decide_eq_true_eq] at e1 e2 e3 e4; omega)

theorem contains_hline (k x0 y0 x y : ℕ) :
    ((List.range k).map fun i => (x0 + 2 * i, y0)).contains (x, y) = hseg x0 y0 k x y := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq, hseg, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨(x - x0) / 2, by omega, by omega, rfl⟩

theorem contains_vline (k x0 y0 x y : ℕ) :
    ((List.range k).map fun i => (x0, y0 + 2 * i)).contains (x, y) = vseg x0 y0 k x y := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq, vseg, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨(y - y0) / 2, by omega, rfl, by omega⟩

theorem any_adj_hline {k x0 y0 x y : ℕ}
    (h : ∀ i < k, adj (x, y) (x0 + 2 * i, y0) = false) :
    ((List.range k).map fun i => (x0 + 2 * i, y0)).any (adj (x, y)) = false := by
  simp only [List.any_eq_false, List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩
  simp [h i hi]

theorem any_adj_vline {k x0 y0 x y : ℕ}
    (h : ∀ i < k, adj (x, y) (x0, y0 + 2 * i) = false) :
    ((List.range k).map fun i => (x0, y0 + 2 * i)).any (adj (x, y)) = false := by
  simp only [List.any_eq_false, List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩
  simp [h i hi]

theorem contains_cutT (x y : ℕ) : (cutT L).contains (x, y) =
    (hseg (a L) (b L + 2 * L - 1) L x y || (x == a L - 1 && y == b L + 2 * L)) := by
  simp only [cutT, List.contains_append, contains_hline]
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp

end Segments

section Cuts

variable (L : ℕ)

theorem contains_cutR (x y : ℕ) : (cutR L).contains (x, y) =
    (vseg (a L + 2 * L - 2) (b L + 1) (L - 1) x y ||
      ((x == a L + 2 * L - 1 && y == b L + 2 * L - 2) ||
        (x == a L + 2 * L && y == b L + 2 * L - 1))) := by
  simp only [cutR, List.contains_append, contains_vline]
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp

theorem contains_cutB (x y : ℕ) : (cutB L).contains (x, y) = hseg (a L) (b L - 1) L x y :=
  contains_hline _ _ _ _ _

theorem contains_cutL (x y : ℕ) : (cutL L).contains (x, y) = vseg (a L - 2) (b L + 1) L x y :=
  contains_vline _ _ _ _ _

theorem any_cutT {x y : ℕ} (h1 : ∀ i < L, adj (x, y) (a L + 2 * i, b L + 2 * L - 1) = false)
    (h2 : adj (x, y) (a L - 1, b L + 2 * L) = false) : (cutT L).any (adj (x, y)) = false := by
  simp only [cutT, List.any_append, any_adj_hline h1, List.any_cons, h2, List.any_nil,
    Bool.or_false]

theorem any_cutR {x y : ℕ}
    (h1 : ∀ i < L - 1, adj (x, y) (a L + 2 * L - 2, b L + 1 + 2 * i) = false)
    (h2 : adj (x, y) (a L + 2 * L - 1, b L + 2 * L - 2) = false)
    (h3 : adj (x, y) (a L + 2 * L, b L + 2 * L - 1) = false) :
    (cutR L).any (adj (x, y)) = false := by
  simp only [cutR, List.any_append, any_adj_vline h1, List.any_cons, h2, h3, List.any_nil,
    Bool.or_false]

theorem any_cutB {x y : ℕ} (h : ∀ i < L, adj (x, y) (a L + 2 * i, b L - 1) = false) :
    (cutB L).any (adj (x, y)) = false :=
  any_adj_hline h

theorem any_cutL {x y : ℕ} (h : ∀ i < L, adj (x, y) (a L - 2, b L + 1 + 2 * i) = false) :
    (cutL L).any (adj (x, y)) = false :=
  any_adj_vline h

theorem cut_true_of {R : Region} {Q : List Site} {t : Bool} {x y : ℕ} (hR : R x y = true)
    (hc : Q.contains (x, y) = false)
    (ha : isCheck (!t) x y = false ∨ Q.any (adj (x, y)) = false) : cut R Q t x y = true := by
  rw [Bool.eq_false_iff, Ne, List.contains_iff_mem] at hc
  rcases ha with ha | ha <;> simp [cut, hR, hc, ha]

end Cuts

/-- The patch after the first merge, with the three other ancillas. -/
def reg2 (L : ℕ) : Region := uni (merged1 L) (uni (ancR L) (uni (ancB L) (ancL L)))
/-- The patch after the second merge, with the two other ancillas. -/
def reg4 (L : ℕ) : Region := uni (merged2 L) (uni (ancB L) (ancL L))
/-- The patch after the third merge, with the last ancilla. -/
def reg6 (L : ℕ) : Region := uni (merged3 L) (ancL L)

/-- Unfold the regions of Fig. 17.24 into linear arithmetic. -/
macro "unfold_regions" : tactic => `(tactic| (
  simp only [uni, box, patchD, ancT, seamT, ancR, seamR, ancB, seamB, ancL, seamL, start,
    merged1, merged2, merged3, merged4, emptyR, onType, hseg, vseg, isQ, isCheck, adj, listR,
    reg2, reg4, reg6, rect, ivl, contains_cutT, contains_cutR, contains_cutB, contains_cutL,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ↓reduceIte,
    Bool.false_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, Bool.not_true, beq_eq_false_iff_ne, ne_eq, Bool.not_false, or_assoc,
    or_false, false_or,
    and_true, true_and, Bool.true_eq_false, false_and, and_false, not_false_eq_true,
    not_true_eq_false] at *))

/-- Unfold the regions and call `omega`. -/
macro "region_arith" : tactic => `(tactic| (
  unfold_regions <;> simp only [a_def, b_def] at * <;> omega))



/-- Unfold the regions and prove a disjunction by trying its disjuncts with `omega`. -/
macro "region_pick" : tactic => `(tactic| (
  unfold_regions <;> simp only [a_def, b_def] at * <;> pick_disj))

/-- Prove that a site is not adjacent to (the sites of a line of) a cut. -/
macro "adj_false" : tactic => `(tactic| (
  first
    | (intro i hi
       rw [Bool.eq_false_iff]
       simp only [adj, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
       simp only [a_def, b_def] at *
       omega)
    | (rw [Bool.eq_false_iff]
       simp only [adj, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
       simp only [a_def, b_def] at *
       omega)))

/-- Prove that a sum of vectors of regions vanishes at a site of the register. -/
syntax "vanish " term:max ident ident : tactic
macro_rules
  | `(tactic| vanish $L $i $h) => `(tactic| (
    repeat' (first | apply add_apply_eq_zero | apply vec_apply_eq_zero)
    all_goals
      generalize site $L $i = p at $h:ident ⊢
      obtain ⟨x, y⟩ := p
      region_arith))

section Protocol

variable (L : ℕ)


/-- The logical representatives of a stage: `x` for `X̄` and `z` for `Z̄`. -/
def lgOf (x z : Fin (N L) → F2) : Bool → Fin (N L) → F2 := fun τ => if τ then x else z

/-- `X̄` of the data patch: `X` on the lowest row of vertical edges. -/
def X0 : Fin (N L) → F2 := vec L (hseg (a L) (b L + 1) L)
/-- `Z̄` of the data patch: `Z` on the leftmost column of vertical edges. -/
def Z0 : Fin (N L) → F2 := vec L (vseg (a L) (b L + 1) L)
/-- `Z̄` after the upper merge: continued along the seam to the rough right side. -/
def Z1 : Fin (N L) → F2 := Z0 L + vec L (hseg (a L + 1) (b L + 2 * L) L)
/-- `X̄` after the right merge: one seam qubit added. -/
def X3 : Fin (N L) → F2 := X0 L + vec L (vseg (a L + 2 * L - 1) (b L) 1)
/-- `Z̄` after the lower merge: one seam qubit added. -/
def Z5 : Fin (N L) → F2 := Z1 L + vec L (hseg (a L - 1) (b L) 1)
/-- `X̄` after the left merge: continued along the left seam. -/
def X7 : Fin (N L) → F2 := X3 L + vec L (vseg (a L - 1) (b L + 2) L)
/-- `X̄` after the upper split: the left seam string shortened by the cut qubit. -/
def X8 : Fin (N L) → F2 := X3 L + vec L (vseg (a L - 1) (b L + 2) (L - 1))
/-- `Z̄` after the upper split: moved below the cut, to the rough right side of the cross. -/
def Z8 : Fin (N L) → F2 :=
  vec L (hseg (a L - 1) (b L) 1) + vec L (vseg (a L) (b L + 1) (L - 1)) +
    vec L (hseg (a L + 1) (b L + 2 * L - 2) L) + vec L (vseg (a L + 2 * L) (b L + 2 * L - 1) 1)
/-- `X̄` after the lower split. -/
def X10 : Fin (N L) → F2 :=
  vec L (vseg (a L - 1) (b L + 2) (L - 1)) + vec L (hseg (a L) (b L + 1) (L - 1)) +
    vec L (vseg (a L + 2 * L - 3) (b L) 1)
/-- `X̄` after the right split: moved off the cut, around a vertex. -/
def X9 : Fin (N L) → F2 := X10 L + vec L (hseg (a L + 2 * L - 2) (b L - 1) 1)
/-- `Z̄` after the right split: shortened by the cut. -/
def Z9 : Fin (N L) → F2 :=
  vec L (hseg (a L - 1) (b L) 1) + vec L (vseg (a L) (b L + 1) (L - 1)) +
    vec L (hseg (a L + 1) (b L + 2 * L - 2) (L - 1))
/-- `X̄` of the rotated patch: the leftmost column of horizontal edges. -/
def Xr : Fin (N L) → F2 := vec L (vseg (a L - 1) (b L) L)
/-- `Z̄` of the rotated patch: the lowest row of horizontal edges. -/
def Zr : Fin (N L) → F2 := vec L (hseg (a L - 1) (b L) L)


theorem add_add_self_left' (u v : Fin (N L) → F2) : u + (u + v) = v := by
  rw [← add_assoc, F2.vec_add_self, zero_add]

/-- Split a hypothesis that is a disjunction into all its cases. -/
syntax "split_or " ident : tactic
macro_rules
  | `(tactic| split_or $h) =>
    `(tactic| first
      | (cases $h:ident with
          | inl $h:ident => split_or $h
          | inr $h:ident => split_or $h)
      | skip)

/-- Prove that a union of boxes is diagonally closed. -/
macro "diag_closed" : tactic => `(tactic| (
  intro x y u v hc hf _ _ _
  unfold_regions
  simp only [a_def, b_def] at *
  split_or hc <;> split_or hf <;> exact ⟨by pick_disj, by pick_disj⟩))

variable {L}

theorem merged1_diag (hL : 2 ≤ L) : DiagClosed (merged1 L) := by
  diag_closed

theorem step0 :
    SpanStep (measSingles L false (seamT L))
      (stg L (start L) (fun _ => emptyR) (lgOf L (X0 L) (Z0 L)))
      (stg L (start L) (onType false (seamT L)) (lgOf L (X0 L) (Z0 L))) :=
  spanStep_prep (fun x y _ _ h => by clear * - h; region_arith) fun i hi =>
    vec_apply_eq_zero L (by generalize site L i = p at hi ⊢; region_arith)

theorem lgOf_true (x z : Fin (N L) → F2) : lgOf L x z true = x := rfl
theorem lgOf_false (x z : Fin (N L) → F2) : lgOf L x z false = z := rfl

/-- A vector equal to its predecessor contributes nothing. -/
theorem add_self_mem (r : Round (N L)) (s : Stage (N L)) (τ : Bool) (u : Fin (N L) → F2) :
    u + u ∈ combSpan r s τ := by
  rw [F2.vec_add_self]; exact Submodule.zero_mem _

/-- Round 1: rough merge with the upper ancilla (`X` checks of `D ∪ seam ∪ T`). -/
theorem step1 (hL : 2 ≤ L) :
    SpanStep (measChecks L true (merged1 L))
      (stg L (start L) (onType false (seamT L)) (lgOf L (X0 L) (Z0 L)))
      (stg L (reg2 L) (fun _ => emptyR) (lgOf L (X0 L) (Z1 L))) := by
  refine spanStep_merge (B := seamT L) (O := uni (ancR L) (uni (ancB L) (ancL L)))
    ?h4 ?sep ((merged1_diag hL).cornerSelf true) ?OR ?OB ?qub ?disj ?chk
    (add_self_mem _ _ _ _) ?lo ?lc
  case h4 =>
    intro x y h
    simp only [uni, merged4, merged3, merged2, merged1, Bool.or_eq_true] at h ⊢
    tauto
  case sep => intro x y u v h1 h2; region_arith
  case OR =>
    intro x y h
    simp only [uni, start, Bool.or_eq_true] at h ⊢
    tauto
  case OB => intro x y u v h1 h2; region_arith
  case qub =>
    intro x y _ _
    simp only [uni, merged1, start]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true]
    tauto
  case disj => intro x y _ _ h; clear * - h; region_arith
  case chk =>
    intro x y h hc
    have hs : seamT L x y = false := by clear * - hc; region_arith
    simp only [uni, merged1, start, hs, Bool.or_eq_true, Bool.false_eq_true] at h ⊢
    tauto
  case lo =>
    rw [show (!true) = false from rfl, lgOf_false, lgOf_false, Z1, add_add_self_left']
    exact ex_le_combSpan _ _ _ _ _ (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
  case lc =>
    rintro ⟨x, y⟩ hc hct
    dsimp only at hc hct
    have hM1 : ∀ u v, merged1 L u v = true → merged4 L u v = true := by
      intro u v h
      simp only [uni, merged4, merged3, merged2, merged1, Bool.or_eq_true] at h ⊢
      tauto
    have hM4 : ∀ u v, merged1 L u v = true → isQ u v = true → merged4 L u v = true :=
      fun u v h _ => hM1 u v h
    obtain ⟨hx, hy, -, -⟩ := merged4_bounds (hM1 x y hc)
    rw [show (!true) = false from rfl, lgOf_false, Z1, Z0, add_dotProduct,
      vseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith),
      hseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith)]
    clear hM4 hM1
    unfold_regions
    ind_omega

theorem merged2_diag (hL : 2 ≤ L) : DiagClosed (merged2 L) := by
  diag_closed

theorem merged3_diag (hL : 2 ≤ L) : DiagClosed (merged3 L) := by
  intro x y u v hc hf hq hd1 hd2
  have ha := a_def L
  have hb := b_def L
  simp only [merged3, merged2, merged1, uni, patchD, seamT, ancT, seamR, ancR, seamB,
    ancB, box, isQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_eq_false_iff_ne, ne_eq, or_assoc] at hc hf hq ⊢
  rcases hc with hc | hc | hc | hc | hc | hc | hc <;>
  rcases hf with hf | hf | hf | hf | hf | hf | hf <;>
  exact ⟨by pick_disj, by pick_disj⟩

theorem merged4_diag (hL : 2 ≤ L) : DiagClosed (merged4 L) := by
  intro x y u v hc hf hq hd1 hd2
  have ha := a_def L
  have hb := b_def L
  simp only [merged4, merged3, merged2, merged1, uni, patchD, seamT, ancT, seamR, ancR, seamB,
    ancB, seamL, ancL, box, isQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_eq_false_iff_ne, ne_eq, or_assoc] at hc hf hq ⊢
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf <;>
  exact ⟨by pick_disj, by pick_disj⟩

theorem merged2_le (x y : ℕ) (h : merged2 L x y = true) : merged4 L x y = true := by
  simp only [uni, merged4, merged3, merged2, Bool.or_eq_true] at h ⊢
  tauto

theorem merged3_le (x y : ℕ) (h : merged3 L x y = true) : merged4 L x y = true := by
  simp only [uni, merged4, merged3, Bool.or_eq_true] at h ⊢
  tauto

/-- Round 2: prepare the right seam in the `X` basis. -/
theorem step2 :
    SpanStep (measSingles L true (seamR L))
      (stg L (reg2 L) (fun _ => emptyR) (lgOf L (X0 L) (Z1 L)))
      (stg L (reg2 L) (onType true (seamR L)) (lgOf L (X0 L) (Z1 L))) :=
  spanStep_prep (fun x y _ _ h => by clear * - h; region_arith) fun i hi => by
    rw [Bool.not_true, lgOf_false, Z1, Z0]
    vanish L i hi

/-- Round 3: smooth merge with the right ancilla (`Z` checks of `D ∪ T ∪ seam ∪ R`). -/
theorem step3 (hL : 2 ≤ L) :
    SpanStep (measChecks L false (merged2 L))
      (stg L (reg2 L) (onType true (seamR L)) (lgOf L (X0 L) (Z1 L)))
      (stg L (reg4 L) (fun _ => emptyR) (lgOf L (X3 L) (Z1 L))) := by
  refine spanStep_merge (B := seamR L) (O := uni (ancB L) (ancL L))
    ?h4 ?sep ((merged2_diag hL).cornerSelf false) ?OR ?OB ?qub ?disj ?chk
    (add_self_mem _ _ _ _) ?lo ?lc
  case h4 =>
    intro x y h
    simp only [uni, merged4, merged3, merged2, merged1, Bool.or_eq_true] at h ⊢
    tauto
  case sep => intro x y u v h1 h2; region_arith
  case OR =>
    intro x y h
    simp only [uni, reg2, Bool.or_eq_true] at h ⊢
    tauto
  case OB => intro x y u v h1 h2; region_arith
  case qub =>
    intro x y _ _
    simp only [uni, merged2, reg2]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true]
    tauto
  case disj => intro x y _ _ h; clear * - h; region_arith
  case chk =>
    intro x y h hc
    have hs : seamR L x y = false := by clear * - hc; region_arith
    simp only [uni, merged2, reg2, hs, Bool.or_eq_true, Bool.false_eq_true] at h ⊢
    tauto
  case lo =>
    rw [Bool.not_false, lgOf_true, lgOf_true, X3, add_add_self_left']
    exact ex_le_combSpan _ _ _ _ _ (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
  case lc =>
    rintro ⟨x, y⟩ hc hct
    dsimp only at hc hct
    have hM4 : ∀ u v, merged2 L u v = true → isQ u v = true → merged4 L u v = true :=
      fun u v h _ => merged2_le u v h
    obtain ⟨hx, hy, -, -⟩ := merged4_bounds (merged2_le x y hc)
    rw [Bool.not_false, lgOf_true, X3, X0, add_dotProduct,
      hseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith),
      vseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith)]
    clear hM4
    unfold_regions
    ind_omega

/-- Round 4: prepare the lower seam in the `Z` basis. -/
theorem step4 :
    SpanStep (measSingles L false (seamB L))
      (stg L (reg4 L) (fun _ => emptyR) (lgOf L (X3 L) (Z1 L)))
      (stg L (reg4 L) (onType false (seamB L)) (lgOf L (X3 L) (Z1 L))) :=
  spanStep_prep (fun x y _ _ h => by clear * - h; region_arith) fun i hi => by
    rw [Bool.not_false, lgOf_true, X3, X0]
    vanish L i hi

/-- Round 5: rough merge with the lower ancilla (`X` checks of `D ∪ T ∪ R ∪ seam ∪ B`). -/
theorem step5 (hL : 2 ≤ L) :
    SpanStep (measChecks L true (merged3 L))
      (stg L (reg4 L) (onType false (seamB L)) (lgOf L (X3 L) (Z1 L)))
      (stg L (reg6 L) (fun _ => emptyR) (lgOf L (X3 L) (Z5 L))) := by
  refine spanStep_merge (B := seamB L) (O := ancL L)
    ?h4 ?sep ((merged3_diag hL).cornerSelf true) ?OR ?OB ?qub ?disj ?chk
    (add_self_mem _ _ _ _) ?lo ?lc
  case h4 =>
    intro x y h
    simp only [uni, merged4, merged3, merged2, merged1, Bool.or_eq_true] at h ⊢
    tauto
  case sep => intro x y u v h1 h2; region_arith
  case OR =>
    intro x y h
    simp only [uni, reg4, Bool.or_eq_true] at h ⊢
    tauto
  case OB => intro x y u v h1 h2; region_arith
  case qub =>
    intro x y _ _
    simp only [uni, merged3, reg4]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true]
    tauto
  case disj => intro x y _ _ h; clear * - h; region_arith
  case chk =>
    intro x y h hc
    have hs : seamB L x y = false := by clear * - hc; region_arith
    simp only [uni, merged3, reg4, hs, Bool.or_eq_true, Bool.false_eq_true] at h ⊢
    tauto
  case lo =>
    rw [Bool.not_true, lgOf_false, lgOf_false, Z5, add_add_self_left']
    exact ex_le_combSpan _ _ _ _ _ (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
  case lc =>
    rintro ⟨x, y⟩ hc hct
    dsimp only at hc hct
    have hM4 : ∀ u v, merged3 L u v = true → isQ u v = true → merged4 L u v = true :=
      fun u v h _ => merged3_le u v h
    obtain ⟨hx, hy, -, -⟩ := merged4_bounds (merged3_le x y hc)
    rw [Bool.not_true, lgOf_false, Z5, Z1, Z0, add_dotProduct, add_dotProduct,
      vseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith),
      hseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith),
      hseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
        (by clear * - hct; region_arith)]
    clear hM4
    unfold_regions
    ind_omega

/-- Round 6: prepare the left seam in the `X` basis. -/
theorem step6 :
    SpanStep (measSingles L true (seamL L))
      (stg L (reg6 L) (fun _ => emptyR) (lgOf L (X3 L) (Z5 L)))
      (stg L (reg6 L) (onType true (seamL L)) (lgOf L (X3 L) (Z5 L))) :=
  spanStep_prep (fun x y _ _ h => by clear * - h; region_arith) fun i hi => by
    rw [Bool.not_true, lgOf_false, Z5, Z1, Z0]
    vanish L i hi

theorem uni_emptyR (R : Region) : uni R emptyR = R := by
  funext x y
  simp [uni, emptyR]

/-- Round 7: smooth merge with the left ancilla (`Z` checks of the whole cross). -/
theorem step7 (hL : 2 ≤ L) :
    SpanStep (measChecks L false (merged4 L))
      (stg L (reg6 L) (onType true (seamL L)) (lgOf L (X3 L) (Z5 L)))
      (stg L (merged4 L) (fun _ => emptyR) (lgOf L (X7 L) (Z5 L))) := by
  have key : SpanStep (measChecks L false (merged4 L))
      (stg L (reg6 L) (onType true (seamL L)) (lgOf L (X3 L) (Z5 L)))
      (stg L (uni (merged4 L) emptyR) (fun _ => emptyR) (lgOf L (X7 L) (Z5 L))) := by
    refine spanStep_merge (B := seamL L) (O := emptyR)
      ?h4 ?sep ((merged4_diag hL).cornerSelf false) ?OR ?OB ?qub ?disj ?chk
      (add_self_mem _ _ _ _) ?lo ?lc
    case h4 => intro x y h; simpa [uni_emptyR] using h
    case sep => intro x y u v _ h2; simp [emptyR] at h2
    case OR => intro x y h; simp [emptyR] at h
    case OB => intro x y u v h1 _; simp [emptyR] at h1
    case qub =>
      intro x y _ _
      simp only [merged4, reg6, uni]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true]
      tauto
    case disj => intro x y _ _ h; clear * - h; region_arith
    case chk =>
      intro x y h hc
      have hs : seamL L x y = false := by clear * - hc; region_arith
      simp only [uni, merged4, reg6, hs, Bool.or_eq_true, Bool.false_eq_true] at h ⊢
      tauto
    case lo =>
      rw [Bool.not_false, lgOf_true, lgOf_true, X7, add_add_self_left']
      exact ex_le_combSpan _ _ _ _ _ (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
    case lc =>
      rintro ⟨x, y⟩ hc hct
      dsimp only at hc hct
      have hM4 : ∀ u v, merged4 L u v = true → isQ u v = true → merged4 L u v = true :=
        fun u v h _ => h
      obtain ⟨hx, hy, -, -⟩ := merged4_bounds hc
      rw [Bool.not_false, lgOf_true, X7, X3, X0, add_dotProduct, add_dotProduct,
        hseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
          (by clear * - hct; region_arith),
        vseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
          (by clear * - hct; region_arith),
        vseg_dot_checkSupp L hx hy hM4 (fun u v h => by clear hc hct hM4; region_arith)
        (by clear hc hct hM4; simp only [a_def, b_def]; omega)
          (by clear * - hct; region_arith)]
      clear hM4
      unfold_regions
      ind_omega
  rwa [uni_emptyR] at key

/-- Close a small goal of linear arithmetic in `a L`, `b L` and `L`. -/
macro "ab_omega" : tactic => `(tactic| ((try simp only [a_def, b_def] at *) <;> omega))

/-- Region facts for the qubits of the split patches. -/
macro "split_q" : tactic => `(tactic| (
  intro x y h4 hq h
  simp only [split4, split3, split2, split1, cut_qubit hq, h4, Bool.true_and]
  clear h4
  region_arith))

/-- Region facts for the qubits of the split patches that were cut off. -/
macro "split_q0" : tactic => `(tactic| (
  intro x y h4 hq h
  simp only [split4, split3, split2, split1, cut_qubit hq, h4, Bool.true_and,
    Bool.and_eq_false_iff, Bool.not_eq_false']
  clear h4
  region_pick))

theorem rect8_le (hL : 2 ≤ L) {x y : ℕ}
    (h : rect (a L + 1) (b L + 2 * L - 1) L 1 x y = true) : merged4 L x y = true := by
  rcases Nat.lt_or_ge x (a L + 2 * L - 1) with hx | hx <;> region_pick

/-- Round 8: smooth split along the upper cut (`X` on `cutT`). -/
theorem step8 (hL : 2 ≤ L) :
    SpanStep (measSingles L true (listR (cutT L)))
      (stg L (merged4 L) (fun _ => emptyR) (lgOf L (X7 L) (Z5 L)))
      (stg L (split1 L) (fun _ => emptyR) (lgOf L (X8 L) (Z8 L))) := by
  refine spanStep_split ?lt ?lo ?lc
  case lt =>
    have e : X7 L + X8 L = vec L (vseg (a L - 1) (b L + 2 * L) 1) := by
      rw [X7, X8, vec_vseg_split L (x0 := a L - 1) (y0 := b L + 2) (m := L) (k := L - 1)
        (j := 1) (y1 := b L + 2 * L) (by omega) (by omega)]
      f2_ring
    rw [lgOf_true, lgOf_true, e]
    exact meas_le_combSpan (measSingles L true (listR (cutT L))) _
      (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
  case lo =>
    have e : Z5 L + Z8 L = vec L (vseg (a L) (b L + 2 * L - 1) 1) +
        vec L (vseg (a L + 2 * L) (b L + 2 * L - 1) 1) +
        vec L (hseg (a L + 1) (b L + 2 * L - 2) L) + vec L (hseg (a L + 1) (b L + 2 * L) L) := by
      rw [Z5, Z1, Z0, Z8, vec_vseg_split L (x0 := a L) (y0 := b L + 1) (m := L) (k := L - 1)
        (j := 1) (y1 := b L + 2 * L - 1) (by omega) (by omega)]
      f2_ring
    rw [Bool.not_true, lgOf_false, lgOf_false, e]
    refine gens_le_combSpan _ _ _ _ _ (rect_mem_span L (t := false) (x0 := a L + 1)
      (y0 := b L + 2 * L - 1) (kx := L) (ky := 1) (xl := a L) (xr := a L + 2 * L)
      (yb := b L + 2 * L - 2) (yt := b L + 2 * L) (by region_arith) (by ab_omega)
      (by ab_omega) (by omega) le_rfl (fun x y h => ⟨rect8_le hL h, rect8_le hL h⟩)
      (by omega) (by omega) (by omega) (by ab_omega) ?_ ?_ ?_ ?_) <;>
    exact vec_and_of_le L fun x y h4 _ _ => h4
  case lc =>
    intro i hi
    rw [Bool.not_true, lgOf_false, Z8]
    vanish L i hi

/-- Round 9: rough split along the right cut (`Z` on `cutR`). -/
theorem step9 (hL : 2 ≤ L) :
    SpanStep (measSingles L false (listR (cutR L)))
      (stg L (split1 L) (fun _ => emptyR) (lgOf L (X8 L) (Z8 L)))
      (stg L (split2 L) (fun _ => emptyR) (lgOf L (X9 L) (Z9 L))) := by
  refine spanStep_split ?lt ?lo ?lc
  case lt =>
    have e : Z8 L + Z9 L = vec L (hseg (a L + 2 * L - 1) (b L + 2 * L - 2) 1) +
        vec L (vseg (a L + 2 * L) (b L + 2 * L - 1) 1) := by
      rw [Z8, Z9, vec_hseg_split L (x0 := a L + 1) (y0 := b L + 2 * L - 2) (m := L)
        (k := L - 1) (j := 1) (x1 := a L + 2 * L - 1) (by omega) (by omega)]
      f2_ring
    rw [lgOf_false, lgOf_false, e]
    exact add_mem
      (meas_le_combSpan (measSingles L false (listR (cutR L))) _
        (vec_mem_span_singlesOf fun x y _ _ h => by region_arith))
      (meas_le_combSpan (measSingles L false (listR (cutR L))) _
        (vec_mem_span_singlesOf fun x y _ _ h => by region_arith))
  case lo =>
    have e : X8 L + X9 L = vec L (vseg (a L + 2 * L - 3) (b L) 1) +
        vec L (vseg (a L + 2 * L - 1) (b L) 1) + vec L (hseg (a L + 2 * L - 2) (b L - 1) 1) +
        vec L (hseg (a L + 2 * L - 2) (b L + 1) 1) := by
      rw [X8, X3, X0, X9, X10, vec_hseg_split L (x0 := a L) (y0 := b L + 1) (m := L)
        (k := L - 1) (j := 1) (x1 := a L + 2 * L - 2) (by omega) (by omega)]
      f2_ring
    rw [Bool.not_false, lgOf_true, lgOf_true, e]
    refine gens_le_combSpan _ _ _ _ _ (rect_mem_span L (t := true) (x0 := a L + 2 * L - 2)
      (y0 := b L) (kx := 1) (ky := 1) (xl := a L + 2 * L - 3) (xr := a L + 2 * L - 1)
      (yb := b L - 1) (yt := b L + 1) (by region_arith) (by ab_omega) (by ab_omega) le_rfl
      le_rfl (fun x y h => ⟨cut_true_of (by region_pick) (by region_arith)
        (Or.inl (by region_arith)), by region_pick⟩)
      (by ab_omega) (by ab_omega) rfl rfl ?_ ?_ ?_ ?_) <;>
    exact vec_and_of_le L (by split_q)
  case lc =>
    intro i hi
    rw [Bool.not_false, lgOf_true, X9, X10]
    vanish L i hi

/-- Round 10: smooth split along the lower cut (`X` on `cutB`). -/
theorem step10 :
    SpanStep (measSingles L true (listR (cutB L)))
      (stg L (split2 L) (fun _ => emptyR) (lgOf L (X9 L) (Z9 L)))
      (stg L (split3 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L))) := by
  refine spanStep_split ?lt (add_self_mem _ _ _ _) ?lc
  case lt =>
    have e : X9 L + X10 L = vec L (hseg (a L + 2 * L - 2) (b L - 1) 1) := by
      rw [X9]
      f2_ring
    rw [lgOf_true, lgOf_true, e]
    exact meas_le_combSpan (measSingles L true (listR (cutB L))) _
      (vec_mem_span_singlesOf fun x y _ _ h => by region_arith)
  case lc =>
    intro i hi
    rw [Bool.not_true, lgOf_false, Z9]
    vanish L i hi

/-- Round 11: rough split along the left cut (`Z` on `cutL`). -/
theorem step11 :
    SpanStep (measSingles L false (listR (cutL L)))
      (stg L (split3 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L)))
      (stg L (split4 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L))) := by
  refine spanStep_split (add_self_mem _ _ _ _) (add_self_mem _ _ _ _) ?lc
  intro i hi
  rw [Bool.not_false, lgOf_true, X10]
  vanish L i hi

/-- Round 12: move the logical representatives to the left and lower sides of the rotated
patch (no measurement). -/
theorem step12 (hL : 2 ≤ L) :
    SpanStep (⟨true, []⟩ : Round (N L))
      (stg L (split4 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L)))
      (stg L (split4 L) (fun _ => emptyR) (lgOf L (Xr L) (Zr L))) := by
  refine spanStep_relabel fun τ => ?_
  cases τ
  · have e : Z9 L + Zr L = vec L (vseg (a L) (b L + 1) (L - 1)) + 0 +
        vec L (hseg (a L + 1) (b L) (L - 1)) +
        vec L (hseg (a L + 1) (b L + 2 * L - 2) (L - 1)) := by
      rw [Z9, Zr, vec_hseg_split L (x0 := a L - 1) (y0 := b L) (m := L) (k := 1)
        (j := L - 1) (x1 := a L + 1) (by omega) (by ab_omega)]
      f2_ring
    rw [lgOf_false, lgOf_false, e]
    refine rect_mem_span L (t := false) (x0 := a L + 1) (y0 := b L + 1) (kx := L - 1)
      (ky := L - 1) (xl := a L) (xr := a L + 2 * L - 2) (yb := b L) (yt := b L + 2 * L - 2)
      (by region_arith) (by ab_omega) (by ab_omega) (by omega) (by omega)
      (fun x y h => ?_) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · simp only [rect, ivl, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨cut_true_of (cut_true_of (cut_true_of (cut_true_of (by region_pick)
        (by region_arith) (Or.inr (any_cutT L (by adj_false) (by adj_false))))
        (by region_arith) (Or.inl (by region_arith))) (by region_arith)
        (Or.inr (any_cutB L (by adj_false)))) (by region_arith) (Or.inl (by region_arith)),
        by region_pick⟩
    · exact vec_and_of_le L (by split_q)
    · exact vec_and_eq_zero L (by split_q0)
    · exact vec_and_of_le L (by split_q)
    · exact vec_and_of_le L (by split_q)
  · have e : X10 L + Xr L = vec L (vseg (a L - 1) (b L) 1) +
        vec L (vseg (a L + 2 * L - 3) (b L) 1) + 0 +
        vec L (hseg (a L) (b L + 1) (L - 1)) := by
      rw [X10, Xr, vec_vseg_split L (x0 := a L - 1) (y0 := b L) (m := L) (k := 1)
        (j := L - 1) (y1 := b L + 2) (by omega) (by omega)]
      f2_ring
    rw [lgOf_true, lgOf_true, e]
    refine rect_mem_span L (t := true) (x0 := a L) (y0 := b L) (kx := L - 1)
      (ky := 1) (xl := a L - 1) (xr := a L + 2 * L - 3) (yb := b L - 1) (yt := b L + 1)
      (by region_arith) (by ab_omega) (by ab_omega) (by omega) le_rfl
      (fun x y h => ?_) rfl (by omega) rfl (by ab_omega) ?_ ?_ ?_ ?_
    · simp only [rect, ivl, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨cut_true_of (cut_true_of (cut_true_of (cut_true_of (by region_pick)
        (by region_arith) (Or.inl (by region_arith)))
        (by region_arith) (Or.inr (any_cutR L (by adj_false) (by adj_false) (by adj_false))))
        (by region_arith) (Or.inl (by region_arith))) (by region_arith)
        (Or.inr (any_cutL L (by adj_false))), by region_pick⟩
    · exact vec_and_of_le L (by split_q)
    · exact vec_and_of_le L (by split_q)
    · exact vec_and_eq_zero L (by split_q0)
    · exact vec_and_of_le L (by split_q)

end Protocol

/-! ### The whole rotation -/

section Rotation

variable (L : ℕ)

/-- The initial stage: the data patch and the four ancillas (all their checks), with the
logical operators `X̄_D` (lowest row of vertical edges) and `Z̄_D` (leftmost column). -/
def stageD : Stage (N L) := stg L (start L) (fun _ => emptyR) (lgOf L (X0 L) (Z0 L))

/-- The final stage: the checks of the region left after the four splits (the rotated patch
and the four split-off pieces), with the logical operators `X̄_rot` (leftmost column of
horizontal edges) and `Z̄_rot` (lowest row of horizontal edges). -/
def stageRot : Stage (N L) := stg L (split4 L) (fun _ => emptyR) (lgOf L (Xr L) (Zr L))

/-- The rounds of the rotation of Fig. 17.24 for patch size `L`, with the stage after each:
prepare a seam, merge, four times (`T`, `R`, `B`, `L`, alternating rough and smooth), then
split along the four cuts, and finally move the logical representatives. -/
def rotRounds : List (Round (N L) × Stage (N L)) :=
  [(measSingles L false (seamT L),
      stg L (start L) (onType false (seamT L)) (lgOf L (X0 L) (Z0 L))),
    (measChecks L true (merged1 L), stg L (reg2 L) (fun _ => emptyR) (lgOf L (X0 L) (Z1 L))),
    (measSingles L true (seamR L),
      stg L (reg2 L) (onType true (seamR L)) (lgOf L (X0 L) (Z1 L))),
    (measChecks L false (merged2 L), stg L (reg4 L) (fun _ => emptyR) (lgOf L (X3 L) (Z1 L))),
    (measSingles L false (seamB L),
      stg L (reg4 L) (onType false (seamB L)) (lgOf L (X3 L) (Z1 L))),
    (measChecks L true (merged3 L), stg L (reg6 L) (fun _ => emptyR) (lgOf L (X3 L) (Z5 L))),
    (measSingles L true (seamL L),
      stg L (reg6 L) (onType true (seamL L)) (lgOf L (X3 L) (Z5 L))),
    (measChecks L false (merged4 L),
      stg L (merged4 L) (fun _ => emptyR) (lgOf L (X7 L) (Z5 L))),
    (measSingles L true (listR (cutT L)),
      stg L (split1 L) (fun _ => emptyR) (lgOf L (X8 L) (Z8 L))),
    (measSingles L false (listR (cutR L)),
      stg L (split2 L) (fun _ => emptyR) (lgOf L (X9 L) (Z9 L))),
    (measSingles L true (listR (cutB L)),
      stg L (split3 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L))),
    (measSingles L false (listR (cutL L)),
      stg L (split4 L) (fun _ => emptyR) (lgOf L (X10 L) (Z9 L))),
    (⟨true, []⟩, stageRot L)]

/-- **Every round of the rotation is certified, for every `L ≥ 2`.** -/
theorem spanOK_rotRounds {L : ℕ} (hL : 2 ≤ L) : SpanOK (stageD L) (rotRounds L) :=
  ⟨step0, step1 hL, step2, step3 hL, step4, step5 hL, step6, step7 hL, step8 hL, step9 hL,
    step10, step11, step12 hL, trivial⟩

theorem lastStage_rotRounds : lastStage (stageD L) (rotRounds L) = stageRot L := rfl

/-- The rotation as a protocol (with chosen certificates). -/
noncomputable def rotProto : Protocol (N L) := spanProtocol (stageD L) (rotRounds L)

/-- The branch of the rotation for the outcome words `o i` of its rounds. -/
noncomputable def rotBranchL (o : ℕ → ℕ → F2) : Matrix (Fin (N L) → F2) (Fin (N L) → F2) ℂ :=
  protoBranch (rotProto L) o

theorem stageD_gens (τ : Bool) : (stageD L).gens τ = gensOf L (start L) τ := by
  simp [stageD, stg]

theorem stageRot_gens (τ : Bool) : (stageRot L).gens τ = gensOf L (split4 L) τ := by
  simp [stageRot, stg]

/-- The data patch's `X̄` is `X` on the sites `xBarD`. -/
theorem X0_eq : X0 L = vec L (listR (xBarD L)) := by
  unfold X0
  congr 1
  funext x y
  exact (contains_hline _ _ _ _ _).symm

/-- The data patch's `Z̄` is `Z` on the sites `zBarD`. -/
theorem Z0_eq : Z0 L = vec L (listR (zBarD L)) := by
  unfold Z0
  congr 1
  funext x y
  exact (contains_vline _ _ _ _ _).symm

/-- The rotated patch's `X̄` is `X` on the sites `xBarRot`. -/
theorem Xr_eq : Xr L = vec L (listR (xBarRot L)) := by
  unfold Xr
  congr 1
  funext x y
  exact (contains_vline _ _ _ _ _).symm

/-- The rotated patch's `Z̄` is `Z` on the sites `zBarRot`. -/
theorem Zr_eq : Zr L = vec L (listR (zBarRot L)) := by
  unfold Zr
  congr 1
  funext x y
  exact (contains_hline _ _ _ _ _).symm

/-- Two regions meeting in exactly one qubit of the register have dot product `1`. -/
theorem vec_dot_vec_eq_one {P Q : Region} {p : Site} (hp : p ∈ gq L)
    (h : ∀ x y, merged4 L x y = true → isQ x y = true →
      ((P x y && Q x y) = true ↔ (x, y) = p)) :
    vec L P ⬝ᵥ vec L Q = 1 := by
  obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 hp
  have hs : site L ⟨k, hk⟩ = p := hkp
  have key : ∀ j, (P (site L j).1 (site L j).2 && Q (site L j).1 (site L j).2) = true ↔
      j = ⟨k, hk⟩ := by
    intro j
    obtain ⟨-, -, h4, hq⟩ := (mem_gq L).1 (site_mem L j)
    rw [h _ _ h4 hq, ← hs]
    exact ⟨fun e => site_injective L e, fun e => by rw [e]⟩
  simp only [dotProduct, vec_apply, ind_and]
  rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by
    rw [show (P (site L j).1 (site L j).2 && Q (site L j).1 (site L j).2) = false from
      Bool.eq_false_iff.2 fun e => hj ((key j).1 e)]
    rfl) (by simp)]
  rw [(key _).2 rfl]
  rfl

/-- The logical operators of the data patch anticommute: they meet in one qubit. -/
theorem X0_dot_Z0 (hL : 1 ≤ L) : X0 L ⬝ᵥ Z0 L = 1 :=
  vec_dot_vec_eq_one L (p := (a L, b L + 1))
    (mem_gq_of_merged4 L (by region_pick) (by region_arith)) fun x y _ _ => by
    simp only [hseg, vseg, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    omega

/-- The logical operators of the rotated patch anticommute: they meet in one qubit. -/
theorem Xr_dot_Zr (hL : 1 ≤ L) : Xr L ⬝ᵥ Zr L = 1 :=
  vec_dot_vec_eq_one L (p := (a L - 1, b L))
    (mem_gq_of_merged4 L (by region_pick) (by region_arith)) fun x y _ _ => by
    simp only [hseg, vseg, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    omega

/-- The logical operators of the rotated patch lie in the rotated patch. -/
theorem Xr_Zr_support (x y : ℕ) (hL : 1 ≤ L) :
    (vseg (a L - 1) (b L) L x y = true → patchDRot L x y = true) ∧
      (hseg (a L - 1) (b L) L x y = true → patchDRot L x y = true) := by
  constructor <;> intro h <;> simp only [patchDRot] <;> region_arith

variable {L}

/-- **Patch rotation (Fig. 17.24) for every patch size `L ≥ 2`.** Start with any state of the
data patch and the four ancillas, with any signs `σ` of their checks. For every record of
outcomes `o` there are signs `σ'` of the checks of the final region (the rotated patch and
the split-off pieces) and two frame bits, determined by `σ` and `o` alone, such that the output
lies in the final code with the signs `σ'`, and the logical operators of the rotated patch
act on the output as the original ones act on the input: `X̄_rot ∘ B = ± B ∘ X̄_D` (the
vertical `X` string `xBarRot` for the horizontal one `xBarD`) and `Z̄_rot ∘ B = ± B ∘ Z̄_D` (the
horizontal `Z` string `zBarRot` for the vertical one `zBarD`). -/
theorem rotation_allL (hL : 2 ≤ L) (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N L) → F2) → ℂ,
      InStage (stageD L) σ ψ →
        InStage (stageRot L) σ' (rotBranchL L o *ᵥ ψ) ∧
        op true (vec L (listR (xBarRot L))) *ᵥ (rotBranchL L o *ᵥ ψ) =
          F2.sign ℂ (ε true) • (rotBranchL L o *ᵥ (op true (vec L (listR (xBarD L))) *ᵥ ψ)) ∧
        op false (vec L (listR (zBarRot L))) *ᵥ (rotBranchL L o *ᵥ ψ) =
          F2.sign ℂ (ε false) • (rotBranchL L o *ᵥ (op false (vec L (listR (zBarD L))) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (protocolOK_spanProtocol _ _ (spanOK_rotRounds hL)) σ o
  rw [finalStage_spanProtocol, lastStage_rotRounds] at h
  rw [← X0_eq, ← Z0_eq, ← Xr_eq, ← Zr_eq]
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2 true, (h ψ hψ).2 false⟩⟩

/-- Every nonzero input has a surviving branch of the rotation, so `rotation_allL` describes
the actual output. -/
theorem rotation_allL_nonvacuous {ψ : (Fin (N L) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, rotBranchL L o *ᵥ ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hψ

/-- **The surface-code Hadamard (§17.3.4) for every patch size `L ≥ 2`.** Apply the
transversal Hadamard after the rotation; equivalently (first conjunct), the transversal
Hadamard followed by the rotation with `X` and `Z` exchanged in every round. On every branch,
the output is stabilized by the Hadamard images of the checks of the final region (whose data
part, the rotated patch, is the original patch translated by half a cell with `X` and `Z`
exchanged, `patchDRot_translate`), and the logical operators act as a logical Hadamard: the
output `Z̄` (on the `xBarRot` sites) acts as the input `X̄`, and the output `X̄` (on the
`zBarRot` sites) as the input `Z̄`, up to frame signs. -/
theorem hadamard_allL (hL : 2 ≤ L) (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    had (N L) * rotBranchL L o = protoBranch (swapTypes (rotProto L)) o * had (N L) ∧
      ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N L) → F2) → ℂ,
        InStage (stageD L) σ ψ →
          (∀ τ, Stab (!τ) ((stageRot L).gens τ) (σ' τ) (had (N L) *ᵥ (rotBranchL L o *ᵥ ψ))) ∧
          op false (vec L (listR (xBarRot L))) *ᵥ (had (N L) *ᵥ (rotBranchL L o *ᵥ ψ)) =
            F2.sign ℂ (ε true) • (had (N L) *ᵥ (rotBranchL L o *ᵥ
              (op true (vec L (listR (xBarD L))) *ᵥ ψ))) ∧
          op true (vec L (listR (zBarRot L))) *ᵥ (had (N L) *ᵥ (rotBranchL L o *ᵥ ψ)) =
            F2.sign ℂ (ε false) • (had (N L) *ᵥ (rotBranchL L o *ᵥ
              (op false (vec L (listR (zBarD L))) *ᵥ ψ))) := by
  refine ⟨had_mul_protoBranch _ o, ?_⟩
  obtain ⟨σ', ε, h⟩ := rotation_allL hL σ o
  have conj (τ : Bool) (v : Fin (N L) → F2) (φ : (Fin (N L) → F2) → ℂ) :
      op (!τ) v *ᵥ (had (N L) *ᵥ φ) = had (N L) *ᵥ (op τ v *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, had_mul_op]
  refine ⟨σ', ε, fun ψ hψ => ⟨fun τ j hj => ?_, ?_, ?_⟩⟩
  · rw [conj, (h ψ hψ).1 τ j hj, Matrix.mulVec_smul]
  · rw [show false = !true from rfl, conj, (h ψ hψ).2.1, Matrix.mulVec_smul]
  · rw [show true = !false from rfl, conj, (h ψ hψ).2.2, Matrix.mulVec_smul]

end Rotation

end PatchRotation
