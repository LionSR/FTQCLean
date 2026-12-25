/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Gadget
import FTQCLean.Stabilizer.OctagonCode.Distance

/-!
# Cultivation on the octagon codes with the data in the plane

The data qubits of the octagon code `OctagonCode.code k` sit in the plane as the vertices of the
`4.8.8` lattice, scaled by `8`: the octagon `(a, b)` has its centre at `(8 a, 8 b)` and its qubits
at `(±1, ±4)` and `(±4, ±1)` from it; the square of the unit cell `(x, y)` has its centre at
`(8 x + 4, 8 y + 4)` and its qubits at `(±3, 0)` and `(0, ±3)` from it
(`VerifiedCat.octPos`).

The check of a face is the template `VerifiedCat.octTmpl` (`28` cat qubits, `11` parities a round)
or `VerifiedCat.sqTmpl` (`13` cat qubits, `7` parities) placed at its centre: every two-qubit gate
acts on neighbours of the square grid and every qubit it uses lies within `4` of the centre in
each coordinate. The check of `M = ∏ U_q X_q U_q†` on all the qubits has a cat qubit next to each
data qubit, so that its coupling gates act on neighbours, but its cat grows and its parities run
between the cat qubits of data qubits that are far apart: it is the one non-local part.

## Main statements

* `VerifiedCat.octTmpl_valid`, `VerifiedCat.octTmpl_local`, `VerifiedCat.sqTmpl_valid`,
  `VerifiedCat.sqTmpl_local`: the templates, checked by `decide`.
* `VerifiedCat.octPos_injective`, `VerifiedCat.faceFits`: the layout, and the data qubits of each
  face at the offsets of its template.
* `VerifiedCat.faceCheck_sites`: the qubits of a face check are at distinct points.
* `VerifiedCat.octagon_plane_cultivation`.

## What is not proved

The check of `M` is not local: its cat grows by CNOT gates between the cat qubits of data qubits
numbered consecutively by `Fintype.equivFin`, and its parities join those cat qubits, which may be
far apart. Only its coupling gates are between neighbours. The checks use `2 k + 1` rounds of
parities each, as the fault-free round argument needs. The acceptance probability is not bounded.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

instance (p q : ℤ × ℤ) : Decidable (GridAdj p q) := inferInstanceAs (Decidable (_ = _))

instance (ρ : ℤ) (p : ℤ × ℤ) : Decidable (InBox ρ p) := inferInstanceAs (Decidable (_ ∧ _))

/-! ### The templates

Found by a small search and checked here by `decide`. -/

/-- The cat qubits of the octagon template. -/
def octCat : List (ℤ × ℤ) :=
  [(-2, 0), (-2, 1), (-2, 2), (-2, 3), (-1, 3), (-1, 0), (-1, -1), (-1, -2), (-1, -3), (0, 3),
    (1, 3), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (5, -2), (5, -1), (-3, 1), (-4, 1),
    (-4, 0), (-4, -1), (-5, -1), (1, -3), (-3, -1), (3, -1), (6, -2), (-2, -2), (1, -1), (-5, 1),
    (3, -3), (-3, 3), (5, -3), (0, 2), (-4, 2), (0, 0), (-4, -2)]

/-- The parents in the growth of the cat. -/
def octPar : List ℕ :=
  [0, 0, 1, 2, 3, 0, 5, 6, 7, 4, 9, 7, 11, 12, 13, 14, 15, 16, 1, 18, 19, 20, 21, 12, 21, 14, 16,
    7, 12, 19, 14, 3, 16, 9, 19, 5, 21]

/-- The offsets of the data qubits coupled to the cat qubits. -/
def octSl : List (Option (ℤ × ℤ)) :=
  [none, none, none, none, some (-1, 4), none, none, none, some (-1, -4), none, some (1, 4), none,
    none, none, none, none, none, some (5, 0), none, none, none, none, some (-5, 0), some (1, -4),
    some (-3, 0), some (3, 0), none, none, none, none, none, none, none, none, none, none, none]

/-- The offsets of the data qubits of an octagon. -/
def octSlots : List (ℤ × ℤ) :=
  [(1, 4), (-1, 4), (1, -4), (-1, -4), (3, 0), (-3, 0), (5, 0), (-5, 0)]

/-- The parities: their ends and their ancillas. -/
def octPA : List ℕ := [10, 33, 33, 35, 6, 35, 28, 25, 17, 24, 36, 26, 32, 30, 23, 8]
def octPB : List ℕ := [33, 4, 35, 6, 24, 28, 25, 17, 26, 36, 22, 32, 30, 23, 8, 27]
def octAnc : List (ℤ × ℤ) :=
  [(1, 2), (-1, 2), (0, 1), (0, -1), (-2, -1), (1, 0), (2, -1), (4, -1), (6, -1), (-3, -2),
    (-5, -2), (6, -3), (4, -3), (2, -3), (0, -3), (-2, -3)]

/-- The template of the check of an octagon: `37` cat qubits, `16` parities a round. -/
def octTmpl : Tmpl where
  N := 37
  tpos k := octCat.getD k 0
  par k := octPar.getD k 0
  sl k := octSl.getD k none
  P := 16
  pa p := octPA.getD p 0
  pb p := octPB.getD p 0
  apos p := octAnc.getD p 0

/-- The cat qubits of the square template. -/
def sqCat : List (ℤ × ℤ) :=
  [(-1, 0), (0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (-1, -1), (-1, -2), (-1, -3), (2, 0),
    (-2, 0), (0, -2), (2, 2), (1, -1)]

def sqPar : List ℕ := [0, 0, 1, 2, 3, 4, 0, 6, 7, 2, 0, 7, 4, 2]

def sqSl : List (Option (ℤ × ℤ)) :=
  [none, none, none, none, none, some (1, 4), none, none, some (-1, -4), some (3, 0),
    some (-3, 0), none, none, none]

/-- The offsets of the data qubits of a square. -/
def sqSlots : List (ℤ × ℤ) := [(-3, 0), (3, 0), (-1, -4), (1, 4)]

def sqPA : List ℕ := [10, 6, 11, 11, 13, 9, 12]
def sqPB : List ℕ := [6, 11, 8, 13, 9, 12, 5]
def sqAnc : List (ℤ × ℤ) := [(-2, -1), (0, -1), (0, -3), (1, -2), (2, -1), (2, 1), (2, 3)]

/-- The template of the check of a square: `14` cat qubits, `7` parities a round. -/
def sqTmpl : Tmpl where
  N := 14
  tpos k := sqCat.getD k 0
  par k := sqPar.getD k 0
  sl k := sqSl.getD k none
  P := 7
  pa p := sqPA.getD p 0
  pb p := sqPB.getD p 0
  apos p := sqAnc.getD p 0

theorem octTmpl_valid : octTmpl.Valid where
  pos := by decide
  par_lt := by decide
  sl_inj := by decide
  pa_lt := by decide
  pb_lt := by decide
  tree := by decide
  teeth := by decide

theorem octTmpl_local : octTmpl.Local where
  grow := by decide
  tooth := by decide
  anc := by decide

theorem octTmpl_box : octTmpl.Box 6 where
  cat := by decide
  data := by decide
  anc := by decide

theorem sqTmpl_valid : sqTmpl.Valid where
  pos := by decide
  par_lt := by decide
  sl_inj := by decide
  pa_lt := by decide
  pb_lt := by decide
  tree := by decide
  teeth := by decide

theorem sqTmpl_local : sqTmpl.Local where
  grow := by decide
  tooth := by decide
  anc := by decide

theorem sqTmpl_box : sqTmpl.Box 4 where
  cat := by decide
  data := by decide
  anc := by decide

theorem octSlots_mem : ∀ o ∈ octSlots, ∃ k < octTmpl.N, octTmpl.sl k = some o := by decide

theorem sqSlots_mem : ∀ o ∈ sqSlots, ∃ k < sqTmpl.N, sqTmpl.sl k = some o := by decide

/-! ### The data qubits in the plane -/

section Plane

variable {k : ℕ}

/-- **The position of a data qubit.** The qubit on the side of the unit cell `p = (x, y)` between
its corners `diag p m` and `anti p n`: the left side at `(8 x + 1, 8 y + 4)`, the right side at
`(8 x + 7, 8 y + 4)`, the bottom at `(8 x + 3, 8 y)`, the top at `(8 x + 5, 8 y + 8)`; the qubit
`i` of the base at `(8 i + 5, 0)`. All the data qubits are on the rows `4 j`, at odd abscissae,
which is what the check of `M` uses. -/
def octPos : Qubit k → ℤ × ℤ
  | .inl i => (8 * (i : ℤ) + 5, 0)
  | .inr (p, m, n) =>
    (8 * (p.val.1 : ℤ) + (if m then (if n then 5 else 7) else (if n then 1 else 3)),
      8 * (p.val.2 : ℤ) + (if m then (if n then 8 else 4) else (if n then 4 else 0)))

theorem octPos_injective : Function.Injective (octPos (k := k)) := by
  rintro (i | ⟨⟨⟨a, b⟩, hp⟩, m, n⟩) (i' | ⟨⟨⟨a', b'⟩, hp'⟩, m', n'⟩) h <;>
    simp only [octPos, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · cases m' <;> cases n' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · cases m <;> cases n <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · cases m <;> cases n <;> cases m' <;> cases n' <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      first
      | omega
      | (obtain ⟨h1, h2⟩ := h
         obtain rfl : a = a' := by omega
         obtain rfl : b = b' := by omega
         rfl)

/-- The number of bridges: enough for every template. -/
def octNB (k : ℕ) : ℕ := Fintype.card (Qubit k) + 37

/-- The layout of the octagon code. -/
def octLayout (k : ℕ) : Layout (Qubit k) (Fin (octNB k)) where
  dpos := octPos
  dpos_inj := octPos_injective
  bj j := ⟨j % octNB k, Nat.mod_lt _ (by unfold octNB; omega)⟩
  NB := octNB k
  bj_inj a ha b hb h := by
    simp only [Fin.mk.injEq] at h
    rwa [Nat.mod_eq_of_lt (Set.mem_Iio.1 ha), Nat.mod_eq_of_lt (Set.mem_Iio.1 hb)] at h

/-- The template of a face. -/
def faceTmpl : Face k → Tmpl
  | .inl _ => sqTmpl
  | .inr _ => octTmpl

/-- The centre of a face. -/
def faceCentre : Face k → ℤ × ℤ
  | .inl p => (8 * (p.val.1 : ℤ) + 4, 8 * (p.val.2 : ℤ) + 4)
  | .inr o => (8 * (o.val.1 : ℤ), 8 * (o.val.2 : ℤ))

theorem faceTmpl_valid (f : Face k) : (faceTmpl f).Valid := by
  cases f
  exacts [sqTmpl_valid, octTmpl_valid]

theorem faceTmpl_local (f : Face k) : (faceTmpl f).Local := by
  cases f
  exacts [sqTmpl_local, octTmpl_local]

theorem faceTmpl_box (f : Face k) : (faceTmpl f).Box 6 := by
  cases f
  · exact ⟨fun j hj => ⟨(sqTmpl_box.cat j hj).1.trans (by norm_num),
      (sqTmpl_box.cat j hj).2.trans (by norm_num)⟩,
      fun j hj o ho => ⟨(sqTmpl_box.data j hj o ho).1.trans (by norm_num),
      (sqTmpl_box.data j hj o ho).2.trans (by norm_num)⟩,
      fun p hp => ⟨(sqTmpl_box.anc p hp).1.trans (by norm_num),
      (sqTmpl_box.anc p hp).2.trans (by norm_num)⟩⟩
  · exact octTmpl_box

theorem faceTmpl_N_le (f : Face k) : (faceTmpl f).N ≤ (octLayout k).NB := by
  change _ ≤ Fintype.card (Qubit k) + 37
  cases f <;> simp [faceTmpl, sqTmpl, octTmpl]

theorem sq_slot {p : Sq k} {q : Qubit k} (hq : sqRow p q = 1) :
    octPos q - faceCentre (.inl p : Face k) ∈ sqSlots := by
  rcases q with i | ⟨p', m, n⟩
  · simp [sqRow] at hq
  · have : p' = p := by
      by_contra h
      simp [sqRow, h] at hq
    subst this
    cases m <;> cases n <;> simp [octPos, faceCentre, sqSlots]

theorem oct_slot {o : Oct k} {q : Qubit k} (hq : octRow o.val q = 1) :
    octPos q - faceCentre (.inr o : Face k) ∈ octSlots := by
  obtain ⟨⟨a, b⟩, ho⟩ := o
  rcases q with i | ⟨⟨⟨x, y⟩, hp⟩, m, n⟩
  · simp only [octRow, eqv] at hq
    split_ifs at hq with h1 h2 h2
    · simp only [Prod.mk.injEq] at h1 h2; omega
    · simp only [Prod.mk.injEq] at h1
      simp [octPos, faceCentre, octSlots, h1.1, h1.2]
    · simp only [Prod.mk.injEq] at h2
      simp only [octPos, faceCentre, octSlots, h2.1, h2.2]
      push_cast
      simp
      omega
    · simp at hq
  · simp only [octRow, eqv] at hq
    split_ifs at hq with h1 h2 h2
    · simp at hq
    · cases m <;> cases n <;> simp only [OctagonCode.diag, Prod.mk.injEq, Bool.false_eq_true,
        ↓reduceIte] at h1 <;> simp [octPos, faceCentre, octSlots, h1.1, h1.2] <;> omega
    · cases m <;> cases n <;> simp only [anti, Prod.mk.injEq, Bool.false_eq_true,
        ↓reduceIte] at h2 <;> simp [octPos, faceCentre, octSlots, h2.1, h2.2] <;> omega
    · simp at hq

/-- **The data qubits of a face are at the offsets of its template.** -/
theorem faceFits (f : Face k) :
    Fits (octLayout k) (faceTmpl f) (faceCentre f) (faceSupp (check k) f) := by
  intro q hq
  have hq' : check k f q = 1 := by simpa [faceSupp] using hq
  rcases f with p | o
  · exact sqSlots_mem _ (sq_slot hq')
  · exact octSlots_mem _ (oct_slot hq')

end Plane

/-! ### The qubits of a face check are at distinct points -/

section Sites

variable {k : ℕ}

/-- The points near the centre of a square where no data qubit is. -/
abbrev ClearSq (x : ℤ × ℤ) : Prop := |x.1| ≤ 2 ∧ |x.2| ≤ 3

/-- The points near the centre of an octagon where no data qubit is. -/
abbrev ClearOct (x : ℤ × ℤ) : Prop :=
  |x.1| ≤ 6 ∧ |x.2| ≤ 3 ∧ ¬ (x.2 = 0 ∧ (x.1 = 3 ∨ x.1 = -3 ∨ x.1 = 5 ∨ x.1 = -5))

/-- The points near the centre of a face where no data qubit is. -/
def Clear : Face k → ℤ × ℤ → Prop
  | .inl _ => ClearSq
  | .inr _ => ClearOct

theorem face_far (f : Face k) (q : Qubit k) {x : ℤ × ℤ} (hx : Clear f x) :
    octPos q ≠ faceCentre f + x := by
  obtain ⟨x1, x2⟩ := x
  intro h
  rcases f with ⟨⟨a, b⟩, hp⟩ | ⟨⟨a, b⟩, ho⟩ <;> rcases q with i | ⟨⟨⟨x, y⟩, hq⟩, m, n⟩ <;>
    simp only [Clear, ClearSq, ClearOct, abs_le] at hx
  · simp only [octPos, faceCentre, Prod.mk_add_mk, Prod.mk.injEq] at h; omega
  · cases m <;> cases n <;>
      simp only [octPos, faceCentre, Prod.mk_add_mk, Prod.mk.injEq, Bool.false_eq_true,
        ↓reduceIte] at h <;> omega
  · simp only [octPos, faceCentre, Prod.mk_add_mk, Prod.mk.injEq] at h; omega
  · cases m <;> cases n <;>
      simp only [octPos, faceCentre, Prod.mk_add_mk, Prod.mk.injEq, Bool.false_eq_true,
        ↓reduceIte] at h <;> omega

theorem octTmpl_inner : (∀ j < octTmpl.N, ClearOct (octTmpl.tpos j)) ∧
    ∀ p < octTmpl.P, ClearOct (octTmpl.apos p) := by decide

theorem sqTmpl_inner : (∀ j < sqTmpl.N, ClearSq (sqTmpl.tpos j)) ∧
    ∀ p < sqTmpl.P, ClearSq (sqTmpl.apos p) := by decide

theorem octTmpl_inj : (∀ j < octTmpl.N, ∀ j' < octTmpl.N, octTmpl.tpos j = octTmpl.tpos j' →
    j = j') ∧ (∀ p < octTmpl.P, ∀ p' < octTmpl.P, octTmpl.apos p = octTmpl.apos p' → p = p') ∧
    ∀ j < octTmpl.N, ∀ p < octTmpl.P, octTmpl.tpos j ≠ octTmpl.apos p := by decide

theorem sqTmpl_inj : (∀ j < sqTmpl.N, ∀ j' < sqTmpl.N, sqTmpl.tpos j = sqTmpl.tpos j' →
    j = j') ∧ (∀ p < sqTmpl.P, ∀ p' < sqTmpl.P, sqTmpl.apos p = sqTmpl.apos p' → p = p') ∧
    ∀ j < sqTmpl.N, ∀ p < sqTmpl.P, sqTmpl.tpos j ≠ sqTmpl.apos p := by decide

theorem faceTmpl_inner (f : Face k) :
    (∀ j < (faceTmpl f).N, Clear f ((faceTmpl f).tpos j)) ∧
      ∀ p < (faceTmpl f).P, Clear f ((faceTmpl f).apos p) := by
  cases f
  exacts [sqTmpl_inner, octTmpl_inner]

theorem faceTmpl_inj (f : Face k) :
    (∀ j < (faceTmpl f).N, ∀ j' < (faceTmpl f).N, (faceTmpl f).tpos j = (faceTmpl f).tpos j' →
      j = j') ∧ (∀ p < (faceTmpl f).P, ∀ p' < (faceTmpl f).P,
        (faceTmpl f).apos p = (faceTmpl f).apos p' → p = p') ∧
      ∀ j < (faceTmpl f).N, ∀ p < (faceTmpl f).P, (faceTmpl f).tpos j ≠ (faceTmpl f).apos p := by
  cases f
  exacts [sqTmpl_inj, octTmpl_inj]

end Sites

end VerifiedCat
