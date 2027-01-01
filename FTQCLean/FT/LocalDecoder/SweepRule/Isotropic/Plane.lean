/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Probability
import Mathlib.Tactic.IntervalCases

/-!
# The isotropic local rule of Dennis, Kitaev, Landahl and Preskill, and errors in one plane

E. Dennis, A. Kitaev, A. Landahl and J. Preskill, arXiv:quant-ph/0110143, Section X.B, propose this
rule for the four-dimensional toric code: on a set of faces without common edges, flip a face if 3
or 4 of its edges are marked, flip it with probability 1/2 if 2 are marked, and never otherwise.

* `errors`: the process with this rule, for any sequence `F` of classes of faces. `Γ` is the set of
  coins that say "flip", `Φ` the set of faults. All syndromes are correct.
* `chain`, `run`: errors in one coordinate plane, and their process, with a set `H` of hits.
* `used`: the faults of an adversary who uses a hit only to create an error in the plane.
* `errors_used`: with these faults the errors stay in the plane and follow `run`.

The proof on paper is in `docs/research/surface-memory/dklp_no_threshold.md`, Sections 1 and 2.
-/

open Finset

namespace SweepRule.Isotropic

open SweepRule.Dim hiding errors

variable {d L T : ℕ}

/-! ### The rule -/

/-- The number of marked edges of a face, for the syndrome `s`. -/
def marked (s : Cell d L → F2) (c : Cell d L) : ℕ :=
  ∑ i ∈ c.2, ((if s (c.1, c.2.erase i) = 0 then 0 else 1) +
    if s (c.1 + e i, c.2.erase i) = 0 then 0 else 1)

/-- The rule: flip for 3 or 4 marked edges, and for 2 if the coin says so. -/
def Flips (coin : Prop) (n : ℕ) : Prop := 3 ≤ n ∨ n = 2 ∧ coin

/-- The location `(t, c)` is in the set. -/
def At (Φ : Finset (Loc T d L)) (t : ℕ) (c : Cell d L) : Prop := ∃ h : t < T, (⟨t, h⟩, c) ∈ Φ

open Classical in
/-- **The errors after `t` steps.** In the step `t` the rule is applied to the faces in `F t`, with
the correct syndrome and the coins `Γ`, and then there are the new errors of `Φ`. -/
noncomputable def errors (F : ℕ → Finset (Cell d L)) (Γ Φ : Finset (Loc T d L)) :
    ℕ → Cell d L → F2
  | 0 => 0
  | t + 1 => fun c => errors F Γ Φ t c + (if c ∈ F t ∧ #c.2 = 2 ∧
      Flips (At Γ t c) (marked (boundary (errors F Γ Φ t)) c) then 1 else 0) + newErrors Φ t c

/-! ### One plane -/

/-- The faces of a coordinate plane. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- The face of the plane at `x`. -/
def face (x : Site L) : Cell 4 L := (![x.1, x.2, 0, 0], {0, 1})

theorem face_injective : Function.Injective (face (L := L)) := fun x y h => by
  have h1 := congrArg Prod.fst h
  exact Prod.ext (congrFun h1 0) (congrFun h1 1)

open Classical in
/-- The errors on the faces `A` of the plane. -/
noncomputable def chain (A : Finset (Site L)) (c : Cell 4 L) : F2 :=
  if ∃ x ∈ A, face x = c then 1 else 0

open Classical in
/-- The number of the four neighbours of `x` in `A`. -/
noncomputable def nb (A : Finset (Site L)) (x : Site L) : ℕ :=
  (if (x.1 + 1, x.2) ∈ A then 1 else 0) + (if (x.1 - 1, x.2) ∈ A then 1 else 0) +
    (if (x.1, x.2 + 1) ∈ A then 1 else 0) + if (x.1, x.2 - 1) ∈ A then 1 else 0

/-- The new value of a face of the plane: `a` is the old value, `n` the number of neighbours with
errors, `g` the coin and `h` the hit. -/
def New (a : Prop) (n : ℕ) (g h : Prop) : Prop := 3 ≤ n ∨ n = 2 ∧ (a ↔ ¬ g) ∨ h

open Classical in
/-- One step in the plane, for the class `D`. -/
noncomputable def step [NeZero L] (D : Finset (Site L)) (g h : Site L → Prop)
    (A : Finset (Site L)) : Finset (Site L) :=
  univ.filter fun x => if x ∈ D then New (x ∈ A) (nb A x) (g x) (h x) else x ∈ A

open Classical in
/-- The faces of the plane in the class `F t`. -/
noncomputable def cls [NeZero L] (F : ℕ → Finset (Cell 4 L)) (t : ℕ) : Finset (Site L) :=
  univ.filter fun x => face x ∈ F t

/-- The process in the plane. -/
noncomputable def run [NeZero L] (F : ℕ → Finset (Cell 4 L)) (Γ H : Finset (Loc T 4 L)) :
    ℕ → Finset (Site L)
  | 0 => ∅
  | t + 1 => step (cls F t) (fun x => At Γ t (face x)) (fun x => At H t (face x)) (run F Γ H t)

/-- The face at `l` is in the plane, was just updated, and has no error after the rule. -/
def Free [NeZero L] (F : ℕ → Finset (Cell 4 L)) (Γ H : Finset (Loc T 4 L)) (l : Loc T 4 L) : Prop :=
  ∃ x ∈ cls F l.1, face x = l.2 ∧
    ¬ New (x ∈ run F Γ H l.1) (nb (run F Γ H l.1) x) (At Γ l.1 (face x)) False

/-- **The faults of the adversary**: the hits on faces of the plane that were just updated and have
no error after the rule. -/
noncomputable def used [NeZero L] (F : ℕ → Finset (Cell 4 L)) (Γ H : Finset (Loc T 4 L)) :
    Finset (Loc T 4 L) :=
  haveI : DecidablePred (Free F Γ H) := Classical.decPred _
  H.filter (Free F Γ H)

theorem used_subset [NeZero L] (F : ℕ → Finset (Cell 4 L)) (Γ H : Finset (Loc T 4 L)) :
    used F Γ H ⊆ H := @filter_subset _ _ (Classical.decPred _) _

/-! ### The syndrome of errors in the plane -/

theorem chain_face (A : Finset (Site L)) (x : Site L) [Decidable (x ∈ A)] :
    chain A (face x) = if x ∈ A then 1 else 0 :=
  if_congr ⟨fun ⟨_, hy, h⟩ => face_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩ rfl rfl

theorem chain_of_dirs (A : Finset (Site L)) {c : Cell 4 L} (h : c.2 ≠ {0, 1}) : chain A c = 0 :=
  ite_eq_right fun ⟨_, _, hx⟩ => h (congrArg Prod.snd hx).symm

theorem chain_of_pos (A : Finset (Site L)) {c : Cell 4 L} (h : ¬ (c.1 2 = 0 ∧ c.1 3 = 0)) :
    chain A c = 0 :=
  ite_eq_right fun ⟨x, _, hx⟩ => h (by rw [← hx]; exact ⟨rfl, rfl⟩)

theorem boundary_chain (A : Finset (Site L)) (v : Vertex 4 L) :
    boundary (chain A) (v, {0}) = chain A (v, {0, 1}) + chain A (v - e 1, {0, 1}) ∧
    boundary (chain A) (v, {1}) = chain A (v, {0, 1}) + chain A (v - e 0, {0, 1}) ∧
    boundary (chain A) (v, {2}) = 0 ∧ boundary (chain A) (v, {3}) = 0 := by
  have h : ∀ (i j : Fin 4) (w : Vertex 4 L), (insert j {i} : Finset (Fin 4)) ≠ {0, 1} →
      chain A (w, insert j {i}) = 0 := fun i j w hij => chain_of_dirs A hij
  have c0 : ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} := by decide
  have c1 : ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} := by decide
  have c2 : ({2}ᶜ : Finset (Fin 4)) = {0, 1, 3} := by decide
  have c3 : ({3}ᶜ : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h10 : (insert 1 {0} : Finset (Fin 4)) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [boundary, c0, c1, c2, c3]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h _ 2 _ (by decide),
      h _ 2 _ (by decide), h _ 3 _ (by decide), h _ 3 _ (by decide), h10]
    simp
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h _ 2 _ (by decide),
      h _ 2 _ (by decide), h _ 3 _ (by decide), h _ 3 _ (by decide)]
    simp
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h _ 0 _ (by decide),
      h _ 0 _ (by decide), h _ 1 _ (by decide), h _ 1 _ (by decide), h _ 3 _ (by decide),
      h _ 3 _ (by decide)]
    simp
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h _ 0 _ (by decide),
      h _ 0 _ (by decide), h _ 1 _ (by decide), h _ 1 _ (by decide), h _ 2 _ (by decide),
      h _ 2 _ (by decide)]
    simp

theorem pos_of_chain {A : Finset (Site L)} {c : Cell 4 L} (h : chain A c ≠ 0) :
    c.1 2 = 0 ∧ c.1 3 = 0 := by
  by_contra h'
  exact h (chain_of_pos A h')

/-- A marked edge lies in the plane. -/
theorem pos_of_boundary {A : Finset (Site L)} {v : Vertex 4 L} {i : Fin 4}
    (h : boundary (chain A) (v, {i}) ≠ 0) : (i = 0 ∨ i = 1) ∧ v 2 = 0 ∧ v 3 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := boundary_chain A v
  have key : ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      chain A (v, {0, 1}) + chain A (v - e j, {0, 1}) ≠ 0 → v 2 = 0 ∧ v 3 = 0 := by
    intro j hj hne
    by_cases h4 : chain A (v, {0, 1}) = 0
    · rw [h4, zero_add] at hne
      have h5 := pos_of_chain hne
      rcases hj with rfl | rfl <;> simpa [e] using h5
    · exact pos_of_chain h4
  fin_cases i
  · exact ⟨.inl rfl, key 1 (.inr rfl) (h0 ▸ h)⟩
  · exact ⟨.inr rfl, key 0 (.inl rfl) (h1 ▸ h)⟩
  · exact absurd h2 h
  · exact absurd h3 h

/-- **A face outside the plane has at most one marked edge.** -/
theorem marked_le_one (hL : 2 ≤ L) (A : Finset (Site L)) {c : Cell 4 L} (hc : #c.2 = 2)
    (h : ∀ x, face x ≠ c) : marked (boundary (chain A)) c ≤ 1 := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨v, S⟩ := c
  have hS : ∀ S : Finset (Fin 4), #S = 2 → ∃ i j, i ≠ j ∧ S = {i, j} ∧ (j = 2 ∨ j = 3) ∨
      S = {0, 1} := by decide
  obtain ⟨i, j, ⟨hij, rfl, hj⟩ | rfl⟩ := hS S hc
  · -- the edges in the direction `j`, and one of the two in the direction `i`, are not marked
    have hz : ∀ w, boundary (chain A) (w, {j}) = 0 := fun w => by
      by_contra h1
      rcases (pos_of_boundary h1).1 with rfl | rfl <;> revert hj <;> decide
    have e1 : ({i, j} : Finset (Fin 4)).erase i = {j} := by
      rw [erase_insert (by simpa using hij)]
    have e2 : ({i, j} : Finset (Fin 4)).erase j = {i} := by
      rw [pair_comm, erase_insert (by simpa using hij.symm)]
    unfold marked
    dsimp only
    rw [sum_pair hij, e1, e2, hz, hz]
    by_cases h1 : boundary (chain A) (v, {i}) = 0
    · rw [h1]
      simp only [ite_true, zero_add]
      split_ifs
      · norm_num
      · norm_num
    · have h2 : boundary (chain A) (v + e j, {i}) = 0 := by
        by_contra h3
        have h4 := (pos_of_boundary h1).2
        have h5 := (pos_of_boundary h3).2
        rcases hj with rfl | rfl
        · simp [e, h4.1] at h5
        · simp [e, h4.2] at h5
      rw [h2]
      simp only [ite_true, zero_add]
      split_ifs
      norm_num
  · have hv : ¬ (v 2 = 0 ∧ v 3 = 0) := fun h1 => h (v 0, v 1) <| Prod.ext (funext fun k => by
      fin_cases k
      exacts [rfl, rfl, h1.1.symm, h1.2.symm]) rfl
    have hz : ∀ (w : Vertex 4 L) (k : Fin 4), w 2 = v 2 → w 3 = v 3 →
        boundary (chain A) (w, {k}) = 0 := fun w k h2 h3 => by
      by_contra h1
      have := (pos_of_boundary h1).2
      rw [h2, h3] at this
      exact hv this
    have e1 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
    have e2 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
    unfold marked
    dsimp only
    rw [sum_pair (by decide), e1, e2, hz v _ rfl rfl, hz v _ rfl rfl,
      hz _ _ (by simp [e]) (by simp [e]), hz _ _ (by simp [e]) (by simp [e])]
    simp

open Classical in
/-- **A face of the plane** has `n` marked edges without an error and `4 - n` with one, where `n` is
the number of neighbours with errors. -/
theorem marked_face (A : Finset (Site L)) (x : Site L) :
    marked (boundary (chain A)) (face x) = if x ∈ A then 4 - nb A x else nb A x := by
  have f : ∀ y : Site L, chain A ((face y).1, {0, 1}) = if y ∈ A then 1 else 0 :=
    fun y => chain_face A y
  have m0 : (face x).1 - e 0 = (face (x.1 - 1, x.2)).1 := by
    funext k; fin_cases k <;> simp [face, e]
  have m1 : (face x).1 - e 1 = (face (x.1, x.2 - 1)).1 := by
    funext k; fin_cases k <;> simp [face, e]
  have p0 : (face x).1 + e 0 = (face (x.1 + 1, x.2)).1 := by
    funext k; fin_cases k <;> simp [face, e]
  have p1 : (face x).1 + e 1 = (face (x.1, x.2 + 1)).1 := by
    funext k; fin_cases k <;> simp [face, e]
  have e1 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
  have e2 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
  have hs : (face x).2 = {0, 1} := rfl
  unfold marked
  rw [hs, sum_pair (by decide), e1, e2, (boundary_chain A _).2.1, (boundary_chain A _).2.1,
    (boundary_chain A _).1, (boundary_chain A _).1, add_sub_cancel_right, add_sub_cancel_right,
    m0, m1, p0, p1, f, f, f, f, f]
  have k1 : ∀ (q : Prop) [Decidable q], (if (1 : F2) + (if q then 1 else 0) = 0 then 0 else 1) =
      if q then 0 else 1 := fun q _ => by
    by_cases hq : q
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left (by decide)]
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right (by decide)]
  have k2 : ∀ (q : Prop) [Decidable q], (if (if q then 1 else 0) + (1 : F2) = 0 then 0 else 1) =
      if q then 0 else 1 := fun q _ => by simpa only [add_comm] using k1 q
  have k3 : ∀ (q : Prop) [Decidable q], (if (0 : F2) + (if q then 1 else 0) = 0 then 0 else 1) =
      if q then 1 else 0 := fun q _ => by
    by_cases hq : q
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_right (by decide)]
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_left (by decide)]
  have k4 : ∀ (q : Prop) [Decidable q], (if (if q then 1 else 0) + (0 : F2) = 0 then 0 else 1) =
      if q then 1 else 0 := fun q _ => by simpa only [add_comm] using k3 q
  unfold nb
  by_cases h : x ∈ A <;> simp only [h, ite_true, ite_false, k1, k2, k3, k4] <;> split_ifs <;> rfl

/-! ### The errors stay in the plane -/

theorem newErrors_apply {Φ : Finset (Loc T d L)} {t : ℕ} {c : Cell d L} (hc : #c.2 = 2)
    [Decidable (At Φ t c)] : newErrors Φ t c = if At Φ t c then 1 else 0 :=
  if_congr ⟨And.right, fun h => ⟨hc, h⟩⟩ rfl rfl

theorem at_used [NeZero L] {F : ℕ → Finset (Cell 4 L)} {Γ H : Finset (Loc T 4 L)} {t : ℕ}
    {c : Cell 4 L} : At (used F Γ H) t c ↔ At H t c ∧ ∃ x ∈ cls F t, face x = c ∧
      ¬ New (x ∈ run F Γ H t) (nb (run F Γ H t) x) (At Γ t (face x)) False := by
  classical
  constructor
  · rintro ⟨ht, h⟩
    have h := mem_filter.1 h
    exact ⟨⟨ht, h.1⟩, h.2⟩
  · rintro ⟨⟨ht, h⟩, h'⟩
    exact ⟨ht, mem_filter.2 ⟨h, h'⟩⟩

theorem nb_le (A : Finset (Site L)) (x : Site L) : nb A x ≤ 4 := by
  unfold nb
  split_ifs <;> simp

/-- **With the faults of the adversary the errors are always in the plane and follow `run`.** -/
theorem errors_used [NeZero L] (hL : 2 ≤ L) (F : ℕ → Finset (Cell 4 L))
    (Γ H : Finset (Loc T 4 L)) (t : ℕ) :
    errors F Γ (used F Γ H) t = chain (run F Γ H t) := by
  classical
  induction t with
  | zero =>
    funext c
    exact (ite_eq_right fun ⟨x, hx, _⟩ => absurd hx (notMem_empty x)).symm
  | succ t ih =>
    funext c
    rw [errors, ih]
    dsimp only
    by_cases hx : ∃ x, face x = c
    · obtain ⟨x, rfl⟩ := hx
      have hcls : face x ∈ F t ↔ x ∈ cls F t := by simp [cls]
      have hu : At (used F Γ H) t (face x) ↔ At H t (face x) ∧ x ∈ cls F t ∧
          ¬ New (x ∈ run F Γ H t) (nb (run F Γ H t) x) (At Γ t (face x)) False := by
        rw [at_used]
        refine and_congr_right' ⟨fun ⟨y, hy, h, h'⟩ => ?_, fun h => ⟨x, h.1, rfl, h.2⟩⟩
        obtain rfl := face_injective h
        exact ⟨hy, h'⟩
      have hn := nb_le (run F Γ H t) x
      rw [newErrors_apply (by rfl), marked_face, chain_face, chain_face, run, step]
      simp only [hu, hcls, mem_filter, mem_univ, true_and]
      generalize nb (run F Γ H t) x = n at *
      have h2 : #(face x).2 = 2 := rfl
      have h11 : (1 : F2) + 1 = 0 := by decide
      simp only [h2, true_and, Flips, New]
      by_cases ha : x ∈ run F Γ H t <;> by_cases hD : x ∈ cls F t <;>
        by_cases hg : At Γ t (face x) <;> by_cases hh : At H t (face x) <;>
        interval_cases n <;> simp [ha, hD, hg, hh, h11]
    · have hx' : ∀ x, face x ≠ c := fun x h => hx ⟨x, h⟩
      have h0 : ∀ A, chain A c = 0 := fun A => ite_eq_right fun ⟨x, _, h⟩ => hx' x h
      have h1 : newErrors (used F Γ H) t c = 0 :=
        ite_eq_right fun h => by
          obtain ⟨-, x, -, h, -⟩ := at_used.1 h.2
          exact hx' x h
      rw [h0, h0, h1, zero_add, add_zero]
      refine ite_eq_right fun ⟨_, h2, h3⟩ => ?_
      have := marked_le_one hL (run F Γ H t) h2 hx'
      rcases h3 with h3 | ⟨h3, -⟩ <;> omega

end SweepRule.Isotropic
