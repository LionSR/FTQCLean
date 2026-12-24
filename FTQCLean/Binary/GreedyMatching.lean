/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.ClusterParity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The greedy matching decoder corrects `Ω(d ^ log_3 2)` errors

The greedy decoder repeatedly takes a shortest walk joining two unmatched defects, or an
unmatched defect to the boundary, adds it to the correction and removes the matched defects. Ties
and the choice of the shortest walk are arbitrary. The detector graph is any finite multigraph
`ends : E → V × V` with a set `O` of open (boundary) vertices.

* `Decodes ends O z C`: some run of the greedy decoder on the syndrome of `z` returns `C`.
* `Strand`: the sets of errors that hold together a defect-to-defect strand of errors and jumps.
* `exists_strand_of_fail`: if greedy fails, the error contains such a set `S` with
  `d ≤ 4 |S| ^ log_2 3`, and `d ≤ 2 |S| ^ log_2 3` if there is no open vertex.
* `rpow_le_card_of_fail`, `rpow_le_card_of_fail_closed`: so greedy corrects every error of weight
  less than `(d/4) ^ log_3 2`, and less than `(d/2) ^ log_3 2` without boundary.
* `exists_decodes`: greedy always has a complete run.

## The argument

Follow the strands of the residual error between unmatched defects. A jump joining two strands is
at most as long as each of them, because both ends of each strand were available. If strands with
`m` and `n` errors have length at most `m ^ β` and `n ^ β`, where `β = log_2 3`, the new strand has
length at most `m ^ β + n ^ β + min (m ^ β) (n ^ β) ≤ (m + n) ^ β` (`gpow_add_le`). A jump to the
boundary lengthens a strand without adding errors, at most doubling it; this happens at most
twice, which is the reason for the constant `4`. It cannot be replaced by `2`: on the planar
code of distance `4` a single error can have its two defects matched to opposite boundaries (this
example is not formalized).

## Comparison with the sources

J. R. Wootton, *A simple decoder for topological codes*, arXiv:1310.2393, Entropy 17, 1946 (2015),
Section "Minimum requirements for logical errors", introduced this decoder for the planar code and
argued that the least weight of a failing error is `(c L) ^ log_3 2` with `1/4 ≤ c ≤ 1/2`, up to
`O(1)`. The exponent and the constants `1/4`, `1/2` are thus from that paper. The argument there
treats clusters built uniformly from equal parts and calls the general case clear; here is a
complete proof, for every detector graph and every way to break ties.

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 3, prove a logical error rate `(p/p_th)^Ω(d^η)` for the greedy decoder
with an unspecified `η > 0`, and describe failing errors with the exponent `log_3 2` in Methods.

Without boundary, and up to the constant, the statement about the weight of the error should also
follow from the bound of Reingold and Tarjan, *On a greedy heuristic for complete matching*,
SIAM J. Comput. 10, 676 (1981), on the length of a greedy matching.

The probabilistic statement is in `FTQCLean/FT/Counting/GreedyTail.lean`.
-/

open Finset Peeling

namespace GreedyMatching

/-! ### The exponent -/

section Exponent

/-- `n ^ log_2 3`, the largest length of a strand with `n` errors. -/
noncomputable def gpow (n : ℕ) : ℝ := (n : ℝ) ^ Real.logb 2 3

theorem one_le_logb : 1 ≤ Real.logb 2 3 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  norm_num

theorem gpow_nonneg (n : ℕ) : 0 ≤ gpow n := Real.rpow_nonneg (Nat.cast_nonneg n) _

@[simp] theorem gpow_one : gpow 1 = 1 := by simp [gpow]

theorem gpow_mono {m n : ℕ} (h : m ≤ n) : gpow m ≤ gpow n :=
  Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.2 h) (zero_le_one.trans one_le_logb)

theorem two_mul_rpow_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * a ^ Real.logb 2 3 + b ^ Real.logb 2 3 ≤ (a + b) ^ Real.logb 2 3 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Real.zero_rpow (by linarith [one_le_logb])]; simp
  have hb : 0 < b := ha.trans_le hab
  have hc := convexOn_rpow one_le_logb
  have ht0 : 0 ≤ a / b := by positivity
  have ht1 : 0 ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hb]; exact hab
  have h1 := hc.2 (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 (by positivity : 0 ≤ a + b)) ht1 ht0
    (by ring)
  have h2 := hc.2 (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 (by positivity : 0 ≤ a + b)) ht0 ht1
    (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 - a / b) * a + a / b * (a + b) = 2 * a := by field_simp; ring
  have e2 : a / b * a + (1 - a / b) * (a + b) = b := by field_simp; ring
  rw [e1, Real.mul_rpow (by norm_num) ha.le,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at h1
  rw [e2] at h2
  linarith

/-- The inequality behind the exponent: `m ^ β + n ^ β + min (m ^ β) (n ^ β) ≤ (m + n) ^ β`. -/
theorem gpow_add_le (m n : ℕ) : gpow m + gpow n + min (gpow m) (gpow n) ≤ gpow (m + n) := by
  unfold gpow
  push_cast
  rcases le_total m n with h | h
  · have := two_mul_rpow_add_le (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_le.2 h)
    linarith [min_le_left ((m : ℝ) ^ Real.logb 2 3) ((n : ℝ) ^ Real.logb 2 3)]
  · have := two_mul_rpow_add_le (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_le.2 h)
    rw [add_comm (m : ℝ)]
    linarith [min_le_right ((m : ℝ) ^ Real.logb 2 3) ((n : ℝ) ^ Real.logb 2 3)]

/-- `x ≤ n ^ log_2 3` in the form `x ^ log_3 2 ≤ n`. -/
theorem rpow_le_of_le_gpow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (h : x ≤ gpow n) :
    x ^ Real.logb 3 2 ≤ n := by
  have h0 : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)
  refine (Real.rpow_le_rpow hx h h0.le).trans (le_of_eq ?_)
  rw [gpow, ← Real.rpow_mul (Nat.cast_nonneg n), Real.logb, Real.logb,
    div_mul_div_comm, mul_comm (Real.log 3), div_self (by positivity), Real.rpow_one]

end Exponent

variable {V E : Type*} (ends : E → V × V) (O : V → Prop)

/-! ### Walks -/

section Walks

/-- The edge `e` joins `u` and `v`. -/
def Joins (e : E) (u v : V) : Prop := ends e = (u, v) ∨ ends e = (v, u)

/-- Walks in the detector graph, with their list of edges. -/
inductive Walk : V → V → List E → Prop
  | nil (u : V) : Walk u u []
  | cons {e : E} {u w v : V} {l : List E} : Joins ends e u w → Walk w v l → Walk u v (e :: l)

/-- Walks all of whose vertices, ends included, are not open. -/
inductive InnerWalk : V → V → List E → Prop
  | nil {u : V} : ¬ O u → InnerWalk u u []
  | cons {e : E} {u w v : V} {l : List E} : ¬ O u → Joins ends e u w → InnerWalk w v l →
      InnerWalk u v (e :: l)

/-- The binary vector of a list of edges. -/
def vec [DecidableEq E] (l : List E) : E → F2 := (l.map fun e => Pi.single e 1).sum

variable {ends O}

theorem Joins.symm {e : E} {u v : V} (h : Joins ends e u v) : Joins ends e v u := Or.symm h

theorem Walk.append {u v w : V} {l l' : List E} (h : Walk ends u v l) (h' : Walk ends v w l') :
    Walk ends u w (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Walk.reverse {u v : V} {l : List E} (h : Walk ends u v l) :
    Walk ends v u l.reverse := by
  induction h with
  | nil u => exact .nil u
  | cons he _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons he.symm (.nil _))

theorem InnerWalk.walk {u v : V} {l : List E} (h : InnerWalk ends O u v l) :
    Walk ends u v l := by
  induction h with
  | nil => exact .nil _
  | cons _ he _ ih => exact .cons he ih

theorem InnerWalk.append {u v w : V} {l l' : List E} (h : InnerWalk ends O u v l)
    (h' : InnerWalk ends O v w l') : InnerWalk ends O u w (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons hu he _ ih => exact .cons hu he (ih h')

theorem InnerWalk.left {u v : V} {l : List E} (h : InnerWalk ends O u v l) : ¬ O u := by
  cases h <;> assumption

theorem InnerWalk.reverse {u v : V} {l : List E} (h : InnerWalk ends O u v l) :
    InnerWalk ends O v u l.reverse := by
  induction h with
  | nil hu => exact .nil hu
  | cons hu he h' ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons h'.left he.symm (.nil hu))

/-- A walk between vertices that are not open is inner, or a shorter walk reaches the boundary. -/
theorem Walk.inner_or {u v : V} {l : List E} (h : Walk ends u v l) (hu : ¬ O u) (hv : ¬ O v) :
    InnerWalk ends O u v l ∨ ∃ o l', O o ∧ Walk ends u o l' ∧ l'.length < l.length := by
  induction h with
  | nil => exact Or.inl (.nil hu)
  | @cons e u w v l he h ih =>
    by_cases hw : O w
    · cases h with
      | nil => exact absurd hw hv
      | cons => exact Or.inr ⟨w, [e], hw, .cons he (.nil _), by simp⟩
    · rcases ih hw hv with h' | ⟨o, l', ho, h', hl⟩
      · exact Or.inl (.cons hu he h')
      · exact Or.inr ⟨o, e :: l', ho, .cons he h', by simpa using hl⟩

variable [DecidableEq E]

@[simp] theorem vec_nil : vec ([] : List E) = 0 := rfl

@[simp] theorem vec_cons (e : E) (l : List E) : vec (e :: l) = Pi.single e 1 + vec l := by
  simp [vec]

@[simp] theorem vec_append (l l' : List E) : vec (l ++ l') = vec l + vec l' := by simp [vec]

@[simp] theorem vec_reverse (l : List E) : vec l.reverse = vec l := by
  simp [vec, List.sum_reverse]

theorem card_vec_le [Fintype E] (l : List E) : #(univ.filter (vec l · ≠ 0)) ≤ l.length := by
  refine (card_le_card fun e he => ?_).trans (List.toFinset_card_le l)
  rw [List.mem_toFinset]
  by_contra h
  refine (mem_filter.1 he).2 ?_
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [mem_filter, mem_univ, true_and] at ih he ⊢
    have h2 : (Pi.single f 1 : E → F2) e = 0 := by simp [h.1]
    have h3 : vec l e = 0 := by
      by_contra h3
      exact h3 (ih h3 h.2)
    simp [h2, h3]

variable [Fintype E] [DecidableEq V] [DecidablePred O]

theorem relBd_vec {u v : V} {l : List E} (h : Walk ends u v l) (w : V) :
    relBd ends O (vec l) w = if O w then 0 else EndpointPairing.mark u v w := by
  induction h with
  | nil u =>
    have := congrFun (F2.vec_add_self (Pi.single u 1 : V → F2)) w
    simp only [vec_nil, map_zero, Pi.zero_apply]
    split_ifs
    · rfl
    · exact this.symm
  | @cons e u x v l he _ ih =>
    rw [vec_cons, map_add, Pi.add_apply, ih, Peeling.relBd_eq_ite, Peeling.bd_single]
    split_ifs
    · simp
    · have hx := F2.add_self ((Pi.single x 1 : V → F2) w)
      rcases he with he | he <;> rw [he] <;>
        simp only [EndpointPairing.mark, Pi.add_apply] <;> linear_combination hx

theorem relBd_vec_eq_zero {u v : V} {l : List E} (h : Walk ends u v l)
    (huv : u = v ∨ (O u ∧ O v)) : relBd ends O (vec l) = 0 := by
  funext w
  rw [relBd_vec h, Pi.zero_apply]
  split_ifs with hw
  · rfl
  · rcases huv with rfl | ⟨hu, hv⟩
    · exact congrFun (F2.vec_add_self (Pi.single u 1 : V → F2)) w
    · have h1 : w ≠ u := fun h => hw (h ▸ hu)
      have h2 : w ≠ v := fun h => hw (h ▸ hv)
      simp [EndpointPairing.mark, h1, h2]

end Walks

/-! ### The greedy decoder -/

section Decoder

variable [DecidableEq V] [DecidableEq E]

/-- A **candidate** of the greedy decoder with unmatched defects `A`: a walk from a defect to
another defect or to an open vertex. -/
def IsCand (A : Finset V) (x y : V) (l : List E) : Prop :=
  x ∈ A ∧ Walk ends x y l ∧ (O y ∨ (y ∈ A ∧ y ≠ x))

/-- One **step of the greedy decoder** on the unmatched defects and the correction: a shortest
candidate is added to the correction and its ends are matched. -/
inductive Step : Finset V × (E → F2) → Finset V × (E → F2) → Prop
  | mk {A : Finset V} {C : E → F2} {x y : V} {l : List E} : IsCand ends O A x y l →
      (∀ x' y' l', IsCand ends O A x' y' l' → l.length ≤ l'.length) →
      Step (A, C) ((A.erase x).erase y, C + vec l)

/-- Runs of the greedy decoder. -/
def Run : Finset V × (E → F2) → Finset V × (E → F2) → Prop :=
  Relation.ReflTransGen (Step ends O)

variable [Fintype V] [Fintype E] [DecidablePred O]

/-- The defects of an error. -/
def defects (z : E → F2) : Finset V := univ.filter (relBd ends O z · ≠ 0)

/-- Some complete run of the greedy decoder on the syndrome of `z` returns the correction `C`. -/
def Decodes (z C : E → F2) : Prop := Run ends O (defects ends O z, 0) (∅, C)

end Decoder

/-! ### Strands -/

section Strands

variable [DecidableEq E]

/-- The sets of errors of a **strand** between two vertices that are not open: an error (with one
end possibly open; then the strand is counted from its other end to itself), or two disjoint
strands joined by a walk of length at most twice the `log_2 3`-th power of the number of errors in
each of them. -/
inductive Strand : V → V → Finset E → Prop
  | edge {e : E} {a b : V} : ¬ O a → ¬ O b → Joins ends e a b → Strand a b {e}
  | half {e : E} {a o : V} : ¬ O a → O o → Joins ends e a o → Strand a a {e}
  | join {u x y v : V} {S₁ S₂ : Finset E} {l : List E} : Strand u x S₁ → Strand y v S₂ →
      Disjoint S₁ S₂ → InnerWalk ends O x y l → (l.length : ℝ) ≤ 2 * gpow #S₁ →
      (l.length : ℝ) ≤ 2 * gpow #S₂ → Strand u v (S₁ ∪ S₂)

variable {ends O}

theorem Strand.symm {u v : V} {S : Finset E} (h : Strand ends O u v S) :
    Strand ends O v u S := by
  induction h with
  | edge ha hb he => exact .edge hb ha he.symm
  | half ha ho he => exact .half ha ho he
  | join _ _ hd hl h1 h2 ih1 ih2 =>
    rw [union_comm]
    exact .join ih2 ih1 hd.symm hl.reverse (by simpa using h2) (by simpa using h1)

theorem Strand.not_open {u v : V} {S : Finset E} (h : Strand ends O u v S) :
    ¬ O u ∧ ¬ O v := by
  induction h with
  | edge ha hb _ => exact ⟨ha, hb⟩
  | half ha _ _ => exact ⟨ha, ha⟩
  | join _ _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem Strand.nonempty {u v : V} {S : Finset E} (h : Strand ends O u v S) : S.Nonempty := by
  induction h with
  | edge => simp
  | half => simp
  | join _ _ _ _ _ _ ih1 _ => exact ih1.mono subset_union_left

variable (ends O) in
/-- A walk `l` from `u` to `v` along the errors `S` and earlier jumps. -/
structure Path (u v : V) (l : List E) (S : Finset E) : Prop where
  walk : Walk ends u v l
  strand : ∃ a b, Strand ends O a b S ∧ (¬ O u → a = u) ∧ (¬ O v → b = v)
  length_le_two : (l.length : ℝ) ≤ 2 * gpow #S
  length_le : ¬ O u → ¬ O v → (l.length : ℝ) ≤ gpow #S

theorem Path.symm {u v : V} {l : List E} {S : Finset E} (h : Path ends O u v l S) :
    Path ends O v u l.reverse S where
  walk := h.walk.reverse
  strand := by
    obtain ⟨a, b, hs, ha, hb⟩ := h.strand
    exact ⟨b, a, hs.symm, hb, ha⟩
  length_le_two := by simpa using h.length_le_two
  length_le hv hu := by simpa using h.length_le hu hv

/-- Two paths ending at vertices `x`, `y` that are not open, joined by a walk that is not longer
than either of them. The new path satisfies the bounds with the constant `2` also if both ends
are open. -/
theorem Path.join {u v x y : V} {l₁ l₂ j : List E} {S₁ S₂ : Finset E}
    (h₁ : Path ends O x u l₁ S₁) (h₂ : Path ends O y v l₂ S₂) (hd : Disjoint S₁ S₂)
    (hj : InnerWalk ends O x y j) (hj1 : j.length ≤ l₁.length) (hj2 : j.length ≤ l₂.length) :
    Path ends O u v (l₁.reverse ++ (j ++ l₂)) (S₁ ∪ S₂) := by
  have hx := hj.left
  have hy := hj.reverse.left
  have hj1' : (j.length : ℝ) ≤ l₁.length := Nat.cast_le.2 hj1
  have hj2' : (j.length : ℝ) ≤ l₂.length := Nat.cast_le.2 hj2
  have hlen : ((l₁.reverse ++ (j ++ l₂)).length : ℝ) = l₁.length + (j.length + l₂.length) := by
    simp
  have hg := gpow_add_le #S₁ #S₂
  have a1 := h₁.length_le_two
  have a2 := h₂.length_le_two
  have hmin : ∀ {c : ℝ}, c ≤ gpow #S₁ → c ≤ gpow #S₂ → c ≤ min (gpow #S₁) (gpow #S₂) :=
    fun h h' => le_min h h'
  have hm0 : 0 ≤ min (gpow #S₁) (gpow #S₂) := le_min (gpow_nonneg _) (gpow_nonneg _)
  refine ⟨h₁.walk.reverse.append (hj.walk.append h₂.walk), ?_, ?_, fun hu hv => ?_⟩
  · obtain ⟨a, b, hs, ha, hb⟩ := h₁.strand
    obtain ⟨a', b', hs', ha', hb'⟩ := h₂.strand
    obtain rfl := ha hx
    obtain rfl := ha' hy
    exact ⟨b, b', .join hs.symm hs' hd hj (hj1'.trans a1) (hj2'.trans a2), hb, hb'⟩
  · rw [hlen, card_union_of_disjoint hd]
    by_cases hu : O u
    · by_cases hv : O v
      · linarith [hmin (c := j.length / 2) (by linarith) (by linarith)]
      · linarith [h₂.length_le hy hv]
    · linarith [h₁.length_le hx hu]
  · rw [hlen, card_union_of_disjoint hd]
    have b1 := h₁.length_le hx hu
    have b2 := h₂.length_le hy hv
    linarith [hmin (hj1'.trans b1) (hj2'.trans b2)]

/-- A path between two vertices that are not open, continued to the boundary by a walk that is not
longer. -/
theorem Path.toBoundary {u x o : V} {l j : List E} {S : Finset E}
    (h : Path ends O x u l S) (hx : ¬ O x) (hu : ¬ O u) (ho : O o) (hj : Walk ends x o j)
    (hjl : j.length ≤ l.length) : Path ends O u o (l.reverse ++ j) S where
  walk := h.walk.reverse.append hj
  strand := by
    obtain ⟨a, b, hs, ha, hb⟩ := h.strand
    exact ⟨b, a, hs.symm, hb, fun h => absurd ho h⟩
  length_le_two := by
    have h1 := h.length_le hx hu
    have h2 : (j.length : ℝ) ≤ l.length := Nat.cast_le.2 hjl
    simp only [List.length_append, List.length_reverse, Nat.cast_add]
    linarith
  length_le _ h := absurd ho h

end Strands

/-! ### Covers of an error by strands -/

section Cover

variable [DecidableEq E] [DecidablePred O]

/-- The endpoint `u` of a path, if it is not open. -/
def ep (u : V) : Multiset V := if O u then 0 else {u}

/-- A collection of paths along disjoint sets of errors, with union `F`: `M` is the multiset of
their ends that are not open, and `R` the sum of their vectors. -/
inductive Cover : Finset E → Multiset V → (E → F2) → Prop
  | nil : Cover ∅ 0 0
  | add {u v : V} {l : List E} {S F : Finset E} {M : Multiset V} {R : E → F2} :
      Path ends O u v l S → Disjoint S F → Cover F M R →
      Cover (S ∪ F) (ep O u + ep O v + M) (vec l + R)

variable {ends O}

theorem mem_ep {u x : V} : x ∈ ep O u ↔ x = u ∧ ¬ O u := by
  unfold ep
  split_ifs with h <;> simp [h]

/-- The path ending at a given end can be taken out of a cover. -/
theorem Cover.exists_path {F : Finset E} {M : Multiset V} {R : E → F2} (h : Cover ends O F M R)
    {x : V} (hx : x ∈ M) :
    ¬ O x ∧ ∃ v l S F' M' R', Path ends O x v l S ∧ Disjoint S F' ∧ Cover ends O F' M' R' ∧
      F = S ∪ F' ∧ M = x ::ₘ (ep O v + M') ∧ R = vec l + R' := by
  induction h with
  | nil => simp at hx
  | @add u v l S F M R hp hd hc ih =>
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      · obtain ⟨rfl, hu⟩ := mem_ep.1 hx
        refine ⟨hu, v, l, S, F, M, R, hp, hd, hc, rfl, ?_, rfl⟩
        simp [ep, hu]
      · obtain ⟨rfl, hu⟩ := mem_ep.1 hx
        refine ⟨hu, u, l.reverse, S, F, M, R, hp.symm, hd, hc, rfl, ?_, by simp⟩
        rw [add_comm (ep O u)]
        simp [ep, hu]
    · obtain ⟨hxo, w, l', S', F', M', R', hp', hd', hc', rfl, rfl, rfl⟩ := ih hx
      rw [disjoint_union_right] at hd
      refine ⟨hxo, w, l', S', S ∪ F', ep O u + ep O v + M', vec l + R', hp',
        disjoint_union_right.2 ⟨hd.1.symm, hd'⟩, .add hp hd.2 hc', ?_, ?_, ?_⟩
      · exact union_left_comm _ _ _
      · rw [Multiset.add_cons]
        congr 1
        exact add_left_comm _ _ _
      · exact add_left_comm _ _ _

variable (ends O) in
/-- The witness of a failure inside the set `F` of errors: a strand with `n` errors where
`d ≤ 4 n ^ log_2 3`, and `d ≤ 2 n ^ log_2 3` if there is no open vertex. -/
def Bad (d : ℕ) (F : Finset E) : Prop :=
  ∃ a b S, Strand ends O a b S ∧ S ⊆ F ∧ (d : ℝ) ≤ 4 * gpow #S ∧
    ((∀ v, ¬ O v) → (d : ℝ) ≤ 2 * gpow #S)

omit [DecidablePred O] in
theorem Bad.mono {d : ℕ} {F F' : Finset E} (h : Bad ends O d F) (hF : F ⊆ F') :
    Bad ends O d F' := by
  obtain ⟨a, b, S, hs, hS, h1, h2⟩ := h
  exact ⟨a, b, S, hs, hS.trans hF, h1, h2⟩

variable [Fintype E] [DecidableEq V]

theorem Cover.relBd_eq {F : Finset E} {M : Multiset V} {R : E → F2} (h : Cover ends O F M R)
    (w : V) : relBd ends O R w = if O w then 0 else (M.count w : F2) := by
  induction h with
  | nil => simp
  | @add u v l S F M R hp _ _ ih =>
    rw [map_add, Pi.add_apply, ih, relBd_vec hp.walk]
    split_ifs with hw
    · simp
    · have key : ∀ u : V, ((ep O u).count w : F2) = (Pi.single u 1 : V → F2) w := by
        intro u
        unfold ep
        split_ifs with hu
        · have : w ≠ u := fun h => hw (h ▸ hu)
          simp [this]
        · by_cases h : w = u
          · subst h; simp
          · simp [h]
      rw [Multiset.count_add, Multiset.count_add, Nat.cast_add, Nat.cast_add, key, key]
      rfl

variable {S : Submodule F2 (E → F2)} {d : ℕ}

theorem vec_mem_or_le (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {u v : V} {l : List E} (h : Walk ends u v l) (huv : u = v ∨ (O u ∧ O v)) :
    vec l ∈ S ∨ d ≤ l.length := by
  by_cases hl : d ≤ l.length
  · exact Or.inr hl
  · exact Or.inl (hd _ (relBd_vec_eq_zero h huv) ((card_vec_le l).trans_lt (not_le.1 hl)))

/-- **Matching two ends.** If the ends `x`, `y` of paths of a cover are joined by a walk `j` not
longer than any walk from `x` or `y` to another end or to the boundary, there is again a cover, or
a witness of failure. -/
theorem Cover.link (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F : Finset E} {M : Multiset V} {R : E → F2} {x y : V} {j : List E}
    (h : Cover ends O F (x ::ₘ y ::ₘ M) R) (hj : InnerWalk ends O x y j)
    (hx : ∀ v l, Walk ends x v l → (O v ∨ v ∈ y ::ₘ M) → j.length ≤ l.length)
    (hy : ∀ v l, Walk ends y v l → (O v ∨ v ∈ x ::ₘ M) → j.length ≤ l.length) :
    (∃ F' R', F' ⊆ F ∧ Cover ends O F' M R' ∧ R + vec j + R' ∈ S) ∨ Bad ends O d F := by
  obtain ⟨hxo, v, l, S₁, F₁, M₁, R₁, hp, hd₁, hc₁, rfl, hM₁, rfl⟩ :=
    h.exists_path (Multiset.mem_cons_self x _)
  have hyo := hj.reverse.left
  have hM₁' : y ::ₘ M = ep O v + M₁ := (Multiset.cons_inj_right x).1 hM₁
  have hv : O v ∨ v ∈ y ::ₘ M := by
    by_cases hv : O v
    · exact Or.inl hv
    · exact Or.inr (hM₁' ▸ Multiset.mem_add.2 (Or.inl (mem_ep.2 ⟨rfl, hv⟩)))
  have hjl := hx v l hp.walk hv
  have hself : ∀ a b c : E → F2, a + b + c + b = a + c := fun a b c => by
    rw [add_right_comm a b c, add_assoc, F2.vec_add_self, add_zero]
  have hy' : y ∈ ep O v + M₁ := hM₁' ▸ Multiset.mem_cons_self y _
  by_cases hyv : y = v ∧ ¬ O v
  · -- the walk closes a cycle
    obtain ⟨rfl, -⟩ := hyv
    have hM : M = M₁ := by
      simpa [ep, hyo] using hM₁'
    subst hM
    have hw : Walk ends x x (l ++ j.reverse) := hp.walk.append hj.walk.reverse
    rcases vec_mem_or_le hd hw (Or.inl rfl) with hmem | hle
    · refine Or.inl ⟨F₁, R₁, subset_union_right, hc₁, ?_⟩
      have : vec l + R₁ + vec j + R₁ = vec (l ++ j.reverse) := by
        rw [vec_append, vec_reverse, add_right_comm (vec l), add_assoc, F2.vec_add_self, add_zero]
      rwa [this]
    · obtain ⟨a, b, hs, -, -⟩ := hp.strand
      have h1 := hp.length_le hxo hyo
      have h2 : (d : ℝ) ≤ l.length + j.length := by
        have := Nat.cast_le (α := ℝ).2 hle
        simpa using this
      have h3 : (j.length : ℝ) ≤ l.length := Nat.cast_le.2 hjl
      exact Or.inr ⟨a, b, S₁, hs, subset_union_left, by linarith [gpow_nonneg #S₁],
        fun _ => by linarith⟩
  · have hyM : y ∈ M₁ := by
      rcases Multiset.mem_add.1 hy' with h | h
      · exact absurd (mem_ep.1 h) hyv
      · exact h
    obtain ⟨-, w, l', S₂, F₂, M₂, R₂, hp', hd₂, hc₂, rfl, rfl, rfl⟩ := hc₁.exists_path hyM
    have hM : M = ep O v + (ep O w + M₂) := by
      rw [Multiset.add_cons] at hM₁'
      exact (Multiset.cons_inj_right y).1 hM₁'
    have hw : O w ∨ w ∈ x ::ₘ M := by
      by_cases hw : O w
      · exact Or.inl hw
      · refine Or.inr (Multiset.mem_cons_of_mem (hM ▸ ?_))
        exact Multiset.mem_add.2 (Or.inr (Multiset.mem_add.2 (Or.inl (mem_ep.2 ⟨rfl, hw⟩))))
    rw [disjoint_union_right] at hd₁
    have hq := hp.join hp' hd₁.1 hj hjl (hy w l' hp'.walk hw)
    have hvec : vec (l.reverse ++ (j ++ l')) = vec l + vec j + vec l' := by
      simp [add_assoc]
    by_cases hvw : O v ∧ O w
    · -- the walk closes a path from the boundary to the boundary
      have hM' : M = M₂ := by simpa [ep, hvw.1, hvw.2] using hM
      subst hM'
      rcases vec_mem_or_le hd hq.walk (Or.inr hvw) with hmem | hle
      · refine Or.inl ⟨F₂, R₂, subset_union_right.trans subset_union_right, hc₂, ?_⟩
        have : vec l + (vec l' + R₂) + vec j + R₂ = vec (l.reverse ++ (j ++ l')) := by
          rw [hvec]
          have := F2.vec_add_self R₂
          linear_combination (exp := 1) this
        rwa [this]
      · obtain ⟨a, b, hs, -, -⟩ := hq.strand
        have h2 : (d : ℝ) ≤ (l.reverse ++ (j ++ l')).length := Nat.cast_le.2 hle
        have h3 := hq.length_le_two
        refine Or.inr ⟨a, b, S₁ ∪ S₂, hs, ?_, by linarith [gpow_nonneg #(S₁ ∪ S₂)],
          fun h => absurd hvw.1 (h v)⟩
        rw [← union_assoc]
        exact subset_union_left
    · refine Or.inl ⟨S₁ ∪ S₂ ∪ F₂, vec (l.reverse ++ (j ++ l')) + R₂, by rw [union_assoc], ?_, ?_⟩
      · rw [hM, ← add_assoc]
        exact .add hq (disjoint_union_left.2 ⟨hd₁.2, hd₂⟩) hc₂
      · have : vec l + (vec l' + R₂) + vec j + (vec (l.reverse ++ (j ++ l')) + R₂) = 0 := by
          rw [hvec]
          have := F2.vec_add_self (vec l + vec l' + vec j + R₂)
          linear_combination (exp := 1) this
        rw [this]
        exact S.zero_mem

/-- **Matching an end to the boundary.** -/
theorem Cover.linkOpen (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F : Finset E} {M : Multiset V} {R : E → F2} {x o : V} {j : List E}
    (h : Cover ends O F (x ::ₘ M) R) (ho : O o) (hj : Walk ends x o j)
    (hx : ∀ v l, Walk ends x v l → (O v ∨ v ∈ M) → j.length ≤ l.length) :
    (∃ F' R', F' ⊆ F ∧ Cover ends O F' M R' ∧ R + vec j + R' ∈ S) ∨ Bad ends O d F := by
  obtain ⟨hxo, v, l, S₁, F₁, M₁, R₁, hp, hd₁, hc₁, rfl, hM₁, rfl⟩ :=
    h.exists_path (Multiset.mem_cons_self x _)
  have hM : M = ep O v + M₁ := (Multiset.cons_inj_right x).1 hM₁
  by_cases hvo : O v
  · have hM' : M = M₁ := by simpa [ep, hvo] using hM
    subst hM'
    have hjl := hx v l hp.walk (Or.inl hvo)
    rcases vec_mem_or_le hd (hp.walk.reverse.append hj) (Or.inr ⟨hvo, ho⟩) with hmem | hle
    · refine Or.inl ⟨F₁, R₁, subset_union_right, hc₁, ?_⟩
      have : vec l + R₁ + vec j + R₁ = vec (l.reverse ++ j) := by
        rw [vec_append, vec_reverse]
        have := F2.vec_add_self R₁
        linear_combination (exp := 1) this
      rwa [this]
    · obtain ⟨a, b, hs, -, -⟩ := hp.strand
      have h1 := hp.length_le_two
      have h2 : (d : ℝ) ≤ l.length + j.length := by
        have := Nat.cast_le (α := ℝ).2 hle
        simpa using this
      have h3 : (j.length : ℝ) ≤ l.length := Nat.cast_le.2 hjl
      exact Or.inr ⟨a, b, S₁, hs, subset_union_left, by linarith, fun h => absurd ho (h o)⟩
  · have hjl := hx v l hp.walk
      (Or.inr (hM ▸ Multiset.mem_add.2 (Or.inl (mem_ep.2 ⟨rfl, hvo⟩))))
    have hq := hp.toBoundary hxo hvo ho hj hjl
    refine Or.inl ⟨S₁ ∪ F₁, vec (l.reverse ++ j) + R₁, Subset.rfl, ?_, ?_⟩
    · have : M = ep O v + ep O o + M₁ := by rw [hM]; simp [ep, ho]
      rw [this]
      exact .add hq hd₁ hc₁
    · have : vec l + R₁ + vec j + (vec (l.reverse ++ j) + R₁) = 0 := by
        rw [vec_append, vec_reverse]
        have := F2.vec_add_self (vec l + vec j + R₁)
        linear_combination (exp := 1) this
      rw [this]
      exact S.zero_mem

/-- A set of errors is covered by its edges. -/
theorem exists_cover (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S) (T : Finset E) :
    ∃ F M R, F ⊆ T ∧ Cover ends O F M R ∧ ∑ e ∈ T, Pi.single e 1 + R ∈ S := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, 0, 0, Subset.rfl, .nil, by simp⟩
  | @insert e T he ih =>
    obtain ⟨F, M, R, hF, hc, hS⟩ := ih
    rw [sum_insert he]
    have hw : Walk ends (ends e).1 (ends e).2 [e] := .cons (Or.inl rfl) (.nil _)
    by_cases ho : O (ends e).1 ∧ O (ends e).2
    · refine ⟨F, M, R, hF.trans (subset_insert _ _), hc, ?_⟩
      rw [add_assoc]
      refine S.add_mem ?_ hS
      rcases vec_mem_or_le hd hw (Or.inr ho) with h | h
      · simpa using h
      · simp at h; omega
    · refine ⟨{e} ∪ F, _, _, ?_, .add (u := (ends e).1) (v := (ends e).2) (l := [e])
        ⟨hw, ?_, by simp, fun _ _ => by simp⟩ ?_ hc, ?_⟩
      · rw [insert_eq]
        exact union_subset_union_right hF
      · by_cases h1 : O (ends e).1
        · have h2 : ¬ O (ends e).2 := fun h2 => ho ⟨h1, h2⟩
          exact ⟨_, _, .half h2 h1 (Or.inr rfl), fun h => absurd h1 h, fun _ => rfl⟩
        · by_cases h2 : O (ends e).2
          · exact ⟨_, _, .half h1 h2 (Or.inl rfl), fun _ => rfl, fun h => absurd h2 h⟩
          · exact ⟨_, _, .edge h1 h2 (Or.inl rfl), fun _ => rfl, fun _ => rfl⟩
      · exact disjoint_singleton_left.2 fun h => he (hF h)
      · have : Pi.single e 1 + ∑ e ∈ T, Pi.single e 1 + (vec [e] + R) =
            ∑ e ∈ T, Pi.single e 1 + R := by
          simp only [vec_cons, vec_nil, add_zero]
          have := F2.vec_add_self (Pi.single e 1 : E → F2)
          linear_combination (exp := 1) this
        rwa [this]

/-- Repeated ends are matched by walks of length zero. -/
theorem Cover.exists_nodup
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F : Finset E} {M : Multiset V} {R : E → F2} (h : Cover ends O F M R) :
    (∃ F' M' R', F' ⊆ F ∧ Cover ends O F' M' R' ∧ M'.Nodup ∧ R + R' ∈ S) ∨ Bad ends O d F := by
  induction hn : M.card using Nat.strong_induction_on generalizing F M R with
  | _ n ih =>
    by_cases hM : M.Nodup
    · exact Or.inl ⟨F, M, R, Subset.rfl, h, hM, by rw [F2.vec_add_self]; exact S.zero_mem⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ::ₘ x ::ₘ 0 ≤ M := by
        by_contra hno
        exact hM (Multiset.nodup_iff_le.2 fun a ha => hno ⟨a, ha⟩)
      obtain ⟨M', rfl⟩ := Multiset.le_iff_exists_add.1 hx
      have hM' : x ::ₘ x ::ₘ 0 + M' = x ::ₘ x ::ₘ M' := by simp
      rw [hM'] at h hn
      have hxo := (h.exists_path (Multiset.mem_cons_self x _)).1
      rcases h.link hd (.nil hxo) (by simp) (by simp) with ⟨F', R', hF', hc', hS⟩ | hbad
      · rcases ih M'.card (by simp at hn; omega) hc' rfl with ⟨F₂, M₂, R₂, h1, h2, h3, h4⟩ | hbad
        · refine Or.inl ⟨F₂, M₂, R₂, h1.trans hF', h2, h3, ?_⟩
          have := S.add_mem hS h4
          have e : R + vec [] + R' + (R' + R₂) = R + R₂ := by
            rw [vec_nil]
            have := F2.vec_add_self R'
            linear_combination (exp := 1) this
          rwa [e] at this
        · exact Or.inr (hbad.mono hF')
      · exact Or.inr hbad

end Cover

/-! ### The greedy decoder follows a cover -/

section Correctness

variable [DecidableEq E] [Fintype E] [DecidableEq V] [DecidablePred O]
variable {ends O} {S : Submodule F2 (E → F2)} {d : ℕ} {z : E → F2}

theorem Cover.mem_of_zero
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F : Finset E} {M : Multiset V} {R : E → F2} (h : Cover ends O F M R) (hM : M = 0) :
    R ∈ S ∨ Bad ends O d F := by
  induction h with
  | nil => exact Or.inl S.zero_mem
  | @add u v l T F M R hp _ _ ih =>
    rw [add_eq_zero, add_eq_zero] at hM
    have hO : ∀ u : V, ep O u = 0 → O u := fun u hu => by
      by_contra h
      simp [ep, h] at hu
    have huv := And.intro (hO u hM.1.1) (hO v hM.1.2)
    rcases ih hM.2 with hR | hbad
    · rcases vec_mem_or_le hd hp.walk (Or.inr huv) with h | h
      · exact Or.inl (S.add_mem h hR)
      · obtain ⟨a, b, hs, -, -⟩ := hp.strand
        have h2 : (d : ℝ) ≤ l.length := Nat.cast_le.2 h
        exact Or.inr ⟨a, b, T, hs, subset_union_left,
          by linarith [hp.length_le_two, gpow_nonneg #T], fun h => absurd huv.1 (h u)⟩
    · exact Or.inr (hbad.mono subset_union_right)

variable (ends O S z) in
/-- The invariant of the greedy decoder: disjoint paths with errors of `z` match the remaining
defects, and complete the residual error to an element of `S`. -/
def Tracks (s : Finset V × (E → F2)) : Prop :=
  ∃ F R, F ⊆ univ.filter (z · ≠ 0) ∧ Cover ends O F s.1.val R ∧ z + s.2 + R ∈ S

theorem tracks_init [Fintype V] (hS : ∀ w ∈ S, relBd ends O w = 0) (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S) :
    Tracks ends O S z (defects ends O z, 0) ∨ Bad ends O d (univ.filter (z · ≠ 0)) := by
  have hz : ∑ e ∈ univ.filter (z · ≠ 0), Pi.single e 1 = z := by
    funext f
    rw [Finset.sum_apply]
    simp only [Pi.single_apply, sum_ite_eq, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact (F2.eq_one_of_ne_zero h).symm
    · exact (not_not.1 h).symm
  obtain ⟨F, M, R, hF, hc, h1⟩ := exists_cover hd2 hd (univ.filter (z · ≠ 0))
  rw [hz] at h1
  rcases hc.exists_nodup hd with ⟨F', M', R', hF', hc', hM', h2⟩ | hbad
  · refine Or.inl ⟨F', R', hF'.trans hF, ?_, ?_⟩
    · have h3 : z + R' ∈ S := by
        have := S.add_mem h1 h2
        have e : z + R + (R + R') = z + R' := by
          have := F2.vec_add_self R
          linear_combination (exp := 1) this
        rwa [e] at this
      have h4 := hS _ h3
      have h5 : (defects ends O z).val = M' := by
        refine (Multiset.Nodup.ext (Finset.nodup _) hM').2 fun v => ?_
        rw [Finset.mem_val, defects, mem_filter]
        have h6 : relBd ends O z v = relBd ends O R' v := by
          have := congrFun h4 v
          rw [map_add, Pi.add_apply, Pi.zero_apply] at this
          rw [eq_neg_of_add_eq_zero_left this, F2.neg_eq]
        rw [h6, hc'.relBd_eq]
        by_cases hv : v ∈ M'
        · have := (hc'.exists_path hv).1
          simp [this, Multiset.count_eq_one_of_mem hM' hv, hv]
        · simp [hv]
      simpa [h5] using hc'
    · have := S.add_mem h1 h2
      have e : z + R + (R + R') = z + 0 + R' := by
        have := F2.vec_add_self R
        linear_combination (exp := 1) this
      rwa [e] at this
  · exact Or.inr (hbad.mono hF)

theorem Tracks.step (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {s s' : Finset V × (E → F2)} (h : Tracks ends O S z s) (hs : Step ends O s s') :
    Tracks ends O S z s' ∨ Bad ends O d (univ.filter (z · ≠ 0)) := by
  obtain @⟨A, C, x, y, l, ⟨hx, hw, hy⟩, hmin⟩ := hs
  obtain ⟨F, R, hF, hc, hR⟩ := h
  dsimp only at hc hR
  have hA : ∀ v ∈ A, ¬ O v := fun v hv => (hc.exists_path hv).1
  have hAx : A.val = x ::ₘ (A.erase x).val := by
    rw [erase_val]; exact (Multiset.cons_erase hx).symm
  have fin : ∀ {F' R' A'}, F' ⊆ F → Cover ends O F' A' R' → A' = ((A.erase x).erase y).val →
      R + vec l + R' ∈ S → Tracks ends O S z ((A.erase x).erase y, C + vec l) := by
    rintro F' R' A' hF' hc' rfl h
    refine ⟨F', R', hF'.trans hF, hc', ?_⟩
    have := S.add_mem hR h
    have e : z + C + R + (R + vec l + R') = z + (C + vec l) + R' := by
      have := F2.vec_add_self R
      linear_combination (exp := 1) this
    rwa [e] at this
  rcases hy with hy | ⟨hy, hyx⟩
  · have hAy : (A.erase x).erase y = A.erase x :=
      erase_eq_of_notMem fun h => hA y (mem_of_mem_erase h) hy
    rw [hAx] at hc
    rcases hc.linkOpen hd hy hw (fun v l' hv hv' => hmin x v l' ⟨hx, hv, hv'.imp_right fun h =>
      ⟨mem_of_mem_erase h, ne_of_mem_erase h⟩⟩) with ⟨F', R', hF', hc', h⟩ | hbad
    · exact Or.inl (fin hF' hc' (by rw [hAy]) h)
    · exact Or.inr (hbad.mono hF)
  · have hAxy : (A.erase x).val = y ::ₘ ((A.erase x).erase y).val := by
      rw [erase_val (A.erase x)]
      exact (Multiset.cons_erase (mem_erase.2 ⟨hyx, hy⟩)).symm
    have hin : InnerWalk ends O x y l := by
      rcases hw.inner_or (hA x hx) (hA y hy) with h | ⟨o, l', ho, hw', hl⟩
      · exact h
      · exact absurd (hmin x o l' ⟨hx, hw', Or.inl ho⟩) (not_le.2 hl)
    have h1 : ∀ v l', Walk ends x v l' → (O v ∨ v ∈ y ::ₘ ((A.erase x).erase y).val) →
        l.length ≤ l'.length := fun v l' hv hv' => hmin x v l' ⟨hx, hv, hv'.imp_right fun h => by
      rw [← hAxy] at h
      exact ⟨mem_of_mem_erase h, ne_of_mem_erase h⟩⟩
    have h2 : ∀ v l', Walk ends y v l' → (O v ∨ v ∈ x ::ₘ ((A.erase x).erase y).val) →
        l.length ≤ l'.length := fun v l' hv hv' => hmin y v l' ⟨hy, hv, hv'.imp_right fun h => by
      rcases Multiset.mem_cons.1 h with rfl | h
      · exact ⟨hx, hyx.symm⟩
      · exact ⟨mem_of_mem_erase (mem_of_mem_erase h), ne_of_mem_erase h⟩⟩
    rw [hAx, hAxy] at hc
    rcases hc.link hd hin h1 h2 with ⟨F', R', hF', hc', h⟩ | hbad
    · exact Or.inl (fin hF' hc' rfl h)
    · exact Or.inr (hbad.mono hF)

theorem tracks_run [Fintype V] (hS : ∀ w ∈ S, relBd ends O w = 0) (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {s : Finset V × (E → F2)} (h : Run ends O (defects ends O z, 0) s) :
    Tracks ends O S z s ∨ Bad ends O d (univ.filter (z · ≠ 0)) := by
  induction h with
  | refl => exact tracks_init hS hd2 hd
  | tail _ hs ih =>
    rcases ih with ih | ih
    · exact ih.step hd hs
    · exact Or.inr ih

/-- **Failure has a witness.** Let every relative cycle of weight less than `d ≥ 2` lie in the
stabilizer space `S`. If some run of the greedy decoder fails on the error `z`, then `z` contains
the errors of a strand, `n` in number, with `d ≤ 4 n ^ log_2 3`; without open vertices
`d ≤ 2 n ^ log_2 3`. -/
theorem exists_strand_of_fail [Fintype V] (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {C : E → F2} (h : Decodes ends O z C) (hfail : z + C ∉ S) :
    ∃ a b T, Strand ends O a b T ∧ T ⊆ univ.filter (z · ≠ 0) ∧ (d : ℝ) ≤ 4 * gpow #T ∧
      ((∀ v, ¬ O v) → (d : ℝ) ≤ 2 * gpow #T) := by
  set S' := S ⊓ LinearMap.ker (relBd ends O)
  have hd' : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S' :=
    fun w h1 h2 => ⟨hd w h1 h2, h1⟩
  rcases tracks_run (S := S') (fun w hw => hw.2) hd2 hd' h with ⟨F, R, hF, hc, hR⟩ | hbad
  · rcases hc.mem_of_zero hd' rfl with h1 | hbad
    · refine absurd ?_ hfail
      have := (S'.add_mem hR h1).1
      have e : z + C + R + R = z + C := by rw [add_assoc, F2.vec_add_self, add_zero]
      rwa [e] at this
    · exact hbad.mono hF
  · exact hbad

theorem card_pos_of_fail [Fintype V] {C : E → F2} (h : Decodes ends O z C)
    (hfail : z + C ∉ S) : 1 ≤ #(univ.filter (z · ≠ 0)) := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hz : z = 0 := by
    funext e
    by_contra he
    exact (Finset.ext_iff.1 (card_eq_zero.1 h0) e).1 (mem_filter.2 ⟨mem_univ _, he⟩) |>
      notMem_empty e
  subst hz
  have hC : C = 0 := by
    unfold Decodes at h
    have h1 : defects ends O (0 : E → F2) = ∅ := by simp [defects]
    rw [h1] at h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨s, hs, -⟩
    · exact (Prod.ext_iff.1 h).2.symm
    · cases hs with
      | mk hc _ => exact absurd hc.1 (notMem_empty _)
  exact hfail (by rw [hC, add_zero]; exact S.zero_mem)

theorem one_le_gpow {n : ℕ} (h : 1 ≤ n) : 1 ≤ gpow n := by
  simpa using gpow_mono h

/-- If greedy fails on an error of weight `n` then `d ≤ 4 n ^ log_2 3`. -/
theorem le_gpow_card_of_fail [Fintype V]
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {C : E → F2} (h : Decodes ends O z C) (hfail : z + C ∉ S) :
    (d : ℝ) ≤ 4 * gpow #(univ.filter (z · ≠ 0)) ∧
      ((∀ v, ¬ O v) → (d : ℝ) ≤ 2 * gpow #(univ.filter (z · ≠ 0))) := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨a, b, T, -, hT, h1, h2⟩ := exists_strand_of_fail hd2 hd h hfail
    have h3 := gpow_mono (card_le_card hT)
    exact ⟨by linarith, fun ho => by linarith [h2 ho]⟩
  · have h1 := one_le_gpow (card_pos_of_fail h hfail)
    have h2 : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
    exact ⟨by linarith, fun _ => by linarith⟩

/-- **Greedy corrects every error of weight less than `(d/4) ^ log_3 2`**, for every detector
graph with boundary in which all relative cycles of weight less than `d` are stabilizers, for
every run of the decoder. For the planar code this is the lower bound argued by Wootton,
arXiv:1310.2393. -/
theorem rpow_le_card_of_fail [Fintype V]
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {C : E → F2} (h : Decodes ends O z C) (hfail : z + C ∉ S) :
    ((d : ℝ) / 4) ^ Real.logb 3 2 ≤ #(univ.filter (z · ≠ 0)) :=
  rpow_le_of_le_gpow (by positivity) (by linarith [(le_gpow_card_of_fail hd h hfail).1])

/-- **Without boundary, greedy corrects every error of weight less than `(d/2) ^ log_3 2`.** -/
theorem rpow_le_card_of_fail_closed [Fintype V] (hO : ∀ v, ¬ O v)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {C : E → F2} (h : Decodes ends O z C) (hfail : z + C ∉ S) :
    ((d : ℝ) / 2) ^ Real.logb 3 2 ≤ #(univ.filter (z · ≠ 0)) :=
  rpow_le_of_le_gpow (by positivity) (by linarith [(le_gpow_card_of_fail hd h hfail).2 hO])

/-! ### Every run can be completed, and jumps are short -/

/-- During a run the remaining defects are the ends of a cover. -/
theorem exists_cover_of_run [Fintype V] {s : Finset V × (E → F2)}
    (h : Run ends O (defects ends O z, 0) s) :
    ∃ F R, F ⊆ univ.filter (z · ≠ 0) ∧ Cover ends O F s.1.val R ∧
      relBd ends O (z + s.2 + R) = 0 := by
  obtain ⟨d, hd⟩ := exists_nat_gt (4 * gpow (Fintype.card E))
  have hd2 : 2 ≤ d + 2 := by omega
  rcases tracks_run (S := LinearMap.ker (relBd ends O)) (d := d + 2) (fun w hw => hw) hd2
    (fun w h _ => h) h with h | ⟨a, b, T, -, -, h, -⟩
  · exact h
  · have := gpow_mono (card_le_univ T)
    push_cast at h
    linarith

/-- **Jumps are short.** Every walk that a run of the greedy decoder adds to the correction has
length at most `2 n ^ log_2 3`, where `n` is the number of errors of some strand contained in the
error. -/
theorem exists_strand_of_jump [Fintype V] {A : Finset V} {C : E → F2} {x y : V} {l : List E}
    (h : Run ends O (defects ends O z, 0) (A, C)) (hc : IsCand ends O A x y l)
    (hmin : ∀ x' y' l', IsCand ends O A x' y' l' → l.length ≤ l'.length) :
    ∃ a b T, Strand ends O a b T ∧ T ⊆ univ.filter (z · ≠ 0) ∧
      (l.length : ℝ) ≤ 2 * gpow #T := by
  obtain ⟨F, R, hF, hcov, -⟩ := exists_cover_of_run h
  dsimp only at hcov
  obtain ⟨-, v, l', T, F', M', R', hp, -, -, rfl, hM, -⟩ := hcov.exists_path hc.1
  obtain ⟨a, b, hs, -, -⟩ := hp.strand
  have hcand : IsCand ends O A x v l' := by
    refine ⟨hc.1, hp.walk, ?_⟩
    by_cases hv : O v
    · exact Or.inl hv
    · have h1 : v ∈ ep O v + M' := Multiset.mem_add.2 (Or.inl (mem_ep.2 ⟨rfl, hv⟩))
      have h2 : (x ::ₘ (ep O v + M')).Nodup := hM ▸ A.nodup
      refine Or.inr ⟨?_, ?_⟩
      · rw [← Finset.mem_val, hM]
        exact Multiset.mem_cons_of_mem h1
      · rintro rfl
        exact (Multiset.nodup_cons.1 h2).1 h1
  refine ⟨a, b, T, hs, subset_union_left.trans hF, le_trans ?_ hp.length_le_two⟩
  exact Nat.cast_le.2 (hmin x v l' hcand)

/-- While defects remain, the greedy decoder can make a step, and it removes a defect. -/
theorem exists_step [Fintype V] {A : Finset V} {C : E → F2}
    (h : Run ends O (defects ends O z, 0) (A, C)) (hA : A.Nonempty) :
    ∃ A' C', Step ends O (A, C) (A', C') ∧ #A' < #A := by
  classical
  obtain ⟨x, hx⟩ := hA
  obtain ⟨F, R, -, hcov, -⟩ := exists_cover_of_run h
  dsimp only at hcov
  obtain ⟨-, v, l, T, F', M', R', hp, -, -, -, hM, -⟩ := hcov.exists_path hx
  have hex : ∃ n, ∃ x y l, IsCand ends O A x y l ∧ l.length = n := by
    refine ⟨_, x, v, l, ⟨hx, hp.walk, ?_⟩, rfl⟩
    by_cases hv : O v
    · exact Or.inl hv
    · have h1 : v ∈ ep O v + M' := Multiset.mem_add.2 (Or.inl (mem_ep.2 ⟨rfl, hv⟩))
      have h2 : (x ::ₘ (ep O v + M')).Nodup := hM ▸ A.nodup
      refine Or.inr ⟨?_, ?_⟩
      · rw [← Finset.mem_val, hM]
        exact Multiset.mem_cons_of_mem h1
      · rintro rfl
        exact (Multiset.nodup_cons.1 h2).1 h1
  obtain ⟨x', y', l', hc, hl⟩ := Nat.find_spec hex
  refine ⟨_, _, .mk hc fun x₂ y₂ l₂ h₂ => ?_, ?_⟩
  · rw [hl]
    exact Nat.find_min' hex ⟨x₂, y₂, l₂, h₂, rfl⟩
  · exact (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem hc.1)

/-- **The greedy decoder always has a complete run.** -/
theorem exists_decodes [Fintype V] (z : E → F2) : ∃ C, Decodes ends O z C := by
  have key : ∀ n (A : Finset V) (C : E → F2), #A = n →
      Run ends O (defects ends O z, 0) (A, C) → ∃ C', Decodes ends O z C' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A C hn h
      rcases A.eq_empty_or_nonempty with rfl | hA
      · exact ⟨C, h⟩
      · obtain ⟨A', C', hs, hlt⟩ := exists_step h hA
        exact ih _ (hn ▸ hlt) A' C' rfl (h.tail hs)
  exact key _ _ _ rfl .refl

end Correctness

end GreedyMatching
