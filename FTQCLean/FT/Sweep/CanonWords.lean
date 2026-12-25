/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.HistoryEval
import FTQCLean.FT.ThermalSplit

/-!
# The words of the circuit of histories

A word of the circuit of histories lists the noise periods `(t, k)`, `k < 6`, once each, latest
first (`IsCanon`). On such a word every location `l` of a period `k < 6` has one sign `±1`, that of
the letter of its period (`signsOf_canon`); the locations of the idle period of the data have
sign `0`. The products of the signs over sets of locations are characters of the free monoid
(`lift_monoChar`), and the phase of the Weyl relations along the word is a sum over the ordered
pairs of locations (`wordPhase_canon`). So the vacuum kernel on these words is the exponential of
a sum over pairs of locations of a function of their four signs (`vacKernel_canon`;
`docs/research/noncommuting_bath_proof.md`, Lemma 1 and Remark 1).
-/

open Finset Matrix Complex HistoryState WeylDephasing
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ}

/-- The time of a period: `7 t + k`. -/
def perKey (p : Fin T × ℕ) : ℕ := 7 * (p.1 : ℕ) + p.2

/-- The period of a location. -/
def locPer (l : Fin T × Slot L) : Fin T × ℕ := (l.1, stepOf l.2)

theorem mem_roundSeq {P₀ : Type*} {x y : P₀} {k : ℕ} :
    (x, k) ∈ roundSeq y ↔ x = y ∧ k < 6 := by
  constructor
  · intro h
    simp only [roundSeq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      exact ⟨h, by norm_num⟩
  · rintro ⟨rfl, hk⟩
    interval_cases k <;> simp [roundSeq]

theorem mem_canon {P₀ : Type*} : ∀ {T : ℕ} {φ : Fin T → P₀} {x : P₀} {k : ℕ},
    (x, k) ∈ canon φ ↔ (∃ t, φ t = x) ∧ k < 6
  | 0, _, _, _ => by simp [canon]
  | _ + 1, φ, x, k => by
    rw [canon, List.mem_append, mem_canon, mem_roundSeq]
    constructor
    · rintro (⟨⟨t, rfl⟩, hk⟩ | ⟨rfl, hk⟩)
      · exact ⟨⟨_, rfl⟩, hk⟩
      · exact ⟨⟨0, rfl⟩, hk⟩
    · rintro ⟨⟨t, rfl⟩, hk⟩
      refine Fin.cases (Or.inr ⟨rfl, hk⟩) (fun t => Or.inl ⟨⟨t, rfl⟩, hk⟩) t

/-- **The periods of the circuit are listed latest first.** -/
theorem canon_pairwise : ∀ {T T' : ℕ} {φ : Fin T → Fin T'}, StrictMono φ →
    (canon φ).Pairwise fun p q => perKey q < perKey p
  | 0, _, _, _ => by simp [canon]
  | _ + 1, _, φ, hφ => by
    rw [canon, List.pairwise_append]
    refine ⟨canon_pairwise (hφ.comp (Fin.strictMono_succ)), ?_, ?_⟩
    · simp only [roundSeq, perKey, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        forall_eq_or_imp, forall_eq, or_false, List.Pairwise.nil, IsEmpty.forall_iff,
        implies_true, and_true]
      omega
    · rintro ⟨x, k⟩ h ⟨y, k'⟩ h'
      obtain ⟨⟨t, rfl⟩, hk⟩ := mem_canon.1 h
      obtain ⟨rfl, hk'⟩ := mem_roundSeq.1 h'
      have : (φ 0 : ℕ) < φ t.succ := hφ (Fin.succ_pos t)
      simp only [perKey]
      omega

/-- A word of the circuit of histories. -/
def IsCanon (w : FreeMonoid (Letter L T)) : Prop :=
  w.toList.map letterPer = canon fun t : Fin T => t

/-- The signs of a list of letters: the sum of their patterns. -/
noncomputable def lsSigns (ls : List (Letter L T)) (l : Fin T × Slot L) : ℝ :=
  (ls.map fun a => pat a l).sum

theorem toAdd_signs (w : FreeMonoid (Letter L T)) :
    Multiplicative.toAdd (signs w) = lsSigns w.toList := by
  induction w using FreeMonoid.inductionOn' with
  | one => funext l; simp [lsSigns]
  | of_mul a w ih =>
    funext l
    rw [map_mul, toAdd_mul, Pi.add_apply, ih]
    simp [lsSigns, signs]

theorem pat_eq_zero {a : Letter L T} {l : Fin T × Slot L} (h : letterPer a ≠ locPer l) :
    pat a l = 0 := by
  unfold pat
  refine ite_eq_right_iff.2 fun h' => absurd h' ?_
  rintro ⟨h1, h2, -⟩
  exact h (Prod.ext h1.symm h2.symm)

theorem lsSigns_eq_zero {ls : List (Letter L T)} {l : Fin T × Slot L}
    (h : ∀ a ∈ ls, letterPer a ≠ locPer l) : lsSigns ls l = 0 := by
  unfold lsSigns
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact pat_eq_zero (h a ha)

theorem lsSigns_cons (a : Letter L T) (ls : List (Letter L T)) (l : Fin T × Slot L) :
    lsSigns (a :: ls) l = pat a l + lsSigns ls l := by
  simp [lsSigns]

/-- On a list with distinct periods, the sign of a location is that of the letter of its
period. -/
theorem lsSigns_of_mem : ∀ {ls : List (Letter L T)},
    ls.Pairwise (fun a b => letterPer a ≠ letterPer b) → ∀ {a : Letter L T}, a ∈ ls →
      ∀ {l : Fin T × Slot L}, letterPer a = locPer l → lsSigns ls l = pat a l
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | b :: ls, hp, a, ha, l, hl => by
    rw [lsSigns_cons]
    obtain ⟨hb, hp⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [lsSigns_eq_zero fun c hc => hl ▸ (hb c hc).symm, add_zero]
    · rw [pat_eq_zero fun e => hb a ha (e.trans hl.symm), zero_add, lsSigns_of_mem hp ha hl]

/-- The bit of the sign of a location (`true` is `−1`). -/
noncomputable def bitsOf (w : FreeMonoid (Letter L T)) (l : Fin T × Slot L) : Bool :=
  decide (lsSigns w.toList l < 0)

/-- The real sign of a bit. -/
def rsgn (b : Bool) : ℝ := if b then -1 else 1

/-- The sign of a location from its bit: `0` at the idle period of the data. -/
def sval (l : Fin T × Slot L) (b : Bool) : ℝ := if stepOf l.2 < 6 then rsgn b else 0

theorem canon_distinct {w : FreeMonoid (Letter L T)} (hw : IsCanon w) :
    w.toList.Pairwise fun a b => letterPer a ≠ letterPer b := by
  have h := canon_pairwise (T := T) (φ := fun t : Fin T => t) strictMono_id
  rw [← hw, List.pairwise_map] at h
  exact h.imp fun h e => by rw [e] at h; exact lt_irrefl _ h

theorem canon_lt {w : FreeMonoid (Letter L T)} (hw : IsCanon w) {a : Letter L T}
    (ha : a ∈ w.toList) : a.2.1 < 6 := by
  have h : letterPer a ∈ canon fun t : Fin T => t := hw ▸ List.mem_map_of_mem ha
  exact (mem_canon.1 h).2

theorem canon_exists {w : FreeMonoid (Letter L T)} (hw : IsCanon w) {l : Fin T × Slot L}
    (hl : stepOf l.2 < 6) : ∃ a ∈ w.toList, letterPer a = locPer l := by
  have h : locPer l ∈ canon fun t : Fin T => t := mem_canon.2 ⟨⟨l.1, rfl⟩, hl⟩
  rw [← hw] at h
  obtain ⟨a, ha, e⟩ := List.mem_map.1 h
  exact ⟨a, ha, e⟩

/-- **On a word of the circuit the signs are `±1`, and `0` at the idle period of the data.** -/
theorem lsSigns_canon {w : FreeMonoid (Letter L T)} (hw : IsCanon w) (l : Fin T × Slot L) :
    lsSigns w.toList l = sval l (bitsOf w l) := by
  unfold sval bitsOf
  split_ifs with hl
  · obtain ⟨a, ha, e⟩ := canon_exists hw hl
    rw [lsSigns_of_mem (canon_distinct hw) ha e]
    have h6 := canon_lt hw ha
    have e1 : l.1 = a.1 ∧ stepOf l.2 = a.2.1 ∧ a.2.1 < 6 :=
      ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm, h6⟩
    unfold pat rsgn
    rw [ite_eq_left_of_eq_true _ _ (eq_true e1)]
    cases a.2.2 l.2 <;> norm_num
  · refine lsSigns_eq_zero fun a ha e => hl ?_
    have := canon_lt hw ha
    rw [← (Prod.mk.inj e).2]
    exact this

/-- The product of a function of the patterns over a list with distinct periods is its value at
the sign. -/
theorem prod_pat {M : Type*} [CommMonoid M] {h : ℝ → M} (h0 : h 0 = 1) (l : Fin T × Slot L) :
    ∀ {ls : List (Letter L T)}, ls.Pairwise (fun a b => letterPer a ≠ letterPer b) →
      (ls.map fun a => h (pat a l)).prod = h (lsSigns ls l)
  | [], _ => by simp [lsSigns, h0]
  | b :: ls, hp => by
    obtain ⟨hb, hp⟩ := List.pairwise_cons.1 hp
    rw [List.map_cons, List.prod_cons, prod_pat h0 l hp, lsSigns_cons]
    by_cases e : letterPer b = locPer l
    · rw [lsSigns_eq_zero fun c hc => e ▸ (hb c hc).symm, h0, mul_one, add_zero]
    · rw [pat_eq_zero e, h0, one_mul, zero_add]

theorem monoChar_eq (C : Finset (Fin T × Slot L)) (a : Letter L T) :
    monoChar C a = ∏ l ∈ C, SignExpansion.sgn (decide (pat a l < 0)) := by
  classical
  set P : Fin T × Slot L → Prop := fun l => l.1 = a.1 ∧ stepOf l.2 = a.2.1 ∧ a.2.1 < 6
  rw [← prod_filter_mul_prod_filter_not C P]
  have h1 : ∏ l ∈ C with ¬ P l, SignExpansion.sgn (decide (pat a l < 0)) = 1 :=
    prod_eq_one fun l hl => by
      rw [pat, ite_eq_right_iff.2 fun h => absurd h (mem_filter.1 hl).2]
      simp [SignExpansion.sgn]
  rw [h1, mul_one, monoChar]
  refine prod_nbij' (fun s => (a.1, s)) (fun l => l.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_inter.1 hs
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    exact mem_filter.2 ⟨h4.1, rfl, h3, h3 ▸ h4.2⟩
  · intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hl
    refine mem_inter.2 ⟨mem_filter.2 ⟨by rw [slots_toFinset]; exact mem_univ _, h3⟩,
      mem_filter.2 ⟨mem_univ _, ?_, h3 ▸ h4⟩⟩
    rw [← h2]
    exact h1
  · intro s _
    rfl
  · intro l hl
    exact Prod.ext (mem_filter.1 hl).2.1.symm rfl
  · intro s hs
    have h3 := (mem_filter.1 (mem_inter.1 hs).1).2
    have h4 := (mem_filter.1 (mem_inter.1 hs).2).2
    have e : True ∧ stepOf s = a.2.1 ∧ a.2.1 < 6 := ⟨trivial, h3, h3 ▸ h4.2⟩
    simp only [pat]
    rw [ite_eq_left_of_eq_true _ _ (eq_true e)]
    cases a.2.2 s <;> simp [SignExpansion.sgn]

/-- **The sign monomial of `C` on a word with distinct periods** is the product of the signs of
the word at the locations of `C`. -/
theorem lift_monoChar {w : FreeMonoid (Letter L T)}
    (hw : w.toList.Pairwise fun a b => letterPer a ≠ letterPer b) (C : Finset (Fin T × Slot L)) :
    FreeMonoid.lift (monoChar C) w = ∏ l ∈ C, SignExpansion.sgn (bitsOf w l) := by
  have e : ∀ ls : List (Letter L T), (ls.map (monoChar C)).prod =
      ∏ l ∈ C, (ls.map fun a => SignExpansion.sgn (decide (pat a l < 0))).prod := by
    intro ls
    induction ls with
    | nil => simp
    | cons a ls ih => simp only [List.map_cons, List.prod_cons, ih, monoChar_eq, prod_mul_distrib]
  rw [FreeMonoid.lift_apply, e]
  exact prod_congr rfl fun l _ => prod_pat (h := fun x => SignExpansion.sgn (decide (x < 0)))
    (by simp [SignExpansion.sgn]) l hw

section Phase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_comb (f : Fin T × Slot L → H) (x y : Fin T × Slot L → ℝ) :
    ⟪comb f x, comb f y⟫_ℂ = ∑ l, ∑ m, ((x l * y m : ℝ) : ℂ) * ⟪f l, f m⟫_ℂ := by
  simp only [comb, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by push_cast; ring

theorem wordSum_ofList (f : Fin T × Slot L → H) (ls : List (Letter L T)) :
    (ls.map (letterCoupling f)).sum = comb f (lsSigns ls) := by
  have h := wordSum_eq f (FreeMonoid.ofList ls)
  rw [toAdd_signs, FreeMonoid.toList_ofList] at h
  exact h

/-- The phase of the Weyl relations along a word with the signs `s`: the pairs `l, m` with `m`
earlier than `l`. -/
noncomputable def phaseSum (f : Fin T × Slot L → H) (s : Fin T × Slot L → ℝ) : ℝ :=
  ∑ l, ∑ m, if perKey (locPer m) < perKey (locPer l) then (⟪f l, f m⟫_ℂ).im * (s l * s m) else 0

/-- **The phase of the Weyl relations along a word listed latest first** is a sum over the ordered
pairs of locations, the later one first. -/
theorem wordPhase_sorted (f : Fin T × Slot L → H) : ∀ {ls : List (Letter L T)},
    ls.Pairwise (fun a b => perKey (letterPer b) < perKey (letterPer a)) →
      wordPhase (letterCoupling f) ls = cexp (-((phaseSum f (lsSigns ls) / 2 : ℝ) : ℂ) * I)
  | [], _ => by
    have h0 : lsSigns ([] : List (Letter L T)) = 0 := by funext l; simp [lsSigns]
    simp [wordPhase, phaseSum, h0]
  | a :: ls, hls => by
    obtain ⟨ha, hls⟩ := List.pairwise_cons.1 hls
    rw [wordPhase, wordPhase_sorted f hls, ← Complex.exp_add]
    congr 1
    have hp : ∀ x, pat a x ≠ 0 → perKey (locPer x) = perKey (letterPer a) := fun x h => by
      by_contra e
      exact h (pat_eq_zero fun e' => e (by rw [e']))
    have hr : ∀ x, lsSigns ls x ≠ 0 → perKey (locPer x) < perKey (letterPer a) := fun x h => by
      by_contra e
      refine h (lsSigns_eq_zero fun b hb e' => e ?_)
      rw [← e']
      exact ha b hb
    have key : ∀ l m, pat a l * lsSigns ls m * (⟪f l, f m⟫_ℂ).im +
        (if perKey (locPer m) < perKey (locPer l) then
          (⟪f l, f m⟫_ℂ).im * (lsSigns ls l * lsSigns ls m) else 0) =
        if perKey (locPer m) < perKey (locPer l) then (⟪f l, f m⟫_ℂ).im *
          (lsSigns (a :: ls) l * lsSigns (a :: ls) m) else 0 := by
      intro l m
      simp only [lsSigns_cons]
      split_ifs with hk
      · have h0 : pat a m * (pat a l + lsSigns ls l) = 0 := by
          by_cases hpm : pat a m = 0
          · rw [hpm, zero_mul]
          · have e1 := hp m hpm
            have h1 : pat a l = 0 := by
              by_contra h
              have := hp l h
              omega
            have h2 : lsSigns ls l = 0 := by
              by_contra h
              have := hr l h
              omega
            rw [h1, h2, add_zero, mul_zero]
        linear_combination (-(⟪f l, f m⟫_ℂ).im) * h0
      · have h0 : pat a l * lsSigns ls m = 0 := by
          by_cases hpl : pat a l = 0
          · rw [hpl, zero_mul]
          · have e1 := hp l hpl
            have h2 : lsSigns ls m = 0 := by
              by_contra h
              have := hr m h
              omega
            rw [h2, mul_zero]
        rw [h0, zero_mul, add_zero]
    have hX : (⟪letterCoupling f a, (ls.map (letterCoupling f)).sum⟫_ℂ).im =
        ∑ l, ∑ m, pat a l * lsSigns ls m * (⟪f l, f m⟫_ℂ).im := by
      rw [wordSum_ofList, letterCoupling, inner_comb]
      simp only [Complex.im_sum, Complex.im_ofReal_mul]
    have hZ : phaseSum f (lsSigns (a :: ls)) = (⟪letterCoupling f a,
        (ls.map (letterCoupling f)).sum⟫_ℂ).im + phaseSum f (lsSigns ls) := by
      rw [hX, phaseSum, phaseSum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun m _ => (key l m).symm
    rw [hZ]
    push_cast
    ring

/-- The exponent of the vacuum kernel at the ordered pair `l, m`, with the signs `x, y` of the ket
and `x', y'` of the bra at `l, m`. -/
noncomputable def pairExp (f : Fin T × Slot L → H) (l m : Fin T × Slot L) (x y x' y' : ℝ) : ℂ :=
  ((-(if perKey (locPer m) < perKey (locPer l) then (⟪f l, f m⟫_ℂ).im * (x * y - x' * y')
      else 0) / 2 + (⟪f l, f m⟫_ℂ).im * x' * y / 2 : ℝ) : ℂ) * I -
    (((⟪f l, f m⟫_ℂ).re * (x - x') * (y - y') / 4 : ℝ) : ℂ)

theorem canon_sorted {w : FreeMonoid (Letter L T)} (hw : IsCanon w) :
    w.toList.Pairwise fun a b => perKey (letterPer b) < perKey (letterPer a) := by
  have h := canon_pairwise (T := T) (φ := fun t : Fin T => t) strictMono_id
  rw [← hw, List.pairwise_map] at h
  exact h

/-- **The vacuum kernel on the words of the circuit** is the exponential of a sum over the ordered
pairs of locations of a function of their signs on the ket and on the bra
(`docs/research/noncommuting_bath_proof.md`, Lemma 1 and Remark 1, with `T = 1`). -/
theorem vacKernel_canon (f : Fin T × Slot L → H) {w w' : FreeMonoid (Letter L T)}
    (hw : IsCanon w) (hw' : IsCanon w') :
    vacKernel (letterCoupling f) w w' = cexp (∑ l, ∑ m, pairExp f l m
      (lsSigns w.toList l) (lsSigns w.toList m) (lsSigns w'.toList l) (lsSigns w'.toList m)) := by
  set s := lsSigns w.toList
  set s' := lsSigns w'.toList
  have e1 : wordSum (letterCoupling f) w = comb f s := wordSum_ofList f w.toList
  have e2 : wordSum (letterCoupling f) w' = comb f s' := wordSum_ofList f w'.toList
  have hn : ‖comb f s - comb f s'‖ ^ 2 =
      ∑ l, ∑ m, (s l - s' l) * (s m - s' m) * (⟪f l, f m⟫_ℂ).re := by
    rw [sub_eq_add_neg, ← comb_neg, ← comb_add, @norm_sq_eq_re_inner ℂ, inner_comb]
    simp only [RCLike.re_to_complex, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply,
      Pi.neg_apply, sub_eq_add_neg]
  have hi : (⟪comb f s', comb f s⟫_ℂ).im = ∑ l, ∑ m, s' l * s m * (⟪f l, f m⟫_ℂ).im := by
    rw [inner_comb]
    simp only [Complex.im_sum, Complex.im_ofReal_mul]
  rw [vacKernel, e1, e2, wordPhase_sorted f (canon_sorted hw),
    wordPhase_sorted f (canon_sorted hw'), hn, hi, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, phaseSum, pairExp]
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  split_ifs <;> push_cast <;> ring

end Phase

end LocalDecoder.Sweep.Circuit
