/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Level
import FTQCLean.Codes.Quantum.TransversalT.Enumerators

/-!
# A length bound for every level and every Z distance

Let `D` be a binary linear code of length `n` whose weights are all divisible by `2^(l+1)`, and
let `x` be a word of odd weight such that every weight in `x + D` is congruent to `wt x` modulo
`2^(l+1)` and every `u ∈ D^⊥` with `x · u ≠ 0` has weight at least `d ≥ 2`. These are the X
stabilizers and a logical X operator of a CSS code with a transversal gate of level `l + 1` and
Z distance `d` (`ResidualHilbert.lean`). Then `n + 1 ≥ 2^l (d + 1)` (`two_pow_mul_le`).

At `d = 3` this is again `n ≥ 2^(l+2) - 1` (`Level.two_pow_succ_le`, which needs only the parity
of `wt x`). At level 3 (`T`) it gives `n ≥ 23` for `d = 5` and `n ≥ 31` for `d = 7`, weaker than
the linear-programming bounds `29` and `39` (`Length.lean`), which also use the X distance and
hold only at level 3.

## Proof

By induction on the level, through a residual code, as in the proof of the Griesmer bound.

* *Level 1* (`le_card`): all weights of `D` are even, so the all-ones word lies in `D^⊥`, and
  `x · 1 = wt x` is odd; it is a Z logical of weight `n`, so `n ≥ d`.
* *Residual* (`isLevelCode_res`): for `a ∈ D`, restrict `D` and `x` to the coordinates where
  `a` vanishes and the column of `D` is nonzero (`resSet`). From
  `wt (a + v) + 2 |a ∧ v| = wt a + wt v` the overlaps `|a ∧ b|`, `|a ∧ (x + b)|` are divisible
  by `2^l` (`overlap_dvd`), so the restriction has level `l`. A Z logical of the restriction,
  extended by zero, is a Z logical of the same weight (`dotProduct_ext`), so the Z distance is
  kept. Columns where `x` is nonzero are nonzero, since `d ≥ 2`.
* *A heavy word* (`exists_card_resSet`): `2 ∑_{y ∈ D} wt y = |D| · #(nonzero columns)`, so a word
  of largest weight vanishes on fewer than half of the nonzero columns: the residual has length
  `n'` with `2 n' + 1 ≤ n`.
-/

open Finset

namespace TransversalT.Level

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- X stabilizers `D` and a logical X operator `x` of a CSS code with a transversal gate of level
`l` and Z distance at least `d`. -/
structure IsLevelCode (D : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) (l d : ℕ) : Prop where
  weight_D : ∀ a ∈ D, (2 : ℤ) ^ l ∣ hammingNorm a
  weight_coset : ∀ a ∈ D, (2 : ℤ) ^ l ∣ (hammingNorm (x + a) : ℤ) - hammingNorm x
  odd : Odd (hammingNorm x)
  zDist : ∀ u ∈ D.dual, x ⬝ᵥ u ≠ 0 → d ≤ hammingNorm u

variable {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {l d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem eq_one_iff_ne_zero {a : ZMod 2} : a = 1 ↔ a ≠ 0 := by
  revert a; decide

omit [DecidableEq ι] in
theorem hammingNorm_eq_card_one (v : ι → ZMod 2) :
    hammingNorm v = #{i | v i = 1} := by
  simp only [hammingNorm, eq_one_iff_ne_zero]

omit [DecidableEq ι] in
/-- The all-ones word is a Z logical: a code with a transversal gate of level at least 1 and
Z distance `d` has at least `d` qubits. -/
theorem le_card (h : IsLevelCode D x (l + 1) d) : d ≤ Fintype.card ι := by
  have hdot : ∀ v : ι → ZMod 2, v ⬝ᵥ (fun _ => 1) = (hammingNorm v : ZMod 2) := fun v => by
    rw [dotProduct_eq_card, hammingNorm_eq_card_one]
    simp
  have hu : (fun _ => (1 : ZMod 2)) ∈ D.dual := LinearCode.mem_dual.2 fun b hb => by
    rw [hdot, ZMod.natCast_eq_zero_iff_even, even_iff_two_dvd]
    have := h.weight_D b hb
    rw [pow_succ] at this
    exact_mod_cast dvd_trans (Dvd.intro_left _ rfl) this
  have hx : x ⬝ᵥ (fun _ => 1) ≠ 0 := by
    rw [hdot, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
    exact h.odd
  have := h.zDist _ hu hx
  simpa [hammingNorm] using this

omit [DecidableEq ι] in
/-- A coordinate where `x` is nonzero carries a nonzero column of `D`. -/
theorem exists_mem_ne_zero (h : IsLevelCode D x l d) (hd : 2 ≤ d) {i : ι} (hi : x i ≠ 0) :
    ∃ b ∈ D, b i ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have hu : Pi.single i 1 ∈ D.dual := LinearCode.mem_dual.2 fun y hy => by
    simpa [dotProduct_single] using hc y hy
  have := h.zDist _ hu (by simpa [dotProduct_single] using hi)
  simp only [hammingNorm, Pi.single_apply] at this
  exact absurd (this.trans (card_le_one.2 fun a ha b hb => by simp_all)) (by omega)

/-- The coordinates with a nonzero column of `D` on which `a` vanishes. -/
noncomputable def resSet (D : LinearCode (ZMod 2) ι) (a : ι → ZMod 2) : Finset ι := by
  classical
  exact {i | a i = 0 ∧ ∃ b ∈ D, b i ≠ 0}

/-- Restriction of words to `resSet D a`. -/
noncomputable def res (D : LinearCode (ZMod 2) ι) (a : ι → ZMod 2) :
    (ι → ZMod 2) →ₗ[ZMod 2] (resSet D a → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val

theorem mem_resSet {a : ι → ZMod 2} {i : ι} :
    i ∈ resSet D a ↔ a i = 0 ∧ ∃ b ∈ D, b i ≠ 0 := by
  classical
  simp [resSet]

/-- Weight of a restriction: `wt (res v) + |a ∧ v| = wt v` for `v` supported on nonzero
columns. -/
theorem hammingNorm_res {a v : ι → ZMod 2} (hv : ∀ i, v i ≠ 0 → ∃ b ∈ D, b i ≠ 0) :
    hammingNorm (res D a v) + #{i | a i = 1 ∧ v i = 1} = hammingNorm v := by
  classical
  have h1 : hammingNorm (res D a v) = #((resSet D a).filter fun i => v i ≠ 0) := by
    rw [hammingNorm, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    rw [mem_map, mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.property, (mem_filter.1 hj).2⟩
    · rintro ⟨hi, hvi⟩
      exact ⟨⟨i, hi⟩, mem_filter.2 ⟨mem_univ _, hvi⟩, rfl⟩
  rw [h1, hammingNorm, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_resSet]
    constructor
    · rintro (⟨-, hvi⟩ | ⟨-, hvi⟩)
      · exact hvi
      · rw [hvi]; exact one_ne_zero
    · intro hvi
      by_cases hai : a i = 0
      · exact Or.inl ⟨⟨hai, hv i hvi⟩, hvi⟩
      · exact Or.inr ⟨eq_one_iff_ne_zero.2 hai, eq_one_iff_ne_zero.2 hvi⟩
  · refine disjoint_left.2 fun i h1 h2 => ?_
    simp only [mem_filter, mem_univ, true_and, mem_resSet] at h1 h2
    rw [h1.1.1] at h2
    exact zero_ne_one h2.1

omit [DecidableEq ι] in
/-- If `wt a ≡ 0` and `wt (a + v) ≡ wt v` modulo `2P`, then `|a ∧ v| ≡ 0` modulo `P`. -/
theorem overlap_dvd {P : ℤ} {a v : ι → ZMod 2} (ha : 2 * P ∣ hammingNorm a)
    (hav : 2 * P ∣ (hammingNorm (a + v) : ℤ) - hammingNorm v) :
    P ∣ (#{i | a i = 1 ∧ v i = 1} : ℕ) := by
  have h := hammingNorm_add_add_two_mul a v
  have h2 : (2 : ℤ) * (#{i | a i = 1 ∧ v i = 1} : ℕ) =
      hammingNorm a - ((hammingNorm (a + v) : ℤ) - hammingNorm v) := by
    have : ((hammingNorm (a + v) + 2 * #{i | a i = 1 ∧ v i = 1} : ℕ) : ℤ) =
        ((hammingNorm a + hammingNorm v : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have : (2 : ℤ) * P ∣ 2 * (#{i | a i = 1 ∧ v i = 1} : ℕ) := h2 ▸ dvd_sub ha hav
  exact (mul_dvd_mul_iff_left two_ne_zero).1 this

/-- Extension by zero from `resSet D a` to all coordinates. -/
noncomputable def ext (D : LinearCode (ZMod 2) ι) (a : ι → ZMod 2) (u : resSet D a → ZMod 2) :
    ι → ZMod 2 := by
  classical
  exact fun i => if h : i ∈ resSet D a then u ⟨i, h⟩ else 0

theorem dotProduct_ext {a : ι → ZMod 2} (v : ι → ZMod 2) (u : resSet D a → ZMod 2) :
    v ⬝ᵥ ext D a u = res D a v ⬝ᵥ u := by
  classical
  rw [dotProduct, ← sum_subset (subset_univ (resSet D a)) fun i _ hi => by simp [ext, hi],
    ← sum_coe_sort, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp [ext, i.property, res]

theorem hammingNorm_ext_le {a : ι → ZMod 2} (u : resSet D a → ZMod 2) :
    hammingNorm (ext D a u) ≤ hammingNorm u := by
  classical
  rw [hammingNorm, hammingNorm, ← card_map (Function.Embedding.subtype _)]
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi
  by_cases h : i ∈ resSet D a
  · rw [mem_map]
    refine ⟨⟨i, h⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [ext, h] using hi.2
  · exact absurd (by simp [ext, h]) hi.2

/-- **The residual code.** Restricting to the nonzero columns on which a word `a ∈ D` vanishes
lowers the level by one and keeps the Z distance. -/
theorem isLevelCode_res (h : IsLevelCode D x (l + 2) d) (hd : 2 ≤ d) {a : ι → ZMod 2}
    (ha : a ∈ D) : IsLevelCode (D.map (res D a)) (res D a x) (l + 1) d := by
  have hP : (2 : ℤ) ^ (l + 2) = 2 * 2 ^ (l + 1) := by ring
  have hwD := fun b hb => hP ▸ h.weight_D b hb
  have hwC := fun b hb => hP ▸ h.weight_coset b hb
  have supD : ∀ b ∈ D, ∀ i, b i ≠ 0 → ∃ c ∈ D, c i ≠ 0 := fun b hb i hi => ⟨b, hb, hi⟩
  have supX : ∀ b ∈ D, ∀ i, (x + b) i ≠ 0 → ∃ c ∈ D, c i ≠ 0 := by
    intro b hb i hi
    by_cases hx : x i = 0
    · exact ⟨b, hb, by simpa [hx] using hi⟩
    · exact exists_mem_ne_zero h hd hx
  have cX : ∀ b ∈ D, (2 : ℤ) ^ (l + 1) ∣ (#{i | a i = 1 ∧ (x + b) i = 1} : ℕ) := by
    intro b hb
    refine overlap_dvd (hwD a ha) ?_
    have e1 := hwC (a + b) (D.add_mem ha hb)
    have e2 := hwC b hb
    rw [show a + (x + b) = x + (a + b) by abel]
    have := dvd_sub e1 e2
    rwa [sub_sub_sub_cancel_right] at this
  have hres : ∀ v, (∀ i, v i ≠ 0 → ∃ c ∈ D, c i ≠ 0) →
      (hammingNorm (res D a v) : ℤ) = hammingNorm v - (#{i | a i = 1 ∧ v i = 1} : ℕ) := by
    intro v hv
    have := hammingNorm_res (a := a) hv
    omega
  refine ⟨fun b' hb' => ?_, fun b' hb' => ?_, ?_, fun u hu hxu => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hb'
    rw [hres b (supD b hb)]
    refine dvd_sub (dvd_trans (Dvd.intro_left _ rfl) (hwD b hb)) (overlap_dvd (hwD a ha) ?_)
    have := dvd_sub (hwD (a + b) (D.add_mem ha hb)) (hwD b hb)
    exact this
  · obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hb'
    rw [← map_add, hres _ (supX b hb), hres x (by simpa using supX 0 D.zero_mem)]
    have e := dvd_trans (Dvd.intro_left _ rfl) (hwC b hb)
    have c0 := cX 0 D.zero_mem
    simp only [add_zero] at c0
    have := dvd_sub (dvd_sub e (cX b hb)) (dvd_neg.2 c0)
    convert this using 1
    ring
  · have c0 := cX 0 D.zero_mem
    simp only [add_zero] at c0
    have h2 : (2 : ℤ) ∣ (#{i | a i = 1 ∧ x i = 1} : ℕ) :=
      dvd_trans (by rw [pow_succ]; exact Dvd.intro_left _ rfl) c0
    have h2' : 2 ∣ #{i | a i = 1 ∧ x i = 1} := by exact_mod_cast h2
    have := hammingNorm_res (D := D) (a := a) (v := x) (by simpa using supX 0 D.zero_mem)
    have ho := h.odd
    rw [Nat.odd_iff] at ho ⊢
    omega
  · have hu' : ext D a u ∈ D.dual := LinearCode.mem_dual.2 fun b hb => by
      rw [dotProduct_ext]
      exact LinearCode.mem_dual.1 hu _ (Submodule.mem_map_of_mem hb)
    have := h.zDist _ hu' (by rwa [dotProduct_ext])
    exact this.trans (hammingNorm_ext_le u)

omit [Fintype ι] [DecidableEq ι] in
theorem two_mul_card_ne_zero {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] (j : ι) :
    2 * #{y : D | (y : ι → ZMod 2) j ≠ 0} =
      if ∃ y : D, (y : ι → ZMod 2) j ≠ 0 then Fintype.card D else 0 := by
  classical
  have h := congrArg (fun f => ∑ y : D, f y) (funext fun y : D => sg_eq ((y : ι → ZMod 2) j))
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at h
  split_ifs with hc
  · rw [sum_sg_eq_zero _ (fun a b => by simp) hc] at h
    have : ((2 * #{y : D | (y : ι → ZMod 2) j ≠ 0} : ℕ) : ℤ) = Fintype.card D := by
      push_cast
      linarith
    exact_mod_cast this
  · push Not at hc
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, card_eq_zero, filter_eq_empty_iff]
    exact fun y _ => not_not.2 (hc y)

omit [DecidableEq ι] in
/-- `2 ∑_{y ∈ D} wt y = |D| · #(nonzero columns)`. -/
theorem two_mul_sum_hammingNorm {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] :
    2 * ∑ y : D, hammingNorm (y : ι → ZMod 2) =
      Fintype.card D * #{j | ∃ y : D, (y : ι → ZMod 2) j ≠ 0} := by
  classical
  simp only [hammingNorm, card_filter]
  rw [sum_comm, mul_sum]
  simp only [← card_filter, two_mul_card_ne_zero]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- **A heavy word.** Some `a ∈ D` vanishes on fewer than half of the coordinates. -/
theorem exists_card_resSet (h : IsLevelCode D x l d) (hd : 2 ≤ d) :
    ∃ a ∈ D, 2 * #(resSet D a) + 1 ≤ Fintype.card ι := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  set N : Finset ι := {j | ∃ y : D, (y : ι → ZMod 2) j ≠ 0} with hN
  have hpos : 0 < #N := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      push Not at hc
      have : hammingNorm x = 0 := by simp [hammingNorm, hc]
      exact Nat.not_even_iff_odd.2 h.odd (this ▸ ⟨0, rfl⟩)
    exact card_pos.2 ⟨i, by simpa [hN] using exists_mem_ne_zero h hd hi⟩
  obtain ⟨a, -, hmax⟩ := exists_max_image univ (fun y : D => hammingNorm (y : ι → ZMod 2))
    univ_nonempty
  refine ⟨a, a.property, ?_⟩
  have hsum : ∑ y : D, hammingNorm (y : ι → ZMod 2) ≤
      ∑ y : D, (if y = 0 then 0 else hammingNorm (a : ι → ZMod 2)) := by
    refine sum_le_sum fun y _ => ?_
    split_ifs with hy
    · simp [hy]
    · exact hmax y (mem_univ _)
  rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at hsum
  have hcard : #(univ.filter fun y : D => ¬ y = 0) + 1 = Fintype.card D := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ]
    have := Fintype.card_pos (α := D)
    omega
  have hS : #(resSet D a) + hammingNorm (a : ι → ZMod 2) = #N := by
    have e1 : resSet D a = N.filter fun i => (a : ι → ZMod 2) i = 0 := by
      ext i
      simp [mem_resSet, hN, and_comm]
    have e2 : (univ.filter fun i => (a : ι → ZMod 2) i ≠ 0) =
        N.filter fun i => ¬ (a : ι → ZMod 2) i = 0 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hN]
      exact ⟨fun h => ⟨⟨a, h⟩, h⟩, fun h => h.2⟩
    rw [hammingNorm, e1, e2, card_filter_add_card_filter_not]
  have h2 := two_mul_sum_hammingNorm (D := D)
  rw [← hN] at h2
  have hN' : #N ≤ Fintype.card ι := card_le_univ _
  set c := #(univ.filter fun y : D => ¬ y = 0)
  set w := hammingNorm (a : ι → ZMod 2)
  by_contra hcon
  have hw : 2 * w ≤ #N := by omega
  have := Nat.mul_le_mul_left c hw
  rw [← hcard] at h2
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Length bound for every level and every Z distance.** If `D` has all weights divisible by
`2^(l+1)`, the coset `x + D` has all weights congruent to `wt x` modulo `2^(l+1)`, `wt x` is odd,
and every `u ∈ D^⊥` with `x · u ≠ 0` has weight at least `d ≥ 2`, then
`n + 1 ≥ 2^l (d + 1)`. -/
theorem two_pow_mul_le (l : ℕ) {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} [Fintype ι]
    (h : IsLevelCode D x (l + 1) d) (hd : 2 ≤ d) :
    2 ^ l * (d + 1) ≤ Fintype.card ι + 1 := by
  classical
  induction l generalizing ι with
  | zero =>
    have := le_card h
    omega
  | succ l ih =>
    obtain ⟨a, ha, hS⟩ := exists_card_resSet h hd
    have := ih (isLevelCode_res h hd ha)
    rw [Fintype.card_coe] at this
    rw [pow_succ]
    nlinarith

end TransversalT.Level
