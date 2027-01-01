/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.BoseShrikhandeParker

/-!
# Tarry's Theorem (`¬ HasMOLS 6 2`) and Complete Classification of Pairs of MOLS

Euler (1782) posed the thirty-six officers problem — whether there exists a pair of mutually
orthogonal Latin squares of order `6` (`LatinSquares.HasMOLS 6 2`) — and conjectured that no pair
exists for any order `n ≡ 2 (mod 4)`. Gaston Tarry (1900) proved by exhaustive case analysis that
order `6` has no solution, while Bose, Shrikhande, and Parker (1960) disproved Euler's conjecture
for every `n ≥ 10` (`LatinSquares.hasMOLS_two_of_ne_two_ne_six` in
`FTQCLean/Classical/Designs/BoseShrikhandeParker.lean`).

This file proves Tarry's theorem (`LatinSquares.not_hasMOLS_six_two`) and combines it with
`LatinSquares.not_hasMOLS_two_two` and `LatinSquares.hasMOLS_two_of_ne_two_ne_six` to obtain the
complete classification of pairs of mutually orthogonal Latin squares for every order `n : ℕ`.

## Proof overview

1. **Symmetry reduction**: any orthogonal pair `(L, M)` of Latin squares on `Fin 6` normalizes
   to row `0` of both `L` and `M` equal to `id`, column `0` of `L` equal to `id`, and column `0`
   of `M` equal to a derangement of `{1, 2, 3, 4, 5}` fixing `0`. Simultaneous conjugation by a
   permutation fixing `0` reduces column `0` of `M` to one of two canonical cycle types:
   the 5-cycle `(1 2 3 4 5)` (`col0C5`) or the product `(1 2)(3 4 5)` (`col0C23`).
2. **Exact-cover bitmask refutation**: each interior placement `(r, c, L r c, M r c)` sets 6 bits
   among `216` constraints (`6 × 36`: cell, `L`-row, `L`-col, `M`-row, `M`-col, and `(L, M)` pair).
   For any orthogonal pair `(L, M)`, every bit `< 216` is hit by a unique cell and distinct cells
   have bitwise-disjoint 6-bit masks. A compact preorder exact-cover refutation certificate
   (`wordsC5`, `wordsC23`) is verified directly in the Lean kernel (`decide +kernel`).

## Main results

* `LatinSquares.not_hasMOLS_six_two`: **Tarry's theorem (1900)** — there is no pair of mutually
  orthogonal Latin squares of order `6` (`¬ HasMOLS 6 2`).
* `LatinSquares.hasMOLS_two_iff`: **complete classification of pairs of MOLS** (Euler 1782;
  Tarry 1900; Bose–Shrikhande–Parker 1960) — `HasMOLS n 2 ↔ n ≠ 2 ∧ n ≠ 6`.

## References

* L. Euler, *Recherches sur une nouvelle espèce de quarrés magiques*, Verhandelingen uitgegeven
  door het Zeeuwsch Genootschap der Wetenschappen te Vlissingen **9** (1782), 85–239.
* G. Tarry, *Le problème des 36 officiers*, Compte Rendu de l'Association Française pour
  l'Avancement des Sciences **1** (1900), 122–123; **2** (1901), 170–203.
* R. C. Bose, S. S. Shrikhande, and E. T. Parker, *Further results on the construction of mutually
  orthogonal Latin squares and the falsity of Euler's conjecture*, Canad. J. Math. **12** (1960),
  189–203.
-/

namespace LatinSquares

namespace Tarry

/-! ### Exact-cover 216-bit encoding and balanced lookup tree -/

/-- Six-bit exact-cover mask of placing `(L r c, M r c) = (a, b)` on `Fin 6 × Fin 6`.
Bit layout (`0..215`): cell `(r, c)`, `L`-row `(r, a)`, `L`-col `(c, a)`, `M`-row `(r, b)`,
`M`-col `(c, b)`, and pair `(a, b)`. -/
def optMask (r c a b : ℕ) : ℕ :=
  (1 <<< (6 * r + c)) |||
  (1 <<< (36 + 6 * r + a)) |||
  (1 <<< (72 + 6 * c + a)) |||
  (1 <<< (108 + 6 * r + b)) |||
  (1 <<< (144 + 6 * c + b)) |||
  (1 <<< (180 + 6 * a + b))

private theorem testBit_one_shiftLeft (m k : ℕ) :
    (1 <<< m).testBit k = decide (k = m) := by
  apply Bool.eq_iff_iff.2
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
  omega

private theorem testBit_optMask (r c a b k : ℕ) :
    (optMask r c a b).testBit k = true ↔
      k = 6 * r + c ∨ k = 36 + 6 * r + a ∨ k = 72 + 6 * c + a ∨
        k = 108 + 6 * r + b ∨ k = 144 + 6 * c + b ∨ k = 180 + 6 * a + b := by
  simp only [optMask, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq]
  tauto

private theorem land_optMask_eq_zero {r c a b r' c' a' b' : ℕ}
    (hr : r < 6) (hc : c < 6) (ha : a < 6) (hb : b < 6)
    (hr' : r' < 6) (hc' : c' < 6) (ha' : a' < 6) (hb' : b' < 6)
    (hrc : ¬ (r = r' ∧ c = c'))
    (hra : ¬ (r = r' ∧ a = a'))
    (hca : ¬ (c = c' ∧ a = a'))
    (hrb : ¬ (r = r' ∧ b = b'))
    (hcb : ¬ (c = c' ∧ b = b'))
    (hab : ¬ (a = a' ∧ b = b')) :
    optMask r c a b &&& optMask r' c' a' b' = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_contra h
  have h1 : (optMask r c a b).testBit k = true := by
    cases h1 : (optMask r c a b).testBit k <;> simp_all
  have h2 : (optMask r' c' a' b').testBit k = true := by
    cases h2 : (optMask r' c' a' b').testBit k <;> simp_all
  rw [testBit_optMask] at h1 h2
  omega

/-- Balanced binary tree for fast kernel lookup indexed by low bits of `ℕ`. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

/-- Look up index `i` in a `BTree` by testing its low bit recursively. -/
def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, i => if i &&& 1 == 0 then l.get (i >>> 1) else r.get (i >>> 1)

/-- Build a balanced binary tree of depth `d` tabulating `f` on `0, ..., 2^d - 1`. -/
def BTree.ofFun {α : Type} : ℕ → (ℕ → α) → BTree α
  | 0, f => .leaf (f 0)
  | d + 1, f =>
    .node (BTree.ofFun d fun i => f (2 * i)) (BTree.ofFun d fun i => f (2 * i + 1))

private theorem BTree.get_ofFun {α : Type} :
    ∀ (d : ℕ) (f : ℕ → α) (k : ℕ), k < 2 ^ d → (BTree.ofFun d f).get k = f k
  | 0, f, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | d + 1, f, k, hk => by
    simp only [BTree.ofFun, BTree.get]
    have hdiv : k >>> 1 = k / 2 := Nat.shiftRight_eq_div_pow k 1
    have hmod : k &&& 1 = k % 2 := Nat.and_one_is_mod k
    rw [hdiv, hmod]
    split_ifs with h
    · have hm : k % 2 = 0 := of_decide_eq_true h
      rw [BTree.get_ofFun d _ (k / 2) (by omega)]
      congr 1; omega
    · have hm : k % 2 ≠ 0 := fun he => h (decide_eq_true he)
      rw [BTree.get_ofFun d _ (k / 2) (by omega)]
      congr 1; omega

/-- Bitmask covering row `0` (`L 0 j = M 0 j = j`) and column `0` (`L i 0 = i`,
`M i 0 = col0 i`). -/
def initCov (col0 : Fin 6 → Fin 6) : ℕ :=
  (List.finRange 6).foldl (fun acc j => acc ||| optMask 0 j.val j.val j.val) 0 |||
  (List.finRange 6).foldl (fun acc i => acc ||| optMask i.val 0 i.val (col0 i).val) 0

/-- All 6-bit placement masks on `Fin 6 × Fin 6` compatible with `init`. -/
def allValidOpts (init : ℕ) : List ℕ :=
  (List.range 6).flatMap fun r =>
  (List.range 6).flatMap fun c =>
  (List.range 6).flatMap fun a =>
  (List.range 6).flatMap fun b =>
    let m := optMask r c a b
    if init &&& m == 0 then [m] else []

/-- Lookup table mapping each bit index `k < 256` to all valid placement masks hitting bit `k`. -/
def buildTable (init : ℕ) : BTree (List ℕ) :=
  let opts := allValidOpts init
  BTree.ofFun 8 fun k => opts.filter fun m => m.testBit k

private theorem mem_allValidOpts {init : ℕ} {r c a b : Fin 6}
    (hdisj : init &&& optMask r.val c.val a.val b.val = 0) :
    optMask r.val c.val a.val b.val ∈ allValidOpts init := by
  simp only [allValidOpts, List.mem_flatMap, List.mem_range]
  refine ⟨r.val, r.isLt, c.val, c.isLt, a.val, a.isLt, b.val, b.isLt, ?_⟩
  simp [hdisj]

private theorem mem_buildTable_get {init k : ℕ} (hk : k < 256) {r c a b : Fin 6}
    (hdisj : init &&& optMask r.val c.val a.val b.val = 0)
    (hbit : (optMask r.val c.val a.val b.val).testBit k = true) :
    optMask r.val c.val a.val b.val ∈ (buildTable init).get k := by
  rw [buildTable, BTree.get_ofFun 8 _ k hk, List.mem_filter]
  exact ⟨mem_allValidOpts hdisj, hbit⟩

/-! ### Exact-cover preorder refutation checker and soundness -/

/-- Pop one byte (`0..254`, stored as `b + 1` in little-endian base-256 chunks) from the stream. -/
def nextByte : ℕ → List ℕ → Option (ℕ × ℕ × List ℕ)
  | 0, [] => none
  | 0, w :: ws =>
    if w == 0 then none
    else some ((w &&& 255) - 1, w >>> 8, ws)
  | w, ws => some ((w &&& 255) - 1, w >>> 8, ws)

/-- Structurally recursive list loop over candidate option masks for one exact-cover constraint. -/
def checkOpts (step : ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)) (cov : ℕ) :
    List ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], cur, ws => some (cur, ws)
  | m :: ms, cur, ws =>
    if cov &&& m == 0 then
      match step (cov ||| m) cur ws with
      | none => none
      | some (cur', ws') => checkOpts step cov ms cur' ws'
    else
      checkOpts step cov ms cur ws

/-- Exact-cover refutation checker: verifies that every extension of `cov` using masks from `tbl`
reaches a contradiction within `fuel` steps, consuming constraint indices from `(cur, ws)`. -/
def checkTree (tbl : BTree (List ℕ)) :
    ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, cov, cur, ws =>
    match nextByte cur ws with
    | none => none
    | some (k, cur', ws') =>
      if 216 ≤ k || cov.testBit k then none
      else checkOpts (checkTree tbl fuel) cov (tbl.get k) cur' ws'

private theorem checkOpts_sound {step : ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)}
    {cov m : ℕ} {ms : List ℕ} {cur : ℕ} {ws : List ℕ}
    (hm : m ∈ ms) (hdisj : cov &&& m = 0)
    (hok : (checkOpts step cov ms cur ws).isSome = true) :
    ∃ cur' ws', (step (cov ||| m) cur' ws').isSome = true := by
  induction ms generalizing cur ws with
  | nil => cases hm
  | cons x xs ih =>
    simp only [checkOpts] at hok
    rcases List.mem_cons.1 hm with rfl | hmem
    · simp only [hdisj, beq_self_eq_true, ↓reduceIte] at hok
      cases hst : step (cov ||| m) cur ws with
      | none => simp [hst] at hok
      | some p => exact ⟨cur, ws, by simp [hst]⟩
    · by_cases hx : cov &&& x = 0
      · simp only [hx, beq_self_eq_true, ↓reduceIte] at hok
        cases hst : step (cov ||| x) cur ws with
        | none => simp [hst] at hok
        | some p =>
          rw [hst] at hok
          exact ih hmem hok
      · have hxf : (cov &&& x == 0) = false := beq_false_of_ne hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hok
        exact ih hmem hok

/-- A covered bitmask `cov` is consistent with `(L, M)` if every cell's 6-bit mask is either
completely disjoint from `cov` or completely contained in `cov`. -/
private def Consistent (L M : Fin 6 → Fin 6 → Fin 6) (cov : ℕ) : Prop :=
  ∀ r c : Fin 6,
    let m := optMask r.val c.val (L r c).val (M r c).val
    cov &&& m = 0 ∨ cov &&& m = m

private theorem cell_masks_disjoint {L M : Fin 6 → Fin 6 → Fin 6}
    (hL : IsLatin L) (hM : IsLatin M) (hO : Orthogonal L M)
    {r c r' c' : Fin 6} (hne : (r, c) ≠ (r', c')) :
    optMask r.val c.val (L r c).val (M r c).val &&&
      optMask r'.val c'.val (L r' c').val (M r' c').val = 0 := by
  refine land_optMask_eq_zero r.isLt c.isLt (L r c).isLt (M r c).isLt
    r'.isLt c'.isLt (L r' c').isLt (M r' c').isLt ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨hr, hc⟩
    exact hne (Prod.ext (Fin.ext hr) (Fin.ext hc))
  · rintro ⟨hr, ha⟩
    have hr' : r = r' := Fin.ext hr
    subst hr'
    exact hne (Prod.ext rfl ((hL.1 r).1 (Fin.ext ha)))
  · rintro ⟨hc, ha⟩
    have hc' : c = c' := Fin.ext hc
    subst hc'
    exact hne (Prod.ext ((hL.2 c).1 (Fin.ext ha)) rfl)
  · rintro ⟨hr, hb⟩
    have hr' : r = r' := Fin.ext hr
    subst hr'
    exact hne (Prod.ext rfl ((hM.1 r).1 (Fin.ext hb)))
  · rintro ⟨hc, hb⟩
    have hc' : c = c' := Fin.ext hc
    subst hc'
    exact hne (Prod.ext ((hM.2 c).1 (Fin.ext hb)) rfl)
  · rintro ⟨ha, hb⟩
    exact hne (hO.1 (a₁ := (r, c)) (a₂ := (r', c')) (Prod.ext (Fin.ext ha) (Fin.ext hb)))

private theorem consistent_or_cell {L M : Fin 6 → Fin 6 → Fin 6}
    (hL : IsLatin L) (hM : IsLatin M) (hO : Orthogonal L M)
    {cov : ℕ} (hcov : Consistent L M cov) (r₀ c₀ : Fin 6) :
    Consistent L M (cov ||| optMask r₀.val c₀.val (L r₀ c₀).val (M r₀ c₀).val) := by
  intro r c
  set m₀ := optMask r₀.val c₀.val (L r₀ c₀).val (M r₀ c₀).val
  set m := optMask r.val c.val (L r c).val (M r c).val
  by_cases hrc : (r, c) = (r₀, c₀)
  · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
    right
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases m₀.testBit k <;> cases cov.testBit k <;> rfl
  · have hdisj : m₀ &&& m = 0 := by
      have h := cell_masks_disjoint hL hM hO hrc
      rw [Nat.and_comm] at h
      exact h
    have heq : (cov ||| m₀) &&& m = cov &&& m := by
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit k) hdisj
      simp only [Nat.testBit_and, Nat.zero_testBit] at hk
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases hm : m.testBit k <;> cases hm0 : m₀.testBit k <;> cases hc : cov.testBit k <;> simp_all
    change (cov ||| m₀) &&& m = 0 ∨ (cov ||| m₀) &&& m = m
    rw [heq]
    exact hcov r c

private theorem exists_cell_hitting_bit {L M : Fin 6 → Fin 6 → Fin 6}
    (hL : IsLatin L) (hM : IsLatin M) (hO : Orthogonal L M) {k : ℕ} (hk : k < 216) :
    ∃ r c : Fin 6, (optMask r.val c.val (L r c).val (M r c).val).testBit k = true := by
  by_cases h1 : k < 36
  · refine ⟨⟨k / 6, by omega⟩, ⟨k % 6, by omega⟩, ?_⟩
    rw [testBit_optMask]; left; dsimp only; omega
  · by_cases h2 : k < 72
    · let r : Fin 6 := ⟨(k - 36) / 6, by omega⟩
      let a : Fin 6 := ⟨(k - 36) % 6, by omega⟩
      obtain ⟨c, hc⟩ := (hL.1 r).2 a
      refine ⟨r, c, ?_⟩
      rw [testBit_optMask, hc]; right; left; simp [r, a]; omega
    · by_cases h3 : k < 108
      · let c : Fin 6 := ⟨(k - 72) / 6, by omega⟩
        let a : Fin 6 := ⟨(k - 72) % 6, by omega⟩
        obtain ⟨r, hr⟩ := (hL.2 c).2 a
        dsimp only at hr
        refine ⟨r, c, ?_⟩
        rw [testBit_optMask, hr]; right; right; left; simp [c, a]; omega
      · by_cases h4 : k < 144
        · let r : Fin 6 := ⟨(k - 108) / 6, by omega⟩
          let b : Fin 6 := ⟨(k - 108) % 6, by omega⟩
          obtain ⟨c, hc⟩ := (hM.1 r).2 b
          refine ⟨r, c, ?_⟩
          rw [testBit_optMask, hc]; right; right; right; left; simp [r, b]; omega
        · by_cases h5 : k < 180
          · let c : Fin 6 := ⟨(k - 144) / 6, by omega⟩
            let b : Fin 6 := ⟨(k - 144) % 6, by omega⟩
            obtain ⟨r, hr⟩ := (hM.2 c).2 b
            dsimp only at hr
            refine ⟨r, c, ?_⟩
            rw [testBit_optMask, hr]; right; right; right; right; left; simp [c, b]; omega
          · let a : Fin 6 := ⟨(k - 180) / 6, by omega⟩
            let b : Fin 6 := ⟨(k - 180) % 6, by omega⟩
            obtain ⟨⟨r, c⟩, hrc⟩ := hO.2 (a, b)
            rcases Prod.mk.inj hrc with ⟨ha, hb⟩
            refine ⟨r, c, ?_⟩
            rw [testBit_optMask, ha, hb]; right; right; right; right; right; simp [a, b]; omega

private theorem foldl_or_testBit {α : Type*} (f : α → ℕ) (l : List α) (acc k : ℕ) :
    (l.foldl (fun a x => a ||| f x) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x ∈ l, (f x).testBit k = true := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hacc | hy) | ⟨x, hx, hfx⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨y, Or.inl rfl, hy⟩
      · exact Or.inr ⟨x, Or.inr hx, hfx⟩
    · rintro (hacc | ⟨x, rfl | hx, hfx⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hfx)
      · exact Or.inr ⟨x, hx, hfx⟩

private theorem testBit_initCov (col0 : Fin 6 → Fin 6) (k : ℕ) :
    (initCov col0).testBit k = true ↔
      (∃ j : Fin 6, (optMask 0 j.val j.val j.val).testBit k = true) ∨
        (∃ i : Fin 6, (optMask i.val 0 i.val (col0 i).val).testBit k = true) := by
  simp only [initCov, Nat.testBit_or, Bool.or_eq_true, foldl_or_testBit, Nat.zero_testBit,
    Bool.false_eq_true, false_or, List.mem_finRange, true_and]

private theorem consistent_initCov {L M : Fin 6 → Fin 6 → Fin 6} {col0 : Fin 6 → Fin 6}
    (hL : IsLatin L) (hM : IsLatin M) (hO : Orthogonal L M)
    (hL0 : ∀ j, L 0 j = j) (hM0 : ∀ j, M 0 j = j)
    (hLc : ∀ i, L i 0 = i) (hMc : ∀ i, M i 0 = col0 i) :
    Consistent L M (initCov col0) := by
  intro r c
  set m := optMask r.val c.val (L r c).val (M r c).val
  by_cases hr0 : r = 0
  · subst hr0
    right
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases hm : m.testBit k
    · simp
    · simp only [Bool.and_true]
      rw [testBit_initCov]
      left
      refine ⟨c, ?_⟩
      simpa [m, hL0 c, hM0 c] using hm
  · by_cases hc0 : c = 0
    · subst hc0
      right
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases hm : m.testBit k
      · simp
      · simp only [Bool.and_true]
        rw [testBit_initCov]
        right
        refine ⟨r, ?_⟩
        simpa [m, hLc r, hMc r] using hm
    · left
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra hne
      have hband : ((initCov col0).testBit k && m.testBit k) = true :=
        Bool.eq_true_of_not_eq_false hne
      rcases Bool.and_eq_true_iff.1 hband with ⟨hi, hm⟩
      rw [testBit_initCov] at hi
      rcases hi with ⟨j, hj⟩ | ⟨i, hi'⟩
      · have hdisj := cell_masks_disjoint hL hM hO (r := 0) (c := j) (r' := r) (c' := c)
          fun heq => hr0 (Prod.mk.inj heq).1.symm
        have hk := congrArg (fun n => n.testBit k) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit, Fin.val_zero, hL0 j, hM0 j, hj, hm] at hk
        exact Bool.noConfusion hk
      · have hdisj := cell_masks_disjoint hL hM hO (r := i) (c := 0) (r' := r) (c' := c)
          fun heq => hc0 (Prod.mk.inj heq).2.symm
        have hk := congrArg (fun n => n.testBit k) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit, Fin.val_zero, hLc i, hMc i, hi', hm] at hk
        exact Bool.noConfusion hk

private theorem checkTree_sound {L M : Fin 6 → Fin 6 → Fin 6}
    (hL : IsLatin L) (hM : IsLatin M) (hO : Orthogonal L M) {init : ℕ} :
    ∀ (fuel cov cur : ℕ) (ws : List ℕ),
      Consistent L M cov →
      (∀ k, init.testBit k = true → cov.testBit k = true) →
      (checkTree (buildTable init) fuel cov cur ws).isSome = true →
      False
  | 0, _, _, _, _, _, hok => by simp [checkTree] at hok
  | fuel + 1, cov, cur, ws, hcov, hsub, hok => by
    simp only [checkTree] at hok
    cases hnb : nextByte cur ws with
    | none => simp [hnb] at hok
    | some p =>
      rcases p with ⟨k, cur', ws'⟩
      rw [hnb] at hok
      dsimp only at hok
      by_cases hbad : 216 ≤ k ∨ cov.testBit k = true
      · have hcond : (decide (216 ≤ k) || cov.testBit k) = true := by
          rcases hbad with hk | hbit
          · simp [hk]
          · simp [hbit]
        rw [hcond] at hok
        simp at hok
      · push Not at hbad
        have hk216 : k < 216 := by omega
        have hcovk : cov.testBit k = false := Bool.eq_false_iff.2 hbad.2
        have hcond : (decide (216 ≤ k) || cov.testBit k) = false := by
          simp [hbad.1, hcovk]
        rw [hcond] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        obtain ⟨r, c, hbit⟩ := exists_cell_hitting_bit hL hM hO hk216
        set m := optMask r.val c.val (L r c).val (M r c).val
        have hdisj_cov : cov &&& m = 0 := by
          rcases hcov r c with h0 | hm
          · exact h0
          · exfalso
            have hk := congrArg (fun n => n.testBit k) hm
            rw [Nat.testBit_and, hcovk, Bool.false_and] at hk
            rw [hbit] at hk
            exact Bool.false_ne_true hk
        have hdisj_init : init &&& m = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_contra hne
          rcases Bool.and_eq_true_iff.1 (Bool.eq_true_of_not_eq_false hne) with ⟨h1, h2⟩
          have h3 : cov.testBit j = true := hsub j h1
          have hj := congrArg (fun n => n.testBit j) hdisj_cov
          rw [Nat.testBit_and, Nat.zero_testBit, h3, h2] at hj
          exact Bool.noConfusion hj
        have hmem : m ∈ (buildTable init).get k :=
          mem_buildTable_get (by omega) hdisj_init hbit
        obtain ⟨cur'', ws'', hnext⟩ := checkOpts_sound hmem hdisj_cov hok
        refine checkTree_sound hL hM hO fuel (cov ||| m) cur'' ws''
          (consistent_or_cell hL hM hO hcov r c) ?_ hnext
        intro j hj
        rw [Nat.testBit_or, hsub j hj, Bool.true_or]

/-! ### Symmetry reduction to the two canonical derangement classes on `{1, 2, 3, 4, 5}` -/

/-- Canonical 5-cycle `(1 2 3 4 5)` fixing `0`. -/
def col0C5 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 1

/-- Canonical `(1 2)(3 4 5)` derangement fixing `0`. -/
def col0C23 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 3

private theorem fin6_exists_ne_three (a b c : Fin 6) :
    ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have hlt : ({a, b, c} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
    have h1 : ({a, b, c} : Finset (Fin 6)).card ≤ ({b, c} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({b, c} : Finset (Fin 6)).card ≤ ({c} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2 ⊢
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2⟩

private theorem fin6_exists_ne_four (a b c d : Fin 6) :
    ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  have hlt : ({a, b, c, d} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
    have h1 : ({a, b, c, d} : Finset (Fin 6)).card ≤ ({b, c, d} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({b, c, d} : Finset (Fin 6)).card ≤ ({c, d} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : ({c, d} : Finset (Fin 6)).card ≤ ({d} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h3 ⊢
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩

private theorem fin6_exists_ne_five (a b c d e : Fin 6) :
    ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  have hlt : ({a, b, c, d, e} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
    have h1 : ({a, b, c, d, e} : Finset (Fin 6)).card ≤ ({b, c, d, e} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({b, c, d, e} : Finset (Fin 6)).card ≤ ({c, d, e} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : ({c, d, e} : Finset (Fin 6)).card ≤ ({d, e} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    have h4 : ({d, e} : Finset (Fin 6)).card ≤ ({e} : Finset (Fin 6)).card + 1 :=
      Finset.card_insert_le _ _
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h4 ⊢
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

private theorem fin6_eq_of_ne_five {a0 a1 a2 a3 a4 x y : Fin 6}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (hx0 : x ≠ a0) (hx1 : x ≠ a1) (hx2 : x ≠ a2) (hx3 : x ≠ a3) (hx4 : x ≠ a4)
    (hy0 : y ≠ a0) (hy1 : y ≠ a1) (hy2 : y ≠ a2) (hy3 : y ≠ a3) (hy4 : y ≠ a4) :
    x = y := by
  have hS : ({a0, a1, a2, a3, a4} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
    · simp [h01, h02, h03, h04]
  have hcompl : ({a0, a1, a2, a3, a4} : Finset (Fin 6))ᶜ.card = 1 := by
    have hsum := Finset.card_add_card_compl ({a0, a1, a2, a3, a4} : Finset (Fin 6))
    simp only [Fintype.card_fin, hS] at hsum
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcompl
  have hx : x ∈ ({a0, a1, a2, a3, a4} : Finset (Fin 6))ᶜ := by
    simp [hx0, hx1, hx2, hx3, hx4]
  have hy : y ∈ ({a0, a1, a2, a3, a4} : Finset (Fin 6))ᶜ := by
    simp [hy0, hy1, hy2, hy3, hy4]
  exact (Finset.mem_singleton.1 (hu ▸ hx)).trans (Finset.mem_singleton.1 (hu ▸ hy)).symm

private theorem mkPerm6 {a0 a1 a2 a3 a4 a5 : Fin 6}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    ∃ π : Equiv.Perm (Fin 6),
      π 0 = a0 ∧ π 1 = a1 ∧ π 2 = a2 ∧ π 3 = a3 ∧ π 4 = a4 ∧ π 5 = a5 := by
  let f : Fin 6 → Fin 6
    | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2
    | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5
  have hinj : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    interval_cases i <;> interval_cases j <;> dsimp only [f] at hij
    all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every derangement of `{1, 2, 3, 4, 5}` fixing `0` is conjugate (via a permutation fixing `0`)
to either `col0C5` or `col0C23`. -/
private theorem exists_conj_col0C5_or_col0C23 (d : Equiv.Perm (Fin 6))
    (h0 : d 0 = 0) (hder : ∀ i : Fin 6, i ≠ 0 → d i ≠ i) :
    ∃ π : Equiv.Perm (Fin 6), π 0 = 0 ∧
      ((∀ i, π.symm (d (π i)) = col0C5 i) ∨ (∀ i, π.symm (d (π i)) = col0C23 i)) := by
  have hd_ne0 : ∀ x : Fin 6, x ≠ 0 → d x ≠ 0 := fun x hx hdx =>
    hx (d.injective (hdx.trans h0.symm))
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  let a1 := d 1
  have ha1_0 : a1 ≠ 0 := hd_ne0 1 h01.symm
  have ha1_1 : a1 ≠ 1 := hder 1 h01.symm
  let a2 := d a1
  have ha2_0 : a2 ≠ 0 := hd_ne0 a1 ha1_0
  have ha2_a1 : a2 ≠ a1 := hder a1 ha1_0
  by_cases ha2_1 : a2 = 1
  · -- 2-cycle `(1, a1)`: the remaining 3 elements form a 3-cycle.
    obtain ⟨b0, hb0_0, hb0_1, hb0_a1⟩ := fin6_exists_ne_three 0 1 a1
    let b1 := d b0
    have hb1_0 : b1 ≠ 0 := hd_ne0 b0 hb0_0
    have hb1_b0 : b1 ≠ b0 := hder b0 hb0_0
    have hb1_1 : b1 ≠ 1 := fun h => hb0_a1 (d.injective (h.trans ha2_1.symm))
    have hb1_a1 : b1 ≠ a1 := fun h => hb0_1 (d.injective h)
    let b2 := d b1
    have hb2_0 : b2 ≠ 0 := hd_ne0 b1 hb1_0
    have hb2_b1 : b2 ≠ b1 := hder b1 hb1_0
    have hb2_1 : b2 ≠ 1 := fun h => hb1_a1 (d.injective (h.trans ha2_1.symm))
    have hb2_a1 : b2 ≠ a1 := fun h => hb1_1 (d.injective h)
    have hb2_b0 : b2 ≠ b0 := by
      intro h
      obtain ⟨c, hc0, hc1, hca1, hcb0, hcb1⟩ := fin6_exists_ne_five 0 1 a1 b0 b1
      have hdc : d c = c := fin6_eq_of_ne_five h01 ha1_0.symm hb0_0.symm hb1_0.symm
        ha1_1.symm hb0_1.symm hb1_1.symm hb0_a1.symm hb1_a1.symm hb1_b0.symm
        (hd_ne0 c hc0) (fun h1 => hca1 (d.injective (h1.trans ha2_1.symm)))
        (fun h2 => hc1 (d.injective h2)) (fun h3 => hcb1 (d.injective (h3.trans h.symm)))
        (fun h4 => hcb0 (d.injective h4)) hc0 hc1 hca1 hcb0 hcb1
      exact hder c hc0 hdc
    have hdb2 : d b2 = b0 := fin6_eq_of_ne_five h01 ha1_0.symm hb1_0.symm hb2_0.symm
      ha1_1.symm hb1_1.symm hb2_1.symm hb1_a1.symm hb2_a1.symm hb2_b1.symm
      (hd_ne0 b2 hb2_0) (fun h => hb2_a1 (d.injective (h.trans ha2_1.symm)))
      (fun h => hb2_1 (d.injective h)) (fun h => hb2_b0 (d.injective h)) (hder b2 hb2_0)
      hb0_0 hb0_1 hb0_a1 hb1_b0.symm hb2_b0.symm
    obtain ⟨π, hπ0, hπ1, hπ2, hπ3, hπ4, hπ5⟩ := mkPerm6 h01 ha1_0.symm hb0_0.symm hb1_0.symm
      hb2_0.symm ha1_1.symm hb0_1.symm hb1_1.symm hb2_1.symm hb0_a1.symm hb1_a1.symm hb2_a1.symm
      hb1_b0.symm hb2_b0.symm hb2_b1.symm
    refine ⟨π, hπ0, Or.inr fun i => ?_⟩
    apply π.injective
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · change d (π 0) = π 0; rw [hπ0, h0]
    · change d (π 1) = π 2; rw [hπ1, hπ2]
    · change d (π 2) = π 1; rw [hπ2, hπ1]; exact ha2_1
    · change d (π 3) = π 4; rw [hπ3, hπ4]
    · change d (π 4) = π 5; rw [hπ4, hπ5]
    · change d (π 5) = π 3; rw [hπ5, hπ3]; exact hdb2
  · -- `a2 ≠ 1`: either 3-cycle `(1, a1, a2)` or 5-cycle `(1, a1, a2, a3, a4)`.
    let a3 := d a2
    have ha3_0 : a3 ≠ 0 := hd_ne0 a2 ha2_0
    have ha3_a2 : a3 ≠ a2 := hder a2 ha2_0
    have ha3_a1 : a3 ≠ a1 := fun h => ha2_1 (d.injective h)
    by_cases ha3_1 : a3 = 1
    · -- 3-cycle `(1, a1, a2)`: remaining 2 elements form a 2-cycle.
      obtain ⟨b0, hb0_0, hb0_1, hb0_a1, hb0_a2⟩ := fin6_exists_ne_four 0 1 a1 a2
      let b1 := d b0
      have hb1_0 : b1 ≠ 0 := hd_ne0 b0 hb0_0
      have hb1_b0 : b1 ≠ b0 := hder b0 hb0_0
      have hb1_1 : b1 ≠ 1 := fun h => hb0_a2 (d.injective (h.trans ha3_1.symm))
      have hb1_a1 : b1 ≠ a1 := fun h => hb0_1 (d.injective h)
      have hb1_a2 : b1 ≠ a2 := fun h => hb0_a1 (d.injective h)
      have hdb1 : d b1 = b0 := fin6_eq_of_ne_five h01 ha1_0.symm ha2_0.symm hb1_0.symm
        ha1_1.symm (Ne.symm ha2_1) hb1_1.symm ha2_a1.symm hb1_a1.symm hb1_a2.symm
        (hd_ne0 b1 hb1_0) (fun h => hb1_a2 (d.injective (h.trans ha3_1.symm)))
        (fun h => hb1_1 (d.injective h)) (fun h => hb1_a1 (d.injective h)) (hder b1 hb1_0)
        hb0_0 hb0_1 hb0_a1 hb0_a2 hb1_b0.symm
      obtain ⟨π, hπ0, hπ1, hπ2, hπ3, hπ4, hπ5⟩ := mkPerm6 hb0_0.symm hb1_0.symm h01 ha1_0.symm
        ha2_0.symm hb1_b0.symm hb0_1 hb0_a1 hb0_a2 hb1_1 hb1_a1 hb1_a2 ha1_1.symm
        (Ne.symm ha2_1) ha2_a1.symm
      refine ⟨π, hπ0, Or.inr fun i => ?_⟩
      apply π.injective
      rw [Equiv.apply_symm_apply]
      fin_cases i
      · change d (π 0) = π 0; rw [hπ0, h0]
      · change d (π 1) = π 2; rw [hπ1, hπ2]
      · change d (π 2) = π 1; rw [hπ2, hπ1]; exact hdb1
      · change d (π 3) = π 4; rw [hπ3, hπ4]
      · change d (π 4) = π 5; rw [hπ4, hπ5]
      · change d (π 5) = π 3; rw [hπ5, hπ3]; exact ha3_1
    · -- `a3 ≠ 1`: 5-cycle `(1, a1, a2, a3, a4)`.
      let a4 := d a3
      have ha4_0 : a4 ≠ 0 := hd_ne0 a3 ha3_0
      have ha4_a3 : a4 ≠ a3 := hder a3 ha3_0
      have ha4_a2 : a4 ≠ a2 := fun h => ha3_a1 (d.injective h)
      have ha4_a1 : a4 ≠ a1 := fun h => ha3_1 (d.injective h)
      have ha4_1 : a4 ≠ 1 := by
        intro h
        obtain ⟨c, hc0, hc1, hca1, hca2, hca3⟩ := fin6_exists_ne_five 0 1 a1 a2 a3
        have hdc : d c = c := fin6_eq_of_ne_five h01 ha1_0.symm ha2_0.symm ha3_0.symm
          ha1_1.symm (Ne.symm ha2_1) (Ne.symm ha3_1) ha2_a1.symm ha3_a1.symm ha3_a2.symm
          (hd_ne0 c hc0) (fun h1 => hca3 (d.injective (h1.trans h.symm)))
          (fun h2 => hc1 (d.injective h2)) (fun h3 => hca1 (d.injective h3))
          (fun h4 => hca2 (d.injective h4)) hc0 hc1 hca1 hca2 hca3
        exact hder c hc0 hdc
      have hda4 : d a4 = 1 := fin6_eq_of_ne_five ha1_0.symm ha2_0.symm ha3_0.symm ha4_0.symm
        ha2_a1.symm ha3_a1.symm ha4_a1.symm ha3_a2.symm ha4_a2.symm ha4_a3.symm
        (hd_ne0 a4 ha4_0) (fun h => ha4_1 (d.injective h))
        (fun h => ha4_a1 (d.injective h)) (fun h => ha4_a2 (d.injective h)) (hder a4 ha4_0)
        h01.symm ha1_1.symm (Ne.symm ha2_1) (Ne.symm ha3_1) ha4_1.symm
      obtain ⟨π, hπ0, hπ1, hπ2, hπ3, hπ4, hπ5⟩ := mkPerm6 h01 ha1_0.symm ha2_0.symm ha3_0.symm
        ha4_0.symm ha1_1.symm (Ne.symm ha2_1) (Ne.symm ha3_1) ha4_1.symm ha2_a1.symm ha3_a1.symm
        ha4_a1.symm ha3_a2.symm ha4_a2.symm ha4_a3.symm
      refine ⟨π, hπ0, Or.inl fun i => ?_⟩
      apply π.injective
      rw [Equiv.apply_symm_apply]
      fin_cases i
      · change d (π 0) = π 0; rw [hπ0, h0]
      · change d (π 1) = π 2; rw [hπ1, hπ2]
      · change d (π 2) = π 3; rw [hπ2, hπ3]
      · change d (π 3) = π 4; rw [hπ3, hπ4]
      · change d (π 4) = π 5; rw [hπ4, hπ5]
      · change d (π 5) = π 1; rw [hπ5, hπ1]; exact hda4

/-- Normalizing any orthogonal pair of order-6 Latin squares into canonical form with
`L 0 j = j`, `M 0 j = j`, `L i 0 = i`, and `M i 0 = col0C5 i` or `col0C23 i`. -/
private theorem exists_normalized_of_hasMOLS_six (h : HasMOLS 6 2) :
    ∃ (L M : Fin 6 → Fin 6 → Fin 6),
      IsLatin L ∧ IsLatin M ∧ Orthogonal L M ∧
      (∀ j, L 0 j = j) ∧ (∀ j, M 0 j = j) ∧ (∀ i, L i 0 = i) ∧
      ((∀ i, M i 0 = col0C5 i) ∨ (∀ i, M i 0 = col0C23 i)) := by
  obtain ⟨α, _, f, hcard, hLat, hOrth⟩ := h
  have e : α ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
  let L0 : Fin 6 → Fin 6 → Fin 6 := fun i j => e (f 0 (e.symm i) (e.symm j))
  let M0 : Fin 6 → Fin 6 → Fin 6 := fun i j => e (f 1 (e.symm i) (e.symm j))
  have hL0 : IsLatin L0 :=
    ⟨fun i => (e.bijective.comp ((hLat 0).1 (e.symm i))).comp e.symm.bijective,
     fun j => (e.bijective.comp ((hLat 0).2 (e.symm j))).comp e.symm.bijective⟩
  have hM0 : IsLatin M0 :=
    ⟨fun i => (e.bijective.comp ((hLat 1).1 (e.symm i))).comp e.symm.bijective,
     fun j => (e.bijective.comp ((hLat 1).2 (e.symm j))).comp e.symm.bijective⟩
  have hO0 : Orthogonal L0 M0 := by
    have h01 := hOrth 0 1 (by decide)
    exact ((e.prodCongr e).bijective.comp h01).comp (e.symm.prodCongr e.symm).bijective
  -- Step 1: relabel symbols of L0 and M0 so row 0 of both is `id`.
  let σL : Equiv.Perm (Fin 6) := Equiv.ofBijective (L0 0) (hL0.1 0)
  let σM : Equiv.Perm (Fin 6) := Equiv.ofBijective (M0 0) (hM0.1 0)
  let L1 : Fin 6 → Fin 6 → Fin 6 := fun i j => σL.symm (L0 i j)
  let M1 : Fin 6 → Fin 6 → Fin 6 := fun i j => σM.symm (M0 i j)
  have hL1 : IsLatin L1 :=
    ⟨fun i => σL.symm.bijective.comp (hL0.1 i), fun j => σL.symm.bijective.comp (hL0.2 j)⟩
  have hM1 : IsLatin M1 :=
    ⟨fun i => σM.symm.bijective.comp (hM0.1 i), fun j => σM.symm.bijective.comp (hM0.2 j)⟩
  have hO1 : Orthogonal L1 M1 := (σL.symm.prodCongr σM.symm).bijective.comp hO0
  have hL1_row0 : ∀ j, L1 0 j = j := fun j => σL.symm_apply_apply j
  have hM1_row0 : ∀ j, M1 0 j = j := fun j => σM.symm_apply_apply j
  -- Step 2: permute rows of both L1 and M1 so column 0 of L2 is `id`.
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun i => L1 i 0) (hL1.2 0)
  have hτ0 : τ 0 = 0 := hL1_row0 0
  have hτs0 : τ.symm 0 = 0 := τ.injective (by simp [hτ0])
  let L2 : Fin 6 → Fin 6 → Fin 6 := fun i j => L1 (τ.symm i) j
  let M2 : Fin 6 → Fin 6 → Fin 6 := fun i j => M1 (τ.symm i) j
  have hL2 : IsLatin L2 :=
    ⟨fun i => hL1.1 (τ.symm i), fun j => (hL1.2 j).comp τ.symm.bijective⟩
  have hM2 : IsLatin M2 :=
    ⟨fun i => hM1.1 (τ.symm i), fun j => (hM1.2 j).comp τ.symm.bijective⟩
  have hO2 : Orthogonal L2 M2 := hO1.comp (τ.symm.prodCongr (Equiv.refl _)).bijective
  have hL2_row0 : ∀ j, L2 0 j = j := fun j => by simp [L2, hτs0, hL1_row0]
  have hM2_row0 : ∀ j, M2 0 j = j := fun j => by simp [M2, hτs0, hM1_row0]
  have hL2_col0 : ∀ i, L2 i 0 = i := fun i => τ.apply_symm_apply i
  -- Step 3: col 0 of M2 is a derangement of `{1..5}` fixing `0`; conjugate to `col0C5`/`col0C23`.
  let d : Equiv.Perm (Fin 6) := Equiv.ofBijective (fun i => M2 i 0) (hM2.2 0)
  have hd0 : d 0 = 0 := hM2_row0 0
  have hder : ∀ i : Fin 6, i ≠ 0 → d i ≠ i := by
    intro i hi hdi
    have hpair : (L2 0 i, M2 0 i) = (L2 i 0, M2 i 0) :=
      Prod.ext (by rw [hL2_row0, hL2_col0]) (by rw [hM2_row0]; exact hdi.symm)
    have heq := hO2.1 (a₁ := (0, i)) (a₂ := (i, 0)) hpair
    exact hi (Prod.mk.inj heq).1.symm
  obtain ⟨π, hπ0, hconj⟩ := exists_conj_col0C5_or_col0C23 d hd0 hder
  have hπs0 : π.symm 0 = 0 := π.injective (by simp [hπ0])
  let L3 : Fin 6 → Fin 6 → Fin 6 := fun i j => π.symm (L2 (π i) (π j))
  let M3 : Fin 6 → Fin 6 → Fin 6 := fun i j => π.symm (M2 (π i) (π j))
  have hL3 : IsLatin L3 :=
    ⟨fun i => (π.symm.bijective.comp (hL2.1 (π i))).comp π.bijective,
     fun j => (π.symm.bijective.comp (hL2.2 (π j))).comp π.bijective⟩
  have hM3 : IsLatin M3 :=
    ⟨fun i => (π.symm.bijective.comp (hM2.1 (π i))).comp π.bijective,
     fun j => (π.symm.bijective.comp (hM2.2 (π j))).comp π.bijective⟩
  have hO3 : Orthogonal L3 M3 :=
    ((π.symm.prodCongr π.symm).bijective.comp hO2).comp (π.prodCongr π).bijective
  refine ⟨L3, M3, hL3, hM3, hO3, ?_, ?_, ?_, ?_⟩
  · intro j; simp [L3, hπ0, hL2_row0]
  · intro j; simp [M3, hπ0, hM2_row0]
  · intro i; simp [L3, hπ0, hL2_col0]
  · rcases hconj with h5 | h23
    · left; intro i; simpa [M3, hπ0, d] using h5 i
    · right; intro i; simpa [M3, hπ0, d] using h23 i

/-! ### Kernel-verified exact-cover certificates for `col0C5` and `col0C23` -/

-- `col0C5` exact-cover refutation certificate (7,259 nodes packed into 227 words).
private def wordsC5a : List Nat := [
  53390647019448891453655934937059721953736112339009276883786613572281465667874,
  14493667625676958384567614962412575667071700122455800093351059676534981801287,
  10454627927789269314438097162583048615476296257841615774103783282843006476299,
  12710920544160191779349714543620223424777035491536164509895108111222735322908,
  5032057223588563587909255015290589176059698910591274046876765458241559071755,
  24803706734887452338101083101023048324156316920575028033794940404733934459936,
  10445809761665640189743935846849431955173157009422399521766564104889323555434,
  12686024311272014120636566111888820821923353617516046792241719747810352040200,
  31850037746935411423340367216685694648640155449879923994814537042955840406032,
  77108808916063518974678012167802666150096295076179986430324457899769232312116,
  6804490174585123791332141153790898481575896702551795506461317470380071783296,
  7284821605632602952514549968788711167278394802837410229775497549177670473230,
  24481571533187598663639829099514069738326115572141914481304472783105711345691,
  9965155780533110201397070204367564082376141833674637009760553571217296593168,
  15048607858478831091513830464867963934582858188489761004934240705023762501386,
  10039308329783686298762503922426211697799028963743435647381932663685697867300,
  6362783316145222968762252885778211173975394949358318368866427249749744489748,
  4549777641767198148454396120507351011370086051680667772504846019353821976079,
  23986787955769435996958221236778995379160293799964374829839212697217609829128,
  5459663104956650283175006498532726465888477347430600442291802968873340640447,
  4108314122186790486301634891544141909148142178910210041686538494171661083680,
  5512984335622182029499432015762144981609276255441617357809101074887781257740,
  9102989894924154241940556236219545232542454586199189340504737222508367320086,
  10438677719856934769604611475819876547393532564583593876793502129226924889352,
  12228514799437624324984217450242732448452971292417379505676855245170800342544,
  14942302168230605361991781316780585524738258959426314707086037422701538184313,
  43472373213957833454206225907517208735948631047789361166621603810798277179704,
  7332540524522234130678100924468576931299780183909270095706386181901457570882,
  4551495069987205380562943590630248925911766170605162261266565681773896667658,
  5528941280383683072064417307935625814301257345358843723232878043180037966856,
  8171772091635229663907931074791222802306063248470684285639615765124877257480,
  86937862417410962658026537133740889636009792087444671373228892363785347217468,
  10440437827777976795577408942621854866360552330076516862750218867049967656996,
  6804191136436316417492402756225806786160913623723650020071816335353032875032,
  28524048791817694056624156543669948230844077171940160136945487654695492849419,
  14516561015279202752880778604101297678263851578561982607552750411093209587227,
  4989735257736487197971284786191770338738428244311883075980559928052441691169,
  5442000147097938764030665525503377025414084677028600519870070878595079146506,
  15890087262389562539147859437641165430444915600033125941081506328919821729336,
  16345323754065065107442736765760793219568421476612321223657182952236728270894,
  16345324729693415461573699474287912596156084893520794147035374218730512465966,
  10435116505218220594357937868736877081537777476242855060895692180398248476243,
  14532393351588228917074829586072166106310189906018165640450524378935552578065,
  9092395389798656801273854091176062605645402468816669124030196148757030903854,
  71485107857385514319640455441346544377986677913887519848267430674828827307541,
  9523368120504836214617124082479921373143443009455355658445436094267601797242,
  4991950879634104955157982247780504742793493990131067801101985123944790888731,
  13138337159864338692195331927384959954181656204911080969775787054233601380637,
  12728504534339916940320762924356404755101426929356307803198416756943079094043,
  4118725298833740082844736331559865461102061097849062450723622158333804116791,
  16597861442724617828286072808691019019763709968674214155600896446388066590997,
  4085033884225990525204395366715059878939322078319054638391161115862912835976,
  54298868766991066595764788885802006212051316756342201799716779124830880801802,
  53613435469760447345062017568386839771831697806349264085725109193935562682652,
  14990130974802269233643066978954760573231792459147407655719051054307903739151,
  54510987256051516198674383693265298875383448544713958322522302409979080323360,
  7753167389808344936286522283082864901483979141793201487106521355492770714895,
  5059314877680084727285559083796256361993714539834969072641487498172693969022,
  54490387970231369662379797189814920462827431697103551692423388345423750111244,
  31256470818988180643979543076755415188970303204081287336000595345918467770635,
  4551467489536427339980240836682680870397433572025859815031701575432159108153,
  7717782959624800237716517416802666560418935648983758491317740691580344240545,
  12694865479418970951555929815188592121693695751254808301922549060426466592779,
  5528941145355682674636919168991975307098881342359813789660256276542218051088,
  7838128841463405747042281859919803129479840063737365785398096752650869023848,
  21867910440408366306468438618115553611535963784238888050139150460549464921867,
  12752330008616897452777695588413728004054755821013166421564074170399125146124,
  4097801845759655591183838872397905177714494166749952416301550297948072125213,
  10431879391869682603319453097193880777495946562913981343212630536651681303048,
  47669762349622451710406881742001168550498983587462742832826939317966568361752,
  31248561147550295736197267443898956305714459156746381721632970893623117380891,
  54309456935560162043943363945255004461129267310502187488468902912084890886945,
  15855824229561064406919910987931979540548721980426590109924843700656996291667,
  6381990254044973786317743858301953335169642380640334789408576683657105453092,
  9074664993100714977872801528598760714845170253452571675028028391225762583056,
  6353651279986304469796584641575745478604395709768137069222068229208235840528,
  3675604827446297581043033765974306691517892502168643745754415907135522639369,
  80990724429776472106769076058344409008401032123422950711983567800562191698187,
  16304635938297632888266974200597606870523387251724098743824768520414180746264,
  62953202846767075686554404601254142686195901777996789615591263179433556122386,
  57654608134047962241179051581251169332731168267508546953076753450716231108897,
  9103038264021361951368729467863254765407973705405775639945957149313757941813,
  62190355982652583101411963599647100124974858941294021479006088792722357684758,
  24052192889594108500582377132455937356570030898077802763299437864727703832183,
  6362520077255235822119970521209234053256256169681495039221879268655032963344,
  7751476290843202228849940456985766949855691164270855728638997554771175021589,
  13691740859748703467882678330928348834378592496541378965983092035931156124961,
  5026839585279250414433460260557800199429015154380361835291817848805528836152,
  9986842440718034334162404667966994049657705640287337339066959593664268410123,
  10908693548765059903261513282379975405709852069817698388321127746097857497883,
  21306472110996176000525694152554965475983869842752801363277227595984190182679,
  11811532313074663468431464478770050621482678282397694251305899119275436935692,
  25833230431917261744699942256953257705603786420987473443272271919847288436764,
  4124008153654691227463775907273330730617101568958258784036215442905320078911,
  5016509044688756157224286521406338826021447635318647231890956404547511848715,
  28080928932568097461526402528007337901922011496671433519276221616733991933192,
  44203801579799058442156221970803955118734191026157206645839758715972801990935,
  12230198419985710204343719914513395435286730867894179726337762572177295615043,
  6368159747377443713009794395426102117855484661711001857993683529117170801690,
  4542705053365622275681129240365064349429897529110299590164318396469692206088,
  10451059858679533358638678194674776101463123515299420251755078630187880877577,
  10465423012058554512648475607427153311157768688798309828417737263198435481371,
  9087098280872154213855824873867504625739034980248752241128358629048016309021,
  7263591348066369280028565569126142798827526258578853389890645437729866865174,
  9085496151250926890384722920636073896256381801905950068126249667491941210680,
  12249938547485525872153719892309164836273918194579578625053329322480683781902,
  28995830967357358777855605474467438754694580594851071399834245511516562465033,
  6346695080066426233651024987239741655513656120182184608473275041818257830432,
  56569239799264578112378787555891906669958710099556925834485854159612346001693,
  5202398805857348738935094088681092154968208100343609005531959950581159695900,
  11813298512792627231593788999439149603312259410033217024557370754454602979080,
  16345330819463018800650201931151186179484054523396850523612458292811197478928,
  53853571166867422298585779308631782222573171681046540804616616646259623529481,
  13353940814102795872589153272261416793645840085801177043714144878787665988364,
  6358958750203324957526388214339895152395985167702597963261098604664659249419,
  9141722236234806227351296926900462503182414846662489368310060215773784233745,
  28987010653991052206566315559748673370589578986756180049989569829146689933073,
  12253230277998013216494899007100006906241588427618445750942799451018690957634
]

private def wordsC5b : List Nat := [
  13775513447362829210278213547813498695320588637185719878361941203232511957783,
  8162892521058180942465416206400275982371524532032639689663160060479740250124,
  7286532888460359421400673787326436527505005806691278719884009873293290900510,
  9539325231280672018358239622345486900910793223478307566204618371792528004374,
  14505912567790573133155885144166063780061659577503752424467608014959027174454,
  10440437800604493943438235293760931788124470964542280699780105196371714119716,
  4098265360956042731090395140187579534431261421767959140731754250480804170520,
  14516636990520940895412303695705010576315624629039465902482344914677882489360,
  24520414372065170635244627235790876130835692591835962340961060566849425509387,
  24453232718572273045740779876766445736799581595631667890124993773569939149884,
  6360801919822742962030129329275873799744366485104231528037690646984471285264,
  16341790303832627660625400583423967516464015410212742525793540452682905424143,
  14617225602441235626714813631670402280366953977568737207541208921617926326536,
  14952927221812570167556624308373015308821036037700344856886625149748570504237,
  4085022820079878597024961909696877601412857926989804582061927569727222255711,
  61168442310586442984301771377985601433617337759990660463296267545091429633803,
  30011885640172990395243213653485061009062165404285473708565217217916651596061,
  6360713981134284863127823412022427336537111484284197358997465487851003606556,
  4090411318420695017466949213650441240048086194905664230422822792768555259409,
  28515538961106472020166106176592723879546843209872768354745040944123382076940,
  12262229451634149210577119415156289350833860910442556538130186422761328097641,
  12778232587434936123945899108042663208570532745562701871696706422941442353693,
  57943944469750817758186468175597188359618171685283040334572614198657436889115,
  4090320676761490614233239422708932332244934086690813050835817788421126383226,
  56749672424706435572482242119205143400973517827257552255105814291000718854152,
  90618884046854510095276837323445679916545172508165109941771171996160037227054,
  4088597022595615498877243029172382751603730115388018306678918495537158773830,
  6378747324948963821920173381634302406987974785654692976550502698664276202760,
  54309787760963674372308764454447849439007803410458541915845382693015286259208,
  12333534278178504538683611172971124319781331001909359827477579730843161409848,
  12258454169843801857868742655534446646289024789666190824555332794567067706383,
  21827815580130765326844518819101865464975406174765129198287562150519821307919,
  30785695423710281269205699043179064884852762466832629524194643342607951662600,
  93664207432289897655031397750940194824094348504929618146592166381859417105173,
  13170437646785853874343552593750055799235344125206356587116000971599028165134,
  41634046944756432883311027657250956605592717932300656336885590243312934994955,
  5447514478865136566174674689513183970395939690502628888482374695580816720994,
  48153892361445299956896014476251143380432569205495022370618904218497057191734,
  12680765644696443322861968260822009744369178456883741355203424636259595487503,
  4542661674913702100069468388252776686065724652741282591392599890863544209930,
  13686187422073570874906461214119853714914727091735600827176846475260016527628,
  7714165119592092383175597340451839020099979917366955182429209354374242634074,
  13620776402738196551429556812509674556670119730565246716298184106862502168342,
  4616993139065245348902047586123617912761408026714273505312058772390989664274,
  27320474976430945832020573642879380438538426788219871230359300292469883147286,
  8180626576198807177808811124074115156543894379622493532966527028889671281023,
  4085047363641443533053284782593047181439625452287896869934428676519932334614,
  20370055958038951410810237903862564559309496762992780889034099262375229921813,
  7267138818532044819604047380721974725964896196019376230717623996605328685119,
  44179113844727814059249499751560325071687734294673339507285184873248047699477,
  4735235709222471803077031346235198575676445775515680666553530014768392976145,
  21787068020705527147424029881021270138617416801899462687217676073530309361790,
  31757385683940803076534720157596256093224202308225784336871478193706252664332,
  6814784640440149997733364318348389165638608521066296926351427406188883611956,
  3650417064197339633703594195293879209987908323578475463422250767181252598806,
  10190380822073482248530336288230242324933056679593149663830757430630324178699,
  3636281985615982148124097186519637557119742410293077561286745903705027250704,
  3634508236063502505453101781457681047286280172565915778056722366106202836260,
  4552333578423692672101591465626788042524726835963678249009442333183349257233,
  9076393702264027067374027144070597016986545895558527484928075535274188873234,
  4539261697788387573671721481211971958422404493628989812011566712518169204245,
  9085245315914135785842735941713711081183543346097079776999994771099359382539,
  12717934244650381801224639240222216301230112181282329651339786950858359389210,
  5033892503541030186382744502818447906406500699631605392547338360527690612253,
  7721292710516521754681636818862534536176309352797273218299033241118736453896,
  12712575329910823885202266188015218967199977716297902877074237087742227189774,
  4989659310947209550879299096632564814761283982276801030933844977081816372784,
  9062234840593054529673899043007424005187983061429775993097788834444442539543,
  10882129023216123871618826478295356318572499569029779796429835689206666432026,
  6813034401127899211786842483990853725427538877609704099891480275756212300613,
  31775820284249971721197496952261544229853229311787264005767308019707201077354,
  14979557985106676922299444557436312051988704519587480885175398564570431646086,
  3762442584136125345074582427671082618439467130419064273083924780852396171550,
  62003269185873984758458341064219989052683094943982979513340864159335248259354,
  13149076493805287928845910929348454765640801639422512024495339915326969419274,
  14988343718746447326967604350559051043251555293961808821860290724440071871762,
  10449292984654408223721878260617251332160977328266069786848043847181884335131,
  5512640436323646535667609354982277296368878497895339903124998591532666328858,
  20562808405375391568946575383273986408262190230081433540847433341538868464661,
  9968869402923315798355514414022668356954850503340733935850335575885168907529,
  14493647354443818572023210836181180188842604292690047551769168521456696367125,
  10442136332012671884291132896586738547903242980765570209810834115161940719662,
  13587206199507981916802058793558156713886546078440502971927067161248543292267,
  26833300216497063957836696128518892378068953500728518654538931136871302176825,
  40987636984406248781669676549583163025565919536093194697541800227139140457082,
  55369622422432017240207856030269463106519832824109946144702577299808840987169,
  4537360185193111292611307709948645429276875311609314821053696640097557547278,
  58444388825922125406949520563616018969764813114837905845590092732197664078639,
  9981029983210526610129786074183364035124782410266856685371597668673393922062,
  6371395992415012008111618427571805403542097339385680541930020451406887720725,
  9085196868539485420898145683546860402010242097341643532289597230474819543060,
  5512640651474113376508136509252625345048882196601668423426881816498468294926,
  61290890387672517777853305563007427300694156820847602399003566352337753477148,
  13627899355877314608099287697893355554301535704190762103736007785096144750606,
  60815036225981215461282760116440764683874605387294003334209132124581126375201,
  61765599014127677752796938146973950119171816298325016493180052505827077720841,
  4322605970439414227014060568482130661177447629444009312363024415378009426209,
  9970380386023093817955872182777849549504675270518763397841327845914040015643,
  90568822999874134736755393715731853541967338460479837420079149955253265899024,
  15009504066957019110855279283155008074256045973738606485490845280857665834008,
  4558528083000338764421303230436502909660659687895944034483402222803322636430,
  74205906930507488629072644217960690137195997078271319882618373039149654350860,
  5010840931583605152794627016510480552323558354665556251126187664441490542726,
  9970470123844877328075978277559633276984092513518590209205177840780970849289,
  13163425332610626672630388516060305424569589031462976780043021379391819814411,
  13157848720612991190789525664566243066024786182573740691208850122333098478126,
  9263767652625261080717774562192383859898050671092542140016803617805572312602,
  9103274000509023029545286229328483953293013082630111590711666144535115341846,
  24285862598513615519247634312453178652297631667649775594990274574
]

private def wordsC5 : List Nat := wordsC5a ++ wordsC5b

-- `col0C23` exact-cover refutation certificate (6,836 nodes packed into 214 words).
private def wordsC23a : List Nat := [
  11784946072028301397406620443403525635689229966824412249520459159588874128408,
  12691449382465485797948616311811554970110624043735622062775365800356192784155,
  48478936516630642129509604973673076132365295374835756722752884283733317914914,
  8170274224906557206641586205863037859169221920624764110866731272192080612475,
  5095711492945369277231503490168157220066195324122815361385127254294305392507,
  7717685466980217011197714897612532158953794234746169710528133033981712992265,
  15407065739632871687434244112565570287930375223978772135343683023739343872786,
  7730156796454821068728913480055700304690328686718576665752383031710409958435,
  22258925916928092449185340924557303878434601326739913259521177713023818402326,
  3664905121132157372630211758978947929911318555273155196007210199467961368637,
  10417407001943417778461527502289885395235986402445760966892582833001939863820,
  58597731826996437314514282520047849379112054376906335223799130241339883793350,
  58905239489008227269376948429864196651250970126281074066777575301828146629136,
  5056786126714035763584147409634596047746850930081624353312016515192505308692,
  60694800008711525901026662364108484267980443077053789999361677947976721775368,
  3636842377801460915194800043070361441857947760880316748445645174128134337801,
  41311071124034255778523855825247884728513617071498396680058074874073291032844,
  8168251745121624365389184408646886240025275760925041543959986668177516663834,
  7295438135271036812261574028563608997458957354414664154552801275081384860701,
  7341623867335227718381442402020801463498778697517104315740400812576606524689,
  26771639800026909865585628683909008598495754995610378051888641992361896515349,
  11820366522607760701677724734546059674107393687460554160112483437037597825544,
  11792366958159902291602322471142806015430733189084775306428851545360145386630,
  20557404255920819041204942004132633435238224698522169335143902329648025376020,
  3636317087566090589663367989236734197743583435342599700609801332981022723849,
  9988124952025347479934016838250697352959898019833631122492626311154504279307,
  15431877734911795095899791253798242546092219547691802506423660789356098887959,
  16458415612580520633375067152195053892862255132435365905642102008744177967646,
  12249654712534724194810306636376343221352662935944162053830192065732609706764,
  8205673119971645592382933151354369948464409456588101822115027204252748620062,
  6832861908909194255680611607355138352533077247451297146599284838997931804172,
  4609262901481137183337442671357852520214170299795227432857645796278453128722,
  10440410016854112236500626732850610256109599879944367540228707481763198012427,
  55779583505009790019170124277093330086855677731544318175459882771918610243868,
  9537848064919105679184391363573892814477244866238331747217629202247706753806,
  4539458400836055849873129518367879711630213686824951307924991716266913710103,
  24453302927870085573946575508448406588013403663706658990921166229195289931532,
  9546482338933595482066484789322318843222859210100168881176049806511083948058,
  21787412622121903165209161775516835783545299667791051422415362482071533001748,
  3638236534372964447678439480642601641532126954752081958037475433139307613193,
  57981434271380352866866804074623062571267385539721552729829080866318518719500,
  4687938765738480958821589369898616135606021976864919878226274025067166566727,
  10441342880741291379640010782875885040273515941131927399714791857211676365840,
  9516302145324017738146574024757483963649547848631468430768855391390110983190,
  13590714093813935141009422690341513105718004143911611511430570812632001356062,
  5480842904981381904508636178700064424687011119988717837222989831580268377380,
  10438682989207624851043050629337860812419514960677189668558841808037458068766,
  21297733881408568073216640320883563046151692159912361670038395136666813994772,
  9145594024208336827463748711231069681332525131647302061288588166147648398354,
  6346694728434742213815885207234609965954572991321423626828817159433059504400,
  12710808590663555337932400677101259968185782777372216202359031660345041357948,
  6360753206991127692397556385911060236081801096966062547875716315027299573277,
  6364238639132705935606419060815721297632662488819751031187306134268274683158,
  13816889687580469863269450909033139145101062105497139942906871481318806264852,
  4090320302172312174139150997091833409001742365133156429501403960484708813842,
  7268885082375624121836954646321073453033977337800778489217931385564243301984,
  53936851358334656798978094695652656284630138834967097007647240147152355135506,
  42116437387934641561462503699426785403000160548057586331556590302896923019389,
  7329747745240987543875731552010184597097343352301338764375335644564947498815,
  5442035515478865798747838377892952266597319590206307946382057833424386803404,
  5443725128041742465331978668354763422218180861867323340492195712955312967700,
  57212620433320825579981826837716431906635325044292193928355133287652579675669,
  4545162073685059674797052215180935650823863880933814856521836176698785215870,
  22736223386268804823619845154936187414301232527160330969322577433892868527393,
  28671021612754689345622084538779095691965314776943693777569360301700617828216,
  13598017256961530772314189030753462589444085592313649384747955589408298648668,
  15862933150823341149453813112410029688343322553816192042323053634847966849819,
  28845665200630282326763851830750165927229596133820821180962983916520552729361,
  5447259329719238232205337415374554909351716035182288918299726853715541369372,
  11809688845646138500016245778422952680246717251447337646116652960590783543305,
  61364493326790668935751234277642454881024843611193607327562565942402295210769,
  16304674990728177994340877212352381067781214175365837725095346024515229334413,
  4108106568823738840356721022772975251626747838737043931395172123510399634223,
  10523777601198358281437745227688663005496164256074275119956148128667112838161,
  54783254357877703729752730430741359230863464814883177772247013348940239155733,
  5617028220551371968230029329351884992531686250876753289892261100753991581200,
  8193049717202107934028549534423133772473524767557209988095651815454581852426,
  5468530160637533222939471908314007113183579867012190958427403135829381551888,
  60645486870884153314690949193810225761000650930071389297621652495169351190537,
  8327274773050632943212499939223925656780707470507140099116462827437204577818,
  25799828675062809471456700175036063587282875714557224961608121473480535778065,
  9271042780496248043582821272309047214999177774032490782009708842254945357332,
  25811979981572262799637708392288385549779878152378119439088425268323852946446,
  14963586830024716277850611315280009202014044333320758853970377081614894326341,
  5445478733319383392969586726536490803732259048535273526592499545593221353243,
  6367841269843814819161809535260572923514765270158791432575202710637709701694,
  86872440304855652007279705187810389602416436858782983233378187898973309967901,
  95929340418831370206473078466976072385509486032892314086410956682401521614404,
  21726973868331160849702076692319352482245196535250086467222999768895765563276,
  21751802338732785018485216633880021031204763280167330862425359824297893002249,
  80992373435861763509427675077004770422361397561855250803067044214157117100299,
  28165419866919535270682241946401456981906425863875313104062115973220242722572,
  4573028571438073144073972567767460704992819192504975169276600561093031440964,
  14499071668208664919746929087957354559350612398808190479561128472502476474636,
  4996713230703456321498713075104923030132693110983532493328972826069466557229,
  15442455231656269386510529590053552855191315164062293635772472603009962634053,
  10440439272317894825026666286425945333806995965219680003559413155171742522378,
  4640169003561185899605520213474951730496657535735300822707986077237464667205,
  26916534953076243299116654898690298577505413363344747812767324701890261485832,
  20889488925788661637989524847287358648559384652329005327258418710295748352791,
  7721205468025224991521829010115800064453996292295101801753354458541073570570,
  5016189841560241199483122698926884174383595371575985658520237728460660420139,
  12712693147173583613508172766266167874394836330777864600320990644188377909516,
  31686711503310953905610258168205455481420736878833912540665611935776544461884,
  97336034541882248932141417215039886105673277412757918356588969461356436208418,
  7707070210334594175279180449872474168638200784012196894901676162165921942671,
  13141926202876294116411401823554128338309364578502759161647170571824233528882,
  54037563069692342224838437929892220336488244867782441637021712270766399897180,
  9152337041917982087902922631365682190924843511903990959067085280208269085230,
  3664586371427772118399244596361457741233178855305839218213040744960493949455,
  20391320442694450669455579963724062946313560213100206722003713789269334525016
]

private def wordsC23b : List Nat := [
  54034028443070781362667537557709346697481352999420074300129554202883299768439,
  54500475712382724437562970724948878309766262189762358381221328546539532782091,
  7709081364103565943161739631904473187921038507908767491511662542041956562301,
  20370035727923799254910902581910517148456555902451264979782857368003572563586,
  3699081381387887618539812866013846899683771968370281383292548006757205440119,
  27243436357825896280398983390739937457706047929197705701399926418176790826516,
  28089495006886311197960529700730488581604225231158099764850241912158879405335,
  15889505037824972439572705023173915776901595722216149170444773954201982210098,
  5537540749258799129818054443872258690822712773958721012669827630539752409873,
  8166478318651648933196688087405722045861107420664560303524216330252676762140,
  5481499921001123782156233222326109377810876078644520360724559463519930166807,
  5446245800661631721154689121629514976575473121852393574894925594580120965130,
  14493667628194128845512964615789508333999293275653562598201287423049552303371,
  4551757904036752655180170227770856371222908934716256362077003378584479670283,
  16311629213354124022833977041288757208949412873257436041255973223192343612168,
  14963504090374193979150893849704915385230514862202357791423735536692377817716,
  5055088114628821477511139622588147934595392586554291982875257506045819167616,
  44999250574686047117353606847789882833032996061112019004123152946647931034687,
  9514554535242938527424550092111624358910930670923277887495535011517080868010,
  30856895027413893411176667511166232664383718785854526075515757770138455056662,
  57200086592882172700668981493987814087514081013849385228382499725549067444380,
  48426056630729003100510128110109579015796864530949581298562435151842948157967,
  24200642527319966665092489301772549251262078541103641600109070896966160555532,
  5188545157586579832485310644612552137493023138263639444137866788471045437456,
  14493688926767170322451079596155270123285291050802021200191228334656033667084,
  6368897480329366895665757893230292709742607920323590319667106448665772167459,
  24930295636402333271594937789214990913170585484409279320064661063416626746895,
  5445630436697783986748583088286455924619246361922698927100249414912975774484,
  20836541222808128150925444104325381871330291914205006399413185277196684375575,
  54357295377620291605304061428550082768843578717302110224360196608084145342987,
  45075878712202569003562253980398731375012169737120054780120363285490120199286,
  53592475838457731051858484424408065044586692155514328078214424282138970884881,
  11795528889307333769072881246518267615604901491940307115350272523228360544363,
  12725489198270231227405245408028590654547543402361348802408585618216584101664,
  5491554737773717634333166204494871453391670503681402673329608912475217470480,
  12244319514067224851082217706800117471757078173938391482734376049644495505936,
  8194885640505729288145959817833750057758107380051270839258460706340234860041,
  5554636186828440508842398751270488991231366586776168517026537135529813353484,
  7709930713013261996277253476405193557514839760903575553568176344770499453970,
  4993441656633705915410836202811216057694946688802340699490784316206227289704,
  24098248864188879911639100186207480953481985369289928505434163510978710476308,
  8350514140615796309445204477542464324278541453883184759090122845547962635454,
  7730101092826740044514039463684192638787634945663717319793548282662402006564,
  10440478980576688972098032428457109034754648171617212234864651553438287611400,
  6396071411148508957725520628269555287750707849838916418402629243185679829515,
  5012683563583888914214644518073835929825801874171756889511602687175189139218,
  13619251277608743145667205853270730584694628275263629235426761976558721379082,
  29010277518281440421691442097628923231900287104445684895167821320377244520722,
  13622536534987189667386874250770695898839690456005317331391681473887781105980,
  80751105531364503143594857383356649665197745568700904454635943488970049730605,
  20843654967595626114803099367273714289654639417356737221818333465979459931172,
  12230302000108652150576935891911924085183690241337951183019686869431443131403,
  40793082794149651432340882791573148437964486482699422424557639953106996960010,
  6367775164063225634159034310101017481067471322017399787767953170458193920310,
  10438677990196453976911497182050721146752745387294724949266895261611995566352,
  8155946038066235330195283841463620250156788523937698073927200013416625868314,
  29893672458080637981775585728238926909453946912524444655005176757738811772849,
  16305693715172701508106874056037580464339350248258963383056892823975654199681,
  9083487776661523031178276059248996731687682053935906417460565301694033171774,
  6389982461891690675478098018282176292847467964437528807731775255990087850775,
  7746327418604499841156896082207857888409266983620844691910509315878353441296,
  11784932319822724358808547590758592744528766726051756482849310941918570090507,
  7714166388077132256164823972643372857405498863760207775152403799631248766260,
  7267142460953389860115761931191936387555511317831671703937425859331002220068,
  8172124839584656680428810736763873100755019126881215334267525339079681317660,
  40050959039484828718618526099066990483183606319067758570198273902102282114580,
  30806815034383742101193556531220073222956797796460510359993715360776758237973,
  10189527697729494676576356543650529329566957311099144068278688777321494691955,
  16315561449570664901225850473909765041579591502124200506833148416669484985904,
  4551515990753164727809410518735952969537058708350624646852412003656534466060,
  4996768704689510623004936107820551464515095698050282890463745969166505545738,
  4085089044768743273485388797139907906144816197313172618780375467568197928969,
  24507018463637393142057508525876478241303569470280667062573999635295143465483,
  7261976988464524632772674197808190318247892786642579128831920236561650029072,
  12763889840537075303672923920286637028320821472977767316054952692290382598170,
  12249614440189693911220971374423634052145572284887992096083464021946860768286,
  20834785037095864798814774158847579256842765332863882779542167538356775816296,
  4155992652224977295551474263246670987885441448741142531218987862367789124364,
  9537580192876227834834654735235136318877422981237211411391613135217218882316,
  38757640441186108239751647996325798998909226193857672609408879076142916636687,
  21044035417084108484241163099228455695709099532765563935788326907164036109440,
  9085196872055602501640884229188049124789042000348356124375570756297222929496,
  9093168602118930063356646370018183570964350352168652199938198773064386942741,
  15887648114956232052447513067348301667161774515307994604571262389889170166806,
  12258523565065304773900319003373812426373266133888751072786042226766328171044,
  4088919890443342256416684554918116883328095674645286183812888071602240302869,
  4992330879555773595206414109681599851973926874386713655105032948687224906763,
  5512687535561443748948913715354340159837141873797510624518373233871145278474,
  20393328742416714898192880602910726474567453415101549248242958797350154698781,
  6360718749029805869446604837731540823875521607722286191794694159060819055626,
  14963615468188979561796413862916226835929004729559724836445892929640394918948,
  39920280848590999206219295163890727013500678429564739689445563823299882979380,
  10180711531993916260775627780100758528811614128966704418873476155878233477648,
  29072020542779087911585701982893850323559809338475840490324119788874946973706,
  47054740375235106660571929509378903394462526911205050307357653304764797225904,
  9583040730734692485795406046574749047563738795776528081104826598451957212172,
  5447246634431439034706942415844222007177796242791809053115698839904039407127,
  3653923037890981102452419125180686513106397857431301045675832222375876759314,
  11795617483791200065632680558471463457256039126068065497389652140238659745291,
  9530490802558130592867591884551240605185080653483133640313422559667524369436,
  6817368779024922550483977012007284763113280820674539194582049527712695129620,
  4542890424991528190485467373009243625338588524352256789530132472250539922192,
  65463162161859274605626351174493299656690571020
]

private def wordsC23 : List Nat := wordsC23a ++ wordsC23b

private theorem check_col0C5 :
    (checkTree (buildTable (initCov col0C5)) 30 (initCov col0C5) 0 wordsC5).isSome = true := by
  decide +kernel

private theorem check_col0C23 :
    (checkTree (buildTable (initCov col0C23)) 30 (initCov col0C23) 0 wordsC23).isSome = true := by
  decide +kernel

end Tarry

/-- **Tarry's theorem (1900)**: there is no pair of mutually orthogonal Latin squares of order `6`
(Euler's thirty-six officers problem has no classical solution). -/
theorem not_hasMOLS_six_two : ¬ HasMOLS 6 2 := by
  intro h
  obtain ⟨L, M, hL, hM, hO, hL0, hM0, hLc, hMc⟩ := Tarry.exists_normalized_of_hasMOLS_six h
  rcases hMc with h5 | h23
  · exact Tarry.checkTree_sound hL hM hO 30 (Tarry.initCov Tarry.col0C5) 0 Tarry.wordsC5
      (Tarry.consistent_initCov hL hM hO hL0 hM0 hLc h5) (fun _ hk => hk) Tarry.check_col0C5
  · exact Tarry.checkTree_sound hL hM hO 30 (Tarry.initCov Tarry.col0C23) 0 Tarry.wordsC23
      (Tarry.consistent_initCov hL hM hO hL0 hM0 hLc h23) (fun _ hk => hk) Tarry.check_col0C23

/-- **Complete classification of pairs of mutually orthogonal Latin squares** (Euler 1782;
Tarry 1900; Bose–Shrikhande–Parker 1960): a pair of orthogonal Latin squares of order `n` exists
if and only if `n ≠ 2` and `n ≠ 6`. -/
theorem hasMOLS_two_iff (n : ℕ) : HasMOLS n 2 ↔ n ≠ 2 ∧ n ≠ 6 :=
  ⟨fun h => ⟨fun h2 => not_hasMOLS_two_two (h2 ▸ h), fun h6 => not_hasMOLS_six_two (h6 ▸ h)⟩,
   fun ⟨h2, h6⟩ => hasMOLS_two_of_ne_two_ne_six n h2 h6⟩

end LatinSquares
