/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Certificate
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# Distance certificates by growing clusters

A *code* of binary vectors is an additive map `ε : (Fin n → F2) → ℕ` into bit masks, with
exclusive or as addition. Its bits under a mask `F` are a syndrome; the other bits are the
parities of some logical operators. A vector is *bad* when its syndrome is zero and its code is
not: for a CSS code, an `X`-logical operator outside the stabilizer.

The check `grow` shows that every bad vector has weight more than `K + 1`. It grows a vector from
a qubit one qubit at a time. When the syndrome of the chosen qubits is not zero, some flipped check
must be flipped again by a qubit not yet chosen, and the search branches over the qubits of this
check, excluding in each branch the qubits of the earlier branches. When the syndrome is zero, the
code must be zero as well. This is sound for a bad vector `u` of least weight: if the chosen
vector `x` has zero code, then `u + x` is a bad vector of smaller weight. A branch is cut when the
remaining qubits cannot restore the flipped checks.

The search follows the checks instead of an order of the qubits, so it visits only connected sets
of qubits. For the bivariate bicycle codes `[[90, 8, 10]]`, `[[108, 8, 10]]` and `[[144, 12, 12]]`
it visits 47 thousand, 41 thousand and 393 thousand nodes, where the searches of `SyndromeSearch`
visited 6.3 million, 1.5 million and 16.5 million.

## Main definitions

* `ClusterSearch.branch`: the branches over the qubits of a flipped check.
* `ClusterSearch.grow`: the search.
* `ClusterSearch.expand`: the open nodes of the search some levels down.
* `ClusterSearch.maskCode`: the code of the vector of a bit mask.
* `ClusterSearch.matrixCode`: the code of a vector through a matrix.

## Main statements

* `ClusterSearch.lt_hammingNorm_of_grow`: every bad vector has weight more than `K + 1`.
* `ClusterSearch.mem_C_X_of_code_eq_zero`: the logical parities of a code detect the logical
  operators, from a dual frame of `X`-logical operators.
* `ClusterSearch.xDistGE_of_grow`: the `X`-distance of a CSS code from a search.
* `ClusterSearch.xDistGE_of_matrix`: the same, for a code given by a matrix whose rows are
  `Z`-checks and `Z`-logical operators.
* `ClusterSearch.grow_of_expand`: the search from the open nodes some levels down, to check
  the search in chunks.
-/

open Finset

namespace ClusterSearch

open Matrix

open SyndromeSearch (pop popLE popLE_of_pop_le pop_xor_le)

/-! ### The search -/

/-- The branches over the qubits `L` of a flipped check. The qubit `q` is skipped when it is
decided (a bit of `E`); otherwise `g` runs the branch where it is chosen. Either way it is decided
in the later branches. -/
def branch (g : ℕ → ℕ → Bool) (col : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: L, E => (E.testBit q || g (col q) (E ||| 2 ^ q)) && branch g col L (E ||| 2 ^ q)

/-- **The search** with `k` qubits left, from the code `s` of the chosen qubits and the mask `E`
of the decided qubits. The code of qubit `q` is `col q`, and `nbr c` lists the qubits of the
check `c`. A qubit flips at most `w` bits of the syndrome `F`. -/
def grow (col : ℕ → ℕ) (nbr : ℕ → List ℕ) (F w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => !(s &&& F).beq 0 || s.beq 0
  | k + 1, s, E =>
    bif (s &&& F).beq 0 then s.beq 0
    else !popLE (s &&& F) (w * (k + 1)) ||
      branch (fun c E' => grow col nbr F w k (s ^^^ c) E') col (nbr (Nat.log2 (s &&& F))) E

/-! ### Codes of vectors -/

variable {n : ℕ} {ε : (Fin n → F2) → ℕ}

theorem code_zero (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) : ε 0 = 0 := by
  have h := hε 0 0
  rw [add_zero] at h
  have : ε 0 ^^^ ε 0 = 0 := Nat.xor_self _
  omega

theorem sum_single_eq (v : Fin n → F2) :
    ∑ i ∈ univ.filter (fun i => v i ≠ 0), Pi.single i (1 : F2) = v := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_ite_eq]
  rcases F2.eq_zero_or_eq_one (v j) with h | h <;> simp [h]

variable {col : ℕ → ℕ}

theorem exists_testBit_of_sum (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (T : Finset (Fin n)) {c : ℕ}
    (h : (ε (∑ i ∈ T, Pi.single i 1)).testBit c = true) : ∃ i ∈ T, (col i).testBit c = true := by
  induction T using Finset.induction_on with
  | empty => simp [code_zero hε] at h
  | insert a T ha ih =>
    rw [sum_insert ha, hε, hcol, Nat.testBit_xor] at h
    cases hc : (col a).testBit c
    · rw [hc, Bool.false_xor] at h
      obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, mem_insert_of_mem hi, h'⟩
    · exact ⟨a, mem_insert_self _ _, hc⟩

/-- A bit of the code of a vector is a bit of the code of one of its qubits. -/
theorem exists_testBit (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (v : Fin n → F2) {c : ℕ}
    (h : (ε v).testBit c = true) : ∃ i, v i ≠ 0 ∧ (col i).testBit c = true := by
  rw [← sum_single_eq v] at h
  obtain ⟨i, hi, h'⟩ := exists_testBit_of_sum hε hcol _ h
  exact ⟨i, (mem_filter.1 hi).2, h'⟩

/-- Each qubit flips at most `w` bits of `F`, so a vector flips at most `w` per qubit. -/
theorem pop_code_le (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) {b F w : ℕ}
    (hw : ∀ i : Fin n, pop b (col i &&& F) ≤ w) (v : Fin n → F2) :
    pop b (ε v &&& F) ≤ w * hammingNorm v := by
  have key : ∀ T : Finset (Fin n), pop b (ε (∑ i ∈ T, Pi.single i 1) &&& F) ≤ w * T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [code_zero hε, SyndromeSearch.pop_zero]
    | insert a T ha ih =>
      rw [sum_insert ha, hε, hcol, Nat.and_xor_distrib_right, card_insert_of_notMem ha,
        Nat.mul_succ]
      have := pop_xor_le b (col a &&& F) (ε (∑ i ∈ T, Pi.single i 1) &&& F)
      have := hw a
      omega
  have := key (univ.filter fun i => v i ≠ 0)
  rwa [sum_single_eq] at this

/-! ### Weights -/

/-- The weight of `u + x` for `x` under `u`. -/
theorem hammingNorm_add_of_le {u x : Fin n → F2} (hxu : ∀ i, x i ≠ 0 → u i ≠ 0) :
    hammingNorm (u + x) + hammingNorm x = hammingNorm u := by
  simp only [hammingNorm, card_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := hxu i
  rcases F2.eq_zero_or_eq_one (u i) with hu | hu <;>
    rcases F2.eq_zero_or_eq_one (x i) with hx | hx <;> simp_all [F2.add_self]

theorem hammingNorm_add_single {x : Fin n → F2} {j : Fin n} (hxj : x j = 0) :
    hammingNorm (x + Pi.single j 1) = hammingNorm x + 1 := by
  have h := hammingNorm_add_of_le (u := x + Pi.single j 1) (x := Pi.single j 1) fun i hi => by
    by_cases hij : i = j
    · subst hij
      simp [hxj]
    · simp [hij] at hi
  have hss : (Pi.single j (1 : F2) : Fin n → F2) + Pi.single j 1 = 0 :=
    funext fun i => F2.add_self _
  rw [add_assoc, hss, add_zero, hammingNorm_single j one_ne_zero] at h
  omega

/-! ### Soundness -/

/-- **The branches over a flipped check are sound.** If a qubit `i` of the list is in `u` and not
in `x`, and every branch where a qubit of `u` outside `x` is chosen fails, then the branches
fail. -/
theorem branch_sound {g : ℕ → ℕ → Bool} {u x : Fin n → F2}
    (hstep : ∀ (i : Fin n) (E : ℕ), u i ≠ 0 → x i = 0 →
      (∀ j : Fin n, (E ||| 2 ^ i.val).testBit j = true → u j ≠ 0 →
        (x + Pi.single i (1 : F2) : Fin n → F2) j ≠ 0) →
      g (col i) (E ||| 2 ^ i.val) = true → False) :
    ∀ (L : List ℕ) (E : ℕ), branch g col L E = true →
      (∀ j : Fin n, E.testBit j = true → u j ≠ 0 → x j ≠ 0) →
      (∃ i : Fin n, i.val ∈ L ∧ u i ≠ 0 ∧ x i = 0) → False
  | [], _, _, _, ⟨_, hi, _⟩ => by simp at hi
  | q :: L, E, h, hE, ⟨i, hi, hui, hxi⟩ => by
    rw [branch, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hq : ∃ j : Fin n, j.val = q ∧ u j ≠ 0 ∧ x j = 0
    · obtain ⟨j, rfl, huj, hxj⟩ := hq
      have hEj : E.testBit j = false := by
        rw [← Bool.not_eq_true]
        exact fun h => hE j h huj hxj
      rw [hEj, Bool.false_or] at h1
      refine hstep j E huj hxj (fun l hl hul => ?_) h1
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at hl
      by_cases hlj : l = j
      · subst hlj
        simp [hxj]
      · rcases hl with hl | hl
        · simpa [Pi.single_apply, hlj] using hE l hl hul
        · exact absurd (Fin.ext hl.symm) hlj
    · refine branch_sound hstep L (E ||| 2 ^ q) h2 (fun l hl hul hxl => ?_) ⟨i, ?_, hui, hxi⟩
      · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at hl
        rcases hl with hl | hl
        · exact hE l hl hul hxl
        · exact hq ⟨l, hl.symm, hul, hxl⟩
      · rcases List.mem_cons.1 hi with h | h
        · exact absurd ⟨i, h, hui, hxi⟩ hq
        · exact h

variable {nbr : ℕ → List ℕ} {b F w : ℕ}

/-- **Soundness of the search.** Let `u` be a bad vector such that every bad vector of smaller
weight has a zero code. The search from a nonzero vector `x` under `u`, whose decided qubits in
`u` are in `x`, with at least the weight of `u + x` left, fails. -/
theorem grow_sound (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (hF : F < 2 ^ b)
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < b → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, pop b (col i &&& F) ≤ w) {u : Fin n → F2} (hu0 : ε u &&& F = 0)
    (hu : ε u ≠ 0) (hmin : ∀ v, hammingNorm v < hammingNorm u → ε v &&& F = 0 → ε v = 0) :
    ∀ (k s E : ℕ) (x : Fin n → F2), grow col nbr F w k s E = true → s = ε x → x ≠ 0 →
      (∀ i, x i ≠ 0 → u i ≠ 0) → (∀ i : Fin n, E.testBit i = true → u i ≠ 0 → x i ≠ 0) →
      hammingNorm u ≤ hammingNorm x + k → False := by
  intro k
  induction k with
  | zero =>
    intro s E x h hs hx hxu _ hk
    have hv := hammingNorm_add_of_le hxu
    have h0 : u + x = 0 := hammingNorm_eq_zero.1 (by omega)
    have hux : u = x := by
      funext i
      have := congrFun h0 i
      rcases F2.eq_zero_or_eq_one (u i) with h1 | h1 <;>
        rcases F2.eq_zero_or_eq_one (x i) with h2 | h2 <;> simp_all [F2.add_self]
    subst hux
    subst hs
    rw [grow, hu0, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · exact hu (Nat.eq_of_beq_eq_true h)
  | succ k ih =>
    intro s E x h hs hx hxu hE hk
    have hv := hammingNorm_add_of_le hxu
    have hεvF : ε (u + x) &&& F = s &&& F := by
      rw [hε, ← hs, Nat.and_xor_distrib_right, hu0, Nat.zero_xor]
    rw [grow] at h
    by_cases ht : s &&& F = 0
    · rw [show (s &&& F).beq 0 = true by rw [ht]; rfl, Bool.cond_true] at h
      have hs0 : s = 0 := Nat.eq_of_beq_eq_true h
      have hxpos := hammingNorm_pos_iff.2 hx
      have := hmin (u + x) (by omega) (by rw [hεvF, ht])
      rw [hε, ← hs, hs0, Nat.xor_zero] at this
      exact hu this
    · rw [show (s &&& F).beq 0 = false from
        Bool.eq_false_iff.2 fun h => ht (Nat.eq_of_beq_eq_true h),
      Bool.cond_false, Bool.or_eq_true] at h
      have htF : s &&& F < 2 ^ b := lt_of_le_of_lt Nat.and_le_right hF
      rcases h with h | h
      · have hpop := pop_code_le hε hcol hw (u + x)
        rw [hεvF] at hpop
        rw [popLE_of_pop_le (w * (k + 1)) (s &&& F) htF
          (le_trans hpop (Nat.mul_le_mul_left _ (by omega)))] at h
        exact absurd h (by decide)
      · have htc := Nat.testBit_log2 ht
        have hcb : Nat.log2 (s &&& F) < b := (Nat.log2_lt ht).2 htF
        generalize Nat.log2 (s &&& F) = c at htc hcb h
        have hvc : (ε (u + x)).testBit c = true := by
          rw [← hεvF, Nat.testBit_and, Bool.and_eq_true] at htc
          exact htc.1
        obtain ⟨i, hvi, hci⟩ := exists_testBit hε hcol (u + x) hvc
        have hux : u i ≠ 0 ∧ x i = 0 := by
          have := hxu i
          rcases F2.eq_zero_or_eq_one (u i) with h1 | h1 <;>
            rcases F2.eq_zero_or_eq_one (x i) with h2 | h2 <;> simp_all [F2.add_self]
        refine branch_sound (g := fun c E => grow col nbr F w k (s ^^^ c) E)
          (fun j E' huj hxj hE' hg => ih _ _ (x + Pi.single j 1) hg ?_ ?_ ?_ hE' ?_) _ E h hE
          ⟨i, hnbr i _ hcb hci, hux⟩
        · rw [hε, hcol, hs]
        · intro h0
          have := congrFun h0 j
          simp [hxj] at this
        · intro l hl
          by_cases hlj : l = j
          · subst hlj
            exact huj
          · simp only [Pi.add_apply, Pi.single_apply, hlj, ↓reduceIte, add_zero] at hl
            exact hxu l hl
        · rw [hammingNorm_add_single hxj]
          omega

/-- **Every bad vector has weight more than `K + 1`**, from searches from the qubits of `starts`,
each excluding the earlier ones, if every bad vector has a bad vector of the same weight
containing one of these qubits. With `starts` the list of all qubits, this holds for every code;
for a code with symmetries, a few starting qubits suffice. -/
theorem lt_hammingNorm_of_grow (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (hF : F < 2 ^ b)
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < b → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, pop b (col i &&& F) ≤ w) {K : ℕ} {starts : List ℕ}
    (hS : branch (grow col nbr F w K) col starts 0 = true)
    (hstart : ∀ u : Fin n → F2, ε u &&& F = 0 → ε u ≠ 0 → ∃ u' : Fin n → F2,
      ε u' &&& F = 0 ∧ ε u' ≠ 0 ∧ hammingNorm u' = hammingNorm u ∧
        ∃ i : Fin n, i.val ∈ starts ∧ u' i ≠ 0) :
    ∀ u : Fin n → F2, ε u &&& F = 0 → ε u ≠ 0 → K + 1 < hammingNorm u := by
  intro u
  induction hn : hammingNorm u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    intro hu0 hu
    by_contra hK
    obtain ⟨u', hu'0, hu', hw', i, hi, hui⟩ := hstart u hu0 hu
    refine branch_sound (g := grow col nbr F w K) (u := u') (x := 0)
      (fun j E huj _ hE' hg => grow_sound hε hcol hF hnbr hw hu'0 hu' (fun v hv hv0 => ?_) K
        (col j) _ (0 + Pi.single j 1) hg ?_ ?_ ?_ hE' ?_) starts 0 hS (by simp)
      ⟨i, hi, hui, rfl⟩
    · by_contra hne
      have := ih (hammingNorm v) (by omega) v rfl hv0 hne
      omega
    · rw [zero_add, hcol]
    · intro h0
      have := congrFun h0 j
      simp at this
    · intro l hl
      by_cases hlj : l = j
      · subst hlj
        exact huj
      · simp [hlj] at hl
    · rw [zero_add, hammingNorm_single j one_ne_zero]
      omega

/-! ### Splitting the search -/

/-- The open nodes of the branches over a check, where `h` lists the open nodes of a branch. -/
def expandBranch (h : ℕ → ℕ → List (ℕ × ℕ × ℕ)) (col : ℕ → ℕ) :
    List ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | q :: L, E => (bif E.testBit q then [] else h (col q) (E ||| 2 ^ q)) ++
      expandBranch h col L (E ||| 2 ^ q)

/-- The nodes `(k, s, E)` of the search `D` levels below a node, or above if the search stops
there. -/
def expand (col : ℕ → ℕ) (nbr : ℕ → List ℕ) (F w : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, k, s, E => [(k, s, E)]
  | _ + 1, 0, s, E => [(0, s, E)]
  | D + 1, k + 1, s, E =>
    bif (s &&& F).beq 0 || !popLE (s &&& F) (w * (k + 1)) then [(k + 1, s, E)]
    else expandBranch (fun c E' => expand col nbr F w D k (s ^^^ c) E') col
      (nbr (Nat.log2 (s &&& F))) E

theorem branch_of_expandBranch {g : ℕ → ℕ → Bool} {h : ℕ → ℕ → List (ℕ × ℕ × ℕ)}
    {P : ℕ × ℕ × ℕ → Prop} (hgh : ∀ c E, (∀ x ∈ h c E, P x) → g c E = true) :
    ∀ (L : List ℕ) (E : ℕ), (∀ x ∈ expandBranch h col L E, P x) → branch g col L E = true
  | [], _, _ => rfl
  | q :: L, E, hP => by
    rw [branch, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, branch_of_expandBranch hgh L _ fun x hx => hP x
      (List.mem_append_right _ hx)⟩
    cases hq : E.testBit q
    · exact Or.inr (hgh _ _ fun x hx => hP x (List.mem_append_left _ (by simpa [hq] using hx)))
    · exact Or.inl rfl

/-- **The search from the nodes `D` levels below.** -/
theorem grow_of_expand {col : ℕ → ℕ} {nbr : ℕ → List ℕ} {F w : ℕ} :
    ∀ (D k s E : ℕ), (∀ x ∈ expand col nbr F w D k s E,
      grow col nbr F w x.1 x.2.1 x.2.2 = true) → grow col nbr F w k s E = true
  | 0, k, s, E, h => h (k, s, E) (by simp [expand])
  | _ + 1, 0, s, E, h => h (0, s, E) (by simp [expand])
  | D + 1, k + 1, s, E, h => by
    cases hc : ((s &&& F).beq 0 || !popLE (s &&& F) (w * (k + 1)))
    · rw [expand, hc, Bool.cond_false] at h
      rw [Bool.or_eq_false_iff] at hc
      rw [grow, hc.1, Bool.cond_false, Bool.or_eq_true]
      exact Or.inr (branch_of_expandBranch (fun c E' hP => grow_of_expand D k _ E' hP) _ E h)
    · rw [expand, hc, Bool.cond_true] at h
      exact h _ (List.mem_singleton_self _)

/-- **The searches from the starting qubits, from the nodes `D` levels below.** -/
theorem branch_grow_of_expand {col : ℕ → ℕ} {nbr : ℕ → List ℕ} {F w K D : ℕ} {starts : List ℕ}
    (h : ∀ x ∈ expandBranch (expand col nbr F w D K) col starts 0,
      grow col nbr F w x.1 x.2.1 x.2.2 = true) :
    branch (grow col nbr F w K) col starts 0 = true :=
  branch_of_expandBranch (fun _ _ hP => grow_of_expand D K _ _ hP) starts 0 h

/-! ### Codes of bit masks -/

/-- A natural number from its digits in base `2 ^ 256`, the most significant first: a long table
written in lines of bounded length. -/
def ofDigits256 (L : List ℕ) : ℕ := L.foldl (fun acc a => acc * 2 ^ 256 + a) 0

/-- The vector of the bits of a mask. -/
def maskVec (n m : ℕ) : Fin n → F2 := fun i => if m.testBit i then 1 else 0


/-- The code of the vector of the bits of `m` below `j`: the exclusive or of their codes. -/
def maskCode (col : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, m => maskCode col j m ^^^ (if m.testBit j then col j else 0)

/-- **The code of the vector of a bit mask.** -/
theorem code_mask (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (m : ℕ) :
    ε (maskVec n m) = maskCode col n m := by
  have key : ∀ j, j ≤ n →
      ε (fun i : Fin n => if i.val < j ∧ m.testBit i = true then 1 else 0) = maskCode col j m := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [maskCode]
      convert code_zero hε using 2
      funext i
      simp
    | succ j ih =>
      intro hj
      have hsplit : (fun i : Fin n => if i.val < j + 1 ∧ m.testBit i = true then (1 : F2) else 0) =
          (fun i : Fin n => if i.val < j ∧ m.testBit i = true then 1 else 0) +
            if m.testBit j then Pi.single ⟨j, hj⟩ 1 else 0 := by
        funext i
        by_cases hij : i.val = j
        · have hi : i = ⟨j, hj⟩ := Fin.ext hij
          subst hi
          cases m.testBit j <;> simp
        · have hne : i ≠ ⟨j, hj⟩ := fun h => hij (by rw [h])
          cases hm : m.testBit j <;>
            simp [hne, show i.val < j + 1 ↔ i.val < j by omega]
      rw [hsplit, hε, ih (by omega), maskCode]
      cases m.testBit j
      · simp [code_zero hε]
      · simp only [↓reduceIte]
        rw [hcol]
  rw [← key n le_rfl]
  congr 1
  funext i
  simp [maskVec, i.isLt]

/-! ### CSS codes -/

section CSS

variable {ι : Type*} [Fintype ι]

/-- **The logical parities of a code detect the `X`-logical operators.** Let the bits `b + j` of
the code be linear in the vector, and zero on the stabilizers, and let `x₀, …, x_{k-1}` be
`X`-logical operators with these bits forming the identity matrix, where `k` is the number of
logical qubits. Then an `X`-logical candidate with these bits zero is a stabilizer. -/
theorem mem_C_X_of_code_eq_zero (Q : CSSCode ι) (e : ι ≃ Fin n)
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {k b : ℕ} (hk : Q.toStabCode.numLogical = k)
    (hX : ∀ v ∈ Q.C_X, ε (v ∘ e.symm) = 0) (x : Fin k → ι → F2)
    (hxZ : ∀ i, x i ∈ Q.C_Z.dual)
    (hxbit : ∀ i j : Fin k, (ε (x i ∘ e.symm)).testBit (b + j) = decide (i = j))
    {v : ι → F2} (hv : v ∈ Q.C_Z.dual) (h0 : ε (v ∘ e.symm) = 0) : v ∈ Q.C_X := by
  let φ : (ι → F2) →ₗ[F2] (Fin k → F2) :=
    { toFun := fun v j => if (ε (v ∘ e.symm)).testBit (b + j) then 1 else 0
      map_add' := fun u v => by
        funext j
        simp only [Pi.add_apply]
        rw [show (u + v) ∘ e.symm = u ∘ e.symm + v ∘ e.symm from rfl, hε, Nat.testBit_xor]
        cases (ε (u ∘ e.symm)).testBit (b + j) <;> cases (ε (v ∘ e.symm)).testBit (b + j) <;>
          simp [F2.add_self]
      map_smul' := fun c v => by
        funext j
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply, Pi.zero_apply]
          rw [show (0 : ι → F2) ∘ e.symm = 0 from rfl, code_zero hε, Nat.zero_testBit]
          rfl
        · simp }
  let ψ : Q.C_Z.dual →ₗ[F2] (Fin k → F2) := φ ∘ₗ Q.C_Z.dual.subtype
  have hsurj : LinearMap.range ψ = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    refine ⟨∑ i, y i • ⟨x i, hxZ i⟩, ?_⟩
    rw [map_sum]
    funext j
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [ψ, φ, hxbit]
    · intro i _ hij
      simp [ψ, φ, hxbit, hij]
    · simp
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
  set K := (LinearMap.ker ψ).map Q.C_Z.dual.subtype with hK
  have hKr : Module.finrank F2 K = Module.finrank F2 (LinearMap.ker ψ) :=
    Submodule.finrank_map_subtype_eq _ _
  have hle : Q.C_X ≤ K := by
    intro y hy
    refine ⟨⟨y, Q.orth hy⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext j
    simp [ψ, φ, hX y hy]
  have h1 := Q.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank Q.C_Z
  have heq : Q.C_X = K := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  refine ⟨⟨v, hv⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  funext j
  simp [ψ, φ, h0]

variable {nbr : ℕ → List ℕ} {b F w : ℕ}

/-- **The `X`-distance of a CSS code from a search.** The code `ε` of the vectors, read through a
numbering `e` of the qubits, has zero syndrome exactly on the `X`-logical candidates, and is zero
on such a candidate exactly when it is a stabilizer. -/
theorem xDistGE_of_grow (Q : CSSCode ι) (e : ι ≃ Fin n) (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcol : ∀ i : Fin n, ε (Pi.single i 1) = col i) (hF : F < 2 ^ b)
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < b → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, pop b (col i &&& F) ≤ w)
    (hsyn : ∀ v : ι → F2, ε (v ∘ e.symm) &&& F = 0 ↔ v ∈ Q.C_Z.dual)
    (hlog : ∀ v ∈ Q.C_Z.dual, ε (v ∘ e.symm) = 0 ↔ v ∈ Q.C_X) {K : ℕ} {starts : List ℕ}
    (hS : branch (grow col nbr F w K) col starts 0 = true)
    (hstart : ∀ v ∈ Q.C_Z.dual, v ∉ Q.C_X → ∃ v' ∈ Q.C_Z.dual, v' ∉ Q.C_X ∧
      hammingNorm v' = hammingNorm v ∧ ∃ i : Fin n, i.val ∈ starts ∧ v' (e.symm i) ≠ 0) :
    Q.XDistGE (K + 2) := by
  intro v hv hwt
  by_contra hX
  have hcomp : ∀ u : Fin n → F2, (u ∘ e) ∘ e.symm = u := fun u => by
    funext i
    simp
  have := lt_hammingNorm_of_grow hε hcol hF hnbr hw hS (fun u hu0 hu => ?_) (v ∘ e.symm)
    ((hsyn v).2 hv) (fun h => hX ((hlog v hv).1 h))
  · rw [hammingNorm_comp_equiv] at this
    omega
  · have hu0' := (hsyn (u ∘ e)).1 (by rwa [hcomp])
    obtain ⟨v', hv', hv'X, hwv', i, hi, hvi⟩ := hstart (u ∘ e) hu0'
      (fun h => hu (by rw [← hcomp u]; exact (hlog _ hu0').2 h))
    refine ⟨v' ∘ e.symm, (hsyn v').2 hv', fun h => hv'X ((hlog v' hv').1 h), ?_, i, hi, hvi⟩
    rw [hammingNorm_comp_equiv, hwv', hammingNorm_comp_equiv]

/-! ### Codes from matrices -/

/-- The code of a vector through a matrix: the bits of its product, in binary. -/
def matrixCode {r : ℕ} (M : Matrix (Fin r) (Fin n) F2) (u : Fin n → F2) : ℕ :=
  (SyndromePacking.bitmask r).enc (M *ᵥ u)

theorem matrixCode_add {r : ℕ} (M : Matrix (Fin r) (Fin n) F2) (u v : Fin n → F2) :
    matrixCode M (u + v) = matrixCode M u ^^^ matrixCode M v := by
  rw [matrixCode, Matrix.mulVec_add, ← (SyndromePacking.bitmask r).add_enc]
  rfl

theorem testBit_matrixCode {r : ℕ} (M : Matrix (Fin r) (Fin n) F2) (u : Fin n → F2) (j : ℕ) :
    (matrixCode M u).testBit j = if h : j < r then decide ((M *ᵥ u) ⟨j, h⟩ = 1) else false :=
  SyndromePacking.testBit_bitmask_sum _ j

theorem matrixCode_and_eq_zero_iff {N k : ℕ} (M : Matrix (Fin (N + k)) (Fin n) F2)
    (u : Fin n → F2) :
    matrixCode M u &&& (2 ^ N - 1) = 0 ↔ ∀ j : Fin N, (M *ᵥ u) (Fin.castAdd k j) = 0 := by
  constructor
  · intro h j
    have := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, j.isLt, decide_true,
      Bool.and_true, Nat.zero_testBit, testBit_matrixCode, show j.val < N + k by omega,
      dite_true, decide_eq_false_iff_not] at this
    rcases F2.eq_zero_or_eq_one ((M *ᵥ u) (Fin.castAdd k j)) with h1 | h1
    · exact h1
    · exact absurd h1 this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit, testBit_matrixCode]
    by_cases hj : j < N
    · have := h ⟨j, hj⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [Fin.castAdd_mk] at this
      simp [this]
    · simp [hj]

variable {nbr : ℕ → List ℕ} {w : ℕ}

/-- **The `X`-distance of a CSS code from a search through a matrix.** The first `N` rows of the
matrix `M` are checks of the `X`-logical candidates, and its last `k` rows, for `k` the number of
logical qubits, are orthogonal to the stabilizers. The `X`-logical operators of the masks `xm`
have the identity matrix as their bits on these last rows. -/
theorem xDistGE_of_matrix (Q : CSSCode ι) (e : ι ≃ Fin n) {N k : ℕ}
    (M : Matrix (Fin (N + k)) (Fin n) F2)
    (hZ : ∀ v : ι → F2, (∀ j : Fin N, (M *ᵥ (v ∘ e.symm)) (Fin.castAdd k j) = 0) ↔
      v ∈ Q.C_Z.dual)
    (hX : ∀ v ∈ Q.C_X, ∀ j : Fin k, (M *ᵥ (v ∘ e.symm)) (Fin.natAdd N j) = 0)
    (hk : Q.toStabCode.numLogical = k) (hcol : ∀ i : Fin n, matrixCode M (Pi.single i 1) = col i)
    (xm : Fin k → ℕ) (hxZ : ∀ i, maskCode col n (xm i) &&& (2 ^ N - 1) = 0)
    (hxbit : ∀ i j : Fin k, (maskCode col n (xm i)).testBit (N + j) = decide (i = j))
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < N → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, pop N (col i &&& (2 ^ N - 1)) ≤ w) {K : ℕ} {starts : List ℕ}
    (hS : branch (grow col nbr (2 ^ N - 1) w K) col starts 0 = true)
    (hstart : ∀ v ∈ Q.C_Z.dual, v ∉ Q.C_X → ∃ v' ∈ Q.C_Z.dual, v' ∉ Q.C_X ∧
      hammingNorm v' = hammingNorm v ∧ ∃ i : Fin n, i.val ∈ starts ∧ v' (e.symm i) ≠ 0) :
    Q.XDistGE (K + 2) := by
  have hε := matrixCode_add M
  have hsyn : ∀ v : ι → F2, matrixCode M (v ∘ e.symm) &&& (2 ^ N - 1) = 0 ↔ v ∈ Q.C_Z.dual :=
    fun v => (matrixCode_and_eq_zero_iff M _).trans (hZ v)
  have hcode0 : ∀ v ∈ Q.C_X, matrixCode M (v ∘ e.symm) = 0 := by
    intro v hv
    have hs := (matrixCode_and_eq_zero_iff M _).1 ((hsyn v).2 (Q.orth hv))
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, testBit_matrixCode]
    by_cases hj : j < N + k
    · rw [dite_eq_left_of_eq_true (eq_true hj), decide_eq_false_iff_not]
      by_cases hjN : j < N
      · have := hs ⟨j, hjN⟩
        simp only [Fin.castAdd_mk] at this
        rw [this]
        decide
      · have := hX v hv ⟨j - N, by omega⟩
        simp only [Fin.natAdd_mk, show N + (j - N) = j by omega] at this
        rw [this]
        decide
    · simp [hj]
  have hxv : ∀ i, (fun p => if (xm i).testBit (e p) then (1 : F2) else 0) ∘ e.symm =
      maskVec n (xm i) := fun i => by
    funext q
    simp [maskVec]
  refine xDistGE_of_grow Q e hε hcol (b := N) (Nat.sub_lt (Nat.two_pow_pos N) one_pos) hnbr hw hsyn
    (fun v hv => ⟨fun h0 => ?_, fun h => hcode0 v h⟩) hS hstart
  refine mem_C_X_of_code_eq_zero Q e hε (b := N) hk hcode0
    (fun i p => if (xm i).testBit (e p) then 1 else 0) (fun i => ?_) (fun i j => ?_) hv h0
  · rw [← hsyn, hxv, code_mask hε hcol]
    exact hxZ i
  · rw [hxv, code_mask hε hcol]
    exact hxbit i j

omit [Fintype ι] in
/-- The last rows of a matrix vanish on the code generated by a matrix if they vanish on its
rows. -/
theorem forall_natAdd_eq_zero_of_rows {N k : ℕ} (M : Matrix (Fin (N + k)) (Fin n) F2)
    (e : ι ≃ Fin n) {ρ : Type*} (H : Matrix ρ ι F2)
    (h : ∀ g, ∀ j : Fin k, (M *ᵥ (H.row g ∘ e.symm)) (Fin.natAdd N j) = 0) :
    ∀ v ∈ LinearCode.ofGenerator H, ∀ j : Fin k, (M *ᵥ (v ∘ e.symm)) (Fin.natAdd N j) = 0 := by
  intro v hv j
  let φ : (ι → F2) →ₗ[F2] F2 :=
    { toFun := fun v => (M *ᵥ (v ∘ e.symm)) (Fin.natAdd N j)
      map_add' := fun u v => by
        rw [show (u + v) ∘ e.symm = u ∘ e.symm + v ∘ e.symm from rfl, Matrix.mulVec_add]
        rfl
      map_smul' := fun c v => by
        rw [show (c • v) ∘ e.symm = c • (v ∘ e.symm) from rfl, Matrix.mulVec_smul]
        rfl }
  have : LinearCode.ofGenerator H ≤ LinearMap.ker φ := by
    rw [LinearCode.ofGenerator, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact h g j
  exact this hv

omit [Fintype ι] in
/-- The rows of a matrix through the bit masks of a table. -/
theorem mulVec_row_eq_zero_of_masks {N k : ℕ} (M : Matrix (Fin (N + k)) (Fin n) F2)
    (hcol : ∀ i : Fin n, matrixCode M (Pi.single i 1) = col i) (e : ι ≃ Fin n) {ρ : Type*}
    (H : Matrix ρ ι F2) (rowMask : ρ → ℕ)
    (hrow : ∀ g, ∀ q : Fin n, H g (e.symm q) = if (rowMask g).testBit q then 1 else 0)
    (hcode : ∀ g, maskCode col n (rowMask g) >>> N = 0) (g : ρ) (j : Fin k) :
    (M *ᵥ (H.row g ∘ e.symm)) (Fin.natAdd N j) = 0 := by
  have hv : H.row g ∘ e.symm = maskVec n (rowMask g) := by
    funext q
    exact hrow g q
  have hb := congrArg (fun x => x.testBit j) (hcode g)
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at hb
  rw [← code_mask (matrixCode_add M) hcol, ← hv, testBit_matrixCode,
    dite_eq_left_of_eq_true (eq_true (by omega)), decide_eq_false_iff_not] at hb
  simp only [Fin.natAdd] at hb ⊢
  rcases F2.eq_zero_or_eq_one ((M *ᵥ (H.row g ∘ e.symm)) ⟨N + j, by omega⟩) with h1 | h1
  · exact h1
  · exact absurd h1 hb

end CSS

end ClusterSearch
