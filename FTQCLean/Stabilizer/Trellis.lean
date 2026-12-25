/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Weight bounds from a trellis

To show that no binary vector `u` of weight at most `k` satisfies a list of parity checks and has
odd overlap with a given row, the vectors are followed coordinate by coordinate. Only the checks
which some coordinate has met and which are not yet complete matter: each such check is given a
slot, one of the numbers `0, …, b - 1`, and a complete check, whose value must be zero, gives its
slot back. The states are the values of the slots, so there are at most `2 ^ b` of them, however
many vectors there are. This is the trellis of a linear block code: J. K. Wolf, *Efficient maximum
likelihood decoding of linear block codes using a trellis*, IEEE Trans. Inform. Theory 24 (1978)
76-80.

The set of the pairs (weight `w`, state `s`) reached so far is one natural number, whose bit
`w * 2 ^ b + s` says that the pair is reached. Changing the bit `t` of all states at once exchanges
blocks of `2 ^ t` bits, so that a coordinate costs a few shifts and bitwise operations on numbers of
`2 ^ (b + e)` bits, with `k < 2 ^ e`, and the kernel follows a code with few open checks at a cost
linear in its length.

## Main statements

* `Trellis.Check`: the check, a computation with natural numbers.
* `Trellis.steps`: the steps for a list of rows, from a slot for each row.
* `Trellis.lt_card_of_check`: soundness for a vector with coordinates in `ℕ`.
* `Trellis.lt_hammingNorm_of_check`: soundness for a vector on `Fin n`.
-/

open Finset

namespace Trellis

/-! ### Sets of indices as natural numbers -/

/-- The indices below `2 ^ (t + 1 + d)` whose bit `t` is zero. -/
def low (t : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 2 ^ t - 1
  | d + 1 => low t d ||| (low t d).shiftLeft (2 ^ (t + 1 + d))

theorem testBit_low (t : ℕ) : ∀ d x : ℕ,
    (low t d).testBit x = (decide (x < 2 ^ (t + 1 + d)) && !x.testBit t)
  | 0, x => by
    rw [low, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    have hp : 0 < 2 ^ t := by positivity
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      add_zero, pow_succ]
    refine ⟨fun h => ⟨by omega, by simp [Nat.div_eq_of_lt h]⟩, fun ⟨h, h'⟩ => ?_⟩
    have h2 := Nat.div_lt_of_lt_mul h
    refine (Nat.div_eq_zero_iff_lt hp).1 ?_
    generalize x / 2 ^ t = q at h' h2
    omega
  | d + 1, x => by
    have hp : 2 ^ (t + 1 + (d + 1)) = 2 ^ (t + 1 + d) + 2 ^ (t + 1 + d) := by ring
    rw [low, Nat.testBit_or, Nat.shiftLeft_eq', Nat.testBit_shiftLeft, testBit_low t d,
      testBit_low t d, hp]
    by_cases hx : x < 2 ^ (t + 1 + d)
    · simp [hx, Nat.not_le.2 hx, Nat.lt_add_right _ hx]
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hx)
      simp [Nat.testBit_two_pow_add_gt (show t < t + 1 + d by omega)]

/-- The indices of `N` with bit `t` changed. -/
def flip (r t N : ℕ) : ℕ :=
  ((N.shiftRight (2 ^ t)).land (low t (r - t - 1))).lor
    ((N.land (low t (r - t - 1))).shiftLeft (2 ^ t))

theorem testBit_flip {r t N x : ℕ} (ht : t < r) (hx : x < 2 ^ r) (h : N.testBit x = true) :
    (flip r t N).testBit (x ^^^ 2 ^ t) = true := by
  have hr : t + 1 + (r - t - 1) = r := by omega
  have key : ∀ y : ℕ, (flip r t N).testBit y =
      ((N.testBit (2 ^ t + y) && (decide (y < 2 ^ r) && !y.testBit t)) ||
        (decide (2 ^ t ≤ y) && (N.testBit (y - 2 ^ t) &&
          (decide (y - 2 ^ t < 2 ^ r) && !(y - 2 ^ t).testBit t)))) := fun y => by
    change ((N >>> 2 ^ t &&& low t (r - t - 1)) ||| (N &&& low t (r - t - 1)) <<< 2 ^ t).testBit y
      = _
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      testBit_low, hr]
  -- the index with the bit `t` set is the one without it plus `2 ^ t`
  have hadd : ∀ y : ℕ, y.testBit t = false → y ^^^ 2 ^ t = 2 ^ t + y := fun y hy => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rcases lt_trichotomy i t with hi | rfl | hi
    · rw [Nat.testBit_xor, Nat.testBit_two_pow_add_gt hi, Nat.testBit_two_pow_of_ne hi.ne',
        Bool.xor_false]
    · rw [Nat.testBit_xor, Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_self, Bool.xor_true]
    · have hy' : y % 2 ^ (t + 1) < 2 ^ t := by
        have h1 : y / 2 ^ t % 2 = 0 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using hy
        rw [pow_succ, Nat.mod_mul, h1, mul_zero, add_zero]
        exact Nat.mod_lt _ (by positivity)
      have h1 := Nat.div_add_mod y (2 ^ (t + 1))
      have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hi.ne, Bool.xor_false, ← h1,
        Nat.testBit_two_pow_mul_add _ (by omega),
        show 2 ^ t + (2 ^ (t + 1) * (y / 2 ^ (t + 1)) + y % 2 ^ (t + 1)) =
          2 ^ (t + 1) * (y / 2 ^ (t + 1)) + (2 ^ t + y % 2 ^ (t + 1)) by ring,
        Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  rw [key]
  cases hb : x.testBit t
  · rw [hadd x hb]
    simp [hb, h, hx]
  · have hy : (x ^^^ 2 ^ t).testBit t = false := by simp [Nat.testBit_xor, hb]
    have hx' : x = 2 ^ t + (x ^^^ 2 ^ t) := by
      rw [← hadd _ hy, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [← hx', h, hy]
    have hp : 0 < 2 ^ t := by positivity
    simp [show x ^^^ 2 ^ t < 2 ^ r by omega]

/-! ### The trellis -/

/-- One coordinate of the trellis: the slots whose checks contain it, and the slots whose checks
are complete after it. -/
abbrev Step := List ℕ × List ℕ

/-- The pairs reached after a list of steps, from the pairs `N`. A coordinate set to one changes
its slots and adds one to the weight. -/
def run (r b : ℕ) : List Step → ℕ → ℕ
  | [], N => N
  | (a, c) :: L, N =>
    bif N.beq 0 then 0 else run r b L
      (c.foldl (fun N t => N.land (low t (r - t - 1)))
        (N.lor ((a.foldl (fun N t => flip r t N) N).shiftLeft (2 ^ b))))

/-- The function `f` with the value `v` at `t`. -/
def set (f : ℕ → ℕ) (t v : ℕ) (t' : ℕ) : ℕ := bif t'.beq t then v else f t'

/-- The part of its check that a slot holds, as a bit mask of coordinates, is followed along the
steps: a slot is given back only when it holds one of the rows `H`, and at the end the slot `p`
holds the row `R`. -/
def Valid (b n p R : ℕ) (H : List ℕ) : List Step → ℕ → (ℕ → ℕ) → Bool
  | [], i, f => i.beq n && (f p).beq R && p.blt b
  | (a, c) :: L, i, f =>
    a.all (·.blt b) &&
      c.all (fun t => t.blt b &&
        H.any ((a.foldl (fun f t => set f t ((f t).xor (2 ^ i))) f t).beq)) &&
      Valid b n p R H L (i + 1)
        (c.foldl (fun f t => set f t 0) (a.foldl (fun f t => set f t ((f t).xor (2 ^ i))) f))

/-- **The check.** The steps `L` follow the rows `H` and `R` on `n` coordinates with `b` slots,
`R` in the slot `p`, and no pair with weight at most `k < 2 ^ e` and slot `p` equal to one is
reached. -/
def Check (n b e k p R : ℕ) (H : List ℕ) (L : List Step) : Bool :=
  Valid b n p R H L 0 (fun _ => 0) && k.blt (2 ^ e) &&
    (((run (b + e) b L 1) % 2 ^ ((k + 1) * 2 ^ b)).land (low p (b + e - p - 1))).beq
      ((run (b + e) b L 1) % 2 ^ ((k + 1) * 2 ^ b))

/-- The steps for the rows `H`, given with their slots, and the row `R` in the slot `p`. Every row
of `H` is complete after its highest coordinate. -/
def steps (n p R : ℕ) (H : List (ℕ × ℕ)) : List Step :=
  (List.range n).map fun i =>
    ((if R.testBit i then [p] else []) ++ (H.filter fun h => h.1.testBit i).map Prod.snd,
      (H.filter fun h => h.1.log2.beq i).map Prod.snd)

/-- The overlap of a vector with a bit mask, over the first `n` coordinates. -/
def form (n : ℕ) (u : ℕ → F2) (m : ℕ) : F2 := ∑ i ∈ range n, if m.testBit i then u i else 0

theorem form_xor (n : ℕ) (u : ℕ → F2) (m m' : ℕ) :
    form n u (m ^^^ m') = form n u m + form n u m' := by
  rw [form, form, form, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases m'.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem form_two_pow {n i : ℕ} (hi : i < n) (u : ℕ → F2) : form n u (2 ^ i) = u i := by
  rw [form, sum_eq_single_of_mem i (mem_range.2 hi)]
  · simp
  · intro j _ hj
    simp [Nat.testBit_two_pow_of_ne (Ne.symm hj)]

theorem form_foldl_set {n i : ℕ} (hi : i < n) {u : ℕ → F2} (hu : u i = 0) : ∀ (a : List ℕ)
    (f : ℕ → ℕ) (s : ℕ), form n u (a.foldl (fun f t => set f t ((f t).xor (2 ^ i))) f s) =
      form n u (f s)
  | [], _, _ => rfl
  | t :: a, f, s => by
    rw [List.foldl_cons, form_foldl_set hi hu a]
    rcases eq_or_ne s t with rfl | hst
    · have hset : set f s ((f s).xor (2 ^ i)) s = f s ^^^ 2 ^ i := by simp [set]
      rw [hset, form_xor, form_two_pow hi, hu, add_zero]
    · simp [set, hst]

/-- The slots of the index `x` hold the overlaps of `u` with the masks `f`. -/
def Holds (n b : ℕ) (u : ℕ → F2) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ t < b, (if x.testBit t then 1 else 0 : F2) = form n u (f t)

theorem foldl_flip {n r b i : ℕ} {u : ℕ → F2} (hi : i < n) (hb : b ≤ r) (hu : u i = 1) :
    ∀ (a : List ℕ) (N x : ℕ) (f : ℕ → ℕ), (∀ t ∈ a, t < b) → x < 2 ^ r → N.testBit x = true →
      Holds n b u f x → ∃ x' < 2 ^ r, x' / 2 ^ b = x / 2 ^ b ∧
        (a.foldl (fun N t => flip r t N) N).testBit x' = true ∧
        Holds n b u (a.foldl (fun f t => set f t ((f t).xor (2 ^ i))) f) x'
  | [], _, x, _, _, hx, hN, h => ⟨x, hx, rfl, hN, h⟩
  | t :: a, N, x, f, ha, hx, hN, h => by
    have ht := ha t List.mem_cons_self
    obtain ⟨x', hx', hq, hN', h'⟩ := foldl_flip hi hb hu a (flip r t N) (x ^^^ 2 ^ t)
      (set f t ((f t).xor (2 ^ i))) (fun s hs => ha s (List.mem_cons_of_mem _ hs))
      (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) (ht.trans_le hb)))
      (testBit_flip (ht.trans_le hb) hx hN) (fun s hs => by
        have hs' := h s hs
        rcases eq_or_ne s t with rfl | hst
        · have hset : set f s ((f s).xor (2 ^ i)) s = f s ^^^ 2 ^ i := by simp [set]
          rw [hset, form_xor, form_two_pow hi, hu, ← hs', Nat.testBit_xor,
            Nat.testBit_two_pow_self]
          cases x.testBit s <;> decide
        · have hset : set f t ((f t).xor (2 ^ i)) s = f s := by simp [set, hst]
          rw [hset, ← hs', Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm hst),
            Bool.xor_false])
    refine ⟨x', hx', hq.trans ?_, hN', h'⟩
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
      Nat.shiftRight_eq_div_pow (2 ^ t), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) ht),
      Nat.xor_zero]

theorem foldl_close {n r b : ℕ} {u : ℕ → F2} (hb : b ≤ r) {x : ℕ} (hx : x < 2 ^ r) :
    ∀ (c : List ℕ) (N : ℕ) (f : ℕ → ℕ), (∀ t ∈ c, t < b ∧ form n u (f t) = 0) →
      N.testBit x = true → Holds n b u f x →
        (c.foldl (fun N t => N.land (low t (r - t - 1))) N).testBit x = true ∧
        Holds n b u (c.foldl (fun f t => set f t 0) f) x
  | [], _, _, _, hN, h => ⟨hN, h⟩
  | t :: c, N, f, hc, hN, h => by
    obtain ⟨ht, h0⟩ := hc t List.mem_cons_self
    have hbit : x.testBit t = false := by
      have := h t ht
      rw [h0] at this
      cases hx : x.testBit t <;> simp_all
    have hform : form n u 0 = 0 := by simp [form]
    refine foldl_close hb hx c _ (set f t 0)
      (fun s hs => ⟨(hc s (List.mem_cons_of_mem _ hs)).1, ?_⟩) ?_ fun s hs => ?_
    · rcases eq_or_ne s t with rfl | hst
      · simpa [set] using hform
      · simpa [set, hst] using (hc s (List.mem_cons_of_mem _ hs)).2
    · change (N &&& low t (r - t - 1)).testBit x = true
      rw [Nat.testBit_and, hN, testBit_low, show t + 1 + (r - t - 1) = r by omega, hbit]
      simpa using hx
    · rcases eq_or_ne s t with rfl | hst
      · simpa [set, hbit] using hform.symm
      · simpa [set, hst] using h s hs

theorem lt_of_valid {b n p R : ℕ} {H : List ℕ} : ∀ {L : List Step} {i : ℕ} {f : ℕ → ℕ},
    Valid b n p R H L (i + 1) f = true → i < n
  | [], i, f, h => by
    simp only [Valid, Bool.and_eq_true, Nat.beq_eq] at h
    omega
  | (a, c) :: L, i, f, h => by
    simp only [Valid, Bool.and_eq_true] at h
    exact (Nat.lt_succ_self i).trans (lt_of_valid h.2)

/-- **Soundness of the steps**: a vector which satisfies the rows `H` is followed by an index whose
weight part grows by the number of its nonzero coordinates. -/
theorem testBit_run {n b e p R : ℕ} {H : List ℕ} {u : ℕ → F2} (hH : ∀ m ∈ H, form n u m = 0) :
    ∀ (L : List Step) (i N x : ℕ) (f : ℕ → ℕ), Valid b n p R H L i f = true →
      x / 2 ^ b + #{j ∈ Ico i n | u j ≠ 0} < 2 ^ e → N.testBit x = true → Holds n b u f x →
      ∃ x' : ℕ, x' / 2 ^ b = x / 2 ^ b + #{j ∈ Ico i n | u j ≠ 0} ∧
        (run (b + e) b L N).testBit x' = true ∧
        p < b ∧ (if x'.testBit p then 1 else 0 : F2) = form n u R
  | [], i, N, x, f, hV, _, hN, h => by
    simp only [Valid, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hV
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := hV
    exact ⟨x, by simp, hN, hp, h p hp⟩
  | (a, c) :: L, i, N, x, f, hV, hw, hN, h => by
    simp only [Valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.blt_eq,
      Nat.beq_eq] at hV
    obtain ⟨⟨ha, hc⟩, hV⟩ := hV
    set f₁ := a.foldl (fun f t => set f t ((f t).xor (2 ^ i))) f with hf₁
    have hin : i < n := lt_of_valid hV
    have hb : b ≤ b + e := Nat.le_add_right b e
    have hcard : #{j ∈ Ico i n | u j ≠ 0} =
        (if u i ≠ 0 then 1 else 0) + #{j ∈ Ico (i + 1) n | u j ≠ 0} := by
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hin, filter_insert]
      split_ifs with h0
      · rw [card_insert_of_notMem (by simp), add_comm]
      · rw [zero_add]
    have hN0 : N.beq 0 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
      rintro rfl
      simp at hN
    have hlt : ∀ y : ℕ, y / 2 ^ b < 2 ^ e → y < 2 ^ (b + e) := fun y hy => by
      rw [pow_add]
      exact Nat.lt_mul_of_div_lt hy (by positivity) |>.trans_eq (mul_comm _ _)
    -- the index after the coordinate `i`
    obtain ⟨y, hyw, hyN, hyf⟩ : ∃ y : ℕ, y / 2 ^ b = x / 2 ^ b + (if u i ≠ 0 then 1 else 0) ∧
        (N ||| (a.foldl (fun N t => flip (b + e) t N) N) <<< 2 ^ b).testBit y = true ∧
        Holds n b u f₁ y := by
      rcases F2.eq_zero_or_eq_one (u i) with hu | hu
      · refine ⟨x, by simp [hu], by simp [hN], fun t ht => ?_⟩
        rw [hf₁, form_foldl_set hin hu]
        exact h t ht
      · obtain ⟨x', hx', hq, hN', h'⟩ := foldl_flip hin hb hu a N x f ha (hlt x (by omega)) hN h
        refine ⟨2 ^ b + x', ?_, ?_, fun t ht => ?_⟩
        · rw [Nat.add_div_left _ (by positivity), hq, hu]
          simp
        · simp [Nat.testBit_shiftLeft, hN']
        · rw [Nat.testBit_two_pow_add_gt ht]
          exact h' t ht
    have hy : y < 2 ^ (b + e) := hlt y (by omega)
    obtain ⟨hzN, hzf⟩ := foldl_close (r := b + e) hb hy c _ f₁
      (fun t ht => by
        obtain ⟨htb, m, hm, hmt⟩ := hc t ht
        exact ⟨htb, hmt ▸ hH m hm⟩) hyN hyf
    obtain ⟨x', hx', hrun, hp, hR⟩ := testBit_run (e := e) hH L (i + 1) _ y _ hV (by omega) hzN hzf
    refine ⟨x', by omega, ?_, hp, hR⟩
    rw [run, hN0]
    exact hrun

/-- **Soundness of the check**: a vector which satisfies the rows `H` and has odd overlap with `R`
has more than `k` nonzero coordinates. -/
theorem lt_card_of_check {n b e k p R : ℕ} {H : List ℕ} {L : List Step}
    (hc : Check n b e k p R H L = true) {u : ℕ → F2} (hH : ∀ m ∈ H, form n u m = 0)
    (hR : form n u R = 1) : k < #{j ∈ range n | u j ≠ 0} := by
  simp only [Check, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨⟨hV, hke⟩, hN⟩ := hc
  by_contra hle
  rw [not_lt, range_eq_Ico] at hle
  obtain ⟨x, hx, hrun, hp, hxp⟩ := testBit_run (e := e) hH L 0 1 0 _ hV
    (by rw [Nat.zero_div, zero_add]; exact hle.trans_lt hke) (by simp)
    (fun t _ => by simp [form])
  have hb : 0 < 2 ^ b := by positivity
  rw [Nat.zero_div, zero_add] at hx
  have hlt : x < 2 ^ b * (k + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_of_div_lt (by omega) hb
  have hbit : ((run (b + e) b L 1) % 2 ^ ((k + 1) * 2 ^ b)).testBit x = true := by
    rw [Nat.testBit_mod_two_pow, hrun, mul_comm]
    simpa using hlt
  rw [← hN] at hbit
  change (_ &&& low p (b + e - p - 1)).testBit x = true at hbit
  rw [Nat.testBit_and, testBit_low, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbit
  rw [hbit.2.2, hR] at hxp
  exact absurd hxp (by decide)

/-- **Soundness of the check** for a vector on `Fin n`. -/
theorem lt_hammingNorm_of_check {n b e k p R : ℕ} {H : List ℕ} {L : List Step}
    (hc : Check n b e k p R H L = true) {u : Fin n → F2}
    (hH : ∀ m ∈ H, ∑ i : Fin n, (if m.testBit i then u i else 0) = 0)
    (hR : ∑ i : Fin n, (if R.testBit i then u i else 0) = 1) : k < hammingNorm u := by
  let v : ℕ → F2 := fun i => if h : i < n then u ⟨i, h⟩ else 0
  have hv : ∀ i : Fin n, v i = u i := fun i => by simp [v]
  have hform : ∀ m : ℕ, form n v m = ∑ i : Fin n, if m.testBit i then u i else 0 := fun m => by
    simp only [form, ← hv]
    exact (Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then v i else 0) n).symm
  have h := lt_card_of_check hc (u := v) (fun m hm => (hform m).trans (hH m hm))
    ((hform R).trans hR)
  have hnorm : hammingNorm u = #{j ∈ range n | v j ≠ 0} := by
    rw [hammingNorm, card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => if v i ≠ 0 then 1 else 0) n]
    simp only [hv]
  rwa [hnorm]

end Trellis
