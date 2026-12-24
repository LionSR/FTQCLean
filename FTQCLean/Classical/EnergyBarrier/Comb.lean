/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.Restrict
import FTQCLean.Classical.EnergyBarrier.TensorConjecture

/-!
# An LDPC counterexample to Zhao's conjecture

The comb code `Comb.checks ℓ m S` is the Ising model (repetition code with one weight-2 check per
edge) on the graph made of a path of `ℓ` vertices followed by an `(m+1) × (m+1)` grid
(`S = (m+1)²` vertices), the last vertex of the path joined to the first vertex of the grid.
Vertices are numbered `0, …, ℓ + S - 1`: the path, then the grid row by row. Every check has
weight at most 2 and every bit lies in at most 4 checks (`card_checks_le`, `card_filter_mem_le`).

* Its distance is `N = ℓ + S` (`distance_checks`): the graph is connected.
* Its energy barrier is at least `m + 1` (`le_barrier_checks`): restricted to the grid, a walk is
  a walk of the grid Ising model, whose barrier is at least `m + 1` by Zhao's Lemma 11.
* The initial segment of length `h` has energy at most `1`, plus `m + 1` if `ℓ < h < N`
  (`energy_seg_le`): one horizontal edge and at most `m + 1` vertical edges cross it.

The walk of the tensor square fills the first `ℓ` rows row by row, then the first `ℓ` columns
column by column, then the rest row by row. Every row and column stays an initial segment; at
most two rows and at most `S + 1` columns have length strictly between `ℓ` and `N`. Hence
(`barrier_tensor_le`)

  `Δ(A ⊗ A) ≤ 2N + (m + 1)(S + 3)`,

while Zhao's conjecture asserts `Δ(A ⊗ A) ≥ d E ≥ (m + 1) N`. With `ℓ = (m+1)³` this is
`Δ = O(N)` against `Ω(N^{4/3})`, and the conjecture fails for every `m ≥ 3`
(`barrier_tensor_lt`): the conjecture is false also for LDPC codes, by a polynomial factor.
-/

open Finset

namespace EnergyBarrier

namespace Comb

/-! ### Arithmetic -/

theorem mul_add_lt_of_lt {K u a x y : ℕ} (hx : x < K) (h : u < a) : K * u + x < K * a + y := by
  have : K * (u + 1) ≤ K * a := Nat.mul_le_mul_left _ h
  rw [mul_add, mul_one] at this
  omega

theorem eq_of_mul_add_eq {K u a x y : ℕ} (hx : x < K) (hy : y < K)
    (h : K * u + x = K * a + y) :
    u = a ∧ x = y := by
  rcases lt_trichotomy u a with h' | rfl | h'
  · have := mul_add_lt_of_lt (y := y) hx h'; omega
  · omega
  · have := mul_add_lt_of_lt (y := x) hy h'; omega

theorem le_of_mul_add_lt {K u a x y : ℕ} (hy : y < K) (h : K * u + x < K * a + y) :
    u ≤ a := by
  by_contra h'
  have := mul_add_lt_of_lt (y := x) hy (not_le.1 h')
  omega

/-! ### Initial segments -/

/-- The initial segment `{0, …, h - 1}` of `Fin N`. -/
def seg (N h : ℕ) : Finset (Fin N) := univ.filter fun x => (x : ℕ) < h

@[simp] theorem mem_seg {N h : ℕ} {x : Fin N} : x ∈ seg N h ↔ (x : ℕ) < h := by simp [seg]

/-- A downward closed set is an initial segment. -/
theorem eq_seg_of_downClosed {N : ℕ} {T : Finset (Fin N)}
    (h : ∀ x ∈ T, ∀ y : Fin N, y ≤ x → y ∈ T) : T = seg N T.card := by
  ext x
  rw [mem_seg]
  constructor
  · intro hx
    have hsub : Iic x ⊆ T := fun y hy => h x hx y (mem_Iic.1 hy)
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hx
    by_contra hn
    have hsub : T ⊆ Iio x := fun y hy => by
      rw [mem_Iio]
      by_contra hy'
      exact hn (h y hy x (not_lt.1 hy'))
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem card_seg_le {N h : ℕ} : (seg N h).card ≤ N := card_le_univ _ |>.trans (by simp)

theorem odd_card_pair_inter {N : ℕ} {a b : Fin N} (hab : a ≠ b) (T : Finset (Fin N)) :
    Odd (({a, b} : Finset (Fin N)) ∩ T).card ↔ ¬ (a ∈ T ↔ b ∈ T) := by
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
    simp [insert_inter_of_mem, insert_inter_of_notMem, ha, hb, hab]

/-! ### The code -/

variable {ℓ m S : ℕ}

/-- The checks of the comb code on `Fin (ℓ + S)`: `(v, false)` is the edge `{v, v + 1}` of the
path or of a row of the grid, `(v, true)` the edge `{v, v + m + 1}` of a column of the grid;
indices that are not edges give the empty check. -/
def checks (ℓ m S : ℕ) : Fin (ℓ + S) × Bool → Finset (Fin (ℓ + S))
  | (v, false) =>
    if h : (v : ℕ) + 1 < ℓ + S ∧ ((v : ℕ) < ℓ ∨ ((v : ℕ) - ℓ) % (m + 1) ≠ m) then
      {v, ⟨v + 1, h.1⟩} else ∅
  | (v, true) =>
    if h : ℓ ≤ (v : ℕ) ∧ (v : ℕ) + (m + 1) < ℓ + S then {v, ⟨v + (m + 1), h.2⟩} else ∅

/-- Every check has weight at most 2. -/
theorem card_checks_le (c : Fin (ℓ + S) × Bool) : (checks ℓ m S c).card ≤ 2 := by
  obtain ⟨v, _ | _⟩ := c <;> simp only [checks] <;> split_ifs <;>
    simp [card_insert_le _ _ |>.trans]

/-- Every bit lies in at most 4 checks. -/
theorem card_filter_mem_le (v : Fin (ℓ + S)) :
    (univ.filter fun c => v ∈ checks ℓ m S c).card ≤ 4 := by
  let T : Finset (ℕ × Bool) :=
    {((v : ℕ), false), ((v : ℕ), true), ((v : ℕ) - 1, false), ((v : ℕ) - (m + 1), true)}
  have hT : T.card ≤ 4 := card_le_four
  refine (card_le_card_of_injOn (fun c => ((c.1 : ℕ), c.2)) (fun c hc => ?_) ?_).trans hT
  · obtain ⟨u, b⟩ := c
    have hc' : v ∈ checks ℓ m S (u, b) := by simpa using hc
    simp only [T, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.ext_iff]
    cases b <;> simp only [checks] at hc' <;> split_ifs at hc' <;>
      simp only [mem_insert, mem_singleton, Fin.ext_iff, notMem_empty] at hc' <;> simp <;> omega
  · rintro ⟨u, b⟩ _ ⟨u', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2

theorem isCodeword_univ : IsCodeword (checks ℓ m S) univ := by
  rintro ⟨v, _ | _⟩ <;> simp only [checks] <;> split_ifs <;>
    simp [Fin.ext_iff]

theorem even_pair_iff {N : ℕ} {a b : Fin N} (hab : (a : ℕ) ≠ b) {T : Finset (Fin N)}
    (h : Even (({a, b} : Finset (Fin N)) ∩ T).card) : (a ∈ T ↔ b ∈ T) := by
  have hab' : a ≠ b := fun h' => hab (congrArg _ h')
  by_contra hn
  rw [← odd_card_pair_inter hab' T] at hn
  exact Nat.not_even_iff_odd.2 hn h

/-- The graph is connected: a nonzero codeword is the set of all bits. -/
theorem eq_univ_of_isCodeword {T : Finset (Fin (ℓ + S))} (hT : T ≠ ∅)
    (hc : IsCodeword (checks ℓ m S) T) : T = univ := by
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hT
  have hN : 0 < ℓ + S := by have := x.isLt; omega
  let z : Fin (ℓ + S) := ⟨0, hN⟩
  have key : ∀ k, ∀ v : Fin (ℓ + S), (v : ℕ) = k → (v ∈ T ↔ z ∈ T) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact iff_of_eq (congrArg (· ∈ T) (Fin.ext hv))
      -- the neighbour `u` of `v` with a smaller index
      have step : ∀ (u : Fin (ℓ + S)) (b : Bool), (u : ℕ) < k →
          checks ℓ m S (u, b) = {u, v} → (v ∈ T ↔ z ∈ T) := by
        intro u b hu hcheck
        have := hc (u, b)
        rw [hcheck] at this
        rw [← even_pair_iff (by omega) this]
        exact ih _ hu u rfl
      by_cases hl : k ≤ ℓ
      · refine step ⟨k - 1, by omega⟩ false (show k - 1 < k by omega) ?_
        simp only [checks]
        rw [dite_eq_left_of_eq_true (eq_true (show k - 1 + 1 < ℓ + S ∧ (k - 1 < ℓ ∨ _) from
          ⟨by omega, Or.inl (by omega)⟩))]
        congr 2
        exact Fin.ext (show k - 1 + 1 = (v : ℕ) by omega)
      · by_cases hmod : (k - ℓ) % (m + 1) = 0
        · have hdvd : m + 1 ∣ k - ℓ := Nat.dvd_of_mod_eq_zero hmod
          have hge : m + 1 ≤ k - ℓ := Nat.le_of_dvd (by omega) hdvd
          refine step ⟨k - (m + 1), by omega⟩ true (show k - (m + 1) < k by omega) ?_
          simp only [checks]
          rw [dite_eq_left_of_eq_true (eq_true (show ℓ ≤ k - (m + 1) ∧ k - (m + 1) + (m + 1) < ℓ + S
            from ⟨by omega, by omega⟩))]
          congr 2
          exact Fin.ext (show k - (m + 1) + (m + 1) = (v : ℕ) by omega)
        · have hne : (k - 1 - ℓ) % (m + 1) ≠ m := by
            intro h
            apply hmod
            have h1 : k - ℓ = (k - 1 - ℓ) + 1 := by omega
            rw [h1, Nat.add_mod, h]
            simp
          refine step ⟨k - 1, by omega⟩ false (show k - 1 < k by omega) ?_
          simp only [checks]
          rw [dite_eq_left_of_eq_true (eq_true (show k - 1 + 1 < ℓ + S ∧
            (k - 1 < ℓ ∨ (k - 1 - ℓ) % (m + 1) ≠ m) from ⟨by omega, Or.inr hne⟩))]
          congr 2
          exact Fin.ext (show k - 1 + 1 = (v : ℕ) by omega)
  have hz : z ∈ T := (key _ x rfl).1 hx
  ext v
  simp only [mem_univ, iff_true]
  exact (key _ v rfl).2 hz

theorem hasCodeword (hN : 0 < ℓ + S) : HasCodeword (checks ℓ m S) :=
  ⟨univ, (univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩).ne_empty, isCodeword_univ⟩

/-- The distance of the comb code is its length. -/
theorem distance_checks (hN : 0 < ℓ + S) : distance (checks ℓ m S) = ℓ + S := by
  refine le_antisymm ?_ ?_
  · simpa using distance_le_card (univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩).ne_empty
      (isCodeword_univ (ℓ := ℓ) (m := m) (S := S))
  · refine le_distance (hasCodeword hN) fun T hT hc => ?_
    rw [eq_univ_of_isCodeword hT hc]
    simp

/-- The initial segment of length `h` meets at most one horizontal edge, and at most `m + 1`
vertical edges, which occur only for `ℓ < h < N`. -/
theorem energy_seg_le (h : ℕ) : energy (checks ℓ m S) (seg (ℓ + S) h) ≤
    (if 0 < h ∧ h < ℓ + S then 1 else 0) + (if ℓ < h ∧ h < ℓ + S then m + 1 else 0) := by
  unfold energy
  let A : Finset (Fin (ℓ + S)) := univ.filter fun v => (v : ℕ) + 1 = h ∧ 0 < h ∧ h < ℓ + S
  let B : Finset (Fin (ℓ + S)) := univ.filter fun v =>
    (v : ℕ) < h ∧ h ≤ (v : ℕ) + (m + 1) ∧ ℓ < h ∧ h < ℓ + S
  let eF : Fin (ℓ + S) ↪ Fin (ℓ + S) × Bool := ⟨fun v => (v, false), fun a b h => by simpa using h⟩
  let eT : Fin (ℓ + S) ↪ Fin (ℓ + S) × Bool := ⟨fun v => (v, true), fun a b h => by simpa using h⟩
  have hsub : (univ.filter fun c => Odd (checks ℓ m S c ∩ seg (ℓ + S) h).card) ⊆
      A.map eF ∪ B.map eT := by
    rintro ⟨v, b⟩ hc
    simp only [mem_filter, mem_univ, true_and] at hc
    cases b
    · simp only [checks] at hc
      split_ifs at hc with hcond
      · rw [odd_card_pair_inter (by simp [Fin.ext_iff])] at hc
        simp only [mem_seg] at hc
        apply mem_union_left
        simp only [mem_map, A, mem_filter, mem_univ, true_and]
        exact ⟨v, by omega, rfl⟩
      · simp at hc
    · simp only [checks] at hc
      split_ifs at hc with hcond
      · rw [odd_card_pair_inter (by simp [Fin.ext_iff])] at hc
        simp only [mem_seg] at hc
        apply mem_union_right
        simp only [mem_map, B, mem_filter, mem_univ, true_and]
        exact ⟨v, by omega, rfl⟩
      · simp at hc
  have hA : A.card ≤ if 0 < h ∧ h < ℓ + S then 1 else 0 := by
    split_ifs with hh
    · refine card_le_one.2 fun a ha b hb => ?_
      simp only [A, mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ hv => hh ⟨hv.2.1, hv.2.2⟩)).le
  have hB : B.card ≤ if ℓ < h ∧ h < ℓ + S then m + 1 else 0 := by
    split_ifs with hh
    · have := card_le_card_of_injOn (fun v : Fin (ℓ + S) => (v : ℕ)) (t := Ico (h - (m + 1)) h)
        (fun v hv => by
          have hv' : v ∈ B := hv
          simp only [B, mem_filter, mem_univ, true_and] at hv'
          rw [mem_coe, mem_Ico]
          dsimp only
          omega)
        (fun a _ b _ hab => Fin.ext hab)
      rw [Nat.card_Ico] at this
      omega
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ hv => hh ⟨hv.2.2.1, hv.2.2.2⟩)).le
  calc _ ≤ (A.map eF ∪ B.map eT).card := card_le_card hsub
    _ ≤ A.card + B.card := (card_union_le _ _).trans (by simp)
    _ ≤ _ := add_le_add hA hB

/-! ### The grid inside the comb -/

variable (ℓ) in
/-- The grid vertex `(r, c)` is the vertex `ℓ + (m + 1) r + c` of the comb. -/
def gridEmb (hS : S = (m + 1) * (m + 1)) : Fin (m + 1) × Fin (m + 1) ↪ Fin (ℓ + S) where
  toFun x := ⟨ℓ + ((m + 1) * x.1 + x.2), by
    have := mul_add_lt_of_lt (y := 0) x.2.isLt x.1.isLt
    omega⟩
  inj' x y h := by
    simp only [Fin.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := eq_of_mul_add_eq x.2.isLt y.2.isLt h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

@[simp] theorem gridEmb_val (hS : S = (m + 1) * (m + 1)) (x : Fin (m + 1) × Fin (m + 1)) :
    (gridEmb ℓ hS x : ℕ) = ℓ + ((m + 1) * x.1 + x.2) := rfl

variable (ℓ) in
/-- The checks of the grid Ising model among the checks of the comb. -/
def checkEmb (hS : S = (m + 1) * (m + 1)) :
    (Fin m × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin m) ↪ Fin (ℓ + S) × Bool where
  toFun
    | .inl (i, c) => (gridEmb ℓ hS (i.castSucc, c), true)
    | .inr (r, i) => (gridEmb ℓ hS (r, i.castSucc), false)
  inj' := by
    rintro (⟨i, c⟩ | ⟨r, i⟩) (⟨i', c'⟩ | ⟨r', i'⟩) h <;> simp only [Prod.mk.injEq] at h
    · have := (gridEmb ℓ hS).injective h.1
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at this
      rw [this.1, this.2]
    · simp at h
    · simp at h
    · have := (gridEmb ℓ hS).injective h.1
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at this
      rw [this.1, this.2]

theorem checks_checkEmb (hS : S = (m + 1) * (m + 1))
    (k : (Fin m × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin m)) :
    checks ℓ m S (checkEmb ℓ hS k) =
      (tensor (ParityChain.chain m) (ParityChain.chain m) k).map (gridEmb ℓ hS) := by
  rcases k with ⟨i, c⟩ | ⟨r, i⟩
  · have hlt := mul_add_lt_of_lt (y := 0) c.isLt (show (i : ℕ) + 1 < m + 1 by omega)
    have hmul : (m + 1) * ((i : ℕ) + 1) = (m + 1) * i + (m + 1) := by ring
    change checks ℓ m S (gridEmb ℓ hS (i.castSucc, c), true) = _
    simp only [checks]
    split_ifs with hc
    swap
    · exfalso
      apply hc
      simp only [gridEmb_val, Fin.val_castSucc]
      exact ⟨by omega, by omega⟩
    ext x
    simp only [tensor, ParityChain.chain, ParityChain.pair, mem_insert, mem_singleton,
      mem_map, mem_product, Fin.ext_iff, gridEmb_val, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro (h | h)
      · exact ⟨(i.castSucc, c), ⟨Or.inl rfl, rfl⟩, by simp [h]⟩
      · exact ⟨(i.succ, c), ⟨Or.inr rfl, rfl⟩, by simp [h]; omega⟩
    · rintro ⟨⟨a, b⟩, ⟨ha | ha, hb⟩, hx⟩ <;> simp only at ha hb hx <;> rw [ha, hb] at hx <;> omega
  · have hlt := mul_add_lt_of_lt (y := 0) (show (i : ℕ) + 1 < m + 1 by omega) r.isLt
    have hmod : ((m + 1) * (r : ℕ) + i) % (m + 1) ≠ m := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    change checks ℓ m S (gridEmb ℓ hS (r, i.castSucc), false) = _
    simp only [checks]
    split_ifs with hc
    swap
    · exfalso
      apply hc
      simp only [gridEmb_val, Fin.val_castSucc, add_tsub_cancel_left]
      exact ⟨by omega, Or.inr hmod⟩
    ext x
    simp only [tensor, ParityChain.chain, ParityChain.pair, mem_insert, mem_singleton,
      mem_map, mem_product, Fin.ext_iff, gridEmb_val, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro (h | h)
      · exact ⟨(r, i.castSucc), ⟨rfl, Or.inl rfl⟩, by simp [h]⟩
      · exact ⟨(r, i.succ), ⟨rfl, Or.inr rfl⟩, by simp [h]; omega⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb | hb⟩, hx⟩ <;> simp only at ha hb hx <;> rw [ha, hb] at hx <;> omega

/-- The energy barrier of the comb code is at least `m + 1`. -/
theorem le_barrier_checks (hS : S = (m + 1) * (m + 1)) (hm : 1 ≤ m) :
    m + 1 ≤ barrier (checks ℓ m S) := by
  have hN : 0 < ℓ + S := by rw [hS]; positivity
  refine (ParityChain.le_barrier_grid hm).trans
    (barrier_le_barrier_of_restrict (checks_checkEmb hS) (fun T hT hc => ?_) (hasCodeword hN))
  rw [eq_univ_of_isCodeword hT hc, ne_empty_iff_nonempty]
  exact ⟨(0, 0), by simp⟩

end Comb

end EnergyBarrier
