/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode.OctagonFamily

/-!
# One logical qubit and distance `2 k + 1`

We prove that `OctagonCode.code k` has one logical qubit (`OctagonCode.numLogical_code`) and
distance at least `2 k + 1` (`OctagonCode.distGE_code`), for every `k ≥ 1`.

**Distance.** Let `c` meet every face evenly and let `S` be its part on the base. If `|S|` is even,
`c` is a sum of faces. Let `|S|` be odd. For an interval `[α, β]` of the base with end points of
different parity, consider the octagons `(a, b)` of the colour of `β` with `a - b > α` and
`a + b ≤ β`. Their sum meets `c` evenly, meets the base in `[α, β]`, and is constant on every square
outside the *cut* of the squares with `x + y = β` and `x - y > α`, or `x - y = α` and `x + y < β`.
So if `|S ∩ [α, β]|` is odd, `c` is nonzero on a square of the cut, and then on two of its qubits.
Separated intervals have disjoint cuts, and by `OctagonCode.exists_intervals` there are
`(2 k + 1 - |S|) / 2` of them. The weight of `c` is at least `|S| + (2 k + 1 - |S|)`.

## Main statements

* `OctagonCode.exists_hit`: an interval of odd content has a square of its cut on which `c` is
  nonzero.
* `OctagonCode.le_hammingNorm`: the weight of an odd logical operator.
* `OctagonCode.numLogical_code`, `OctagonCode.distGE_code`.
-/

open Finset Matrix

namespace OctagonCode

variable {k : ℕ}

/-- The values of a vector on the base, extended by zero. -/
def base (c : Qubit k → F2) (i : ℕ) : F2 := if h : i < 2 * k + 1 then c (.inl ⟨i, h⟩) else 0

/-- The cut of an interval. -/
def InCut (a : ℤ × ℤ) (p : ℕ × ℕ) : Prop :=
  ((p.1 : ℤ) + p.2 = a.2 ∧ a.1 < (p.1 : ℤ) - p.2) ∨
    ((p.1 : ℤ) - p.2 = a.1 ∧ (p.1 : ℤ) + p.2 < a.2)

/-- Separated intervals have disjoint cuts. -/
theorem not_inCut_of_sep {a b : ℤ × ℤ} (h : Sep a b) {p : ℕ × ℕ} (ha : InCut a p) :
    ¬ InCut b p := by
  rintro hb
  rcases h with h | h | h | h <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- The vector is nonzero on the square. -/
def Hit (c : Qubit k → F2) (p : Sq k) : Prop := ∃ m n, c (.inr (p, m, n)) ≠ 0

/-- The octagons enclosed by the cut of the interval `[α, β]`. -/
def region (k : ℕ) (a : ℤ × ℤ) : Finset (ℕ × ℕ) :=
  (range (2 * k + 1) ×ˢ range k).filter fun v => (v.2 < v.1 ∧ v.1 + v.2 ≤ 2 * k) ∧
    ((v.1 : ℤ) + v.2) % 2 = a.2 % 2 ∧ a.1 < (v.1 : ℤ) - v.2 ∧ (v.1 : ℤ) + v.2 ≤ a.2

theorem mem_region {a : ℤ × ℤ} {v : ℕ × ℕ} : v ∈ region k a ↔ (v.2 < v.1 ∧ v.1 + v.2 ≤ 2 * k) ∧
    ((v.1 : ℤ) + v.2) % 2 = a.2 % 2 ∧ a.1 < (v.1 : ℤ) - v.2 ∧ (v.1 : ℤ) + v.2 ≤ a.2 := by
  simp only [region, mem_filter, mem_product, mem_range]
  omega

theorem sum_eqv (R : Finset (ℕ × ℕ)) (w : ℕ × ℕ) :
    ∑ v ∈ R, eqv v w = if w ∈ R then 1 else 0 := by
  simp [eqv]

/-- A sum over the points of an interval. -/
theorem sum_interval (s : ℕ → F2) (M A B : ℕ) (hAB : A ≤ B) (hs : ∀ i, M ≤ i → s i = 0) :
    ∑ i ∈ range M, (if A ≤ i ∧ i < B then s i else 0) = pre s B + pre s A := by
  have h1 : pre s B = pre s A + ∑ i ∈ Ico A B, s i := (sum_range_add_sum_Ico s hAB).symm
  rw [h1, ← sum_filter]
  have h2 : ∑ i ∈ (range M).filter (fun i => A ≤ i ∧ i < B), s i = ∑ i ∈ Ico A B, s i := by
    refine sum_subset (fun i hi => mem_Ico.2 (mem_filter.1 hi).2) fun i hi hi' => hs i ?_
    by_contra h
    exact hi' (mem_filter.2 ⟨mem_range.2 (not_le.1 h), mem_Ico.1 hi⟩)
  rw [h2]
  linear_combination -F2.add_self (pre s A)

theorem base_eq_zero (c : Qubit k → F2) {i : ℕ} (h : 2 * k < i) : base c i = 0 :=
  dite_eq_right_iff.2 fun h' => absurd h' (by omega)

theorem base_coe (c : Qubit k → F2) (i : Fin (2 * k + 1)) : base c i = c (.inl i) := by
  rw [base, dite_eq_left i.isLt]

/-- `c` meets every face evenly. -/
def Even' (c : Qubit k → F2) : Prop :=
  (∀ p : Sq k, sqRow p ⬝ᵥ c = 0) ∧ ∀ v : Oct k, octRow v.val ⬝ᵥ c = 0

/-- **An interval of odd content has a square of its cut on which `c` is nonzero.** -/
theorem exists_hit {c : Qubit k → F2} (hc : Even' c) {a : ℤ × ℤ} (ha : Good (base c) k a) :
    ∃ p : Sq k, InCut a p.val ∧ Hit c p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlt, hpre, hpar⟩ := ha
  set R := region k a with hR
  let ch : ℕ × ℕ → F2 := fun w => if w ∈ R then 1 else 0
  have h0 : ∑ v ∈ R, (octRow v : Qubit k → F2) ⬝ᵥ c = 0 :=
    sum_eq_zero fun v hv => hc.2 ⟨v, mem_oct.2 (mem_region.1 hv).1⟩
  rw [← sum_dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
  -- the squares do not contribute
  have h1 : ∀ p : Sq k, ∑ mn : Bool × Bool, (∑ v ∈ R, (octRow v : Qubit k → F2)) (.inr (p, mn)) *
      c (.inr (p, mn)) = 0 := by
    intro p
    have hval : ∀ mn : Bool × Bool, (∑ v ∈ R, (octRow v : Qubit k → F2)) (.inr (p, mn)) =
        ch (diag p.val mn.1) + ch (anti p.val mn.2) := by
      rintro ⟨m, n⟩
      rw [Finset.sum_apply]
      simp only [octRow, sum_add_distrib, sum_eqv, ch]
    by_cases hp : InCut a p.val
    · refine sum_eq_zero fun mn _ => ?_
      have : c (.inr (p, mn)) = 0 := by
        by_contra h
        exact hcon p hp ⟨mn.1, mn.2, h⟩
      rw [this, mul_zero]
    · obtain ⟨⟨x, y⟩, hxy⟩ := p
      have hin := mem_sq.1 hxy
      dsimp only at hin
      have hd : ch (diag (x, y) true) = ch (diag (x, y) false) := by
        have : diag (x, y) true ∈ R ↔ diag (x, y) false ∈ R := by
          rw [hR, mem_region, mem_region]
          simp only [InCut] at hp
          simp only [diag, ↓reduceIte, Bool.false_eq_true]
          push_cast
          rcases hpar with ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ | ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ <;> omega
        simp only [ch, this]
      have hn : ch (anti (x, y) true) = ch (anti (x, y) false) := by
        have : anti (x, y) true ∈ R ↔ anti (x, y) false ∈ R := by
          rw [hR, mem_region, mem_region]
          simp only [InCut] at hp
          simp only [anti, ↓reduceIte, Bool.false_eq_true]
          push_cast
          rcases hpar with ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ | ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ <;> omega
        simp only [ch, this]
      have hs := hc.1 ⟨(x, y), hxy⟩
      rw [sqRow_dot] at hs
      simp only [hval, Fintype.sum_prod_type, Fintype.sum_bool, hd, hn] at hs ⊢
      linear_combination (ch (diag (x, y) false) + ch (anti (x, y) false)) * hs
  rw [sum_eq_zero fun p _ => h1 p, add_zero] at h0
  -- the base contributes the content of the interval
  have h2 : ∀ i : Fin (2 * k + 1), (∑ v ∈ R, (octRow v : Qubit k → F2)) (.inl i) * c (.inl i) =
      if a.1.toNat ≤ (i : ℕ) ∧ (i : ℕ) < (a.2 + 1).toNat then base c i else 0 := by
    intro i
    have hval : (∑ v ∈ R, (octRow v : Qubit k → F2)) (.inl i) = ch (i, 0) + ch (i + 1, 0) := by
      rw [Finset.sum_apply]
      simp only [octRow, sum_add_distrib, sum_eqv, ch]
    have hi := i.isLt
    have hch : ch ((i : ℕ), 0) + ch ((i : ℕ) + 1, 0) =
        if a.1.toNat ≤ (i : ℕ) ∧ (i : ℕ) < (a.2 + 1).toNat then 1 else 0 := by
      simp only [ch, hR, mem_region]
      push_cast
      rcases hpar with ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ | ⟨⟨u, hu⟩, ⟨w, hw⟩, h2, h3⟩ <;>
        split_ifs <;> first | rfl | (exfalso; omega)
    rw [hval, hch, base_coe]
    split_ifs <;> simp
  simp only [h2] at h0
  rw [Fin.sum_univ_eq_sum_range (fun i => if a.1.toNat ≤ i ∧ i < (a.2 + 1).toNat then
    base c i else 0), sum_interval _ _ _ _ (by omega) (fun i hi => base_eq_zero c (by omega)),
    hpre] at h0
  have : (1 : F2) = 0 := by linear_combination h0 - F2.add_self (pre (base c) a.1.toNat)
  exact one_ne_zero this

/-- Separated intervals of odd content hit different squares. -/
theorem exists_squares {c : Qubit k → F2} (hc : Even' c) : ∀ F : List (ℤ × ℤ),
    (∀ a ∈ F, Good (base c) k a) → F.Pairwise Sep → ∃ H : Finset (Sq k), H.card = F.length ∧
      ∀ p ∈ H, Hit c p ∧ ∃ a ∈ F, InCut a p.val := by
  intro F
  induction F with
  | nil => exact fun _ _ => ⟨∅, rfl, by simp⟩
  | cons a F ih =>
    intro hg hs
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.1 hs
    obtain ⟨H, hH, hhit⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb)) hs2
    obtain ⟨p, hp, hpc⟩ := exists_hit hc (hg a List.mem_cons_self)
    have hpH : p ∉ H := fun h => by
      obtain ⟨-, b, hb, hbp⟩ := hhit p h
      exact not_inCut_of_sep (hs1 b hb) hp hbp
    refine ⟨insert p H, by rw [card_insert_of_notMem hpH, hH, List.length_cons], fun q hq => ?_⟩
    rcases mem_insert.1 hq with rfl | hq
    · exact ⟨hpc, a, List.mem_cons_self, hp⟩
    · obtain ⟨h1, b, hb, h2⟩ := hhit q hq
      exact ⟨h1, b, List.mem_cons_of_mem _ hb, h2⟩

/-- Four values with sum zero that do not all vanish have two nonzero ones. -/
theorem two_le_of_sum (f : Bool → Bool → F2) (h : ∑ m, ∑ n, f m n = 0) {m n : Bool}
    (hmn : f m n ≠ 0) : 2 ≤ ∑ q : Bool × Bool, if f q.1 q.2 ≠ 0 then 1 else 0 := by
  by_contra hcon
  have hle : (univ.filter fun q : Bool × Bool => f q.1 q.2 ≠ 0).card ≤ 1 := by
    rw [card_filter]
    omega
  have hzero : ∀ q : Bool × Bool, q ≠ (m, n) → f q.1 q.2 = 0 := fun q hq => by
    by_contra hne
    exact hq (card_le_one.1 hle q (by simpa using hne) (m, n) (by simpa using hmn))
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (m, n) hzero] at h
  exact hmn h

/-- **The weight of an odd logical operator is at least `2 k + 1`.** -/
theorem le_hammingNorm {c : Qubit k → F2} (hc : Even' c) (hodd : ∑ i, c (.inl i) = 1) :
    2 * k + 1 ≤ hammingNorm c := by
  have hpre : pre (base c) (2 * k + 1) = 1 := by
    rw [pre, ← Fin.sum_univ_eq_sum_range, ← hodd]
    exact sum_congr rfl fun i _ => base_coe c i
  obtain ⟨F, hg, hs, hlen⟩ := exists_intervals (base c) k (fun i hi => base_eq_zero c hi) hpre
  obtain ⟨H, hH, hhit⟩ := exists_squares hc F hg hs
  have hnorm : hammingNorm c = (∑ i : Fin (2 * k + 1), if c (.inl i) ≠ 0 then 1 else 0) +
      ∑ p : Sq k, ∑ mn : Bool × Bool, if c (.inr (p, mn)) ≠ 0 then 1 else 0 := by
    rw [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hbase : (∑ i : Fin (2 * k + 1), if c (.inl i) ≠ 0 then 1 else 0) =
      ((range (2 * k + 1)).filter fun i => base c i = 1).card := by
    rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if base c i = 1 then 1 else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [base_coe]
    rcases F2.eq_zero_or_eq_one (c (.inl i)) with h | h <;> simp [h]
  have hsq : 2 * H.card ≤
      ∑ p : Sq k, ∑ mn : Bool × Bool, if c (.inr (p, mn)) ≠ 0 then 1 else 0 := by
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ H))
    rw [mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨⟨m, n, hmn⟩, -⟩ := hhit p hp
    have h4 := hc.1 p
    rw [sqRow_dot] at h4
    exact two_le_of_sum (fun m n => c (.inr (p, m, n))) h4 hmn
  rw [hnorm, hbase]
  omega

/-! ### One logical qubit -/

theorem mem_dual_code {c : Qubit k → F2} : c ∈ (code k).C_Z.dual ↔ Even' c := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  constructor
  · exact fun h => ⟨fun p => congrFun h (.inl p), fun v => congrFun h (.inr v)⟩
  · rintro ⟨h1, h2⟩
    funext f
    rcases f with p | v
    · exact h1 p
    · exact h2 v

/-- A sum over the octagons with a given centre. -/
theorem sum_oct (g : Oct k → F2) (w : ℕ × ℕ) : ∑ v : Oct k, g v * eqv v.val w =
    if h : w.2 < w.1 ∧ w.1 + w.2 ≤ 2 * k then g ⟨w, mem_oct.2 h⟩ else 0 := by
  split_ifs with h
  · rw [sum_eq_single (⟨w, mem_oct.2 h⟩ : Oct k)]
    · simp [eqv]
    · intro v _ hv
      have : v.val ≠ w := fun h' => hv (Subtype.ext h')
      simp [eqv, this]
    · simp
  · refine sum_eq_zero fun v _ => ?_
    have : v.val ≠ w := fun h' => h (h' ▸ mem_oct.1 v.property)
    simp [eqv, this]

/-- **The faces are independent.** -/
theorem linearIndependent_check : LinearIndependent F2 (check k).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let G : ℕ × ℕ → F2 := fun w =>
    if h : w.2 < w.1 ∧ w.1 + w.2 ≤ 2 * k then g (.inr ⟨w, mem_oct.2 h⟩) else 0
  have hbase : ∀ i : Fin (2 * k + 1), G (i, 0) + G (i + 1, 0) = 0 := by
    intro i
    have h := congrFun hg (.inl i)
    rw [Finset.sum_apply, Fintype.sum_sum_type] at h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.row, check, Matrix.of_apply, sqRow, mul_zero,
      sum_const_zero, zero_add, octRow, mul_add, sum_add_distrib, Pi.zero_apply,
      sum_oct (fun v => g (.inr v))] at h
    exact h
  have hsq : ∀ (p : Sq k) (m n : Bool),
      g (.inl p) + (G (diag p.val m) + G (anti p.val n)) = 0 := by
    intro p m n
    have h := congrFun hg (.inr (p, m, n))
    rw [Finset.sum_apply, Fintype.sum_sum_type] at h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.row, check, Matrix.of_apply, sqRow, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, octRow, mul_add, sum_add_distrib,
      Pi.zero_apply, sum_oct (fun v => g (.inr v))] at h
    exact h
  have hG0 : ∀ a, G (a, 0) = 0 := by
    intro a
    induction a with
    | zero => exact dite_eq_right_iff.2 fun h => absurd h.1 (lt_irrefl 0)
    | succ a ih =>
      by_cases ha : a < 2 * k + 1
      · have := hbase ⟨a, ha⟩
        rwa [ih, zero_add] at this
      · exact dite_eq_right_iff.2 fun h => absurd h.2 (by dsimp only; omega)
  have hG : ∀ b a, G (a, b) = 0 := by
    intro b
    induction b with
    | zero => exact hG0
    | succ b ih =>
      intro a
      by_cases h : b + 1 < a ∧ a + (b + 1) ≤ 2 * k
      · have hp : (a - 1, b) ∈ ((range (2 * k) ×ˢ range k).filter fun p =>
            p.2 < p.1 ∧ p.1 + p.2 < 2 * k) := mem_sq.2 (by dsimp only; omega)
        have h1 := hsq ⟨_, hp⟩ true true
        have h2 := hsq ⟨_, hp⟩ false true
        have h3 : diag (a - 1, b) true = (a, b + 1) := by
          simp only [diag, ↓reduceIte, Prod.mk.injEq, and_true]
          omega
        have h4 : diag (a - 1, b) false = (a - 1, b) := rfl
        dsimp only at h1 h2
        rw [h3] at h1
        rw [h4, ih] at h2
        linear_combination h1 - h2
      · exact dite_eq_right_iff.2 fun h' => absurd h' h
  intro f
  rcases f with p | v
  · have h := hsq p true true
    rwa [show G (diag p.val true) = 0 from hG _ _, show G (anti p.val true) = 0 from hG _ _,
      add_zero, add_zero] at h
  · have h := hG v.val.2 v.val.1
    have hv := mem_oct.1 v.property
    simp only [G] at h
    rwa [dite_eq_left hv] at h

theorem card_oct : Fintype.card (Oct k) = Fintype.card (Sq k) + k := by
  rw [Fintype.card_coe, Fintype.card_coe]
  have h : (range (2 * k + 1) ×ˢ range k).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 ≤ 2 * k) =
      (range (2 * k) ×ˢ range k).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 < 2 * k) ∪
        (range k).image fun b => (2 * k - b, b) := by
    ext ⟨a, b⟩
    simp only [mem_union, mem_image, mem_range, Prod.mk.injEq, mem_sq, mem_oct]
    constructor
    · intro h
      by_cases h' : a + b < 2 * k
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨b, by omega, by omega, rfl⟩
    · rintro (h | ⟨b', h1, h2, rfl⟩) <;> omega
  rw [h, card_union_of_disjoint, card_image_of_injective _ fun b b' h => (Prod.mk.inj h).2,
    card_range]
  rw [disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨b', -, h3⟩ := mem_image.1 h2
  have h1' := (mem_sq.1 h1).2
  simp only [Prod.mk.injEq] at h3 h1'
  omega

theorem finrank_code : Module.finrank F2 (code k).C_X = Fintype.card (Face k) :=
  finrank_span_eq_card linearIndependent_check

/-- **The code has one logical qubit.** -/
theorem numLogical_code : (code k).toStabCode.numLogical = 1 := by
  have h := (code k).numLogical_toStabCode_add
  have h1 : Module.finrank F2 (code k).C_Z = Fintype.card (Face k) := finrank_code
  rw [finrank_code, h1, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, card_oct] at h
  omega

theorem odd_card : Odd (Fintype.card (Qubit k)) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact ⟨k + Fintype.card (Sq k) * 2, by ring⟩

/-- The parity of a vector on the base. -/
def basePar (c : Qubit k → F2) : F2 := ∑ i, c (.inl i)

theorem basePar_code {c : Qubit k → F2} (hc : c ∈ (code k).C_X) : basePar c = 0 := by
  change c ∈ Submodule.span F2 (Set.range (check k).row) at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rcases f with p | ⟨⟨a, b⟩, hv⟩
    · exact sum_eq_zero fun _ _ => rfl
    · have hv' := mem_oct.1 hv
      dsimp only at hv'
      change ∑ i : Fin (2 * k + 1), (eqv (a, b) (i, 0) + eqv (a, b) (i + 1, 0)) = 0
      rw [Fin.sum_univ_eq_sum_range (fun i => eqv (a, b) (i, 0) + eqv (a, b) (i + 1, 0)),
        sum_add_distrib]
      by_cases hb : b = 0
      · subst hb
        rw [sum_eq_single a, sum_eq_single (a - 1)]
        · have : a - 1 + 1 = a := by omega
          rw [this]
          exact F2.add_self _
        · intro i _ hi
          have : ¬ a = i + 1 := by omega
          simp [eqv, this]
        · intro h
          exact absurd (mem_range.2 (by omega)) h
        · intro i _ hi
          simp [eqv, Ne.symm hi]
        · intro h
          exact absurd (mem_range.2 (by omega)) h
      · simp [eqv, hb]
  | zero => exact sum_eq_zero fun _ _ => rfl
  | add x y _ _ hx hy =>
    have : basePar (x + y) = basePar x + basePar y := sum_add_distrib
    rw [this, hx, hy, add_zero]
  | smul a x _ hx =>
    have : basePar (a • x) = a * basePar x := (mul_sum _ _ _).symm
    rw [this, hx, mul_zero]

theorem basePar_one : basePar (1 : Qubit k → F2) = 1 := by
  simp only [basePar, Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linear_combination F2.add_self (k : F2)

theorem one_notMem : (1 : Qubit k → F2) ∉ (code k).C_X := fun h =>
  one_ne_zero (basePar_one.symm.trans (basePar_code h))

theorem one_mem_dual : (1 : Qubit k → F2) ∈ (code k).C_Z.dual := by
  refine mem_dual_code.2 ⟨fun p => ?_, fun ⟨⟨a, b⟩, hv⟩ => ?_⟩
  · rw [sqRow_dot]
    simp only [Pi.one_apply]
    decide
  · have h := basePar_code (k := k) (Submodule.subset_span ⟨.inr ⟨(a, b), hv⟩, rfl⟩)
    rw [octRow_dot]
    simp only [Pi.one_apply, mul_one]
    have h2 : (∑ _m : Bool, (1 : F2)) = 0 := by decide
    simp only [h2, mul_zero, sum_const_zero, add_zero]
    exact h

/-- Every logical operator is a stabilizer or the product of one with `X^{⊗ n}`. -/
theorem mem_or_add_one_mem {c : Qubit k → F2} (hc : c ∈ (code k).C_Z.dual) :
    c ∈ (code k).C_X ∨ c + 1 ∈ (code k).C_X := by
  set C := code k with hC
  have hne : (1 : Qubit k → F2) ≠ 0 := fun h => one_notMem (h ▸ C.C_X.zero_mem)
  have hle : C.C_X ⊔ Submodule.span F2 {(1 : Qubit k → F2)} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem _ _).2 one_mem_dual)
  have hinf : C.C_X ⊓ Submodule.span F2 {(1 : Qubit k → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 one_notMem
  have hfr : Module.finrank F2 C.C_Z.dual = Module.finrank F2 C.C_X + 1 := by
    have h1 := C.numLogical_toStabCode_add
    have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
    have h3 : C.toStabCode.numLogical = 1 := numLogical_code
    have h4 : Module.finrank F2 C.C_Z = Module.finrank F2 C.C_X := rfl
    omega
  have hsup : Module.finrank F2 ↥(C.C_X ⊔ Submodule.span F2 {(1 : Qubit k → F2)}) =
      Module.finrank F2 C.C_Z.dual := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.C_X
      (Submodule.span F2 {(1 : Qubit k → F2)})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at h
    omega
  rw [← Submodule.eq_of_le_of_finrank_eq hle hsup, Submodule.mem_sup] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · left
    simpa using hx
  · right
    rw [one_smul, add_assoc, show (1 : Qubit k → F2) + 1 = 0 from funext fun _ => rfl, add_zero]
    exact hx

theorem xDistGE_code : (code k).XDistGE (2 * k + 1) := by
  intro c hc hw
  rcases mem_or_add_one_mem hc with h | h
  · exact h
  · exfalso
    have h1 := basePar_code h
    have h2 : basePar (c + 1) = basePar c + basePar 1 := sum_add_distrib
    rw [h2, basePar_one] at h1
    have h3 : basePar c = 1 := CharTwo.add_eq_zero.1 h1
    exact absurd (le_hammingNorm (mem_dual_code.1 hc) h3) (not_le.2 hw)

/-- **The code has distance at least `2 k + 1`.** -/
theorem distGE_code : (code k).toStabCode.DistGE (2 * k + 1) :=
  CSSCode.distGE_toStabCode_iff.2 ⟨xDistGE_code, xDistGE_code⟩

end OctagonCode
