/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.BinarySearch
import FTQCLean.FT.Decoding.SyndromePacking.BranchThreshold

/-!
# Reliability with a budget of syndrome queries

The rows can be chosen anywhere, with knowledge of the law. Only one
output bit is required. Compare Zhao, Yuan and Liu, arXiv:2612.37329,
Theorem 2 and Lemma C.1, on total reads for a deterministic decoder
required to output a consistent entire correction on every valid input.

Use a parity tree with a long tail. Complementing the masks on a prefix
flips the root bit and changes at most one syndrome bit, at the random
end of the prefix. The tail allows the code distance to grow independently
of the length of the hidden prefix.
-/

open Matrix Finset

namespace SyndromePacking

/-- A fixed set of syndrome locations determines the decision. -/
def Reads {X : Type*} (Q : Finset X) (δ : (X → F2) → F2) : Prop :=
  ∀ s s', (∀ x ∈ Q, s x = s' x) → δ s = δ s'

namespace BranchCode

variable {b n N : ℕ} [NeZero b] {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
  {S : Ω → Finset (Fin n)} {θ p r : ℝ}

/-- Extend a level mask by zeros on the extra levels. -/
def pad (h : n ≤ N) (T : Finset (Fin n)) := T.map (Fin.castLEEmb h)

theorem mem_pad {h : n ≤ N} {T : Finset (Fin n)} {j : Fin N} :
    j ∈ pad h T ↔ ∃ hj : j.val < n, (⟨j.val, hj⟩ : Fin n) ∈ T := by
  rw [pad, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, ht⟩
    exact ⟨_, ht, rfl⟩

theorem mem_pad_univ {h : n ≤ N} {j : Fin N} :
    j ∈ pad h univ ↔ j.val < n := by simp [mem_pad]

/-- The local stochastic argument for the first `n` levels is unchanged
by an arbitrary number of clean levels. -/
theorem MaskLaw.pad [NeZero n] (hw : MaskLaw b n S w θ p) (h : n ≤ N) :
    MaskLaw b n (fun a => BranchCode.pad h (S a)) w θ p := by
  refine ⟨hw.nonneg, hw.total, hw.lo, hw.hi, hw.rate, fun j T hT => ?_⟩
  have hp := hw.rate
  by_cases he : ∃ a, T ⊆ BranchCode.pad h (S a)
  · obtain ⟨a, ha⟩ := he
    obtain ⟨U, -, rfl⟩ := subset_map_iff.mp ha
    have hn := NeZero.pos n
    let i : Fin n := ⟨min j.val (n - 1), by omega⟩
    have hu : U ⊆ Iic i := by
      intro k hk
      have hj := mem_Iic.mp (hT (mem_map_of_mem (Fin.castLEEmb h) hk))
      change k.val ≤ j.val at hj
      rw [mem_Iic]
      change k.val ≤ min j.val (n - 1)
      omega
    simp only [BranchCode.pad, map_subset_map, card_map]
    refine (hw.bound i U hu).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
    exact pow_le_pow_right₀ hb (by unfold i; simp only; omega)
  · push Not at he
    rw [filter_eq_empty_iff.mpr (fun a _ => he a), sum_empty, mul_zero]
    positivity

/-- Indicator of a masked path at a node. -/
theorem pattern_bit {h : ℕ} (f : Fin N → Fin b) (T : Finset (Fin N)) (x : Node b N h) :
    F2.indicator (pattern h f T) x =
      if x ∈ path h f then F2.indicator T (level x) else 0 := by
  simp only [F2.indicator_apply, mem_pattern, mem_path]
  by_cases he : node h f (level x) = x <;> simp [he]

/-- A row reads at most two adjacent mask bits. Off the path it is
zero, regardless of which path letters follow. -/
theorem pattern_row {h : ℕ} (f : Fin N → Fin b) (T : Finset (Fin N)) (x : Node b N h) :
    (H b N h *ᵥ F2.indicator (pattern h f T)) x =
      if hx : (level x).val + 1 < N then
        if x ∈ path h f then F2.indicator T (level x) +
          F2.indicator T ⟨(level x).val + 1, hx⟩ else 0
      else 0 := by
  rw [check_eval, row]
  split
  next hx =>
    have hn : x ∉ children x := fun hh => by have := (mem_children.mp hh).1; omega
    rw [sum_insert hn, pattern_bit]
    simp_rw [pattern_bit]
    rw [← sum_filter, filter_mem_eq_inter, row_inter x f hx]
    split <;> simp only [sum_singleton, level_node, sum_empty, add_zero]
  next => exact sum_empty

/-- The full prefix is a string with a single possible nonzero syndrome
bit, the last visited row. -/
theorem prefix_row (h : n ≤ N) (f : Fin N → Fin b) (x : Node b N n)
    (hx : (level x).val + 1 = n → x ∉ path n f) :
    (H b N n *ᵥ F2.indicator (pattern n f (pad h univ))) x = 0 := by
  rw [pattern_row]
  split
  next hn =>
    split
    next hp =>
      have hne : (level x).val + 1 ≠ n := fun he => hx he hp
      simp only [F2.indicator_apply, mem_pad_univ]
      by_cases hl : (level x).val < n
      · rw [ite_eq_left hl, ite_eq_left (by omega), CharTwo.add_self_eq_zero]
      · rw [ite_eq_right hl, ite_eq_right (by omega), zero_add]
    next => rfl
  next => rfl

theorem prefix_add (h : n ≤ N) (f : Fin N → Fin b) (T : Finset (Fin n)) :
    F2.indicator (pattern n f (pad h T)) + F2.indicator (pattern n f (pad h (univ \ T))) =
      F2.indicator (pattern n f (pad h univ)) := by
  have hs : pattern n f (pad h T) ⊆ pattern n f (pad h univ) :=
    image_subset_image (map_subset_map.mpr (subset_univ _))
  have he : pattern n f (pad h (univ \ T)) = pattern n f (pad h univ) \ pattern n f (pad h T) := by
    unfold pattern pad
    rw [Finset.map_sdiff, image_sdiff _ _ (node_injective n f)]
  rw [he, indicator_sdiff hs, add_left_comm, F2.vec_add_self, add_zero]

/-- Complementary masks give exactly the same row answer at
every location except possibly the endpoint of the prefix. -/
theorem prefix_same (h : n ≤ N) (f : Fin N → Fin b) (T : Finset (Fin n))
    (x : Node b N n) (hm : (level x).val + 1 = n → x ∉ path n f) :
    (H b N n *ᵥ F2.indicator (pattern n f (pad h T))) x =
    (H b N n *ᵥ F2.indicator (pattern n f (pad h (univ \ T)))) x := by
  have hz := prefix_row h f x hm
  rw [← prefix_add h f T, mulVec_add, Pi.add_apply, add_eq_zero_iff_eq_neg, F2.neg_eq] at hz
  exact hz

/-- Words whose prefix endpoint lies among the probed rows. -/
def hits (Q : Finset (Node b N n)) : Finset (Fin N → Fin b) :=
  Q.biUnion fun x => univ.filter fun f => (level x).val + 1 = n ∧ x ∈ path n f

theorem hits_card (Q : Finset (Node b N n)) : #(hits Q) ≤ #Q * b ^ (N - (n - 1)) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  by_cases hx : (level x).val + 1 = n
  · simp only [hx, true_and, count_paths]
    rw [show min (level x).val n = n - 1 by omega]
  · simp [hx]

/-- Lower bound for a paired experiment. We may exclude different
path words on different masks. `B` is the maximum number excluded.
The step also works with any weight-preserving permutation of masks. -/
theorem MaskLaw.paired {h : ℕ} (hw : MaskLaw b h S w θ p)
    (e : Equiv.Perm Ω) (he : ∀ x, w (e x) = w x)
    (P : Finset (Node b n h) → Prop) [DecidablePred P] (B : ℕ)
    (hmiss : ∀ x, ∃ A : Finset (Fin n → Fin b), #A ≤ B ∧
      ∀ f ∉ A, P (pattern h f (S x)) ∨ P (pattern h f (S (e x)))) :
    θ / 2 * (1 - B / (b : ℝ) ^ n) ≤ ∑ D with P D, along b h S w θ D := by
  have hb := NeZero.pos b
  have ht := hw.lo
  let g (f : Fin n → Fin b) x := if P (pattern h f (S x)) then w x else 0
  have H (x) : ((b : ℝ) ^ n - B) * w x ≤ ∑ f, (g f x + g f (e x)) := by
    obtain ⟨A, hA, h⟩ := hmiss x
    have hx := hw.nonneg x
    calc
      _ ≤ ∑ _f ∈ Aᶜ, w x := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hx
        have hle : b ^ n ≤ #Aᶜ + B := by
          have ha := card_le_univ A
          rw [card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at ha
          omega
        rw [sub_le_iff_le_add]
        exact_mod_cast hle
      _ ≤ ∑ f ∈ Aᶜ, (g f x + g f (e x)) := by
        refine sum_le_sum fun f hf => ?_
        unfold g
        rw [he]
        rcases h f (mem_compl.mp hf) with hp | hp
        · rw [ite_eq_left hp]
          exact le_add_of_nonneg_right (ite_nonneg hx le_rfl)
        · rw [ite_eq_left hp]
          exact le_add_of_nonneg_left (ite_nonneg hx le_rfl)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        add_nonneg (ite_nonneg hx le_rfl) (ite_nonneg (hw.nonneg _) le_rfl)
  have hh := sum_le_sum (s := univ) fun x _ => H x
  rw [← mul_sum, hw.total, mul_one, sum_comm] at hh
  simp_rw [sum_add_distrib, Equiv.sum_comp e (g _)] at hh
  rw [along_prob, sum_filter, Fintype.sum_prod_type]
  refine le_add_of_le_of_nonneg ?_ (ite_nonneg (sub_nonneg.mpr hw.hi) le_rfl)
  change _ ≤ θ / (b : ℝ) ^ n * ∑ f, ∑ x, g f x
  calc
    _ = θ / (b : ℝ) ^ n * (((b : ℝ) ^ n - B) / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- An exceptional set of at most `A b^(N−k)` path words loses at most
an `A / b^k` fraction of the paired experiment. -/
theorem excluded_frac {y A B : ℕ} (hy : y ≤ N)
    (hle : B ≤ A * b ^ (N - y)) :
    B / (b : ℝ) ^ N ≤ A / (b : ℝ) ^ y := by
  have hb := NeZero.pos b
  have he : (b : ℝ) ^ N = b ^ y * (b : ℝ) ^ (N - y) := by
    rw [← pow_add, Nat.add_sub_of_le hy]
  rw [he]
  refine (div_le_div_of_nonneg_right (show (B : ℝ) ≤ A * (b : ℝ) ^ (N - y)
    by exact_mod_cast hle) (by positivity)).trans ?_
  rw [mul_div_mul_right _ _ (by positivity)]

namespace Blocks

variable {k m : ℕ}

/-- Prefix-only balanced noise. The code, including the clean tail,
has `N` levels. -/
noncomputable def prefixNoise (b : ℕ) [NeZero b] (h : k * (2 * m) ≤ N) (p : ℝ) :=
  along b (k * (2 * m)) (fun x => pad h (flatten x))
    (product fun _ : Fin k => balanced m) (share b m k k p)

variable [NeZero (k * (2 * m))]

theorem prefixNoise_ls (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLocalStochastic (prefixNoise b h p) (fun _ => p) :=
  ((balanced_mask m le_rfl hp hp').pad h).localStochastic

variable [NeZero N]

/-- The probability cost of failing to distinguish complementary masks.
The exceptional set can depend on the first member of each pair. -/
theorem miss_of_excluded (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (δ : (Node b N (k * (2 * m)) → F2) → F2) {A y : ℕ} (hy : y ≤ N)
    (hmiss : ∀ T : Finset (Fin (k * (2 * m))),
      ∃ E : Finset (Fin N → Fin b), #E ≤ A * b ^ (N - y) ∧ ∀ f ∉ E,
        δ (H b N _ *ᵥ F2.indicator (pattern _ f (pad h T))) =
        δ (H b N _ *ᵥ F2.indicator (pattern _ f (pad h (univ \ T))))) :
    share b m k k p / 2 * (1 - A / (b : ℝ) ^ y) ≤
      risk (H b N _) (root b N _) (prefixNoise b h p) δ := by
  have hμ := (balanced_mask (b := b) m le_rfl hp hp').pad h
  refine le_trans ?_ (hμ.paired flip flip_product _ (A * b ^ (N - y)) ?_)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (excluded_frac hy le_rfl) _)
      (div_nonneg hμ.lo (by norm_num))
  intro x
  obtain ⟨E, he, hc⟩ := hmiss (flatten x)
  refine ⟨E, he, fun f hf => ?_⟩
  have hr : root b N (k * (2 * m)) ∈ pattern _ f (pad h univ) :=
    mem_pattern.mpr ⟨mem_pad_univ.mpr (NeZero.pos _), mem_path.mp (root_mem _ f)⟩
  simp only [flip_flatten]
  by_contra! hn
  have hz := congrFun (prefix_add h f (flatten x)) (root b N _)
  rw [Pi.add_apply, ← hn.1, ← hn.2, hc f hf, CharTwo.add_self_eq_zero,
    F2.indicator_apply, ite_eq_left hr] at hz
  exact zero_ne_one hz

/-- One law, every fixed set of queries, every decision rule. Missing
the uniformly hidden endpoint leaves a binary ambiguity. -/
theorem fixed_miss (h : k * (2 * m) ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {Q : Finset (Node b N (k * (2 * m)))} {δ : (Node b N (k * (2 * m)) → F2) → F2}
    (hc : Reads Q δ) :
    share b m k k p / 2 * (1 - #Q / (b : ℝ) ^ (k * (2 * m) - 1)) ≤
      risk (H b N _) (root b N _) (prefixNoise b h p) δ := by
  refine miss_of_excluded h hp hp' δ (by omega) fun T => ⟨hits Q, hits_card Q, ?_⟩
  intro f hf
  apply hc
  intro x hx
  exact prefix_same h f T x fun he hp =>
    hf (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, he, hp⟩⟩)

/-- The reliability obtainable with `O(b^n)` fixed probes. The distance
requirement `n + extra n` applies to *all* nonzero kernel words. `extra`
may grow arbitrarily fast. The prefactor and the query constant are
uniform over vertices, laws, and matrix dimensions. -/
def ProbeBound (b c : ℕ) (extra : ℕ → ℕ) (p r : ℝ) : Prop :=
  ∃ (A : ℕ) (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] (G : Matrix X V F2), G.RowWeightLe (b + 1) → G.ColWeightLe c →
      (∀ D, fiber G 0 D → D.Nonempty → n + extra n ≤ #D) →
      ∀ (i : V) ρ, IsLocalStochastic ρ (fun _ => p) →
        ∃ Q δ, #Q ≤ A * b ^ n ∧ Reads Q δ ∧ risk G i ρ δ ≤ C * r ^ n

section Bound

variable {c : ℕ} {extra : ℕ → ℕ}

omit [NeZero b] in
/-- A single predictor works for all the fault laws. -/
theorem fixed_upper {V X : Type*} [Fintype V] [dV : DecidableEq V] [Finite X]
    {G : Matrix X V F2} (hG : G.RowWeightLe (b + 1)) (hb : 2 ≤ b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hs : base b p ≤ 1) (i : V)
    (hd : ∀ D, fiber G 0 D → i ∈ D → n ≤ #D) :
    ∃ Q δ, #Q ≤ b ^ n ∧ Reads Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) → risk G i ρ δ ≤ base b p ^ n / b := by
  let _ := Fintype.ofFinite X
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hdV : dV = ord.toDecidableEq := Subsingleton.elim _ _
  subst dV
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  refine ⟨BinarySearch.queries G n {i}, fun σ => BinarySearch.candidate G n σ i,
    (BinarySearch.queries_le hG _ _).trans (Nat.geomSum_lt hb fun _ h => mem_range.mp h).le,
    fun _ _ h => BinarySearch.candidate_congr h, fun ρ hρ => ?_⟩
  have h := BinarySearch.wrong_bit hρ hG (by omega) hp hp' hs i hd n
  rw [min_eq_left (Nat.le_succ _)] at h
  exact h

omit [NeZero b] in
theorem probeBound_of_le (c : ℕ) (extra : ℕ → ℕ) (hb : 2 ≤ b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hr : min 1 (base b p) ≤ r) : ProbeBound b c extra p r := by
  refine ⟨1, 1, 0, ?_⟩
  intro n _ V X _ _ _ G hG _ hd i ρ hρ
  rw [one_mul, one_mul]
  by_cases h : 1 ≤ r
  · refine ⟨∅, fun _ => 0, Nat.zero_le _, fun _ _ _ => rfl, ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun F _ _ => hρ.nonneg F)).trans (hρ.sum_eq_one.le.trans (one_le_pow₀ h))
  have hle : base b p ≤ r := (min_le_iff.mp hr).resolve_left h
  obtain ⟨Q, δ, hQ, hδ, he⟩ := fixed_upper hG hb hp hp' (hle.trans (le_of_not_ge h)) i
    (n := n) fun D h hi => (Nat.le_add_right _ _).trans (hd D h ⟨i, hi⟩)
  refine ⟨Q, δ, hQ, hδ, (he ρ hρ).trans ?_⟩
  have hn : 0 ≤ base b p := by unfold base; positivity
  exact (div_le_self (pow_nonneg hn _) (by exact_mod_cast (show 1 ≤ b by omega))).trans
    (pow_le_pow_left₀ hn hle n)

omit [NeZero b] in
/-- A fixed multiple of the probe budget can always be paid by a
constant number of extra levels, at arbitrarily large depths. -/
theorem share_offset (hb : 2 ≤ b) (hp : 0 < p) (hp' : p < 1)
    (hr : 0 ≤ r) (hlt : r < min 1 (base b p)) (A : ℕ) (C : ℝ) (n₀ : ℕ) :
    ∃ n m k : ℕ, n₀ ≤ n ∧ 0 < k * (2 * m) ∧
      2 * (A * b ^ n) ≤ b ^ (k * (2 * m) - 1) ∧
      C * r ^ n < share b m k k p / 2 * (1 / 2) := by
  obtain ⟨u, hu, hu'⟩ := exists_between hlt
  have hu0 := hr.trans_lt hu
  let s := 2 * A
  obtain ⟨m, k, hm, hk, hk'⟩ := share_beats hp hp' hu0.le
    (hu'.trans_le (min_le_left _ _)) (hu'.trans_le (min_le_right _ _))
    (2 * |C| / u ^ (s + 1)) (n₀ + s + 1)
  let n := k * (2 * m) - (s + 1)
  have hlo : n₀ + s + 1 < k * (2 * m) :=
    hk.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have he : k * (2 * m) = n + (s + 1) := by unfold n; omega
  refine ⟨n, m, k, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.mul_assoc, show k * (2 * m) - 1 = s + n by omega, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (n := s) hb).le
  · have he' : u ^ (k * (2 * m)) = u ^ n * u ^ (s + 1) := by rw [he, pow_add]
    rw [he', ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)] at hk'
    refine (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hr hu.le n)
      (pow_nonneg hr _) (abs_nonneg _)).trans_lt ?_
    linarith

/-- Quantitative obstruction for an arbitrary choice of prefactors
and minimum distance. The tail length can depend arbitrarily on the
probe budget. -/
theorem fixed_hard (hb : 2 ≤ b) (hp : 0 < p) (hp' : p < 1)
    (hr : 0 ≤ r) (hlt : r < min 1 (base b p)) (A : ℕ) (C : ℝ) (n₀ : ℕ)
    (D : ℕ → ℕ) :
    ∃ n m k N : ℕ, n₀ ≤ n ∧ ∃ (_ : NeZero (k * (2 * m))) (_ : NeZero N)
      (h : k * (2 * m) ≤ N), D n ≤ N - k * (2 * m) ∧
      ∀ Q δ, #Q ≤ A * b ^ n → Reads Q δ → C * r ^ n <
        risk (H b N _) (root b N _) (prefixNoise b h p) δ := by
  obtain ⟨n, m, k, hn, hl, hq, hθ⟩ := share_offset hb hp hp' hr hlt A C n₀
  let N := k * (2 * m) + D n
  have h : k * (2 * m) ≤ N := Nat.le_add_right _ _
  have hl' : NeZero (k * (2 * m)) := ⟨hl.ne'⟩
  have hN : NeZero N := ⟨(hl.trans_le h).ne'⟩
  refine ⟨n, m, k, N, hn, hl', hN, h, by unfold N; omega, ?_⟩
  intro Q δ hQ hc
  refine hθ.trans_le (le_trans ?_ (fixed_miss h hp.le hp'.le hc))
  have hθ₀ := (share_bounds b m k k hp.le hp'.le).1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : 2 * #Q ≤ b ^ (k * (2 * m) - 1) := (Nat.mul_le_mul_left 2 hQ).trans hq
  have hf : (#Q : ℝ) / (b : ℝ) ^ (k * (2 * m) - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by have := NeZero.pos b; positivity)]
    have : (2 : ℝ) * #Q ≤ (b : ℝ) ^ (k * (2 * m) - 1) := by exact_mod_cast hle
    linarith
  linarith

omit [NeZero b] in
/-- **Exact exponential rate for fixed probes.** With `O(b^n)` probes,
the best uniform error base is the sharp distance exponent for distance
`n`. Even arbitrarily large code distance, knowledge of the complete
law, and unrestricted postprocessing do not improve this exponent. -/
theorem probeBound_iff (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : 0 ≤ r) :
    ProbeBound b c extra p r ↔ min 1 (base b p) ≤ r := by
  refine ⟨?_, probeBound_of_le c extra hb hp hp'⟩
  rintro ⟨A, C, n₀, he⟩
  by_contra! h
  have hp0 : 0 < p := hp.lt_of_ne fun hz => by
    have hl := h.trans_le (min_le_right _ _)
    rw [← hz] at hl
    exact hr.not_gt (by simpa [base] using hl)
  have hp1 : p < 1 := by linarith
  have : NeZero b := ⟨by omega⟩
  obtain ⟨n, m, k, N, hn, hk, hN, h, hD, hg⟩ :=
    fixed_hard hb hp0 hp1 hr h A C n₀ fun n => n + extra n
  obtain ⟨Q, δ, hQ, hc, hs⟩ := he n hn (H b N (k * (2 * m))) row_width
    (column_width.mono hc) (fun _ h he => hD.trans (tail_distance h he)) (root b N _)
    (prefixNoise b h p) (prefixNoise_ls h hp hp1.le)
  exact (hg Q δ hQ hc).not_ge hs

end Bound

end Blocks

end BranchCode

end SyndromePacking
