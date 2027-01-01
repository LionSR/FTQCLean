/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.SyndromeQueries

/-!
# Exact cost of certifying a quiet transcript

An adaptive algorithm following all-zero replies has a fixed set of
queries on that branch. It can spend an arbitrary amount of work after
an alert. We ask for the joint probability that a specified bit is bad
and that all these queries return zero.

The sharp finite bound interpolates between successive depth limits.
The upper bound extends just some of the leaves of `BinarySearch`. The
matching tree law stops at geometric depth. The lower bound is affine
in the number of probes, so a bound on average work on the all-zero
branch suffices even under randomization.
-/

open Finset Matrix

namespace SyndromePacking.Quiet

variable {V X : Type*} {b t r d : ℕ} {p : ℝ}

/-- Queries on the full levels before depth `t`. -/
def full (b t : ℕ) := ∑ j ∈ range t, b ^ j

@[simp]
theorem full_succ (b t : ℕ) : full b (t + 1) = full b t + b ^ t := sum_range_succ _ _

/-- Error value at `full b t + r` queries, `0 ≤ r ≤ b^t`. -/
noncomputable def value (b t : ℕ) (r p : ℝ) : ℝ :=
  p ^ (t + 1) * ((b : ℝ) ^ t - r * (1 - b * p))

/-- A query certificate on the zero input. After seeing a nonzero bit
the rule is unrestricted. -/
def OnZero (Q : Finset X) (δ : (X → F2) → F2) : Prop :=
  ∀ σ, (∀ x ∈ Q, σ x = 0) → δ σ = δ 0

/-- All the queried syndrome entries vanish. -/
def Silent (Q : Finset X) (σ : X → F2) : Prop := ∀ x ∈ Q, σ x = 0

instance (Q : Finset X) (σ : X → F2) : Decidable (Silent Q σ) := by
  unfold Silent
  infer_instance

/-- Unconditional probability of missing a fault at `i` by accepting
zero immediately when every check in `Q` is quiet. -/
noncomputable def loss [Fintype V] [DecidableEq V] (G : Matrix X V F2)
    (i : V) (ρ : Finset V → ℝ) (Q : Finset X) : ℝ :=
  ∑ E with i ∈ E ∧ Silent Q (G *ᵥ F2.indicator E), ρ E

open BranchCode.Blocks (risk)

section Risk

variable [Fintype V] [DecidableEq V] {G : Matrix X V F2} {ρ : Finset V → ℝ} {i : V}
  {δ : (X → F2) → F2} {Q : Finset X}

theorem loss_le (hρ : IsLocalStochastic ρ fun _ => p) (G : Matrix X V F2) (i : V)
    (Q : Finset X) : loss G i ρ Q ≤ p := by
  have h : ∑ E with {i} ⊆ E, ρ E ≤ p := by simpa using hρ.sum_superset_le {i}
  exact (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h =>
    singleton_subset_iff.mpr h.1) (fun E _ _ => hρ.nonneg E)).trans h

/-- If the clean input is at least as likely as a fault at `i`, the
quiet misses are a lower bound even for a rule which guesses one. -/
theorem loss_le_risk (hρ : IsLocalStochastic ρ fun _ => p) (h0 : p ≤ ρ ∅)
    (hc : OnZero Q δ) : loss G i ρ Q ≤ risk G i ρ δ := by
  by_cases hd : δ 0 = 0
  · refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
      (fun E _ _ => hρ.nonneg E)
    intro E _ he
    rw [hc _ he.2, hd, F2.indicator_apply, ite_eq_left he.1]
    exact zero_ne_one
  · refine (loss_le hρ G i Q).trans (h0.trans ?_)
    refine single_le_sum (f := ρ) (fun E _ => hρ.nonneg E) ?_
    have he : F2.indicator (∅ : Finset V) = 0 := by ext; simp [F2.indicator_apply]
    exact mem_filter.mpr ⟨mem_univ _, by simpa [he] using hd⟩

/-- Read `Q` first. If these answers vanish, predict zero. Otherwise
run a given fallback decoder. -/
def accept (Q : Finset X) (δ : (X → F2) → F2) (σ : X → F2) : F2 :=
  if Silent Q σ then 0 else δ σ

theorem accept_onZero (Q : Finset X) (δ : (X → F2) → F2) : OnZero Q (accept Q δ) := by
  intro σ hs
  rw [accept, ite_eq_left (show Silent Q σ from hs), accept,
    ite_eq_left (show Silent Q 0 from fun _ _ => rfl)]

theorem accept_le (hρ : IsLocalStochastic ρ fun _ => p) (G : Matrix X V F2) (i : V)
    (Q : Finset X) (δ : (X → F2) → F2) :
    risk G i ρ (accept Q δ) ≤ loss G i ρ Q + risk G i ρ δ := by
  refine le_trans ?_ (sum_filter_or_le hρ.nonneg _ _)
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
    (fun E _ _ => hρ.nonneg E)
  intro E _ he
  by_cases h : Silent Q (G *ᵥ F2.indicator E)
  · rw [accept, ite_eq_left h] at he
    exact Or.inl ⟨by by_contra hn; simp [F2.indicator_apply, hn] at he, h⟩
  · rw [accept, ite_eq_right h] at he
    exact Or.inr he

end Risk

namespace Search

open BinarySearch

variable [Fintype V] [LinearOrder V] [Fintype X] [LinearOrder X]
  {G : Matrix X V F2} {U E : Finset V} {x : X} {ρ : Finset V → ℝ} {i : V}

/-- An odd pivot whose measured syndrome is zero forces one more
actual error if all the sites so far are faulty. -/
theorem grows (hx : pivot G U = some x) (h : U ⊆ E) (hs : (G *ᵥ F2.indicator E) x = 0) :
    ∃ j ∈ fresh G U x, insert j U ⊆ E := by
  have he := split_row G U E x
  rw [inter_eq_left.mpr h, hs] at he
  by_contra! hn
  have hz : fresh G U x ∩ E = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hn j (mem_inter.mp hj).1 (insert_subset (mem_inter.mp hj).2 h)
  rw [hz, row_sum, row_sum, sum_empty, add_zero] at he
  exact pivot_odd hx (by rw [row_sum]; exact he)

/-- Quiet replies strengthen a half-full witness to a full one. -/
theorem occupied (h : U ⊆ E)
    (hs : ∀ x ∈ queries G t U, (G *ᵥ F2.indicator E) x = 0) :
    ∃ D ∈ leaves G t U, D ⊆ E := by
  induction t generalizing U with
  | zero => exact ⟨U, mem_singleton_self _, h⟩
  | succ t ih =>
    cases hx : pivot G U with
    | none => exact ⟨U, by simp [leaves, hx], h⟩
    | some x =>
      simp only [queries, hx] at hs
      obtain ⟨j, hj, he⟩ := grows hx h (hs x (mem_insert_self ..))
      obtain ⟨D, hD, hd⟩ := ih he fun y hy =>
        hs y (mem_insert_of_mem (mem_biUnion.mpr ⟨j, hj, hy⟩))
      refine ⟨D, ?_, hd⟩
      simp only [leaves, hx]
      exact mem_biUnion.mpr ⟨j, hj, hD⟩

theorem leaf_count (hG : G.RowWeightLe (b + 1)) (hb : 0 < b) (t : ℕ) (U : Finset V) :
    #(leaves G t U) ≤ b ^ t := by
  induction t generalizing U with
  | zero => simp [leaves]
  | succ t ih =>
    rw [leaves]
    cases hx : pivot G U with
    | none => simpa using Nat.one_le_pow (t + 1) b hb
    | some x =>
      simp only
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun j _ => ih (insert j U)).trans ?_)
      rw [smul_eq_mul, pow_succ']
      exact Nat.mul_le_mul_right _ (fresh_card hG hx)

theorem extend_le (hρ : IsLocalStochastic ρ fun _ => p) (hG : G.RowWeightLe (b + 1))
    (hp : 0 ≤ p) (hx : pivot G U = some x) :
    ∑ E with U ⊆ E ∧ (G *ᵥ F2.indicator E) x = 0, ρ E ≤ b * p ^ (#U + 1) := by
  let J := fresh G U x
  have hs : univ.filter (fun E => U ⊆ E ∧ (G *ᵥ F2.indicator E) x = 0) ⊆
      univ.filter (fun E => ∃ j ∈ J, insert j U ⊆ E) := by
    intro E hE
    obtain ⟨hu, hz⟩ := (mem_filter.mp hE).2
    exact mem_filter.mpr ⟨mem_univ _, grows hx hu hz⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun E _ _ => hρ.nonneg E)).trans
    ((sum_filter_exists_le J (fun j E => insert j U ⊆ E) ρ hρ.nonneg).trans ?_)
  calc
    _ ≤ ∑ _ ∈ J, p ^ (#U + 1) := by
      refine sum_le_sum fun j hj => ?_
      simpa only [prod_const, card_insert_of_notMem (mem_sdiff.mp hj).2] using
        hρ.sum_superset_le (insert j U)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fresh_card hG hx)) (by positivity)

/-- One more pivot at each chosen leaf. -/
def probes (G : Matrix X V F2) (i : V) (t : ℕ) (P : Finset (Finset V)) :=
  queries G t {i} ∪ P.biUnion (queries G 1)

theorem probes_le (hG : G.RowWeightLe (b + 1)) (i : V) (t : ℕ) (P : Finset (Finset V)) :
    #(probes G i t P) ≤ full b t + #P := by
  refine (card_union_le _ _).trans (Nat.add_le_add (queries_le hG _ _) (card_biUnion_le.trans ?_))
  have hc (D : Finset V) : #(queries G 1 D) ≤ 1 := by simpa using queries_le hG 1 D
  simpa using sum_le_card_nsmul P (fun D => #(queries G 1 D)) 1 fun D _ => hc D

theorem probes_loss (hρ : IsLocalStochastic ρ fun _ => p) (hG : G.RowWeightLe (b + 1))
    (hp : 0 ≤ p) {P : Finset (Finset V)} (hP : P ⊆ leaves G t {i})
    (hd : ∀ D, fiber G 0 D → i ∈ D → t + 1 ≤ #D ∧ (D ∈ P → t + 1 < #D)) :
    loss G i ρ (probes G i t P) ≤
      (#(leaves G t {i}) - (#P : ℝ)) * p ^ (t + 1) + #P * (b * p ^ (t + 2)) := by
  let L := leaves G t {i}
  let Q := probes G i t P
  let A := fun (D E : Finset V) => D ⊆ E ∧ ∀ x ∈ Q, (G *ᵥ F2.indicator E) x = 0
  let g := fun D => ∑ E with A D E, ρ E
  have ht {D} (hD : D ∈ L) : #D = t + 1 ∧ (D ∈ P → pivot G D ≠ none) := by
    obtain ⟨hs, hle, he⟩ := leaf_structure hD
    rw [card_singleton] at hle he
    have hi := singleton_subset_iff.mp hs
    refine ⟨?_, fun hm hn => (hd D (pivot_none.mp hn) hi).2 hm |>.not_ge (by omega)⟩
    rcases he with he | he
    · have := (hd D he hi).1
      omega
    omega
  unfold loss
  refine le_trans (b := ∑ E with ∃ D ∈ L, A D E, ρ E) ?_
    ((sum_filter_exists_le L A ρ hρ.nonneg).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => hρ.nonneg E)
    intro E hE
    obtain ⟨hi, hz⟩ := (mem_filter.mp hE).2
    obtain ⟨D, hD, hc⟩ := occupied (G := G) (t := t) (singleton_subset_iff.mpr hi)
      fun x hx => hz x (mem_union_left _ hx)
    exact mem_filter.mpr ⟨mem_univ _, D, hD, hc, hz⟩
  change ∑ D ∈ L, g D ≤ _
  rw [← sum_sdiff (show P ⊆ L from hP)]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ L \ P, p ^ (t + 1) := by
        refine sum_le_sum fun D hD => ?_
        have hs' : ∑ E with D ⊆ E, ρ E ≤ p ^ (t + 1) := by
          simpa only [prod_const, (ht (mem_sdiff.mp hD).1).1] using hρ.sum_superset_le D
        refine (sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => hρ.nonneg E)).trans hs'
        exact monotone_filter_right _ fun _ _ h => h.1
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hP,
        Nat.cast_sub (card_le_card hP)]
  · calc
      _ ≤ ∑ _ ∈ P, b * p ^ (t + 2) := by
        refine sum_le_sum fun D hD => ?_
        obtain ⟨hc, hh⟩ := ht (hP hD)
        cases hx : pivot G D with
        | none => exact (hh hD hx).elim
        | some x =>
          have hq : x ∈ Q := mem_union_right _ (mem_biUnion.mpr ⟨D, hD, by simp [queries, hx]⟩)
          refine (sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => hρ.nonneg E)).trans
            ((extend_le hρ hG hp hx).trans ?_)
          · exact monotone_filter_right _ fun _ _ h => ⟨h.1, h.2 x hq⟩
          rw [hc]
      _ = _ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype X] in
/-- Exact interpolation between consecutive levels. The extra `r`
queries extend an arbitrary choice of up to `r` leaves. -/
theorem upper [Finite X] (hG : G.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p)
    (hr : r ≤ b ^ t)
    (hd : ∀ D, fiber G 0 D → i ∈ D → t + 1 ≤ #D ∧ (0 < r → t + 1 < #D)) :
    ∃ Q, #Q ≤ full b t + r ∧ ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
      loss G i ρ Q ≤ value b t r p := by
  let _ := Fintype.ofFinite X
  let L := leaves G t {i}
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq (min_le_right r #L)
  refine ⟨probes G i t P, (probes_le hG _ _ _).trans
    (Nat.add_le_add_left (hc.le.trans (min_le_left _ _)) _), fun ρ hρ => ?_⟩
  have hdist (D) (h : fiber G 0 D) (hi : i ∈ D) :
      t + 1 ≤ #D ∧ (D ∈ P → t + 1 < #D) := by
    refine ⟨(hd D h hi).1, fun hD => (hd D h hi).2 ?_⟩
    have := card_pos.mpr (show P.Nonempty from ⟨D, hD⟩)
    omega
  refine (probes_loss hρ hG hp hP hdist).trans ?_
  change (#L - (#P : ℝ)) * _ + _ ≤ _
  rw [hc, value, pow_succ p (t + 1)]
  have hL : #L ≤ b ^ t := leaf_count hG hb t {i}
  have hmin : min r #L ≤ r := min_le_left _ _
  have hdiff : #L + r ≤ b ^ t + min r #L := by omega
  have h₁ : (#L : ℝ) + r ≤ (b : ℝ) ^ t + (min r #L : ℕ) := by exact_mod_cast hdiff
  have h₂ : (min r #L : ℕ) * (b * p) ≤ r * (b * p) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (by positivity)
  have hg : (#L : ℝ) - (min r #L : ℕ) + (min r #L : ℕ) * (b * p) ≤
      (b : ℝ) ^ t - r * (1 - b * p) := by
    push_cast at *
    linarith
  have he := mul_le_mul_of_nonneg_left hg (pow_nonneg hp (t + 1))
  push_cast at *
  linarith

omit [Fintype X] in
/-- The all-zero branch uses the given budget. Other branches can
read the full syndrome. The additive error vanishes uniformly with
distance whenever the ordinary bit exponent is below one. -/
theorem recovery [Finite X] (hG : G.RowWeightLe (b + 1)) (hb : 0 < b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hs : BranchCode.Blocks.base b p ≤ 1) (hr : r ≤ b ^ t)
    (ht : t + 2 ≤ d) (hd : ∀ D, fiber G 0 D → i ∈ D → d ≤ #D) :
    ∃ Q δ, #Q ≤ full b t + r ∧ OnZero Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        risk G i ρ δ ≤ value b t r p + BranchCode.Blocks.base b p ^ d / b := by
  obtain ⟨Q, hc, hl⟩ := upper (i := i) hG hb hp hr fun D h hi => by
    have := hd D h hi
    omega
  obtain ⟨δ, hδ⟩ := BranchCode.Blocks.site_upper G i hG hb hp hp' hs hd
  refine ⟨Q, accept Q δ, hc, accept_onZero Q δ, fun ρ hρ => ?_⟩
  exact (accept_le hρ G i Q δ).trans (add_le_add (hl ρ hρ) (hδ ρ hρ))

end Search

namespace Tree

open BranchCode

variable {N : ℕ}

/-- Stop at each of the first `t + 1` levels with probability `1-q`
conditionally, and at the next level with certainty. -/
noncomputable def geom (t : ℕ) (q : ℝ) (j : Fin (t + 2)) : ℝ :=
  q ^ j.val * if j.val ≤ t then 1 - q else 1

theorem geom_tail (q : ℝ) (k : Fin (t + 2)) :
    ∑ j with k ≤ j, geom t q j = q ^ k.val := by
  rw [sum_filter, Fin.sum_univ_castSucc]
  have hk : k.val ≤ t + 1 := by omega
  have hl : k ≤ Fin.last (t + 1) := hk
  rw [ite_eq_left hl, show geom t q (Fin.last (t + 1)) = q ^ (t + 1) by simp [geom]]
  let f : ℕ → ℝ := fun n => q ^ max k.val n
  have he (j : Fin (t + 1)) :
      (if k ≤ j.castSucc then geom t q j.castSucc else 0) = f j.val - f (j.val + 1) := by
    unfold f
    by_cases h : k.val ≤ j.val
    · have hle : k ≤ j.castSucc := h
      rw [ite_eq_left hle, geom, ite_eq_left (show j.castSucc.val ≤ t by
        rw [Fin.val_castSucc]; omega), Fin.val_castSucc, max_eq_right h,
        max_eq_right (by omega), pow_succ]
      ring
    · have hle : ¬ k ≤ j.castSucc := h
      rw [ite_eq_right hle, max_eq_left (by omega), max_eq_left (by omega), sub_self]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun n => f n - f (n + 1)), sum_range_sub']
  simp [f, max_eq_right hk]

variable [NeZero b]

theorem mask (t : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : b * p ≤ 1) :
    MaskLaw b (t + 2) Iic (geom t (b * p)) p p := by
  have hw (j : Fin (t + 2)) : 0 ≤ geom t (b * p) j :=
    mul_nonneg (by positivity) (ite_nonneg (sub_nonneg.mpr hq) zero_le_one)
  have ht : ∑ j, geom t (b * p) j = 1 := by
    simpa using geom_tail (b * p) (0 : Fin (t + 2))
  refine ⟨hw, ht, hp, hp', hp, fun j T hT => ?_⟩
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  rw [min_eq_left j.isLt.le]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [empty_subset, filter_true, ht, mul_one, card_empty, pow_zero]
    exact hp'.trans (one_le_pow₀ hb)
  let k := T.max' hne
  have hk : k ≤ j := mem_Iic.mp (hT (max'_mem _ _))
  have hs : T ⊆ Iic k := fun _ h => mem_Iic.mpr (le_max' _ _ h)
  have hc : #T ≤ k.val + 1 := (card_le_card hs).trans_eq (Fin.card_Iic k)
  have he : ∀ x, T ⊆ Iic x ↔ k ≤ x := fun x =>
    ⟨fun h => mem_Iic.mp (h (max'_mem _ _)), fun h => hs.trans (Iic_subset_Iic.mpr h)⟩
  simp_rw [he]
  rw [geom_tail, mul_pow, mul_left_comm, ← pow_succ']
  exact mul_le_mul (pow_le_pow_right₀ hb hk) (pow_le_pow_of_le_one hp hp' hc)
    (by positivity) (by positivity)

/-- With probability `p` start at the root, at each step move to each
of the `b` children with probability `p`, and stop if none is chosen.
The final possible endpoint is at level `t + 1`. -/
noncomputable def noise (b : ℕ) [NeZero b] (h : t + 2 ≤ N) (p : ℝ) :=
  along b (t + 2) (fun j => pad h (Iic j)) (geom t (b * p)) p

theorem localStochastic (h : t + 2 ≤ N) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : b * p ≤ 1) :
    IsLocalStochastic (noise b h p) (fun _ => p) :=
  ((mask t hp hp' hq).pad h).localStochastic

variable {T : ℕ}

/-- The truncation depth can be reused at every earlier level whose
per-vertex mass dominates the last level. -/
structure Fits (b t T : ℕ) (p : ℝ) : Prop where
  depth : t ≤ T
  terminal : p ^ (T + 1) ≤ p ^ t * (1 - b * p)

omit [NeZero b] in
theorem Fits.earlier (h : Fits b t T p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : b * p ≤ 1) {s : ℕ} (hs : s ≤ t) : Fits b s T p :=
  ⟨hs.trans h.depth, h.terminal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp hp' hs) (sub_nonneg.mpr hq))⟩

omit [NeZero b] in
theorem Fits.exists (t : ℕ) (hp : 0 ≤ p) (hp' : p < 1) (hq : b * p < 1) :
    ∃ T, Fits b t T p := by
  have hx := tendsto_pow_atTop_nhds_zero_of_lt_one hp hp'
  obtain ⟨m, hm⟩ := (hx.eventually_lt_const (sub_pos.mpr hq)).exists
  refine ⟨t + m, Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_assoc, pow_add]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hp hp'.le (Nat.le_succ _)).trans hm.le) (by positivity)

omit [NeZero b] in
theorem Fits.next (t : ℕ) (hp : 0 ≤ p) (hq : (b + 1 : ℝ) * p ≤ 1) : Fits b t t p := by
  refine ⟨le_rfl, ?_⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Clip the probability of each endpoint through level `t` at the
per-vertex weight of level `t`. Keep all later masses. -/
noncomputable def clip (b t : ℕ) (p : ℝ) (j : Fin (T + 2)) : ℝ :=
  if j.val ≤ t then (b : ℝ) ^ j.val * p ^ t * (1 - b * p) else geom T (b * p) j

omit [NeZero b] in
theorem clip_nonneg (t : ℕ) (hp : 0 ≤ p) (hq : b * p ≤ 1) (j : Fin (T + 2)) :
    0 ≤ clip b t p j :=
  ite_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq))
    (mul_nonneg (by positivity) (ite_nonneg (sub_nonneg.mpr hq) zero_le_one))

omit [NeZero b] in
theorem clip_le (hf : Fits b t T p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : b * p ≤ 1) (j : Fin (T + 2)) : clip b t p j ≤ geom T (b * p) j := by
  rw [clip]
  split
  next h =>
    rw [geom, ite_eq_left (h.trans hf.depth), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp' h) (by positivity))
      (sub_nonneg.mpr hq)
  next => exact le_rfl

omit [NeZero b] in
theorem clip_cap (hf : Fits b t T p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : b * p ≤ 1) (j : Fin (T + 2)) :
    clip b t p j ≤ (b : ℝ) ^ j.val * p ^ t * (1 - b * p) := by
  rw [clip]
  split
  next => exact le_rfl
  next h =>
    rw [geom, mul_pow]
    split
    next =>
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp' (by omega)) (by positivity))
        (sub_nonneg.mpr hq)
    next =>
      rw [show j.val = T + 1 by omega, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left hf.terminal (by positivity)

omit [NeZero b] in
theorem clip_sum (b : ℕ) (p : ℝ) (ht : t ≤ T) :
    ∑ j : Fin (T + 2), clip b t p j =
      full b (t + 1) * p ^ t * (1 - b * p) + (b * p) ^ (t + 1) := by
  unfold clip
  rw [sum_ite]
  congr 1
  · rw [← sum_mul, ← sum_mul, sum_filter,
      Fin.sum_univ_eq_sum_range (fun i => if i ≤ t then (b : ℝ) ^ i else 0), ← sum_filter,
      show (range (T + 2)).filter (fun i => i ≤ t) = range (t + 1) by
        ext i; simp only [mem_filter, mem_range]; omega]
    simp [full]
  · let k : Fin (T + 2) := ⟨t + 1, by omega⟩
    have he (j : Fin (T + 2)) : (¬j.val ≤ t) ↔ k ≤ j := by
      change (¬j.val ≤ t) ↔ t + 1 ≤ j.val
      omega
    simp_rw [he]
    exact geom_tail _ k

/-- The unique possible alert for the prefix ending at `j`. -/
def endpoint (h : t + 2 ≤ N) (a : (Fin N → Fin b) × Fin (t + 2)) :=
  node (t + 2) a.1 (Fin.castLE h a.2)

theorem endpoint_quiet (h : t + 2 ≤ N) (a : (Fin N → Fin b) × Fin (t + 2))
    {x} (hx : endpoint h a ≠ x) :
    (H b N (t + 2) *ᵥ F2.indicator (pattern _ a.1 (pad h (Iic a.2)))) x = 0 := by
  rw [pattern_row]
  have he (j : Fin N) : j ∈ pad h (Iic a.2) ↔ j.val ≤ a.2.val := by
    rw [mem_pad]
    constructor
    · rintro ⟨hj, hm⟩
      have hle := mem_Iic.mp hm
      exact hle
    · exact fun hj => ⟨by omega, mem_Iic.mpr hj⟩
  split
  next hn =>
    split
    next hpath =>
      have hne : (level x).val ≠ a.2.val := by
        intro hl
        apply hx
        rw [endpoint, show Fin.castLE h a.2 = level x from Fin.ext hl.symm]
        exact mem_path.mp hpath
      simp only [F2.indicator_apply, he]
      by_cases hl : (level x).val ≤ a.2.val
      · rw [ite_eq_left hl, ite_eq_left (by omega), CharTwo.add_self_eq_zero]
      · rw [ite_eq_right hl, ite_eq_right (by omega), zero_add]
    next => rfl
  next => rfl

theorem endpoint_weight (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1)
    (x : Node b N (T + 2)) :
    ∑ a with endpoint h a = x, clip b t p a.2 ≤
      (b : ℝ) ^ N * p ^ t * (1 - b * p) := by
  have hq0 : 0 ≤ 1 - b * p := sub_nonneg.mpr hq
  by_cases hl : (level x).val < T + 2
  · let j : Fin (T + 2) := ⟨(level x).val, hl⟩
    let A := univ.filter fun f : Fin N → Fin b => x ∈ path (T + 2) f
    have hs : univ.filter (fun a => endpoint h a = x) ⊆ A ×ˢ {j} := by
      intro a ha
      have he := (mem_filter.mp ha).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [mem_path, ← he]
        rfl
      · exact mem_singleton.mpr (Fin.ext (congrArg (@Fin.val N) (congrArg level he)))
    refine (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => clip_nonneg t hp hq a.2).trans ?_
    rw [sum_product]
    change (∑ _ ∈ A, ∑ i ∈ ({j} : Finset _), clip b t p i) ≤ _
    rw [sum_const, sum_singleton, nsmul_eq_mul, show #A = _ from count_paths x,
      min_eq_left hl.le, Nat.cast_pow]
    calc
      _ ≤ (b : ℝ) ^ (N - j.val) * ((b : ℝ) ^ j.val * p ^ t * (1 - b * p)) := by
        exact mul_le_mul_of_nonneg_left (clip_cap hf hp hp' hq j) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (j.isLt.le.trans h)]
  · have he : ∀ a, endpoint h a ≠ x := by
      intro a hh
      apply hl
      rw [← hh]
      exact a.2.isLt
    simp only [filter_eq_empty_iff.mpr (fun a _ => he a), sum_empty]
    positivity

theorem clipped (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1)
    (Q : Finset (Node b N (T + 2))) :
    value b t (#Q - (full b t : ℝ)) p ≤
      p / (b : ℝ) ^ N * ∑ a with endpoint h a ∉ Q, clip b t p a.2 := by
  have hb := NeZero.pos b
  let g := fun a : (Fin N → Fin b) × Fin (T + 2) => clip b t p a.2
  let c := (b : ℝ) ^ N * p ^ t * (1 - b * p)
  have hh : ∑ a with endpoint h a ∈ Q, g a ≤ #Q * c := by
    have hs : univ.filter (fun a => endpoint h a ∈ Q) ⊆
        univ.filter (fun a => ∃ x ∈ Q, endpoint h a = x) :=
      monotone_filter_right _ fun a _ ha => ⟨_, ha, rfl⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => clip_nonneg t hp hq a.2)).trans ?_
    refine (sum_filter_exists_le Q (fun x a => endpoint h a = x) g
      (fun a => clip_nonneg t hp hq a.2)).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := Q) fun x _ => endpoint_weight h hf hp hp' hq x)
  have ht : ∑ a, g a = (b : ℝ) ^ N * ∑ j : Fin (T + 2), clip b t p j := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : Fin N → Fin b, ∑ j : Fin (T + 2), clip b t p j) = _
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow]
  have hqsum := sum_filter_add_sum_filter_not univ (fun a => endpoint h a ∈ Q) g
  calc
    _ = p / (b : ℝ) ^ N * ((∑ a, g a) - #Q * c) := by
      rw [ht, clip_sum _ _ hf.depth, full_succ, value, mul_pow]
      unfold c
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← hqsum]; linarith) (by positivity)

variable [NeZero N]

/-- A single law attains the affine lower bound at every query set.
It also bounds the actual error probability on the all-zero branch. -/
theorem loss_ge (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hq : b * p ≤ 1)
    (Q : Finset (Node b N (T + 2))) :
    value b t (#Q - (full b t : ℝ)) p ≤
      loss (H b N _) (root b N _) (noise b h p) Q := by
  rw [loss, noise, along_prob]
  refine (clipped h hf hp hp' hq Q).trans (le_add_of_le_of_nonneg ?_
    (ite_nonneg (sub_nonneg.mpr hp') le_rfl))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let P := fun a : (Fin N → Fin b) × Fin (T + 2) => endpoint h a ∉ Q
  refine (sum_le_sum (s := univ.filter P) (fun a _ => clip_le hf hp hp' hq a.2)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => (mask T hp hp' hq).nonneg a.2)
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _, ?_, fun x hx => endpoint_quiet h a ?_⟩
  · refine mem_pattern.mpr ⟨mem_pad.mpr ⟨by simp [root], mem_Iic.mpr ?_⟩,
      mem_path.mp (root_mem _ _)⟩
    exact Fin.zero_le _
  · exact fun he => (mem_filter.mp ha).2 (he.symm ▸ hx)

theorem risk_ge (h : T + 2 ≤ N) (hf : Fits b t T p) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hq : b * p ≤ 1) {Q : Finset (Node b N (T + 2))}
    {δ : (Node b N (T + 2) → F2) → F2} (hc : OnZero Q δ) :
    value b t (#Q - (full b t : ℝ)) p ≤
      risk (H b N _) (root b N _) (noise b h p) δ := by
  have hp1 : p ≤ 1 := by linarith
  refine (loss_ge h hf hp hp1 hq Q).trans
    (loss_le_risk (localStochastic h hp hp1 hq) ?_ hc)
  rw [noise, along, ite_eq_left rfl]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) ?_) (by linarith)
  exact sum_nonneg fun a _ => (mask T hp hp1 hq).nonneg a.2

/-- Randomness can move probes between branches. Only the expected
number of distinct queries on the all-zero branch is charged. -/
theorem randomized {Ω : Type*} [Fintype Ω] (h : T + 2 ≤ N) (hf : Fits b t T p)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hq : b * p ≤ 1)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (Q : Ω → Finset (Node b N (T + 2))) (δ : Ω → (Node b N (T + 2) → F2) → F2)
    (hc : ∀ ω, OnZero (Q ω) (δ ω)) {s : ℝ}
    (hs : ∑ ω, w ω * #(Q ω) ≤ full b t + s) :
    value b t s p ≤ ∑ ω, w ω * risk (H b N _) (root b N _) (noise b h p) (δ ω) := by
  refine le_trans ?_ (sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (risk_ge h hf hp hp' hq (hc ω)) (hw ω))
  have he : ∑ ω, w ω * value b t (#(Q ω) - (full b t : ℝ)) p =
      value b t ((∑ ω, w ω * #(Q ω)) - full b t) p := by
    unfold value
    simp_rw [mul_left_comm (w _) (p ^ _), mul_sub (w _), ← mul_assoc (w _), mul_sub (w _)]
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, hw', ← sum_mul, sum_sub_distrib,
      ← sum_mul, hw', one_mul, one_mul]
  rw [he, value, value]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hq)

end Tree

open BranchCode BranchCode.Blocks
open Filter

/-- Uniform large-distance performance with a budget on the *expected*
number of queries on the all-zero input. The whole law is known to the
algorithm. It may use any finite private randomness and arbitrary work
on every other branch. -/
def Achievable (b c q : ℕ) (p ε : ℝ) : Prop :=
  ∀ u > ε, ∃ d : ℕ, ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (G : Matrix X V F2), G.RowWeightLe (b + 1) → G.ColWeightLe c →
      (∀ D, fiber G 0 D → D.Nonempty → d ≤ #D) →
      ∀ (i : V) ρ, IsLocalStochastic ρ (fun _ => p) →
        ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Q : Ω → Finset X)
          (δ : Ω → (X → F2) → F2), (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
          (∀ ω, OnZero (Q ω) (δ ω)) ∧ ∑ ω, w ω * #(Q ω) ≤ q ∧
          ∑ ω, w ω * risk G i ρ (δ ω) ≤ u

variable {ε : ℝ} {c : ℕ}

theorem value_le (hb : 0 < b) (hc : 2 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hq : b * p < 1) (he : Achievable b c (full b t + r) p ε) :
    value b t r p ≤ ε := by
  by_contra! hlt
  obtain ⟨u, hu, hu'⟩ := exists_between hlt
  obtain ⟨d, hd⟩ := he u hu
  obtain ⟨T, hf⟩ := Tree.Fits.exists t hp (by linarith) hq
  let N := T + 2 + d
  have h : T + 2 ≤ N := Nat.le_add_right _ _
  have : NeZero N := ⟨by omega⟩
  have : NeZero b := ⟨hb.ne'⟩
  obtain ⟨Ω, hΩ, w, Q, δ, hw, hw', hδ, hQ, hg⟩ := hd (H b N (T + 2)) row_width
    (column_width.mono hc) (fun _ h' hn => (show d ≤ N - (T + 2) by omega).trans
      (tail_distance h' hn)) (root b N _) (Tree.noise b h p)
      (Tree.localStochastic h hp (by linarith) hq.le)
  rw [Nat.cast_add] at hQ
  exact hu'.not_ge ((Tree.randomized h hf hp hp' hq.le hw hw' Q δ hδ hQ).trans hg)

/-- **Sharp adaptive all-zero budget.** The limiting uniform error
with this budget is exactly `value`. No extra factor is lost to
integrality of the depth, even between successive complete levels. -/
theorem achievable_iff (hb : 0 < b) (hc : 2 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hs : base b p < 1) (hr : r ≤ b ^ t) :
    Achievable b c (full b t + r) p ε ↔ value b t r p ≤ ε := by
  have hq : b * p < 1 := by
    have h₁ : p ^ 2 ≤ p * (1 - p) := by nlinarith
    have h₂ := Real.le_sqrt_of_sq_le h₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₂.trans
      (show Real.sqrt (p * (1 - p)) ≤ 2 * Real.sqrt (p * (1 - p)) by linarith))
      (Nat.cast_nonneg b)) hs
  refine ⟨value_le hb hc hp hp' hq, fun hε u hu => ?_⟩
  have h₀ : 0 ≤ base b p := by unfold base; positivity
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hs
  obtain ⟨d, ht, hδ⟩ := ((eventually_ge_atTop (t + 2)).and
    (hsmall.eventually_lt_const (sub_pos.mpr (hε.trans_lt hu)))).exists
  refine ⟨d, ?_⟩
  intro V X _ dV _ G hG _ hd i ρ hρ
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hdV : dV = ord.toDecidableEq := Subsingleton.elim _ _
  subst dV
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  obtain ⟨Q, δ, hQ, hc, he⟩ := Search.recovery (i := i) hG hb hp hp' hs.le hr ht
    fun D h hi => hd D h ⟨i, hi⟩
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Q, fun _ => δ, fun _ => zero_le_one,
    by simp, fun _ => hc, by simp only [Fintype.sum_unique, one_mul]; exact_mod_cast hQ, ?_⟩
  simpa only [Fintype.sum_unique, one_mul] using (he ρ hρ).trans
    (le_sub_iff_add_le'.mp ((div_le_self (pow_nonneg h₀ d) (by exact_mod_cast hb)).trans hδ.le))

end SyndromePacking.Quiet
