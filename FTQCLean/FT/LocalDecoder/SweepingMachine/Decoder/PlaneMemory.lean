/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.NoiseModels
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneMachine
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A translation-invariant memory for the toric code with polylogarithmic state

One type of errors of the toric code on the torus `(ℤ/L)²`, with noisy outcomes.

* `IsChunk₂`: chunks as in `Memory.lean`, with diameter at most `32 · 128^k` at the level `k`.
* `hierarchy_of_no_chunk₂`: without a chunk of level `m + 1` the faults have the hierarchy that the
  sweeping machine needs.
* `prob_chunk_le₂`: chunks of level `k` have probability at most `(T+1) L² (2^65 p)^(2^k)`.
* `toric_invariant_memory`: for every `L ≥ 5000` there is an `InvariantMachine`, that is, one
  initial state and one rule for all sites and rounds, without positions and without a clock, with
  at most `2 (log₂ L)²` bits for every site, such that for **every** number `T` of rounds and all
  local stochastic noise of rate `exp(-A)`, `A ≥ 92`, on errors and outcomes the memory fails with
  probability at most `(T+1) L² exp(-A L^(1/7) / 7)`.

## Comparison

N. Selub, A. Bhardwaj and E. Lake, arXiv:2609.11457, theorem on the "stretched-exponential
lifetime", have translation-invariant decoders of the toric code with noisy outcomes, failure
probability `exp(-c L^α)` and polylogarithmic, even `poly(log log L)`, memory; `α > 0` and the
threshold are not specified. Here `α = 1/7 = log 2 / log 128`, the threshold and the machine
(`planeSweeper`) are explicit. The ratio `128` of the scales is not optimized. The numerical
thresholds in that paper are far better than the one proved here. The chunks are those of
S. Bravyi and J. Haah, arXiv:1112.3252 (after P. Gács).

S. Balasubramanian, M. Davydova and E. Lake, arXiv:2412.19803, have an explicit exponent, of order
`(log_3 2) / 34`, for circuit-level noise, with a program that depends on the site and the time.

## Not proved

The other type of errors is corrected by a second copy of the machine, on the dual lattice; the
theorem is about one type. All sites update together, the corrections are added in software, and
the noise ends with the round `T`.
-/

open Finset

namespace LocalDecoder.Sweep

open Memory Memory.Invariant

variable {L T : ℕ}

/-! ### Chunks -/

/-- **Chunks** of a set `E` of points. -/
def IsChunk₂ (E : Finset (Pt₂ L)) : ℕ → Finset (Pt₂ L) → Prop
  | 0, C => ∃ p ∈ E, C = {p}
  | k + 1, C => ∃ A B, IsChunk₂ E k A ∧ IsChunk₂ E k B ∧ Disjoint A B ∧ C = A ∪ B ∧
      ∀ p ∈ C, ∀ q ∈ C, Nr₂ (32 * 128 ^ (k + 1)) p q

variable {E : Finset (Pt₂ L)}

theorem IsChunk₂.near {k : ℕ} {C : Finset (Pt₂ L)} (h : IsChunk₂ E k C) :
    ∀ p ∈ C, ∀ q ∈ C, Nr₂ (32 * 128 ^ k) p q := by
  cases k with
  | zero =>
    obtain ⟨p, -, rfl⟩ := h
    intro q hq r hr
    rw [mem_singleton.1 hq, mem_singleton.1 hr]
    exact nr₂_refl _ _
  | succ k =>
    obtain ⟨A, B, -, -, -, -, h⟩ := h
    exact h

theorem IsChunk₂.card {k : ℕ} {C : Finset (Pt₂ L)} (h : IsChunk₂ E k C) : #C = 2 ^ k := by
  induction k generalizing C with
  | zero => obtain ⟨p, -, rfl⟩ := h; simp
  | succ k ih =>
    obtain ⟨A, B, hA, hB, hd, rfl, -⟩ := h
    rw [card_union_of_disjoint hd, ih hA, ih hB, pow_succ]
    ring

theorem IsChunk₂.subset {k : ℕ} {C : Finset (Pt₂ L)} (h : IsChunk₂ E k C) : C ⊆ E := by
  induction k generalizing C with
  | zero => obtain ⟨p, hp, rfl⟩ := h; exact singleton_subset_iff.2 hp
  | succ k ih =>
    obtain ⟨A, B, hA, hB, -, rfl, -⟩ := h
    exact union_subset (ih hA) (ih hB)

theorem IsChunk₂.mono {E' : Finset (Pt₂ L)} (hE : E ⊆ E') {k : ℕ} {C : Finset (Pt₂ L)}
    (h : IsChunk₂ E k C) : IsChunk₂ E' k C := by
  induction k generalizing C with
  | zero => obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, hE hp, rfl⟩
  | succ k ih =>
    obtain ⟨A, B, hA, hB, hd, hC, hn⟩ := h
    exact ⟨A, B, ih hA, ih hB, hd, hC, hn⟩

open Classical in
/-- The points in chunks of level `k`. -/
noncomputable def chunkPoints₂ (E : Finset (Pt₂ L)) (k : ℕ) : Finset (Pt₂ L) :=
  E.filter fun p => ∃ C, IsChunk₂ E k C ∧ p ∈ C

theorem mem_chunkPoints₂ {k : ℕ} {p : Pt₂ L} :
    p ∈ chunkPoints₂ E k ↔ p ∈ E ∧ ∃ C, IsChunk₂ E k C ∧ p ∈ C := by
  classical
  exact mem_filter

theorem chunkPoints_zero₂ : chunkPoints₂ E 0 = E := by
  classical
  exact filter_true_of_mem fun p hp => ⟨{p}, ⟨p, hp, rfl⟩, mem_singleton_self p⟩

/-- **Without large chunks there is a hierarchy of isolated points.** -/
theorem hierarchy_of_no_chunk₂ {m : ℕ} (h : ∀ C, ¬ IsChunk₂ E (m + 1) C) :
    Hierarchy₂ (chunkPoints₂ E) m where
  isolated k _ u hu hu' v hv huv := by
    obtain ⟨huE, C, hC, huC⟩ := mem_chunkPoints₂.1 hu
    obtain ⟨-, C', hC', hvC'⟩ := mem_chunkPoints₂.1 hv
    by_cases hd : Disjoint C C'
    · -- the two chunks form a larger one
      suffices hbig : IsChunk₂ E (k + 1) (C ∪ C') from
        absurd (mem_chunkPoints₂.2 ⟨huE, C ∪ C', hbig, mem_union_left _ huC⟩) hu'
      refine ⟨C, C', hC, hC', hd, rfl, ?_⟩
      have hcross : ∀ p ∈ C, ∀ q ∈ C', Nr₂ (32 * 128 ^ (k + 1)) p q := fun p hp q hq =>
        (((hC.near p hp u huC).trans huv).trans (hC'.near v hvC' q hq)).mono
          (by rw [pow_succ]; omega)
      have hpow : 32 * 128 ^ k ≤ 32 * 128 ^ (k + 1) := by rw [pow_succ]; omega
      intro p hp q hq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · exact (hC.near p hp q hq).mono hpow
      · exact hcross p hp q hq
      · exact (hcross q hq p hp).symm
      · exact (hC'.near p hp q hq).mono hpow
    · obtain ⟨c, hc, hc'⟩ := not_disjoint_iff.1 hd
      exact ((hC.near u huC c hc).trans (hC'.near c hc' v hvC')).mono (by omega)
  sub k _ p hp := by
    obtain ⟨hpE, C, ⟨A, B, hA, hB, -, rfl, -⟩, hpC⟩ := mem_chunkPoints₂.1 hp
    rcases mem_union.1 hpC with h1 | h1
    · exact mem_chunkPoints₂.2 ⟨hpE, A, hA, h1⟩
    · exact mem_chunkPoints₂.2 ⟨hpE, B, hB, h1⟩
  final := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, C, hC, -⟩ := mem_chunkPoints₂.1 hp
    exact h C hC

/-! ### The number of chunks -/

section Count

theorem cast_toNat_add {k : ℤ} {ρ : ℕ} (hk : |k| ≤ ρ) :
    (((k + ρ).toNat : ℕ) : ZMod L) = (k : ZMod L) + (ρ : ZMod L) := by
  rw [abs_le] at hk
  have h5 : (((k + ρ).toNat : ℕ) : ℤ) = k + ρ := Int.toNat_of_nonneg (by omega)
  have h6 : ((((k + ρ).toNat : ℕ) : ℤ) : ZMod L) = ((k + ρ : ℤ) : ZMod L) := congrArg _ h5
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h6
  exact h6

open Classical in
/-- The points of `E` within distance `ρ` of `p` are at most `(2ρ+1)³`. -/
theorem card_near_le₂ (E : Finset (Pt₂ L)) (ρ : ℕ) (p : Pt₂ L) :
    #(E.filter fun q => Nr₂ ρ p q) ≤ (2 * ρ + 1) ^ 3 := by
  have h : (E.filter fun q => Nr₂ ρ p q) ⊆
      (range (2 * ρ + 1) ×ˢ range (2 * ρ + 1) ×ˢ range (2 * ρ + 1)).image
      fun a => ((p.1 + a.1 - ρ, p.2.1 + (a.2.1 : ZMod L) - (ρ : ZMod L),
        p.2.2 + (a.2.2 : ZMod L) - (ρ : ZMod L)) : Pt₂ L) := by
    intro q hq
    obtain ⟨h1, h2, ⟨k, hk, h3⟩, l, hl, h4⟩ := (mem_filter.1 hq).2
    have hk' := abs_le.1 hk
    have hl' := abs_le.1 hl
    refine mem_image.2 ⟨(q.1 + ρ - p.1, (k + ρ).toNat, (l + ρ).toNat), mem_product.2
      ⟨mem_range.2 (by simp only; omega), mem_product.2 ⟨mem_range.2 (by simp only; omega),
        mem_range.2 (by simp only; omega)⟩⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp only; omega
    · simp only [cast_toNat_add hk, h3]
      ring
    · simp only [cast_toNat_add hl, h4]
      ring
  refine (card_le_card h).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_product, card_range]
  ring

theorem chunk_arith₂ {x c b Q k : ℕ} (h1 : x * 2 ^ (21 * k + 63) ≤ c * (b * 2 ^ Q))
    (h2 : b ≤ 2 ^ (21 * k + 42)) (h3 : c * 2 ^ (21 * k + 63) ≤ 2 ^ Q) :
    x * 2 ^ (21 * (k + 1) + 63) ≤ 2 ^ (Q + Q) := by
  have e1 : 2 ^ (21 * k + 63) = 2 ^ (21 * k + 42) * 2 ^ 21 := by rw [← pow_add]
  have e2 : 2 ^ (21 * (k + 1) + 63) = 2 ^ (21 * k + 42) * 2 ^ 21 * 2 ^ 21 := by
    rw [← pow_add, ← pow_add, show 21 * (k + 1) + 63 = 21 * k + 42 + 21 + 21 by ring]
  rw [e1] at h1 h3
  rw [e2, pow_add 2 Q Q]
  generalize 2 ^ (21 * k + 42) = u at *
  generalize 2 ^ Q = v at *
  generalize 2 ^ 21 = y at *
  calc x * (u * y * y) = x * (u * y) * y := by ring
    _ ≤ c * (b * v) * y := Nat.mul_le_mul_right _ h1
    _ ≤ c * (u * v) * y := by gcongr
    _ = c * (u * y) * v := by ring
    _ ≤ v * v := Nat.mul_le_mul_right _ h3

open Classical in
/-- **At most `2^(63 · 2^k)` chunks of level `k` contain a given point.** -/
theorem card_chunks_mem_le₂ (E : Finset (Pt₂ L)) (k : ℕ) : ∀ p : Pt₂ L,
    #(E.powerset.filter fun C => IsChunk₂ E k C ∧ p ∈ C) * 2 ^ (21 * k + 63) ≤
      2 ^ (63 * 2 ^ k) := by
  induction k with
  | zero =>
    intro p
    have h : #(E.powerset.filter fun C => IsChunk₂ E 0 C ∧ p ∈ C) ≤ 1 := by
      refine card_le_one.2 fun C hC C' hC' => ?_
      obtain ⟨-, ⟨q, -, rfl⟩, hq⟩ := mem_filter.1 hC
      obtain ⟨-, ⟨q', -, rfl⟩, hq'⟩ := mem_filter.1 hC'
      rw [← mem_singleton.1 hq, ← mem_singleton.1 hq']
    simpa using h
  | succ k ih =>
    intro p
    set ch : Pt₂ L → Finset (Finset (Pt₂ L)) := fun p =>
      E.powerset.filter fun C => IsChunk₂ E k C ∧ p ∈ C with hch
    set ball := E.filter fun q => Nr₂ (32 * 128 ^ (k + 1)) p q with hball
    have hsub : (E.powerset.filter fun C => IsChunk₂ E (k + 1) C ∧ p ∈ C) ⊆
        (ch p).biUnion fun A => ball.biUnion fun q => (ch q).image fun B => A ∪ B := by
      intro C hC
      obtain ⟨hCE, ⟨A, B, hA, hB, -, rfl, hn⟩, hpC⟩ := mem_filter.1 hC
      have key : ∀ A B : Finset (Pt₂ L), IsChunk₂ E k A → IsChunk₂ E k B → p ∈ A →
          (∀ q ∈ B, Nr₂ (32 * 128 ^ (k + 1)) p q) → A ∪ B ∈
            (ch p).biUnion fun A => ball.biUnion fun q => (ch q).image fun B => A ∪ B := by
        intro A B hA hB hpA hq
        have hBne : B.Nonempty := card_pos.1 (by rw [hB.card]; positivity)
        obtain ⟨q, hqB⟩ := hBne
        exact mem_biUnion.2 ⟨A, mem_filter.2 ⟨mem_powerset.2 hA.subset, hA, hpA⟩, mem_biUnion.2
          ⟨q, mem_filter.2 ⟨hB.subset hqB, hq q hqB⟩, mem_image.2
            ⟨B, mem_filter.2 ⟨mem_powerset.2 hB.subset, hB, hqB⟩, rfl⟩⟩⟩
      rcases mem_union.1 hpC with h1 | h1
      · exact key A B hA hB h1 fun q hq => hn p hpC q (mem_union_right _ hq)
      · rw [union_comm]
        exact key B A hB hA h1 fun q hq => hn p hpC q (mem_union_left _ hq)
    have hball2 : #ball ≤ 2 ^ (21 * k + 42) := by
      refine (card_near_le₂ E _ p).trans ?_
      have h1 : 2 * (32 * 128 ^ (k + 1)) + 1 ≤ 2 ^ (7 * k + 14) := by
        have h2 : (128 : ℕ) ^ k = 2 ^ (7 * k) := by rw [pow_mul]; norm_num
        have h3 : 1 ≤ 2 ^ (7 * k) := Nat.one_le_two_pow
        rw [pow_succ, h2, pow_add]
        omega
      calc _ ≤ (2 ^ (7 * k + 14)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = _ := by rw [← pow_mul]; congr 1; ring
    -- the bound for one point of the ball
    obtain ⟨Q, hQ⟩ : ∃ Q, 63 * 2 ^ k = Q := ⟨_, rfl⟩
    have h1 : ∀ q, #(ch q) * 2 ^ (21 * k + 63) ≤ 2 ^ Q := fun q => hQ ▸ ih q
    have h2 : #((ch p).biUnion fun A => ball.biUnion fun q => (ch q).image fun B => A ∪ B) *
        2 ^ (21 * k + 63) ≤ #(ch p) * (#ball * 2 ^ Q) := by
      calc _ ≤ (∑ A ∈ ch p, ∑ q ∈ ball, #(ch q)) * 2 ^ (21 * k + 63) :=
            Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun A _ =>
              card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)))
        _ = #(ch p) * ∑ q ∈ ball, #(ch q) * 2 ^ (21 * k + 63) := by
            rw [sum_const, smul_eq_mul, mul_assoc, sum_mul]
        _ ≤ #(ch p) * ∑ _q ∈ ball, 2 ^ Q :=
            Nat.mul_le_mul_left _ (sum_le_sum fun q _ => h1 q)
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h3 : 63 * 2 ^ (k + 1) = Q + Q := by rw [pow_succ, ← hQ]; ring
    rw [h3]
    exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (chunk_arith₂ h2 hball2 (h1 p))

open Classical in
/-- The number of chunks of level `k`. -/
theorem card_chunks_le₂ (E : Finset (Pt₂ L)) (k : ℕ) :
    #(E.powerset.filter fun C => IsChunk₂ E k C) ≤ #E * 2 ^ (63 * 2 ^ k) := by
  have hsub : (E.powerset.filter fun C => IsChunk₂ E k C) ⊆
      E.biUnion fun p => E.powerset.filter fun C => IsChunk₂ E k C ∧ p ∈ C := by
    intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    obtain ⟨p, hp⟩ : C.Nonempty := card_pos.1 (by rw [h2.card]; positivity)
    exact mem_biUnion.2 ⟨p, h2.subset hp, mem_filter.2 ⟨h1, h2, hp⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun p _ => (Nat.le_mul_of_pos_right _ (by positivity)).trans
    (card_chunks_mem_le₂ E k p)

end Count

/-! ### Probabilities -/

/-- The point of a fault. -/
def point₂ : Fault 2 L T → Pt₂ L
  | .inl (e, s) => (s, e.1 0, e.1 1)
  | .inr (x, s) => (s, x 0, x 1)

theorem on_faults₂ {Φ : Finset (Fault 2 L T)} {p : Pt₂ L}
    (h : (faultChain (F2.indicator Φ)).On p) : p ∈ Φ.image point₂ := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  obtain ⟨t, x, y⟩ := p
  have hdata : ∀ i, errAt (F2.indicator Φ) t (![x, y], i) = 1 → (t, x, y) ∈ Φ.image point₂ := by
    intro i h
    unfold errAt at h
    split_ifs at h with ht
    · refine mem_image.2 ⟨.inl ((![x, y], i), ⟨t, ht⟩), ?_, rfl⟩
      by_contra hn
      exact h01 ((ite_eq_right hn).symm.trans h)
    · exact absurd h h01
  rcases h with h | h | h
  · exact hdata 0 h
  · exact hdata 1 h
  · change flipAt (F2.indicator Φ) t ![x, y] = 1 at h
    unfold flipAt at h
    split_ifs at h with ht
    · refine mem_image.2 ⟨.inr (![x, y], ⟨t, ht⟩), ?_, rfl⟩
      by_contra hn
      exact h01 ((ite_eq_right hn).symm.trans h)
    · exact absurd h h01

theorem point_le₂ (f : Fault 2 L T) : (point₂ f).1 ≤ T := by
  rcases f with ⟨e, s⟩ | ⟨x, s⟩
  · exact Nat.lt_succ_iff.1 s.isLt
  · exact s.isLt.le

/-- The kind of a fault: the direction of an edge, or a wrong outcome. -/
def kind : Fault 2 L T → Option (Fin 2)
  | .inl (e, _) => some e.2
  | .inr _ => none

/-- A fault is determined by its point and its kind. -/
theorem eq_of_point_kind {f g : Fault 2 L T} (h : point₂ f = point₂ g) (h' : kind f = kind g) :
    f = g := by
  have hx : ∀ x y : Site 2 L, x 0 = y 0 → x 1 = y 1 → x = y := fun x y h h' => by
    funext i; fin_cases i
    · exact h
    · exact h'
  rcases f with ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ <;> rcases g with ⟨⟨y, j⟩, s'⟩ | ⟨y, s'⟩
  · obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
    obtain rfl : i = j := Option.some.inj h'
    rw [hx x y h7 h8, Fin.ext h5]
  · exact absurd h' (Option.some_ne_none _)
  · exact absurd h'.symm (Option.some_ne_none _)
  · obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
    rw [hx x y h7 h8, Fin.ext h5]

variable [NeZero L]

open Classical in
/-- **Large chunks are rare.** -/
theorem prob_chunk_le₂ {w : Finset (Fault 2 L T) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) (k : ℕ) :
    ∑ Φ with ∃ C, IsChunk₂ (Φ.image point₂) k C, w Φ ≤
      (T + 1) * L ^ 2 * (2 ^ 65 * p) ^ (2 ^ k) := by
  set U : Finset (Pt₂ L) := range (T + 1) ×ˢ univ with hU
  have hUsub : ∀ Φ : Finset (Fault 2 L T), Φ.image point₂ ⊆ U := fun Φ q hq => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (point_le₂ f)), mem_univ _⟩
  set 𝒞 := U.powerset.filter fun C => IsChunk₂ U k C with h𝒞
  set supp : Fault 2 L T → Finset (Pt₂ L) := fun f => {point₂ f} with hsupp
  have hone : ∀ C ∈ 𝒞, ∑ Φ with C ⊆ Φ.biUnion supp, w Φ ≤ (3 * p) ^ (2 ^ k) := by
    intro C hC
    refine h.sum_superset_eventFaultPath_le supp (m := 1) (fun _ => (card_singleton _).le)
      (by positivity) (fun l => ?_) C (by rw [(mem_filter.1 hC).2.card]; omega)
    have h1 : #(univ.filter fun f => l ∈ supp f) ≤ 3 := by
      have h0 : Fintype.card (Option (Fin 2)) = 3 := by simp
      rw [← h0, ← Finset.card_univ]
      refine card_le_card_of_injOn kind (fun _ _ => mem_univ _) fun f hf g hg hfg => ?_
      have h2 := mem_singleton.1 (mem_filter.1 hf).2
      have h3 := mem_singleton.1 (mem_filter.1 hg).2
      exact eq_of_point_kind (h2.symm.trans h3) hfg
    rw [sum_const, nsmul_eq_mul]
    have h2 : (#(univ.filter fun f => l ∈ supp f) : ℝ) ≤ 3 := by exact_mod_cast h1
    gcongr
  have hcover : (univ.filter fun Φ : Finset (Fault 2 L T) =>
      ∃ C, IsChunk₂ (Φ.image point₂) k C) ⊆
        𝒞.biUnion fun C => univ.filter fun Φ => C ⊆ Φ.biUnion supp := by
    intro Φ hΦ
    obtain ⟨C, hC⟩ := (mem_filter.1 hΦ).2
    refine mem_biUnion.2 ⟨C, mem_filter.2 ⟨mem_powerset.2 (hC.subset.trans (hUsub Φ)),
      hC.mono (hUsub Φ)⟩, mem_filter.2 ⟨mem_univ _, fun q hq => ?_⟩⟩
    obtain ⟨f, hf, rfl⟩ := mem_image.1 (hC.subset hq)
    exact mem_biUnion.2 ⟨f, hf, mem_singleton_self _⟩
  have hcard : (#𝒞 : ℝ) ≤ (T + 1) * L ^ 2 * (2 ^ 63) ^ (2 ^ k) := by
    have h1 := card_chunks_le₂ U k
    have h2 : #U = (T + 1) * L ^ 2 := by
      rw [hU, card_product, card_range, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    rw [h2, pow_mul] at h1
    exact_mod_cast h1
  calc ∑ Φ with ∃ C, IsChunk₂ (Φ.image point₂) k C, w Φ
      ≤ ∑ Φ ∈ 𝒞.biUnion fun C => univ.filter fun Φ => C ⊆ Φ.biUnion supp, w Φ :=
        sum_le_sum_of_subset_of_nonneg hcover fun Φ _ _ => h.nonneg Φ
    _ ≤ ∑ C ∈ 𝒞, ∑ Φ with C ⊆ Φ.biUnion supp, w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ h.nonneg
    _ ≤ ∑ _C ∈ 𝒞, (3 * p) ^ (2 ^ k) := sum_le_sum hone
    _ = #𝒞 * (3 * p) ^ (2 ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (T + 1) * L ^ 2 * (2 ^ 63) ^ (2 ^ k) * (3 * p) ^ (2 ^ k) := by gcongr
    _ = (T + 1) * L ^ 2 * (2 ^ 63 * 3 * p) ^ (2 ^ k) := by
        rw [mul_assoc, ← mul_pow, ← mul_assoc ((2 : ℝ) ^ 63)]
    _ ≤ (T + 1) * L ^ 2 * (2 ^ 65 * p) ^ (2 ^ k) := by
        have e : (2 : ℝ) ^ 65 = 2 ^ 63 * 4 := by rw [pow_add 2 63 2]; norm_num
        have h1 : (2 : ℝ) ^ 63 * 3 * p ≤ 2 ^ 65 * p := by
          rw [e]
          have : (0 : ℝ) ≤ 2 ^ 63 * p := by positivity
          linarith
        gcongr

open Classical in
/-- **The sweeping machine as a memory.** For `5000 · 128^m ≤ L`, every `T` and all local stochastic
noise of rate `p`, the memory fails with probability at most `(T+1) L² (2^65 p)^(2^(m+1))`. -/
theorem prob_planeSweeper_fails_le {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {w : Finset (Fault 2 L T) → ℝ} {p : ℝ} (h : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) :
    ∑ Φ with RunFails (planeSweeper m) (2000 * 128 ^ m + 30) (F2.indicator Φ), w Φ ≤
      (T + 1) * L ^ 2 * (2 ^ 65 * p) ^ (2 ^ (m + 1)) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (prob_chunk_le₂ h hp (m + 1))
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hno
  push Not at hno
  refine planeSweeper_corrects hL (hierarchy_of_no_chunk₂ hno) (fun q hq => ?_) (fun q hq => ?_)
    (mem_filter.1 hΦ).2
  · rw [chunkPoints_zero₂]; exact on_faults₂ hq
  · rw [chunkPoints_zero₂] at hq
    obtain ⟨f, -, rfl⟩ := mem_image.1 hq
    exact point_le₂ f

open Classical in
/-- **A translation-invariant memory for the toric code, with polylogarithmic state and exponent
`1/7`.** For every `L ≥ 5000` there is one machine without positions and without a clock, with at
most `2 (log₂ L)²` bits for every site and latency at most `L`, such that for every number `T` of
rounds and all local stochastic noise of rate `exp(-A)`, `A ≥ 92`, on errors of one type and on
outcomes, the memory on the torus `(ℤ/L)²` fails with probability at most
`(T+1) L² exp(-A L^(1/7) / 7)`. -/
theorem toric_invariant_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 92 ≤ A → ∀ w : Finset (Fault 2 L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤
            (T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 7)) := by
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self 128 hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4 : L < 5000 * 128 ^ (m + 1) := by omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, ?_, by omega,
    fun T A hA w h => ?_⟩
  · -- the memory
    rw [card_planeState]
    set l := Nat.log 2 L with hl
    have hpow : (128 : ℕ) ^ m = 2 ^ (7 * m) := by rw [pow_mul]; norm_num
    have h5 : 2 ^ (7 * m + 12) ≤ L := by rw [pow_add, ← hpow]; omega
    have h6 : 7 * m + 12 ≤ l := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h5
    have h7 : bound₂ m + 2 ≤ 2 ^ (7 * m + 10) := by
      rw [pow_add, ← hpow]; unfold bound₂; omega
    have h8 : 2 * (bound₂ m + 1) + 1 ≤ 2 ^ (7 * m + 11) := by
      have e : 2 ^ (7 * m + 11) = 2 ^ (7 * m + 10) * 2 := pow_succ 2 (7 * m + 10)
      omega
    have h9 : bound₂ m + 1 ≤ 2 ^ (7 * m + 10) := by omega
    calc (64 * (bound₂ m + 1) ^ 7 * (2 * (bound₂ m + 1) + 1) * (bound₂ m + 2) ^ 2) ^ (m + 1) * 2
        ≤ (2 ^ 6 * (2 ^ (7 * m + 10)) ^ 7 * 2 ^ (7 * m + 11) * (2 ^ (7 * m + 10)) ^ 2) ^ (m + 1) *
            2 := by gcongr; norm_num
      _ = 2 ^ ((6 + (7 * m + 10) * 7 + (7 * m + 11) + (7 * m + 10) * 2) * (m + 1) + 1) := by
          generalize 7 * m + 10 = u
          generalize 7 * m + 11 = v
          have e : 2 ^ 6 * (2 ^ u) ^ 7 * 2 ^ v * (2 ^ u) ^ 2 = 2 ^ (6 + u * 7 + v + u * 2) := by
            rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]
          rw [e, ← pow_mul, ← pow_succ]
      _ ≤ 2 ^ (2 * l ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h10 : (7 * m + 12) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h6 2
          nlinarith
  · -- the failure probability
    refine (prob_planeSweeper_fails_le h2 h (Real.exp_nonneg _)).trans ?_
    have h5 : (2 : ℝ) ^ 65 * Real.exp (-A) ≤ Real.exp (-(A / 2)) := by
      have h6 : (2 : ℝ) ^ 65 ≤ Real.exp 46 := by
        have h7 : (2.718 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        calc (2 : ℝ) ^ 65 ≤ 2.718 ^ 46 := by norm_num
          _ ≤ Real.exp 1 ^ 46 := by gcongr
          _ = Real.exp 46 := by rw [← Real.exp_natCast_mul]; norm_num
      calc (2 : ℝ) ^ 65 * Real.exp (-A) ≤ Real.exp (A / 2) * Real.exp (-A) := by
            gcongr
            exact h6.trans (Real.exp_le_exp.2 (by linarith))
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h6 : (L : ℝ) ^ ((1 : ℝ) / 7) ≤ 7 * 2 ^ m := by
      have h7 : (L : ℝ) ≤ (7 * 2 ^ m) ^ (7 : ℕ) := by
        have h8 : (L : ℝ) ≤ 5000 * 128 ^ (m + 1) := by exact_mod_cast h4.le
        have h9 : ((7 : ℝ) * 2 ^ m) ^ (7 : ℕ) = 823543 * 128 ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m 7, pow_mul]; norm_num
        rw [h9]
        rw [pow_succ] at h8
        have : (0 : ℝ) < 128 ^ m := by positivity
        linarith
      calc (L : ℝ) ^ ((1 : ℝ) / 7) ≤ ((7 * 2 ^ m) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h7 (by norm_num)
        _ = 7 * 2 ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    calc (T + 1) * (L : ℝ) ^ 2 * (2 ^ 65 * Real.exp (-A)) ^ (2 ^ (m + 1))
        ≤ (T + 1) * L ^ 2 * Real.exp (-(A / 2)) ^ (2 ^ (m + 1)) := by gcongr
      _ = (T + 1) * L ^ 2 * Real.exp (-(A * 2 ^ m)) := by
          rw [← Real.exp_natCast_mul]
          congr 2
          push_cast
          ring
      _ ≤ _ := by
          have h7 : A * (L : ℝ) ^ ((1 : ℝ) / 7) / 7 ≤ A * 2 ^ m := by nlinarith
          gcongr

end LocalDecoder.Sweep
