/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.NoiseModels
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Machine
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A translation-invariant memory with polylogarithmic state and an explicit exponent

The repetition code on a ring of `L` sites with noisy outcomes.

* `IsChunk`: a chunk of level `0` is a fault, and a chunk of level `k + 1` is the union of two
  disjoint chunks of level `k` with diameter at most `4 · 64^(k+1)`. It has `2^(k+1)` points.
* `hierarchy_of_no_chunk`: without a chunk of level `m + 1` the faults have the hierarchy that the
  sweeping machine needs.
* `prob_chunk_le`: chunks of level `k` have probability at most `(T+1) L (2^33 p)^(2^k)`.
* `polylog_invariant_memory`: for every `L ≥ 248` there is an `InvariantMachine`, that is, one
  initial state and one rule for all sites and rounds, without positions and without a clock, with
  at most `(log₂ L)²` bits for every site, such that for **every** number `T` of rounds and all
  local stochastic noise of rate `exp(-A)`, `A ≥ 46`, on errors and outcomes the memory fails with
  probability at most `(T+1) L exp(-A L^(1/6) / 6)`.

## Comparison

E. Lake, arXiv:2510.08056, and N. Selub, A. Bhardwaj and E. Lake, arXiv:2609.11457, have local
decoders with failure probability `exp(-c L^β)` for some `β > 0` that is not specified, also in two
dimensions; those of the second paper are translation invariant and have fewer bits. Here `β = 1/6`
is explicit, and so are the threshold and the machine (`sweeper`), but only for the repetition code,
that is, for one type of errors in one dimension. The chunks are those of S. Bravyi and J. Haah,
arXiv:1112.3252 (after P. Gács). The value `1/6 = log 2 / log 64` comes from the ratio `64` of the
scales, which is not optimized.
-/

open Finset

namespace LocalDecoder.Sweep

open Memory Memory.Invariant

variable {L T : ℕ}

/-! ### Chunks -/

/-- **Chunks** of a set `E` of points. -/
def IsChunk (E : Finset (Pt L)) : ℕ → Finset (Pt L) → Prop
  | 0, C => ∃ p ∈ E, C = {p}
  | k + 1, C => ∃ A B, IsChunk E k A ∧ IsChunk E k B ∧ Disjoint A B ∧ C = A ∪ B ∧
      ∀ p ∈ C, ∀ q ∈ C, Nr (4 * 64 ^ (k + 1)) p q

variable {E : Finset (Pt L)}

theorem IsChunk.near {k : ℕ} {C : Finset (Pt L)} (h : IsChunk E k C) :
    ∀ p ∈ C, ∀ q ∈ C, Nr (4 * 64 ^ k) p q := by
  cases k with
  | zero =>
    obtain ⟨p, -, rfl⟩ := h
    intro q hq r hr
    rw [mem_singleton.1 hq, mem_singleton.1 hr]
    exact nr_refl _ _
  | succ k =>
    obtain ⟨A, B, -, -, -, -, h⟩ := h
    exact h

theorem IsChunk.card {k : ℕ} {C : Finset (Pt L)} (h : IsChunk E k C) : #C = 2 ^ k := by
  induction k generalizing C with
  | zero => obtain ⟨p, -, rfl⟩ := h; simp
  | succ k ih =>
    obtain ⟨A, B, hA, hB, hd, rfl, -⟩ := h
    rw [card_union_of_disjoint hd, ih hA, ih hB, pow_succ]
    ring

theorem IsChunk.subset {k : ℕ} {C : Finset (Pt L)} (h : IsChunk E k C) : C ⊆ E := by
  induction k generalizing C with
  | zero => obtain ⟨p, hp, rfl⟩ := h; exact singleton_subset_iff.2 hp
  | succ k ih =>
    obtain ⟨A, B, hA, hB, -, rfl, -⟩ := h
    exact union_subset (ih hA) (ih hB)

theorem IsChunk.mono {E' : Finset (Pt L)} (hE : E ⊆ E') {k : ℕ} {C : Finset (Pt L)}
    (h : IsChunk E k C) : IsChunk E' k C := by
  induction k generalizing C with
  | zero => obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, hE hp, rfl⟩
  | succ k ih =>
    obtain ⟨A, B, hA, hB, hd, hC, hn⟩ := h
    exact ⟨A, B, ih hA, ih hB, hd, hC, hn⟩

open Classical in
/-- The points in chunks of level `k`. -/
noncomputable def chunkPoints (E : Finset (Pt L)) (k : ℕ) : Finset (Pt L) :=
  E.filter fun p => ∃ C, IsChunk E k C ∧ p ∈ C

theorem mem_chunkPoints {k : ℕ} {p : Pt L} :
    p ∈ chunkPoints E k ↔ p ∈ E ∧ ∃ C, IsChunk E k C ∧ p ∈ C := by
  classical
  exact mem_filter

theorem chunkPoints_zero : chunkPoints E 0 = E := by
  classical
  exact filter_true_of_mem fun p hp => ⟨{p}, ⟨p, hp, rfl⟩, mem_singleton_self p⟩

/-- **Without large chunks there is a hierarchy of isolated points.** -/
theorem hierarchy_of_no_chunk {m : ℕ} (h : ∀ C, ¬ IsChunk E (m + 1) C) :
    Hierarchy (chunkPoints E) m where
  isolated k _ u hu hu' v hv huv := by
    obtain ⟨huE, C, hC, huC⟩ := mem_chunkPoints.1 hu
    obtain ⟨-, C', hC', hvC'⟩ := mem_chunkPoints.1 hv
    by_cases hd : Disjoint C C'
    · -- the two chunks form a larger one
      suffices hbig : IsChunk E (k + 1) (C ∪ C') from
        absurd (mem_chunkPoints.2 ⟨huE, C ∪ C', hbig, mem_union_left _ huC⟩) hu'
      refine ⟨C, C', hC, hC', hd, rfl, ?_⟩
      have hcross : ∀ p ∈ C, ∀ q ∈ C', Nr (4 * 64 ^ (k + 1)) p q := fun p hp q hq =>
        (((hC.near p hp u huC).trans huv).trans (hC'.near v hvC' q hq)).mono
          (by rw [pow_succ]; omega)
      have hpow : 4 * 64 ^ k ≤ 4 * 64 ^ (k + 1) := by rw [pow_succ]; omega
      intro p hp q hq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · exact (hC.near p hp q hq).mono hpow
      · exact hcross p hp q hq
      · exact (hcross q hq p hp).symm
      · exact (hC'.near p hp q hq).mono hpow
    · obtain ⟨c, hc, hc'⟩ := not_disjoint_iff.1 hd
      exact ((hC.near u huC c hc).trans (hC'.near c hc' v hvC')).mono (by omega)
  sub k _ p hp := by
    obtain ⟨hpE, C, ⟨A, B, hA, hB, -, rfl, -⟩, hpC⟩ := mem_chunkPoints.1 hp
    rcases mem_union.1 hpC with h1 | h1
    · exact mem_chunkPoints.2 ⟨hpE, A, hA, h1⟩
    · exact mem_chunkPoints.2 ⟨hpE, B, hB, h1⟩
  final := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, C, hC, -⟩ := mem_chunkPoints.1 hp
    exact h C hC

/-! ### The number of chunks -/

section Count

open Classical in
/-- The points of `E` within distance `ρ` of `p` are at most `(2ρ+1)²`. -/
theorem card_near_le (E : Finset (Pt L)) (ρ : ℕ) (p : Pt L) :
    #(E.filter fun q => Nr ρ p q) ≤ (2 * ρ + 1) ^ 2 := by
  have h : (E.filter fun q => Nr ρ p q) ⊆ (range (2 * ρ + 1) ×ˢ range (2 * ρ + 1)).image
      fun a => ((p.1 + a.1 - ρ, p.2 + (a.2 : ZMod L) - (ρ : ZMod L)) : Pt L) := by
    intro q hq
    obtain ⟨h1, h2, k, hk, h3⟩ := (mem_filter.1 hq).2
    rw [abs_le] at hk
    refine mem_image.2 ⟨(q.1 + ρ - p.1, (k + ρ).toNat), mem_product.2
      ⟨mem_range.2 (by simp only; omega), mem_range.2 (by simp only; omega)⟩, Prod.ext ?_ ?_⟩
    · simp only; omega
    · have h4 : (((k + ρ).toNat : ℕ) : ZMod L) = (k : ZMod L) + (ρ : ZMod L) := by
        have h5 : (((k + ρ).toNat : ℕ) : ℤ) = k + ρ := Int.toNat_of_nonneg (by omega)
        have h6 : ((((k + ρ).toNat : ℕ) : ℤ) : ZMod L) = ((k + ρ : ℤ) : ZMod L) :=
          congrArg _ h5
        rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h6
        exact h6
      simp only [h4, h3]
      ring
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_product, card_range, sq]

theorem chunk_arith {x c b Q k : ℕ} (h1 : x * 2 ^ (12 * k + 32) ≤ c * (b * 2 ^ Q))
    (h2 : b ≤ 2 ^ (12 * k + 20)) (h3 : c * 2 ^ (12 * k + 32) ≤ 2 ^ Q) :
    x * 2 ^ (12 * (k + 1) + 32) ≤ 2 ^ (Q + Q) := by
  have e1 : 2 ^ (12 * k + 32) = 2 ^ (12 * k + 20) * 2 ^ 12 := by rw [← pow_add]
  have e2 : 2 ^ (12 * (k + 1) + 32) = 2 ^ (12 * k + 20) * 2 ^ 12 * 2 ^ 12 := by
    rw [← pow_add, ← pow_add, show 12 * (k + 1) + 32 = 12 * k + 20 + 12 + 12 by ring]
  rw [e1] at h1 h3
  rw [e2, pow_add 2 Q Q]
  generalize 2 ^ (12 * k + 20) = u at *
  generalize 2 ^ Q = v at *
  generalize 2 ^ 12 = y at *
  calc x * (u * y * y) = x * (u * y) * y := by ring
    _ ≤ c * (b * v) * y := Nat.mul_le_mul_right _ h1
    _ ≤ c * (u * v) * y := by gcongr
    _ = c * (u * y) * v := by ring
    _ ≤ v * v := Nat.mul_le_mul_right _ h3

open Classical in
/-- **At most `2^(32 · 2^k)` chunks of level `k` contain a given point.** -/
theorem card_chunks_mem_le (E : Finset (Pt L)) (k : ℕ) : ∀ p : Pt L,
    #(E.powerset.filter fun C => IsChunk E k C ∧ p ∈ C) * 2 ^ (12 * k + 32) ≤
      2 ^ (32 * 2 ^ k) := by
  induction k with
  | zero =>
    intro p
    have h : #(E.powerset.filter fun C => IsChunk E 0 C ∧ p ∈ C) ≤ 1 := by
      refine card_le_one.2 fun C hC C' hC' => ?_
      obtain ⟨-, ⟨q, -, rfl⟩, hq⟩ := mem_filter.1 hC
      obtain ⟨-, ⟨q', -, rfl⟩, hq'⟩ := mem_filter.1 hC'
      rw [← mem_singleton.1 hq, ← mem_singleton.1 hq']
    simpa using h
  | succ k ih =>
    intro p
    set ch : Pt L → Finset (Finset (Pt L)) := fun p =>
      E.powerset.filter fun C => IsChunk E k C ∧ p ∈ C with hch
    set ball := E.filter fun q => Nr (4 * 64 ^ (k + 1)) p q with hball
    have hsub : (E.powerset.filter fun C => IsChunk E (k + 1) C ∧ p ∈ C) ⊆
        (ch p).biUnion fun A => ball.biUnion fun q => (ch q).image fun B => A ∪ B := by
      intro C hC
      obtain ⟨hCE, ⟨A, B, hA, hB, -, rfl, hn⟩, hpC⟩ := mem_filter.1 hC
      have key : ∀ A B : Finset (Pt L), IsChunk E k A → IsChunk E k B → p ∈ A →
          (∀ q ∈ B, Nr (4 * 64 ^ (k + 1)) p q) → A ∪ B ∈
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
    have hball2 : #ball ≤ 2 ^ (12 * k + 20) := by
      refine (card_near_le E _ p).trans ?_
      have h1 : 2 * (4 * 64 ^ (k + 1)) + 1 ≤ 2 ^ (6 * k + 10) := by
        have h2 : (64 : ℕ) ^ k = 2 ^ (6 * k) := by rw [pow_mul]; norm_num
        have h3 : 1 ≤ 2 ^ (6 * k) := Nat.one_le_two_pow
        rw [pow_succ, h2, pow_add]
        omega
      calc _ ≤ (2 ^ (6 * k + 10)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = _ := by rw [← pow_mul]; congr 1; ring
    -- the bound for one point of the ball
    obtain ⟨Q, hQ⟩ : ∃ Q, 32 * 2 ^ k = Q := ⟨_, rfl⟩
    have h1 : ∀ q, #(ch q) * 2 ^ (12 * k + 32) ≤ 2 ^ Q := fun q => hQ ▸ ih q
    have h2 : #((ch p).biUnion fun A => ball.biUnion fun q => (ch q).image fun B => A ∪ B) *
        2 ^ (12 * k + 32) ≤ #(ch p) * (#ball * 2 ^ Q) := by
      calc _ ≤ (∑ A ∈ ch p, ∑ q ∈ ball, #(ch q)) * 2 ^ (12 * k + 32) :=
            Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun A _ =>
              card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)))
        _ = #(ch p) * ∑ q ∈ ball, #(ch q) * 2 ^ (12 * k + 32) := by
            rw [sum_const, smul_eq_mul, mul_assoc, sum_mul]
        _ ≤ #(ch p) * ∑ _q ∈ ball, 2 ^ Q :=
            Nat.mul_le_mul_left _ (sum_le_sum fun q _ => h1 q)
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h3 : 32 * 2 ^ (k + 1) = Q + Q := by rw [pow_succ, ← hQ]; ring
    rw [h3]
    exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (chunk_arith h2 hball2 (h1 p))

open Classical in
/-- The number of chunks of level `k`. -/
theorem card_chunks_le (E : Finset (Pt L)) (k : ℕ) :
    #(E.powerset.filter fun C => IsChunk E k C) ≤ #E * 2 ^ (32 * 2 ^ k) := by
  have hsub : (E.powerset.filter fun C => IsChunk E k C) ⊆
      E.biUnion fun p => E.powerset.filter fun C => IsChunk E k C ∧ p ∈ C := by
    intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    obtain ⟨p, hp⟩ : C.Nonempty := card_pos.1 (by rw [h2.card]; positivity)
    exact mem_biUnion.2 ⟨p, h2.subset hp, mem_filter.2 ⟨h1, h2, hp⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun p _ => (Nat.le_mul_of_pos_right _ (by positivity)).trans
    (card_chunks_mem_le E k p)

end Count

/-! ### Probabilities -/

/-- The point of a fault. -/
def point : Fault 1 L T → Pt L
  | .inl (e, s) => (s, e.1 0)
  | .inr (x, s) => (s, x 0)

theorem on_faults {Φ : Finset (Fault 1 L T)} {p : Pt L}
    (h : On (errRing (F2.indicator Φ)) (flipRing (F2.indicator Φ)) p) : p ∈ Φ.image point := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  obtain ⟨t, x⟩ := p
  rcases h with h | h
  · change errAt (F2.indicator Φ) t (fun _ => x, 0) = 1 at h
    unfold errAt at h
    split_ifs at h with ht
    · refine mem_image.2 ⟨.inl ((fun _ => x, 0), ⟨t, ht⟩), ?_, rfl⟩
      by_contra hn
      exact h01 ((ite_eq_right hn).symm.trans h)
    · exact absurd h h01
  · change flipAt (F2.indicator Φ) t (fun _ => x) = 1 at h
    unfold flipAt at h
    split_ifs at h with ht
    · refine mem_image.2 ⟨.inr (fun _ => x, ⟨t, ht⟩), ?_, rfl⟩
      by_contra hn
      exact h01 ((ite_eq_right hn).symm.trans h)
    · exact absurd h h01

theorem point_le (f : Fault 1 L T) : (point f).1 ≤ T := by
  rcases f with ⟨e, s⟩ | ⟨x, s⟩
  · exact Nat.lt_succ_iff.1 s.isLt
  · exact s.isLt.le

variable [NeZero L]

open Classical in
/-- **Large chunks are rare.** -/
theorem prob_chunk_le {w : Finset (Fault 1 L T) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) (k : ℕ) :
    ∑ Φ with ∃ C, IsChunk (Φ.image point) k C, w Φ ≤
      (T + 1) * L * (2 ^ 33 * p) ^ (2 ^ k) := by
  set U : Finset (Pt L) := range (T + 1) ×ˢ univ with hU
  have hUsub : ∀ Φ : Finset (Fault 1 L T), Φ.image point ⊆ U := fun Φ q hq => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (point_le f)), mem_univ _⟩
  set 𝒞 := U.powerset.filter fun C => IsChunk U k C with h𝒞
  set supp : Fault 1 L T → Finset (Pt L) := fun f => {point f} with hsupp
  have hone : ∀ C ∈ 𝒞, ∑ Φ with C ⊆ Φ.biUnion supp, w Φ ≤ (2 * p) ^ (2 ^ k) := by
    intro C hC
    refine h.sum_superset_eventFaultPath_le supp (m := 1) (fun _ => (card_singleton _).le)
      (by positivity) (fun l => ?_) C (by rw [(mem_filter.1 hC).2.card]; omega)
    have h1 : #(univ.filter fun f => l ∈ supp f) ≤ 2 := by
      rw [← Fintype.card_bool, ← Finset.card_univ]
      refine card_le_card_of_injOn Sum.isLeft (fun _ _ => mem_univ _) fun f hf g hg hfg => ?_
      have h2 := mem_singleton.1 (mem_filter.1 hf).2
      have h3 := mem_singleton.1 (mem_filter.1 hg).2
      have h4 : point f = point g := h2.symm.trans h3
      have hx : ∀ x y : Site 1 L, x 0 = y 0 → x = y := fun x y h => funext fun i => by
        rw [Fin.eq_zero i]; exact h
      rcases f with ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ <;> rcases g with ⟨⟨y, j⟩, s'⟩ | ⟨y, s'⟩
      · obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
        rw [hx x y h6, Fin.ext h5, Fin.eq_zero i, Fin.eq_zero j]
      · exact absurd hfg (by simp)
      · exact absurd hfg (by simp)
      · obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
        rw [hx x y h6, Fin.ext h5]
    rw [sum_const, nsmul_eq_mul]
    have h2 : (#(univ.filter fun f => l ∈ supp f) : ℝ) ≤ 2 := by exact_mod_cast h1
    gcongr
  have hcover : (univ.filter fun Φ : Finset (Fault 1 L T) =>
      ∃ C, IsChunk (Φ.image point) k C) ⊆
        𝒞.biUnion fun C => univ.filter fun Φ => C ⊆ Φ.biUnion supp := by
    intro Φ hΦ
    obtain ⟨C, hC⟩ := (mem_filter.1 hΦ).2
    refine mem_biUnion.2 ⟨C, mem_filter.2 ⟨mem_powerset.2 (hC.subset.trans (hUsub Φ)),
      hC.mono (hUsub Φ)⟩, mem_filter.2 ⟨mem_univ _, fun q hq => ?_⟩⟩
    obtain ⟨f, hf, rfl⟩ := mem_image.1 (hC.subset hq)
    exact mem_biUnion.2 ⟨f, hf, mem_singleton_self _⟩
  have hcard : (#𝒞 : ℝ) ≤ (T + 1) * L * (2 ^ 32) ^ (2 ^ k) := by
    have h1 := card_chunks_le U k
    have h2 : #U = (T + 1) * L := by rw [hU, card_product, card_range, Finset.card_univ, ZMod.card]
    rw [h2, pow_mul] at h1
    exact_mod_cast h1
  calc ∑ Φ with ∃ C, IsChunk (Φ.image point) k C, w Φ
      ≤ ∑ Φ ∈ 𝒞.biUnion fun C => univ.filter fun Φ => C ⊆ Φ.biUnion supp, w Φ :=
        sum_le_sum_of_subset_of_nonneg hcover fun Φ _ _ => h.nonneg Φ
    _ ≤ ∑ C ∈ 𝒞, ∑ Φ with C ⊆ Φ.biUnion supp, w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ h.nonneg
    _ ≤ ∑ _C ∈ 𝒞, (2 * p) ^ (2 ^ k) := sum_le_sum hone
    _ = #𝒞 * (2 * p) ^ (2 ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (T + 1) * L * (2 ^ 32) ^ (2 ^ k) * (2 * p) ^ (2 ^ k) := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

open Classical in
/-- **The sweeping machine as a memory.** For `248 · 64^m ≤ L`, every `T` and all local stochastic
noise of rate `p`, the memory fails with probability at most `(T+1) L (2^33 p)^(2^(m+1))`. -/
theorem prob_sweeper_fails_le {m : ℕ} (hL : 248 * 64 ^ m ≤ L) {w : Finset (Fault 1 L T) → ℝ}
    {p : ℝ} (h : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) :
    ∑ Φ with RunFails (sweeper m) (110 * 64 ^ m + 13) (F2.indicator Φ), w Φ ≤
      (T + 1) * L * (2 ^ 33 * p) ^ (2 ^ (m + 1)) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (prob_chunk_le h hp (m + 1))
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hno
  push Not at hno
  have h1 := hierarchy_of_no_chunk hno
  refine sweeper_corrects hL h1 (fun q hq => ?_) (fun q hq => ?_) (mem_filter.1 hΦ).2
  · rw [chunkPoints_zero]; exact on_faults hq
  · rw [chunkPoints_zero] at hq
    obtain ⟨f, -, rfl⟩ := mem_image.1 hq
    exact point_le f

open Classical in
/-- **A translation-invariant memory with polylogarithmic state and exponent `1/6`.** For every
`L ≥ 248` there is one machine without positions and without a clock, with at most `(log₂ L)²` bits
for every site and latency at most `L`, such that for every number `T` of rounds and all local
stochastic noise of rate `exp(-A)`, `A ≥ 46`, on errors and outcomes, the repetition code on a ring
of `L` sites fails with probability at most `(T+1) L exp(-A L^(1/6) / 6)`. -/
theorem polylog_invariant_memory (hL : 248 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 1 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 46 ≤ A → ∀ w : Finset (Fault 1 L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤
            (T + 1) * L * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 6) / 6)) := by
  set m := Nat.log 64 (L / 248) with hm
  have hpos : L / 248 ≠ 0 := by omega
  have h1 : 64 ^ m ≤ L / 248 := Nat.pow_log_le_self 64 hpos
  have h2 : 248 * 64 ^ m ≤ L := by omega
  have h3 : L / 248 < 64 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4 : L < 248 * 64 ^ (m + 1) := by omega
  refine ⟨State m, inferInstance, sweeper m, 110 * 64 ^ m + 13, ?_, ?_, fun T A hA w h => ?_⟩
  · -- the memory
    rw [card_state]
    set l := Nat.log 2 L with hl
    have h5 : 2 ^ (6 * m + 7) ≤ L := by
      calc 2 ^ (6 * m + 7) = 128 * 64 ^ m := by rw [pow_add, pow_mul]; norm_num; ring
        _ ≤ L := by omega
    have h6 : 6 * m + 7 ≤ l := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h5
    have h7 : bound m + 1 ≤ 2 ^ (l + 1) := by
      refine le_trans ?_ (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) L).le
      have : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
      unfold bound
      omega
    calc (16 * (bound m + 1) ^ 3) ^ (m + 1) * 2
        ≤ (2 ^ 4 * (2 ^ (l + 1)) ^ 3) ^ (m + 1) * 2 := by gcongr; norm_num
      _ = 2 ^ ((4 + (l + 1) * 3) * (m + 1) + 1) := by
          rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_succ]
      _ ≤ 2 ^ (l ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          nlinarith
  · have : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega
  · -- the failure probability
    refine (prob_sweeper_fails_le h2 h (Real.exp_nonneg _)).trans ?_
    have h5 : (2 : ℝ) ^ 33 * Real.exp (-A) ≤ Real.exp (-(A / 2)) := by
      have h6 : (2 : ℝ) ^ 33 ≤ Real.exp 23 := by
        have h7 : (2.718 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        calc (2 : ℝ) ^ 33 ≤ 2.718 ^ 23 := by norm_num
          _ ≤ Real.exp 1 ^ 23 := by gcongr
          _ = Real.exp 23 := by rw [← Real.exp_natCast_mul]; norm_num
      calc (2 : ℝ) ^ 33 * Real.exp (-A) ≤ Real.exp (A / 2) * Real.exp (-A) := by
            gcongr
            exact h6.trans (Real.exp_le_exp.2 (by linarith))
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h6 : (L : ℝ) ^ ((1 : ℝ) / 6) ≤ 6 * 2 ^ m := by
      have h7 : (L : ℝ) ≤ (6 * 2 ^ m) ^ (6 : ℕ) := by
        have h8 : (L : ℝ) ≤ 248 * 64 ^ (m + 1) := by exact_mod_cast h4.le
        have h9 : ((6 : ℝ) * 2 ^ m) ^ (6 : ℕ) = 46656 * 64 ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m 6, pow_mul]; norm_num
        rw [h9]
        rw [pow_succ] at h8
        have : (0 : ℝ) < 64 ^ m := by positivity
        linarith
      calc (L : ℝ) ^ ((1 : ℝ) / 6) ≤ ((6 * 2 ^ m) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h7 (by norm_num)
        _ = 6 * 2 ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    calc (T + 1) * (L : ℝ) * (2 ^ 33 * Real.exp (-A)) ^ (2 ^ (m + 1))
        ≤ (T + 1) * L * Real.exp (-(A / 2)) ^ (2 ^ (m + 1)) := by gcongr
      _ = (T + 1) * L * Real.exp (-(A * 2 ^ m)) := by
          rw [← Real.exp_natCast_mul]
          congr 2
          push_cast
          ring
      _ ≤ _ := by
          have h7 : A * (L : ℝ) ^ ((1 : ℝ) / 6) / 6 ≤ A * 2 ^ m := by nlinarith
          gcongr

end LocalDecoder.Sweep
