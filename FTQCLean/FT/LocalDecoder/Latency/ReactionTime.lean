/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.ToricAutomaton
import FTQCLean.FT.Limits.NoiseThreshold.ParityReadout

/-!
# The time to read a logical bit: communication and decoding

A block of the toric code on `(ℤ/L)^D` is measured qubit by qubit. The outcomes are `b = c + z`:
`c` is a uniformly random cycle, the logical outcome is its winding number `flux d₀ 0 c`, and `z`
are independent errors of rate `p`. How long does it take to announce the logical outcome? Two
lower bounds separate the two reasons for a delay.

* **Communication** (`wrong_add_wrong_eq_one`, `errorProb_eq_half_of_ball`). If signals travel to
  nearest neighbours only, an announcement after `t` steps is a function of the outcomes in a ball
  of radius `t`. If `2t + 2 ≤ L` and `D ≥ 2` it is wrong with probability exactly `1/2`, for every
  noise, also without noise. So the time is at least of order `L`, and decoding is not the reason.
* **Decoding** (`errorProb_ge`, `exists_errorProb_ge_of_le_log`). Let parities be free: the
  announcement may be the sum modulo `2` of any number of functions, each of which depends in an
  arbitrary way on the outcomes within distance `t` of some site. This contains all decoders that
  compute corrections with signals of range `t`, and then add up the corrected outcomes over a
  logical operator by a tree of wires. For `D ≥ 2` and `t ≤ c log L` the announcement is still wrong
  with probability at least `(1 - exp(-√L)) / 2`: it is as good as a coin.

The matching upper bound, windows of radius `O(log L)` suffice, is in
`FTQCLean/FT/LocalDecoder/Latency/ReactionTimeUpper.lean`.

A machine without parities of unbounded fan-in needs time of order `log L` for the parity alone, if
its gates have bounded fan-in, whatever the noise; the second bound concerns the decoding only.

B. M. Terhal, *Quantum error correction for quantum memories*, arXiv:1302.3428, describes the
exponential slowdown of a computation whose decoder processes data more slowly than they arrive;
A. G. Fowler, *Time-optimal quantum computation*, arXiv:1210.4626, the time per layer of `T` gates
set by measurement and feedforward; L. Skoric et al., arXiv:2209.08552, decoding in parallel
windows. No lower bound on the reaction time as a function of `L` was found in these papers.
-/

open Finset Peeling UnionFind RingParity

namespace LocalDecoder.Reaction

open Torus

variable {D L : ℕ} [NeZero L]

/-- The edges of the torus. -/
abbrev Edge (D L : ℕ) : Type := (Fin D → ZMod L) × Fin D

open Classical in
/-- The cycles: the outcomes that are possible without errors. -/
noncomputable def cycles (D L : ℕ) [NeZero L] : Finset (Edge D L → F2) :=
  univ.filter fun c => relBd ends noOpen c = 0

open Classical in
/-- The probability that the announcement `f` for the outcomes `c + z` differs from the winding
number of `c` in the direction `d₀`, for independent errors `z` of rate `p`. -/
noncomputable def wrongProb (p : ℝ) (d₀ : Fin D) (f : (Edge D L → F2) → F2) (c : Edge D L → F2) :
    ℝ :=
  ∑ Φ with f (c + F2.indicator Φ) ≠ flux d₀ 0 c, faultWeight (fun _ => p) Φ

/-- The error probability of the announcement `f` for a uniformly random cycle. -/
noncomputable def errorProb (p : ℝ) (d₀ : Fin D) (f : (Edge D L → F2) → F2) : ℝ :=
  (∑ c ∈ cycles D L, wrongProb p d₀ f c) / #(cycles D L)

/-- `g` depends only on the outcomes on the edges within distance `t` of the site `v`. -/
def DependsOnBall {M : Type*} (t : ℕ) (v : Fin D → ZMod L) (g : (Edge D L → F2) → M) : Prop :=
  ∀ b b', (∀ e : Edge D L, Near t v e.1 → b e = b' e) → g b = g b'

/-! ### Straight loops -/

/-- The straight loop in the direction `d₀` through the point with coordinate `a` in the direction
`d₁` and `0` in the others. -/
def loop (d₀ d₁ : Fin D) (a : ZMod L) : Edge D L → F2 := fun e =>
  if e.2 = d₀ ∧ ∀ i, i ≠ d₀ → e.1 i = if i = d₁ then a else 0 then 1 else 0

theorem relBd_loop (d₀ d₁ : Fin D) (a : ZMod L) :
    relBd ends noOpen (loop (L := L) d₀ d₁ a) = 0 := by
  funext x
  rw [relBd_torus]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j = d₀
  · subst hj
    have h : loop (L := L) j d₁ a (x - Pi.single j 1, j) = loop j d₁ a (x, j) := by
      unfold loop
      refine if_congr (and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_)
        rfl rfl
      simp [hi]
    rw [h, F2.add_self]
  · simp [loop, hj]

theorem flux_loop {d₀ d₁ : Fin D} (a : ZMod L) : flux d₀ 0 (loop (L := L) d₀ d₁ a) = 1 := by
  unfold flux
  rw [sum_eq_single_of_mem (fun i => if i = d₀ then 0 else if i = d₁ then a else 0)
    (by simp) fun x hx hne => ?_]
  · unfold loop
    rw [ite_eq_left ⟨rfl, fun i hi => by simp [hi]⟩]
  · unfold loop
    refine ite_eq_right fun h => hne (funext fun i => ?_)
    by_cases hi : i = d₀
    · subst hi; simpa using (mem_filter.1 hx).2
    · rw [ite_eq_right hi]; exact h.2 i hi

theorem flux_add (d₀ : Fin D) (c c' : Edge D L → F2) :
    flux d₀ 0 (c + c') = flux d₀ 0 c + flux d₀ 0 c' := by simp [flux, sum_add_distrib]

/-! ### Communication -/

open Classical in
theorem wrongProb_add_right (p : ℝ) (d₀ : Fin D) (f : (Edge D L → F2) → F2) (c : Edge D L → F2) :
    ∑ Φ with f (c + F2.indicator Φ) = flux d₀ 0 c, faultWeight (fun _ => p) Φ = 1 - wrongProb p d₀ f
        c := by
  have h := sum_filter_add_sum_filter_not univ (fun Φ => f (c + F2.indicator Φ) = flux d₀ 0 c)
    (faultWeight fun _ => p)
  rw [sum_faultWeight] at h
  unfold wrongProb
  linarith

/-- **An announcement from a ball is a coin.** If `2t + 2 ≤ L` and `f` depends only on the outcomes
within distance `t` of one site, the error probabilities for the cycles `c` and `c + loop` add up to
one, for a loop that avoids the ball. -/
theorem wrong_add_wrong_eq_one {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {t : ℕ} (hL : 2 * t + 2 ≤ L)
    {v : Fin D → ZMod L} {f : (Edge D L → F2) → F2} (hf : DependsOnBall t v f) (p : ℝ)
    (c : Edge D L → F2) :
    wrongProb p d₀ f c + wrongProb p d₀ f (c + loop d₀ d₁ (v d₁ + ((t + 1 : ℕ) : ZMod L))) = 1 := by
  classical
  have h1 : ∀ Φ : Finset (Edge D L),
      f (c + loop d₀ d₁ (v d₁ + ((t + 1 : ℕ) : ZMod L)) + F2.indicator Φ) = f (c + F2.indicator Φ)
          := by
    intro Φ
    refine hf _ _ fun e he => ?_
    have h2 : loop (L := L) d₀ d₁ (v d₁ + ((t + 1 : ℕ) : ZMod L)) e = 0 := by
      refine ite_eq_right fun h => ?_
      have h3 := h.2 d₁ hd.symm
      rw [ite_eq_left rfl] at h3
      obtain ⟨k, hk, h4⟩ := he d₁
      rw [h3] at h4
      have h5 : ((((t + 1 : ℕ) : ℤ) - k : ℤ) : ZMod L) = 0 := by
        push_cast
        have := add_left_cancel h4
        push_cast at this
        rw [this, sub_self]
      obtain ⟨hk1, hk2⟩ := abs_le.1 hk
      have h6 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5)
        (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
      push_cast at h6
      omega
    simp only [Pi.add_apply, h2, add_zero]
  have h2 : wrongProb p d₀ f (c + loop d₀ d₁ (v d₁ + ((t + 1 : ℕ) : ZMod L))) =
      ∑ Φ with f (c + F2.indicator Φ) = flux d₀ 0 c, faultWeight (fun _ => p) Φ := by
    unfold wrongProb
    refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
    rw [h1, flux_add, flux_loop]
    have : ∀ a b : F2, a ≠ b + 1 ↔ a = b := by decide
    exact this _ _
  rw [h2, wrongProb_add_right]
  ring

/-- Translation by a cycle permutes the cycles. -/
theorem sum_cycles_add {M : Type*} [AddCommMonoid M] {l : Edge D L → F2}
    (hl : relBd ends noOpen l = 0) (g : (Edge D L → F2) → M) :
    ∑ c ∈ cycles D L, g (c + l) = ∑ c ∈ cycles D L, g c := by
  refine sum_bij' (fun c _ => c + l) (fun c _ => c + l) (fun c hc => ?_) (fun c hc => ?_)
    (fun c _ => ?_) (fun c _ => ?_) fun _ _ => rfl
  · unfold cycles at hc ⊢
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    rw [map_add, hc, hl, add_zero]
  · unfold cycles at hc ⊢
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    rw [map_add, hc, hl, add_zero]
  · rw [add_assoc, F2.vec_add_self, add_zero]
  · rw [add_assoc, F2.vec_add_self, add_zero]

theorem card_cycles_pos : (0 : ℝ) < #(cycles D L) := by
  have : (0 : Edge D L → F2) ∈ cycles D L := by unfold cycles; simp
  exact_mod_cast card_pos.2 ⟨_, this⟩

/-- **Communication alone takes time of order `L`.** An announcement that depends on the outcomes in
a ball of radius `t ≤ (L-2)/2` is wrong with probability `1/2`, for every rate `p`, also `p = 0`. -/
theorem errorProb_eq_half_of_ball {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {t : ℕ} (hL : 2 * t + 2 ≤ L)
    {v : Fin D → ZMod L} {f : (Edge D L → F2) → F2} (hf : DependsOnBall t v f) (p : ℝ) :
    errorProb p d₀ f = 1 / 2 := by
  have h1 := sum_cycles_add (relBd_loop d₀ d₁ (v d₁ + ((t + 1 : ℕ) : ZMod L)))
    (wrongProb p d₀ f)
  have h2 : ∑ c ∈ cycles D L, wrongProb p d₀ f c + ∑ c ∈ cycles D L, wrongProb p d₀ f c =
      #(cycles D L) := by
    nth_rewrite 2 [← h1]
    rw [← sum_add_distrib, sum_congr rfl fun c _ => wrong_add_wrong_eq_one hd hL hf p c]
    simp
  unfold errorProb
  rw [div_eq_div_iff card_cycles_pos.ne' two_ne_zero]
  linarith

/-! ### Decoding -/

/-- The block of a place of the ring `ℤ/L`: blocks of `w` places, the last one longer. -/
def block (L w m : ℕ) [NeZero L] (n : ZMod L) : ZMod (3 * m) := (min (n.val / w) (3 * m - 1) : ℕ)

/-- At most `2t < w` consecutive places meet two adjacent blocks. -/
theorem block_add {w m : ℕ} [NeZero m] (hL : 3 * m * w ≤ L) (n : ZMod L) {i : ℕ} (hi : i < w) :
    block L w m (n + i) = block L w m n ∨ block L w m (n + i) = block L w m n + 1 := by
  have hm : 1 ≤ m := NeZero.pos m
  have hw : 0 < w := by omega
  have hwL : w ≤ L := (Nat.le_mul_of_pos_left w (by omega)).trans hL
  have hn := ZMod.val_lt n
  have hiL : ((i : ℕ) : ZMod L).val = i ∨ i = L := by
    rcases Nat.lt_or_ge i L with h | h
    · exact Or.inl (ZMod.val_cast_of_lt h)
    · omega
  have hiv : ((i : ℕ) : ZMod L).val = i := hiL.resolve_right (by omega)
  unfold block
  by_cases hlt : n.val + i < L
  · have h1 : (n + i).val = n.val + i := by rw [ZMod.val_add_of_lt (by rwa [hiv]), hiv]
    rw [h1]
    have h2 : (n.val + i) / w = n.val / w ∨ (n.val + i) / w = n.val / w + 1 := by
      have h3 : n.val / w ≤ (n.val + i) / w := Nat.div_le_div_right (Nat.le_add_right _ _)
      have h4 : (n.val + i) / w ≤ (n.val + w) / w := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hw] at h4
      omega
    rcases h2 with h2 | h2
    · left; rw [h2]
    · rw [h2]
      rcases Nat.lt_or_ge (n.val / w) (3 * m - 1) with h5 | h5
      · right
        rw [min_eq_left (by omega), min_eq_left h5.le]
        push_cast; rfl
      · left
        rw [min_eq_right (by omega), min_eq_right h5]
  · -- around the end
    right
    have h1 : (n + i).val = n.val + i - L := by
      rw [ZMod.val_add_of_le (by rw [hiv]; omega), hiv]
    have h2 : (n + i).val / w = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : 3 * m - 1 ≤ n.val / w := by
      rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul]
      omega
    rw [h2, min_eq_right h3, Nat.zero_min]
    have h4 : (((3 * m - 1 : ℕ) + 1 : ℕ) : ZMod (3 * m)) = 0 := by
      rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self _
    push_cast at h4 ⊢
    exact h4.symm

theorem card_block_le {w m : ℕ} [NeZero m] (hw : 0 < w) (hL : L < 3 * (m + 1) * w)
    (j : ZMod (3 * m)) : #(univ.filter fun n : ZMod L => block L w m n = j) ≤ 4 * w := by
  have hm : 1 ≤ m := NeZero.pos m
  calc #(univ.filter fun n : ZMod L => block L w m n = j)
      = #((univ.filter fun n : ZMod L => block L w m n = j).image ZMod.val) :=
        (card_image_of_injective _ (ZMod.val_injective L)).symm
    _ ≤ #(Ico (j.val * w) (j.val * w + 4 * w)) := by
        refine card_le_card fun a ha => ?_
        obtain ⟨n, hn, rfl⟩ := mem_image.1 ha
        have h1 := congrArg ZMod.val (mem_filter.1 hn).2
        unfold block at h1
        rw [ZMod.val_cast_of_lt (by omega)] at h1
        have hnL := ZMod.val_lt n
        have h2 := Nat.div_add_mod n.val w
        have h3 := Nat.mod_lt n.val hw
        rw [mem_Ico, ← h1]
        rcases Nat.le_total (n.val / w) (3 * m - 1) with h4 | h4
        · rw [min_eq_left h4]
          have h5 : n.val / w * w = w * (n.val / w) := mul_comm _ _
          omega
        · rw [min_eq_right h4]
          have h5 := (Nat.le_div_iff_mul_le hw).1 h4
          refine ⟨h5, lt_of_lt_of_le hnL (hL.le.trans (le_of_eq ?_))⟩
          rw [← add_mul]
          congr 1
          omega
    _ = 4 * w := by simp

/-- The place `n` of the ring `k`. -/
def place (d₀ d₁ : Fin D) (w : ℕ) {K : ℕ} (a : Fin K × ZMod L) : Edge D L :=
  (fun i => if i = d₀ then a.2 else if i = d₁ then ((w * (a.1 : ℕ) : ℕ) : ZMod L) else 0, d₀)

omit [NeZero L] in
/-- Close rings are equal. -/
theorem ring_eq {w K : ℕ} (hL : w * K ≤ L) {k k' : Fin K} {x : ZMod L} {a b : ℤ} {t : ℕ}
    (hw : 2 * t < w) (ha : |a| ≤ t) (hb : |b| ≤ t) (h1 : ((w * (k : ℕ) : ℕ) : ZMod L) = x + a)
    (h2 : ((w * (k' : ℕ) : ℕ) : ZMod L) = x + b) : k = k' := by
  have hdvd : (L : ℤ) ∣ w * (k : ℕ) - w * (k' : ℕ) - (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h1 h2 ⊢
    rw [h1, h2]; ring
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hL' : (w : ℤ) * K ≤ L := by exact_mod_cast hL
  have hw' : (2 : ℤ) * t < w := by exact_mod_cast hw
  have hk : ((k : ℕ) : ℤ) ≤ K - 1 := by have := k.isLt; omega
  have hk' : ((k' : ℕ) : ℤ) ≤ K - 1 := by have := k'.isLt; omega
  have h0 : (0 : ℤ) ≤ ((k : ℕ) : ℤ) := by positivity
  have h0' : (0 : ℤ) ≤ ((k' : ℕ) : ℤ) := by positivity
  have hw0 : (0 : ℤ) ≤ w := by positivity
  have h3 : (w : ℤ) * (k : ℕ) ≤ w * (K - 1) := by gcongr
  have h4 : (w : ℤ) * (k' : ℕ) ≤ w * (K - 1) := by gcongr
  have h5 : (0 : ℤ) ≤ w * (k : ℕ) := by positivity
  have h6 : (0 : ℤ) ≤ w * (k' : ℕ) := by positivity
  have h7 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by linarith, by linarith⟩)
  rcases lt_trichotomy ((k : ℕ) : ℤ) ((k' : ℕ) : ℤ) with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) hw0]
  · exact Fin.ext (by exact_mod_cast h)
  · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 h) hw0]

omit [NeZero L] in
theorem place_injective {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {w K : ℕ} (hw : 0 < w) (hL : w * K ≤ L) :
    Function.Injective (place (L := L) d₀ d₁ w (K := K)) := by
  rintro ⟨k, n⟩ ⟨k', n'⟩ h
  have h1 := (Prod.ext_iff.1 h).1
  have h2 := congrFun h1 d₀
  have h3 := congrFun h1 d₁
  simp only [place, ite_true, hd.symm, ite_false] at h2 h3
  refine Prod.ext ?_ h2
  exact ring_eq (t := 0) (a := 0) (b := 0) (x := ((w * (k : ℕ) : ℕ) : ZMod L)) hL (by omega)
    (by simp) (by simp) (by simp) (by simpa using h3.symm)

/-- **A ball meets at most one ring, in at most two adjacent blocks.** -/
theorem exists_pair {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {t w K m : ℕ} [NeZero m] (hw : 2 * t < w)
    (hK : 0 < K) (hL : w * K ≤ L) (hL' : 3 * m * w ≤ L) (v : Fin D → ZMod L) :
    ∃ (k : Fin K) (j : ZMod (3 * m)), ∀ a : Fin K × ZMod L, Near t v (place d₀ d₁ w a).1 →
      a.1 = k ∧ (block L w m a.2 = j ∨ block L w m a.2 = j + 1) := by
  have hblk : ∀ a : Fin K × ZMod L, Near t v (place d₀ d₁ w a).1 →
      block L w m a.2 = block L w m (v d₀ - t) ∨ block L w m a.2 = block L w m (v d₀ - t) + 1 := by
    intro a ha
    obtain ⟨c, hc, h⟩ := ha d₀
    simp only [place, ite_true] at h
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = c + t := ⟨(c + t).toNat, Int.toNat_of_nonneg (by omega)⟩
    have h1 : a.2 = v d₀ - t + (i : ZMod L) := by
      have : ((i : ℤ) : ZMod L) = ((c + t : ℤ) : ZMod L) := by rw [hi]
      push_cast at this
      rw [this, h]; ring
    rw [h1]
    exact block_add hL' _ (by omega)
  by_cases hex : ∃ a : Fin K × ZMod L, Near t v (place d₀ d₁ w a).1
  · obtain ⟨a, ha⟩ := hex
    refine ⟨a.1, block L w m (v d₀ - t), fun a' ha' => ⟨?_, hblk a' ha'⟩⟩
    obtain ⟨c, hc, h⟩ := ha d₁
    obtain ⟨c', hc', h'⟩ := ha' d₁
    simp only [place, hd.symm, ite_false, ite_true] at h h'
    exact ring_eq hL hw hc' hc h' h
  · exact ⟨⟨0, hK⟩, 0, fun a ha => absurd ⟨a, ha⟩ hex⟩

/-- Sums over fault sets are sums over errors. -/
theorem sum_faultWeight_chi (p : ℝ) (g : (Edge D L → F2) → ℝ) :
    ∑ Φ, faultWeight (fun _ => p) Φ * g (F2.indicator Φ) = ∑ z, weight p z * g z := by
  classical
  refine Fintype.sum_bijective (F2.indicator (ι := Edge D L)) ⟨fun Φ Ψ h => ?_, fun z =>
    ⟨univ.filter (z · ≠ 0), ?_⟩⟩ _ _ fun Φ => ?_
  · ext e
    have := congrFun h e
    simp only [F2.indicator] at this
    by_cases h1 : e ∈ Φ <;> by_cases h2 : e ∈ Ψ <;> simp_all
  · funext e
    have : ∀ a : F2, (if a ≠ 0 then 1 else 0) = a := by decide
    simpa [F2.indicator] using this (z e)
  · congr 1
    unfold faultWeight weight
    rw [← prod_mul_prod_compl Φ]
    congr 1 <;> refine prod_congr rfl fun e he => ?_
    · simp [bitWeight, F2.indicator, he]
    · simp [bitWeight, F2.indicator, mem_compl.1 he]

/-- The correlation of the announcement with the logical outcome. -/
theorem correlation_eq (p : ℝ) (d₀ : Fin D) (f : (Edge D L → F2) → F2) (c : Edge D L → F2) :
    ∑ z, weight p z * F2.sign ℝ (f (c + z) + flux d₀ 0 c) = 1 - 2 * wrongProb p d₀ f c := by
  classical
  rw [← sum_faultWeight_chi p fun z => F2.sign ℝ (f (c + z) + flux d₀ 0 c)]
  have h1 := wrongProb_add_right p d₀ f c
  have h2 := sum_filter_add_sum_filter_not univ (fun Φ => f (c + F2.indicator Φ) = flux d₀ 0 c)
    fun Φ => faultWeight (fun _ => p) Φ * F2.sign ℝ (f (c + F2.indicator Φ) + flux d₀ 0 c)
  rw [← h2, sum_congr rfl fun Φ hΦ => by
      rw [(mem_filter.1 hΦ).2, F2.add_self, F2.sign_eq_ite, ite_eq_left rfl, mul_one], h1,
    sum_congr rfl fun Φ hΦ => by
      have aux : ∀ a b : F2, a ≠ b → a + b ≠ 0 := by decide
      rw [F2.sign_eq_ite, ite_eq_right (aux _ _ (mem_filter.1 hΦ).2), mul_neg, mul_one],
    sum_neg_distrib]
  unfold wrongProb
  ring

/-- **A sum of local functions is nearly a coin.** The announcement `f = ∑ g i` with functions `g i`
of the outcomes within distance `t` of a site, errors of rate `0 < p ≤ 1/2`, `2t < w`, `3w ≤ L`,
`w K ≤ L`. Its error probability for a random cycle is at least `(1 - (1 - η)^K) / 2`, with
`η = (p / (1-p) / 2)^(8w) / 4`. -/
theorem errorProb_ge {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {t w K : ℕ} (hw : 2 * t < w) (hK : 0 < K)
    (hL : w * K ≤ L) (hL3 : 3 * w ≤ L) {ι : Type*} [Fintype ι] {g : ι → (Edge D L → F2) → F2}
    (hg : ∀ i, ∃ v, DependsOnBall t v (g i)) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (1 - (1 - (p / (1 - p) / 2) ^ (2 * (4 * w)) / 4) ^ K) / 2 ≤
      errorProb p d₀ fun b => ∑ i, g i b := by
  classical
  set f : (Edge D L → F2) → F2 := fun b => ∑ i, g i b with hf
  have hw0 : 0 < w := by omega
  set m := L / (3 * w) with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).2 hL3
  have : NeZero m := ⟨by omega⟩
  have hL' : 3 * m * w ≤ L := by
    calc 3 * m * w = 3 * w * m := by ring
      _ ≤ L := Nat.mul_div_le _ _
  have hL'' : L < 3 * (m + 1) * w := by
    calc L < 3 * w * (m + 1) := Nat.lt_mul_div_succ _ (by omega)
      _ = _ := by ring
  choose v hv using hg
  choose kf jf hkj using fun i => exists_pair hd hw hK hL hL' (v i)
  -- the places on the rings, and the other edges
  set pos := place (L := L) d₀ d₁ w (K := K) with hpos
  have hinj : Function.Injective pos := place_injective hd hw0 hL
  let q : (Fin K × ZMod L) ⊕ ↥(Set.range pos)ᶜ ≃ Edge D L :=
    ((Equiv.ofInjective pos hinj).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hq1 : ∀ a, q (.inl a) = pos a := fun a => rfl
  have hq2 : ∀ x, q (.inr x) = x := fun x => rfl
  let glue : (Fin K → ZMod L → F2) → (↥(Set.range pos)ᶜ → F2) → Edge D L → F2 :=
    fun Y r e => Sum.elim (fun a => Y a.1 a.2) r (q.symm e)
  have hglue : ∀ Y r s, glue Y r (q s) = Sum.elim (fun a => Y a.1 a.2) r s := fun Y r s => by
    simp only [glue, Equiv.symm_apply_apply]
  have hbij : Function.Bijective fun x : (Fin K → ZMod L → F2) × (↥(Set.range pos)ᶜ → F2) =>
      glue x.1 x.2 := by
    constructor
    · rintro ⟨Y, r⟩ ⟨Y', r'⟩ h
      refine Prod.ext (funext fun k => funext fun n => ?_) (funext fun x => ?_)
      · have := congrFun h (q (.inl (k, n)))
        simpa only [hglue, Sum.elim_inl] using this
      · have := congrFun h (q (.inr x))
        simpa only [hglue, Sum.elim_inr] using this
    · intro z
      refine ⟨(fun k n => z (q (.inl (k, n))), fun x => z (q (.inr x))), funext fun e => ?_⟩
      obtain ⟨s, rfl⟩ := q.surjective e
      simp only [hglue]
      cases s <;> rfl
  have hweight : ∀ Y r, weight p (glue Y r) = (∏ k, weight p (Y k)) * weight p r := by
    intro Y r
    unfold weight
    rw [← q.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [hglue, Sum.elim_inl, Sum.elim_inr]
  -- the logical bits
  let ell : (Fin K → F2) → Edge D L → F2 := fun S =>
    ∑ k, S k • loop d₀ d₁ ((w * (k : ℕ) : ℕ) : ZMod L)
  have hell : ∀ S, relBd ends noOpen (ell S) = 0 := fun S => by
    simp only [ell, map_sum, map_smul, relBd_loop, smul_zero, sum_const_zero]
  have hflux : ∀ S, flux d₀ 0 (ell S) = ∑ k, S k := fun S => by
    have h1 : ∀ s : Finset (Fin K), flux d₀ 0
        (∑ k ∈ s, S k • loop (L := L) d₀ d₁ ((w * (k : ℕ) : ℕ) : ZMod L)) = ∑ k ∈ s, S k := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [flux]
      | insert k s hk ih =>
        rw [sum_insert hk, sum_insert hk, flux_add, ih]
        congr 1
        have := flux_loop (L := L) (d₀ := d₀) (d₁ := d₁) ((w * (k : ℕ) : ℕ) : ZMod L)
        unfold flux at this ⊢
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, this, mul_one]
    exact h1 univ
  have hshift : ∀ S Y r, ell S + glue Y r = glue (fun k n => Y k n + S k) r := by
    intro S Y r
    funext e
    obtain ⟨s, rfl⟩ := q.surjective e
    rw [Pi.add_apply, hglue Y r s, hglue (fun k n => Y k n + S k) r s]
    simp only [ell, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    cases s with
    | inl a =>
      obtain ⟨k, n⟩ := a
      rw [Sum.elim_inl, Sum.elim_inl, sum_eq_single_of_mem k (mem_univ _) fun k' _ hk' => ?_]
      · have h1 : loop (L := L) d₀ d₁ ((w * (k : ℕ) : ℕ) : ZMod L) (q (.inl (k, n))) = 1 :=
          ite_eq_left ⟨rfl, fun i hi => ite_eq_right hi⟩
        rw [h1, mul_one, add_comm]
      · have h1 : loop (L := L) d₀ d₁ ((w * (k' : ℕ) : ℕ) : ZMod L) (q (.inl (k, n))) = 0 := by
          refine ite_eq_right fun h => hk' ?_
          have h2 := h.2 d₁ hd.symm
          simp only [hq1, hpos, place, hd.symm, ite_false, ite_true] at h2
          exact ring_eq (t := 0) (a := 0) (b := 0) (x := ((w * (k : ℕ) : ℕ) : ZMod L)) hL
            (by omega) (by simp) (by simp) (by simpa using h2.symm) (by simp)
        rw [h1, mul_zero]
    | inr x =>
      rw [Sum.elim_inr, Sum.elim_inr, sum_eq_zero fun k _ => ?_, zero_add]
      have h1 : loop (L := L) d₀ d₁ ((w * (k : ℕ) : ℕ) : ZMod L) (q (.inr x)) = 0 := by
        refine ite_eq_right fun h => x.property ⟨(k, x.val.1 d₀), ?_⟩
        refine Prod.ext (funext fun i => ?_) h.1.symm
        simp only [hpos, place]
        by_cases hi : i = d₀
        · subst hi; simp
        · rw [ite_eq_right hi]; exact (h.2 i hi).symm
      rw [h1, mul_zero]
  -- the announcement as a sum over the rings
  let G : (Edge D L → F2) → (↥(Set.range pos)ᶜ → F2) → Fin K → (ZMod L → F2) → F2 :=
    fun c r k y => ∑ i with kf i = k, g i (c + glue (Function.update 0 k y) r)
  have hdep : ∀ c r i (Y Y' : Fin K → ZMod L → F2),
      (∀ n, (block L w m n = jf i ∨ block L w m n = jf i + 1) → Y (kf i) n = Y' (kf i) n) →
        g i (c + glue Y r) = g i (c + glue Y' r) := by
    intro c r i Y Y' h
    refine hv i _ _ fun e he => ?_
    rw [Pi.add_apply, Pi.add_apply]
    congr 1
    obtain ⟨s, rfl⟩ := q.surjective e
    rw [hglue, hglue]
    cases s with
    | inl a =>
      obtain ⟨h1, h2⟩ := hkj i a he
      obtain ⟨k, n⟩ := a
      simp only at h1 h2
      subst h1
      exact h n h2
    | inr x => rfl
  have hGlocal : ∀ c r k, IsLocalSum (block L w m) (G c r k) := by
    intro c r k
    refine ⟨fun j y => ∑ i with kf i = k ∧ jf i = j, g i (c + glue (Function.update 0 k y) r),
      fun j y y' h => sum_congr rfl fun i hi => ?_, fun y => ?_⟩
    · obtain ⟨-, hi1, hi2⟩ := mem_filter.1 hi
      refine hdep c r i _ _ fun n hn => ?_
      rw [hi1, Function.update_self, Function.update_self]
      exact h n (hi2 ▸ hn)
    · simp only [G]
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := jf) fun _ _ => mem_univ _]
      refine sum_congr rfl fun j _ => ?_
      rw [filter_filter]
  have hfG : ∀ c Y r, f (c + glue Y r) = ∑ k, G c r k (Y k) := by
    intro c Y r
    simp only [hf, G]
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := kf) fun _ _ => mem_univ _]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => hdep c r i _ _ fun n _ => ?_
    rw [(mem_filter.1 hi).2, Function.update_self]
  -- the correlation, averaged over the logical bits of the rings
  let cor : (Edge D L → F2) → ℝ := fun c => ∑ z, weight p z * F2.sign ℝ (f (c + z) + flux d₀ 0 c)
  set η := (p / (1 - p) / 2) ^ (2 * (4 * w)) / 4 with hη
  have hring : ∀ c, |∑ S, cor (c + ell S)| ≤ (2 * (1 - η)) ^ K := by
    intro c
    have h1 := abs_correlation_le (hGlocal c) hp0 hp (B := 4 * w) (card_block_le hw0 hL'')
    rw [Fintype.card_fin] at h1
    refine le_of_eq_of_le ?_ h1
    have h2 : ∑ S, cor (c + ell S) = F2.sign ℝ (flux d₀ 0 c) * ∑ S : Fin K → F2,
        ∑ Y : Fin K → ZMod L → F2, ∑ r : ↥(Set.range pos)ᶜ → F2,
          (∏ k, weight p (Y k)) * weight p r *
            F2.sign ℝ (∑ k, G c r k (fun n => Y k n + S k) + ∑ k, S k) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      simp only [cor]
      rw [← hbij.sum_comp fun z => weight p z * F2.sign ℝ (f (c + ell S + z) + flux d₀ 0 (c + ell
        S)),
        Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [hweight, add_assoc, hshift, hfG c (fun k n => Y k n + S k) r, flux_add, hflux,
        ← add_assoc, add_right_comm, F2.sign_add]
      ring
    rw [h2, abs_mul, F2.abs_sign, one_mul]
  have hsum : (2 : ℝ) ^ K * |∑ c ∈ cycles D L, cor c| ≤ #(cycles D L) * (2 * (1 - η)) ^ K := by
    have h1 : (2 : ℝ) ^ K * ∑ c ∈ cycles D L, cor c =
        ∑ c ∈ cycles D L, ∑ S, cor (c + ell S) := by
      have h0 : ∑ c ∈ cycles D L, ∑ S, cor (c + ell S) =
          ∑ S, ∑ c ∈ cycles D L, cor (c + ell S) := sum_comm
      rw [h0, sum_congr rfl fun S _ => sum_cycles_add (hell S) cor, sum_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    calc (2 : ℝ) ^ K * |∑ c ∈ cycles D L, cor c| = |(2 : ℝ) ^ K * ∑ c ∈ cycles D L, cor c| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K)]
      _ ≤ ∑ c ∈ cycles D L, |∑ S, cor (c + ell S)| := by rw [h1]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ cycles D L, (2 * (1 - η)) ^ K := sum_le_sum fun c _ => hring c
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcyc := card_cycles_pos (D := D) (L := L)
  have hbound : ∑ c ∈ cycles D L, cor c ≤ #(cycles D L) * (1 - η) ^ K := by
    rw [mul_pow, mul_left_comm] at hsum
    exact (le_abs_self _).trans (le_of_mul_le_mul_left hsum (by positivity))
  have hcor : ∑ c ∈ cycles D L, cor c =
      #(cycles D L) - 2 * ∑ c ∈ cycles D L, wrongProb p d₀ f c := by
    rw [sum_congr rfl fun c _ => correlation_eq p d₀ f c, sum_sub_distrib, ← mul_sum]
    simp
  unfold errorProb
  rw [le_div_iff₀ hcyc]
  linarith

/-- **Decoding alone takes time of order `log L`.** For `D ≥ 2` and `0 < p ≤ 1/2` there is `c > 0`
such that for large `L` every sum modulo `2` of functions of the outcomes in balls of radius
`t ≤ c log L` is wrong with probability at least `(1 - exp(-√L)) / 2`. -/
theorem exists_errorProb_ge_of_le_log {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L t : ℕ) [NeZero L], L₀ ≤ L →
      (t : ℝ) ≤ c * Real.log L → ∀ {ι : Type} [Fintype ι] {g : ι → (Edge D L → F2) → F2},
        (∀ i, ∃ v, DependsOnBall t v (g i)) →
          (1 - Real.exp (-√(L : ℝ))) / 2 ≤ errorProb p d₀ fun b => ∑ i, g i b := by
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 < p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  set mu := p / (1 - p) / 2 with hmu
  have hmu0 : 0 < mu := by positivity
  have hmu1 : mu ≤ 1 := by rw [hmu]; linarith
  set a := -Real.log mu with ha
  have ha0 : 0 ≤ a := neg_nonneg.2 (Real.log_nonpos hmu0.le hmu1)
  have hmue : mu = Real.exp (-a) := by rw [ha, neg_neg, Real.exp_log hmu0]
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x + 1 ≤ Real.exp (-(8 * a)) / 8 * x ^ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < Real.exp (-(8 * a)) / 16 by positivity)
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop
      (1 / (Real.exp (-(8 * a)) / 16))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with x h1 h2 hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨1 / (64 * (1 + a)), by positivity, max 81 ⌈x₀⌉₊,
    fun L t _ hL ht ι _ g hg => ?_⟩
  have hL1 : (81 : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  have hLx := hx₀ L ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL))
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set w := 2 * t + 1 with hw
  have hwr : (w : ℝ) ≤ Real.log L + 1 := by
    have h1 : 1 / (64 * (1 + a)) ≤ 1 / 64 := by apply one_div_le_one_div_of_le <;> linarith
    have h2 := ht.trans (mul_le_mul_of_nonneg_right h1 hlog)
    rw [hw]; push_cast; linarith
  have hw0 : (0 : ℝ) < w := by rw [hw]; positivity
  have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL0.le
  have hs0 : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hs : √(L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hs9 : 9 ≤ √(L : ℝ) := Real.le_sqrt_of_sq_le
    (by linarith [show (9 : ℝ) ^ 2 = 81 by norm_num])
  have hsum : (L : ℝ) ^ (1 / 4 : ℝ) = √(L : ℝ) * (L : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [hs, ← Real.rpow_add hL0]; norm_num
  -- the error of one ring
  have hx : Real.exp (-(8 * a)) * (L : ℝ) ^ (-(1 / 4) : ℝ) ≤ mu ^ (2 * (4 * w)) := by
    rw [hmue, ← Real.exp_natCast_mul, Real.rpow_def_of_pos hL0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : a * t ≤ Real.log L / 64 := by
      calc a * t ≤ a * (1 / (64 * (1 + a)) * Real.log L) := by gcongr
        _ = a / (1 + a) * (Real.log L / 64) := by field_simp
        _ ≤ 1 * (Real.log L / 64) := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    rw [hw]; push_cast
    nlinarith
  have h8 : 8 * (w : ℝ) ≤ √(L : ℝ) * mu ^ (2 * (4 * w)) := by
    calc 8 * (w : ℝ) ≤ 8 * (Real.log L + 1) := by gcongr
      _ ≤ Real.exp (-(8 * a)) * (L : ℝ) ^ (1 / 4 : ℝ) := by linarith
      _ = √(L : ℝ) * (Real.exp (-(8 * a)) * (L : ℝ) ^ (-(1 / 4) : ℝ)) := by rw [hsum]; ring
      _ ≤ _ := by gcongr
  have hmup : mu ^ (2 * (4 * w)) ≤ 1 := pow_le_one₀ hmu0.le hmu1
  have h9 : 8 * (w : ℝ) ≤ √(L : ℝ) := h8.trans (mul_le_of_le_one_right hs0.le hmup)
  have h10 : √(L : ℝ) ≤ L := by nlinarith
  have hwL : 3 * (w : ℝ) ≤ L := by linarith
  have hwL' : 3 * w ≤ L := by exact_mod_cast hwL
  set K := L / w with hK
  have hw1 : 0 < w := by omega
  have hK1 : 1 ≤ K := (Nat.one_le_div_iff hw1).2 (by omega)
  have hKL : (L : ℝ) ≤ 2 * w * K := by
    have h1 : L < w * (K + 1) := Nat.lt_mul_div_succ _ hw1
    have h2 : L ≤ 2 * w * K := by nlinarith
    exact_mod_cast h2
  refine le_trans ?_ (errorProb_ge hd (K := K) (by omega) (by omega) (Nat.mul_div_le _ _) hwL' hg
    hp0 hp)
  set η := mu ^ (2 * (4 * w)) / 4 with hη
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hKη : √(L : ℝ) ≤ K * η := by
    have h1 : √(L : ℝ) * (2 * w) ≤ K * η * (2 * w) := by
      have h2 : √(L : ℝ) * (8 * w) ≤ L * mu ^ (2 * (4 * w)) := by
        calc √(L : ℝ) * (8 * w) ≤ √(L : ℝ) * (√(L : ℝ) * mu ^ (2 * (4 * w))) := by gcongr
          _ = L * mu ^ (2 * (4 * w)) := by rw [← mul_assoc, hsq]
      have h3 : L * mu ^ (2 * (4 * w)) ≤ 2 * w * K * mu ^ (2 * (4 * w)) := by gcongr
      rw [hη]
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hpow : (1 - η) ^ K ≤ Real.exp (-√(L : ℝ)) := by
    calc (1 - η) ^ K ≤ Real.exp (-η) ^ K :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg η) _
      _ = Real.exp (-(K * η)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  linarith

end LocalDecoder.Reaction
