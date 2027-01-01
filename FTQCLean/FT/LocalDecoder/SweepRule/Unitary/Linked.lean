/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.LinkedWalk
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Mixture
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A failure of the measurement-free circuit needs a large linked set of faults

`Threshold.lean` adds the probabilities of all walks with many faults. Here the failure is contained
in one event that has an expansion with signed weights, so that it can be used for noise without a
probability on the fault sets.

* `dist`: a distance of the locations of the circuit. Odd half rounds are written on the dual
  lattice, where the position `v` is `-v`.
* `exists_cause`: every noise point of the reduced model has a faulty location near it.
* `linked_of_not_harmless`: **a fault set that is not harmless has a linked set of
  `⌊L / 4⌋ / 3232768 + 1` locations**, for the gap `12931072 s ^ 2`.
* `expands_linkedFaults`: the expansion of this event, for `p ≤ linkedRate`, about `10 ^ (-212)`.
* `harmless_threshold`, `memory_threshold_linked`: for stochastic noise this gives a threshold for
  the rate of the circuit itself, without the roots of `circuit_threshold`. The exponent is smaller:
  neither of the two theorems contains the other.
-/

open Finset Matrix SignedNoise LinkedSets

namespace SweepRule.Unitary

variable {L T : ℕ}

/-! ### A distance of the locations -/

/-- The size of a displacement on the torus: the largest coordinate. -/
def circ' (x : Vertex 4 L) : ℕ := univ.sup fun i => (x i).valMinAbs.natAbs

theorem circ'_le {x : Vertex 4 L} {r : ℕ} : circ' x ≤ r ↔ ∀ i, (x i).valMinAbs.natAbs ≤ r := by
  simp [circ']

theorem circ'_add_le (x y : Vertex 4 L) : circ' (x + y) ≤ circ' x + circ' y :=
  circ'_le.2 fun i => (ZMod.natAbs_valMinAbs_add_le _ _).trans
    ((Int.natAbs_add_le _ _).trans
      (add_le_add (circ'_le.1 (le_refl (circ' x)) i) (circ'_le.1 (le_refl (circ' y)) i)))

theorem circ'_neg (x : Vertex 4 L) : circ' (-x) = circ' x := by
  simp only [circ', Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]

theorem circ'_sub_comm (x y : Vertex 4 L) : circ' (x - y) = circ' (y - x) := by
  rw [← circ'_neg, neg_sub]

theorem circ'_sub_le (x y z : Vertex 4 L) : circ' (x - z) ≤ circ' (x - y) + circ' (y - z) := by
  simpa using circ'_add_le (x - y) (y - z)

/-- Small integers. -/
theorem natAbs_cast_le (hL : 8 ≤ L) {a : ℤ} {r : ℕ} (ha : a.natAbs ≤ r) (hr : r ≤ 2) :
    (a : ZMod L).valMinAbs.natAbs ≤ r := by
  have : NeZero L := ⟨by omega⟩
  rwa [(ZMod.valMinAbs_spec (a : ZMod L) a).2 ⟨rfl, by constructor <;> omega⟩]

/-- The position in the coordinates of the even half rounds. -/
def sg (h : ℕ) (v : Vertex 4 L) : Vertex 4 L := if h % 2 = 0 then v else -v

theorem circ'_sg (h : ℕ) (v w : Vertex 4 L) : circ' (sg h v - sg h w) = circ' (v - w) := by
  unfold sg
  split_ifs
  · rfl
  · rw [neg_sub_neg, circ'_sub_comm]

/-- **The distance of two locations** in time (half rounds) and space. -/
def dist (l l' : CLoc T L) : ℕ :=
  max ((l.1.1 : ℤ) - l'.1.1).natAbs (circ' (sg l.1.1 l.2.1 - sg l'.1.1 l'.2.1))

theorem dist_comm (l l' : CLoc T L) : dist l l' = dist l' l := by
  have h : ((l.1.1 : ℤ) - l'.1.1).natAbs = ((l'.1.1 : ℤ) - l.1.1).natAbs := by omega
  rw [dist, dist, h, circ'_sub_comm]

/-- **Balls** have at most `5632 (r + 1) ^ 5` locations. -/
theorem card_ball_le [NeZero L] (l : CLoc T L) (r : ℕ) :
    #{l' | dist l l' ≤ r} ≤ 5632 * (r + 1) ^ 5 := by
  let B : Finset (ZMod L) := univ.filter fun x => x.valMinAbs.natAbs ≤ r
  have hB : #B ≤ 2 * r + 1 := by
    refine (card_le_card_of_injOn (t := Icc (-(r : ℤ)) r) ZMod.valMinAbs (fun x hx => ?_)
      ZMod.injective_valMinAbs.injOn).trans (by rw [Int.card_Icc]; omega)
    have := (mem_filter.1 hx).2
    exact mem_coe.2 (mem_Icc.2 (by omega))
  let H := Icc ((l.1.1 : ℕ) - r) (l.1.1 + r)
  have hH : #H ≤ 2 * r + 1 := by rw [Nat.card_Icc]; omega
  have hinj : ∀ h (v w : Vertex 4 L), sg h v = sg h w → v = w := fun h v w hvw => by
    unfold sg at hvw
    split_ifs at hvw
    exacts [hvw, neg_injective hvw]
  let t := (H ×ˢ Fintype.piFinset fun _ : Fin 4 => B) ×ˢ (univ : Finset (Fin 11 × Finset (Fin 4)))
  have ht : #t ≤ (2 * r + 1) * (2 * r + 1) ^ 4 * 176 := by
    rw [card_product, card_product, Fintype.card_piFinset, prod_const, card_univ, card_univ,
      Fintype.card_fin]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset]
    exact Nat.mul_le_mul (Nat.mul_le_mul hH (Nat.pow_le_pow_left hB 4)) (by norm_num)
  refine (card_le_card_of_injOn (t := t) (fun l' => (((l'.1.1 : ℕ),
    sg l.1.1 l.2.1 - sg l'.1.1 l'.2.1), (l'.1.2, l'.2.2))) (fun l' hl' => ?_)
      fun l₁ _ l₂ _ h => ?_).trans (ht.trans ?_)
  · have h1 := max_le_iff.1 (mem_filter.1 hl').2
    have h2 := h1.1
    refine mem_coe.2 (mem_product.2 ⟨mem_product.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩,
      mem_univ _⟩)
    exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, circ'_le.1 h1.2 i⟩
  · obtain ⟨⟨h₁, m₁⟩, v₁, S₁⟩ := l₁
    obtain ⟨⟨h₂, m₂⟩, v₂, S₂⟩ := l₂
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h
    obtain rfl := Fin.ext h3
    rw [hinj _ _ _ (sub_right_injective h4), h5, h6]
  · calc (2 * r + 1) * (2 * r + 1) ^ 4 * 176 = 176 * (2 * r + 1) ^ 5 := by ring
      _ ≤ 176 * (2 * (r + 1)) ^ 5 := by gcongr; omega
      _ = _ := by ring

/-! ### The causes of the noise points -/

theorem circ'_e (hL : 8 ≤ L) (i : Fin 4) : circ' (e i : Vertex 4 L) ≤ 1 := circ'_le.2 fun j => by
  have := natAbs_cast_le hL (a := if j = i then 1 else 0) (r := 1) (by split_ifs <;> simp)
    (by omega)
  convert this using 3
  simp [e, Pi.single_apply]

theorem circ'_shift (hL : 8 ≤ L) (I : Finset (Fin 4)) : circ' (Dim.shift I : Vertex 4 L) ≤ 1 :=
  circ'_le.2 fun j => by
    have := natAbs_cast_le hL (a := if j ∈ I then 1 else 0) (r := 1) (by split_ifs <;> simp)
      (by omega)
    convert this using 3
    simp [Dim.shift, e, Finset.sum_apply, Pi.single_apply]

theorem circ'_of_mem_ball (hL : 8 ≤ L) {c d : Cell 4 L} (h : c ∈ ball d) :
    circ' (c.1 - d.1) ≤ 1 := by
  obtain ⟨⟨o, S⟩, -, rfl⟩ := mem_image.1 h
  rcases o with _ | ⟨j, b⟩
  · simp [circ']
  · cases b <;> simpa [circ'_neg] using circ'_e hL j

theorem sg_congr {h s : ℕ} (hs : h % 2 = s % 2) (v : Vertex 4 L) : sg h v = sg s v := by
  rw [sg, sg, hs]

theorem sg_neg {h s : ℕ} (hs : h % 2 ≠ s % 2) (v : Vertex 4 L) : sg s v = sg h (-v) := by
  unfold sg
  split_ifs <;> first | omega | simp

/-- **A location that causes a fault of the reduced model is near it.** -/
theorem near_of_causes (hL : 8 ≤ L) {s : ℕ} (hs : s ≤ 1) {l : CLoc T L}
    {z : Dim.Loc (T + 1) 4 L} (h : Causes s l z) :
    ((l.1.1 : ℕ) + 1 ≤ 2 * (z.1 + 1) ∧ 2 * ((z.1 : ℕ) + 1) ≤ l.1.1 + 4) ∧
      circ' (sg l.1.1 l.2.1 - sg s z.2.1) ≤ 2 := by
  obtain ⟨q, hq, h⟩ := h
  have h1 := circ'_of_mem_ball hL (mem_ball_supp hq)
  have key : ∀ d : Cell 4 L, q ∈ ball d → circ' (sg l.1.1 l.2.1 - sg l.1.1 d.1) ≤ 2 :=
    fun d hd => by
      rw [circ'_sg]
      exact (circ'_sub_le _ q.1 _).trans (add_le_add h1 (circ'_of_mem_ball hL hd))
  rcases h with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;> refine ⟨by omega, ?_⟩
  · rw [← sg_congr (h := l.1.1) (s := s) (by omega) z.2.1]
    exact key _ (mem_ball_near (mem_union_left _ (mem_union_left _ h2)))
  · rw [← sg_congr (h := l.1.1) (s := s) (by omega) z.2.1]
    exact key _ (mem_ball_near (mem_union_left _ (mem_union_right _ h2)))
  · rw [sg_neg (h := l.1.1) (s := s) (by omega) z.2.1]
    exact key (Dim.dualCell z.2) (mem_ball_near (mem_union_right _ h2))

variable [NeZero L] {P : ℕ → ℕ → Frame L} {Φ : Finset (CLoc T L)}

/-- The noise points of a sector, for the fault set of the reduced model. -/
noncomputable def noise (P : ℕ → ℕ → Frame L) (T s : ℕ) : ℕ → Set (Vertex 4 L) :=
  Dim.noiseSet (Dim.newErrors (faultSet P T s)) (Dim.measurementErrors (faultSet P T s))

omit [NeZero L] in
/-- The cause of a noise point, for any fault set `Ψ` of the reduced model. -/
theorem exists_cause_of {Ψ : Finset (Dim.Loc (T + 1) 4 L)} {s : ℕ}
    (hΨ : ∀ z ∈ Ψ, ∃ l ∈ Φ, Causes s l z) {n : ℕ} {w : Vertex 4 L}
    (h : w ∈ Dim.noiseSet (Dim.newErrors Ψ) (Dim.measurementErrors Ψ) n) :
    ∃ l ∈ Φ, ∃ (z : Dim.Loc (T + 1) 4 L) (q : Dim.Place 4),
      q ∈ Dim.places 4 ∧ Causes s l z ∧ n = z.1 + 1 ∧
        w = z.2.1 + (Dim.shift q.1 + Dim.shift q.2.1) := by
  obtain ⟨t, rfl, q, hq, hz⟩ := Dim.exists_place h
  obtain ⟨l, hl, hc⟩ := hΨ _ hz
  refine ⟨l, hl, _, q, hq, hc, rfl, ?_⟩
  simp only [Dim.locAt]
  abel

theorem causes_of_mem_faultSet (hP : Compat P Φ) {s : ℕ} (hs : s ≤ 1) :
    ∀ z ∈ faultSet P T s, ∃ l ∈ Φ, Causes s l z := fun _ hz =>
  (exists_mem_of_ne hP hs (mem_filter.1 hz).2).2

/-- **The cause of a noise point**: a fault `z` of the reduced model at one of 352 places, and a
faulty location of the circuit that causes it. -/
theorem exists_cause (hP : Compat P Φ) {s : ℕ} (hs : s ≤ 1) {n : ℕ} {w : Vertex 4 L}
    (h : w ∈ noise P T s n) : ∃ l ∈ Φ, ∃ (z : Dim.Loc (T + 1) 4 L) (q : Dim.Place 4),
      q ∈ Dim.places 4 ∧ Causes s l z ∧ n = z.1 + 1 ∧
        w = z.2.1 + (Dim.shift q.1 + Dim.shift q.2.1) :=
  exists_cause_of (causes_of_mem_faultSet hP hs) h

/-! ### The walk -/

omit [NeZero L] in
/-- One step of a walk. -/
theorem pos_succ (hL : 8 ≤ L) {m : ℕ} (z : ℕ × Vertex 4 L) (δ : Fin m → Dim.Stp 4) (j : ℕ) :
    ((Dim.pos z δ (j + 1)).1 ≤ (Dim.pos z δ j).1 + 1 ∧
      (Dim.pos z δ j).1 ≤ (Dim.pos z δ (j + 1)).1 + 1) ∧
        circ' ((Dim.pos z δ (j + 1)).2 - (Dim.pos z δ j).2) ≤ 2 := by
  constructor
  · simp only [Dim.pos, sum_range_succ]
    have h : ((if h : j < m then (δ ⟨j, h⟩).time else 0 : ℤ)).natAbs ≤ 1 := by
      split_ifs
      · unfold Dim.Stp.time; omega
      · simp
    omega
  · refine circ'_le.2 fun i => ?_
    have h := natAbs_cast_le hL (a := if h : j < m then (δ ⟨j, h⟩).space i else 0) (r := 2) (by
      split_ifs
      · unfold Dim.Stp.space; omega
      · simp) le_rfl
    convert h using 3
    simp only [Dim.pos, Dim.proj, sum_range_succ, Pi.sub_apply, Pi.add_apply]
    push_cast
    ring

omit [NeZero L] in
theorem pos_add (hL : 8 ≤ L) {m : ℕ} (z : ℕ × Vertex 4 L) (δ : Fin m → Dim.Stp 4) (j k : ℕ) :
    ((Dim.pos z δ (j + k)).1 ≤ (Dim.pos z δ j).1 + k ∧
      (Dim.pos z δ j).1 ≤ (Dim.pos z δ (j + k)).1 + k) ∧
        circ' ((Dim.pos z δ (j + k)).2 - (Dim.pos z δ j).2) ≤ 2 * k := by
  induction k with
  | zero => simp [circ']
  | succ k ih =>
    have h := pos_succ hL z δ (j + k)
    have h2 := circ'_sub_le (Dim.pos z δ (j + k + 1)).2 (Dim.pos z δ (j + k)).2 (Dim.pos z δ j).2
    rw [← add_assoc]
    omega

open Classical in
/-- A crowded walk gives a large linked set of faulty locations, for any fault set `Ψ` of the
reduced model with causes in `Φ`. -/
theorem linked_of_crowded_of (hL : 8 ≤ L) {Ψ : Finset (Dim.Loc (T + 1) 4 L)} {s : ℕ}
    (hs : s ≤ 1) (hΨ : ∀ z ∈ Ψ, ∃ l ∈ Φ, Causes s l z) {α m : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m)
    (h : Dim.Crowded (Dim.noiseSet (Dim.newErrors Ψ) (Dim.measurementErrors Ψ)) α m) :
    ∃ F ⊆ Φ, Linked dist (fun s => 64 * α * 2464 * s ^ 2) F ∧ m / (16 * α * 2464) + 1 ≤ #F := by
  obtain ⟨z₀, δ, J, h0, hJ, hinj, hn⟩ := h
  obtain ⟨l₀, -, f₀, q₀, -⟩ := exists_cause_of hΨ h0
  have : Nonempty (CLoc T L) := ⟨l₀⟩
  have : Nonempty (Dim.Loc (T + 1) 4 L) := ⟨f₀⟩
  choose! l hl f q hq hc hf hw using fun j hj => exists_cause_of hΨ (hn j hj)
  refine exists_linked_of_walk hα (by norm_num) hm dist_comm hl (fun j hj k hk hjk => ?_)
    (fun a => ?_) hJ
  · -- the distance of two causes
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hjk)
    have h1 := pos_add hL z₀ δ j i
    rw [← hi] at h1
    have hnear : ∀ j ∈ J, circ' (sg (l j).1.1 (l j).2.1 - sg s (Dim.pos z₀ δ j).2) ≤ 4 :=
      fun j hj => by
        have h1 := circ'_sub_le (sg (l j).1.1 (l j).2.1) (sg s (f j).2.1)
          (sg s (Dim.pos z₀ δ j).2)
        have h2 := (near_of_causes hL hs (hc j hj)).2
        have h3 : circ' (sg s (f j).2.1 - sg s (Dim.pos z₀ δ j).2) ≤ 1 + 1 := by
          rw [circ'_sg, circ'_sub_comm, hw j hj, add_sub_cancel_left]
          exact (circ'_add_le _ _).trans (add_le_add (circ'_shift hL _) (circ'_shift hL _))
        omega
    have h2 := (near_of_causes hL hs (hc j hj)).1
    have h3 := (near_of_causes hL hs (hc k hk)).1
    have h4 := hf j hj
    have h5 := hf k hk
    refine max_le (by omega) ?_
    refine (circ'_sub_le _ (sg s (Dim.pos z₀ δ j).2) _).trans ?_
    have h6 := circ'_sub_le (sg s (Dim.pos z₀ δ j).2) (sg s (Dim.pos z₀ δ k).2)
      (sg (l k).1.1 (l k).2.1)
    have h9 : circ' (sg s (Dim.pos z₀ δ j).2 - sg s (Dim.pos z₀ δ k).2) =
        circ' ((Dim.pos z₀ δ k).2 - (Dim.pos z₀ δ j).2) := by rw [circ'_sg, circ'_sub_comm]
    have h10 := circ'_sub_comm (sg s (Dim.pos z₀ δ k).2) (sg (l k).1.1 (l k).2.1)
    have h7 := hnear j hj
    have h8 := hnear k hk
    omega
  · -- the number of noise points with the same cause
    refine (card_le_card_of_injOn (t := (univ.filter fun z => Causes s a z) ×ˢ Dim.places 4)
      (fun j => (f j, q j)) (fun j hj => ?_) fun j hj k hk hjk => ?_).trans ?_
    · obtain ⟨h1, rfl⟩ := mem_filter.1 hj
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hc j h1⟩, hq j h1⟩)
    · have hj := (mem_filter.1 hj).1
      have hk := (mem_filter.1 hk).1
      obtain ⟨h1, h2⟩ := Prod.mk.inj hjk
      exact hinj hj hk (Prod.ext (by rw [hf j hj, hf k hk, h1]) (by rw [hw j hj, hw k hk, h1, h2]))
    · rw [card_product]
      exact Nat.mul_le_mul (card_effects_le s a) Dim.placeCount_eq.2.le

open Classical in
/-- **A crowded walk of noise points gives a large linked set of faulty locations.** -/
theorem linked_of_crowded (hL : 8 ≤ L) (hP : Compat P Φ) {s : ℕ} (hs : s ≤ 1) {α m : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (h : Dim.Crowded (noise P T s) α m) :
    ∃ F ⊆ Φ, Linked dist (fun s => 64 * α * 2464 * s ^ 2) F ∧ m / (16 * α * 2464) + 1 ≤ #F :=
  linked_of_crowded_of hL hs (causes_of_mem_faultSet hP hs) hα hm h

/-! ### The event -/

/-- The gap of the linked sets. -/
def gap (s : ℕ) : ℕ := 12931072 * s ^ 2

/-- The number of faults that a failure needs. -/
def failSize (L : ℕ) : ℕ := L / 4 / 3232768 + 1

/-- The event that contains all failures: a large linked set of faults. -/
def LinkedFaults (Φ : Finset (CLoc T L)) : Prop := ∃ F ⊆ Φ, Linked dist gap F ∧ failSize L ≤ #F

/-- **A fault set that is not harmless has a large linked set.** -/
theorem linked_of_not_harmless (hL : 8 ≤ L) (h : ¬ Harmless Φ) : LinkedFaults Φ := by
  obtain ⟨P, hP, h⟩ : ∃ P, Compat P Φ ∧ ¬ Restored P (T + 1 + L) := by
    by_contra! h1
    exact h (harmless_of_restored h1)
  obtain ⟨s, hs, h1⟩ : ∃ s ≤ 1, ¬ Good L T (faultSet P T s) := by
    by_contra! h1
    exact h (restored_of_good hP (h1 0 (by omega)) (h1 1 le_rfl))
  have h2 : Dim.Crowded (noise P T s) (Dim.rate 4) (L / 4) := by
    by_contra h2
    refine h1 (Dim.mem_boundaries_errors (fun _ => Dim.isEroding_toomRule)
      (Dim.isChain_newErrors _) (by norm_num) (m := L / 4) (by omega) (by omega) (by omega)
      (by omega) (fun t ht => ⟨?_, ?_⟩) h2)
    · funext c
      exact ite_eq_right fun ⟨_, h, _⟩ => absurd h (not_lt.2 ht)
    · funext c
      exact ite_eq_right fun ⟨_, h, _⟩ => absurd h (not_lt.2 ht)
  exact linked_of_crowded hL hP hs (α := 82) (by norm_num) (by omega) h2

/-- The threshold for the rate of the circuit, `exp (-477) / 45056`, about `10 ^ (-212)`. -/
noncomputable def linkedRate : ℝ := linkThreshold 5632 5 17

theorem gap_le_exp (s : ℕ) : (gap s : ℝ) + 1 ≤ Real.exp ((17 : ℕ) * √s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [gap]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hu : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 hs1
  have h1 : (12931073 : ℝ) ≤ Real.exp 17 := by
    calc (12931073 : ℝ) ≤ 2.7 ^ 17 := by norm_num
      _ ≤ Real.exp 1 ^ 17 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 : (s : ℝ) ^ 2 ≤ Real.exp (17 * (√s - 1)) := by
    calc (s : ℝ) ^ 2 = √(s : ℝ) ^ 4 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ Real.exp (√s - 1) ^ 4 := by gcongr; linarith [Real.add_one_le_exp (√(s : ℝ) - 1)]
      _ = Real.exp (4 * (√s - 1)) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  calc (gap s : ℝ) + 1 ≤ 12931073 * (s : ℝ) ^ 2 := by
        unfold gap; push_cast; nlinarith
    _ ≤ Real.exp 17 * Real.exp (17 * (√s - 1)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- The bound: `N` is the number `352 T L ^ 4` of locations. -/
noncomputable def linkedBound (T L : ℕ) (p : ℝ) : ℝ :=
  Real.exp ((352 * T * L ^ 4 : ℕ) * (p / linkedRate) ^ failSize L) - 1

/-- **The event has an expansion with signed weights**, whose size is `linkedBound`. -/
theorem expands_linkedFaults {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ linkedRate) :
    ∃ ε ≤ linkedBound T L p, Expands p Set.univ
      (fun Φ : Finset (CLoc T L) => ind (LinkedFaults Φ)) ε := by
  have h := expands_linked (V := CLoc T L) (δ := dist) (g := gap) dist_comm
    (fun a b h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) (c := 5632) (D := 5) (a := 17)
    (by norm_num) card_ball_le gap_le_exp hp hpp (failSize L)
  have hN : Fintype.card (CLoc T L) = 352 * T * L ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_pi,
      ZMod.card, prod_const, card_univ]
    ring
  rwa [hN] at h

/-! ### Stochastic noise -/

open Classical in
/-- The probability of a large linked set of faults, for local stochastic noise. -/
theorem sum_linkedFaults_le {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ linkedRate)
    {w : Finset (CLoc T L) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with LinkedFaults Φ, w Φ ≤ linkedBound T L p := by
  obtain ⟨ε, hε, hexp⟩ := expands_linkedFaults (T := T) (L := L) hp hpp
  have hloc : IsLocalBounded w 1 p := fun S => by
    rw [Real.norm_of_nonneg (sum_nonneg fun Φ _ => hw.nonneg Φ), one_mul]
    simpa using hw.sum_superset_le S
  have h := hexp.norm_sum_le hloc zero_le_one
  rw [one_mul] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h.trans hε))
  rw [sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  split_ifs with h2
  · rw [ind_true h2, one_smul]
  · rw [ind_false h2, zero_smul]

open Classical in
/-- **A threshold for the rate of the circuit itself.** For local stochastic noise with the rate
`p ≤ linkedRate`, about `10 ^ (-212)`, the fault set is not `Harmless` with probability at most
`exp (352 T L ^ 4 (p / linkedRate) ^ (⌊L / 4⌋ / 3232768 + 1)) - 1`.

In `circuit_threshold` the threshold is `(thresholdRate 4 / causes) ^ 7`, less than
`10 ^ (-10 ^ 6)`, since every step of the reduction takes a root of the rate. Its exponent is
larger, though: here the bound improves with `L` only from `L = 12931072` on. The limits are those
of `circuit_threshold`. -/
theorem harmless_threshold (hL : 8 ≤ L) {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ linkedRate)
    {w : Finset (CLoc T L) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ Harmless Φ, w Φ ≤ linkedBound T L p :=
  (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_filter.2 ⟨mem_univ _,
    linked_of_not_harmless hL (mem_filter.1 h).2⟩) fun Φ _ _ => hw.nonneg Φ).trans
      (sum_linkedFaults_le hp hpp hw)

/-- **The memory for arbitrary noise on random faulty locations**, with the threshold `linkedRate`.
Everything else is as in `memory_threshold`: `Ψ` is a unit vector of data, environment and a
reference system, with encoded data, and for every fault set `Φ` there is an adversary `U Φ`. -/
theorem memory_threshold_linked (hL : 8 ≤ L) {p : ℝ} (hp : 0 ≤ p) (hpp : p ≤ linkedRate)
    {w : Finset (CLoc T L) → ℝ} (hw : IsLocalStochastic w fun _ => p) {E R : Type} [Fintype E]
    [DecidableEq E] [Fintype R] [DecidableEq R]
    {U : Finset (CLoc T L) → (ℕ → Anc L → F2) → ℕ →
      Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hU : ∀ Φ, IsAdversary Φ (U Φ)) {Ψ : ((Dat L → F2) × E) × R → ℂ}
    (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (∑ Φ, (w Φ : ℂ) • output Φ (U Φ) Ψ) (reduced Ψ) ≤ linkedBound T L p := by
  classical
  refine (LogicalQubits.traceDistance_mixture_le hw.nonneg hw.sum_eq_one (fun Φ _ => ?_)
    (reduced_state Ψ).1 ((reduced_state Ψ).2.trans h1) (fun Φ => ¬ Harmless Φ)
    fun Φ _ h => output_eq (decouples_of_harmless (not_not.1 h)) (hU Φ) hΨ).trans ?_
  · exact ⟨(output_state (hU Φ) Ψ).1, (output_state (hU Φ) Ψ).2.trans h1⟩
  · convert harmless_threshold hL hp hpp hw

end SweepRule.Unitary
