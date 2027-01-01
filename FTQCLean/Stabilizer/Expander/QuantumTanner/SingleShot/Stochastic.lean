/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.Rounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Single-shot decoding under local stochastic noise

`T` rounds of single-shot decoding of bit flips, with faults drawn from a local stochastic
distribution. A round has a location for each qubit (a fresh data error) and for each entry of
the syndrome array at each check vertex (syndrome noise). A fault path is a set of locations; the
adversary picks the data errors and the syndrome noise supported on the faulty locations.

* If no round has more than `k` faults, then whatever the adversary does, the accumulated error
  stays equivalent modulo `C_X` to a word of weight at most `b` through all `T` rounds,
  provided `(1 + Δ K) k ≤ b` and `b`, `k` satisfy the smallness conditions of
  `QuantumTanner.singleShot_round` (`singleShot_rounds_of_faults`).
* Under local stochastic noise of rate `p`, some round has more than `k` faults with probability
  at most `T · C(m, k + 1) · p ^ (k + 1) ≤ T · (e m p / (k + 1)) ^ (k + 1)`, where `m` is the
  number of locations per round (`sum_bad_le`, `choose_mul_pow_le_exp`).

With `k` a constant fraction of the number of qubits and `p` below a constant, the failure
probability over `T` rounds is at most `T · 2^{-(k+1)}`, exponentially small in the code length.

## Main results

* `QuantumTanner.singleShot_rounds_of_faults`: the deterministic statement.
* `QuantumTanner.sum_bad_le`: the probability that some round has too many faults.
* `QuantumTanner.singleShot_stochastic`: both together.
* `QuantumTanner.singleShot_stochastic_exp`: failure probability at most `T · 2^{-(k+1)}` when
  `2 e (3 |G| Δ²) p ≤ k + 1`.
-/

open Finset LinearCode

/-- `C(m, j) q^j ≤ (e m q / j)^j`. -/
theorem choose_mul_pow_le_exp (m j : ℕ) (hj : 0 < j) {q : ℝ} (hq : 0 ≤ q) :
    (m.choose j : ℝ) * q ^ j ≤ (Real.exp 1 * m * q / j) ^ j := by
  have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
  have h2 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j :=
    Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hexp : Real.exp j = Real.exp 1 ^ j := by rw [← Real.exp_natCast_mul, mul_one]
  calc (m.choose j : ℝ) * q ^ j ≤ (m : ℝ) ^ j / j.factorial * q ^ j :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hq j)
    _ = (m * q / j) ^ j * ((j : ℝ) ^ j / j.factorial) := by
        rw [div_pow, mul_pow]
        field_simp
    _ ≤ (m * q / j) ^ j * Real.exp j := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * m * q / j) ^ j := by
        rw [hexp, ← mul_pow]
        ring

/-- With `2 e m q ≤ j`, `C(m, j) q^j ≤ 2^{-j}`. -/
theorem choose_mul_pow_le_half_pow (m j : ℕ) (hj : 0 < j) {q : ℝ} (hq : 0 ≤ q)
    (hmq : 2 * Real.exp 1 * m * q ≤ j) : (m.choose j : ℝ) * q ^ j ≤ (1 / 2) ^ j := by
  refine (choose_mul_pow_le_exp m j hj hq).trans (pow_le_pow_left₀ (by positivity) ?_ j)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  rw [div_le_iff₀ hjr]
  linarith

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-! ### Fault paths -/

/-- Errors supported on two disjoint sets of locations of round `t` have total weight at most the
number of faults of that round. -/
theorem hammingNorm_add_le_of_disjoint {Loc X Y : Type*} [Fintype X] [Fintype Y]
    {T : ℕ} (Φ : Finset (Fin T × Loc)) (t : Fin T) (i : X → Loc)
    (j : Y → Loc) (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ x y, i x ≠ j y) (f : X → F2) (g : Y → F2)
    (hf : ∀ x, f x ≠ 0 → (t, i x) ∈ Φ) (hg : ∀ y, g y ≠ 0 → (t, j y) ∈ Φ) :
    hammingNorm f + hammingNorm g ≤ #(Φ.filter (·.1 = t)) := by
  classical
  set S1 : Finset X := {x | f x ≠ 0}
  set S2 : Finset Y := {y | g y ≠ 0}
  let e1 : X ↪ Fin T × Loc := ⟨fun x => (t, i x), fun a b h => hi (by simpa using h)⟩
  let e2 : Y ↪ Fin T × Loc := ⟨fun y => (t, j y), fun a b h => hj (by simpa using h)⟩
  have hsub : S1.map e1 ∪ S2.map e2 ⊆ Φ.filter (·.1 = t) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hf x (Finset.mem_filter.1 hx).2, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨hg y (Finset.mem_filter.1 hy).2, rfl⟩
  have hdisj : Disjoint (S1.map e1) (S2.map e2) := by
    refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hz1
    obtain ⟨y, -, h⟩ := Finset.mem_map.1 hz2
    have h' : ((t, j y) : Fin T × Loc) = (t, i x) := h
    exact hij x y (Prod.ext_iff.1 h').2.symm
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
  exact this

theorem sum_hammingNorm_curry {V I : Type*} [Fintype V] [Fintype I] (ζ : V × I → F2) :
    ∑ v, hammingNorm (fun i => ζ (v, i)) = hammingNorm ζ := by
  classical
  have h1 : hammingNorm ζ = ∑ r : V × I, if ζ r ≠ 0 then 1 else 0 := Finset.card_filter _ _
  have h2 : ∀ v, hammingNorm (fun i => ζ (v, i)) = ∑ i : I, if ζ (v, i) ≠ 0 then 1 else 0 :=
    fun v => Finset.card_filter _ _
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => h2 v

variable (A B) in
/-- The locations of a round: a qubit, for a data error, or an entry of the syndrome array at a
check vertex, for syndrome noise. -/
abbrev RoundLoc := Sq A B ⊕ (Bool × G) × (A × B)

omit [Group G] [DecidableEq G] in
/-- Errors supported on the faults of round `t` have total weight at most the number of faults of
that round. -/
theorem hammingNorm_add_noiseWt_le {T : ℕ} (Φ : Finset (Fin T × RoundLoc A B)) (t : Fin T)
    (f : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hf : ∀ q, f q ≠ 0 → (t, Sum.inl q) ∈ Φ)
    (hη : ∀ v p, η v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) :
    hammingNorm f + noiseWt η ≤ #(Φ.filter (·.1 = t)) := 
  (congrArg (hammingNorm f + ·) (sum_hammingNorm_curry fun vp => η vp.1 vp.2)).trans_le
    (hammingNorm_add_le_of_disjoint Φ t Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
      (fun _ _ => Sum.inl_ne_inr) f (fun vp => η vp.1 vp.2) hf fun vp => hη vp.1 vp.2)

/-- Each round has as many locations as `RoundLoc`. -/
theorem card_filter_fst_eq {T : ℕ} {X : Type*} [Fintype X] (t : Fin T) :
    #((Finset.univ : Finset (Fin T × X)).filter (·.1 = t)) = Fintype.card X := by
  classical
  have : (Finset.univ : Finset (Fin T × X)).filter (·.1 = t) = {t} ×ˢ Finset.univ := by
    ext ⟨t', x⟩
    simp [eq_comm]
  rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

/-- **The probability that some round has more than `k` faults** is at most
`T · C(m, k + 1) · p^(k + 1)` under local stochastic noise of rate `p`, with `m` locations per
round. -/
theorem sum_bad_le {X : Type*} [Fintype X] [DecidableEq X] {T : ℕ}
    {w : Finset (Fin T × X) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (k : ℕ) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤
      T * ((Fintype.card X).choose (k + 1) * p ^ (k + 1)) := by
  classical
  set R : Fin T → Finset (Fin T × X) := fun t => Finset.univ.filter (·.1 = t)
  have hR : ∀ t, #(R t) = Fintype.card X := fun t => card_filter_fst_eq t
  have hfilt : (Finset.univ.filter fun Φ : Finset (Fin T × X) =>
      ∃ t : Fin T, k < #(Φ.filter (·.1 = t))) ⊆
      Finset.univ.biUnion (fun t => Finset.univ.filter fun Φ => k < #(Φ ∩ R t)) := by
    intro Φ hΦ
    obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hΦ).2
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have : Φ ∩ R t = Φ.filter (·.1 = t) := by
      ext z
      simp [R]
    rw [this]
    exact ht
  calc ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ
      ≤ ∑ Φ ∈ Finset.univ.biUnion (fun t => Finset.univ.filter fun Φ => k < #(Φ ∩ R t)), w Φ :=
        Finset.sum_le_sum_of_subset_of_nonneg hfilt fun _ _ _ => hw.nonneg _
    _ ≤ ∑ t, ∑ Φ with k < #(Φ ∩ R t), w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ t : Fin T, (#(R t)).choose (k + 1) * p ^ (k + 1) :=
        Finset.sum_le_sum fun t _ => hw.sum_card_inter_le (R t) k fun _ _ => le_rfl
    _ = T * ((Fintype.card X).choose (k + 1) * p ^ (k + 1)) := by
        simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Group G] [DecidableEq G] in
/-- A round has `3 |G| Δ²` locations: `|G| Δ²` qubits and `2 |G|` check vertices with `Δ²` array
entries each. -/
theorem card_roundLoc (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (RoundLoc A B) = 3 * Fintype.card G * Δ ^ 2 := by
  simp only [RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hA, hB,
    Fintype.card_bool]
  ring

/-- The fault paths with more than `k` faults in some round have probability at most
`T · 2^{-(k+1)}` when a round has at most `m` locations and `2 e m p ≤ k + 1`. -/
theorem sum_bad_le_half_pow {X : Type*} [Fintype X] [DecidableEq X] {T m : ℕ}
    {w : Finset (Fin T × X) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hm : Fintype.card X ≤ m) (k : ℕ) (hp : 2 * Real.exp 1 * m * p ≤ k + 1) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) := by
  refine (sum_bad_le hw k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hc : ((Fintype.card X).choose (k + 1) : ℝ) ≤ m.choose (k + 1) := by
    exact_mod_cast Nat.choose_le_choose (k + 1) hm
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)).trans
    (choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) hp0 (by exact_mod_cast hp))

omit [Group G] [DecidableEq G] in
/-- The fault paths with more than `k` faults in some round have probability at most
`T · 2^{-(k+1)}` when `2 e (3 |G| Δ²) p ≤ k + 1`. -/
theorem sum_bad_roundLoc_le (hA : A.card = Δ) (hB : B.card = Δ) {T : ℕ}
    [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ)
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) := 
  sum_bad_le_half_pow hw hp0 (card_roundLoc hA hB).le k hp

/-! ### Rounds driven by fault counts -/

/-- `(1 + Δ K) |η| + |f| ≤ (1 + Δ K) k` when `|f| + |η| ≤ k`. -/
theorem mul_add_le_of_faults {ε α δ f n k : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hf : 0 ≤ f) (hk : f + n ≤ k) :
    (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * n + f ≤
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k := by
  have hK : 0 ≤ Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by positivity
  nlinarith [mul_nonneg hK hf, mul_le_mul_of_nonneg_left hk hK]

variable {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
  (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
  (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d) (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
  (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hL : 0 ≤ L) (hlamA : 0 ≤ lamA)
  (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ) (hlB : lamB ^ 2 ≤ L * Δ)
  (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
  (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
  (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
  (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)

include hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig

/-- **Single-shot rounds with few faults per round.** Over `T` rounds, if every round has
`|f t| + |η t| ≤ k`, `(1 + Δ K) k ≤ b`, and `b`, `k` satisfy the smallness conditions of
`singleShot_round`, then through round `T` the accumulated error is equivalent modulo `C_X` to a
word of weight at most `b`. -/
theorem singleShot_rounds_of_faults {dX : ℝ}
    (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX → x ∈ (code CA CB).C_X)
    (T : ℕ) (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA CB)
    (hreach : ∀ t < T, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t < T, ∀ L',
      ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + noiseWt (η t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX) :
    ∀ t ≤ T, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b := by
  simp only [mismatch_eq_mismatchU, noisySyn_eq_noisySynU, output_eq_outputU] at hreach hfinal hx
  refine exists_equiv_of_rounds hx hx0 (fun t ht => ?_) fun t ht y hxy hy =>
    singleShotU_round_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
      hlA hlB hspA hspB hαL hαδ hbig (true, false)
      (fun z hz => (mem_dual_C_Z_iff z).1 ((code CA CB).orth hz))
      (fun z hz => hdist z ((mem_dual_C_Z_iff z).2 hz))
      hxy hy ?_ hn1 hn2 hX (hreach t ht) (hfinal t ht)
  · exact (mul_add_le_of_faults hε hρ hα hδ (Nat.cast_nonneg _) (hfault t ht)).trans hbk
  · linarith [hfault t ht, (Nat.cast_nonneg (hammingNorm (f t)) : (0 : ℝ) ≤ hammingNorm (f t))]

/-- **Single-shot decoding under local stochastic noise.** Over `T` rounds with faults drawn from
a local stochastic distribution `w` of rate `p` on the locations `Fin T × RoundLoc A B`:

* the fault paths with more than `k` faults in some round have total probability at most
  `T · C(m, k + 1) · p^(k + 1)`, `m = |RoundLoc A B|`;
* on every other fault path, for any data errors and syndrome noise supported on the faults and
  any decoder runs, the accumulated error stays equivalent modulo `C_X` to a word of weight at
  most `b` through round `T`, under the conditions of `singleShot_rounds_of_faults`. -/
theorem singleShot_stochastic {dX : ℝ}
    (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX → x ∈ (code CA CB).C_X)
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (k : ℕ) {b : ℝ}
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤
        T * ((Fintype.card (RoundLoc A B)).choose (k + 1) * p ^ (k + 1)) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA CB),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB)
          (Lf t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      ∀ t ≤ T, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b := by
  refine ⟨sum_bad_le hw k, fun Φ hΦ x η f Lf hf hη hreach hfinal hx hx0 => ?_⟩
  refine singleShot_rounds_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA
    hlB hspA hspB hαL hαδ hbig hdist T x η f Lf hreach hfinal hx hx0 (fun t ht => ?_) hbk hn1
    hn2 hX
  have h := hammingNorm_add_noiseWt_le Φ ⟨t, ht⟩ (f t) (η t) (fun q hq => hf ⟨t, ht⟩ q hq)
    (fun v p hp => hη ⟨t, ht⟩ v p hp)
  have h' := h.trans (hΦ ⟨t, ht⟩)
  exact_mod_cast h'

/-- **Single-shot decoding under local stochastic noise, exponential form.** If
`2 e (3 |G| Δ²) p ≤ k + 1`, the fault paths with more than `k` faults in some round have total
probability at most `T · 2^{-(k+1)}`; on all other fault paths decoding succeeds as in
`singleShot_stochastic`. With `k` a constant fraction of `|G|`, the failure probability is
exponentially small in the number of qubits for `p` below a constant. -/
theorem singleShot_stochastic_exp {dX : ℝ}
    (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX → x ∈ (code CA CB).C_X)
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA CB),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB)
          (Lf t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      ∀ t ≤ T, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b := by
  exact ⟨sum_bad_roundLoc_le hA hB hw hp0 k hp, (singleShot_stochastic hε hε1 hρ hα hδ hpe hA hB hΔ
    hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdist hw k hbk hn1 hn2 hX).2⟩

end QuantumTanner
