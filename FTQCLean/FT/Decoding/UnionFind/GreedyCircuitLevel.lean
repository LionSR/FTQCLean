/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.GreedyMatchingGraph
import FTQCLean.FT.Decoding.UnionFind.CircuitLevel

/-!
# The threshold theorem for the greedy decoder under circuit-level noise

The memory experiment of the planar surface code of distance `d = m + 1 ≥ 2` with `T + 1` rounds of
the printed syndrome-extraction circuit (`FTQCLean/FT/Surface/FowlerCircuit/Circuit.lean`), decoded
by the greedy matching decoder on the detector graph of this circuit, in both bases `b`. The
distance, the degree and the growth of the graph and the rates of its links are proved from the
circuit; there is no hypothesis on them.

* `localStochastic_greedy_fail_le`: for local stochastic noise of rate `p < p_th` on the operations
  of the circuit the logical error probability is at most `(T + 1) (p / p_th) ^ ((d/4) ^ log_3 2)`.
* `tvDist_greedy_le`: the same for the output law of the noisy quantum circuit.
* `rpow_le_card_of_greedy_fail`: fewer than `(d/4) ^ log_3 2` faults, of any kind, never cause a
  logical error.
* `exists_faults_forall_greedy_fail`: there are at most `3 (d/2) ^ log_3 2` faults on which every
  greedy decoder makes a logical error. So the exponent `log_3 2` is exact at the circuit level.
* `exists_threshold_greedy`: the threshold theorem with quantifiers, for at most `d` rounds:
  `(p / p_th) ^ (c d ^ log_3 2)`.

## Comparison with the source

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 3, prove `(p/p_th)^Ω(d^η)` with an unspecified `η > 0`, for the rotated
surface code with `d` rounds under circuit-level local stochastic noise. Here `η = log_3 2`. The
code is the unrotated planar code, with the circuit of Fowler (arXiv:1206.0800v2, Fig. 2) and fresh
ancillas in every round; the theorems are about memory experiments. The threshold
`p_th = 1 / (95551488 · 81 · 2 ^ 14)` is far below the values found by simulation.
-/

open Finset Matrix QuantumCircuit ComposableFT GreedyMatching

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### Growth and number of vertices of the detector graph -/

theorem abs_le_of_mem_directions {x : ℤ × ℤ × ℤ} (hx : x ∈ directions b) :
    (|x.1| ≤ 1 ∧ |x.2.1| ≤ 1) ∧ |x.2.2| ≤ 1 := by
  revert x; cases b <;> decide

theorem abs_sub_le_of_walk {u v : (matchingGraph b m T).Vertex}
    {l : List (matchingGraph b m T).Edge}
    (h : GreedyMatching.Walk (matchingGraph b m T).ends u v l) :
    (|(v.val - u.val).1| ≤ l.length ∧ |(v.val - u.val).2.1| ≤ l.length) ∧
      |(v.val - u.val).2.2| ≤ l.length := by
  induction h with
  | nil u => simp
  | @cons e u w v l he _ ih =>
    obtain ⟨μ, hμ⟩ := MatchingGraph.exists_lab_of_joins he
    have h1 := abs_le_of_mem_directions (sub_mem_directions hμ)
    simp only [Prod.fst_sub, Prod.snd_sub, abs_le, List.length_cons, Nat.cast_add,
      Nat.cast_one] at h1 ih ⊢
    omega

/-- **The growth of the detector graph**: at most `27 r ^ 3` vertices within distance `r ≥ 1`. -/
theorem card_ball_le (u : (matchingGraph b m T).Vertex) {r : ℕ} (hr : 1 ≤ r) :
    (#(ball (matchingGraph b m T).ends (matchingGraph b m T).IsOpen u r) : ℝ) ≤
      27 * (r : ℝ) ^ 3 := by
  classical
  have h1 : #(ball (matchingGraph b m T).ends (matchingGraph b m T).IsOpen u r) ≤
      (2 * r + 1) * ((2 * r + 1) * (2 * r + 1)) := by
    let I : Finset ℤ := Icc (-r : ℤ) r
    have hI : #I = 2 * r + 1 := by rw [Int.card_Icc]; omega
    have h2 : #(I ×ˢ I ×ˢ I) = (2 * r + 1) * ((2 * r + 1) * (2 * r + 1)) := by
      rw [card_product, card_product, hI]
    rw [← h2]
    refine card_le_card_of_injOn (fun v => v.val - u.val) (fun v hv => ?_) fun v _ v' _ h => ?_
    · obtain ⟨l, hl, hlr⟩ := (mem_filter.1 (mem_coe.1 hv)).2
      have h3 := abs_sub_le_of_walk hl.walk
      have hlr' : (l.length : ℤ) ≤ r := by exact_mod_cast hlr
      simp only [coe_product, Set.mem_prod, mem_coe, I, mem_Icc]
      simp only [abs_le] at h3
      omega
    · exact Subtype.ext (sub_left_injective h)
  have h2 : (2 * r + 1) * ((2 * r + 1) * (2 * r + 1)) ≤ 27 * r ^ 3 := by
    calc _ ≤ (3 * r) * ((3 * r) * (3 * r)) := by gcongr <;> omega
      _ = _ := by ring
  exact_mod_cast h1.trans h2

theorem card_vertices_le :
    #(matchingGraph b m T).vertices ≤ (T + 2) * ((m + 2) * (m + 1)) := by
  let box : Finset (ℤ × ℤ × ℤ) := Icc 0 ((T : ℤ) + 1) ×ˢ Icc 0 ((m : ℤ) + 1) ×ˢ Icc 0 (m : ℤ)
  have hbox : #box = (T + 2) * ((m + 2) * (m + 1)) := by
    simp only [box, card_product, Int.card_Icc]
    congr 1
  rw [← hbox]
  refine card_le_card fun x hx => ?_
  simp only [box, mem_product, mem_Icc]
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨⟨t, i, Y⟩, -, rfl⟩ := mem_image.1 hx
    have := t.isLt
    have := i.isLt
    have := Y.isLt
    simp only [matchingGraph, detPos]
    omega
  · obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
    obtain ⟨μ, hμ⟩ := MatchingGraph.mem_links.1 he
    exact mem_box_of_lab hμ (Sym2.mem_toFinset.1 hxe)

/-! ### A straight path between the boundaries -/

/-- The preparation error of a data qubit gives a link of the first round in the direction of the
logical operator. -/
theorem exists_lab_line {X : ℕ} (hX : X < m + 1) :
    ∃ μ, (matchingGraph b m T).lab μ = some s((0, (X : ℤ), 0), (0, (X : ℤ) + 1, 0)) := by
  set q : Qubit m T := (Qubit.h ⟨X, hX⟩ 0).role b with hq
  have hop : HasOp b 0 (.prep b q) := by
    rw [hq]
    cases b <;> exact ⟨rfl, rfl⟩
  have hfr : frame b 1 q = b := by
    rw [hq]
    cases b <;> rfl
  refine ⟨(⟨0, by simp [circuit]⟩, .prep b q, (b.flipError, (0, 0))), ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨(1, q), ?_, ?_⟩
  · have h1 : (b.flips b.flipError) = 1 := by cases b <;> rfl
    simp only [TimedCircuit.wire, mem_ops, hop, ite_true, TimedOp.wire, zero_add, hfr, h1]
  · rw [hq, Qubit.role_role, link_h_eq_some]
    refine ⟨by omega, ?_⟩
    have h2 : (1 + lag b) / 8 = 0 ∧ (1 + (7 - lag b)) / 8 = 0 := by cases b <;> decide
    rw [h2.1, h2.2]
    simp

/-- **A straight path between the boundaries** is a shortest nontrivial cycle of the detector
graph, of length `d = m + 1`. -/
theorem exists_shortCycle (b : CheckBasis) (m T : ℕ) : ∃ γ ε,
    ShortCycle (matchingGraph b m T).ends (matchingGraph b m T).IsOpen
      (matchingGraph b m T).trivialSpace (m + 1) γ ε := by
  classical
  let pt : ℕ → ℤ × ℤ × ℤ := fun X => (0, (X : ℤ), 0)
  have hlink : ∀ X, X < m + 1 → s(pt X, pt (X + 1)) ∈ (matchingGraph b m T).links := fun X hX => by
    obtain ⟨μ, hμ⟩ := exists_lab_line (b := b) (T := T) hX
    exact MatchingGraph.mem_links.2 ⟨μ, by simpa [pt] using hμ⟩
  have hvert : ∀ X, X ≤ m + 1 → pt X ∈ (matchingGraph b m T).vertices := fun X hX => by
    rcases hX.lt_or_eq with h | rfl
    · exact MatchingGraph.mem_vertices_of_mem (hlink X h) (Sym2.mem_mk_left _ _)
    · exact MatchingGraph.mem_vertices_of_mem (hlink m (by omega)) (Sym2.mem_mk_right _ _)
  let γ : ℕ → (matchingGraph b m T).Vertex := fun X =>
    ⟨pt (min X (m + 1)), hvert _ (min_le_right _ _)⟩
  let ε : ℕ → (matchingGraph b m T).Edge := fun X =>
    ⟨s(pt (min X m), pt (min X m + 1)), hlink _ (by omega)⟩
  refine ⟨γ, ε, ?_, Or.inr ⟨?_, ?_⟩, ?_, fun x hx hc => mem_trivialSpace x hx hc⟩
  · intro X hX
    have h1 := (matchingGraph b m T).mk_ends (ε X)
    have e1 : min X m = X := by omega
    have e2 : min X (m + 1) = X := by omega
    have e3 : min (X + 1) (m + 1) = X + 1 := by omega
    have h2 : (ε X).val = s((γ X).val, (γ (X + 1)).val) := by simp only [ε, γ, e1, e2, e3]
    rw [h2, Sym2.eq_iff] at h1
    rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (Prod.ext (Subtype.ext h) (Subtype.ext h'))
    · exact Or.inr (Prod.ext (Subtype.ext h) (Subtype.ext h'))
  · exact Or.inl (show ((min 0 (m + 1) : ℕ) : ℤ) = 0 by simp)
  · exact Or.inr (show ((min (m + 1) (m + 1) : ℕ) : ℤ) = m + 1 by simp)
  · intro h
    have h1 : ∑ e, e.val.incidence (matchingGraph b m T).A * seg ε 0 (m + 1) e = 0 := h
    have h2 : ∑ e, e.val.incidence (matchingGraph b m T).A * seg ε 0 (m + 1) e =
        ∑ X ∈ Ico 0 (m + 1), (ε X).val.incidence (matchingGraph b m T).A := by
      simp only [seg, Finset.sum_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [Fintype.sum_eq_single (ε X) fun e he => by simp [he]]
      simp
    have h3 : ∀ X ∈ Ico 0 (m + 1), (ε X).val.incidence (matchingGraph b m T).A =
        if X = 0 then 1 else 0 := by
      intro X hX
      have e1 : min X m = X := by have := mem_Ico.1 hX; omega
      have h4 : pt (X + 1) ∉ (matchingGraph b m T).A := by
        change ¬ (((X + 1 : ℕ) : ℤ) = 0)
        omega
      have h5 : pt X ∈ (matchingGraph b m T).A ↔ X = 0 := by
        change ((X : ℤ) = 0) ↔ _
        omega
      simp only [ε, e1]
      rw [Sym2.incidence_mk]
      simp [h4, h5]
    rw [h2, sum_congr rfl h3] at h1
    simp at h1

/-! ### The number of faults -/

/-- **Fewer than `(d/4) ^ log_3 2` faults of the circuit never cause a logical error** of a greedy
decoder, where `d = m + 1`. -/
theorem rpow_le_card_of_greedy_fail {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsGreedy dec) {f : (circuit b m T).Mech → F2}
    (hfail : (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0) :
    (((m + 1 : ℕ) : ℝ) / 4) ^ Real.logb 3 2 ≤ #(univ.filter (f · ≠ 0)) :=
  hdec.rpow_le_card mem_trivialSpace hfail

/-- **At most `3 (d/2) ^ log_3 2` faults of the circuit defeat every greedy decoder**, where
`d = m + 1`. -/
theorem exists_faults_forall_greedy_fail (b : CheckBasis) (m T : ℕ) :
    ∃ f : (circuit b m T).Mech → F2,
      (#(univ.filter (f · ≠ 0)) : ℝ) ≤ 3 * (((m + 1 : ℕ) : ℝ) / 2) ^ Real.logb 3 2 ∧
      ∀ dec : Decoder (problem b m T), (matchingGraph b m T).IsGreedy dec →
        (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0 := by
  obtain ⟨γ, ε, hc⟩ := exists_shortCycle b m T
  exact MatchingGraph.exists_faults_forall_greedy_fail hc

/-! ### Probabilities -/

/-- The exponent `x = (d/4) ^ log_3 2` beats every power of `d`: `d ≤ 4 (1 + x) ^ 2`. -/
theorem le_four_mul_sq {d : ℝ} (hd : 0 ≤ d) :
    d ≤ 4 * (1 + (d / 4) ^ Real.logb 3 2) ^ 2 := by
  set x := (d / 4) ^ Real.logb 3 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hdx : d / 4 = x ^ Real.logb 2 3 := by
    rw [hx, ← Real.rpow_mul (by positivity), Real.logb, Real.logb, div_mul_div_comm,
      mul_comm (Real.log 3), div_self (by positivity), Real.rpow_one]
  have h2 : Real.logb 2 3 ≤ (2 : ℕ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have h0 : 0 ≤ Real.logb 2 3 := (Real.logb_pos (by norm_num) (by norm_num)).le
  have h3 : x ^ Real.logb 2 3 ≤ (1 + x) ^ 2 := by
    calc x ^ Real.logb 2 3 ≤ (1 + x) ^ Real.logb 2 3 := Real.rpow_le_rpow hx0 (by linarith) h0
      _ ≤ (1 + x) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2
      _ = _ := Real.rpow_natCast _ 2
  linarith

theorem one_add_le_three_rpow {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ 3 ^ x := by
  calc 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    _ ≤ Real.exp (Real.log 3 * x) := by
        refine Real.exp_le_exp.2 (le_mul_of_one_le_left hx ?_)
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_three.le
    _ = 3 ^ x := (Real.rpow_def_of_pos (by norm_num) x).symm

theorem half_le_exponent {d : ℝ} (hd : 2 ≤ d) : 1 / 2 ≤ (d / 4) ^ Real.logb 3 2 := by
  have h1 : Real.logb 3 2 ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  calc (1 : ℝ) / 2 = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 2) ^ Real.logb 3 2 :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) logb_three_two_pos.le

theorem two_pow_le {x : ℝ} (hx : 1 / 2 ≤ x) (k : ℕ) : (2 : ℝ) ^ k ≤ (2 ^ (2 * k)) ^ x := by
  calc (2 : ℝ) ^ k = ((2 : ℝ) ^ (2 * k)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hx

/-- The prefactor `8 d ^ 2` is absorbed in the threshold. -/
theorem prefactor_le {d : ℝ} (hd : 2 ≤ d) :
    8 * d ^ 2 ≤ (81 * 2 ^ 14) ^ ((d / 4) ^ Real.logb 3 2) := by
  set x := (d / 4) ^ Real.logb 3 2 with hx
  have hx2 : 1 / 2 ≤ x := half_le_exponent hd
  have h1 : d ≤ 4 * (1 + x) ^ 2 := le_four_mul_sq (by linarith)
  have h2 : (1 + x) ^ 4 ≤ (81 : ℝ) ^ x := by
    calc (1 + x) ^ 4 ≤ ((3 : ℝ) ^ x) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (one_add_le_three_rpow (by linarith)) 4
      _ = ((3 : ℝ) ^ 4) ^ x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = _ := by norm_num
  have h3 := two_pow_le hx2 7
  calc 8 * d ^ 2 ≤ 8 * (4 * (1 + x) ^ 2) ^ 2 := by gcongr
    _ = (1 + x) ^ 4 * 2 ^ 7 := by ring
    _ ≤ 81 ^ x * (2 ^ (2 * 7)) ^ x := by gcongr
    _ = _ := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]

/-- **The threshold theorem for the greedy decoder under circuit-level local stochastic noise**
(Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 3, with `log_3 2` in place of an unspecified
`η > 0`, for the planar code with the printed circuit). Let the operations of the memory experiment
of distance `d = m + 1 ≥ 2` with `T + 1` rounds fail with local stochastic noise of rate
`p < p_th = 1 / (95551488 · 81 · 2 ^ 14)`. The probability that the fault set contains an error for
which a greedy decoder flips the logical operator is at most
`(T + 1) (p / p_th) ^ ((d/4) ^ log_3 2)`, in both bases `b`. -/
theorem localStochastic_greedy_fail_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsGreedy dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (95551488 * (81 * 2 ^ 14))) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / (1 / (95551488 * (81 * 2 ^ 14)))) ^
        ((((m + 1 : ℕ) : ℝ) / 4) ^ Real.logb 3 2) := by
  have hK : rateConst 27 3 12 * (36 * p) = 95551488 * p := by
    unfold rateConst
    norm_num
    ring
  have hr1 : 95551488 * p ≤ 1 / 2 := by
    have : p * (95551488 * (81 * 2 ^ 14)) < 1 := (lt_div_iff₀ (by positivity)).1 hp
    linarith
  have h1 := MatchingGraph.prob_greedy_fail_le hdec (Λ := 27) (D := 3) (Δ := 12) (by omega)
    mem_trivialSpace (by norm_num)
    (fun u _ => (MatchingGraph.card_edgesAt_le (fun _ _ _ h => sub_mem_directions h) u).trans_eq
      (card_directions b))
    (fun u _ r hr => card_ball_le u hr) hw.nonneg
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) (by positivity)
    (by rw [hK]; linarith)
  rw [hK] at h1
  refine h1.trans ?_
  set d : ℝ := ((m + 1 : ℕ) : ℝ) with hd
  have hd2 : 2 ≤ d := by rw [hd]; exact_mod_cast Nat.succ_le_succ hm
  set x := (d / 4) ^ Real.logb 3 2 with hx
  have hr0 : 0 ≤ 95551488 * p := by positivity
  have hN : (#(matchingGraph b m T).vertices : ℝ) ≤ (T + 1) * (4 * d ^ 2) := by
    have h2 : #(matchingGraph b m T).vertices ≤ (T + 1) * (4 * (m + 1) ^ 2) :=
      card_vertices_le.trans (by
        calc (T + 2) * ((m + 2) * (m + 1)) ≤ (2 * (T + 1)) * ((2 * (m + 1)) * (m + 1)) := by
              gcongr <;> omega
          _ = _ := by ring)
    rw [hd]
    exact_mod_cast h2
  have h3 : (p / (1 / (95551488 * (81 * 2 ^ 14)))) ^ x =
      (81 * 2 ^ 14) ^ x * (95551488 * p) ^ x := by
    rw [← Real.mul_rpow (by norm_num) hr0]
    congr 1
    field_simp
  have hpow : 0 ≤ (95551488 * p) ^ x := Real.rpow_nonneg hr0 _
  rw [h3, div_le_iff₀ (by linarith)]
  have h4 := mul_le_mul_of_nonneg_right (prefactor_le hd2) hpow
  have hT : (0 : ℝ) ≤ T + 1 := by positivity
  calc (#(matchingGraph b m T).vertices : ℝ) * (95551488 * p) ^ x
      ≤ (T + 1) * (4 * d ^ 2) * (95551488 * p) ^ x := mul_le_mul_of_nonneg_right hN hpow
    _ = (T + 1) * (8 * d ^ 2 * (95551488 * p) ^ x) * (1 / 2) := by ring
    _ ≤ (T + 1) * ((81 * 2 ^ 14) ^ x * (95551488 * p) ^ x) * (1 - 95551488 * p) := by
        gcongr
        linarith

/-- **The output law of the noisy circuit under local stochastic noise**, decoded greedily: the
corrected logical operator is within `(T + 1) (p / p_th) ^ ((d/4) ^ log_3 2)` of its noiseless value
in total variation. -/
theorem tvDist_greedy_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsGreedy dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (95551488 * (81 * 2 ^ 14))) :
    tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel
        dec 0 (inputState b m T) w) (pointDistOn (some 0)) ≤
      (T + 1) * (p / (1 / (95551488 * (81 * 2 ^ 14)))) ^
        ((((m + 1 : ℕ) : ℝ) / 4) ^ Real.logb 3 2) :=
  (tvDist_decodedLaw_eq dec hw.nonneg hw.sum_eq_one).trans_le
    (hdec.isConsistent.failProb_eq.trans_le ((failProb_le_eventProb dec hw.nonneg).trans
      (localStochastic_greedy_fail_le hm hdec hw hp0 hp)))

/-- **The threshold theorem for the greedy decoder with quantifiers**
(Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 3, for the planar code with the printed circuit):
there are `p_th > 0` and `c > 0` such that for every distance `d = m + 1 ≥ 2`, at most `d` rounds
and local stochastic noise of rate `p < p_th` on the operations of the circuit, the corrected
logical operator is within `(p / p_th) ^ (c d ^ log_3 2)` of its noiseless value. The exponent
`log_3 2` is the best possible by `exists_faults_forall_greedy_fail`. -/
theorem exists_threshold_greedy : ∃ pth > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (b : CheckBasis) (m T : ℕ), 1 ≤ m → T ≤ m →
    ∀ (w : Finset (circuit b m T).Mech → ℝ) (p : ℝ), IsLocationStochastic location w p → 0 ≤ p →
    p < pth → ∀ dec : Decoder (problem b m T), (matchingGraph b m T).IsGreedy dec →
      tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T)
          (circuit b m T).faultModel dec 0 (inputState b m T) w) (pointDistOn (some 0)) ≤
        (p / pth) ^ (c * ((m + 1 : ℕ) : ℝ) ^ Real.logb 3 2) := by
  refine ⟨1 / (95551488 * (81 * 2 ^ 14) * (2 ^ 4 * 9)), by positivity, (1 / 4) ^ Real.logb 3 2,
    by positivity, ?_⟩
  intro b m T hm hT w p hw hp0 hp dec hdec
  refine (tvDist_greedy_le hm hdec hw hp0 (hp.trans (by norm_num))).trans ?_
  set d : ℝ := ((m + 1 : ℕ) : ℝ) with hd
  have hd2 : 2 ≤ d := by rw [hd]; exact_mod_cast Nat.succ_le_succ hm
  have hTd : (T : ℝ) + 1 ≤ d := by rw [hd]; exact_mod_cast Nat.succ_le_succ hT
  have he : (1 / 4 : ℝ) ^ Real.logb 3 2 * d ^ Real.logb 3 2 = (d / 4) ^ Real.logb 3 2 := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1
    ring
  rw [he]
  set x := (d / 4) ^ Real.logb 3 2 with hx
  have hx2 : 1 / 2 ≤ x := half_le_exponent hd2
  have h1 : d ≤ (2 ^ 4 * 9) ^ x := by
    calc d ≤ 4 * (1 + x) ^ 2 := le_four_mul_sq (by linarith)
      _ ≤ 2 ^ 2 * ((3 : ℝ) ^ x) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (one_add_le_three_rpow (by linarith : 0 ≤ x)) 2
          linarith
      _ ≤ (2 ^ (2 * 2)) ^ x * 9 ^ x := by
          have h2 : ((3 : ℝ) ^ x) ^ 2 = 9 ^ x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
            norm_num
          rw [h2]
          exact mul_le_mul_of_nonneg_right (two_pow_le hx2 2) (by positivity)
      _ = _ := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  have h3 : (p / (1 / (95551488 * (81 * 2 ^ 14) * (2 ^ 4 * 9)))) ^ x =
      (2 ^ 4 * 9) ^ x * (p / (1 / (95551488 * (81 * 2 ^ 14)))) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (hTd.trans h1) (by positivity)

end FowlerCircuit
