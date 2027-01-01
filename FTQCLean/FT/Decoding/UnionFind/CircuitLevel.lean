/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Constants
import FTQCLean.FT.Decoding.UnionFind.FowlerGraph

/-!
# The threshold theorem for the union-find decoder under circuit-level noise

The memory experiment of the planar surface code of distance `d = m + 1 ≥ 2` with `T + 1` rounds of
the printed syndrome-extraction circuit (`FTQCLean/FT/Surface/FowlerCircuit/Circuit.lean`), decoded
by the union-find decoder on the detector graph of this circuit. The theorems hold in both bases
`b`, so for the logical `Z` and for the logical `X` operator. Nothing is assumed on the graph, on
its distance or on the rates of its edges: these facts are proved from the circuit in
`FowlerGraph.lean`.

Two noise models are treated.

* **Local stochastic noise on the operations of the circuit** (`IsLocationStochastic location w p`),
  the model of the source: any set `S` of preparations, waiting steps, gates and measurements is
  faulty with probability at most `p ^ |S|`, and the Pauli errors at the faulty operations are
  arbitrary and may be correlated.
* **Depolarizing noise** of strength `p` on every operation, a special case
  (`isLocationStochastic_depolWeight`) with a better constant.

The decoder may in addition know an arbitrary part `ε` of the faulty operations
(heralded erasures).

## Main statements

* `localStochastic_unionFind_fail_le`: the logical error probability is at most
  `(T + 1) (p / p_th) ^ (d / 6)` with `p_th = 1 / (36 · 240 ^ 6)`.
* `depolarizing_unionFind_fail_le`: the same with `p_th = 5 / (48 · 240 ^ 6)`.
* `localStochastic_unionFind_errors_le`, `tvDist_unionFind_errors_le`,
  `tvDist_memoryLaw_unionFind_errors_le`: without erasures the exponent is `d / 2`, that of
  minimum-weight decoding, with a much smaller `p_th` (`1 / (144 · 479 ^ 20)` for local stochastic
  noise). Every fault of the circuit acts on one link and the logical operator needs `d` links.
* `tvDist_unionFind_le`, `tvDist_memoryLaw_unionFind_le`: the same bounds for the output law of the
  noisy quantum circuit.
* `prob_growthRounds_le`, `expected_growthRounds_le`: the growth of the clusters stops after
  `O(log (T d))` rounds; the expected number is at most `14 + 2 log₂ ((T + 1) d²)`.
* `exists_threshold_unionFind`: the threshold theorem with quantifiers. For at most `d` rounds the
  bound is `(p / p_th) ^ (c d)` with `c = 1 / 2` and no prefactor.

## Comparison with the source

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 1, prove `p_L ≤ (p / p_th) ^ Ω(d ^ (η / log log d))` for the rotated
surface code with `d` rounds under circuit-level local stochastic noise, and Theorem 2 a mean
parallel runtime `exp O(log log n · log log log n)`. Here the exponent is linear in `d`, heralded
erasures are included, and the number of rounds of growth is `O(log n)`. The differences in the
setting:

* the code is the unrotated planar code, and the circuit is the one of Fowler (`1206.0800v2`,
  Fig. 2), with fresh ancillas in every round;
* the theorems are about memory experiments; the source remarks that its proof extends to logical
  computation, which is not treated here;
* all edges of the detector graph have the same length in the growth;
* a running time is not formalized, only the number of rounds of growth.

The thresholds are explicit but far below the values found by simulation.
-/

open Finset Matrix QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### Bounds from the rate of the links -/

/-- The number of links, divided by a lower bound for `22 e`. -/
theorem card_links_div_le (hm : 1 ≤ m) :
    (#(matchingGraph b m T).links : ℝ) / 54 ≤ ((T : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 / 6 := by
  have h3 : (#(matchingGraph b m T).links : ℝ) ≤ 6 * ((T + 2) * ((m + 2) * (m + 1))) := by
    exact_mod_cast card_links_le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h4 : ((m : ℝ) + 2) * (m + 1) ≤ 3 / 2 * (m + 1) ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ T + 2)
  push_cast
  linarith

/-- **The failure probability from the rate of the links.** If the links that occur are local
stochastic with rate at most `(ρ / 120) ^ 6`, where `ρ < 1`, a logical error for some error `f` and
some heralded faults `ε` inside the fault set has probability at most
`(T + 2) d² ρ ^ d / (6 (1 - ρ))`, with `d = m + 1`. -/
theorem prob_unionFind_fail_le_of_links (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩)
    {w : Finset (circuit b m T).Mech → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {p ρ : ℝ}
    (hw : IsLocalStochastic (pushWeight (matchingGraph b m T).edgeLab w) (fun _ => p))
    (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hp : p ≤ (ρ / 120) ^ 6) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      ((T : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 / 6 * ρ ^ (m + 1) / (1 - ρ) := by
  obtain ⟨h1, h2⟩ := UnionFind.exp_degree_22
  have hr : 2 * Real.exp 1 * ((22 : ℕ) : ℝ) * (ρ / 120) ≤ ρ :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  refine (MatchingGraph.prob_unionFind_fail_le hdec (d := m + 1) (by omega) mem_trivialSpace
    card_neighborFinset_le (by norm_num) hw0 hw hp0 (s := ρ / 120) (by positivity) (by linarith) hp
    (hr.trans_lt hρ1)).trans ((UnionFind.tail_le (Nat.cast_nonneg _) (by norm_num) h1
      (by positivity) hr hρ1 _).trans ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)
  exact card_links_div_le hm

/-- **The threshold form of the bound**: if the links that occur are local stochastic with rate
`K p`, the failure probability is at most `(T + 1) (p / p_th) ^ (d / 6)` with
`p_th = 1 / (K · 240 ^ 6)`. The polynomial prefactor is absorbed in the threshold. -/
theorem prob_unionFind_fail_le_rpow (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩)
    {w : Finset (circuit b m T).Mech → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {K p pth : ℝ} (hK : 0 < K)
    (hw : IsLocalStochastic (pushWeight (matchingGraph b m T).edgeLab w) (fun _ => K * p))
    (hpth : pth = 1 / (K * 240 ^ 6)) (hp0 : 0 ≤ p) (hp : p < pth) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / pth) ^ (((m + 1 : ℕ) : ℝ) / 6) := by
  have hpos : 0 < pth := by rw [hpth]; positivity
  obtain ⟨y, hy0, hy1, hy6, hyd⟩ := UnionFind.exists_root (x := p / pth) (by positivity)
    ((div_lt_one hpos).2 hp) (k := 6) (by norm_num)
  refine (prob_unionFind_fail_le_of_links hm hdec hw0 hw (by positivity) (ρ := y / 2)
    (by positivity) (by linarith) (le_of_eq ?_)).trans ?_
  · rw [div_div, div_pow, hy6, hpth]
    field_simp
    ring
  · refine (UnionFind.prefactor_le hy0 hy1 T (m + 1)).trans_eq ?_
    rw [hyd]
    norm_num

/-- A union-find decoder without erasures, as a decoder with erasures. -/
theorem exists_erasureDecoder {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec) :
    ∃ dec' : ErasureDecoder (problem b m T),
      (∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec'.decode ε⟩) ∧ dec'.decode ∅ = dec.decode := by
  classical
  choose D hD using (matchingGraph b m T).exists_isUnionFind
  refine ⟨⟨fun ε => if ε = ∅ then dec.decode else (D ε).decode⟩, fun ε => ?_, by simp⟩
  by_cases h : ε = ∅
  · subst h; simpa using hdec
  · simpa [h] using hD ε

/-- The failure probability of a union-find decoder without erasures is at most the probability of
the event of the theorems above. -/
theorem failProb_le_of_forall {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec) {w : Finset (circuit b m T).Mech → ℝ}
    (hw0 : ∀ Φ, 0 ≤ w Φ) {B : ℝ}
    (h : ∀ dec' : ErasureDecoder (problem b m T),
      (∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec'.decode ε⟩) →
      eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec'.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤ B) :
    dec.failProb w ≤ B := by
  obtain ⟨dec', hdec', h0⟩ := exists_erasureDecoder hdec
  refine le_trans ?_ (h dec' hdec')
  rw [hdec.isConsistent.failProb_eq]
  rw [sum_filter_eq_eventProb]
  refine eventProb_mono hw0 fun Φ hΦ => ⟨F2.indicator Φ, fun μ hμ => ?_, ∅, empty_subset _, ?_⟩
  · by_contra hn
    exact hμ (by simp [hn])
  · rw [h0]; exact hΦ

/-! ### Local stochastic noise on the operations of the circuit -/

/-- **The threshold theorem for the union-find decoder under circuit-level local stochastic noise**
(Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 1, with the exponent `d / 6` in place of
`Ω(d ^ (η / log log d))`, for the planar code with the printed circuit). Let the operations of the
memory experiment of distance `d = m + 1 ≥ 2` with `T + 1` rounds fail with local stochastic noise
of rate `p < p_th = 1 / (36 · 240 ^ 6)`. The probability that the fault set contains an error `f`
and heralded faults `ε` for which the union-find decoder flips the logical operator is at most
`(T + 1) (p / p_th) ^ (d / 6)`, in both bases `b`. -/
theorem localStochastic_unionFind_fail_le (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (36 * 240 ^ 6)) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / (1 / (36 * 240 ^ 6))) ^ (((m + 1 : ℕ) : ℝ) / 6) :=
  prob_unionFind_fail_le_rpow hm hdec hw.nonneg (by norm_num)
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) rfl hp0 hp

/-- **The output law of the noisy circuit under local stochastic noise**, decoded by union-find
without erasures: the corrected logical operator is within `(T + 1) (p / p_th) ^ (d / 6)` of its
noiseless value in total variation, with `p_th = 1 / (36 · 240 ^ 6)`. -/
theorem tvDist_unionFind_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (36 * 240 ^ 6)) :
    tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel
        dec 0 (inputState b m T) w) (pointDistOn (some 0)) ≤
      (T + 1) * (p / (1 / (36 * 240 ^ 6))) ^ (((m + 1 : ℕ) : ℝ) / 6) :=
  (tvDist_decodedLaw_eq dec hw.nonneg hw.sum_eq_one).trans_le
    (failProb_le_of_forall hdec hw.nonneg fun _ h =>
      localStochastic_unionFind_fail_le hm h hw hp0 hp)

/-! ### Depolarizing noise -/

/-- **Depolarizing noise is local stochastic noise on the operations of the circuit.** -/
theorem isLocationStochastic_depolWeight {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h)
    (hhp : h ≤ p) :
    IsLocationStochastic location ((circuit b m T).depolWeight (strength p h)) p := by
  have hs : ∀ n, strength p h n ≤ p := fun n => by unfold strength; split_ifs <;> linarith
  refine ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh)
    fun n => (hs n).trans hp1).isLocationStochastic (fun Φ hΦ => ?_) fun ⟨n, op⟩ => ?_
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hΦ
    obtain rfl : choicePath _ c = Φ := by
      by_contra hne
      exact hc (ite_eq_right hne)
    intro μ hμ ν hν hμν
    have h1 := mem_choicePath.1 (mem_coe.1 hμ)
    have h2 := mem_choicePath.1 (mem_coe.1 hν)
    change c (location μ) = _ at h1
    change c (location ν) = _ at h2
    rw [hμν, h2] at h1
    exact (Option.some_injective _ h1).symm
  · have h1 : ∑ μ : (circuit b m T).Mech with location μ = (n, op),
        (circuit b m T).faultRate (strength p h) μ =
        ∑ P, (circuit b m T).faultRate (strength p h) (n, op, P) := by
      refine sum_bij' (fun μ _ => μ.2.2) (fun P _ => (n, op, P)) ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => mem_univ _
      · exact fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩
      · rintro ⟨n', op', P⟩ hμ
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 hμ).2
        rfl
      · exact fun _ _ => rfl
      · rintro ⟨n', op', P⟩ hμ
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 hμ).2
        rfl
    rw [h1]
    by_cases hop : op ∈ (circuit b m T).ops n
    · simp only [TimedCircuit.faultRate, hop, ite_true, ← mul_sum, TimedOp.sum_errorProb, mul_one]
      exact hs n
    · simp only [TimedCircuit.faultRate, hop, ite_false, sum_const_zero]
      exact hp0

/-- The links that occur under depolarizing noise are local stochastic with rate `48 p / 5`. -/
theorem isLocalStochastic_pushWeight_depolWeight (hm : 1 ≤ m) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hh : 0 ≤ h) (hhp : h ≤ p) :
    IsLocalStochastic (pushWeight (matchingGraph b m T).edgeLab
      ((circuit b m T).depolWeight (strength p h))) (fun _ => 48 / 5 * p) :=
  MatchingGraph.isLocalStochastic_links ((circuit b m T).isLocalStochastic_depolWeight
    (strength_nonneg hp0 hh) fun n => by unfold strength; split_ifs <;> linarith)
    fun _ he => linkRate_le hp0 hh hhp hm he

/-- **The threshold theorem for the union-find decoder under circuit-level depolarizing noise**:
every preparation, waiting qubit, gate and measurement of the printed circuit fails with probability
`p < p_th = 5 / (48 · 240 ^ 6)` (and with a smaller probability `h ≤ p` in the steps with Hadamard
gates; `h = 0` is the circuit with six steps in a round). The logical error probability, also
with heralded faults, is at most `(T + 1) (p / p_th) ^ (d / 6)`. -/
theorem depolarizing_unionFind_fail_le (hm : 1 ≤ m) {dec : ErasureDecoder (problem b m T)}
    (hdec : ∀ ε, (matchingGraph b m T).IsUnionFind ε ⟨dec.decode ε⟩) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / (48 / 5 * 240 ^ 6)) (hh : 0 ≤ h) (hhp : h ≤ p) :
    eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        (problem b m T).L *ᵥ (f + dec.decode ε ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / (1 / (48 / 5 * 240 ^ 6))) ^ (((m + 1 : ℕ) : ℝ) / 6) := by
  have hp1 : p ≤ 1 := hp.le.trans (by norm_num)
  refine prob_unionFind_fail_le_rpow hm hdec (fun Φ => ?_) (by norm_num)
    (isLocalStochastic_pushWeight_depolWeight hm hp0 hp1 hh hhp) rfl hp0 hp
  exact ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh) fun n => by
    unfold strength; split_ifs <;> linarith).nonneg Φ

/-- **The output law of the noisy circuit under depolarizing noise**, decoded by union-find. -/
theorem tvDist_memoryLaw_unionFind_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / (48 / 5 * 240 ^ 6)) (hh : 0 ≤ h) (hhp : h ≤ p) :
    tvDist (memoryLaw p h dec) (pointDistOn (some 0)) ≤
      (T + 1) * (p / (1 / (48 / 5 * 240 ^ 6))) ^ (((m + 1 : ℕ) : ℝ) / 6) := by
  have hp1 : p ≤ 1 := hp.le.trans (by norm_num)
  refine (tvDist_memoryLaw_eq hp0 hp1 hh (hhp.trans hp1) dec).trans_le
    (failProb_le_of_forall hdec (fun Φ => ?_) fun _ h' =>
      depolarizing_unionFind_fail_le hm h' hp0 hp hh hhp)
  exact ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hh) fun n => by
    unfold strength; split_ifs <;> linarith).nonneg Φ

/-! ### The exponent `d / 2` for errors without erasures -/

/-- **The exponent `d / 2`**: if the links that occur are local stochastic with rate `K p`, the
probability that the fault set contains an error for which a union-find decoder flips the logical
operator is at most `(T + 1) (p / p_th) ^ (d / 2)` with `p_th = 1 / (K · 4 · 479 ^ 20)`. -/
theorem prob_unionFind_errors_le_rpow (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec)
    {w : Finset (circuit b m T).Mech → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {K p pth : ℝ} (hK : 0 < K)
    (hw : IsLocalStochastic (pushWeight (matchingGraph b m T).edgeLab w) (fun _ => K * p))
    (hpth : pth = 1 / (K * (4 * 479 ^ 20))) (hp0 : 0 ≤ p) (hp : p < pth) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / pth) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hpos : 0 < pth := by rw [hpth]; positivity
  obtain ⟨y, hy0, hy1, hy2, hyd⟩ := UnionFind.exists_root (x := p / pth) (by positivity)
    ((div_lt_one hpos).2 hp) (k := 2) (by norm_num)
  obtain ⟨h1, -⟩ := UnionFind.exp_degree_22
  have hs : √(K * p) = y / (2 * 479 ^ 10) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, hy2, hpth]
    field_simp
    ring
  have hr : (8 * (Real.exp 1 * ((22 : ℕ) : ℝ))) ^ 10 * √(K * p) ≤ y / 2 := by
    calc _ ≤ 479 ^ 10 * √(K * p) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) UnionFind.exp_degree_22' 10) (Real.sqrt_nonneg _)
      _ = y / 2 := by rw [hs]; field_simp
  refine (MatchingGraph.prob_unionFind_fail_errors_le hdec (d := m + 1) (by omega)
    mem_trivialSpace card_neighborFinset_le (by norm_num) hw0 hw (by positivity)
    (hr.trans (by linarith))).trans ?_
  have hN := card_links_div_le (b := b) (T := T) hm
  have h2 : (#(matchingGraph b m T).links : ℝ) / (Real.exp 1 * ((22 : ℕ) : ℝ)) ≤
      ((T : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 / 6 :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) h1).trans hN
  have h3 := UnionFind.prefactor_le hy0 hy1 T (m + 1)
  rw [hyd] at h3
  refine (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    (by positivity)).trans (le_trans ?_ h3)
  exact le_div_self (by positivity) (by linarith) (by linarith)

/-- The failure probability of a decoder is at most the probability of an uncorrected error inside
the fault set. -/
theorem failProb_le_eventProb (dec : Decoder (problem b m T))
    {w : Finset (circuit b m T).Mech → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) :
    ∑ E with (problem b m T).L *ᵥ (F2.indicator E + dec.decode ((problem b m T).H *ᵥ
        F2.indicator E)) ≠ 0, w E ≤ eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2,
      (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0) := by
  rw [sum_filter_eq_eventProb]
  refine eventProb_mono hw0 fun Φ hΦ => ⟨F2.indicator Φ, fun μ hμ => ?_, hΦ⟩
  by_contra hn
  exact hμ (by simp [hn])

/-- **The threshold theorem with exponent `d / 2` for local stochastic noise on the operations of
the circuit** (Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 1, for the planar code with the
printed circuit, with `d / 2` in place of `Ω(d ^ (η / log log d))`), without heralded faults: the
logical error probability is at most `(T + 1) (p / p_th) ^ (d / 2)` for
`p < p_th = 1 / (36 · 4 · 479 ^ 20)`. The threshold is much smaller than in
`localStochastic_unionFind_fail_le`. -/
theorem localStochastic_unionFind_errors_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (36 * (4 * 479 ^ 20))) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        (problem b m T).L *ᵥ (f + dec.decode ((problem b m T).H *ᵥ f)) ≠ 0) ≤
      (T + 1) * (p / (1 / (36 * (4 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
  prob_unionFind_errors_le_rpow hm hdec hw.nonneg (by norm_num)
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) rfl hp0 hp

/-- The output law of the noisy circuit under local stochastic noise, with exponent `d / 2`. -/
theorem tvDist_unionFind_errors_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp0 : 0 ≤ p) (hp : p < 1 / (36 * (4 * 479 ^ 20))) :
    tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel
        dec 0 (inputState b m T) w) (pointDistOn (some 0)) ≤
      (T + 1) * (p / (1 / (36 * (4 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
  (tvDist_decodedLaw_eq dec hw.nonneg hw.sum_eq_one).trans_le
    (hdec.isConsistent.failProb_eq.trans_le ((failProb_le_eventProb dec hw.nonneg).trans
      (localStochastic_unionFind_errors_le hm hdec hw hp0 hp)))

/-- **The threshold theorem with exponent `d / 2` for depolarizing noise**, for the output law of
the noisy circuit, with `p_th = 5 / (48 · 4 · 479 ^ 20)`. -/
theorem tvDist_memoryLaw_unionFind_errors_le (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : (matchingGraph b m T).IsUnionFind ∅ dec) {p h : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / (48 / 5 * (4 * 479 ^ 20))) (hh : 0 ≤ h) (hhp : h ≤ p) :
    tvDist (memoryLaw p h dec) (pointDistOn (some 0)) ≤
      (T + 1) * (p / (1 / (48 / 5 * (4 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hp1 : p ≤ 1 := hp.le.trans (by norm_num)
  have hw0 := (isLocationStochastic_depolWeight (b := b) (m := m) (T := T) hp0 hp1 hh hhp).nonneg
  exact (tvDist_memoryLaw_eq hp0 hp1 hh (hhp.trans hp1) dec).trans_le
    (hdec.isConsistent.failProb_eq.trans_le ((failProb_le_eventProb dec hw0).trans
      (prob_unionFind_errors_le_rpow hm hdec hw0 (by norm_num)
        (isLocalStochastic_pushWeight_depolWeight hm hp0 hp1 hh hhp) rfl hp0 hp)))

/-! ### The number of rounds of growth -/

/-- **The growth stops after `O(log (T d))` rounds.** For local stochastic noise of rate
`p ≤ ρ ^ 3 / (36 · 120 ^ 3)` with `ρ < 1`, the probability that for some error and some heralded
faults inside the fault set the clusters grow for more than `t` rounds is at most
`(T + 2) d² ρ ^ (t / 2 + 1) / (6 (1 - ρ))`. -/
theorem prob_growthRounds_le (hm : 1 ≤ m) {w : Finset (circuit b m T).Mech → ℝ} {p ρ : ℝ}
    (hw : IsLocationStochastic location w p) (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : 36 * p ≤ (ρ / 120) ^ 3) (t : ℕ) :
    eventProb w (fun Φ => ∃ f : (circuit b m T).Mech → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        t < (matchingGraph b m T).growthRounds f ε) ≤
      ((T : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 / 6 * ρ ^ (t / 2 + 1) / (1 - ρ) := by
  obtain ⟨h1, h2⟩ := UnionFind.exp_degree_22
  have hr : 2 * Real.exp 1 * ((22 : ℕ) : ℝ) * (ρ / 120) ≤ ρ :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  refine (MatchingGraph.prob_growthRounds_le card_neighborFinset_le (by norm_num) hw.nonneg
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) (by positivity) (s := ρ / 120)
    (by positivity) (by linarith) hp (hr.trans_lt hρ1) t).trans ((UnionFind.tail_le
      (Nat.cast_nonneg _) (by norm_num) h1 (by positivity) hr hρ1 _).trans ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)
  exact card_links_div_le hm

/-- **The expected number of rounds of growth is logarithmic**: at most
`14 + 2 log₂ ((T + 1) d²)` for local stochastic noise of rate `p ≤ 1 / (36 · 240 ^ 3)`. The error
`f Φ` and the heralded faults `ε Φ` may depend on the fault set in any way. (Compare
Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 2, on the mean parallel runtime; a running time is
not formalized here.) -/
theorem expected_growthRounds_le (hm : 1 ≤ m) {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ}
    (hw : IsLocationStochastic location w p) (hp0 : 0 ≤ p) (hp : p ≤ 1 / (36 * 240 ^ 3))
    {f : Finset (circuit b m T).Mech → (circuit b m T).Mech → F2}
    (hf : ∀ Φ μ, f Φ μ ≠ 0 → μ ∈ Φ)
    {ε : Finset (circuit b m T).Mech → Finset (circuit b m T).Mech} (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * (matchingGraph b m T).growthRounds (f Φ) (ε Φ) ≤
      14 + 2 * Real.logb 2 ((T + 1) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨-, h2⟩ := UnionFind.exp_degree_22
  have hN : 6 * ((T + 2) * ((m + 2) * (m + 1))) ≤ 24 * ((T + 1) * (m + 1) ^ 2) := by
    calc 6 * ((T + 2) * ((m + 2) * (m + 1)))
        ≤ 6 * ((2 * (T + 1)) * ((2 * (m + 1)) * (m + 1))) := by gcongr <;> omega
      _ = _ := by ring
  refine (MatchingGraph.expected_growthRounds_le card_neighborFinset_le (by norm_num) hw.nonneg
    (isLocalStochastic_pushWeight_of_isLocationStochastic hm hw hp0) (by positivity)
    ?_ (N := 24 * ((T + 1) * (m + 1) ^ 2)) (Nat.succ_le_of_lt (by positivity))
    (card_links_le.trans hN) hf hε).trans ?_
  · calc 36 * p ≤ (1 / 240) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 36)
          exact this.trans (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le (by positivity)
          (by linarith)) 3
  · have h3 : Real.logb 2 24 ≤ 5 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
      norm_num
    push_cast
    rw [Real.logb_mul (by norm_num) (by positivity)]
    linarith

/-! ### The threshold theorem with quantifiers -/

/-- **The union-find decoder has a threshold under circuit-level local stochastic noise, with
exponential suppression** (compare Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorems 1 and 2). There
are constants `p_th > 0` and `c > 0` such that for both bases `b`, every distance `d = m + 1 ≥ 2`,
every number `T + 1 ≤ d` of rounds, every local stochastic noise of rate `p < p_th` on the
operations of the printed circuit and every union-find decoder,

* the corrected logical operator is within `(p / p_th) ^ (c d)` of its noiseless value in total
  variation;
* the expected number of rounds of growth is at most `A + B log₂ d`, for absolute constants. -/
theorem exists_threshold_unionFind : ∃ pth > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A B : ℝ,
    ∀ (b : CheckBasis) (m T : ℕ), 1 ≤ m → T ≤ m →
    ∀ (w : Finset (circuit b m T).Mech → ℝ) (p : ℝ), IsLocationStochastic location w p → 0 ≤ p →
    p < pth → ∀ dec : Decoder (problem b m T), (matchingGraph b m T).IsUnionFind ∅ dec →
      tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T)
          (circuit b m T).faultModel dec 0 (inputState b m T) w) (pointDistOn (some 0)) ≤
        (p / pth) ^ (c * ((m + 1 : ℕ) : ℝ)) ∧
      ∑ Φ, w Φ * (matchingGraph b m T).growthRounds (F2.indicator Φ) ∅ ≤
        A + B * Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
  refine ⟨1 / (36 * (9 * 479 ^ 20)), by positivity, 1 / 2, by norm_num, 14, 6, ?_⟩
  intro b m T hm hT w p hw hp0 hp dec hdec
  have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hTd : (T : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hT
  constructor
  · refine (tvDist_unionFind_errors_le hm hdec hw hp0 (hp.trans (by norm_num))).trans ?_
    have h1 : p / (1 / (36 * (4 * 479 ^ 20))) = p / (1 / (36 * (9 * 479 ^ 20))) * (2 / 3) ^ 2 := by
      field_simp
      ring
    have hx : 0 ≤ p / (1 / (36 * (9 * 479 ^ 20)) : ℝ) := by positivity
    have h2 : (((2 : ℝ) / 3) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) = (2 / 3) ^ (m + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [h1, Real.mul_rpow hx (by positivity), h2, one_div_mul_eq_div (2 : ℝ)]
    have h3 : ((T : ℝ) + 1) * (2 / 3) ^ (m + 1) ≤ 1 := by
      have h4 := hTd.trans (UnionFind.le_three_halves_pow (m + 1))
      calc ((T : ℝ) + 1) * (2 / 3) ^ (m + 1)
          ≤ (3 / 2) ^ (m + 1) * (2 / 3) ^ (m + 1) := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    calc ((T : ℝ) + 1) * ((p / (1 / (36 * (9 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          (2 / 3) ^ (m + 1))
        = ((T : ℝ) + 1) * (2 / 3) ^ (m + 1) *
          (p / (1 / (36 * (9 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) := by ring
      _ ≤ 1 * (p / (1 / (36 * (9 * 479 ^ 20)))) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx _)
      _ = _ := one_mul _
  · refine (expected_growthRounds_le hm hw hp0 (hp.le.trans (by norm_num))
      (f := fun Φ => F2.indicator Φ) (ε := fun _ => ∅) (fun Φ μ hμ => ?_)
      fun Φ => empty_subset _).trans ?_
    · by_contra hn
      exact hμ (by simp [hn])
    · have h1 : Real.logb 2 ((T + 1) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
          3 * Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
        calc _ ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) ^ 3) := by
              refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
              calc _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by gcongr
                _ = _ := by ring
          _ = _ := by rw [Real.logb_pow]; norm_num
      linarith

end FowlerCircuit
