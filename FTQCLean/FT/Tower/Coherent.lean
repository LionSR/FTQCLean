/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitThreshold
import FTQCLean.FT.Assumptions.NonMarkovianLevelReduction
import FTQCLean.FT.Assumptions.NonMarkovianModel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 15.5 for coherent non-Markovian noise, unconditionally, for concatenated bit circuits

`FTQCLean.FT.Assumptions.NonMarkovianLevelReduction` proves Theorem 15.5 for a tower of level
reductions given as a hypothesis (`hstep`), supplied only for one level of a one-block circuit.
This file proves it **with no hypothesis on the levels**, end to end in Hilbert space, for the
concatenated repetition-code tower of bit circuits of `FTQCLean.FT.Tower.BitThreshold`: from a
coherent non-Markovian noise model on the level-`L` circuit to the probability of a wrong
outcome, with the polylogarithmic overhead.

## The model

* **Circuits.** The bit circuits of `FTQCLean.FT.Tower.BitCircuit` (one-bit gates with classical
  control, two-bit gates, non-destructive `Z` measurements), concatenated with the repetition
  code of length `2 t + 1` (`BitTower.tower`): multi-block circuits with overlapping exRecs.
* **Computer and bath** (Definition 15.2 at the level of locations). The state space is
  `ℓ²(St) ⊗ H` (`CoherentTower.StateSp`): the bits and the classical register (which, as in the
  book, are part of the quantum system), and a bath `H`, any normed complex space, possibly
  infinite-dimensional. The evolution is the time-ordered product of the location operators
  `V l` (`CoherentTower.evol`).
* **Coherent noise** (`CoherentTower.CoherentNoise`). Every `V l` is a contraction, and
  `V l = G l + (V l - G l)`, where the ideal part `G l` performs the ideal location on the
  computer (with any action on the bath: the bath's own dynamics, with memory) and the faulty part
  acts only on the support of the location and the bath, with `‖V l - G l‖ ≤ q`. The bath may
  correlate faults in space and time without restriction. This is the purified independent model
  of eqs. (15.33)-(15.38) when the baths of different locations are separate, and the discrete
  form of a `1`-local non-Markovian model (Definition 15.2, Lemma 15.6) otherwise.
* **Readout.** The final register is measured in the computational basis and read out
  classically (`CoherentTower.outDist`).

## What is proved

1. **Overlapping exRecs under coherent noise** (eqs. (15.72)-(15.90), Lemma 15.7 for multi-block
   circuits). The level map is untruncated badness (`DagExRec.Wiring.ubad`: at least `t + 1`
   faults in the untruncated exRec), which contains the bad set of Procedure 14.1
   (`DagExRec.Wiring.bad_subset_ubad`) and, unlike it, is local. A site lies in at most two exRecs
   (`card_filter_inExRec_le_two`), so a fault path making all of `S` bad has at least `r |S|`
   faults when `2 r ≤ t + 1` (`mul_card_le_of_subset_ubad`). With Claim 15.8
   (`AmplitudeRep.hasRep_indicator`) this gives `‖∑_{S ⊆ bad Φ} W_Φ‖ ≤ p' ^ |S|`,
   `p' = (e A (2 q) / r) ^ r (1 + 2 q) ^ A` (`norm_sum_superset_ubad_le`), also for any malignant
   set criterion (Definition 14.7, `norm_sum_superset_mbad_le`).
2. **Lemma 14.5 / Theorem 14.2 iterated** (`BitTower.outcome_eq_of_cbad_eq_empty`): a fault path of
   the level-`m` circuit whose composed level-`0` fault path is empty gives the ideal outcome.
3. **The tower** (`BitTower.isLocallyBounded_pushW`, `BitTower.norm_sum_cbad_ne_le`): the
   level-`0` operators are locally bounded with the rate `p_th (q / p_th) ^ (r ^ L)`, and the bad
   part of the evolution has norm at most `(1 + p_L) ^ T - 1` (eqs. (15.91)-(15.102)).
4. **Lemma 15.6 in Hilbert space** (`CoherentTower.suppBy_prod_reverse`,
   `CoherentNoise.suppBy_pathOp`): the fault-path operator of `Φ` maps the initial configuration
   only to final configurations of runs of the circuit with faults confined to `Φ`.
5. **Theorem 15.5** (`CoherentTower.wrongProb_tower_le`, `CoherentTower.statDist_tower_le`,
   `CoherentTower.exists_level_wrongProb_le`): the probability of a wrong outcome is at most
   `(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`; for a norm-preserving evolution this is the statistical
   distance to the ideal outcome distribution; below threshold it tends to `0`.
6. **The 7-bit repetition code** (`t = 3`, `r = 2`, `A = 63`): the level map is `q ↦ c q ^ 2` with
   `c = (63 e) ^ 2 (1 + 2 q₀) ^ 63`, and every amplitude `q ≤ 1 / 30000` is below threshold
   (`cohConst_seven_lt`, `lt_threshold_seven`, `wrongProb_seven_le`,
   `exists_level_wrongProb_seven`); the accuracy `δ` is reached with
   `35 x ^ (log₂ 35) T` locations, `x = O(log (T / δ))` (`exists_level_polylog_seven`: the
   polylogarithmic overhead of Theorem 15.5).
7. **Approximate native gates** (Section 15.1.1, `CoherentNoise.ofApprox`,
   `wrongProb_seven_le_of_approx`): a gate within `δ` of the ideal one followed by noise within
   `η` of the identity is coherent noise of amplitude `δ + η`; the threshold survives, lowered by
   the approximation error.

## Remarks on the book

* **Erratum to eq. (15.85) for overlapping exRecs.** The bound `N_s ≤ ∑_{s_1+⋯+s_r = s} ∏ M_{s_i}`
  splits the faults of a fault path among the exRecs, but a fault in an EC gadget shared by two
  exRecs counts for both. For `t = 1` and two consecutive exRecs, two faults in their shared EC
  gadget are malignant for both untruncated exRecs (`s = 2`), while every term of the right side
  has a factor `M_0` or `M_1`, which vanish. Truncation, which the book invokes, is decided by the
  badness of later exRecs, hence not local (`NonMarkovianLevel.badness_not_local`). The correct
  count gives the exponent `⌊(t + 1) / 2⌋` per level instead of `t + 1`
  (`mul_card_le_of_subset_ubad`); a threshold then needs `t ≥ 3` (or the truncation chains of
  `FTQCLean.FT.Assumptions.NonMarkovianLevelReduction`, done there for one-block circuits only).
* The book bounds the output by trace distance `2 ‖ψ_B‖` (eq. (15.103)); for a computation with a
  deterministic ideal outcome the wrong outcomes have probability at most `‖ψ_B‖ ^ 2`
  (`wrongProb_add_le`).

## Restrictions (explicit)

* Bit circuits (the bit-flip model of `FTQCLean.FT.Tower.BitCircuit`): the ideal gates map
  computational basis states to computational basis states. The noise, however, is arbitrary on
  the support of a faulty location (any operator, coherent superpositions and phases included).
* The repetition code with `t ≥ 3` (`2 ≤ r`, `2 r ≤ t + 1`); the instance is `t = 3`.
* Isometric locations that reset bits need an infinite-dimensional bath (for instance with two
  isometries of orthogonal ranges); the theorems hold for contractions, and the statistical
  distance form assumes that the evolution preserves the norm of the initial state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.1.1, Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2,
Theorem 15.5, Lemmas 15.6, 15.7, Claim 15.8, eqs. (15.59)-(15.104)), with Definitions 14.2-14.7,
Procedure 14.1, Lemma 14.5 and Theorem 10.4.

## Main definitions

* `DagExRec.Wiring.ubad`, `DagExRec.Wiring.mbad`: untruncated and malignant badness.
* `CoherentTower.cohRate`, `CoherentTower.cohConst`: the coherent level map.
* `BitTower.ubadSet`, `BitTower.cbad`, `BitTower.pushW`: the level maps of the tower and the
  level-`0` operators.
* `CoherentTower.StateSp`, `CoherentTower.Op`, `CoherentTower.SuppBy`, `CoherentTower.evol`:
  computer and bath, and the evolution.
* `CoherentTower.CoherentNoise`, `CoherentTower.CoherentNoise.ofApprox`: the noise model.
* `CoherentTower.wrongProb`, `CoherentTower.outDist`: the outcome statistics.

## Main statements

* `DagExRec.Wiring.norm_sum_superset_ubad_le`, `DagExRec.Wiring.norm_sum_superset_mbad_le`,
  `DagExRec.Wiring.isLocallyBounded_ubad`: Lemma 15.7 for multi-block circuits.
* `BitTower.outcome_eq_of_cbad_eq_empty`, `BitTower.isLocallyBounded_pushW`,
  `BitTower.norm_sum_cbad_ne_le`: the tower.
* `CoherentTower.wrongProb_tower_le`, `CoherentTower.statDist_tower_le`,
  `CoherentTower.exists_level_wrongProb_le`: Theorem 15.5.
* `CoherentTower.wrongProb_seven_le`, `CoherentTower.exists_level_wrongProb_seven`,
  `CoherentTower.exists_level_polylog_seven`, `CoherentTower.wrongProb_seven_le_of_approx`: the
  7-bit repetition code.
-/

open Finset

/-! ## Part 1: overlapping extended rectangles under coherent noise -/

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk) [DecidableEq Loc]
  [Fintype Loc]

/-- **Untruncated badness** (the "simplest notion of bad exRecs" of Gottesman, p. 315): the
locations whose untruncated exRec contains at least `t + 1` faults of `Φ`. Unlike the bad
locations of Procedure 14.1, membership of `j` depends only on the faults inside the exRec of
`j`. -/
def ubad (t : ℕ) (Φ : Finset (Site Lk Le Lg)) : Finset Loc :=
  univ.filter fun j => t + 1 ≤ #(W.faultsIn Φ j fun _ => false)

variable {W}

theorem mem_ubad {t : ℕ} {Φ : Finset (Site Lk Le Lg)} {j : Loc} :
    j ∈ W.ubad t Φ ↔ t + 1 ≤ #(W.faultsIn Φ j fun _ => false) := by
  simp [ubad]

/-- The locations that are bad by Procedure 14.1 are bad in the untruncated sense: truncation
only removes faults. -/
theorem bad_subset_ubad (t : ℕ) (Φ : Finset (Site Lk Le Lg)) : W.bad t Φ ⊆ W.ubad t Φ := by
  intro j hj
  have h1 := W.mem_bad_iff.mp hj
  have h2 : #(W.faultsIn Φ j (W.cutOf t Φ j)) ≤ #(W.faultsIn Φ j fun _ => false) :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      W.inExRec_mono (mem_filter.mp hx).2⟩
  exact mem_ubad.mpr (h1.trans h2)

/-- More faults, more bad locations. -/
theorem ubad_mono {t : ℕ} {Φ Φ' : Finset (Site Lk Le Lg)} (h : Φ ⊆ Φ') :
    W.ubad t Φ ⊆ W.ubad t Φ' := by
  intro j hj
  refine mem_ubad.mpr ((mem_ubad.mp hj).trans (card_le_card fun x hx => ?_))
  exact mem_filter.mpr ⟨h (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

omit [Fintype Loc] in
/-- A site lies in the untruncated exRecs of at most two locations: an EC location in those of
the producer and the consumer of its link, a gadget location in that of its location. This is
the overlap of exRecs that the counting of eqs. (15.85)-(15.90) has to account for. -/
theorem card_filter_inExRec_le_two (S : Finset Loc) (x : Site Lk Le Lg) :
    #(S.filter fun j : Loc => W.inExRec j (fun _ => false) x = true) ≤ 2 := by
  rcases x with ⟨k, a⟩ | ⟨j', a⟩
  · refine (card_le_card (t := {W.cons k, W.prod k}) fun j hj => ?_).trans card_le_two
    have hj' := (mem_filter.mp hj).2
    rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, inExRec_ec] at hj'
    rcases hj' with h | ⟨h, -⟩
    · simp [h]
    · simp [h]
  · refine (card_le_card (t := {j'}) fun j hj => ?_).trans (by simp)
    have hj' := (mem_filter.mp hj).2
    rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl, inExRec_gad] at hj'
    simp [hj']

omit [Fintype Loc] in
/-- **Double counting over overlapping exRecs**: the numbers of faults of `Υ` in the untruncated
exRecs of the locations of `S` add up to at most `2 |Υ|`. -/
theorem sum_card_faultsIn_le (Υ : Finset (Site Lk Le Lg)) (S : Finset Loc) :
    ∑ j ∈ S, #(W.faultsIn Υ j fun _ => false) ≤ 2 * #Υ := by
  classical
  calc ∑ j ∈ S, #(W.faultsIn Υ j fun _ => false)
      = ∑ j ∈ S, ∑ x ∈ Υ, if W.inExRec j (fun _ => false) x = true then 1 else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [faultsIn, card_filter]
    _ = ∑ x ∈ Υ, ∑ j ∈ S, if W.inExRec j (fun _ => false) x = true then 1 else 0 := sum_comm
    _ ≤ ∑ _x ∈ Υ, 2 := sum_le_sum fun x _ => by
        rw [← card_filter]
        exact W.card_filter_inExRec_le_two S x
    _ = 2 * #Υ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- If every location of `S` is bad in the untruncated sense for `Υ`, then `Υ` has at least
`r |S|` faults whenever `2 r ≤ t + 1`: each fault serves at most two exRecs. -/
theorem mul_card_le_of_subset_ubad {t r : ℕ} (hr : 2 * r ≤ t + 1) {Υ : Finset (Site Lk Le Lg)}
    {S : Finset Loc} (hS : S ⊆ W.ubad t Υ) : r * #S ≤ #Υ := by
  have h1 : ∑ j ∈ S, (t + 1) ≤ ∑ j ∈ S, #(W.faultsIn Υ j fun _ => false) :=
    sum_le_sum fun j hj => mem_ubad.mp (hS hj)
  have h2 := W.sum_card_faultsIn_le Υ S
  rw [sum_const, smul_eq_mul] at h1
  nlinarith

end DagExRec.Wiring

/-! ### Counting subsets with many elements -/

namespace CoherentTower

/-- The weight of the subsets of `C` with at least `m` elements:
`∑_{Υ ⊆ C, |Υ| ≥ m} x ^ |Υ| ≤ C(|C|, m) x ^ m (1 + x) ^ |C|`. -/
theorem sum_powerset_card_ge_le {α : Type*} (C : Finset α) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ Υ ∈ C.powerset with m ≤ #Υ, x ^ #Υ ≤ (#C).choose m * x ^ m * (1 + x) ^ #C := by
  classical
  set n := #C with hn
  rw [sum_filter, sum_powerset_apply_card (fun k => if m ≤ k then x ^ k else 0)]
  by_cases hmn : m ≤ n
  · set d := n - m with hd
    have hsplit : ∑ k ∈ range (n + 1), n.choose k • (if m ≤ k then x ^ k else 0) =
        ∑ j ∈ range (d + 1), (n.choose (m + j) : ℝ) * x ^ (m + j) := by
      rw [show n + 1 = m + (d + 1) by omega, sum_range_add]
      have h0 : ∑ k ∈ range m, n.choose k • (if m ≤ k then x ^ k else 0) = 0 :=
        sum_eq_zero fun k hk => by simp [show ¬ m ≤ k by simpa using hk]
      rw [h0, zero_add]
      refine sum_congr rfl fun j _ => ?_
      simp [nsmul_eq_mul]
    rw [hsplit]
    have hterm : ∀ j ∈ range (d + 1), (n.choose (m + j) : ℝ) * x ^ (m + j) ≤
        n.choose m * x ^ m * ((d.choose j : ℝ) * x ^ j) := by
      intro j _
      have hc : n.choose (m + j) * (m + j).choose m = n.choose m * (n - m).choose (m + j - m) :=
        Nat.choose_mul (Nat.le_add_right m j)
      rw [show m + j - m = j by omega] at hc
      have hpos : 1 ≤ (m + j).choose m := Nat.choose_pos (Nat.le_add_right m j)
      have hle : n.choose (m + j) ≤ n.choose m * d.choose j := by
        calc n.choose (m + j) ≤ n.choose (m + j) * (m + j).choose m :=
              Nat.le_mul_of_pos_right _ hpos
          _ = n.choose m * d.choose j := hc
      have hle' : (n.choose (m + j) : ℝ) ≤ n.choose m * d.choose j := by exact_mod_cast hle
      rw [pow_add]
      calc (n.choose (m + j) : ℝ) * (x ^ m * x ^ j) ≤ (n.choose m * d.choose j) * (x ^ m * x ^ j) :=
            mul_le_mul_of_nonneg_right hle' (by positivity)
        _ = n.choose m * x ^ m * ((d.choose j : ℝ) * x ^ j) := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have hbin : ∑ j ∈ range (d + 1), (d.choose j : ℝ) * x ^ j = (1 + x) ^ d := by
      rw [show (1 : ℝ) + x = x + 1 from add_comm _ _, add_pow]
      refine sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hbin]
    have h1 : (1 + x) ^ d ≤ (1 + x) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h0 : ∑ k ∈ range (n + 1), n.choose k • (if m ≤ k then x ^ k else 0) = 0 :=
      sum_eq_zero fun k hk => by
        have : ¬ m ≤ k := by have := mem_range.mp hk; omega
        simp [this]
    rw [h0]
    positivity

/-- `C(N, k) ≤ (e N / k) ^ k`, here with `N = A s` and `k = r s`: `C(A s, r s) ≤ (e A / r) ^ (r s)`
(the estimate behind eq. (15.90)). -/
theorem choose_mul_le_pow {A r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    ((A * s).choose (r * s) : ℝ) ≤ (Real.exp 1 * A / r) ^ (r * s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  set k := r * s with hk
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := Nat.mul_pos (by omega) hs
    exact_mod_cast this
  have h1 : ((A * s).choose k : ℝ) ≤ ((A * s : ℕ) : ℝ) ^ k / k.factorial :=
    Nat.choose_le_pow_div k (A * s)
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp _ hk0.le k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hrat : ((A * s : ℕ) : ℝ) = (A / r : ℝ) * k := by
    rw [hk]
    have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    push_cast
    field_simp
  calc ((A * s).choose k : ℝ) ≤ ((A * s : ℕ) : ℝ) ^ k / k.factorial := h1
    _ = (A / r : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by rw [hrat, mul_pow]; ring
    _ ≤ (A / r : ℝ) ^ k * Real.exp k := by gcongr
    _ = (Real.exp 1 * A / r) ^ k := by
        rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_natCast_mul, mul_one]]
        rw [← mul_pow]
        ring

end CoherentTower

namespace CoherentTower

/-- **The level map for coherent noise with overlapping exRecs**:
`p' = (e A (2 q) / r) ^ r (1 + 2 q) ^ A`, for exRecs of at most `A` locations, rate `q` and
`2 r ≤ t + 1` (compare the book's `C(A, t + 1) (2 e q) ^ (t + 1)` of eq. (15.66), which assumes
disjoint exRecs). -/
noncomputable def cohRate (A r : ℕ) (q : ℝ) : ℝ :=
  (Real.exp 1 * A / r * (2 * q)) ^ r * (1 + 2 * q) ^ A

theorem cohRate_nonneg (A r : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ cohRate A r q := by
  unfold cohRate
  positivity

end CoherentTower

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

/-- The faults of an untruncated exRec only see the faults inside a region containing it. -/
theorem faultsIn_inter_eq {Φ C : Finset (Site Lk Le Lg)} {j : Loc}
    (h : W.exRec (Le := Le) (Lg := Lg) j (fun _ => false) ⊆ C) :
    W.faultsIn (Φ ∩ C) j (fun _ => false) = W.faultsIn Φ j fun _ => false := by
  ext x
  simp only [faultsIn, mem_filter, mem_inter]
  constructor
  · exact fun h' => ⟨h'.1.1, h'.2⟩
  · exact fun h' => ⟨⟨h'.1, h (W.mem_exRec.mpr h'.2)⟩, h'.2⟩

/-- **The counting of eqs. (15.72)-(15.90) for overlapping exRecs, for any local criterion.**
Let `P` be a property of fault paths that only depends on the faults inside the union `C` of the
untruncated exRecs of the locations of `S`, is upward closed, and forces every location of `S` to
be bad in the untruncated sense. If the fault-path operators `Wt` are locally bounded with the
uniform rate `q`, every untruncated exRec has at most `A` locations and `2 r ≤ t + 1`, then
`‖∑_{P Φ} Wt_Φ‖ ≤ p' ^ |S|`, `p' = (e A (2 q) / r) ^ r (1 + 2 q) ^ A`.

The indicator of `P` has an amplitude representation of cost `∑_{Υ ⊆ C, P Υ} (2 q) ^ |Υ|`
(Claim 15.8, `AmplitudeRep.hasRep_indicator`). Since a fault lies in at most two exRecs, such
a `Υ` has at least `r |S|` faults, and the sets with at least `r |S|` of the at most `A |S|`
locations of `C` weigh at most `C(A |S|, r |S|) (2 q) ^ (r |S|) (1 + 2 q) ^ (A |S|)`. -/
theorem norm_sum_le_of_local {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t r A : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ t + 1)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) (S : Finset Loc)
    (P : Finset (Site Lk Le Lg) → Prop) [DecidablePred P]
    (hloc : ∀ Φ, P Φ ↔ P (Φ ∩ S.biUnion fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false))
    (hmono : ∀ Ξ Υ, Ξ ⊆ Υ → P Ξ → P Υ) (hbad : ∀ Υ, P Υ → S ⊆ W.ubad t Υ) :
    ‖∑ Φ with P Φ, Wt Φ‖ ≤ cohRate A r q ^ #S := by
  classical
  set C := S.biUnion fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false with hC
  have hrep := AmplitudeRep.hasRep_indicator (q := q) hq (E := P) (U := P) C hloc (fun _ h => h)
    hmono
  have h1 := AmplitudeRep.norm_sum_smul_le hW hrep
  have hsum : ∑ Φ, (if P Φ then (1 : ℝ) else 0) • Wt Φ = ∑ Φ with P Φ, Wt Φ := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    split_ifs <;> simp
  rw [hsum] at h1
  refine h1.trans ?_
  have hq2 : 0 ≤ 2 * q := by linarith
  have hcardC : #C ≤ A * #S := by
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ S, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ ∑ _j ∈ S, A :=
          sum_le_sum fun j _ => hA j
      _ = A * #S := by rw [sum_const, smul_eq_mul, mul_comm]
  calc ∑ Υ ∈ C.powerset with P Υ, (2 * q) ^ #Υ
      ≤ ∑ Υ ∈ C.powerset with r * #S ≤ #Υ, (2 * q) ^ #Υ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Υ hΥ => ?_) fun _ _ _ => by positivity
        rw [mem_filter] at hΥ ⊢
        exact ⟨hΥ.1, mul_card_le_of_subset_ubad hr (hbad Υ hΥ.2)⟩
    _ ≤ (#C).choose (r * #S) * (2 * q) ^ (r * #S) * (1 + 2 * q) ^ #C :=
        sum_powerset_card_ge_le C _ hq2
    _ ≤ (A * #S).choose (r * #S) * (2 * q) ^ (r * #S) * (1 + 2 * q) ^ (A * #S) := by
        have hch : ((#C).choose (r * #S) : ℝ) ≤ (A * #S).choose (r * #S) := by
          exact_mod_cast Nat.choose_le_choose _ hcardC
        have hp : (1 + 2 * q) ^ #C ≤ (1 + 2 * q) ^ (A * #S) :=
          pow_le_pow_right₀ (by linarith) hcardC
        gcongr
    _ ≤ (Real.exp 1 * A / r) ^ (r * #S) * (2 * q) ^ (r * #S) * (1 + 2 * q) ^ (A * #S) := by
        gcongr
        exact choose_mul_le_pow hr1 _
    _ = cohRate A r q ^ #S := by
        rw [pow_mul, pow_mul, pow_mul]
        unfold cohRate
        ring

/-- **Lemma 15.7 with overlapping exRecs (eqs. (15.72)-(15.90), corrected)**. Let the fault-path
operators `Wt` of `FT(C)` be locally bounded with the uniform rate `q` (eq. (15.61)), let every
untruncated exRec have at most `A` locations, and let `2 r ≤ t + 1`. Then the sum of `Wt` over
the fault paths for which every location of `S` is bad in the untruncated sense is at most
`p' ^ |S|`, `p' = (e A (2 q) / r) ^ r (1 + 2 q) ^ A`. -/
theorem norm_sum_superset_ubad_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t r A : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ t + 1)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) (S : Finset Loc) :
    ‖∑ Φ with S ⊆ W.ubad t Φ, Wt Φ‖ ≤ cohRate A r q ^ #S := by
  classical
  have hsub : ∀ j ∈ S, W.exRec (Le := Le) (Lg := Lg) j (fun _ => false) ⊆
      S.biUnion fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false :=
    fun j hj => subset_biUnion_of_mem (fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false) hj
  refine norm_sum_le_of_local hq hW hr1 hr hA S _ (fun Φ => ⟨fun h j hj => ?_, fun h j hj => ?_⟩)
    (fun _ _ h hΞ => hΞ.trans (ubad_mono h)) fun _ h => h
  · exact mem_ubad.mpr ((faultsIn_inter_eq (hsub j hj)).symm ▸ mem_ubad.mp (h hj))
  · exact mem_ubad.mpr ((faultsIn_inter_eq (hsub j hj)) ▸ mem_ubad.mp (h hj))

/-- **Bad locations by malignant sets** (Definition 14.7): the locations `j` whose exRec contains
one of the malignant sets `fam j` of faults. -/
def mbad (fam : Loc → Finset (Finset (Site Lk Le Lg))) (Φ : Finset (Site Lk Le Lg)) :
    Finset Loc :=
  univ.filter fun j => ∃ M ∈ fam j, M ⊆ Φ

/-- **Lemma 15.7 with the malignant-set criterion under coherent noise** (Definition 14.7 and
eqs. (15.72)-(15.90)). If every malignant set of `j` lies in the untruncated exRec of `j` and has
at least `t + 1` locations, the fault-path operators summed over the fault paths for which every
location of `S` is malignant are bounded by `p' ^ |S|`, as for the counting criterion. Unlike a
sum of probabilities, this is not a consequence of the bound for the counting criterion: a sum
of operators is not monotone in the set of fault paths summed over. -/
theorem norm_sum_superset_mbad_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t r A : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ t + 1)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    {fam : Loc → Finset (Finset (Site Lk Le Lg))}
    (hfam : ∀ j, ∀ M ∈ fam j, M ⊆ W.exRec j (fun _ => false) ∧ t + 1 ≤ #M) (S : Finset Loc) :
    ‖∑ Φ with S ⊆ mbad fam Φ, Wt Φ‖ ≤ cohRate A r q ^ #S := by
  classical
  have hsub : ∀ j ∈ S, W.exRec (Le := Le) (Lg := Lg) j (fun _ => false) ⊆
      S.biUnion fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false :=
    fun j hj => subset_biUnion_of_mem (fun j => W.exRec (Le := Le) (Lg := Lg) j fun _ => false) hj
  have hmem : ∀ {Φ j}, j ∈ mbad fam Φ ↔ ∃ M ∈ fam j, M ⊆ Φ := by
    intro Φ j
    simp [mbad]
  refine norm_sum_le_of_local hq hW hr1 hr hA S _ (fun Φ => ⟨fun h j hj => ?_, fun h j hj => ?_⟩)
    (fun _ _ h hΞ j hj => ?_) fun Υ h j hj => ?_
  · obtain ⟨M, hM, hMΦ⟩ := hmem.mp (h hj)
    exact hmem.mpr ⟨M, hM, subset_inter hMΦ ((hfam j M hM).1.trans (hsub j hj))⟩
  · obtain ⟨M, hM, hMΦ⟩ := hmem.mp (h hj)
    exact hmem.mpr ⟨M, hM, hMΦ.trans inter_subset_left⟩
  · obtain ⟨M, hM, hMΦ⟩ := hmem.mp (hΞ hj)
    exact hmem.mpr ⟨M, hM, hMΦ.trans h⟩
  · obtain ⟨M, hM, hMΦ⟩ := hmem.mp (h hj)
    refine mem_ubad.mpr ((hfam j M hM).2.trans (card_le_card fun x hx => ?_))
    exact mem_filter.mpr ⟨hMΦ hx, W.mem_exRec.mp ((hfam j M hM).1 hx)⟩

/-- **The coherent level reduction on a wiring**: the level-`(k + 1)` operators
`W'_Ω = ∑_{ubad Φ = Ω} Wt_Φ` (eq. (15.67) with the untruncated level map and the identity
decoder) are locally bounded with the rate `p' = cohRate A r q` (eq. (15.65)). -/
theorem isLocallyBounded_ubad {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t r A : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ t + 1)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (W.ubad t) (AddMonoidHom.id E) Wt)
      fun _ => cohRate A r q :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    exact norm_sum_superset_ubad_le hq hW hr1 hr hA S

end DagExRec.Wiring

/-! ## Part 2: the level maps of the bit-circuit tower -/

namespace BitTower

open CoherentTower

variable (t : ℕ) {Out : Type}

/-- **The level map** of the coherent tower: the locations of `D` whose untruncated exRec in
`FT(D)` contains at least `t + 1` faults of `Φ`. -/
def ubadSet (D : BitCircuit Out) (Φ : Finset (ft t D).L) : Finset D.L :=
  D.wiring.ubad (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) t Φ

/-- **The level-`0` fault path** of a fault path `Φ` of the level-`m` simulation of `C`: the
level maps composed down the tower (Definition 15.1: `Ω ↦ Ω_1 ↦ ⋯ ↦ Ω_m`). -/
def cbad (C : BitCircuit Out) : (m : ℕ) → Finset (tower t C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbad C m (ubadSet t (tower t C m) Φ)

@[simp]
theorem cbad_zero (C : BitCircuit Out) (Φ : Finset (tower t C 0).L) : cbad t C 0 Φ = Φ := rfl

/-- **Correctness of the good part of the tower** (Theorem 14.2 and Lemma 14.5, iterated): if
the level-`0` fault path of `Φ` is empty, every run of the level-`m` simulation with faults
confined to `Φ`, whatever the faulty locations output, has the ideal outcome of `C`. -/
theorem outcome_eq_of_cbad_eq_empty (C : BitCircuit Out) :
    ∀ (m : ℕ) (Φ : Finset (tower t C m).L) (F : (tower t C m).L → Option Fault),
      (tower t C m).Confined Φ F → cbad t C m Φ = ∅ →
        (tower t C m).outcome F = C.outcome fun _ => none
  | 0, Φ, F, hF, h => by
    have hF0 : F = fun _ => none := funext fun l => hF l (by
      rw [cbad_zero] at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    obtain ⟨F₀, hF₀, hr⟩ := exists_sim (t := t) (tower t C m).nodup (Φ := Φ) (F' := F) hF
    have hconf : (tower t C m).Confined (ubadSet t (tower t C m) Φ) F₀ := fun l hl =>
      hF₀ l fun hb => hl (DagExRec.Wiring.bad_subset_ubad t Φ hb)
    rw [← outcome_eq_of_cbad_eq_empty C m _ F₀ hconf h]
    change (tower t C m).readout (dec t (run (ftProg t (tower t C m).prog) F St.init).r) =
      (tower t C m).readout (run (tower t C m).prog F₀ St.init).r
    rw [hr]

/-- The exRecs of every level have at most `9 (2 t + 1)` locations. -/
theorem card_exRec_full_le (D : BitCircuit Out) (j : D.L) :
    #(D.wiring.exRec (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) j fun _ => false) ≤
      exRecBound t :=
  card_exRec_le t D j _

end BitTower

/-! ## Part 3: the tower of amplitude weights -/

namespace CoherentTower

/-- The constant of the coherent level map `q ↦ c q ^ r` for rates at most `q₀`:
`c = (2 e A / r) ^ r (1 + 2 q₀) ^ A`. -/
noncomputable def cohConst (A r : ℕ) (q₀ : ℝ) : ℝ :=
  (2 * Real.exp 1 * A / r) ^ r * (1 + 2 * q₀) ^ A

theorem cohConst_pos {A r : ℕ} (hA : 1 ≤ A) (hr : 1 ≤ r) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    0 < cohConst A r q₀ := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold cohConst
  positivity

theorem cohRate_le {A r : ℕ} {q q₀ : ℝ} (hq : 0 ≤ q) (hle : q ≤ q₀) :
    cohRate A r q ≤ cohConst A r q₀ * q ^ r := by
  have h1 : (1 + 2 * q) ^ A ≤ (1 + 2 * q₀) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : 0 ≤ (2 * Real.exp 1 * A / r) ^ r * q ^ r := by positivity
  calc cohRate A r q = (2 * Real.exp 1 * A / r) ^ r * q ^ r * (1 + 2 * q) ^ A := by
        unfold cohRate
        rw [← mul_pow]
        ring
    _ ≤ (2 * Real.exp 1 * A / r) ^ r * q ^ r * (1 + 2 * q₀) ^ A :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = cohConst A r q₀ * q ^ r := by unfold cohConst; ring

/-- Below the threshold the level map does not increase the rate: `c q ^ r ≤ q` for
`0 ≤ q ≤ p_th = thresholdRate c (r - 1)`, `r ≥ 2`. -/
theorem mul_pow_le_self {c q : ℝ} {r : ℕ} (hc : 0 < c) (hr : 2 ≤ r) (hq : 0 ≤ q)
    (hle : q ≤ thresholdRate c (r - 1)) : c * q ^ r ≤ q := by
  have hp := thresholdRate_pos (t := r - 1) hc
  have hpow := thresholdRate_pow hc (show r - 1 ≠ 0 by omega)
  have h1 : q ^ (r - 1) ≤ thresholdRate c (r - 1) ^ (r - 1) := pow_le_pow_left₀ hq hle _
  rw [hpow] at h1
  have h2 : c * q ^ (r - 1) ≤ 1 := by
    calc c * q ^ (r - 1) ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left h1 hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
  calc c * q ^ r = (c * q ^ (r - 1)) * q := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ 1 * q := mul_le_mul_of_nonneg_right h2 hq
    _ = q := one_mul q

/-- The tower rates are the iterates of the level map `q ↦ c q ^ r`. -/
theorem towerRate_eq_iterate {c q₀ : ℝ} {r : ℕ} (hc : 0 < c) (hr : 2 ≤ r) (m : ℕ) :
    NonMarkovianLevel.towerRate c (r - 1) q₀ m = (fun q => c * q ^ r)^[m] q₀ := by
  induction m with
  | zero => simp [NonMarkovianLevel.towerRate_zero hc]
  | succ m ih =>
    rw [NonMarkovianLevel.towerRate_succ hc (show r - 1 ≠ 0 by omega), ih,
      Function.iterate_succ_apply', Nat.sub_add_cancel (by omega)]

end CoherentTower

namespace BitTower

open CoherentTower

variable (t : ℕ) {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The level-`0` operators** `W_Ω = ∑_{Φ ↦ Ω} Wt_Φ` of the level-`m` simulation (eq. (15.67)
iterated, with the identity decoder): the sum of the physical fault-path operators over the
fault paths whose level-`0` fault path is `Ω`. -/
def pushW (C : BitCircuit Out) (m : ℕ) (Wt : Finset (tower t C m).L → E) (Ω : Finset C.L) : E :=
  ∑ Φ with cbad t C m Φ = Ω, Wt Φ

omit [NormedSpace ℝ E] in
theorem pushW_succ (C : BitCircuit Out) (m : ℕ) (Wt : Finset (tower t C (m + 1)).L → E) :
    pushW t C (m + 1) Wt = pushW t C m
      (NonMarkovianLevel.levelWeight (ubadSet t (tower t C m)) (AddMonoidHom.id E) Wt) := by
  funext Ω
  simp only [pushW, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  rw [sum_filter, sum_filter]
  refine (sum_fiberwise univ (ubadSet t (tower t C m))
    (fun Φ : Finset (tower t C (m + 1)).L => if cbad t C (m + 1) Φ = Ω then Wt Φ else 0)).symm.trans
      (sum_congr rfl fun Ψ _ => ?_)
  split_ifs with h
  · refine sum_congr rfl fun Φ hΦ => ?_
    exact ite_eq_left ((congrArg (cbad t C m) (mem_filter.mp hΦ).2).trans h)
  · refine sum_eq_zero fun Φ hΦ => ?_
    exact ite_eq_right fun h' => h (((congrArg (cbad t C m) (mem_filter.mp hΦ).2).symm.trans h'))

omit [NormedSpace ℝ E] in
/-- The level-`0` operators sum to the evolution. -/
theorem sum_pushW (C : BitCircuit Out) (m : ℕ) (Wt : Finset (tower t C m).L → E) :
    ∑ Ω, pushW t C m Wt Ω = ∑ Φ, Wt Φ := by
  unfold pushW
  exact sum_fiberwise _ _ _

/-- **Lemma 15.7 for every level of the coherent tower, concatenated** (eqs. (15.91)-(15.96)).
Let the fault-path operators of the level-`m` simulation be locally bounded with the uniform rate
`q ≤ q₀`, with `q₀` at most the threshold `p_th = thresholdRate c (r - 1)` of the level map
`q ↦ c q ^ r`, `c = cohConst A r q₀`, `A = 9 (2 t + 1)`, `2 ≤ r`, `2 r ≤ t + 1`. Then the
level-`0` operators are locally bounded with the rate `p_th (q / p_th) ^ (r ^ m)`. -/
theorem isLocallyBounded_pushW (C : BitCircuit Out) {r : ℕ} (hr2 : 2 ≤ r) (hr : 2 * r ≤ t + 1)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate (cohConst (exRecBound t) r q₀) (r - 1)) :
    ∀ (m : ℕ) (Wt : Finset (tower t C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushW t C m Wt)
          fun _ => NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q m := by
  set c := cohConst (exRecBound t) r q₀ with hcdef
  have hc : 0 < c := cohConst_pos (by simp only [exRecBound]; omega) (by omega) hq₀
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushW t C 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hstep := DagExRec.Wiring.isLocallyBounded_ubad
      (W := (tower t C m).wiring) (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) hq hW
      (by omega : 1 ≤ r) hr (card_exRec_full_le t (tower t C m))
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (cohRate_nonneg _ _ hq) (cohRate_le (A := exRecBound t) (r := r) hq hle)
    have hq' : 0 ≤ c * q ^ r := by positivity
    have hle' : c * q ^ r ≤ q₀ :=
      (mul_pow_le_self hc hr2 hq (hle.trans hth)).trans hle
    have h := ih _ (c * q ^ r) hq' hle' hstep'
    rw [pushW_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [towerRate_eq_iterate hc hr2, towerRate_eq_iterate hc hr2, Function.iterate_succ_apply]

/-- **The bad part of the coherent tower** (eqs. (15.97)-(15.102)): the sum of the physical
fault-path operators over the fault paths with a nonempty level-`0` fault path has norm at most
`(1 + p_m) ^ T - 1`, `T` the number of locations of `C`. -/
theorem norm_sum_cbad_ne_le (C : BitCircuit Out) {r : ℕ} (hr2 : 2 ≤ r) (hr : 2 * r ≤ t + 1)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate (cohConst (exRecBound t) r q₀) (r - 1)) (m : ℕ)
    (Wt : Finset (tower t C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbad t C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q₀ m) ^
        Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushW t C hr2 hr hq₀ hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushW
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbad t C m)
    (fun Φ => if cbad t C m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end BitTower

/-! ## Part 4: coherent non-Markovian noise in Hilbert space -/

namespace BitTower

/-- The states of a bit circuit are pairs (bits, register). -/
def stEquiv (Q K : Type) : St Q K ≃ (Q → Bool) × (K → Bool) where
  toFun s := (s.x, s.r)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (Q K : Type) [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] :
    Fintype (St Q K) :=
  Fintype.ofEquiv _ (stEquiv Q K).symm

instance (Q K : Type) [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] :
    DecidableEq (St Q K) :=
  (stEquiv Q K).decidableEq

instance (Q K : Type) : Nonempty (St Q K) :=
  ⟨St.init⟩

/-- Every level of the tower has a finite register when the circuit has one. -/
@[instance_reducible]
def towerFintypeK (t : ℕ) {Out : Type} (C : BitCircuit Out) [hK : Fintype C.K] :
    ∀ m, Fintype (tower t C m).K
  | 0 => hK
  | m + 1 =>
    haveI := towerFintypeK t C m
    (inferInstance : Fintype (((tower t C m).K ⊕ (tower t C m).Q) × Fin (2 * t + 1)))

/-- A faulty location followed or preceded by the same location changes only its support:
`ins.apply (some v) (ins.apply o s) = ins.apply (some v) s`. -/
theorem apply_some_apply {Q K : Type} [DecidableEq Q] [DecidableEq K] (ins : Instr Q K)
    (v : Fault) (o : Option Fault) (s : St Q K) :
    ins.apply (some v) (ins.apply o s) = ins.apply (some v) s := by
  cases ins with
  | gate q f =>
    cases o <;> ext <;>
      simp [Instr.apply, Instr.applyC, Instr.qfault, Instr.qact, Instr.rfault, Instr.ract]
  | gate2 a b hab g =>
    cases o <;> ext q' <;>
      simp only [Instr.apply, Instr.applyC, Instr.qfault, Instr.qact, Instr.rfault, Instr.ract,
        Function.update_apply] <;>
      split_ifs <;> simp_all
  | meas q c =>
    cases o <;> ext <;>
      simp [Instr.apply, Instr.applyC, Instr.qfault, Instr.qact, Instr.rfault, Instr.ract]

end BitTower

namespace CoherentTower

open BitTower

section Support

variable {X : Type*} [Fintype X] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The state space of computer and bath**, `ℓ²(X) ⊗ H`: a vector of the bath `H` for every
configuration `x` of the computer (for a bit circuit, the bits and the classical register,
which are part of the quantum system as in Gottesman's Definition 15.2). The bath is any normed
complex space, possibly infinite-dimensional. -/
abbrev StateSp (X H : Type*) [NormedAddCommGroup H] : Type _ :=
  PiLp 2 fun _ : X => H

/-- Operators on computer and bath. -/
abbrev Op (X H : Type*) [Fintype X] [NormedAddCommGroup H] [NormedSpace ℂ H] : Type _ :=
  StateSp X H →L[ℂ] StateSp X H

/-- **The operator `M` moves configurations along the relation `R`**: the component of `M ψ` at
`x'` vanishes unless `ψ` has a nonzero component at some `x` with `R x x'`. For the ideal part
of a location `R` is its ideal action; for the faulty part, "unchanged outside the support of
the location". The bath is arbitrary: the operator may act on it in any way. -/
def SuppBy (R : X → X → Prop) (M : Op X H) : Prop :=
  ∀ (ψ : StateSp X H) (x' : X), M ψ x' ≠ 0 → ∃ x, ψ x ≠ 0 ∧ R x x'

theorem SuppBy.mono {R R' : X → X → Prop} {M : Op X H} (h : SuppBy R M)
    (hR : ∀ x x', R x x' → R' x x') : SuppBy R' M := fun ψ x' hx => by
  obtain ⟨x, hx, hR'⟩ := h ψ x' hx
  exact ⟨x, hx, hR x x' hR'⟩

theorem suppBy_one : SuppBy (X := X) (H := H) (· = ·) 1 := fun _ x' hx => ⟨x', hx, rfl⟩

theorem SuppBy.mul {R R' : X → X → Prop} {M M' : Op X H} (h : SuppBy R M) (h' : SuppBy R' M') :
    SuppBy (fun x x'' => ∃ x', R x x' ∧ R' x' x'') (M' * M) := fun ψ x'' hx => by
  obtain ⟨x', hx', hR'⟩ := h' (M ψ) x'' hx
  obtain ⟨x, hx, hR⟩ := h ψ x' hx'
  exact ⟨x, hx, x', hR, hR'⟩

theorem SuppBy.add {R : X → X → Prop} {M M' : Op X H} (h : SuppBy R M) (h' : SuppBy R M') :
    SuppBy R (M + M') := fun ψ x' hx => by
  by_cases hM : M ψ x' = 0
  · refine h' ψ x' fun h0 => hx ?_
    rw [show (M + M') ψ = M ψ + M' ψ from rfl, PiLp.add_apply, hM, h0, add_zero]
  · exact h ψ x' hM

theorem SuppBy.sub {R : X → X → Prop} {M M' : Op X H} (h : SuppBy R M) (h' : SuppBy R M') :
    SuppBy R (M - M') := fun ψ x' hx => by
  by_cases hM : M ψ x' = 0
  · refine h' ψ x' fun h0 => hx ?_
    rw [show (M - M') ψ = M ψ - M' ψ from rfl, PiLp.sub_apply, hM, h0, sub_zero]
  · exact h ψ x' hM

theorem suppBy_zero (R : X → X → Prop) : SuppBy (H := H) R 0 := fun _ _ hx =>
  absurd (by simp) hx

theorem suppBy_sum {ι : Type*} (s : Finset ι) {R : X → X → Prop} {M : ι → Op X H}
    (h : ∀ i ∈ s, SuppBy R (M i)) : SuppBy R (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using suppBy_zero R
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Support

/-! ### The evolution of a bit circuit -/

section Evolution

variable {Out : Type}

theorem ofFn_rev {α : Type*} : ∀ {n : ℕ} (f : Fin n → α),
    (List.ofFn fun i => f i.rev) = (List.ofFn f).reverse
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    congr 1
    · rw [← ofFn_rev (fun i => f i.castSucc)]
      congr 1
      funext i
      rw [Fin.rev_succ]

/-- The labels of a bit circuit in reverse order of time. -/
def labelEquiv (D : BitCircuit Out) : Fin (D.prog.map Prod.fst).length ≃ D.L :=
  Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ D.nodup D.complete)

/-- **The evolution of a bit circuit** as a multilinear function of its location operators: the
time-ordered product, later locations to the left (eq. (15.34): `∏_L V_L`). -/
noncomputable def evol (D : BitCircuit Out) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : D.L => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr (labelEquiv D)

theorem evol_apply (D : BitCircuit Out) {A : Type*} [Ring A] [Algebra ℂ A] (y : D.L → A) :
    evol D A y = (D.prog.map fun x => y x.1).reverse.prod := by
  rw [evol, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  have h1 : (fun i => y (labelEquiv D i)) =
      fun i => (fun j : Fin (D.prog.map Prod.fst).length => y (D.prog.map Prod.fst)[(j : ℕ)])
        i.rev := by
    funext i
    rfl
  rw [h1]
  refine (ofFn_rev (fun j : Fin _ => y (D.prog.map Prod.fst)[(j : ℕ)])).trans ?_
  rw [List.ofFn_getElem_eq_map, List.map_map]
  rfl

/-- The evolution is contractive in each factor. -/
theorem norm_evol_le (D : BitCircuit Out) {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] (y : D.L → A) : ‖evol D A y‖ ≤ ∏ l, ‖y l‖ := by
  rw [evol, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (labelEquiv D) fun l => ‖y l‖

end Evolution

end CoherentTower

namespace CoherentTower

open BitTower

/-! ### Fault paths of a bit circuit in Hilbert space -/

section Paths

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- The ideal action of a location on the configurations. -/
def idealRel (ins : Instr Q K) (s s' : St Q K) : Prop :=
  s' = ins.apply none s

/-- The action of a faulty location: the configuration is unchanged outside the support of the
location (its bits, and the recorded cell of a measurement), arbitrary on it. -/
def faultRel (ins : Instr Q K) (s s' : St Q K) : Prop :=
  ∃ v, s' = ins.apply (some v) s

theorem faultRel_of_idealRel_faultRel {ins : Instr Q K} {s s' s'' : St Q K}
    (h : idealRel ins s s') (h' : faultRel ins s' s'') : faultRel ins s s'' := by
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v, by rw [h, apply_some_apply]⟩

theorem faultRel_trans {ins : Instr Q K} {s s' s'' : St Q K}
    (h : faultRel ins s s') (h' : faultRel ins s' s'') : faultRel ins s s'' := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v, apply_some_apply ins v (some w) s⟩

variable [Fintype Q] [Fintype K] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The fault-path operators act ideally outside the fault path** (Lemma 15.6, "`W_Ω` performs
the correct ideal operation at locations `L ∉ Ω`", and Lemma 14.5 in Hilbert space). If the
operator of every location of `Φ` changes the configuration only on the support of the location
and that of every other location acts ideally, the time-ordered product moves a configuration
`s` only to final configurations of runs of the circuit from `s` with faults confined to `Φ`. -/
theorem suppBy_prod_reverse (Φ : Finset L) :
    ∀ (P : List (L × Instr Q K)), (P.map Prod.fst).Nodup → ∀ y : L → Op (St Q K) H,
      (∀ x ∈ P, (x.1 ∈ Φ → SuppBy (faultRel x.2) (y x.1)) ∧
        (x.1 ∉ Φ → SuppBy (idealRel x.2) (y x.1))) →
      SuppBy (fun s s' => ∃ F : L → Option Fault, (∀ l, l ∉ Φ → F l = none) ∧ run P F s = s')
        (P.map fun x => y x.1).reverse.prod
  | [], _, y, _ => by
    rw [List.map_nil, List.reverse_nil, List.prod_nil]
    exact suppBy_one.mono fun s s' h => ⟨fun _ => none, fun _ _ => rfl, by rw [run_nil]; exact h⟩
  | x :: P, hP, y, hy => by
    classical
    have hP' : (P.map Prod.fst).Nodup := (List.nodup_cons.mp hP).2
    have hx : x.1 ∉ P.map Prod.fst := (List.nodup_cons.mp hP).1
    have ih := suppBy_prod_reverse Φ P hP' y fun z hz => hy z (List.mem_cons_of_mem _ hz)
    have hyx : SuppBy (fun s s' => (x.1 ∈ Φ ∧ faultRel x.2 s s') ∨ (x.1 ∉ Φ ∧ idealRel x.2 s s'))
        (y x.1) := by
      by_cases h : x.1 ∈ Φ
      · exact ((hy x List.mem_cons_self).1 h).mono fun s s' h' => Or.inl ⟨h, h'⟩
      · exact ((hy x List.mem_cons_self).2 h).mono fun s s' h' => Or.inr ⟨h, h'⟩
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    refine (hyx.mul ih).mono ?_
    rintro s s'' ⟨s', hR, F, hF, hrun⟩
    have hcongr : ∀ G : L → Option Fault, (∀ z ∈ P, G z.1 = F z.1) → run P G s' = s'' :=
      fun G hG => (run_congr hG s').trans hrun
    rcases hR with ⟨hΦ, v, rfl⟩ | ⟨hΦ, rfl⟩
    · refine ⟨Function.update F x.1 (some v), fun l hl => ?_, ?_⟩
      · have : l ≠ x.1 := fun h => hl (h ▸ hΦ)
        rw [Function.update_of_ne this]
        exact hF l hl
      · rw [run_cons, Function.update_self]
        refine hcongr _ fun z hz => Function.update_of_ne (fun h => hx ?_) _ _
        exact h ▸ List.mem_map_of_mem hz
    · refine ⟨F, hF, ?_⟩
      rw [run_cons, hF x.1 hΦ]
      exact hrun

end Paths

/-! ### The coherent noise model and Theorem 15.5 -/

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Coherent non-Markovian noise on a bit circuit** (Gottesman, Definition 15.2, at the level
of locations; eqs. (15.33)-(15.38) for the purified independent model). The computer and its
bath, a normed space `H` shared by all locations and kept throughout the computation, evolve by
the time-ordered product of the location operators `V l` on `ℓ²(St) ⊗ H` (computer qubits in the
computational basis, register included, and bath). Every `V l` is a contraction and splits as
`V l = G l + (V l - G l)`:
* the **ideal part** `G l` performs the ideal location on the computer, together with any action
  on the bath (the bath's own dynamics, with memory, may be absorbed into it);
* the **faulty part** `V l - G l` acts only on the support of the location and the bath, with
  norm at most `q`: the coherent error amplitude of the location.

The bath may correlate the faults of different locations in space and time without restriction;
only the amplitude `q` per location is bounded, as the noise strength of a `1`-local model bounds
`‖E_Ω‖ ≤ (m η) ^ |Ω|` (Lemma 15.6). -/
structure CoherentNoise (D : BitCircuit Out) [Fintype D.K] (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] (q : ℝ) where
  /-- The actual location operators on computer and bath. -/
  V : D.L → Op (St D.Q D.K) H
  /-- Their ideal parts. -/
  G : D.L → Op (St D.Q D.K) H
  /-- The locations are contractions (for instance isometries of computer and bath). -/
  norm_V_le : ∀ l, ‖V l‖ ≤ 1
  /-- The ideal part performs the ideal location on the computer. -/
  ideal : ∀ x ∈ D.prog, SuppBy (idealRel x.2) (G x.1)
  /-- The faulty part acts only on the support of the location (and on the bath). -/
  local_fault : ∀ x ∈ D.prog, SuppBy (faultRel x.2) (V x.1 - G x.1)
  /-- The coherent error amplitude of every location is at most `q`. -/
  norm_sub_le : ∀ l, ‖V l - G l‖ ≤ q

namespace CoherentNoise

variable {D : BitCircuit Out} [Fintype D.K] {q : ℝ}

/-- The evolution of computer and bath under the noise. -/
noncomputable def evolution (N : CoherentNoise D H q) : Op (St D.Q D.K) H :=
  evol D (Op (St D.Q D.K) H) N.V

/-- The fault-path operators of eq. (15.34): the faulty part at the locations of `Φ`, the ideal
part elsewhere. -/
noncomputable def pathOp (N : CoherentNoise D H q) (Φ : Finset D.L) : Op (St D.Q D.K) H :=
  evol D (Op (St D.Q D.K) H) (Φ.piecewise (fun l => N.V l - N.G l) N.G)

variable [Nontrivial H]

/-- **Eqs. (15.34)-(15.38)**: the evolution is the sum of the fault-path operators, and these are
locally bounded with the rate `q`. -/
theorem sum_pathOp_and_isLocallyBounded (N : CoherentNoise D H q) :
    ∑ Φ, N.pathOp Φ = N.evolution ∧ IsLocallyBounded N.pathOp fun _ => q := by
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split (evol D (Op (St D.Q D.K) H))
    (norm_evol_le D) N.G (fun l => N.V l - N.G l) fun l => by
      rw [add_sub_cancel]
      exact N.norm_V_le l
  refine ⟨h1.trans (by simp only [add_sub_cancel]; rfl), fun S => (h2 S).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_sub_le l

omit [Nontrivial H] in
/-- The fault-path operator of `Φ` moves the initial configuration only to final configurations
of runs with faults confined to `Φ`. -/
theorem suppBy_pathOp (N : CoherentNoise D H q) (Φ : Finset D.L) :
    SuppBy (fun s s' => ∃ F : D.L → Option Fault, D.Confined Φ F ∧ run D.prog F s = s')
      (N.pathOp Φ) := by
  rw [pathOp, evol_apply]
  refine suppBy_prod_reverse Φ D.prog D.nodup _ fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    exact N.local_fault x hx
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact N.ideal x hx

end CoherentNoise

end CoherentTower

/-! ## Part 5: Theorem 15.5 for the coherent tower -/

namespace CoherentTower

open BitTower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The probability that the readout of the final state `ψ` of the circuit `D` is not `o`: the
weight of the configurations whose register reads out to another outcome. -/
noncomputable def wrongProb (D : BitCircuit Out) [Fintype D.K] (o : Out)
    (ψ : StateSp (St D.Q D.K) H) : ℝ :=
  ∑ s with D.readout s.r ≠ o, ‖ψ s‖ ^ 2

/-- The outcome distribution of the final state `ψ` (the Born rule for the computational-basis
measurement of the register, followed by the classical readout). -/
noncomputable def outDist (D : BitCircuit Out) [Fintype D.K] (ψ : StateSp (St D.Q D.K) H)
    (o : Out) : ℝ :=
  ∑ s with D.readout s.r = o, ‖ψ s‖ ^ 2

/-- If the good part of the evolution leaves the wrong configurations empty, the wrong outcomes
have probability at most `(‖bad‖ ‖ψ₀‖) ^ 2` (eqs. (15.97)-(15.104); the book's trace-distance
bound `2 ‖ψ_B‖` becomes the sharper `‖ψ_B‖ ^ 2` for the distribution of a deterministic
computation). -/
theorem wrongProb_add_le (D : BitCircuit Out) [Fintype D.K] (o : Out)
    (good bad : Op (St D.Q D.K) H) (ψ₀ : StateSp (St D.Q D.K) H)
    (hgood : ∀ s, D.readout s.r ≠ o → good ψ₀ s = 0) :
    wrongProb D o ((good + bad) ψ₀) ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
  have h1 : wrongProb D o ((good + bad) ψ₀) = ∑ s with D.readout s.r ≠ o, ‖bad ψ₀ s‖ ^ 2 := by
    refine sum_congr rfl fun s hs => ?_
    rw [show (good + bad) ψ₀ = good ψ₀ + bad ψ₀ from rfl, PiLp.add_apply,
      hgood s (mem_filter.mp hs).2, zero_add]
  rw [h1]
  calc ∑ s with D.readout s.r ≠ o, ‖bad ψ₀ s‖ ^ 2 ≤ ∑ s, ‖bad ψ₀ s‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀

variable [Nontrivial H] (t : ℕ)

/-- **Theorem 15.5 for coherent non-Markovian noise, the bound** (Gottesman, Theorem 15.5 with
Lemmas 15.6, 15.7 and eqs. (15.97)-(15.104), for the repetition-code tower of bit circuits). Let
`C` be a bit circuit with `T` locations, `L` a level of the tower `C_{k+1} = FT(C_k)` built with
the repetition code of length `2 t + 1`, and let the level-`L` simulation undergo coherent
non-Markovian noise (`CoherentNoise`) with amplitude `q₀` per location, below the threshold of
the coherent level map: `q₀ ≤ thresholdRate c (r - 1)`, `c = cohConst (9 (2 t + 1)) r q₀`, for
some `2 ≤ r` with `2 r ≤ t + 1`. Starting from the all-`0` configuration (with any state of the
bath), the final state of computer and bath gives a wrong outcome with probability at most
`(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ (r ^ L)`.

Nothing is assumed of the levels: every level reduction is proved (`isLocallyBounded_ubad`,
`outcome_eq_of_cbad_eq_empty`). -/
theorem wrongProb_tower_le (C : BitCircuit Out) (L : ℕ) [Fintype (tower t C L).K] {r : ℕ}
    (hr2 : 2 ≤ r) (hr : 2 * r ≤ t + 1) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate (cohConst (exRecBound t) r q₀) (r - 1))
    (N : CoherentNoise (tower t C L) H q₀) (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H)
    (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
      (((1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q₀ L) ^
        Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  set good := ∑ Φ with cbad t C L Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with ¬ cbad t C L Φ = ∅, N.pathOp Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1)
      q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbad_ne_le t C hr2 hr hq₀ hth L N.pathOp hW
  have hsupp : SuppBy (fun s s' => ∃ Φ, cbad t C L Φ = ∅ ∧
      ∃ F : (tower t C L).L → Option Fault, (tower t C L).Confined Φ F ∧
        run (tower t C L).prog F s = s') good :=
    suppBy_sum _ fun Φ hΦ => (N.suppBy_pathOp Φ).mono fun _ _ h => ⟨Φ, (mem_filter.mp hΦ).2, h⟩
  have hgood : ∀ s, (tower t C L).readout s.r ≠ C.outcome (fun _ => none) → good ψ₀ s = 0 := by
    intro s' hs'
    by_contra h
    obtain ⟨s, hs, Φ, hΦ, F, hF, hrun⟩ := hsupp ψ₀ s' h
    obtain rfl := hψ₀ s hs
    refine hs' ?_
    rw [← outcome_eq_of_cbad_eq_empty t C L Φ F hF hΦ, ← hrun]
    rfl
  rw [hev]
  refine (wrongProb_add_le _ _ good bad ψ₀ hgood).trans ?_
  gcongr

omit [NormedSpace ℂ H] [Nontrivial H] in
/-- The outcome distribution of a normalized final state is a probability distribution. -/
theorem isProbDist_outDist [Fintype Out] (D : BitCircuit Out) [Fintype D.K]
    {ψ : StateSp (St D.Q D.K) H} (hψ : ‖ψ‖ = 1) : IsProbDist (outDist D ψ) where
  nonneg _ := sum_nonneg fun _ _ => by positivity
  sum_eq_one := by
    unfold outDist
    rw [sum_fiberwise univ (fun s : St D.Q D.K => D.readout s.r) fun s => ‖ψ s‖ ^ 2,
      ← PiLp.norm_sq_eq_of_L2, hψ, one_pow]

omit [NormedSpace ℂ H] [Nontrivial H] in
/-- For a normalized final state, the statistical distance of its outcome distribution to the
point distribution at `o` is the probability of the wrong outcomes. -/
theorem statDist_outDist_eq [Fintype Out] (D : BitCircuit Out) [Fintype D.K]
    {ψ : StateSp (St D.Q D.K) H} (hψ : ‖ψ‖ = 1) (o : Out) :
    totalVariationDistance (outDist D ψ) (PauliFrame.pointDistOn o) = wrongProb D o ψ := by
  rw [statDist_pointDistOn_eq (isProbDist_outDist D hψ)]
  have h := (isProbDist_outDist D hψ).sum_eq_one
  have hsplit : ∑ s : St D.Q D.K, ‖ψ s‖ ^ 2 = outDist D ψ o + wrongProb D o ψ := by
    unfold outDist wrongProb
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [← PiLp.norm_sq_eq_of_L2, hψ, one_pow] at hsplit
  linarith

/-- **Theorem 15.5 for coherent non-Markovian noise, as a statistical distance** (Gottesman,
Theorem 15.5): with the hypotheses of `wrongProb_tower_le`, a normalized initial state and a
norm-preserving evolution (for instance isometric locations), the outcome distribution of the
level-`L` simulation is within statistical distance `((1 + p_L) ^ T - 1) ^ 2` of the ideal
outcome distribution of `C`. -/
theorem statDist_tower_le [Fintype Out] (C : BitCircuit Out) (L : ℕ)
    [Fintype (tower t C L).K] {r : ℕ} (hr2 : 2 ≤ r) (hr : 2 * r ≤ t + 1) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate (cohConst (exRecBound t) r q₀) (r - 1))
    (N : CoherentNoise (tower t C L) H q₀) (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H)
    (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) (hn₀ : ‖ψ₀‖ = 1) (hn : ‖N.evolution ψ₀‖ = 1) :
    totalVariationDistance (outDist (tower t C L) (N.evolution ψ₀)) (noisy C).ideal ≤
      ((1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q₀ L) ^
        Fintype.card C.L - 1) ^ 2 := by
  rw [noisy_ideal, statDist_outDist_eq _ hn]
  have h := wrongProb_tower_le t C L hr2 hr hq₀ hth N ψ₀ hψ₀
  rwa [hn₀, mul_one] at h

/-- **Theorem 15.5 for coherent non-Markovian noise, the threshold** (Gottesman, Theorem 15.5):
below the threshold, for every `ε > 0` there is a level from which on every simulation of `C`
under every coherent non-Markovian noise of amplitude `q₀` outputs a wrong answer with
probability at most `ε ^ 2 ‖ψ₀‖ ^ 2`. -/
theorem exists_level_wrongProb_le (C : BitCircuit Out) {r : ℕ} (hr2 : 2 ≤ r)
    (hr : 2 * r ≤ t + 1) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < thresholdRate (cohConst (exRecBound t) r q₀) (r - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower t C L).K] (N : CoherentNoise (tower t C L) H q₀)
      (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hc : 0 < cohConst (exRecBound t) r q₀ :=
    cohConst_pos (by simp only [exRecBound]; omega) (by omega) hq₀
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt hc (show r - 1 ≠ 0 by omega) hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL _ N ψ₀ hψ₀ => ?_⟩
  refine (wrongProb_tower_le t C L hr2 hr hq₀ hlt.le N ψ₀ hψ₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q₀ L) ^
      Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := r - 1) hc hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate (cohConst (exRecBound t) r q₀) (r - 1) q₀
        L) ^ Fintype.card C.L := one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

end CoherentTower

/-! ## Part 6: approximate gates, the 7-bit repetition code and the overhead -/

namespace CoherentTower

open BitTower

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace CoherentNoise

variable {D : BitCircuit Out} [Fintype D.K]

/-- A noise model of amplitude `q` has every larger amplitude. -/
def mono {q q' : ℝ} (N : CoherentNoise D H q) (h : q ≤ q') : CoherentNoise D H q' where
  V := N.V
  G := N.G
  norm_V_le := N.norm_V_le
  ideal := N.ideal
  local_fault := N.local_fault
  norm_sub_le l := (N.norm_sub_le l).trans h

@[simp]
theorem mono_V {q q' : ℝ} (N : CoherentNoise D H q) (h : q ≤ q') : (N.mono h).V = N.V := rfl

/-- **Approximate native gates as a coherent error** (Gottesman, Section 15.1.1: "the threshold
still exists, but is lower"). Every location `l` is implemented by a gate `V' l` that
approximates the ideal location `G l` to `‖V' l - G l‖ ≤ δ` (both acting on the computer and the
bath, the difference only on the support of the location), followed by a noise operator `N l`
with `‖N l - 1‖ ≤ η`, acting on the support of the location and the bath. The location
`N l * V' l` is coherent noise of amplitude `δ + η`: the approximation error simply adds to the
coherent noise amplitude, so Theorem 15.5 holds whenever `δ + η` is below the threshold. -/
def ofApprox {δ η : ℝ} (G V' Nz : D.L → Op (St D.Q D.K) H)
    (hG : ∀ x ∈ D.prog, SuppBy (idealRel x.2) (G x.1))
    (hV' : ∀ x ∈ D.prog, SuppBy (faultRel x.2) (V' x.1 - G x.1))
    (hNz : ∀ x ∈ D.prog, SuppBy (faultRel x.2) (Nz x.1 - 1))
    (hV'n : ∀ l, ‖V' l‖ ≤ 1) (hNzn : ∀ l, ‖Nz l‖ ≤ 1) (hδ : ∀ l, ‖V' l - G l‖ ≤ δ)
    (hη : ∀ l, ‖Nz l - 1‖ ≤ η) : CoherentNoise D H (δ + η) where
  V l := Nz l * V' l
  G := G
  norm_V_le l := by
    have h1 := hV'n l
    have h2 := hNzn l
    have h3 := norm_nonneg (Nz l)
    have h4 := norm_nonneg (V' l)
    exact (norm_mul_le _ _).trans (by nlinarith)
  ideal := hG
  local_fault x hx := by
    have heq : Nz x.1 * V' x.1 - G x.1 =
        ((Nz x.1 - 1) * G x.1 + (Nz x.1 - 1) * (V' x.1 - G x.1)) + (V' x.1 - G x.1) := by
      noncomm_ring
    rw [heq]
    refine ((((hG x hx).mul (hNz x hx)).mono fun s s'' ⟨s', h, h'⟩ =>
      faultRel_of_idealRel_faultRel h h').add (((hV' x hx).mul (hNz x hx)).mono
        fun s s'' ⟨s', h, h'⟩ => faultRel_trans h h')).add (hV' x hx)
  norm_sub_le l := by
    have heq : Nz l * V' l - G l = (Nz l - 1) * V' l + (V' l - G l) := by noncomm_ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h2 := hV'n l
    have h3 := hη l
    have h4 := norm_nonneg (Nz l - 1)
    have h5 := norm_nonneg (V' l)
    have h1 : ‖(Nz l - 1) * V' l‖ ≤ η := (norm_mul_le _ _).trans (by nlinarith)
    linarith [hδ l]

end CoherentNoise

variable [DecidableEq Out]

/-- **The coherent threshold of the 7-bit repetition code** (`t = 3`, `r = 2`, exRecs of at most
`A = 63` locations): the constant of the level map `q ↦ c q ^ 2` at `q₀ = 1 / 30000` is
`c = (63 e) ^ 2 (1 + 1 / 15000) ^ 63 < 30000`. -/
theorem cohConst_seven_lt : cohConst (exRecBound 3) 2 (1 / 30000) < 30000 := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have key : cohConst (exRecBound 3) 2 (1 / 30000) =
      (63 * Real.exp 1) ^ 2 * (1 + 2 * (1 / 30000 : ℝ)) ^ 63 := by
    unfold cohConst exRecBound
    push_cast
    ring
  rw [key]
  have h1 : (63 * Real.exp 1) ^ 2 < (63 * 2.7182818286) ^ 2 := by gcongr
  have h2 : (1 + 2 * (1 / 30000 : ℝ)) ^ 63 ≤ 1.0043 := by norm_num
  calc (63 * Real.exp 1) ^ 2 * (1 + 2 * (1 / 30000 : ℝ)) ^ 63
      < (63 * 2.7182818286) ^ 2 * 1.0043 := mul_lt_mul h1 h2 (by positivity) (by positivity)
    _ ≤ 30000 := by norm_num

/-- **The number of levels that reaches accuracy `δ`** (the arithmetic of Theorem 15.5). At the
level `L = ⌈log₂ x⌉₊`, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`, a tower of `T` locations
whose rate obeys `q ↦ c q²` has bad part `(1 + q_L) ^ T - 1` at most `δ`. -/
theorem one_add_towerRate_pow_sub_one_le {c : ℝ} (hc : 0 < c) (T : ℕ) {q : ℝ} (hq : 0 < q)
    (hcq : c * q < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 + NonMarkovianLevel.towerRate c 1 q
      ⌈Real.logb 2 (max 1 (Real.log (Real.exp 1 * T / (c * δ)) /
        Real.log (1 / (c * q))))⌉₊) ^ T - 1 ≤ δ := by
  have hcq0 : 0 < c * q := mul_pos hc hq
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ L : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = ((2 ^ L : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  rw [show NonMarkovianLevel.towerRate c 1 q L = _ from towerRate_eq_iterate hc le_rfl L,
    iterate_sq_eq hc.ne']
  have hrate0 : 0 ≤ (c * q) ^ 2 ^ L / c := by positivity
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · rw [hT0, pow_zero, sub_self]
    exact hδ.le
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
  have he := Real.exp_pos 1
  have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
  have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤ ((2 ^ L : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
    have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
      rw [← Real.log_inv, one_div, inv_inv]
    rw [h1, h2, neg_div_neg_eq]
  have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
  have hp : (c * q) ^ 2 ^ L / c ≤ δ / (Real.exp 1 * T) := by
    rw [div_le_iff₀ hc]
    calc (c * q) ^ 2 ^ L ≤ c * δ / (Real.exp 1 * T) := hpow
      _ = δ / (Real.exp 1 * T) * c := by ring
  have hTp : (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ δ / Real.exp 1 := by
    calc (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ T * (δ / (Real.exp 1 * T)) :=
          mul_le_mul_of_nonneg_left hp hT0.le
      _ = δ / Real.exp 1 := by field_simp
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ 1 :=
    hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
  refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
  calc Real.exp 1 * (T * ((c * q) ^ 2 ^ L / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
        mul_le_mul_of_nonneg_left hTp he.le
    _ = δ := by field_simp

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition, and `cohConst` contains the
power `(1 + 2 q) ^ 63`, so checking a strict inequality on it can make Lean unfold `npowRec`
recursively. Keep `<` on `ℝ` opaque here. -/
attribute [local irreducible] Real.instLT

/-- The amplitude `1 / 30000` is below the coherent threshold of the 7-bit repetition code. -/
theorem lt_threshold_seven :
    (1 / 30000 : ℝ) < thresholdRate (cohConst (exRecBound 3) 2 (1 / 30000)) (2 - 1) := by
  have hc : 0 < cohConst (exRecBound 3) 2 (1 / 30000) :=
    cohConst_pos (by simp only [exRecBound]; omega) (by omega) (by norm_num)
  rw [show (2 - 1 : ℕ) = 1 from rfl, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  calc (1 / 30000 : ℝ) = (30000 : ℝ)⁻¹ := one_div _
    _ < _ := inv_strictAnti₀ hc cohConst_seven_lt

variable [Nontrivial H]

/-- **Theorem 15.5, unconditionally, for the 7-bit repetition code** (Gottesman, Theorem 15.5,
for coherent non-Markovian noise on bit circuits): let every location of the level-`L`
simulation of a bit circuit `C` (with `T` locations) be a contraction of computer and bath whose
deviation from the ideal location acts only on the support of the location and has norm at most
`1 / 30000` (the bath arbitrary, with memory and correlations). Then the final state outputs the
ideal outcome of `C` except with probability at most `(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`,
`p_L = (c / 30000) ^ (2 ^ L) / c`, `c = (63 e) ^ 2 (1 + 1 / 15000) ^ 63 < 30000`, which tends to
`0` doubly exponentially in `L`. -/
theorem wrongProb_seven_le (C : BitCircuit Out) (L : ℕ) [Fintype (tower 3 C L).K]
    (N : CoherentNoise (tower 3 C L) H (1 / 30000))
    (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H) (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower 3 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
      (((1 + (cohConst (exRecBound 3) 2 (1 / 30000) / 30000) ^ (2 ^ L) /
        cohConst (exRecBound 3) 2 (1 / 30000)) ^ Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  have hc : 0 < cohConst (exRecBound 3) 2 (1 / 30000) :=
    cohConst_pos (by simp only [exRecBound]; omega) (by omega) (by norm_num)
  have h := wrongProb_tower_le 3 C L le_rfl (by norm_num) (by norm_num) lt_threshold_seven.le N
    ψ₀ hψ₀
  rwa [towerRate_eq_iterate hc le_rfl, iterate_sq_eq hc.ne', ← div_eq_mul_one_div] at h

/-- **Approximate native gates inside the threshold theorem** (Gottesman, Section 15.1.1): if
every location of the level-`L` simulation is an approximate gate `V' l` within `δ` of the ideal
location followed by noise `N l` within `η` of the identity (both acting on the support of the
location and the bath), and `δ + η ≤ 1 / 30000`, the bound of `wrongProb_seven_le` holds: the
approximation error only uses up part of the coherent threshold. -/
theorem wrongProb_seven_le_of_approx (C : BitCircuit Out) (L : ℕ) [Fintype (tower 3 C L).K]
    {δ η : ℝ} (hδη : δ + η ≤ 1 / 30000) (G V' Nz : (tower 3 C L).L → Op (St (tower 3 C L).Q
      (tower 3 C L).K) H)
    (hG : ∀ x ∈ (tower 3 C L).prog, SuppBy (idealRel x.2) (G x.1))
    (hV' : ∀ x ∈ (tower 3 C L).prog, SuppBy (faultRel x.2) (V' x.1 - G x.1))
    (hNz : ∀ x ∈ (tower 3 C L).prog, SuppBy (faultRel x.2) (Nz x.1 - 1))
    (hV'n : ∀ l, ‖V' l‖ ≤ 1) (hNzn : ∀ l, ‖Nz l‖ ≤ 1) (hδ : ∀ l, ‖V' l - G l‖ ≤ δ)
    (hη : ∀ l, ‖Nz l - 1‖ ≤ η) (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H)
    (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower 3 C L) (C.outcome fun _ => none)
        ((CoherentNoise.ofApprox G V' Nz hG hV' hNz hV'n hNzn hδ hη).evolution ψ₀) ≤
      (((1 + (cohConst (exRecBound 3) 2 (1 / 30000) / 30000) ^ (2 ^ L) /
        cohConst (exRecBound 3) 2 (1 / 30000)) ^ Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 :=
  wrongProb_seven_le C L ((CoherentNoise.ofApprox G V' Nz hG hV' hNz hV'n hNzn hδ hη).mono hδη)
    ψ₀ hψ₀

/-- **The 7-bit repetition code tolerates coherent non-Markovian noise of amplitude
`1 / 30000`** (Theorem 15.5, unconditionally): for every `ε > 0`, from some level on, every
simulation of `C` outputs a wrong answer with probability at most `ε ^ 2 ‖ψ₀‖ ^ 2`. -/
theorem exists_level_wrongProb_seven (C : BitCircuit Out) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 3 C L).K] (N : CoherentNoise (tower 3 C L) H (1 / 30000))
      (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 3 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 :=
  exists_level_wrongProb_le 3 C le_rfl (by norm_num) (by norm_num) lt_threshold_seven hε

end CoherentTower

/-! ### The overhead of Theorem 15.5 -/

namespace CoherentTower

open BitTower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Nontrivial H]

theorem cohConst_mono {A r : ℕ} {q q' : ℝ} (hq : 0 ≤ q) (h : q ≤ q') :
    cohConst A r q ≤ cohConst A r q' := by
  unfold cohConst
  have : (1 + 2 * q) ^ A ≤ (1 + 2 * q') ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
  gcongr

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition, and `cohConst` contains the
power `(1 + 2 q) ^ 63`, so checking a strict inequality on it can make Lean unfold `npowRec`
recursively. Keep `<` on `ℝ` opaque here. -/
attribute [local irreducible] Real.instLT

/-- **Theorem 15.5 with its overhead, for the 7-bit repetition code** (Gottesman, Theorem 15.5:
"the overhead for the fault-tolerant simulation is polylogarithmic in `T / ε`"). For every
coherent non-Markovian noise amplitude `0 < q ≤ 1 / 30000` and every accuracy `0 < δ ≤ 1` there
is a level `L` such that every simulation of the bit circuit `C` (with `T` locations) at level
`L` outputs a wrong answer with probability at most `(δ ‖ψ₀‖) ^ 2`, and the level-`L` circuit has
at most `35 x ^ (log₂ 35) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = cohConst 63 2 q < 30000`: polylogarithmic in `T / δ`. -/
theorem exists_level_polylog_seven (C : BitCircuit Out) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1 / 30000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ [Fintype (tower 3 C L).K] (N : CoherentNoise (tower 3 C L) H q)
        (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
          wrongProb (tower 3 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
            (δ * ‖ψ₀‖) ^ 2) ∧
      (Fintype.card (tower 3 C L).L : ℝ) ≤ 35 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L /
          (cohConst (exRecBound 3) 2 q * δ)) /
          Real.log (1 / (cohConst (exRecBound 3) 2 q * q))) ^ Real.logb 2 35 *
        Fintype.card C.L := by
  set c := cohConst (exRecBound 3) 2 q with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := cohConst_pos (by simp only [exRecBound]; omega) (by omega) hq.le
  have hc30 : c < 30000 := (cohConst_mono hq.le hq1).trans_lt cohConst_seven_lt
  have hcq : c * q < 1 := by
    calc c * q < 30000 * q := mul_lt_mul_of_pos_right hc30 hq
      _ ≤ 30000 * (1 / 30000) := by gcongr
      _ = 1 := by norm_num
  have hth : q ≤ thresholdRate c (2 - 1) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
    calc q = c⁻¹ * (c * q) := by field_simp
      _ ≤ c⁻¹ * 1 := by gcongr
      _ = c⁻¹ := mul_one _
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  set L := ⌈Real.logb 2 x⌉₊ with hL
  refine ⟨L, fun N ψ₀ hψ₀ => ?_, ?_⟩
  · refine (wrongProb_tower_le 3 C L le_rfl (by norm_num) hq.le hth N ψ₀ hψ₀).trans ?_
    have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate c (2 - 1) q L) ^ T - 1 :=
      sub_nonneg.2 (one_le_pow₀ (by
        linarith [NonMarkovianLevel.towerRate_nonneg (t := 2 - 1) hc hq.le L]))
    gcongr
    exact one_add_towerRate_pow_sub_one_le hc T hq hcq hδ hδ1
  · have h1 : (Fintype.card (tower 3 C L).L : ℝ) ≤ ((5 * (2 * 3 + 1)) ^ L : ℕ) * T := by
      exact_mod_cast card_tower_le 3 C L
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 35) hx1
    push_cast
    exact h2

end CoherentTower
