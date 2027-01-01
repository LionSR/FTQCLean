/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirling.PairTwirl
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PauliChannelMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.SparseMemory

/-!
# The local memory with uniform long-range interactions and random frames

In every round the data qubits interact by `∑ J (a, b) Z_a Z_b` with `|J (a, b)| + |J (b, a)|` at
most `lam (1 + d (a, b))^(-α)`. The signs are arbitrary, for example all equal. The interaction acts
between a fresh, known, uniformly random string of bit flips and the same string (a random Pauli
frame). By `twirl_pairUnitary` this is a Pauli channel, with correlated `Z` errors.

* `sum_waiting_superset_le`, `sum_frameLaw_superset_le`: the errors contain a given sparse set with
  a probability that is exponentially small in its size, by `sum_errorProb_superset_le`.
* `random_frame_memory`: **with fresh random frames in every round, the translation-invariant local
  memory for the toric code works for every `α > 1`** and small `lam`, uniformly in `L`.

## Comparison

D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, need `α > D`, `D = 2` the dimension,
for general Hamiltonians, also with an environment, without random frames. `power_law_no_memory`
shows that this is necessary for couplings chosen by an adversary, which use the ancillas. The
random frames turn amplitudes into probabilities, so the squares of the couplings must be summable.
In contrast to `random_sign_power_law_memory` the couplings are not random, and pairs with the same
ends interfere. For `α ≤ 2` the proof does not give local stochastic noise, only a bound for sparse
sets. We found no earlier theorem of this kind; the search was limited.

## Limits

* The frames are an assumption: active, fresh in every round, known, and applied without faults that
  depend on them.
* Only `Z_a Z_b` terms between data qubits, in one waiting period of each round, without an
  environment. Couplings to the ancillas are not covered. They give fields that are the same in
  every round.
* The theorem is for the distribution `frameLaw J R` of Pauli errors. That the circuit with the
  Hamiltonian gives this distribution is `frameState_eq` in
  `FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.RandomFrameCircuit`; the theorem for the
  Hamiltonian is `random_frame_hamiltonian_memory`.
* The condition `128^(q (α - 1)) ≥ 4` is stronger than necessary. The allowed `lam` is very small.
  That the memory fails for `α < 1` is not proved.
-/

open Finset Matrix PairPhases

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot)

variable {L T : ℕ} [NeZero L]

/-! ### The noise -/

/-- The locations of the `Z` errors: the data qubits that wait at the end of the round. -/
def waiting (E : Fin T → Finset (Toric.Edge L)) : Finset (Fin T × Slot L) :=
  univ.filter fun l => ∃ e ∈ E l.1, l.2 = .finalIdle e

/-- The labels of the `Z` errors. -/
def phaseLabels (E : Fin T → Finset (Toric.Edge L)) (l : Fin T × Slot L) : Label :=
  if l ∈ waiting E then (0, fun _ => 1) else 0

/-- **The distribution of the errors.** The labels of the noise `R` of the circuit are combined with
independent `Z` errors of every round, with the probabilities `errorProb J`. -/
noncomputable def frameLaw (J : Toric.Edge L × Toric.Edge L → ℝ)
    (R : (Fin T × Slot L → Label) → ℝ) (ω : Fin T × Slot L → Label) : ℝ :=
  ∑ ω', ∑ E : Fin T → Finset (Toric.Edge L),
    if ω' + phaseLabels E = ω then R ω' * ∏ t, errorProb J (E t) else 0

/-- The rate of the noise that belongs to the interaction. -/
noncomputable def pairRate (α lam : ℝ) : ℝ :=
  (1 + 2 ^ α) * (lam + 512 * 2 ^ α * shellSum (α + 1) * lam ^ 2)

omit [NeZero L] in
theorem sum_prod_errorProb (J : Toric.Edge L × Toric.Edge L → ℝ) :
    ∑ E : Fin T → Finset (Toric.Edge L), ∏ t, errorProb J (E t) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun t _ => sum_errorProb J

omit [NeZero L] in
theorem frameLaw_nonneg (J : Toric.Edge L × Toric.Edge L → ℝ)
    {R : (Fin T × Slot L → Label) → ℝ} (hR : ∀ ω, 0 ≤ R ω) (ω : Fin T × Slot L → Label) :
    0 ≤ frameLaw J R ω :=
  sum_nonneg fun ω' _ => sum_nonneg fun E _ => by
    split_ifs
    exacts [mul_nonneg (hR ω') (prod_nonneg fun t _ => errorProb_nonneg J _), le_rfl]

omit [NeZero L] in
/-- The mean of a function of the labels. -/
theorem sum_frameLaw_mul (J : Toric.Edge L × Toric.Edge L → ℝ) (R : (Fin T × Slot L → Label) → ℝ)
    (F : (Fin T × Slot L → Label) → ℝ) :
    ∑ ω, frameLaw J R ω * F ω = ∑ ω', ∑ E : Fin T → Finset (Toric.Edge L),
      R ω' * (∏ t, errorProb J (E t)) * F (ω' + phaseLabels E) := by
  simp only [frameLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_eq_single_of_mem (ω' + phaseLabels E) (mem_univ _) fun ω _ hω => by
    rw [ite_eq_right hω.symm, zero_mul], ite_eq_left rfl]

/-! ### The errors on sparse sets -/

/-- The data qubits of the round `t` in a set of locations. -/
def roundPart (S : Finset (Fin T × Slot L)) (t : Fin T) : Finset (Toric.Edge L) :=
  univ.filter fun e => (t, .finalIdle e) ∈ S

omit [NeZero L] in
theorem finalIdle_injective : Function.Injective (Slot.finalIdle : Toric.Edge L → Slot L) :=
  fun _ _ h => Slot.finalIdle.inj h

/-- The row sums of the couplings on the qubits of one round of a sparse set. -/
theorem roundPart_bounds {J : Toric.Edge L × Toric.Edge L → ℝ} {α lam : ℝ} (hα : 1 < α)
    (hlam : 0 ≤ lam) (hJ : ∀ a b, strength J a b ≤
      lam * (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α))
    {q i : ℕ} (hq : 4 ≤ (128 : ℝ) ^ ((q : ℝ) * (α - 1))) {S S' : Finset (Fin T × Slot L)}
    (hS : IsSpread q i S) (hS' : S' ⊆ S) (t : Fin T) :
    (∀ a ∈ roundPart S' t, ∑ b ∈ roundPart S' t, strength J a b ≤ pairRate α lam) ∧
      ∀ a ∈ roundPart S' t, 2 * ∑ a' ∈ roundPart S' t, ∑ b, strength J a b * strength J a' b ≤
        pairRate α lam := by
  have h0 : ∀ a b, 0 ≤ strength J a b := fun a b => by unfold strength; split_ifs <;> positivity
  have hsh : 0 ≤ shellSum (α + 1) := tsum_nonneg fun r => by positivity
  -- the sum over the qubits of the round is a sum over the sparse set
  have hrow : ∀ a ∈ roundPart S' t, ∑ b ∈ roundPart S' t,
      (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-(α - 1)) ≤ 1 + 2 ^ α := by
    intro a ha
    have ha' : (t, Slot.finalIdle a) ∈ S := hS' (mem_filter.1 ha).2
    have h1 := hS.sum_powerLaw_le ha' (β := α - 1) (by linarith) hq
    have h2 : (2 : ℝ) * 2 ^ (α - 1) = 2 ^ α := by rw [Real.rpow_sub_one (by norm_num)]; ring
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [← sum_image (s := roundPart S' t) (g := fun b => ((t, Slot.finalIdle b) : Fin T × Slot L))
      (f := fun l => (1 + (siteDist (.finalIdle a) l.2 : ℝ)) ^ (-(α - 1)))
      fun b _ b' _ h => finalIdle_injective (Prod.ext_iff.1 h).2]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => by positivity
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hl
    exact mem_filter.2 ⟨hS' (mem_filter.1 hb).2, rfl⟩
  constructor <;> intro a ha
  · calc _ ≤ ∑ b ∈ roundPart S' t, lam *
          (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-(α - 1)) := by
          refine sum_le_sum fun b _ => (hJ a b).trans (mul_le_mul_of_nonneg_left ?_ hlam)
          have h3 : (0 : ℝ) ≤ siteDist (.finalIdle a) (.finalIdle b : Slot L) := Nat.cast_nonneg _
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ lam * (1 + 2 ^ α) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow a ha) hlam
      _ ≤ _ := by
          unfold pairRate
          have : 0 ≤ (1 + (2 : ℝ) ^ α) * (512 * 2 ^ α * shellSum (α + 1) * lam ^ 2) := by
            positivity
          linarith
  · have hsq : ∀ a', ∑ b, strength J a b * strength J a' b ≤
        lam ^ 2 * (256 * shellSum (α + 1) * 2 ^ α) *
          (1 + (siteDist (.finalIdle a) (.finalIdle a' : Slot L) : ℝ)) ^ (-(α - 1)) := by
      intro a'
      calc _ ≤ ∑ b, lam ^ 2 *
            ((1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α) *
              (1 + (siteDist (.finalIdle a') (.finalIdle b : Slot L) : ℝ)) ^ (-α)) := by
            refine sum_le_sum fun b _ => ?_
            refine (mul_le_mul (hJ a b) (hJ a' b) (h0 _ _) (by positivity)).trans (le_of_eq ?_)
            ring
        _ ≤ lam ^ 2 * ∑ c : Slot L, (1 + (siteDist (.finalIdle a) c : ℝ)) ^ (-α) *
              (1 + (siteDist (.finalIdle a') c : ℝ)) ^ (-α) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← sum_image (s := univ) (g := (Slot.finalIdle : Toric.Edge L → Slot L))
              (f := fun c => (1 + (siteDist (.finalIdle a) c : ℝ)) ^ (-α) *
                (1 + (siteDist (.finalIdle a') c : ℝ)) ^ (-α))
              fun b _ b' _ h => finalIdle_injective h]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (sum_powerLaw_mul_le hα _ _) (by positivity)
    calc _ ≤ 2 * ∑ a' ∈ roundPart S' t, lam ^ 2 * (256 * shellSum (α + 1) * 2 ^ α) *
          (1 + (siteDist (.finalIdle a) (.finalIdle a' : Slot L) : ℝ)) ^ (-(α - 1)) := by
          gcongr with a' _; exact hsq a'
      _ ≤ 2 * (lam ^ 2 * (256 * shellSum (α + 1) * 2 ^ α) * (1 + 2 ^ α)) := by
          rw [← mul_sum]
          gcongr
          exact hrow a ha
      _ ≤ _ := by
          unfold pairRate
          have : 0 ≤ (1 + (2 : ℝ) ^ α) * lam := by positivity
          linarith

/-- **The `Z` errors contain a part of a sparse set** with a probability that is exponentially small
in its size. -/
theorem sum_waiting_superset_le {J : Toric.Edge L × Toric.Edge L → ℝ} {α lam : ℝ} (hα : 1 < α)
    (hlam : 0 < lam) (hJ : ∀ a b, strength J a b ≤
      lam * (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α))
    (hrate : pairRate α lam ≤ 1)
    {q i : ℕ} (hq : 4 ≤ (128 : ℝ) ^ ((q : ℝ) * (α - 1))) {S S' : Finset (Fin T × Slot L)}
    (hS : IsSpread q i S) (hS' : S' ⊆ S) :
    ∑ E : Fin T → Finset (Toric.Edge L) with S' ⊆ waiting E, ∏ t, errorProb J (E t) ≤
      (Real.exp 1 * pairRate α lam) ^ #S' := by
  have hsh : 0 ≤ shellSum (α + 1) := tsum_nonneg fun r => by positivity
  have hR0 : 0 < pairRate α lam := by unfold pairRate; positivity
  by_cases hall : ∀ l ∈ S', ∃ e, l.2 = .finalIdle e
  · have hcard : #S' = ∑ t, #(roundPart S' t) := by
      rw [← card_sigma]
      refine (card_bij (fun (x : (_ : Fin T) × Toric.Edge L) _ => (x.1, Slot.finalIdle x.2))
        (fun x hx => ?_) (fun x _ y _ h => ?_) fun l hl => ?_).symm
      · have h1 : x.2 ∈ roundPart S' x.1 := (mem_sigma.1 hx).2
        exact (mem_filter.1 h1).2
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Sigma.ext h1 (heq_of_eq (finalIdle_injective h2))
      · obtain ⟨e, he⟩ := hall l hl
        exact ⟨⟨l.1, e⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, he ▸ hl⟩⟩,
          Prod.ext rfl he.symm⟩
    calc _ ≤ ∑ E : Fin T → Finset (Toric.Edge L) with ∀ t, roundPart S' t ⊆ E t,
          ∏ t, errorProb J (E t) := by
          refine sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) fun E _ _ =>
            prod_nonneg fun t _ => errorProb_nonneg J _
          refine mem_filter.2 ⟨mem_univ _, fun t e he => ?_⟩
          obtain ⟨e', he', h⟩ := (mem_filter.1 ((mem_filter.1 hE).2 (mem_filter.1 he).2)).2
          rwa [finalIdle_injective h]
      _ = ∏ t, ∑ E with roundPart S' t ⊆ E, errorProb J E := by
          rw [prod_univ_sum]
          refine sum_congr ?_ fun _ _ => rfl
          ext E; simp [Fintype.mem_piFinset]
      _ ≤ ∏ t, (Real.exp 1 * pairRate α lam) ^ #(roundPart S' t) := by
          refine prod_le_prod₀ (fun t _ => sum_nonneg fun E _ => errorProb_nonneg J E) fun t _ => ?_
          obtain ⟨h1, h2⟩ := roundPart_bounds hα hlam.le hJ hq hS hS' t
          exact sum_errorProb_superset_le J _ hR0 hrate h1 h2
      _ = _ := by rw [prod_pow_eq_pow_sum, hcard]
  · rw [sum_eq_zero]
    · positivity
    · intro E hE
      refine absurd (fun l hl => ?_) hall
      obtain ⟨e, -, h⟩ := (mem_filter.1 ((mem_filter.1 hE).2 hl)).2
      exact ⟨e, h⟩

open Classical in
/-- **All errors contain a sparse set** with a probability that is exponentially small in its
size. -/
theorem sum_frameLaw_superset_le {J : Toric.Edge L × Toric.Edge L → ℝ} {α lam : ℝ} (hα : 1 < α)
    (hlam : 0 < lam) (hJ : ∀ a b, strength J a b ≤
      lam * (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α))
    (hrate : pairRate α lam ≤ 1) {q i : ℕ} (hq : 4 ≤ (128 : ℝ) ^ ((q : ℝ) * (α - 1)))
    {R : (Fin T × Slot L → Label) → ℝ} (hR : ∀ ω, 0 ≤ R ω) {p : ℝ}
    (hRp : ∀ S, ∑ ω with S ⊆ faulty ω, R ω ≤ p ^ #S) {S : Finset (Fin T × Slot L)}
    (hS : IsSpread q i S) :
    ∑ ω with S ⊆ faulty ω, frameLaw J R ω ≤ (Real.exp 1 * pairRate α lam + p) ^ #S := by
  have hP : ∀ E : Fin T → Finset (Toric.Edge L), 0 ≤ ∏ t, errorProb J (E t) := fun E =>
    prod_nonneg fun t _ => errorProb_nonneg J _
  let I : Prop → ℝ := fun P => if P then 1 else 0
  have hI : ∀ P, 0 ≤ I P := fun P => by simp only [I]; split_ifs <;> norm_num
  -- a faulty location has an error of the interaction or of the other noise
  have hsplit : ∀ (ω' : Fin T × Slot L → Label) E, I (S ⊆ faulty (ω' + phaseLabels E)) ≤
      ∑ S' ∈ S.powerset, I (S' ⊆ waiting E) * I (S \ S' ⊆ faulty ω') := by
    intro ω' E
    by_cases h : S ⊆ faulty (ω' + phaseLabels E)
    · have h1 : S \ (S.filter (· ∈ waiting E)) ⊆ faulty ω' := fun l hl => by
        obtain ⟨hl1, hl2⟩ := mem_sdiff.1 hl
        have h2 : l ∉ waiting E := fun h3 => hl2 (mem_filter.2 ⟨hl1, h3⟩)
        have h3 := (mem_filter.1 (h hl1)).2
        rw [Pi.add_apply, phaseLabels, ite_eq_right h2, add_zero] at h3
        exact mem_filter.2 ⟨mem_univ _, h3⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun S' => I (S' ⊆ waiting E) *
        I (S \ S' ⊆ faulty ω')) (fun S' _ => mul_nonneg (hI _) (hI _))
          (mem_powerset.2 (filter_subset (· ∈ waiting E) S)))
      have h2 : S.filter (· ∈ waiting E) ⊆ waiting E := fun l hl => (mem_filter.1 hl).2
      simp only [I, h, h1, h2, ite_true, mul_one]
    · simp only [I, h, ite_false]
      exact sum_nonneg fun S' _ => mul_nonneg (hI _) (hI _)
  calc _ = ∑ ω, frameLaw J R ω * I (S ⊆ faulty ω) := by
        rw [sum_filter]
        exact sum_congr rfl fun ω _ => by simp only [I]; split_ifs <;> simp
    _ ≤ ∑ ω', ∑ E : Fin T → Finset (Toric.Edge L), R ω' * (∏ t, errorProb J (E t)) *
          ∑ S' ∈ S.powerset, I (S' ⊆ waiting E) * I (S \ S' ⊆ faulty ω') := by
        rw [sum_frameLaw_mul]
        exact sum_le_sum fun ω' _ => sum_le_sum fun E _ =>
          mul_le_mul_of_nonneg_left (hsplit ω' E) (mul_nonneg (hR ω') (hP E))
    _ = ∑ S' ∈ S.powerset, (∑ E : Fin T → Finset (Toric.Edge L) with S' ⊆ waiting E,
          ∏ t, errorProb J (E t)) * ∑ ω' with S \ S' ⊆ faulty ω', R ω' := by
        conv_lhs => simp only [mul_sum]
        rw [sum_congr rfl fun ω' _ => sum_comm, sum_comm]
        refine sum_congr rfl fun S' _ => ?_
        rw [sum_filter, sum_filter, sum_mul_sum, sum_comm]
        refine sum_congr rfl fun E _ => sum_congr rfl fun ω' _ => ?_
        simp only [I]
        split_ifs <;> ring
    _ ≤ ∑ S' ∈ S.powerset, (Real.exp 1 * pairRate α lam) ^ #S' * p ^ (#S - #S') := by
        refine sum_le_sum fun S' hS' => ?_
        have hS'' := mem_powerset.1 hS'
        rw [← card_sdiff_of_subset hS'']
        have h1 := sum_waiting_superset_le hα hlam hJ hrate hq hS hS''
        exact mul_le_mul h1 (hRp _) (sum_nonneg fun ω' _ => hR ω')
          ((sum_nonneg fun E _ => hP E).trans h1)
    _ = _ := sum_pow_mul_eq_add_pow _ _ _

/-! ### The memory -/

/-- **A translation-invariant local memory with uniform long-range `ZZ` interactions and random
frames.** For every `L ≥ 5000` there is one machine without positions and without a clock, with at
most `2 (log₂ L)²` bits for every site and latency at most `L`, such that the following holds. In
every round the data qubits have independent `Z` errors `E` with the probabilities `errorProb J E`.
By `twirl_pairUnitary` this is the noise of the evolution `exp (-i ∑ J (a, b) Z_a Z_b)` between
fresh random bit flips and the same bit flips. The couplings have **any signs, for example all the
same**, and the strengths are at most `lam (1 + d)^(-α)`. The other noise `R` of the circuit is a
Pauli noise that is local stochastic with the rate `p`. For every `α > 1` let `q` be large enough
for `128^(q (α - 1)) ≥ 4`. If `2^(54 + 21 q) (e pairRate α lam + p) ≤ exp(-A)`, the decoded state
has trace distance at most `(T+1) L² exp(-A (L/5000)^(1/(7 q)) / 2)` to the encoded pure state `ψ`.
The condition does not depend on `L` and `T`. -/
theorem random_frame_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T q : ℕ) (α lam p A : ℝ), 0 < q → 1 < α → 0 < lam → 0 ≤ p → 0 ≤ A →
        4 ≤ (128 : ℝ) ^ ((q : ℝ) * (α - 1)) → pairRate α lam ≤ 1 →
        2 ^ (54 + 21 * q) * (Real.exp 1 * pairRate α lam + p) ≤ Real.exp (-A) →
        ∀ J : Toric.Edge L × Toric.Edge L → ℝ, (∀ a b, strength J a b ≤
          lam * (1 + (siteDist (.finalIdle a) (.finalIdle b : Slot L) : ℝ)) ^ (-α)) →
        ∀ R : (Fin T × Slot L → Label) → ℝ, (∀ ω, 0 ≤ R ω) → ∑ ω, R ω = 1 →
          (∀ S, ∑ ω with S ⊆ faulty ω, R ω ≤ p ^ #S) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (decodedState M ℓ (frameLaw J R) ψ) ≤
            (T + 1) * (L : ℝ) ^ 2 *
              Real.exp (-(A * ((L : ℝ) / 5000) ^ ((1 : ℝ) / (7 * q)) / 2)) := by
  classical
  set m := Nat.log 128 (L / 5000) with hm
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ (by omega)
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun T q α lam p A hq hα hlam hp hA hq' hrate hsmall J hJ R hR hR1 hRp ψ hψ hψ1 => ?_⟩
  set i := (m + 1) / q with hi
  have hsh : 0 ≤ shellSum (α + 1) := tsum_nonneg fun r => by positivity
  have hrate0 : 0 < pairRate α lam := by unfold pairRate; positivity
  have hP := frameLaw_nonneg (T := T) J hR
  have hP1 : ∑ ω, frameLaw J R ω = 1 := by
    have h4 := sum_frameLaw_mul J R fun _ => 1
    simp only [mul_one, ← mul_sum, sum_prod_errorProb, hR1] at h4
    exact h4
  refine (traceDistance_decodedState_le _ _ _ hP hP1 hψ hψ1).trans ?_
  have hfail := sum_physicalFails_le_of_spread (T := T) (le_trans (by norm_num) hL) h2 hq
    (i := i) (Nat.mul_div_le (m + 1) q)
    (w := fun Φ => ∑ ω with faulty ω = Φ, frameLaw J R ω)
    (fun Φ => sum_nonneg fun ω _ => hP ω) (p := Real.exp 1 * pairRate α lam + p) (by positivity)
    fun S hS => by
      refine le_trans (le_of_eq ?_) (sum_frameLaw_superset_le hα hlam hJ hrate hq' hR hRp hS)
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => S ⊆ faulty ω)
        (t := univ.filter (S ⊆ ·)) (g := faulty) fun ω hω => by simpa using hω]
      refine sum_congr rfl fun Φ hΦ => sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
      exact ⟨fun h => ⟨h ▸ hΦ, h⟩, fun h => h.2⟩
  refine le_trans (le_of_eq (sum_congr (by congr) fun Φ _ => sum_congr (by congr) fun _ _ => rfl))
    (hfail.trans ?_)
  -- the number of levels
  have hexp : ((L : ℝ) / 5000) ^ ((1 : ℝ) / (7 * q)) ≤ 2 * 2 ^ i := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h4 : (L : ℝ) / 5000 ≤ (2 : ℝ) ^ (7 * ((m : ℝ) + 1)) := by
      rw [div_le_iff₀ (by norm_num), Real.rpow_mul (by norm_num),
        show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have : (L : ℝ) < 5000 * 128 ^ (m + 1) := by exact_mod_cast h3
      norm_num at this ⊢
      linarith
    have h5 : (m : ℝ) + 1 ≤ q * (i + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ (m + 1) hq).le
    calc _ ≤ ((2 : ℝ) ^ (7 * ((m : ℝ) + 1))) ^ ((1 : ℝ) / (7 * q)) :=
          Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = (2 : ℝ) ^ (((m : ℝ) + 1) / q) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
      _ ≤ (2 : ℝ) ^ ((i : ℝ) + 1) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [div_le_iff₀ hq0]; linarith
      _ = _ := by rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast]; ring
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ Real.exp (-A) ^ 2 ^ i := pow_le_pow_left₀ (by positivity) hsmall _
    _ = Real.exp (-(A * 2 ^ i)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := mul_le_mul_of_nonneg_left hexp hA
        linarith

end LocalDecoder.Sweep.Circuit
