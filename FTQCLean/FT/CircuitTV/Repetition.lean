/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericFamily
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The circuit-level repetition-code memory

The repetition code on `n + 1` qubits in a line, with the `n` checks `Z_i Z_{i+1}` each measured
by one ancilla in two slots and no `X`-checks. It protects the logical `Z_0` against bit flips: a
bit flip pattern commuting with every check is constant, so one with odd overlap with `Z_0` flips
every qubit, and the code distance is `n + 1`. With two slots per check, a hook taken modulo the
check flips at most one final readout, so the circuit distance is the code distance.

The generic theorems give the decoded error of the `T`-round memory under circuit-level
depolarizing noise: `Θ((T + 1) p^⌈d/2⌉)` for odd `d = n + 1`.

## Main results

* `TVRepetition.hD`: the code distance is `n + 1`.
* `TVRepetition.card_mech_le`: the circuit has at most `40 (T + 1) (n + 1)` fault mechanisms.
* `TVRepetition.repetition_theta`: the decoded error is `Θ((T + 1) p^⌈d/2⌉)`.
* `TVRepetition.repetition_family`: with polynomially many rounds, the decoded error tends to zero
  along the family below the threshold.
* `TVRepetition.threshold_ge`: the threshold `(2 e Δ)⁻²` with `Δ = 4018` exceeds `10⁻⁹`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction Filter Topology

namespace TVRepetition

/-- The repetition code on `n + 1` qubits: check `b` is `Z_b Z_{b+1}`, read in two slots. -/
def repSched (n : ℕ) : Sched (Fin (n + 1)) where
  nX := 0
  nZ := n
  W := 2
  sX := fun a _ => a.elim0
  sZ := fun b k => some ⟨b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩

variable {n : ℕ}

/-- The logical `Z_0`. -/
def zL (n : ℕ) : Fin (n + 1) → F2 := Pi.single 0 1

theorem hZ_dotProduct (b : Fin n) (x : Fin (n + 1) → F2) :
    (repSched n).hZ b ⬝ᵥ x = x b.castSucc + x b.succ := by
  simp only [dotProduct, Sched.hZ, repSched, Option.some.injEq, Finset.sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fin.sum_univ_two _

/-- **The code distance is `n + 1`.** -/
theorem hD : ∀ x : Fin (n + 1) → F2, (∀ b, (repSched n).hZ b ⬝ᵥ x = 0) → zL n ⬝ᵥ x ≠ 0 →
    n + 1 ≤ hammingNorm x := by
  intro x hx h0
  rw [zL, single_dotProduct, one_mul] at h0
  have hstep : ∀ b : Fin n, x b.succ = x b.castSucc := by
    intro b
    have h := hx b
    rw [hZ_dotProduct] at h
    calc x b.succ = x b.succ + (x b.castSucc + x b.succ) := by rw [h, add_zero]
      _ = x b.castSucc := by rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hall : ∀ i : ℕ, ∀ hi : i < n + 1, x ⟨i, hi⟩ = x 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        calc x ⟨i + 1, hi⟩ = x (Fin.succ ⟨i, by omega⟩) := rfl
          _ = x (Fin.castSucc ⟨i, by omega⟩) := hstep _
          _ = x ⟨i, by omega⟩ := rfl
          _ = x 0 := ih _
  have hfilter : (univ.filter fun q : Fin (n + 1) => x q ≠ 0) = univ :=
    filter_true_of_mem fun q _ => by rw [hall q.val q.isLt]; exact h0
  change n + 1 ≤ (univ.filter fun q : Fin (n + 1) => x q ≠ 0).card
  rw [hfilter, card_univ, Fintype.card_fin]

theorem horth : ∀ a b, (repSched n).hX a ⬝ᵥ (repSched n).hZ b = 0 := fun a => a.elim0

theorem hzL : ∀ a, (repSched n).hX a ⬝ᵥ zL n = 0 := fun a => a.elim0

theorem card_sX (q : Fin (n + 1)) : (Finset.univ.filter fun p : Fin (repSched n).nX ×
    Fin (repSched n).W => (repSched n).sX p.1 p.2 = some q).card ≤ 0 :=
  Nat.le_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun p _ => p.1.elim0))

theorem card_sZ (q : Fin (n + 1)) : (Finset.univ.filter fun p : Fin (repSched n).nZ ×
    Fin (repSched n).W => (repSched n).sZ p.1 p.2 = some q).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun p => p.2) (fun _ _ => mem_coe.2 (mem_univ _))
    ?_).trans (card_univ.trans (Fintype.card_fin _)).le
  intro p1 h1 p2 h2 he
  have e1 : p1.1.val + p1.2.val = q.val :=
    congrArg Fin.val (Option.some.inj (mem_filter.1 (mem_coe.1 h1)).2)
  have e2 : p2.1.val + p2.2.val = q.val :=
    congrArg Fin.val (Option.some.inj (mem_filter.1 (mem_coe.1 h2)).2)
  have he' : p1.2.val = p2.2.val := congrArg Fin.val he
  exact Prod.ext (Fin.ext (by omega)) he

theorem hXZ (b : Fin n) : (repSched n).hZ b ⬝ᵥ F2.indicator (univ : Finset (Fin (n + 1))) = 0 := by
  rw [hZ_dotProduct]
  simp only [F2.indicator_apply, mem_univ, ite_true]
  exact CharTwo.add_self_eq_zero 1

theorem hXo : zL n ⬝ᵥ F2.indicator (univ : Finset (Fin (n + 1))) ≠ 0 := by
  rw [zL, single_dotProduct, one_mul]
  simp

/-- The circuit has at most `40 (T + 1) (n + 1)` fault mechanisms. -/
theorem card_mech_le (T : ℕ) :
    (Fintype.card (Mech (Fin (n + 1)) (repSched n).nX (repSched n).nZ (repSched n).W T) : ℝ) ≤
      40 * ((T : ℝ) + 1) * ((n : ℝ) + 1) := by
  have hn : Fintype.card (Mech (Fin (n + 1)) (repSched n).nX (repSched n).nZ (repSched n).W T) ≤
      40 * (T + 1) * (n + 1) := by
    rw [card_mech, Fintype.card_fin]
    change (T + 1) * (3 * (n + 1) + 16 * 2 * 0 + 16 * 2 * n + 3 * 0 + 4 * n) + (n + 1) ≤ _
    nlinarith
  exact_mod_cast hn

/-- **The decoded error of the repetition-code memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the
`(T + 1)`-round memory of the repetition code on `d = n + 1` qubits, measured by a fixed two-slot
schedule, under location-wise depolarizing noise of strength `p` below threshold, there is one
reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer to the Born law
than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`,
while minimum-weight decoding is within
`40 (T + 1) d / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. For odd `d` take
`k = ⌈d/2⌉`: both are linear in the number of rounds and of order `p^⌈d/2⌉`. -/
theorem repetition_theta (n T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 2 0 2 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin n → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched (repSched n) T) ∅
          fun _ : Unit => obsRow (zL n)),
        ∀ {k : ℕ}, n + 1 ≤ 2 * k → k ≤ n + 1 →
        ((T + 1 : ℕ) : ℝ) * (((n + 1).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) *
              (((n + 1).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          statDist (mixedDecodedOutLaw (circT (TSched.ofSched (repSched n) T))
              (detectorsTM (TSched.ofSched (repSched n) T) ∅ fun _ : Unit => obsRow (zL n))
              (faultModelT (TSched.ofSched (repSched n) T)) dec d₀
              (vecMulVec (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
                  (zSpan_le_dual_bot (repSched n)))
                (star (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
                  (zSpan_le_dual_bot (repSched n)))))
              (depolWeight (repSched n) T p))
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := repSched n) (T := T) (zL n))
              (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
                (zSpan_le_dual_bot (repSched n)))))) ∧
      statDist (mixedDecodedOutLaw (circT (TSched.ofSched (repSched n) T))
          (detectorsTM (TSched.ofSched (repSched n) T) ∅ fun _ : Unit => obsRow (zL n))
          (faultModelT (TSched.ofSched (repSched n) T))
          (memDemTM (TSched.ofSched (repSched n) T) ∅
            fun _ : Unit => obsRow (zL n)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
              (zSpan_le_dual_bot (repSched n)))
            (star (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
              (zSpan_le_dual_bot (repSched n)))))
          (depolWeight (repSched n) T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := repSched n) (T := T) (zL n))
          (zeroInput (S := repSched n) (T := T) (zSpan (repSched n))
            (zSpan_le_dual_bot (repSched n))))) ≤
        40 * ((T : ℝ) + 1) * ((n : ℝ) + 1) / (Real.exp 1 * (memDelta 2 0 2 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 2 0 2 : ℝ)) ^ (n + 1) * p ^ ((n + 1 + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 2 0 2 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 2 0 2 : ℝ) * Real.sqrt p) := by
  have h1r := one_sub_sqrt_pos_memDelta hp0 hp
  have hΔ : (0 : ℝ) < memDelta 2 0 2 := by exact_mod_cast one_le_memDelta 2 0 2
  obtain ⟨d₀, hlow, hup⟩ := ofSched_theta (repSched n) T (zL n) horth hzL hD card_sX card_sZ
    (by simp [repSched]) (by omega) hXZ hXo (Finset.card_fin _) hp0 hp
  have hW2 : memDelta (repSched n).W 0 2 = memDelta 2 0 2 := rfl
  rw [hW2] at hup
  refine ⟨d₀, hlow, hup.trans ?_⟩
  gcongr
  exact card_mech_le T

/-- **The repetition-code family has a circuit-level threshold.** For the repetition codes on
`m + 1` qubits with `T m + 1 ≤ C (m + 1)^k` rounds, there are reference syndromes `d₀ m` such that
for every `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, for all large `m`, the
minimum-weight decoder reaches the Born law within `ε` on every code input under every
local-stochastic noise of strength `p`. -/
theorem repetition_family (T : ℕ → ℕ) {C : ℝ} {k : ℕ}
    (hT : ∀ m, (T m : ℝ) + 1 ≤ C * ((m : ℝ) + 1) ^ k) :
    ∃ d₀ : ∀ m, Fin (T m + 2) × Fin m → F2,
      ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 2 0 2 : ℝ)) ^ 2)⁻¹ →
        ∀ ε > 0, ∀ᶠ m in atTop,
          ∀ {ψ : (Qb (Fin (m + 1)) (repSched m) (T m) → F2) → ℂ},
            ψ ∈ (stateCodeB (S := repSched m) (T := T m) ⊥ (zSpan (repSched m))
              (zSpan_le_dual_bot (repSched m))).codeSpace →
            star ψ ⬝ᵥ ψ = 1 →
            ∀ {wt : Finset (Mech (Fin (m + 1)) (repSched m).nX (repSched m).nZ (repSched m).W
              (T m)) → ℝ},
              IsLocalStochastic wt (fun _ => p) →
              statDist (mixedDecodedOutLaw (circT (TSched.ofSched (repSched m) (T m)))
                  (detectorsTM (TSched.ofSched (repSched m) (T m)) ∅
                    fun _ : Unit => obsRow (zL m))
                  (faultModelT (TSched.ofSched (repSched m) (T m)))
                  (memDemTM (TSched.ofSched (repSched m) (T m)) ∅
                    fun _ : Unit => obsRow (zL m)).minWeightDecoder (d₀ m)
                  (vecMulVec ψ (star ψ)) wt)
                (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := repSched m) (T := T m) (zL m))
                  ψ)) ≤ ε := by
  refine ofSched_family_threshold (V := fun m => Fin (m + 1)) (fun m => repSched m) T
    (fun m => zL m) (fun _ => horth) (fun _ => hzL) (fun m => m + 1) (fun _ => by omega)
    (fun _ => hD) (W := 2) (fun _ => rfl) (fun _ => card_sX) (fun _ => card_sZ) ?_
  intro σ hσ0 hσ1
  have hlim := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 1)
    (abs_lt.2 ⟨by linarith, hσ1⟩)).comp (tendsto_add_atTop_nat 1)).const_mul (40 * C)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun m => by positivity) (fun m => ?_)
  have hc := card_mech_le (n := m) (T m)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  calc (Fintype.card (Mech (Fin (m + 1)) (repSched m).nX (repSched m).nZ (repSched m).W
          (T m)) : ℝ) * σ ^ (m + 1)
      ≤ 40 * ((T m : ℝ) + 1) * ((m : ℝ) + 1) * σ ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hσ0 _)
    _ ≤ 40 * (C * ((m : ℝ) + 1) ^ k) * ((m : ℝ) + 1) * σ ^ (m + 1) := by
        gcongr
        exact hT m
    _ = 40 * C * (((m : ℝ) + 1) ^ (k + 1) * σ ^ (m + 1)) := by ring


/-- `Δ = 4018` for the repetition-code schedule. -/
theorem memDelta_rep : memDelta 2 0 2 = 4018 := rfl

/-- **The circuit threshold of the repetition code exceeds `10⁻⁹`.** With `Δ = 4018`,
`(2 e Δ)² < 10⁹`. -/
theorem threshold_ge {p : ℝ} (hp : p ≤ 1 / 10 ^ 9) :
    p < ((2 * Real.exp 1 * (memDelta 2 0 2 : ℝ)) ^ 2)⁻¹ := by
  have he := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [memDelta_rep]
  have h1 : (2 * Real.exp 1 * ((4018 : ℕ) : ℝ)) ^ 2 < 10 ^ 9 := by
    push_cast
    nlinarith
  refine hp.trans_lt ?_
  rw [one_div]
  exact (inv_lt_inv₀ (by norm_num) (by positivity)).2 h1

/-- **The repetition-code family tolerates `p ≤ 10⁻⁹`.** `repetition_family` with the explicit
threshold of `threshold_ge`. -/
theorem repetition_family_explicit (T : ℕ → ℕ) {C : ℝ} {k : ℕ}
    (hT : ∀ m, (T m : ℝ) + 1 ≤ C * ((m : ℝ) + 1) ^ k) :
    ∃ d₀ : ∀ m, Fin (T m + 2) × Fin m → F2,
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 / 10 ^ 9 →
        ∀ ε > 0, ∀ᶠ m in atTop,
          ∀ {ψ : (Qb (Fin (m + 1)) (repSched m) (T m) → F2) → ℂ},
            ψ ∈ (stateCodeB (S := repSched m) (T := T m) ⊥ (zSpan (repSched m))
              (zSpan_le_dual_bot (repSched m))).codeSpace →
            star ψ ⬝ᵥ ψ = 1 →
            ∀ {wt : Finset (Mech (Fin (m + 1)) (repSched m).nX (repSched m).nZ (repSched m).W
              (T m)) → ℝ},
              IsLocalStochastic wt (fun _ => p) →
              statDist (mixedDecodedOutLaw (circT (TSched.ofSched (repSched m) (T m)))
                  (detectorsTM (TSched.ofSched (repSched m) (T m)) ∅
                    fun _ : Unit => obsRow (zL m))
                  (faultModelT (TSched.ofSched (repSched m) (T m)))
                  (memDemTM (TSched.ofSched (repSched m) (T m)) ∅
                    fun _ : Unit => obsRow (zL m)).minWeightDecoder (d₀ m)
                  (vecMulVec ψ (star ψ)) wt)
                (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := repSched m) (T := T m) (zL m))
                  ψ)) ≤ ε := by
  obtain ⟨d₀, h⟩ := repetition_family T hT
  exact ⟨d₀, fun hp0 hp => h hp0 (threshold_ge hp)⟩

end TVRepetition
