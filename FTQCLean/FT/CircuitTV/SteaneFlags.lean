/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HookLower
import FTQCLean.FT.CircuitTV.GenericTheta

/-!
# The Steane code with bare ancillas has circuit distance two, in every `CNOT` order

The Steane code `[[7, 1, 3]]` has the three rows of the Hamming parity-check matrix as its `X`- and
`Z`-checks: qubit `q` carries the binary label of `q + 1`, and check `j` acts on the qubits whose
label has bit `j` set. Measure each check with one bare ancilla and four `CNOT`s, in *any* order
(`steane σ τ`, for slot orders `σ`, `τ` that enumerate the supports). Then the hook after the second
slot of an `X`-check puts `X` on the last two qubits `q, q'` of that check, and any two qubits lie
on a line `{q, q', q ⊕ q'}` of the Fano plane, a logical bit flip. So one hook and one idle fault
form an undetectable logical fault: the circuit distance is exactly `2` against the code distance
`3` (`steane_distance`), and the decoded error is `Θ((T + 1) p)` (`steane_theta`), whatever the
order. Fault-tolerant syndrome extraction for the Steane code needs more than bare ancillas
(flag qubits, Chao–Reichardt `1705.02329`; Shor or Steane extraction).

## Main results

* `TVSteane.steane`: the bare-ancilla schedule for the slot orders `σ`, `τ`.
* `TVSteane.steane_distance`: the circuit distance is exactly `2`, for every order.
* `TVSteane.steane_theta`: the decoded error is `Θ((T + 1) p)`, for every order.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction

namespace TVSteane

/-! ### The Hamming code -/

/-- Bit `j` of the binary label `q + 1` of qubit `q`. -/
def lab (q : Fin 7) (j : Fin 3) : F2 := if (q.val + 1) / 2 ^ j.val % 2 = 1 then 1 else 0

/-- Row `j` of the Hamming parity-check matrix. -/
def ham (j : Fin 3) : Fin 7 → F2 := fun q => lab q j

/-- The all-ones vector, the logical `Z`. -/
def ones : Fin 7 → F2 := fun _ => 1

theorem lab_eq_one_or (q : Fin 7) (j : Fin 3) : lab q j = 0 ∨ lab q j = 1 := by
  unfold lab; split_ifs <;> simp

theorem card_supp (j : Fin 3) : (univ.filter fun q : Fin 7 => lab q j = 1).card = 4 := by
  revert j; decide

theorem ham_orth (i j : Fin 3) : ham i ⬝ᵥ ham j = 0 := by
  revert i j; decide

theorem ham_ones (j : Fin 3) : ham j ⬝ᵥ ones = 0 := by
  revert j; decide

theorem lab_ne_zero (q : Fin 7) : ∃ j, lab q j ≠ 0 := by
  revert q; decide

/-- The third point `q ⊕ q'` of the Fano line through `q` and `q'`. -/
def third (q q' : Fin 7) : Fin 7 :=
  ⟨(((q.val + 1) ^^^ (q'.val + 1)) - 1) % 7, Nat.mod_lt _ (by norm_num)⟩

theorem third_lab : ∀ q q' : Fin 7, q ≠ q' → ∀ j, lab q j + lab q' j + lab (third q q') j = 0 := by
  decide

theorem third_ne : ∀ q q' : Fin 7, q ≠ q' → third q q' ≠ q ∧ third q q' ≠ q' := by
  decide

/-! ### The schedules -/

/-- **The bare-ancilla Steane schedule** with the slot order `σ a` of `X`-check `a` and `τ b` of
`Z`-check `b`. -/
def steane (σ τ : Fin 3 → Fin 4 → Fin 7) : Sched (Fin 7) where
  nX := 3
  nZ := 3
  W := 4
  sX a k := some (σ a k)
  sZ b k := some (τ b k)

/-- The slot orders enumerate the supports of the checks. -/
structure Valid (σ τ : Fin 3 → Fin 4 → Fin 7) : Prop where
  injX : ∀ a, Function.Injective (σ a)
  suppX : ∀ a k, lab (σ a k) a = 1
  injZ : ∀ b, Function.Injective (τ b)
  suppZ : ∀ b k, lab (τ b k) b = 1

variable {σ τ : Fin 3 → Fin 4 → Fin 7}

/-- An order enumerating the support of a Hamming row gives that row. -/
theorem sum_order_eq {ρ : Fin 4 → Fin 7} {j : Fin 3} (hinj : Function.Injective ρ)
    (hsupp : ∀ k, lab (ρ k) j = 1) (q : Fin 7) :
    (∑ k, if some (ρ k) = some q then (1 : F2) else 0) = ham j q := by
  have himg : univ.image ρ = univ.filter fun q : Fin 7 => lab q j = 1 := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := mem_image.1 hr
      exact mem_filter.2 ⟨mem_univ _, hsupp k⟩
    · rw [card_supp, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  simp only [Option.some.injEq]
  rw [← Finset.sum_image (f := fun r => if r = q then (1 : F2) else 0)
    (fun k _ k' _ h => hinj h), himg, Finset.sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, ham]
  rcases lab_eq_one_or q j with h | h <;> simp [h]

theorem hX_steane (hv : Valid σ τ) (a : Fin (steane σ τ).nX) :
    (steane σ τ).hX a = ham a := funext fun q => sum_order_eq (hv.injX a) (hv.suppX a) q

theorem hZ_steane (hv : Valid σ τ) (b : Fin (steane σ τ).nZ) :
    (steane σ τ).hZ b = ham b := funext fun q => sum_order_eq (hv.injZ b) (hv.suppZ b) q

theorem horth_steane (hv : Valid σ τ) (a : Fin (steane σ τ).nX) (b : Fin (steane σ τ).nZ) :
    (steane σ τ).hX a ⬝ᵥ (steane σ τ).hZ b = 0 := by
  rw [hX_steane hv, hZ_steane hv]; exact ham_orth a b

theorem hzL_steane (hv : Valid σ τ) (a : Fin (steane σ τ).nX) :
    (steane σ τ).hX a ⬝ᵥ ones = 0 := by
  rw [hX_steane hv]; exact ham_ones a

/-- Every qubit lies in at most `3` `X`-check slots. -/
theorem card_sX_steane (hv : Valid σ τ) (q : Fin 7) :
    (Finset.univ.filter fun p : Fin (steane σ τ).nX × Fin (steane σ τ).W =>
      (steane σ τ).sX p.1 p.2 = some q).card ≤ 3 := by
  refine (card_le_card_of_injOn (fun p => p.1) (fun _ _ => mem_univ _) ?_).trans
    (le_of_eq (card_fin 3))
  intro p hp p' hp' h
  have e1 : σ p.1 p.2 = q := Option.some.inj (mem_filter.1 hp).2
  have e2 : σ p'.1 p'.2 = q := Option.some.inj (mem_filter.1 hp').2
  have h1 : p.1 = p'.1 := h
  rw [h1] at e1
  exact Prod.ext h1 (hv.injX p'.1 (e1.trans e2.symm))

/-- Every qubit lies in at most `3` `Z`-check slots. -/
theorem card_sZ_steane (hv : Valid σ τ) (q : Fin 7) :
    (Finset.univ.filter fun p : Fin (steane σ τ).nZ × Fin (steane σ τ).W =>
      (steane σ τ).sZ p.1 p.2 = some q).card ≤ 3 := by
  refine (card_le_card_of_injOn (fun p => p.1) (fun _ _ => mem_univ _) ?_).trans
    (le_of_eq (card_fin 3))
  intro p hp p' hp' h
  have e1 : τ p.1 p.2 = q := Option.some.inj (mem_filter.1 hp).2
  have e2 : τ p'.1 p'.2 = q := Option.some.inj (mem_filter.1 hp').2
  have h1 : p.1 = p'.1 := h
  rw [h1] at e1
  exact Prod.ext h1 (hv.injZ p'.1 (e1.trans e2.symm))

/-- **The code distance is `3`**: a bit flip commuting with the `Z`-checks and with odd overlap
with the logical `Z` has weight at least `3`. -/
theorem hD_steane (hv : Valid σ τ) (x : Fin 7 → F2) (hx : ∀ b, (steane σ τ).hZ b ⬝ᵥ x = 0)
    (hz : ones ⬝ᵥ x ≠ 0) : 3 ≤ hammingNorm x := by
  by_contra hlt
  push Not at hlt
  set S := univ.filter fun q => x q ≠ 0 with hS
  have hcard : S.card = hammingNorm x := rfl
  have hxS : ∀ r, x r = if r ∈ S then 1 else 0 := by
    intro r
    by_cases h : x r = 0
    · simp [hS, h]
    · rcases F2.eq_zero_or_eq_one (x r) with h' | h'
      · exact absurd h' h
      · simp [hS, h']
  have hsum : ones ⬝ᵥ x = (S.card : F2) := by
    simp only [dotProduct, ones, one_mul]
    rw [Finset.sum_congr rfl fun r _ => hxS r, Finset.sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul, mul_one]
  rw [hsum] at hz
  have h1 : S.card = 1 := by
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
    · rw [h] at hz; exact absurd Nat.cast_zero hz
    · exact h
    · rw [h] at hz; exact absurd (by decide : ((2 : ℕ) : F2) = 0) hz
  obtain ⟨q, hq⟩ := card_eq_one.1 h1
  obtain ⟨j, hj⟩ := lab_ne_zero q
  apply hj
  have h := hx j
  erw [hZ_steane hv] at h
  rw [dotProduct, Finset.sum_eq_single q] at h
  · rw [hxS q, hq] at h
    simpa [ham] using h
  · intro r _ hr
    rw [hxS r, hq]
    simp [hr]
  · intro h'; exact absurd (mem_univ _) h'

/-! ### One hook and one idle fault -/

/-- The hook after the second slot of `X`-check `0`. -/
def hook (σ τ : Fin 3 → Fin 4 → Fin 7) : Finset (Fin (steane σ τ).nX × Fin (steane σ τ).W) :=
  {(⟨0, by change 0 < 3; norm_num⟩, ⟨1, by change 1 < 4; norm_num⟩)}

/-- The idle fault completing the hook to a Fano line. -/
def idle (σ : Fin 3 → Fin 4 → Fin 7) : Finset (Fin 7) := {third (σ 0 2) (σ 0 3)}

theorem sum_upSlots_two (g : Fin 4 → F2) : ∑ k ∈ upSlots 4 2, g k = g 2 + g 3 := by
  simp [upSlots, Finset.sum_filter, Fin.sum_univ_four]

theorem hookVec_eq :
    sHookVec (steane σ τ) (hook σ τ) + F2.indicator (idle σ) =
      Pi.single (σ 0 2) 1 + Pi.single (σ 0 3) 1 + Pi.single (third (σ 0 2) (σ 0 3)) 1 := by
  funext r
  simp only [sHookVec, hook, sum_singleton, Pi.add_apply, sSlotVec, idle, F2.indicator_apply,
    mem_singleton]
  erw [sum_upSlots_two (fun k => if some (σ 0 k) = some r then 1 else 0)]
  simp only [Option.some.injEq, Pi.single_apply]
  congr 1
  · congr 1 <;> exact if_congr eq_comm rfl rfl

theorem hxZ_steane (hv : Valid σ τ) (b : Fin (steane σ τ).nZ) :
    (steane σ τ).hZ b ⬝ᵥ (sHookVec (steane σ τ) (hook σ τ) + F2.indicator (idle σ)) = 0 := by
  rw [hookVec_eq, hZ_steane hv, dotProduct_add, dotProduct_add, dotProduct_single,
    dotProduct_single, dotProduct_single, mul_one, mul_one, mul_one]
  exact third_lab _ _ (fun h => by
    have := hv.injX 0 h
    exact absurd this (by decide)) b

theorem hxo_steane :
    ones ⬝ᵥ (sHookVec (steane σ τ) (hook σ τ) + F2.indicator (idle σ)) ≠ 0 := by
  rw [hookVec_eq, dotProduct_add, dotProduct_add, dotProduct_single, dotProduct_single,
    dotProduct_single]
  simp only [ones, mul_one]
  decide

theorem card_hook_idle : (hook σ τ).card + (idle σ).card = 2 := by
  simp [hook, idle]

theorem hN_steane : (2 - 1) * max 1 ((steane σ τ).W / 2) < 3 := by
  change (2 - 1) * max 1 (4 / 2) < 3
  decide

/-- **The circuit distance of the bare-ancilla Steane code is exactly `2`, in every `CNOT`
order**: no single fault is logical, but one hook and one idle fault are. -/
theorem steane_distance (hv : Valid σ τ) (T : ℕ) :
    (memDemTM (TSched.ofSched (steane σ τ) T) ∅ fun _ : Unit => obsRow ones).DistGE 2 ∧
      ¬ (memDemTM (TSched.ofSched (steane σ τ) T) ∅ fun _ : Unit => obsRow ones).DistGE 3 := by
  refine ⟨distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun _ => ⟨ones, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL_steane hv a,
        fun x hx hz => hD_steane hv x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth_steane hv a b)
      hN_steane, ?_⟩
  have h := ofSched_not_distGE (steane σ τ) T ones (hook σ τ) (idle σ) (hxZ_steane hv)
    hxo_steane
  rwa [card_hook_idle] at h

/-- **The decoded error of the bare-ancilla Steane code is `Θ((T + 1) p)`, in every `CNOT`
order.** Under depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with
`Δ = memDelta 4 3 3`, there is one reference syndrome `d₀` for which, on the logical `|0⟩` input,
no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(2, k) (p/16)^k (1 - p)^k`, `k = 1` or `2` (for `k = 1`, `a = (p/8)(1 - p)`), while
minimum-weight decoding is within `|faults| / (e Δ) · (2 e Δ)^2 p (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem steane_theta (hv : Valid σ τ) (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 3 3 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (steane σ τ).nZ → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched (steane σ τ) T) ∅
          fun _ : Unit => obsRow ones),
        ∀ {k : ℕ}, 2 ≤ 2 * k → k ≤ 2 →
        ((T + 1 : ℕ) : ℝ) * (((2 : ℕ).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) *
              (((2 : ℕ).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (steane σ τ) T))
              (detectorsTM (TSched.ofSched (steane σ τ) T) ∅ fun _ : Unit => obsRow ones)
              (faultModelT (TSched.ofSched (steane σ τ) T)) dec d₀
              (vecMulVec (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
                  (zSpan_le_dual_bot (steane σ τ)))
                (star (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
                  (zSpan_le_dual_bot (steane σ τ)))))
              (depolWeight (steane σ τ) T p))
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := steane σ τ) (T := T) ones)
              (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
                (zSpan_le_dual_bot (steane σ τ)))))) ∧
      tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (steane σ τ) T))
          (detectorsTM (TSched.ofSched (steane σ τ) T) ∅ fun _ : Unit => obsRow ones)
          (faultModelT (TSched.ofSched (steane σ τ) T))
          (memDemTM (TSched.ofSched (steane σ τ) T) ∅
            fun _ : Unit => obsRow ones).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
              (zSpan_le_dual_bot (steane σ τ)))
            (star (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
              (zSpan_le_dual_bot (steane σ τ)))))
          (depolWeight (steane σ τ) T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := steane σ τ) (T := T) ones)
          (zeroInput (S := steane σ τ) (T := T) (zSpan (steane σ τ))
            (zSpan_le_dual_bot (steane σ τ))))) ≤
        (Fintype.card (Mech (Fin 7) (steane σ τ).nX (steane σ τ).nZ (steane σ τ).W T) : ℝ) /
            (Real.exp 1 * (memDelta 4 3 3 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 3 3 : ℝ)) ^ 2 * p ^ ((2 + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 3 3 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 3 3 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  obtain ⟨d₀, hup, hlow⟩ := ofSched_hook_rounds (steane σ τ) T ones (horth_steane hv)
    (hzL_steane hv) (hD_steane hv) (card_sX_steane hv) (card_sZ_steane hv) (N := 2)
    (by norm_num) hN_steane (hook σ τ) (idle σ) (hxZ_steane hv) hxo_steane
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkN => ?_, hup (zeroInput_mem (S := steane σ τ) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := steane σ τ) (T := T) hp0 hp1)
    hp0 hp⟩
  have h := hlow dec (k := k) (by rw [card_hook_idle]; exact hk)
    (by rw [card_hook_idle]; exact hkN) hp0 hp1
  rw [card_hook_idle] at h
  exact (frac_le_rounds_lower_of_le hk hp0 hp1 (T + 1)).trans h

end TVSteane
