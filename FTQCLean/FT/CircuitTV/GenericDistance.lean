/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainRounds

/-!
# A circuit distance for every code and every schedule

Let a set of fault mechanisms trigger no detector of the time-varying extraction circuit, and let
every comparison of the checks `b ∈ Zs` be kept. All comparisons of check `b` add up to the final
readout parity of its last-round support (`sum_detRow_all`), so the flips of the final data readouts
by the fault set commute with these checks. If the fault set flips an observable that is a final
readout parity `z`, these flips also have odd overlap with `z`: they form a logical operator of the
code, of weight at least its distance `D`. A single fault flips at most `max(1, W)` final readouts
(the hook of an `X`-check ancilla fault), so the fault set has at least `D / max(1, W)` mechanisms.
Up to the `X`-check itself, a stabilizer that commutes with the `Z`-checks and with the
observables, a hook flips the complementary slots instead, so the bound improves to
`D / max(1, ⌊W/2⌋)`.

This is a circuit distance for every CSS code and every check schedule, with no geometric input:
together with the threshold machinery it gives a threshold for every LDPC code family.

## Main results

* `TVExtraction.finFlip_support`: a fault mechanism flips at most `max(1, W)` final readouts.
* `TVExtraction.distGE_generic`: the circuit distance is at least `D / max(1, W)`.
* `TVExtraction.finFlip_hook`: up to an `X`-check, at most `max(1, ⌊W/2⌋)` final readouts.
* `TVExtraction.distGE_hook`: the circuit distance is at least `D / max(1, ⌊W/2⌋)`.
* `TVExtraction.ofSched_threshold`, `TVExtraction.ofSchedX_threshold`: a circuit-level threshold
  for every CSS code and every fixed check schedule, with exponent `⌈N/2⌉` for every `N` with
  `(N - 1) max(1, ⌊W/2⌋) < D`.
* `TVExtraction.ofSched_rounds`, `TVExtraction.ofSchedX_rounds`: the matching lower bound
  `(1 - (1 - a)^(T + 1)) / 2` from idle faults on any logical operator.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- The final-readout flips of a fault mechanism. -/
noncomputable def finFlip (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) : V → F2 :=
  fun q => (faultModelT S).flipVec μ (mIdx (Sum.inr q))

theorem mF_dotProduct_flip (q : V) (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (mF q : Fin (circT S).numMeas → F2) ⬝ᵥ (faultModelT S).flipVec μ = finFlip μ q := by
  rw [mF, single_dotProduct, one_mul]
  rfl

variable (S) in
/-- The data qubits of the slots of `X`-check `a` in round `r`. -/
def slotsX (r : Fin (T + 1)) (a : Fin S.sh.nX) : Finset V :=
  univ.biUnion fun k => (S.tX r a k).toFinset

omit [Fintype V] in
theorem card_slotsX (r : Fin (T + 1)) (a : Fin S.sh.nX) : (slotsX S r a).card ≤ S.sh.W := by
  refine card_biUnion_le.trans ?_
  calc ∑ k, (S.tX r a k).toFinset.card ≤ ∑ _k : Fin S.sh.W, 1 :=
        sum_le_sum fun k _ => by cases S.tX r a k <;> simp
    _ = S.sh.W := by simp

omit [Fintype V] in
theorem mem_slotsX {r : Fin (T + 1)} {a : Fin S.sh.nX} {k : Fin S.sh.W} {q : V}
    (h : S.tX r a k = some q) : q ∈ slotsX S r a :=
  mem_biUnion.2 ⟨k, mem_univ _, by simp [h]⟩

omit [DecidableEq V] [Fintype V] in
theorem step_round_le (r : Fin (T + 1)) : S.sh.K * r.val ≤ (T + 1) * S.sh.K := by
  rw [Nat.mul_comm (T + 1)]; exact Nat.mul_le_mul_left _ (by omega)

omit [DecidableEq V] in
theorem code_succ_le (r : Fin (T + 1)) (o : RSlot S.sh) :
    code (Sum.inl (r, o) : Slot V S.sh T) + 1 ≤ (T + 1) * S.sh.K := by
  rw [code_round]
  have h1 := off_lt o
  have h2 : S.sh.K * (r.val + 1) ≤ S.sh.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt
  rw [Nat.mul_succ] at h2
  rw [Nat.mul_comm (T + 1)]
  omega

/-- **A fault mechanism flips at most `max(1, W)` final readouts**: the data qubit it acts on, or
the data qubits of the slots of an `X`-check whose ancilla it hits. -/
theorem finFlip_support (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ∃ A : Finset V, A.card ≤ max 1 S.sh.W ∧ ∀ q ∉ A, finFlip μ q = 0 := by
  cases μ with
  | idle r q' τ =>
      refine ⟨{q'}, by simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_idle (zSupp_mF q), region_mF,
        rho_fin_dq q (step_round_le r) q', ite_eq_right fun h => hq (by simp [h]), mul_zero]
  | xg r a k τa τq =>
      refine ⟨slotsX S r a, (card_slotsX r a).trans (le_max_right _ _), fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_xg (zSupp_mF q), region_mF,
        rho_fin_xa q (code_succ_le r _) r a]
      have h1 : (∑ k' : Fin S.sh.W,
          if code (Sum.inl (r, Sum.inl (a, k))) + 1 ≤
              code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T) ∧ S.tX r a k' = some q
          then (1 : F2) else 0) = 0 :=
        sum_eq_zero fun k' _ => ite_eq_right fun h => hq (mem_slotsX h.2)
      have h2 : zAt (fun q'' => rho (S := S) (Sum.inr q)
          (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1) (dq q'')) (S.tX r a k) = 0 := by
        rcases hk : S.tX r a k with _ | q''
        · rfl
        · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
          exact ite_eq_right fun h => hq (by rw [← h]; exact mem_slotsX hk)
      rw [h1, h2, mul_zero, mul_zero, add_zero]
  | zg r b k τq τb =>
      refine ⟨(S.tZ r b k).toFinset, ?_, fun q hq => ?_⟩
      · refine le_trans ?_ (le_max_left _ _)
        cases S.tZ r b k <;> simp
      · rw [← mF_dotProduct_flip, flip_zg (zSupp_mF q), region_mF, rho_fin_zb,
          mul_zero, add_zero]
        rcases hk : S.tZ r b k with _ | q''
        · rw [zAt_none, mul_zero]
        · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
          rw [ite_eq_right fun h => hq (by simp [hk, h]), mul_zero]
  | prepX r a τ =>
      refine ⟨slotsX S r a, (card_slotsX r a).trans (le_max_right _ _), fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_prepX (zSupp_mF q), region_mF,
        rho_fin_xa q (step_round_le r) r a]
      rw [sum_eq_zero fun k' _ => ite_eq_right fun h => hq (mem_slotsX h.2), mul_zero]
  | prepZ r b τ =>
      refine ⟨∅, by simp, fun q _ => ?_⟩
      rw [← mF_dotProduct_flip, flip_prepZ (zSupp_mF q), region_mF, rho_fin_zb, mul_zero]
  | roZ r b =>
      refine ⟨∅, by simp, fun q _ => ?_⟩
      rw [← mF_dotProduct_flip, flip_roZ (zSupp_mF q), mF_apply_inl]
  | roF q' =>
      refine ⟨{q'}, by simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_roF (zSupp_mF q), mF_apply_inr,
        ite_eq_right fun h => hq (by simp [h])]

/-! ### The distance -/

/-- The measurement flips of a set of fault mechanisms. -/
noncomputable def mVec (f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2) :
    Fin (circT S).numMeas → F2 :=
  ∑ μ, f μ • (faultModelT S).flipVec μ

variable {O : Type} [Fintype O]

theorem H_mulVec_eq (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2) :
    (memDemTM S E W).H *ᵥ f = fun d => detRowE E d ⬝ᵥ mVec f := by
  funext d
  rw [mVec, dotProduct_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

theorem L_mulVec_eq (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2) :
    (memDemTM S E W).L *ᵥ f = fun o => W o ⬝ᵥ mVec f := by
  funext o
  rw [mVec, dotProduct_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

theorem obsRow_dotProduct (z : V → F2) (m : Fin (circT S).numMeas → F2) :
    (obsRow z : Fin (circT S).numMeas → F2) ⬝ᵥ m = z ⬝ᵥ finPart m := by
  rw [obsRow, sum_dotProduct]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_dotProduct, mF, single_dotProduct, one_mul, smul_eq_mul]
  rfl

theorem finPart_mVec (f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2) (q : V) :
    finPart (mVec f) q = ∑ μ, f μ * finFlip μ q := by
  simp only [finPart, mVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **A circuit distance for every code and every schedule.** Let every comparison of the checks
`b ∈ Zs` be kept, and let every observable be a final readout parity `z` such that every `x`
commuting with the last-round supports of the checks of `Zs` and with odd overlap with `z` has
weight at least `D`. Then every undetectable fault set that flips an observable has at least
`D / max(1, W)` mechanisms: the detector error model has distance at least every `N` with
`(N - 1) max(1, W) < D`. -/
theorem distGE_generic (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (Zs : Finset (Fin S.sh.nZ))
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) {D : ℕ}
    (hW : ∀ o, ∃ z : V → F2, W o = obsRow z ∧ ∀ x : V → F2,
      (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0) → z ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x)
    {N : ℕ} (hN : (N - 1) * max 1 S.sh.W < D) : (memDemTM S E W).DistGE N := by
  intro f ⟨hH, hL⟩
  set x := finPart (mVec f) with hxdef
  have hx : ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0 := by
    intro b hb
    have h0 : ∑ t : Fin (T + 2), (detRow (t, b) : Fin (circT S).numMeas → F2) ⬝ᵥ mVec f = 0 := by
      refine sum_eq_zero fun t _ => ?_
      have h := congrFun hH (t, b)
      rw [H_mulVec_eq] at h
      simpa [detRowE, hZs b hb t] using h
    rw [← sum_dotProduct, sum_detRow_all, obsRow_dotProduct] at h0
    exact h0
  obtain ⟨o, ho⟩ : ∃ o, W o ⬝ᵥ mVec f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (by rw [L_mulVec_eq]; exact funext hcon)
  obtain ⟨z, hzW, hz⟩ := hW o
  rw [hzW, obsRow_dotProduct] at ho
  have hD := hz x hx ho
  choose A hAc hA0 using finFlip_support (S := S)
  have hsub : (univ.filter fun q => x q ≠ 0) ⊆ (univ.filter fun μ => f μ ≠ 0).biUnion A := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    rw [hxdef, finPart_mVec] at hq
    obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero hq
    refine mem_biUnion.2 ⟨μ, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hμ⟩, ?_⟩
    by_contra hqA
    exact right_ne_zero_of_mul hμ (hA0 μ q hqA)
  have hcard : hammingNorm x ≤ hammingNorm f * max 1 S.sh.W :=
    calc hammingNorm x = (univ.filter fun q => x q ≠ 0).card := rfl
      _ ≤ ((univ.filter fun μ => f μ ≠ 0).biUnion A).card := card_le_card hsub
      _ ≤ ∑ μ ∈ univ.filter fun μ => f μ ≠ 0, (A μ).card := card_biUnion_le
      _ ≤ ∑ _μ ∈ univ.filter fun μ => f μ ≠ 0, max 1 S.sh.W := sum_le_sum fun μ _ => hAc μ
      _ = hammingNorm f * max 1 S.sh.W := by rw [sum_const, smul_eq_mul]; rfl
  by_contra hlt
  push Not at hlt
  have h1 : hammingNorm f ≤ N - 1 := by omega
  have h2 := Nat.mul_le_mul_right (max 1 S.sh.W) h1
  omega

/-! ### Hooks modulo the check

A fault on the ancilla of an `X`-check flips the final readouts of a set `P` of its slots. Adding
the check itself, a stabilizer, flips the complementary slots instead, so up to the check a single
fault flips at most `max(1, ⌊W/2⌋)` final readouts. -/

variable (S) in
/-- The data qubits of a set `P` of slots of `X`-check `a` in round `r`, counted mod 2. -/
def slotVec (r : Fin (T + 1)) (a : Fin S.sh.nX) (P : Finset (Fin S.sh.W)) : V → F2 :=
  fun q => ∑ k ∈ P, if S.tX r a k = some q then 1 else 0

omit [Fintype V] in
theorem slotVec_support (r : Fin (T + 1)) (a : Fin S.sh.nX) (P : Finset (Fin S.sh.W)) :
    ∃ A : Finset V, A.card ≤ P.card ∧ ∀ q ∉ A, slotVec S r a P q = 0 := by
  refine ⟨P.biUnion fun k => (S.tX r a k).toFinset, ?_, fun q hq => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc ∑ k ∈ P, (S.tX r a k).toFinset.card ≤ ∑ _k ∈ P, 1 :=
          sum_le_sum fun k _ => by cases S.tX r a k <;> simp
      _ = P.card := by simp
  · exact sum_eq_zero fun k hk => ite_eq_right fun h => hq (mem_biUnion.2 ⟨k, hk, by simp [h]⟩)

omit [Fintype V] in
theorem slotVec_add_compl (r : Fin (T + 1)) (a : Fin S.sh.nX) (P : Finset (Fin S.sh.W)) :
    slotVec S r a P + slotVec S r a Pᶜ = S.hX r a := by
  funext q
  exact sum_add_sum_compl P _

omit [Fintype V] in
theorem mul_slotVec (r : Fin (T + 1)) (a : Fin S.sh.nX) (c : F2) (P : Finset (Fin S.sh.W))
    (q : V) : c * slotVec S r a P q = slotVec S r a (if c = 1 then P else ∅) q := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [slotVec]

omit [Fintype V] in
theorem slotVec_union (r : Fin (T + 1)) (a : Fin S.sh.nX) {P Q : Finset (Fin S.sh.W)}
    (h : Disjoint P Q) (q : V) :
    slotVec S r a P q + slotVec S r a Q q = slotVec S r a (P ∪ Q) q :=
  (sum_union h).symm

omit [Fintype V] in
/-- A set of slots of a check, up to the check, has at most `⌊W/2⌋` data qubits. -/
theorem slotVec_reduce (r : Fin (T + 1)) (a : Fin S.sh.nX) (P : Finset (Fin S.sh.W)) :
    ∃ c : F2, ∃ A : Finset V, A.card ≤ S.sh.W / 2 ∧
      ∀ q ∉ A, slotVec S r a P q + c * S.hX r a q = 0 := by
  by_cases hP : P.card ≤ S.sh.W / 2
  · obtain ⟨A, hA, h0⟩ := slotVec_support r a P
    exact ⟨0, A, hA.trans hP, fun q hq => by rw [h0 q hq, zero_mul, add_zero]⟩
  · obtain ⟨A, hA, h0⟩ := slotVec_support r a Pᶜ
    refine ⟨1, A, ?_, fun q hq => ?_⟩
    · rw [card_compl, Fintype.card_fin] at hA
      omega
    · rw [one_mul, ← slotVec_add_compl r a P, Pi.add_apply, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
      exact h0 q hq

/-- The final-readout flips of a fault mechanism are a set of slots of one `X`-check, or touch at
most one data qubit. -/
theorem finFlip_cases (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (∃ r a P, finFlip μ = slotVec S r a P) ∨
      ∃ A : Finset V, A.card ≤ 1 ∧ ∀ q ∉ A, finFlip μ q = 0 := by
  cases μ with
  | idle r q' τ =>
      refine Or.inr ⟨{q'}, by simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_idle (zSupp_mF q), region_mF,
        rho_fin_dq q (step_round_le r) q', ite_eq_right fun h => hq (by simp [h]), mul_zero]
  | xg r a k τa τq =>
      set L : Finset (Fin S.sh.W) := univ.filter fun k' =>
        code (Sum.inl (r, Sum.inl (a, k))) + 1 ≤ code (Sum.inl (r, Sum.inl (a, k')) :
          Slot V S.sh T) with hL
      have hdisj : Disjoint (if oxBit τa = 1 then L else ∅)
          (if oxBit τq = 1 then ({k} : Finset (Fin S.sh.W)) else ∅) := by
        split_ifs <;> simp [hL]
      refine Or.inl ⟨r, a, (if oxBit τa = 1 then L else ∅) ∪
        (if oxBit τq = 1 then ({k} : Finset (Fin S.sh.W)) else ∅), funext fun q => ?_⟩
      rw [← slotVec_union r a hdisj, ← mul_slotVec, ← mul_slotVec, ← mF_dotProduct_flip,
        flip_xg (zSupp_mF q), region_mF, rho_fin_xa q (code_succ_le r _) r a]
      congr 2
      · rw [slotVec, hL, sum_filter]
        simp only [ite_and]
      · rw [slotVec, sum_singleton]
        rcases hk : S.tX r a k with _ | q''
        · simp
        · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
          simp only [Option.some.injEq]
  | zg r b k τq τb =>
      refine Or.inr ⟨(S.tZ r b k).toFinset, by cases S.tZ r b k <;> simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_zg (zSupp_mF q), region_mF, rho_fin_zb,
        mul_zero, add_zero]
      rcases hk : S.tZ r b k with _ | q''
      · rw [zAt_none, mul_zero]
      · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
        rw [ite_eq_right fun h => hq (by simp [hk, h]), mul_zero]
  | prepX r a τ =>
      refine Or.inl ⟨r, a, if xBit τ = 1 then univ.filter fun k' =>
        S.sh.K * r.val ≤ code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T) else ∅,
        funext fun q => ?_⟩
      rw [← mul_slotVec, ← mF_dotProduct_flip, flip_prepX (zSupp_mF q), region_mF,
        rho_fin_xa q (step_round_le r) r a, slotVec, sum_filter]
      simp only [ite_and]
  | prepZ r b τ =>
      refine Or.inr ⟨∅, by simp, fun q _ => ?_⟩
      rw [← mF_dotProduct_flip, flip_prepZ (zSupp_mF q), region_mF, rho_fin_zb, mul_zero]
  | roZ r b =>
      refine Or.inr ⟨∅, by simp, fun q _ => ?_⟩
      rw [← mF_dotProduct_flip, flip_roZ (zSupp_mF q), mF_apply_inl]
  | roF q' =>
      refine Or.inr ⟨{q'}, by simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_roF (zSupp_mF q), mF_apply_inr,
        ite_eq_right fun h => hq (by simp [h])]

/-- **Up to an `X`-check, a fault mechanism flips at most `max(1, ⌊W/2⌋)` final readouts.** -/
theorem finFlip_hook (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ∃ s : V → F2, (s = 0 ∨ ∃ r a, s = S.hX r a) ∧
      ∃ A : Finset V, A.card ≤ max 1 (S.sh.W / 2) ∧ ∀ q ∉ A, finFlip μ q + s q = 0 := by
  rcases finFlip_cases μ with ⟨r, a, P, hP⟩ | ⟨A, hA, h0⟩
  · obtain ⟨c, A, hA, h0⟩ := slotVec_reduce r a P
    refine ⟨fun q => c * S.hX r a q, ?_, A, hA.trans (le_max_right _ _), fun q hq => ?_⟩
    · rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · left; funext q; simp
      · right; exact ⟨r, a, funext fun q => one_mul _⟩
    · rw [hP]; exact h0 q hq
  · exact ⟨0, Or.inl rfl, A, hA.trans (le_max_left _ _), fun q hq => by simp [h0 q hq]⟩

/-- **The data error of a logical fault, up to `X`-checks.** Let `f` be an undetected logical fault
of the detector error model whose observables are the final readouts `z o`, and let `s μ` be zero or
an `X`-check for every mechanism `μ`. Then the sum over `f` of the final flips, each moved by `s μ`,
commutes with the checks of `Zs` and flips some observable. -/
theorem exists_obs_of_logical {E : Finset (Fin (T + 2) × Fin S.sh.nZ)}
    {W : O → Fin (circT S).numMeas → F2} {Zs : Finset (Fin S.sh.nZ)}
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) {z : O → V → F2} (hW : ∀ o, W o = obsRow (z o))
    (hzX : ∀ o r a, z o ⬝ᵥ S.hX r a = 0)
    (hXZ : ∀ r a, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ S.hX r a = 0)
    {s : Mech V S.sh.nX S.sh.nZ S.sh.W T → V → F2} (hs : ∀ μ, s μ = 0 ∨ ∃ r a, s μ = S.hX r a)
    {f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2} (hH : (memDemTM S E W).H *ᵥ f = 0)
    (hL : (memDemTM S E W).L *ᵥ f ≠ 0) :
    ∃ o, (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ (fun q => ∑ μ, f μ * (finFlip μ q + s μ q)) = 0) ∧
      z o ⬝ᵥ (fun q => ∑ μ, f μ * (finFlip μ q + s μ q)) ≠ 0 := by
  set x := finPart (mVec f) with hxdef
  have hx : ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0 := by
    intro b hb
    have h0 : ∑ t : Fin (T + 2), (detRow (t, b) : Fin (circT S).numMeas → F2) ⬝ᵥ mVec f = 0 := by
      refine sum_eq_zero fun t _ => ?_
      have h := congrFun hH (t, b)
      rw [H_mulVec_eq] at h
      simpa [detRowE, hZs b hb t] using h
    rw [← sum_dotProduct, sum_detRow_all, obsRow_dotProduct] at h0
    exact h0
  obtain ⟨o, ho⟩ : ∃ o, W o ⬝ᵥ mVec f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (by rw [L_mulVec_eq]; exact funext hcon)
  rw [hW, obsRow_dotProduct] at ho
  set x' : V → F2 := x + ∑ μ, f μ • s μ with hx'def
  have hsZ : ∀ μ, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ s μ = 0 := by
    intro μ b hb
    rcases hs μ with h | ⟨r, a, h⟩
    · rw [h, dotProduct_zero]
    · rw [h]; exact hXZ r a b hb
  have hsz : ∀ μ, z o ⬝ᵥ s μ = 0 := by
    intro μ
    rcases hs μ with h | ⟨r, a, h⟩
    · rw [h, dotProduct_zero]
    · rw [h]; exact hzX o r a
  have hx' : ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x' = 0 := by
    intro b hb
    rw [hx'def, dotProduct_add, dotProduct_sum, hx b hb, zero_add]
    exact sum_eq_zero fun μ _ => by rw [dotProduct_smul, hsZ μ b hb, smul_zero]
  have ho' : z o ⬝ᵥ x' ≠ 0 := by
    rw [hx'def, dotProduct_add, dotProduct_sum,
      sum_eq_zero fun μ _ => by rw [dotProduct_smul, hsz μ, smul_zero], add_zero]
    exact ho
  have hx'q : (fun q => ∑ μ, f μ * (finFlip μ q + s μ q)) = x' := by
    funext q
    symm
    rw [hx'def, Pi.add_apply, hxdef, finPart_mVec, Finset.sum_apply, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_add]
  rw [hx'q]
  exact ⟨o, hx', ho'⟩

/-- **A circuit distance for every code and every schedule, with hooks taken modulo the checks.**
As `distGE_generic`, when the `X`-checks of every round commute with the last-round supports of the
checks of `Zs` and with every observable support: the detector error model has distance at least
every `N` with `(N - 1) max(1, ⌊W/2⌋) < D`. -/
theorem distGE_hook (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (Zs : Finset (Fin S.sh.nZ))
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) {D : ℕ}
    (hW : ∀ o, ∃ z : V → F2, W o = obsRow z ∧ (∀ r a, z ⬝ᵥ S.hX r a = 0) ∧ ∀ x : V → F2,
      (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0) → z ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x)
    (hXZ : ∀ r a, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ S.hX r a = 0)
    {N : ℕ} (hN : (N - 1) * max 1 (S.sh.W / 2) < D) : (memDemTM S E W).DistGE N := by
  intro f ⟨hH, hL⟩
  choose z hzW hzX hz using hW
  choose s hs A hAc hA0 using finFlip_hook (S := S)
  obtain ⟨o, hx', ho'⟩ := exists_obs_of_logical hZs hzW hzX hXZ hs hH hL
  set x' : V → F2 := fun q => ∑ μ, f μ * (finFlip μ q + s μ q)
  have hD := hz o x' hx' ho'
  have hsub : (univ.filter fun q => x' q ≠ 0) ⊆ (univ.filter fun μ => f μ ≠ 0).biUnion A := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero hq
    refine mem_biUnion.2 ⟨μ, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hμ⟩, ?_⟩
    by_contra hqA
    exact right_ne_zero_of_mul hμ (hA0 μ q hqA)
  have hcard : hammingNorm x' ≤ hammingNorm f * max 1 (S.sh.W / 2) :=
    calc hammingNorm x' = (univ.filter fun q => x' q ≠ 0).card := rfl
      _ ≤ ((univ.filter fun μ => f μ ≠ 0).biUnion A).card := card_le_card hsub
      _ ≤ ∑ μ ∈ univ.filter fun μ => f μ ≠ 0, (A μ).card := card_biUnion_le
      _ ≤ ∑ _μ ∈ univ.filter fun μ => f μ ≠ 0, max 1 (S.sh.W / 2) :=
          sum_le_sum fun μ _ => hAc μ
      _ = hammingNorm f * max 1 (S.sh.W / 2) := by rw [sum_const, smul_eq_mul]; rfl
  by_contra hlt
  push Not at hlt
  have h1 : hammingNorm f ≤ N - 1 := by omega
  have h2 := Nat.mul_le_mul_right (max 1 (S.sh.W / 2)) h1
  omega

/-! ### A threshold for every code and every schedule -/

omit [Fintype V] in
theorem ofSched_hZ (sh : Sched V) (r : Fin (T + 1)) (b : Fin sh.nZ) :
    (TSched.ofSched sh T).hZ r b = sh.hZ b := rfl

omit [Fintype V] in
theorem ofSched_hX (sh : Sched V) (r : Fin (T + 1)) (a : Fin sh.nX) :
    (TSched.ofSched sh T).hX r a = sh.hX a := rfl

/-- The span of the `Z`-checks of a schedule. -/
def zSpan (sh : Sched V) : LinearCode F2 V := Submodule.span F2 (Set.range sh.hZ)

theorem zSpan_le_dual_bot (sh : Sched V) : zSpan sh ≤ (⊥ : LinearCode F2 V).dual :=
  fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- Every comparison of the fixed schedule is deterministic on the states stabilized by the
`Z`-checks, if the checks are orthogonal. -/
theorem detCond_ofSched (sh : Sched V) (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0)
    (d : Fin (T + 2) × Fin sh.nZ) :
    DetCond (S := TSched.ofSched sh T) (zSpan sh).dual (detRow d) := by
  obtain ⟨t, b⟩ := d
  rcases Nat.lt_or_ge t.val (T + 1) with ht | ht
  · rcases Nat.eq_zero_or_eq_succ_pred t.val with h0 | h0
    · have e : t = 0 := Fin.ext h0
      subst e
      refine detCond_detRow_zero (S := TSched.ofSched sh T) _ b ?_ fun a => ?_
      · rw [LinearCode.dual_dual]
        erw [ofSched_hZ]
        exact Submodule.subset_span ⟨b, rfl⟩
      · erw [ofSched_hZ, ofSched_hX]; exact horth a b
    · have e : t = ⟨t.val.pred + 1, by omega⟩ := Fin.ext h0
      rw [e]
      refine detCond_detRow_eq (S := TSched.ofSched sh T) _ _ (by omega) b ?_ fun a => ?_
      · rfl
      · erw [ofSched_hZ, ofSched_hX]; exact horth a b
  · have e : t = Fin.last (T + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [e]
    exact detCond_detRow_last (S := TSched.ofSched sh T) _ b

/-- **The circuit distance of a fixed schedule**: `distGE_hook` for the constant schedule of `sh`,
whose observables are `Z`-logicals `zL o` that commute with the `X`-checks, when every `x` that
commutes with the `Z`-checks and flips some `zL o` has weight at least `D`. -/
theorem distGE_ofSched {O : Type} [Fintype O] (sh : Sched V) (T : ℕ) (zL : O → V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ o a, sh.hX a ⬝ᵥ zL o = 0) {D : ℕ}
    (hD : ∀ o, ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL o ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x)
    {N : ℕ} (hN : (N - 1) * max 1 (sh.W / 2) < D) :
    (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).DistGE N :=
  distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
    (fun o => ⟨zL o, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL o a,
      fun x hx hz => hD o x (fun b => by
        have h := hx b (mem_univ _)
        erw [ofSched_hZ] at h
        exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b) hN

/-- **A circuit-level threshold for every CSS code and every check schedule.** Let the checks of
the schedule `sh` be orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ`
`Z`-check slots, and let `zL` be a `Z`-logical commuting with the `X`-checks such that every `x`
commuting with the `Z`-checks and with odd overlap with `zL` has weight at least `D`. For the
`(T + 1)`-round `Z`-memory with the fixed schedule, every comparison kept and the final readout
parity of `zL` as observable, there is one reference syndrome `d₀` for which, on every input
stabilized by the `Z`-checks, below threshold, the minimum-weight decoder reaches the Born law up to
`|faults| / (e Δ) · (2 e Δ)^N p^⌈N/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)` for every `N ≥ 1` with
`(N - 1) max(1, ⌊W/2⌋) < D`. No geometric input is needed: the circuit distance comes from
`distGE_hook`. -/
theorem ofSched_threshold (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      ∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T))
              (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdist := distGE_ofSched sh T (fun _ : Unit => zL) horth (fun _ => hzL) (fun _ => hD) hN
  obtain ⟨d₀, hup, -⟩ := tvR_threshold_depol_logical_ceil (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  have h := hup hψ hnorm hw hp0 hp
  simp only [dReg_obsRow] at h
  exact h

/-- **The `X`-basis threshold for every CSS code and every check schedule.** Let the checks of the
schedule `sh` be orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check
slots, and let `zL` be a `Z`-logical commuting with the `X`-checks such that every `x` commuting
with the `Z`-checks and with odd overlap with `zL` has weight at least `D`. For the `(T + 1)`-round
`X`-memory (the Hadamard conjugate) with the fixed schedule, every comparison kept and the final
readout parity of `zL` as observable, there is one reference syndrome `d₀` for which, on every input
stabilized by the conjugated checks, below threshold, every minimum-weight decoder reaches the Born
law up to `|faults| / (e Δ) · (2 e Δ)^N p^⌈N/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)` for every `N ≥ 1` with
`(N - 1) max(1, ⌊W/2⌋) < D`. No geometric input is needed: the circuit distance comes from
`distGE_hook`. -/
theorem ofSchedX_threshold (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    {dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
      (faultModelHT (TSched.ofSched sh T)))} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      ∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
              (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelHT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdist := distGE_ofSched sh T (fun _ : Unit => zL) horth (fun _ => hzL) (fun _ => hD) hN
  obtain ⟨d₀, hup, -⟩ := tvRH_threshold_depol_logical_ceil (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist
    hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  have h := hup hψ hnorm hw hp0 hp
  simp only [dReg_obsRow] at h
  exact h

/-- **Linear-in-rounds lower bound for every CSS code and schedule.** As `ofSched_threshold`, now
for any minimum-weight decoder `dec`, and the same reference syndrome also gives the lower bound for
every decoder: if `X` commutes with the `Z`-checks and has odd overlap with `zL`, then on the
logical `|0⟩` input under depolarizing noise of strength `p ∈ [0, 1]` the decoded law is at least
`(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T + 1)) / 2` away from the Born law, for every `k` with
`|X| ≤ 2k ≤ 2|X|`. -/
theorem ofSched_rounds (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    {dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL))
        {X : Finset V}, (∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) →
        zL ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
                (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                  (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
                (depolWeight sh T p))
              (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  have hdist := distGE_ofSched sh T (fun _ : Unit => zL) horth (fun _ => hzL) (fun _ => hD) hN
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' X hXZ hXo k hk hkX p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' (X := X) (fun _ b => by erw [ofSched_hZ]; exact hXZ b)
      (fun _ _ => by rw [dReg_obsRow, dReg_obsRow]) (o₁ := ()) (by rw [dReg_obsRow]; exact hXo)
      hk hkX hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

/-- **Linear-in-rounds lower bound for the `X`-memory of every CSS code and schedule.** As
`ofSchedX_threshold`, now for any minimum-weight decoder `dec`, and the same reference syndrome also
gives the lower bound for every decoder: if `X` commutes with the `Z`-checks and has odd overlap
with `zL`, then on the logical `|+⟩` input under depolarizing noise of strength `p ∈ [0, 1]` the
decoded law is at least `(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T + 1)) / 2` away from the Born
law, for every `k` with `|X| ≤ 2k ≤ 2|X|`. -/
theorem ofSchedX_rounds (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    {dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
      (faultModelHT (TSched.ofSched sh T)))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
              (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelHT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
      (faultModelHT (TSched.ofSched sh T))))
        {X : Finset V}, (∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) →
        zL ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
                (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelHT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (plusInput sh T)
                  (star (plusInput sh T)))
                (depolWeight sh T p))
              (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (plusInput sh T))) := by
  have hdist := distGE_ofSched sh T (fun _ : Unit => zL) horth (fun _ => hzL) (fun _ => hD) hN
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_rounds (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' X hXZ hXo k hk hkX p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' (X := X) (fun _ b => by erw [ofSched_hZ]; exact hXZ b)
      (fun _ _ => by rw [dReg_obsRow, dReg_obsRow]) (o₁ := ()) (by rw [dReg_obsRow]; exact hXo)
      hk hkX hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

end TVExtraction
