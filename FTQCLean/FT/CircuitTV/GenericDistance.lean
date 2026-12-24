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

* `TVExtraction.finFlip_shape`: a fault mechanism flips an upper interval of the slots of one
  `X`-check, or at most one data qubit.
* `TVExtraction.finFlip_support`: a fault mechanism flips at most `max(1, W)` final readouts.
* `TVExtraction.distGE_generic`: the circuit distance is at least `D / max(1, W)`.
* `TVExtraction.finFlip_hook`: up to an `X`-check, at most `max(1, ⌊W/2⌋)` final readouts.
* `TVExtraction.distGE_hook`: the circuit distance is at least `D / max(1, ⌊W/2⌋)`.
* `TVExtraction.distGE_ofSched`: the same for a fixed schedule with every comparison kept.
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

/-! ### The flips of a fault mechanism

A fault on the ancilla of an `X`-check flips the final readouts of an upper interval of its slots.
Adding the check itself, a stabilizer, flips the complementary slots instead, so up to the check a
single fault flips at most `max(1, ⌊W/2⌋)` final readouts. -/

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

/-- The upper slots `k' ≥ j` of a check. -/
def upSlots (W j : ℕ) : Finset (Fin W) := univ.filter fun k' => j ≤ k'.val

/-- The final-readout flips of an ancilla fault on an `X`-check gate. -/
theorem finFlip_xg_eq (r : Fin (T + 1)) (a : Fin S.sh.nX) (k : Fin S.sh.W)
    (τa τq : Option SinglePauliType) :
    finFlip (S := S) (.xg r a k τa τq) = slotVec S r a
      ((if oxBit τa = 1 then upSlots S.sh.W (k.val + 1) else ∅) ∪
        (if oxBit τq = 1 then ({k} : Finset (Fin S.sh.W)) else ∅)) := by
  have hL : (univ.filter fun k' => code (Sum.inl (r, Sum.inl (a, k))) + 1 ≤
      code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T)) = upSlots S.sh.W (k.val + 1) := by
    ext k'
    simp only [upSlots, mem_filter, mem_univ, true_and, code_round, off_xs]
    omega
  have hdisj : Disjoint (if oxBit τa = 1 then upSlots S.sh.W (k.val + 1) else ∅)
      (if oxBit τq = 1 then ({k} : Finset (Fin S.sh.W)) else ∅) := by
    split_ifs <;> simp [upSlots]
  funext q
  rw [← slotVec_union r a hdisj, ← mul_slotVec, ← mul_slotVec, ← hL, ← mF_dotProduct_flip,
    flip_xg (zSupp_mF q), region_mF, rho_fin_xa q (code_succ_le r _) r a]
  congr 2
  · rw [slotVec, sum_filter]
    simp only [ite_and]
  · rw [slotVec, sum_singleton]
    rcases hk : S.tX r a k with _ | q''
    · simp
    · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
      simp only [Option.some.injEq]

/-- The final-readout flips of a preparation fault on an `X`-check ancilla. -/
theorem finFlip_prepX_eq (r : Fin (T + 1)) (a : Fin S.sh.nX) (τ : SinglePauliType) :
    finFlip (S := S) (.prepX r a τ) =
      slotVec S r a (if xBit τ = 1 then upSlots S.sh.W 0 else ∅) := by
  have hL : (univ.filter fun k' => S.sh.K * r.val ≤
      code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T)) = upSlots S.sh.W 0 := by
    ext k'
    simp only [upSlots, mem_filter, mem_univ, true_and, code_round, off_xs]
    omega
  funext q
  rw [← mul_slotVec, ← hL, ← mF_dotProduct_flip, flip_prepX (zSupp_mF q), region_mF,
    rho_fin_xa q (step_round_le r) r a, slotVec, sum_filter]
  simp only [ite_and]

/-- **The shape of the final-readout flips of a fault mechanism**: an upper interval of the slots
of one `X`-check, or at most one data qubit. -/
theorem finFlip_shape (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (∃ r a j, finFlip μ = slotVec S r a (upSlots S.sh.W j)) ∨
      ∃ A : Finset V, A.card ≤ 1 ∧ ∀ q ∉ A, finFlip μ q = 0 := by
  cases μ with
  | idle r q' τ =>
      refine Or.inr ⟨{q'}, by simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_idle (zSupp_mF q), region_mF,
        rho_fin_dq q (step_round_le r) q', ite_eq_right fun h => hq (by simp [h]), mul_zero]
  | xg r a k τa τq =>
      rw [finFlip_xg_eq]
      rcases F2.eq_zero_or_eq_one (oxBit τa) with h1 | h1 <;>
        rcases F2.eq_zero_or_eq_one (oxBit τq) with h2 | h2
      · refine Or.inr ⟨∅, by simp, fun q _ => ?_⟩
        simp [h1, h2, slotVec]
      · refine Or.inr ⟨(S.tX r a k).toFinset, by cases S.tX r a k <;> simp, fun q hq => ?_⟩
        simp only [h1, h2, zero_ne_one, ite_false, ite_true, empty_union, slotVec, sum_singleton]
        exact ite_eq_right fun h => hq (by simp [h])
      · refine Or.inl ⟨r, a, k.val + 1, ?_⟩
        simp [h1, h2]
      · refine Or.inl ⟨r, a, k.val, ?_⟩
        simp only [h1, h2, ite_true]
        congr 1
        ext k'
        simp only [upSlots, mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        omega
  | zg r b k τq τb =>
      refine Or.inr ⟨(S.tZ r b k).toFinset, by cases S.tZ r b k <;> simp, fun q hq => ?_⟩
      rw [← mF_dotProduct_flip, flip_zg (zSupp_mF q), region_mF, rho_fin_zb,
        mul_zero, add_zero]
      rcases hk : S.tZ r b k with _ | q''
      · rw [zAt_none, mul_zero]
      · rw [zAt_some, rho_fin_dq q (code_succ_le r _) q'']
        rw [ite_eq_right fun h => hq (by simp [hk, h]), mul_zero]
  | prepX r a τ =>
      rw [finFlip_prepX_eq]
      rcases F2.eq_zero_or_eq_one (xBit τ) with h | h
      · refine Or.inr ⟨∅, by simp, fun q _ => ?_⟩
        simp [h, slotVec]
      · exact Or.inl ⟨r, a, 0, by simp [h]⟩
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

/-- **A fault mechanism flips at most `max(1, W)` final readouts**: the data qubit it acts on, or
the data qubits of the slots of an `X`-check whose ancilla it hits. -/
theorem finFlip_support (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ∃ A : Finset V, A.card ≤ max 1 S.sh.W ∧ ∀ q ∉ A, finFlip μ q = 0 := by
  rcases finFlip_shape μ with ⟨r, a, j, h⟩ | ⟨A, hA, h0⟩
  · obtain ⟨A, hA, h0⟩ := slotVec_support r a (upSlots S.sh.W j)
    exact ⟨A, (hA.trans (card_finset_fin_le _)).trans (le_max_right _ _), fun q hq => by
      rw [h]; exact h0 q hq⟩
  · exact ⟨A, hA.trans (le_max_left _ _), h0⟩

/-- **Up to an `X`-check, a fault mechanism flips at most `max(1, ⌊W/2⌋)` final readouts.** -/
theorem finFlip_hook (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ∃ s : V → F2, (s = 0 ∨ ∃ r a, s = S.hX r a) ∧
      ∃ A : Finset V, A.card ≤ max 1 (S.sh.W / 2) ∧ ∀ q ∉ A, finFlip μ q + s q = 0 := by
  rcases finFlip_shape μ with ⟨r, a, j, hP⟩ | ⟨A, hA, h0⟩
  · obtain ⟨c, A, hA, h0⟩ := slotVec_reduce r a (upSlots S.sh.W j)
    refine ⟨fun q => c * S.hX r a q, ?_, A, hA.trans (le_max_right _ _), fun q hq => ?_⟩
    · rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · left; funext q; simp
      · right; exact ⟨r, a, funext fun q => one_mul _⟩
    · rw [hP]; exact h0 q hq
  · exact ⟨0, Or.inl rfl, A, hA.trans (le_max_left _ _), fun q hq => by simp [h0 q hq]⟩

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

omit [DecidableEq V] in
/-- A sum of `|f|` patterns, each on at most `m` qubits, has weight at most `|f| m`. -/
theorem le_hammingNorm_of_sum {ι : Type} [Fintype ι] {f : ι → F2} {g : ι → V → F2} {x : V → F2}
    (hx : ∀ q, x q = ∑ μ, f μ * g μ q) {m D N : ℕ}
    (hg : ∀ μ, ∃ A : Finset V, A.card ≤ m ∧ ∀ q ∉ A, g μ q = 0) (hD : D ≤ hammingNorm x)
    (hN : (N - 1) * m < D) : N ≤ hammingNorm f := by
  classical
  choose A hAc hA0 using hg
  have hsub : (univ.filter fun q => x q ≠ 0) ⊆ (univ.filter fun μ => f μ ≠ 0).biUnion A := by
    intro q hq
    rw [mem_filter, hx] at hq
    obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero hq.2
    refine mem_biUnion.2 ⟨μ, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hμ⟩, ?_⟩
    by_contra hqA
    exact right_ne_zero_of_mul hμ (hA0 μ q hqA)
  have hcard : hammingNorm x ≤ hammingNorm f * m :=
    (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun μ _ => hAc μ)
  by_contra hlt
  have h2 := Nat.mul_le_mul_right m (show hammingNorm f ≤ N - 1 by omega)
  omega

/-- **The final-readout flips of an undetectable logical fault set form a logical operator.** Let
every comparison of the checks `b ∈ Zs` be kept and let `f` be a logical of the detector error
model, with `s μ` a pattern commuting with the last-round supports of these checks for every
mechanism `μ`. Then `f` flips an observable `o`; if `W o` is the final readout parity `z` and every
`s μ` commutes with `z`, the sum of the patterns `finFlip μ + s μ` over `f` commutes with the checks
of `Zs` and has odd overlap with `z`. -/
theorem exists_reduced_logical (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (Zs : Finset (Fin S.sh.nZ))
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) {f : Mech V S.sh.nX S.sh.nZ S.sh.W T → F2}
    (hf : (memDemTM S E W).IsLogical f) (s : Mech V S.sh.nX S.sh.nZ S.sh.W T → V → F2)
    (hsZ : ∀ μ, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ s μ = 0) :
    ∃ o, ∀ z : V → F2, W o = obsRow z → (∀ μ, z ⬝ᵥ s μ = 0) →
      ∃ x : V → F2, (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0) ∧ z ⬝ᵥ x ≠ 0 ∧
        ∀ q, x q = ∑ μ, f μ * (finFlip μ q + s μ q) := by
  obtain ⟨hH, hL⟩ := hf
  have hx : ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ finPart (mVec f) = 0 := by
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
  have hadd : ∀ v : V → F2, (∀ μ, v ⬝ᵥ s μ = 0) →
      v ⬝ᵥ (finPart (mVec f) + ∑ μ, f μ • s μ) = v ⬝ᵥ finPart (mVec f) := fun v hv => by
    rw [dotProduct_add, dotProduct_sum,
      sum_eq_zero fun μ _ => by rw [dotProduct_smul, hv μ, smul_zero], add_zero]
  refine ⟨o, fun z hzW hzs => ⟨finPart (mVec f) + ∑ μ, f μ • s μ,
    fun b hb => (hadd _ fun μ => hsZ μ b hb).trans (hx b hb), ?_, fun q => ?_⟩⟩
  · rwa [hadd z hzs, ← obsRow_dotProduct, ← hzW]
  · rw [Pi.add_apply, finPart_mVec, Finset.sum_apply, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_add]

/-- A pattern that is zero or an `X`-check commutes with every `v` commuting with the checks. -/
theorem dotProduct_eq_zero_of_check {v s : V → F2} (hs : s = 0 ∨ ∃ r a, s = S.hX r a)
    (hv : ∀ r a, v ⬝ᵥ S.hX r a = 0) : v ⬝ᵥ s = 0 := by
  rcases hs with rfl | ⟨r, a, rfl⟩
  · exact dotProduct_zero _
  · exact hv r a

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
  intro f hf
  obtain ⟨o, ho⟩ := exists_reduced_logical E W Zs hZs hf (fun _ => 0)
    fun _ _ _ => dotProduct_zero _
  obtain ⟨z, hzW, hz⟩ := hW o
  obtain ⟨x, hx, hxz, hxq⟩ := ho z hzW fun _ => dotProduct_zero _
  exact le_hammingNorm_of_sum (fun q => (hxq q).trans (by simp only [Pi.zero_apply, add_zero]))
    finFlip_support (hz x hx hxz) hN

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
  intro f hf
  choose s hs hsA using finFlip_hook (S := S)
  obtain ⟨o, ho⟩ := exists_reduced_logical E W Zs hZs hf s fun μ b hb =>
    dotProduct_eq_zero_of_check (hs μ) fun r a => hXZ r a b hb
  obtain ⟨z, hzW, hzX, hz⟩ := hW o
  obtain ⟨x, hx, hxz, hxq⟩ := ho z hzW fun μ => dotProduct_eq_zero_of_check (hs μ) hzX
  exact le_hammingNorm_of_sum hxq hsA (hz x hx hxz) hN

/-! ### Fixed schedules -/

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

/-- **The circuit distance of a fixed schedule.** Let the checks of the schedule `sh` be orthogonal
and let the `Z`-logicals `zL o` commute with the `X`-checks, such that every `x` commuting with the
`Z`-checks and with odd overlap with some `zL o` has weight at least `D`. With every comparison kept
and the final readout parities of all `zL o` as observables, the detector error model has distance
at least every `N` with `(N - 1) max(1, ⌊W/2⌋) < D`. -/
theorem distGE_ofSched (sh : Sched V) (T : ℕ) (zL : O → V → F2)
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

end TVExtraction
