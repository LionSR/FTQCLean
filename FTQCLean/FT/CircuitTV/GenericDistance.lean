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
with `ofSched_rounds` (`FT/CircuitTV/HookLower.lean`) it gives a threshold for every LDPC code
family.

## Main results

* `TVExtraction.finFlip_cases`: a fault mechanism flips the final readouts of a set of slots of one
  `X`-check, or at most one.
* `TVExtraction.distGE_of_flips`: the circuit distance from the final flips of single faults.
* `TVExtraction.distGE_generic`: the circuit distance is at least `D / max(1, W)`.
* `TVExtraction.finFlip_hook`: up to an `X`-check, at most `max(1, ⌊W/2⌋)` final readouts.
* `TVExtraction.distGE_hook`: the circuit distance is at least `D / max(1, ⌊W/2⌋)`.
* `TVExtraction.distGE_ofSched`: the same for a fixed schedule: at least `N` for every `N` with
  `(N - 1) max(1, ⌊W/2⌋) < D`.
* `TVExtraction.distGE_ofSched_cuts`: the circuit distance of a fixed schedule from disjoint
  representatives of the logical that no hook meets twice.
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

/-- **The circuit distance from the final flips of single faults.** Let every comparison of the
checks `b ∈ Zs` be kept, and let the observables be final readout parities `z o` such that every `x`
commuting with the last-round supports of the checks of `Zs` and with odd overlap with some `z o`
has weight at least `D`. If every mechanism `μ`, up to a vector `s μ` that commutes with these
checks and with the `z o`, flips at most `K` final readouts, then the distance is at least every `N`
with `(N - 1) K < D`: the flips of an undetected logical fault add up to such an `x`. -/
theorem distGE_of_flips (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (Zs : Finset (Fin S.sh.nZ))
    (hZs : ∀ b ∈ Zs, ∀ t, (t, b) ∉ E) {z : O → V → F2} (hW : ∀ o, W o = obsRow (z o)) {D : ℕ}
    (hz : ∀ o, ∀ x : V → F2, (∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0) → z o ⬝ᵥ x ≠ 0 →
      D ≤ hammingNorm x)
    {s : Mech V S.sh.nX S.sh.nZ S.sh.W T → V → F2}
    (hsZ : ∀ μ, ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ s μ = 0) (hsz : ∀ μ o, z o ⬝ᵥ s μ = 0) {K : ℕ}
    (hs : ∀ μ, ∃ A : Finset V, A.card ≤ K ∧ ∀ q ∉ A, finFlip μ q + s μ q = 0)
    {N : ℕ} (hN : (N - 1) * K < D) : (memDemTM S E W).DistGE N := by
  intro f ⟨hH, hL⟩
  choose A hAc hA0 using hs
  set x : V → F2 := finPart (mVec f) + ∑ μ, f μ • s μ with hxdef
  have hx : ∀ b ∈ Zs, S.hZ (Fin.last T) b ⬝ᵥ x = 0 := by
    intro b hb
    have h0 : ∑ t : Fin (T + 2), (detRow (t, b) : Fin (circT S).numMeas → F2) ⬝ᵥ mVec f = 0 := by
      refine sum_eq_zero fun t _ => ?_
      have h := congrFun hH (t, b)
      rw [H_mulVec_eq] at h
      simpa [detRowE, hZs b hb t] using h
    rw [← sum_dotProduct, sum_detRow_all, obsRow_dotProduct] at h0
    rw [hxdef, dotProduct_add, dotProduct_sum, h0, zero_add]
    exact sum_eq_zero fun μ _ => by rw [dotProduct_smul, hsZ μ b hb, smul_zero]
  obtain ⟨o, ho⟩ : ∃ o, W o ⬝ᵥ mVec f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (by rw [L_mulVec_eq]; exact funext hcon)
  have hD := hz o x hx (by
    rw [hxdef, dotProduct_add, dotProduct_sum,
      sum_eq_zero fun μ _ => by rw [dotProduct_smul, hsz μ, smul_zero], add_zero,
      ← obsRow_dotProduct, ← hW]
    exact ho)
  have hxq : ∀ q, x q = ∑ μ, f μ * (finFlip μ q + s μ q) := fun q => by
    simp only [hxdef, Pi.add_apply, finPart_mVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, sum_add_distrib]
  have hsub : (univ.filter fun q => x q ≠ 0) ⊆ (univ.filter fun μ => f μ ≠ 0).biUnion A := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and, hxq] at hq
    obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero hq
    refine mem_biUnion.2 ⟨μ, mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul hμ⟩, ?_⟩
    by_contra hqA
    exact right_ne_zero_of_mul hμ (hA0 μ q hqA)
  have hcard : hammingNorm x ≤ hammingNorm f * K :=
    (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun μ _ => hAc μ)
  by_contra hlt
  push Not at hlt
  have h2 := Nat.mul_le_mul_right K (show hammingNorm f ≤ N - 1 by omega)
  omega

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
  choose z hzW hz using hW
  refine distGE_of_flips E W Zs hZs hzW hz (s := fun _ => 0) (fun _ _ _ => dotProduct_zero _)
    (fun _ _ => dotProduct_zero _) (fun μ => ?_) hN
  rcases finFlip_cases μ with ⟨r, a, P, hP⟩ | ⟨A, hA, h0⟩
  · obtain ⟨A, hA, h0⟩ := slotVec_support r a P
    refine ⟨A, (hA.trans (card_finset_fin_le P)).trans (le_max_right _ _), fun q hq => ?_⟩
    rw [hP, h0 q hq, Pi.zero_apply, add_zero]
  · exact ⟨A, hA.trans (le_max_left _ _), fun q hq => by rw [h0 q hq, Pi.zero_apply, add_zero]⟩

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
  choose z hzW hzX hz using hW
  choose s hs hA using finFlip_hook (S := S)
  refine distGE_of_flips E W Zs hZs hzW hz (s := s) (fun μ b hb => ?_) (fun μ o => ?_) hA hN <;>
    rcases hs μ with h | ⟨r, a, h⟩ <;> rw [h]
  · exact dotProduct_zero _
  · exact hXZ r a b hb
  · exact dotProduct_zero _
  · exact hzX o r a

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

/-- **The circuit distance of a fixed schedule from cuts.** Let `z i = zL + Σ_b λ i b · hZ b` for
`i < D` be representatives of the `Z`-logical `zL` with disjoint supports, such that every fault on
a `CNOT` of an `X`-check flips the parity of at most one of them. Then the circuit distance is at
least `D`. -/
theorem distGE_ofSched_cuts (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (z : Fin D → V → F2) (lam : Fin D → Fin sh.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • sh.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip sh (z i) a k u v ≠ 0 →
      hookFlip sh (z j) a k u v ≠ 0 → i = j) :
    (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D := by
  have hzX : ∀ i a, sh.hX a ⬝ᵥ z i = 0 := fun i a => by
    rw [hz, dotProduct_add, hzL, zero_add, dotProduct_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [dotProduct_smul, horth, smul_zero]
  exact distGE_memDemTM _ _ fun _ => distGE_memDemT_readout (S := TSched.ofSched sh T) ∅ zL z lam hz
    (fun _ c hc => absurd hc (Finset.notMem_empty c)) hdisj (fun _ => hhook) fun i _ => hzX i

end TVExtraction
