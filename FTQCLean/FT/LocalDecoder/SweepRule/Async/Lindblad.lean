/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.ContinuousTime

/-!
# A quantum memory with a time-independent local master equation: Toom's rule in four dimensions

`toom_memory` is the theorem, `weight_bound` the passage from small steps to continuous time.
-/

open Finset hiding restrict
open ConstantOverheadTeleport SweepRule.SmallSteps SweepRule.MasterEquation BoundMagic
open Filter Topology
open scoped Matrix ComplexOrder

namespace SweepRule.Dim

variable {L T : ℕ} [NeZero L]

instance : Fintype (Symp (Face L) F2) := Pi.instFintype
instance : DecidableEq (Ev L) := instDecidableEqSum

/-! ### The law of the clocks and of the errors in one sector -/

/-- Clocks and noise are independent. -/
theorem sum_split {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (r : Fin T × (α ⊕ β) → ℝ) (G : Finset (Fin T × α) → Finset (Fin T × β) → ℝ) :
    ∑ Ω, faultWeight r Ω * G (restrict (fun l => (l.1, .inl l.2)) Ω)
      (restrict (fun l => (l.1, .inr l.2)) Ω) = ∑ Ψ, ∑ Φ,
        faultWeight (fun l => r (l.1, .inl l.2)) Φ * faultWeight (fun l => r (l.1, .inr l.2)) Ψ *
          G Φ Ψ := by
  classical
  rw [← Fintype.sum_prod_type_right (fun z : Finset (Fin T × α) × Finset (Fin T × β) =>
    faultWeight (fun l => r (l.1, .inl l.2)) z.1 * faultWeight (fun l => r (l.1, .inr l.2)) z.2 *
      G z.1 z.2)]
  refine sum_nbij' (fun Ω => (restrict (fun l => (l.1, .inl l.2)) Ω,
    restrict (fun l => (l.1, .inr l.2)) Ω)) (fun z => univ.filter fun l =>
      Sum.elim (fun a => (l.1, a) ∈ z.1) (fun b => (l.1, b) ∈ z.2) l.2) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun Ω _ => ?_) (fun z _ => ?_) fun Ω _ => ?_
  · ext ⟨t, a | b⟩ <;> simp [mem_restrict]
  · refine Prod.ext ?_ ?_ <;> ext l <;> simp [mem_restrict]
  · congr 1
    simp only [faultWeight_eq_prod, Fintype.prod_prod_type, Fintype.prod_sum_type,
      prod_mul_distrib, mem_restrict]

/-- The errors of one sector are local stochastic. -/
theorem isLocalStochastic_noi (b : Bool) {r : Fin T × (Cell 4 L × Bool × Bool) → ℝ}
    (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1) {p : ℝ}
    (hp : ∀ t c, ∑ k : Bool × Bool with (if b then k.2 else k.1) = true, r (t, c, k) ≤ p) :
    IsLocalStochastic (fiberWeight (noi b) (faultWeight r)) (fun _ : Loc T 4 L => p) where
  nonneg := fiberWeight_nonneg (faultWeight_nonneg h0 h1)
  sum_eq_one := by rw [sum_fiberWeight, sum_faultWeight]
  sum_superset_le S := by
    classical
    rw [sum_fiberWeight_filter]
    refine ((isLocalStochastic_faultWeight h0 h1).sum_le_prod_of_disjoint_witness S (fun l =>
      (univ.filter fun k : Bool × Bool => (if b then k.2 else k.1) = true).image fun k =>
        {(l.1, side b l.2, k)}) _ fun Ω hΩ => ?_).trans (prod_le_prod₀ (fun l _ =>
          sum_nonneg fun _ _ => prod_nonneg fun _ _ => h0 _) fun l _ => ?_)
    · have h2 : ∀ l : Loc T 4 L, ∃ k : Bool × Bool, l ∈ S →
          (if b then k.2 else k.1) ∧ (l.1, side b l.2, k) ∈ Ω := fun l => by
        by_cases hl : l ∈ S
        · obtain ⟨k, hk⟩ := (mem_filter.1 (hΩ hl)).2
          exact ⟨k, fun _ => hk⟩
        · exact ⟨(false, false), fun h => absurd h hl⟩
      choose k hk using h2
      refine ⟨fun l => {(l.1, side b l.2, k l)}, fun l hl => ⟨mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ _, (hk l hl).1⟩), singleton_subset_iff.2 (hk l hl).2⟩,
          fun l _ l' _ hne => disjoint_singleton.2 fun h => hne ?_⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by rw [← side_side b l.2, h.2.1, side_side])
    · rw [sum_image fun k _ k' _ h => by simpa using h]
      simpa using hp l.1 (side b l.2)

open Classical in
/-- **The failure of one sector** in `T` small steps. -/
theorem sum_fail_le (b : Bool) {r : Fin T × Ev L → ℝ} (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1)
    {q p β : ℝ} (hq : ∀ t z, r (t, .inl z) = q) (hp : ∀ t c,
      ∑ k : Bool × Bool with (if b then k.2 else k.1) = true, r (t, .inr (c, k)) ≤ p)
    (hβ : ∀ P : Finset (Loc T 4 L) → ℝ, IsLocalStochastic P (fun _ => p) →
      ∑ ω : Finset (Act T 4 L) × Finset (Loc T 4 L) with ¬ Decoded ω.1 ω.2 T,
        faultWeight (fun _ => q) ω.1 * P ω.2 ≤ β) :
    ∑ Ω, faultWeight r Ω * (if Decoded (restrict (clk b) Ω)
      (noi b (restrict (fun l => (l.1, .inr l.2)) Ω)) T then 0 else 1) ≤ β := by
  let f : Loc T 4 L ↪ Fin T × (Bool × Cell 4 L) := ⟨fun l => (l.1, b, side b l.2), fun l l' h => by
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 (by rw [← side_side b l.2, h.2, side_side])⟩
  let G : Finset (Loc T 4 L) → Finset (Loc T 4 L) → ℝ := fun Φ Ψ =>
    if Decoded Φ Ψ T then 0 else 1
  have h2 := sum_split r fun Φ Ψ => G (univ.filter fun l => f l ∈ Φ) (noi b Ψ)
  refine (le_of_eq ?_).trans (hβ _ (isLocalStochastic_noi b (r := fun l => r (l.1, .inr l.2))
    (fun _ => h0 _) (fun _ => h1 _) hp))
  refine Eq.trans (sum_congr rfl fun Ω _ => ?_) (h2.trans ?_)
  · have h3 : (univ.filter fun l => f l ∈ restrict (fun l => (l.1, .inl l.2)) Ω) =
        restrict (clk b) Ω := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_restrict]
      rfl
    refine congrArg (faultWeight r Ω * ·) (Eq.symm ?_)
    convert congrArg (fun X => G X (noi b (restrict (fun l => (l.1, .inr l.2)) Ω))) h3
  · have h3 : ∀ Ψ, ∑ Φ, faultWeight (fun l : Fin T × (Bool × Cell 4 L) => r (l.1, .inl l.2)) Φ *
        faultWeight (fun l => r (l.1, .inr l.2)) Ψ * G (univ.filter fun l => f l ∈ Φ) (noi b Ψ) =
        faultWeight (fun l => r (l.1, .inr l.2)) Ψ *
          ∑ Φ, faultWeight (fun _ : Loc T 4 L => q) Φ * G Φ (noi b Ψ) := fun Ψ => by
      have h4 := sum_faultWeight_comp f (fun l => r (l.1, .inl l.2)) fun Φ => G Φ (noi b Ψ)
      rw [show (fun l => r (l.1, .inl l.2)) ∘ f = fun _ => q from funext fun l => hq _ _] at h4
      rw [← h4, mul_sum]
      exact sum_congr rfl fun Φ _ => by
        rw [mul_comm (faultWeight _ Φ), mul_assoc]
        congr!
    rw [sum_congr rfl fun Ψ _ => h3 Ψ, ← sum_fiberWeight_mul (noi b) _ fun Ψ =>
      ∑ Φ, faultWeight (fun _ : Loc T 4 L => q) Φ * G Φ Ψ, sum_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun Ψ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h : Decoded Φ Ψ T <;> simp [G, h, mul_comm]

/-! ### Rounds without noise -/

/-- Without noise nothing happens to the state without errors. -/
theorem stepOp_clean {r : Ev L → ℝ} (hr : ∀ z, r (.inr z) = 0) :
    stepOp evStep r (Pi.single 0 1) = Pi.single (0 : Symp (Face L) F2) 1 := by
  classical
  have h1 : ∀ Φ, faultWeight r Φ • push (evStep Φ) (Pi.single 0 1) =
      faultWeight r Φ • Pi.single (0 : Symp (Face L) F2) 1 := by
    intro Φ
    by_cases h : ∃ z, .inr z ∈ Φ
    · obtain ⟨z, hz⟩ := h
      rw [faultWeight, prod_eq_zero hz (hr z), zero_mul, zero_smul, zero_smul]
    · push Not at h
      have h2 : evStep Φ 0 = 0 := sec_injective fun b => by
        rw [sec_evStep, map_zero]
        funext ⟨v, S⟩
        have h3 : ∀ c : Cell 4 L, ¬ ∃ k : Bool × Bool, (if b then k.2 else k.1) ∧
          .inr (side b c, k) ∈ Φ := fun c ⟨k, _, hk⟩ => h _ hk
        have h4 : (fun _ : Cell 4 L => (0 : F2)) = 0 := rfl
        simp only [secStep, next, h3, and_false, ite_false, h4, add_zero, boundary_zero,
          correction, asyncRule, toomRule, Pi.zero_apply, Pi.add_apply, zero_add]
        split_ifs with h5 h6
        · obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #S by have : #S = 2 := h5; omega)
          exact prod_eq_zero hi rfl
        all_goals rfl
      congr 1
      funext a
      rw [push_apply, sum_eq_single 0 (fun a' _ ha' => by simp [ha']) (by simp), h2]
      simp [Pi.single_apply, eq_comm]
  simp only [stepOp, _root_.sum_apply, _root_.smul_apply, h1, ← sum_smul, sum_faultWeight, one_smul]

/-! ### Decoded errors act trivially -/

omit [NeZero L] in
/-- The boundary and the dual lattice. -/
theorem boundary_single_dual (c f : Cell 4 L) : boundary (Pi.single c 1) f =
    boundary (Pi.single (dualCell f) 1) (dualCell c) := by
  obtain ⟨w, U⟩ := c
  obtain ⟨v, S⟩ := f
  have h1 : ∀ (g : Fin 4 → F2) (A : Finset (Fin 4)), ∑ i ∈ A, g i = ∑ i, if i ∈ A then g i else 0 :=
    fun g A => by simp
  simp only [boundary, dualCell]
  rw [h1 _ Sᶜ, h1 _ Uᶜᶜ]
  refine sum_congr rfl fun i _ => ?_
  have h2 : (i ∈ Sᶜ ∧ insert i S = U) ↔ (i ∈ Uᶜᶜ ∧ insert i Uᶜ = Sᶜ) := by
    simp only [compl_compl, mem_compl, Finset.ext_iff, mem_insert]
    refine ⟨fun ⟨h, h'⟩ => ⟨(h' i).1 (.inl rfl), fun j => ?_⟩,
      fun ⟨h, h'⟩ => ⟨(h' i).1 (.inl rfl), fun j => ?_⟩⟩
    all_goals
      have := h' j
      by_cases hj : j = i
      · simp_all
      · simp only [hj, false_or] at this ⊢
        tauto
  have h3 : v = w ↔ -w = -v := by rw [neg_inj, eq_comm]
  have h4 : v - e i = w ↔ -w - e i = -v := by
    constructor <;> intro h
    · rw [← h]; abel
    · rw [← neg_neg v, ← h]; abel
  have h5 : ∀ p t x y : Prop, open Classical in (if p then (if x ∧ t then 1 else 0) +
      (if y ∧ t then 1 else 0) else (0 : F2)) =
        if p ∧ t then (if x then 1 else 0) + (if y then 1 else 0) else 0 := fun p t x y => by
    split_ifs <;> first | rfl | (exfalso; tauto)
  simp only [Pi.single_apply, Prod.mk.injEq]
  classical
  convert (h5 _ _ _ _).trans (Eq.trans ?_ (h5 _ _ _ _).symm) using 1
  · congr!
  · congr!
  · simp only [h2, h3, h4]
    congr!

/-- The checks do not change the code state. -/
theorem err_boundary {ρ : QubitOp (Face L)} (hρ : ρᴴ = ρ) (h : ∀ z, pauli (check z) * ρ = ρ)
    (b : Bool)
    {E : Cell 4 L → F2} (hE : E ∈ boundaries 4 L) : err ρ (lift b E) = ρ := by
  classical
  have hadd : ∀ E E' : Cell 4 L → F2, lift b (E + E') = lift b E + lift b E' := fun E E' => by
    cases b <;> apply Symp.ext_xz <;> funext f <;> simp [lift]
  have h0 : err ρ (lift b 0) = ρ := by
    have h1 : lift b (0 : Cell 4 L → F2) = 0 := by
      cases b <;> apply Symp.ext_xz <;> funext f <;> rfl
    rw [h1, err, pauli, Pauli.herm_zero, map_one, Matrix.one_mul, Matrix.mul_one]
  have hc : ∀ c, err ρ (lift b (boundary (Pi.single c 1))) = ρ := fun c => by
    have h1 : lift b (boundary (Pi.single c 1)) = check (!b, dualCell c) := by
      cases b
      · refine Symp.ext_xz (by simp [lift, check]) (funext fun f => ?_)
        exact boundary_single_dual c f
      · refine Symp.ext_xz (funext fun f => ?_) (by simp [lift, check])
        exact (boundary_single_dual c (dualCell f)).trans (by rw [dualCell_dualCell]; rfl)
    rw [h1, err, h, ← hρ, ← conjTranspose_pauli, ← Matrix.conjTranspose_mul, hρ, h, hρ]
  obtain ⟨C, -, rfl⟩ := hE
  have hC : C = ∑ c with C c = 1, Pi.single c 1 := by
    funext c'
    rw [sum_apply', sum_filter, sum_eq_single c' (fun c _ hc' => by
      rw [Pi.single_eq_of_ne hc'.symm, ite_self]) (by simp)]
    rcases _root_.F2.eq_zero_or_eq_one (C c') with h1 | h1 <;> simp [h1]
  rw [hC]
  induction (univ.filter fun c => C c = 1) using Finset.induction_on with
  | empty => rw [sum_empty, boundary_zero, h0]
  | insert c s hc' ih => rw [sum_insert hc', boundary_add, hadd, err_add, ih, hc]

/-- **The recovery**: measure all checks, without errors, and apply the correction of `decoder` in
both sectors. -/
noncomputable def toomRecovery : QubitOp (Face L) → QubitOp (Face L) := recovery check fun s =>
  lift false (decoder (L / 5) fun c => s (false, c)) +
    lift true (decoder (L / 5) fun c => s (true, c))

theorem decoded_iff {Φ Ψ : Finset (Loc T 4 L)} : Decoded Φ Ψ T ↔ open Classical in
    asyncErrors (active' Φ) (newErrors Ψ) T + decoder (L / 5)
      (boundary (asyncErrors (active' Φ) (newErrors Ψ) T)) ∈ boundaries 4 L := Iff.rfl

theorem isChain_decoder (s : ℕ) (σ : Cell 4 L → F2) : IsChain 2 (decoder s σ) := by
  unfold decoder
  split_ifs with h
  exacts [IsChain.sum _ h.choose_spec.1, fun _ h => absurd rfl h]

/-- The errors that are decoded. -/
def Good (a : Symp (Face L) F2) : Prop := ∀ b, sec b a + decoder (L / 5) (boundary (sec b a)) ∈
  boundaries 4 L

theorem err_good {ρ : QubitOp (Face L)} (hρ : ρᴴ = ρ) (h : ∀ z, pauli (check z) * ρ = ρ)
    {a : Symp (Face L) F2} (ha : Good a) : err ρ
      ((lift false (decoder (L / 5) fun c => Symp.form (check (false, c)) a) +
        lift true (decoder (L / 5) fun c => Symp.form (check (true, c)) a)) + a) = ρ := by
  simp only [form_check]
  set w := _ + a with hw
  have h1 : ∀ b, sec b w ∈ boundaries 4 L := fun b => by
    have h2 := ha b
    rw [hw, map_add, map_add, sec_lift (isChain_decoder _ _), sec_lift (isChain_decoder _ _)]
    cases b <;> simpa [add_comm] using h2
  rw [← lift_sec w, err_add, err_boundary hρ h true (h1 true), err_boundary hρ h false (h1 false)]

/-! ### The limit -/

/-- The weights of the Pauli errors at the time `t`. -/
noncomputable def weight (γ : Cell 4 L → Bool × Bool → ℝ) (t : ℝ) : Symp (Face L) F2 → ℝ :=
  NormedSpace.exp (t • gen evStep (evRate γ)) (Pi.single 0 1)

theorem ite_and_le (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    (if p ∧ q then (0 : ℝ) else 1) ≤ (if p then 0 else 1) + if q then 0 else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

open Classical in
/-- **The weights in continuous time**, from the bound for small steps. -/
theorem weight_bound {γ : Cell 4 L → Bool × Bool → ℝ} (hγ : ∀ c k, 0 ≤ γ c k) {p₀ β : ℝ}
    (hγp : ∀ (b : Bool) c, ∑ k : Bool × Bool with (if b then k.2 else k.1) = true, γ c k ≤ p₀)
    {Δ M : ℕ} {t : ℝ} (ht : 0 < t) (htM : t ≤ M * Δ)
    (hβ : ∀ q > (0 : ℝ), q ≤ 1 / 2 → ∀ P : Finset (Loc (M * ⌈Δ / q⌉₊) 4 L) → ℝ,
      IsLocalStochastic P (fun _ => p₀ * q) → ∑ ω : Finset (Act (M * ⌈Δ / q⌉₊) 4 L) ×
        Finset (Loc (M * ⌈Δ / q⌉₊) 4 L) with ¬ Decoded ω.1 ω.2 (M * ⌈Δ / q⌉₊),
          faultWeight (fun _ => q) ω.1 * P ω.2 ≤ β) :
    (∀ a, 0 ≤ weight γ t a) ∧ ∑ a, weight γ t a = 1 ∧
      ∑ a with ¬ Good a, weight γ t a ≤ 2 * β := by
  let S : ℕ → Symp (Face L) F2 → ℝ := fun n =>
    ((stepOp evStep fun j => t / n * evRate γ j) ^ n) (Pi.single 0 1)
  have hS : ∀ a, Tendsto (fun n => S n a) atTop (𝓝 (weight γ t a)) := by
    have h1 := tendsto_pow_exp (ContinuousLinearMap.norm_id_le)
      (hasDerivAt_stepOp evStep_empty (evRate γ)) (by
        simp only [zero_mul]; exact stepOp_zero evStep_empty) t
    have h2 := ((ContinuousLinearMap.apply ℝ (Symp (Face L) F2 → ℝ)
      (Pi.single 0 1)).continuous.tendsto _).comp h1
    exact tendsto_pi_nhds.1 h2
  have hr0 : ∀ j : Ev L, 0 ≤ evRate γ j := Sum.forall.2 ⟨fun _ => zero_le_one, fun _ => hγ _ _⟩
  have hfin : ∀ᶠ n in atTop, (∀ a, 0 ≤ S n a) ∧ ∑ a, S n a = 1 ∧
      ∑ a, S n a * (if Good a then 0 else 1) ≤ 2 * β := by
    have hq0 : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
    have hq1 : ∀ᶠ n : ℕ in atTop, t / n * (1 + ∑ j, evRate γ j) ≤ 1 :=
      (by simpa using hq0.mul_const (1 + ∑ j, evRate γ j) :
        Tendsto _ _ (𝓝 (0 : ℝ))).eventually_le_const one_pos
    filter_upwards [hq0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hq1,
      eventually_ge_atTop 1] with n h1 h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    set q := t / n with hq
    have hqpos : 0 < q := by positivity
    set T := M * ⌈Δ / q⌉₊ with hT
    have hnT : n ≤ T := by
      have h4 : (n : ℝ) ≤ T := by
        have h5 := mul_le_mul_of_nonneg_left (Nat.le_ceil ((Δ : ℝ) / q)) (M.cast_nonneg (α := ℝ))
        rw [hT, Nat.cast_mul]
        refine le_trans ?_ h5
        rw [← mul_div_assoc, le_div_iff₀ hqpos, hq, mul_div_cancel₀ _ hn.ne']
        exact htM
      exact_mod_cast h4
    -- the noise starts after the first `T - n` rounds
    let R : ℕ → Ev L → ℝ := fun s j => if s < T - n ∧ j.isRight then 0 else q * evRate γ j
    have hlaw0 : ∀ s ≤ T - n, law evStep R 0 s = Pi.single 0 1 := by
      intro s
      induction s with
      | zero => exact fun _ => rfl
      | succ s ih =>
        intro hs
        rw [law, ih (by omega), stepOp_clean fun z => ite_eq_left ⟨by omega, rfl⟩]
    have hlaw : ∀ k, law evStep R 0 (T - n + k) =
        ((stepOp evStep fun j => q * evRate γ j) ^ k) (Pi.single 0 1) := by
      intro k
      induction k with
      | zero => exact hlaw0 _ le_rfl
      | succ k ih =>
        rw [← add_assoc, law, ih, pow_succ', mul_apply_eq_comp]
        congr 2
        exact funext fun j => ite_eq_right fun h => by omega
    have hST : S n = law evStep R 0 T := by
      have h4 := hlaw n
      rw [Nat.sub_add_cancel hnT] at h4
      exact h4.symm
    have hR0 : ∀ s j, 0 ≤ R s j := fun s j => by
      simp only [R]
      split_ifs
      exacts [le_rfl, mul_nonneg hqpos.le (hr0 j)]
    have hR1 : ∀ s j, R s j ≤ 1 := fun s j => by
      simp only [R]
      split_ifs
      · exact zero_le_one
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hqpos.le) h2
        linarith [single_le_sum (fun j _ => hr0 j) (mem_univ j)]
    have hpath := fun g => sum_path evStep R 0 g T
    have hfw : ∀ Φ : Finset (Fin T × Ev L), 0 ≤ faultWeight (fun l => R l.1 l.2) Φ :=
      faultWeight_nonneg (fun _ => hR0 _ _) fun _ => hR1 _ _
    rw [hST]
    refine ⟨fun a => ?_, ?_, ?_⟩
    · have h4 := hpath fun a' => if a' = a then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h4
      rw [← h4]
      exact sum_nonneg fun Φ _ => by split_ifs; exacts [hfw Φ, le_rfl]
    · have h4 := hpath fun _ => 1
      simp only [mul_one, sum_faultWeight] at h4
      exact h4.symm
    · rw [← hpath]
      have h4 := fun b => sum_fail_le b (r := fun l : Fin T × Ev L => R l.1 l.2) (q := q)
        (p := p₀ * q) (β := β) (fun _ => hR0 _ _) (fun _ => hR1 _ _)
        (fun s z => by simp [R, evRate]) (fun s c => by
          have h5 := mul_le_mul_of_nonneg_right (hγp b c) hqpos.le
          refine le_trans ?_ h5
          rw [sum_mul]
          refine sum_le_sum fun k _ => ?_
          simp only [R]
          split_ifs
          · exact mul_nonneg (hγ c k) hqpos.le
          · exact (mul_comm _ _).le) (hβ q hqpos h1)
      refine le_trans ?_ ((add_le_add (h4 false) (h4 true)).trans (two_mul β).ge)
      rw [← sum_add_distrib]
      refine sum_le_sum fun Φ _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hfw Φ)
      have h5 : ∀ b, Decoded (restrict (clk b) Φ)
        (noi b (restrict (fun l => (l.1, .inr l.2)) Φ)) T ↔
          sec b (SmallSteps.run evStep (slice Φ) 0 T) + decoder (L / 5) (boundary
            (sec b (SmallSteps.run evStep (slice Φ) 0 T))) ∈ boundaries 4 L := fun b => by
        rw [sec_run b Φ T, decoded_iff]
        congr!
      have h6 : Good (SmallSteps.run evStep (slice Φ) 0 T) ↔ _ ∧ _ := Bool.forall_bool
      rw [← h5 false, ← h5 true] at h6
      exact (if_congr h6 rfl rfl).le.trans (ite_and_le _ _)
  refine ⟨fun a => ge_of_tendsto (hS a) (hfin.mono fun n h => h.1 a), ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => hS a)
      (tendsto_const_nhds.congr' (hfin.mono fun n h => h.2.1.symm))
  · have h1 := tendsto_finsetSum univ fun a (_ : a ∈ univ) =>
      (hS a).mul_const (if Good a then (0 : ℝ) else 1)
    refine (le_of_eq ?_).trans (le_of_tendsto h1 (hfin.mono fun n h => h.2.2))
    rw [sum_filter]
    exact sum_congr rfl fun a _ => by by_cases h : Good a <;> simp [h]

/-! ### The theorem -/

/-- The time evolution `exp(t 𝓛) ρ`. -/
noncomputable def evolve {ι : Type} [Fintype ι] [DecidableEq ι] (𝓛 : QubitOp ι →ₗ[ℂ] QubitOp ι)
    (t : ℝ)
    (ρ : QubitOp ι) : QubitOp ι :=
  let Λ : ((ι → F2) → (ι → F2) → ℂ) →L[ℂ] ((ι → F2) → (ι → F2) → ℂ) :=
    LinearMap.toContinuousLinearMap 𝓛
  NormedSpace.exp (t • Λ) ρ

/-- `exp(t 𝓛) ρ` solves the master equation. By `solution_eq` it is the only solution for the
generator and the states below. -/
theorem isSolution_evolve {ι : Type} [Fintype ι] [DecidableEq ι] (𝓛 : QubitOp ι →ₗ[ℂ] QubitOp ι)
    (ρ : QubitOp ι) : IsSolution 𝓛 (fun t => evolve 𝓛 t ρ) ∧ evolve 𝓛 0 ρ = ρ := by
  let Λ : ((ι → F2) → (ι → F2) → ℂ) →L[ℂ] ((ι → F2) → (ι → F2) → ℂ) :=
    LinearMap.toContinuousLinearMap 𝓛
  refine ⟨fun t _ x y => ?_, ?_⟩
  · let ρ' : (ι → F2) → (ι → F2) → ℂ := ρ
    have h1 := ((ContinuousLinearMap.apply ℂ ((ι → F2) → (ι → F2) → ℂ)
      ρ').restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Λ t)
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 x) y).hasDerivWithinAt
  · change NormedSpace.exp ((0 : ℝ) • Λ) ρ = ρ
    rw [zero_smul, NormedSpace.exp_zero]
    rfl

/-- **The generator** `𝓛 ρ = ∑_f D[Z_f P_f] ρ + ∑_f D[X_f Q_f] ρ + ∑_f ∑_A γ_(f,A) D[A_f] ρ`,
`D[A] ρ = A ρ A† - ½ (A† A ρ + ρ A† A)`. The projectors `P_f` and `Q_f` are onto the states where
both checks at the forward edges of the face `f` are violated, on the lattice and on the dual
lattice. `A = (true, false), (true, true), (false, true)` stands for `Z, Y, X`. The sum also has
`A = (false, false)` and cells that are not faces; they give `0`, see `toomLindbladian_apply`. -/
noncomputable def toomLindbladian (γ : Cell 4 L → Bool × Bool → ℝ) :
    QubitOp (Face L) →ₗ[ℂ] QubitOp (Face L) :=
  generatorHom evPauli evCond (evRate γ)

/-- On code states the evolution is the mixture of Pauli errors with the weights `weight γ t`. -/
theorem evolve_eq_mix (γ : Cell 4 L → Bool × Bool → ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : QubitOp (Face L)}
    (hρ : ρᴴ = ρ) (hfix : ∀ z, pauli (check z) * ρ = ρ) :
    evolve (toomLindbladian γ) t ρ = MasterEquation.mix ρ (weight γ t) := by
  have hcond : ∀ j : Ev L, Fixed ρ (evCond j) := by
    rintro (⟨b, c⟩ | z) y hy
    · simp only [evCond] at hy
      split_ifs at hy
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact hfix _
      · exact absurd hy List.not_mem_nil
    · exact absurd hy List.not_mem_nil
  have hsol := isSolution_evolve (toomLindbladian γ) ρ
  have hmix := solution_eq hρ hcond (evRate γ)
    (fun j a => (evStep_singleton j a).trans (by congr!)) hsol.1 hsol.2 ht
  exact hmix

/-- **Toom's rule in continuous time makes the four-dimensional toric code a quantum memory with a
local master equation that does not depend on time.**

There are absolute constants `p₀ > 0`, `Δ`, `b > 0`, `L₀` with the following property. Let `L ≥ L₀`,
and let the noise have rates `γ ≥ 0` with `γ_Z + γ_Y ≤ p₀` and `γ_X + γ_Y ≤ p₀` on every face. Then
for every `t > 0` there is `c ≥ 1 - 2 ⌈t / Δ⌉ L^4 2^(-⌊L / b⌋)` such that for **every** state `ρ` of
the code space, `𝓡 (exp(t 𝓛) ρ) - c ρ` is positive semidefinite. Here `𝓛 = toomLindbladian γ`, and
the recovery `𝓡 = toomRecovery` is a fixed channel. So the memory time is exponential in `L`.

*Sources.* F. Pastawski, L. Clemente and J. I. Cirac, arXiv:1010.2901, equations (36)–(38), propose
`dρ/dt = 𝓛 ρ = Γ 𝓛_4DToom ρ + Γ_ε 𝓛_dep ρ` with the jumps `Z_f P_f` and `X_f Q_f`, and find by
simulation that the memory time grows exponentially below a critical rate. We follow their text; the
projector in their (33) has the wrong type, see `docs/paper-gaps/pcc11_toom_projector_typo.tex`.
N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, Section 1.5.3, on this rule: "Proving
memory in the asynchronous setting for this model is an open problem".

*Limits.* The noise is Pauli noise on single qubits with rates constant in time, for example
depolarizing noise; no coherent errors and no correlated jumps on several qubits. The measurement
in `𝓡` has no errors, and `𝓡` is global. The constants are not explicit. -/
theorem toom_memory : ∃ p₀ > (0 : ℝ), ∃ Δ b L₀ : ℕ, 0 < Δ ∧ 0 < b ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ γ : Cell 4 L → Bool × Bool → ℝ, (∀ f A, 0 ≤ γ f A) →
      (∀ f, γ f (true, false) + γ f (true, true) ≤ p₀) →
      (∀ f, γ f (false, true) + γ f (true, true) ≤ p₀) → ∀ t > (0 : ℝ),
        ∃ c : ℝ, 1 - 2 * (⌈t / Δ⌉₊ * L ^ 4 * (1 / 2) ^ (L / b)) ≤ c ∧
          ∀ ρ : QubitOp (Face L), ρ.PosSemidef → (∀ z, pauli (check z) * ρ = ρ) →
            (toomRecovery (evolve (toomLindbladian γ) t ρ) - (c : ℂ) • ρ).PosSemidef := by
  classical
  obtain ⟨p₀, hp₀, Δ, b, L₀, hΔ, hb, h⟩ := async_threshold (d := 4) (by norm_num)
  refine ⟨p₀, hp₀, Δ, b, L₀, hΔ, hb, fun L _ hL γ hγ hZ hX t ht => ?_⟩
  have hγp : ∀ (b : Bool) c, ∑ k : Bool × Bool with (if b then k.2 else k.1) = true, γ c k ≤ p₀ :=
    fun b c => by
      rw [sum_filter, Fintype.sum_prod_type]
      cases b
      · simpa [add_comm] using hZ c
      · simpa [add_comm] using hX c
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  obtain ⟨h1, h2, h3⟩ := weight_bound hγ hγp ht ((div_le_iff₀ hΔ').1 (Nat.le_ceil (t / Δ)))
    fun q hq hq1 P hP => (le_of_eq (by congr!)).trans
      (h L hL q hq hq1 (p₀ * q) (by positivity) le_rfl _ _ rfl P hP)
  refine ⟨∑ a with Good a, weight γ t a, ?_, fun ρ hρ hfix => ?_⟩
  · have := sum_filter_add_sum_filter_not univ Good (weight γ t)
    linarith
  · rw [evolve_eq_mix γ ht.le hρ.isHermitian.eq hfix]
    exact recovery_mix hρ hfix _ h1 Good fun a ha => err_good hρ.isHermitian.eq hfix ha

end SweepRule.Dim
