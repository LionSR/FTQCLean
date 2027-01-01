/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.TimeTower
import FTQCLean.FT.MeasurementFree.General.ParallelSchedule

/-!
# The tower in time steps for noise close to the ideal circuit, with its size (Section 15.4.3)

Gottesman, Sections 10.1.3, 13.5, 15.3.1, 15.8.3: a circuit without measurement whose magic states
are distilled, with a preparation of every wire, is compiled `l` times with a kit of gadgets, with
waits of all wires in the idle time steps. If the noise is close to the ideal circuit in norm at a
rate that depends on the kit only, the outcome distribution is as close as desired to the ideal one.

The growth of the numbers of wires and time steps is that of Theorem 10.4: one round of distillation
and one level of the kit multiply them by a constant and square the rates. So for `k` rounds, `l`
levels and the accuracy `κ`, the numbers `2 ^ k` and `2 ^ l` are of the order of the logarithm of
the size of the circuit divided by `κ`, and the total factor is a power of this logarithm. Locations
in the same time step stay in parallel, so the number of time steps is that of the circuit times
this factor.

## Main statements

* `MFGad.LvlT.exists_waited_close`: the circuit with distilled magic states, with a preparation of
  every wire, with waits, and with an arbitrary initial state.
* `MFKit.exists_closeTower`: **the tower in time steps for noise close to the ideal circuit**, with
  its numbers of wires and time steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Sections 10.1.3, 13.5, 15.3.1, 15.4.3, 15.8.3.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

/-! ### Powers of two -/

/-- The least power of two that is at least `n` is at most `2 n`. -/
theorem two_pow_clog_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases hn.eq_or_lt with rfl | h
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 := Nat.clog_pos one_lt_two h
    calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
          rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h2]
      _ ≤ 2 * n := by omega

/-- `(1 + x) ^ n ≤ 1 + a` for `n ≤ 2 ^ b`, `x ≤ 2 ^ -(b + c + 1)` and `2 ^ -c ≤ a`. -/
theorem one_add_pow_le_of_le_two_pow {n b c : ℕ} {a x : ℝ} (hn : n ≤ 2 ^ b) (hx : 0 ≤ x)
    (hx' : x ≤ (1 / 2) ^ (b + c + 1)) (ha : (1 / 2) ^ c ≤ a) : (1 + x) ^ n ≤ 1 + a := by
  have h1 : (n : ℝ) ≤ 2 ^ b := by exact_mod_cast hn
  have h2 : n * x ≤ (1 / 2) ^ c / 2 := by
    refine (mul_le_mul h1 hx' hx (by positivity)).trans_eq ?_
    rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
    ring
  have h3 : ((1 : ℝ) / 2) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [one_add_pow_le_one_add_two_mul hx (n := n) (by linarith)]

/-- **The number of rounds of distillation** for a circuit of size `2 ^ Λ`. -/
theorem exists_distill_rounds (Λ : ℕ) : ∃ k : ℕ, 2 * Λ + 4 ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * (Λ + 2) ∧
    193 ^ k ≤ 2 ^ (32 * Λ + 64) ∧ 49 ^ k ≤ 2 ^ (24 * Λ + 48) := by
  have hk2 : 2 ^ Nat.clog 2 (2 * Λ + 4) ≤ 4 * (Λ + 2) :=
    (two_pow_clog_le (by omega)).trans_eq (by ring)
  have hk3 : Nat.clog 2 (2 * Λ + 4) ≤ 4 * (Λ + 2) := (Nat.lt_two_pow_self).le.trans hk2
  refine ⟨_, Nat.le_pow_clog one_lt_two _, hk2, ?_, ?_⟩
  · refine (Nat.pow_le_pow_left (by norm_num : 193 ≤ 2 ^ 8) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · refine (Nat.pow_le_pow_left (by norm_num : 49 ≤ 2 ^ 6) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)

/-- The number of time steps with distillation, preparations and waits, as a power of two and as a
multiple of the number of time steps. -/
theorem distill_steps_le {D k Λ : ℕ} (hD : 0 < D) (hD' : D ≤ 2 ^ Λ)
    (hk : 193 ^ k ≤ 2 ^ (32 * Λ + 64)) :
    D * 193 ^ k + 2 ≤ 2 ^ (33 * Λ + 65) ∧ D * 193 ^ k + 2 + 1 ≤ 4 * 193 ^ k * D := by
  have h1 : 2 ≤ 2 ^ (33 * Λ + 64) := Nat.le_self_pow (by omega) 2
  have h2 : D * 193 ^ k ≤ 2 ^ (33 * Λ + 64) := by
    rw [show 33 * Λ + 64 = Λ + (32 * Λ + 64) by ring, pow_add]
    exact Nat.mul_le_mul hD' hk
  have h3 : 0 < D * 193 ^ k := Nat.mul_pos hD (by positivity)
  rw [pow_succ, show 4 * 193 ^ k * D = 4 * (D * 193 ^ k) by ring]
  omega

/-- The number of waits before a location. -/
theorem mul_add_one_le_two_pow {m n b : ℕ} (hn : n ≤ 2 ^ b) : m * n + 1 ≤ 2 ^ (m + b) := by
  have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  calc m * n + 1 ≤ (m + 1) * 2 ^ b := by
        rw [add_one_mul]
        exact add_le_add (Nat.mul_le_mul_left m hn) Nat.one_le_two_pow
    _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ h1

/-- The rate of the waits before a location. -/
theorem wait_exponent_le (m Λ : ℕ) :
    m + (33 * Λ + 65) + (36 * Λ + 96) + 1 ≤ (m + 162) * (Λ + 1) := by
  rw [show (m + 162) * (Λ + 1) = m * Λ + m + 162 * Λ + 162 by ring]
  omega

/-- The rate of the locations of the circuit with distilled magic states. -/
theorem exists_distill_rate {k Λ : ℕ} (hk : 2 ^ k ≤ 4 * (Λ + 2))
    (h193 : 193 ^ k ≤ 2 ^ (32 * Λ + 64)) : ∃ e : ℝ, 0 < e ∧
      10 ^ 7 * (193 ^ k * e) ≤ (1 / 2) ^ 2 ^ k ∧ e = (1 / 2) ^ (36 * Λ + 96) := by
  have h1 : (193 : ℝ) ^ k ≤ 2 ^ (32 * Λ + 64) := by exact_mod_cast h193
  refine ⟨_, by positivity, ?_, rfl⟩
  calc (10 : ℝ) ^ 7 * (193 ^ k * (1 / 2) ^ (36 * Λ + 96)) ≤
        2 ^ 24 * (2 ^ (32 * Λ + 64) * (1 / 2) ^ (36 * Λ + 96)) := by
        gcongr
        norm_num
    _ = (1 / 2) ^ (4 * (Λ + 2)) := by
        rw [show 36 * Λ + 96 = 24 + (32 * Λ + 64) + 4 * (Λ + 2) by ring, pow_add ((1 : ℝ) / 2),
          ← mul_assoc, ← mul_assoc, ← pow_add, ← mul_pow, mul_one_div_cancel two_ne_zero,
          one_pow, one_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

/-! ### The circuit with distilled magic states -/

/-- The state `|0…0⟩` with ancillas in `|0⟩`. -/
theorem MFGad.ancInput_zero {W A : Type} [Fintype W] [Fintype A] [DecidableEq A] (a₀ : A) :
    ancInput a₀ (fun σ : W → F2 => if σ = 0 then 1 else 0) =
      fun σ => if σ = 0 then 1 else 0 := by
  funext σ
  rw [ancInput]
  by_cases h : σ = 0
  · subst h
    rw [ite_eq_left (show (fun w : W => (0 : W × A → F2) (w, a₀)) = 0 from rfl), ite_eq_left rfl,
      one_mul]
    exact ite_eq_left fun _ _ _ => rfl
  · rw [ite_eq_right h]
    by_contra h1
    have h2 : (fun w => σ (w, a₀)) = 0 := by
      by_contra h3
      exact left_ne_zero_of_mul h1 (ite_eq_right h3)
    have h3 : ∀ w a, a ≠ a₀ → σ (w, a) = 0 := by
      by_contra h3
      exact right_ne_zero_of_mul h1 (ite_eq_right h3)
    refine h (funext fun ⟨w, a⟩ => ?_)
    by_cases ha : a = a₀
    · exact ha ▸ congrFun h2 w
    · exact h3 w a ha

/-- A product of factors between `0` and `c`. -/
theorem prod_le_pow_of_le {I : Type} (s : Finset I) {f : I → ℝ} {c : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ #s :=
  (prod_le_prod₀ h0 h).trans_eq (prod_const c)

/-- The number of wires with `k` rounds of distillation. -/
theorem MFGad.card_distN_W {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out) :
    ∀ k, Fintype.card (distN X k).W = Fintype.card X.W * 49 ^ k
  | 0 => (mul_one _).symm
  | k + 1 => (Fintype.card_prod (distN X k).W FW).trans (by
      rw [card_distN_W X k, pow_succ, mul_assoc]
      rfl)

section Waits

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)

/-- With distillation the input state is `|0…0⟩` if it was. -/
theorem MFGad.LvlT.input_distN (h0 : X.Ws.input = fun σ => if σ = 0 then 1 else 0) :
    ∀ k, (distN X k).Ws.input = fun σ => if σ = 0 then 1 else 0
  | 0 => h0
  | k + 1 => (congrArg (ancInput FW.out) (input_distN h0 k)).trans (ancInput_zero _)

/-- The locations of the circuit with waits at the end act on as many wires. -/
theorem MFGad.LvlT.card_supp_padded_le {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m) (h1 : 1 ≤ m)
    (l : Fin (X.padded.n + 2)) : (X.padded.Ws.supp l).card ≤ m := by
  by_cases h : l.val < X.n + 2
  · have h2 : X.padded.Ws.supp l = X.Ws.supp ⟨l, h⟩ := congrArg WLoc.supp (X.padKind_of_lt h)
    rw [h2]
    exact hm _
  · obtain ⟨w, hw⟩ := X.padKind_of_ge h
    have h2 : X.padded.Ws.supp l = {w} := (congrArg WLoc.supp hw).trans (WLoc.supp_wait _ _)
    exact (congrArg card h2).trans_le ((card_singleton w).trans_le h1)

/-- **The cost of the fault paths that change the outcome distribution**, for a circuit with
sufficiently pure magic states, with a preparation of every wire and with waits in all idle time
steps: let `Λ` be a number such that the numbers of wires and locations of the circuit are at most
`2 ^ Λ`, and the desired accuracy `κ` is at least `2 ^ -Λ`. With a number `k` of rounds of
distillation with `2 ^ k ≤ 4 (Λ + 2)` the cost is at most `κ` if the magic states have the rate
`q ≤ 1 / 500` and the other locations a rate of at most `2 ^ -((m + 162) (Λ + 1))`, `m` a bound of
the number of wires of a location, with any faults at an initial set of locations. The circuit
starts in the state `|0…0⟩`. If it runs in `D` time steps, the one with magic states and waits is in
at most `4 · 193 ^ k D` time steps, with every wire in exactly one location in every time step. -/
theorem MFGad.LvlT.exists_waited_close (h0 : X.Ws.input = fun σ => if σ = 0 then 1 else 0) {κ : ℝ}
    {Λ : ℕ} (hκ : 1 ≤ κ * 2 ^ Λ) (hn : X.n + 2 ≤ 2 ^ Λ) (hW : Fintype.card X.W ≤ 2 ^ Λ)
    {σ : Fin (X.n + 2) → ℕ} {D : ℕ} (hσ : IsSchedule X.Ws.supp σ D) (hD : D ≤ 2 ^ Λ)
    {R : Bool → Prop} (hb : X.Ws.ReadsOn R) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m)
    (hm15 : 15 ≤ m) :
    ∃ (k Kw : ℕ) (wt : Fin ((distN X k).prepared.padded.n + 2) → ℕ →
        Option (distN X k).prepared.padded.W)
      (τ : Fin (((distN X k).prepared.padded.waited Kw wt).n + 2) → ℕ) (T : ℕ),
      2 ^ k ≤ 4 * (Λ + 2) ∧ T + 1 ≤ 4 * 193 ^ k * D ∧
      (∀ j s w, wt j s = some w → w ∈ (distN X k).prepared.padded.Ws.supp j) ∧
      ((distN X k).prepared.padded.waited Kw wt).Ws.ReadsOn R ∧
      (∀ j, (((distN X k).prepared.padded.waited Kw wt).Ws.supp j).card ≤ m) ∧
      ((distN X k).prepared.padded.waited Kw wt).InTimeSteps τ (T + 1) 0 ∧
      ∃ I, ((distN X k).prepared.padded.waited Kw wt).Ws.IsInitial I ∧
      ∀ q e : ℝ, 0 ≤ q → q ≤ 1 / 500 → 0 ≤ e → e ≤ (1 / 2) ^ ((m + 162) * (Λ + 1)) →
        CohClose ((distN X k).prepared.padded.waited Kw wt).Ws.noisy I X.Ws.circuit.ideal
          (fun j => if ((distN X k).prepared.padded.waited Kw wt).isT j then q else e) κ := by
  -- the accuracy of the three parts
  set a : ℝ := min κ 1 / 7 with ha
  have h2Λ : (1 : ℝ) ≤ 2 ^ Λ := one_le_pow₀ one_le_two
  have ha3 : (1 / 2) ^ (Λ + 3) ≤ a := by
    have h1 : 1 ≤ min κ 1 * 2 ^ Λ := by
      rcases min_choice κ 1 with h | h <;> rw [h] <;> linarith
    have h2 : ((1 : ℝ) / 2) ^ (Λ + 3) * 2 ^ Λ = 1 / 8 := by
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ Λ)
    rw [h2, ha]
    linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha3
  have ha1 : (1 + a) * ((1 + a) * (1 + a)) - 1 ≤ κ := by
    have h1 := min_le_left κ 1
    have h2 := min_le_right κ 1
    have h3 : a ≤ 1 := by linarith
    have h4 : a * a ≤ a := mul_le_of_le_one_left ha0.le h3
    have h5 : a * (a * a) ≤ a := (mul_le_of_le_one_left (mul_nonneg ha0.le ha0.le) h3).trans h4
    linarith
  -- the number of rounds
  obtain ⟨k, hk1, hk2, h193, h49⟩ := exists_distill_rounds Λ
  have hW' : Fintype.card (distN X k).W ≤ 2 ^ (25 * Λ + 48) := by
    rw [card_distN_W, show 25 * Λ + 48 = Λ + (24 * Λ + 48) by ring, pow_add]
    exact Nat.mul_le_mul hW h49
  set s₁ : ℝ := (1 / 2) ^ 2 ^ k / 120 with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hs₁' : s₁ ≤ (1 / 2) ^ (Λ + (Λ + 3) + 1) := by
    have h1 : ((1 : ℝ) / 2) ^ 2 ^ k ≤ (1 / 2) ^ (Λ + (Λ + 3) + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ k := by positivity
    linarith
  have h₁ : (1 + s₁) ^ (X.n + 2) ≤ 1 + a := one_add_pow_le_of_le_two_pow hn hs₁0 hs₁' ha3
  set P := (distN X k).prepared with hP
  set Y := P.padded with hY
  -- the time steps
  obtain ⟨σ₁, hσ₁⟩ := hσ.distN k
  obtain ⟨σ₂, hσ₂⟩ := hσ₁.prepared
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, Y.InTimeSteps τ₀ _ _ := hσ₂.padded
  obtain ⟨hD₁, hD₂⟩ := distill_steps_le ((Nat.zero_le _).trans_lt (hσ.1 0)) hD h193
  generalize D * 193 ^ k + 2 = D' at hτ₀ hD₁ hD₂
  -- the rate at the locations of the circuit with magic states
  obtain ⟨e', he'0, he', he'e⟩ := exists_distill_rate hk2 h193
  have h₂ : (1 + e') ^ Fintype.card (distN X k).W ≤ 1 + a :=
    one_add_pow_le_of_le_two_pow hW' he'0.le
      (he'e.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) ha3
  set Kw := m * D' with hKw
  have hKw' : Kw + 1 ≤ 2 ^ (m + (33 * Λ + 65)) := mul_add_one_le_two_pow hD₁
  have hmY : ∀ j, (Y.Ws.supp j).card ≤ m := P.card_supp_padded_le
    ((distN X k).card_supp_prepared_le
      (fun j => (card_supp_distN_le X hm k j).trans (max_le le_rfl hm15)) (by omega)) (by omega)
  have hwt := Y.mem_supp_of_waitAt (τ := τ₀) (m := m) (K := D')
  have hI : Y.Ws.IsInitial ((distN X k).firstWaits.map P.padEmb) :=
    (distN X k).isInitial_firstWaits.padded
  have h₃ : ∀ x : ℝ, 0 ≤ x → x ≤ (1 / 2) ^ ((m + 162) * (Λ + 1)) → (1 + x) ^ Kw ≤ 1 + 1 / 1000 :=
    fun x hx hxe => one_add_pow_le_of_le_two_pow (c := 10) ((Nat.le_succ _).trans hKw') hx
      (hxe.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_trans (by omega) (wait_exponent_le m Λ)))) (by norm_num)
  have h₄ : ∀ x : ℝ, 0 ≤ x → x ≤ (1 / 2) ^ ((m + 162) * (Λ + 1)) → (1 + x) ^ (Kw + 1) ≤ 1 + e' :=
    fun x hx hxe => one_add_pow_le_of_le_two_pow (c := 36 * Λ + 96) hKw' hx
      (hxe.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (wait_exponent_le m Λ)))
      he'e.ge
  refine ⟨k, Kw, Y.waitAt τ₀ m D', Y.waitTime τ₀ m D', D', hk2, hD₂, hwt,
    Y.waited_readsOn _ _ (LvlT.prepared_readsOn _ (distN_readsOn hb k)),
    fun j => (Y.card_supp_waited_le _ _ hmY j).trans (max_le le_rfl (by omega)), hτ₀.waited hmY,
    _, hI.waited Kw _ hwt, fun q e hq hq' he hee => ?_⟩
  have hr : ∀ b, 0 ≤ (fun b : Bool => if b then q else e) b := fun b => by
    cases b
    · exact he
    · exact hq
  -- the circuit before the distillation
  have c0 : ∀ r : Bool → ℝ, (∀ b, 0 ≤ r b) → CohClose X.Ws.noisy ∅ X.Ws.circuit.ideal
      (fun j => r (X.isT j)) (∏ j, (1 + r (X.isT j)) - 1) := fun r hr =>
    cohClose_ideal X.Ws.noisy fun _ => hr _
  have hr1 : ∀ b, 0 ≤ (fun b : Bool => if b then 1 / 250 else e') b := fun b => by
    cases b
    · exact he'0.le
    · change (0 : ℝ) ≤ 1 / 250
      norm_num
  have c1 := X.cohClose_distN c0 k hr1
  have b1 : ∏ j, (1 + dStepC^[k] (fun b : Bool => if b then 1 / 250 else e') (X.isT j)) ≤
      1 + a := by
    refine (prod_le_pow_of_le _ (c := 1 + s₁) (fun j _ => add_nonneg zero_le_one
      (dStepC_iterate_nonneg hr1 k _)) fun j _ => ?_).trans ?_
    · exact add_le_add le_rfl (dStepC_iterate_le k he'0.le he' _)
    · rw [card_univ, Fintype.card_fin]
      exact h₁
  -- the preparations and the waits at the end
  let ρ : Fin (Y.n + 2) → ℝ := fun l => if Y.isT l then 1 / 250 else e'
  have hρ : ∀ l, 0 ≤ ρ l := fun l => hr1 (Y.isT l)
  have hT : ∀ j, Y.isT (P.padEmb ((distN X k).prepEmb j)) = (distN X k).isT j := fun j => by
    classical
    exact congrArg (fun κ : WLoc (distN X k).W => decide (κ ∈ (tFr : Set (WLoc (distN X k).W))))
      ((P.kind_padEmb _).trans ((distN X k).kind_prepEmb j))
  have hF : ∀ l, Y.Ws.kind l ∉ (tFr : Set (WLoc (distN X k).W)) → ρ l = e' := fun l hl => by
    have h5 : Y.isT l = false := by
      rw [LvlT.isT, decide_eq_false_iff_not]
      exact hl
    simp [ρ, h5]
  have c2 : CohClose Y.Ws.noisy ((distN X k).firstWaits.map P.padEmb) X.Ws.circuit.ideal ρ _ :=
    P.cohClose_padded hρ ((distN X k).cohClose_prepared (X.input_distN h0 k) (fun l => hρ _)
      (κ := ∏ j, (1 + dStepC^[k] (fun b : Bool => if b then 1 / 250 else e') (X.isT j)) - 1) (by
        have h : (fun j => ρ (P.padEmb ((distN X k).prepEmb j))) = fun j =>
            (fun b : Bool => if b then 1 / 250 else e') ((distN X k).isT j) :=
          funext fun j => by simp only [ρ, hT]
        rw [h]
        exact c1))
  have hpow : ∀ {J : Type} (S : Finset J) (f : J → ℝ), (∀ l ∈ S, f l = e') →
      S.card ≤ Fintype.card (distN X k).W → ∏ l ∈ S, (1 + f l) ≤ 1 + a := by
    intro J S f hf hS
    rw [prod_congr rfl fun l hl => by rw [hf l hl], prod_const]
    exact (pow_le_pow_right₀ (by linarith) hS).trans h₂
  have b2 : ∏ l ∈ P.pads, (1 + ρ l) ≤ 1 + a := hpow _ _ (fun l hl => by
    obtain ⟨w, hw⟩ := P.padKind_of_ge (mem_filter.1 hl).2
    exact hF l fun h => WLoc.wait_notMem_tFr _ _ (Set.mem_of_eq_of_mem hw.symm h)) P.card_pads_le
  have b4 : ∏ l ∈ (distN X k).preps, (1 + ρ (P.padEmb l)) ≤ 1 + a := hpow _ _ (fun l hl => by
    have h5 := (mem_filter.1 hl).2
    refine hF _ fun h => notMem_tFr_of_mem_mfDom (zeroLoc_mem_mfDom _ _) (Set.mem_of_eq_of_mem
      ((P.kind_padEmb l).trans (LvlT.prepKind_of_lt' (not_lt.2 h5.1) h5.2)).symm h))
    (distN X k).card_preps_le
  -- the waits
  have c3 := Y.cohReduces_waited Kw (Y.waitAt τ₀ m D') hwt
    ((distN X k).firstWaits.map P.padEmb) hr
  have b3 : ∀ j, waitStep Kw (fun b : Bool => if b then q else e) (Y.isT j) ≤ ρ j := fun j => by
    have h5 := h₃ e he hee
    have h6 := h₄ e he hee
    simp only [ρ]
    cases Y.isT j
    · simp only [waitStep, Bool.false_eq_true, ite_false]
      rw [← pow_succ]
      linarith
    · simp only [waitStep, Bool.false_eq_true, ite_false, ite_true]
      refine sub_le_iff_le_add.2 ((mul_le_mul h5 (add_le_add_right hq' 1) (by linarith)
        (by norm_num)).trans (by norm_num))
  have c4 := (c3.mono_right (fun j => waitStep_nonneg _ hr _) b3).cohClose (fun j => hr _) c2
  have p1 : 0 ≤ ∏ j, (1 + dStepC^[k] (fun b : Bool => if b then 1 / 250 else e') (X.isT j)) :=
    prod_nonneg fun j _ => add_nonneg zero_le_one (dStepC_iterate_nonneg hr1 k _)
  have p2 : 0 ≤ ∏ l ∈ (distN X k).preps, (1 + ρ (P.padEmb l)) :=
    prod_nonneg fun l _ => add_nonneg zero_le_one (hρ _)
  refine c4.mono (le_trans (sub_le_sub_right ?_ 1) ha1)
  rw [add_sub_cancel, add_sub_cancel]
  exact mul_le_mul b2 (mul_le_mul b4 b1 p1 (by positivity)) (mul_nonneg p2 p1) (by positivity)

end Waits

namespace MFKit

variable {t : ℕ} (K : MFKit t)

/-- The rate of the locations of the tower that is allowed for noise close to the ideal circuit. -/
theorem exists_rate (m : ℕ) : ∃ e : ℝ, 0 < e ∧ K.timeE m * e ≤ 1 ∧
    16 * (e + 2 * K.timeD m * e) ≤ 1 ∧ e + 2 * K.timeD m * e ≤ 1 / 500 := by
  have hD := K.timeD_nonneg m
  have hE := K.timeE_pos m
  refine ⟨1 / (K.timeE m + 500 * (1 + 2 * K.timeD m)), by positivity, ?_, ?_, ?_⟩
  · rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  all_goals
    rw [show ∀ x : ℝ, x + 2 * K.timeD m * x = (1 + 2 * K.timeD m) * x from fun x => by ring,
      mul_one_div]
  · rw [← mul_div_assoc]
    exact (div_le_one (by positivity)).2 (by linarith)
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- **The tower in time steps for noise close to the ideal circuit** (Gottesman, Theorem 10.4,
Sections 10.1.3, 15.3.1, 15.8.3). There are constants `C` and `a`, which depend on the kit only,
with the following property. Let `e` be a rate below a bound that depends on the kit only, and `X` a
circuit that starts in the state `|0…0⟩` and whose outcome is read from its bits. Let the numbers of
wires, locations and time steps of `X` be at most `2 ^ Λ`, and let `κ ≥ 2 ^ -Λ`. Then `X` is
simulated with the accuracy `κ` by every sufficiently high tower over `X` with distilled magic
states and with preparations of all wires, in time steps with every wire in exactly one location in
every time step.
The faults at an initial set of locations are arbitrary. There is a level `l₀` such that the tower
of the level `l ≥ l₀` has at most `C ^ (l - l₀ + 1) (Λ + 1) ^ a` times as many wires as `X`, and at
most this number times as many time steps. -/
theorem exists_closeTower (ht : 1 ≤ t) (hM : t ≤ K.M) (hK : K.EndsInWaits) (m : ℕ) :
    ∃ C a : ℕ, ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out),
      (X.Ws.input = fun σ => if σ = 0 then 1 else 0) → X.Ws.ReadsOn K.code.Read →
      (∀ j, (X.Ws.supp j).card ≤ K.wires m) → ∀ {e : ℝ}, 0 < e → K.timeE m * e ≤ 1 →
      16 * (e + 2 * K.timeD m * e) ≤ 1 → e + 2 * K.timeD m * e ≤ 1 / 500 →
      ∀ {κ : ℝ} {Λ : ℕ}, 1 ≤ κ * 2 ^ Λ → X.n + 2 ≤ 2 ^ Λ → Fintype.card X.W ≤ 2 ^ Λ →
      ∀ {σ : Fin (X.n + 2) → ℕ} {D : ℕ}, IsSchedule X.Ws.supp σ D → D ≤ 2 ^ Λ →
      ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∃ (Z : LvlT Out) (τ : Fin (Z.n + 2) → ℕ) (T : ℕ),
        K.WaitTower (distN X k).prepared l Z ∧ (∀ j, (Z.Ws.supp j).card ≤ K.wires m) ∧
        Fintype.card Z.W ≤ C ^ (l - l₀ + 1) * (Λ + 1) ^ a * Fintype.card X.W ∧
        T ≤ C ^ (l - l₀ + 1) * (Λ + 1) ^ a * D ∧
        Z.InTimeSteps τ T 0 ∧ ∃ I, Z.Ws.IsInitial I ∧
          CohClose Z.Ws.noisy I X.Ws.circuit.ideal (fun _ => e) κ := by
  have hw : 15 ≤ K.wires m := (le_max_right _ _).trans (le_max_left _ _)
  set w := K.wires m with hwdef
  set B := max 1 (max (Fintype.card K.X) K.period) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBX : Fintype.card K.X ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBp : K.period ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  clear_value B
  set A := 4 * 8 ^ 8 * (2 * (w + 162)) ^ B with hA
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨A * B, B + 8, fun {Out} _ _ X h0 hb hm {e} he h1 h2 h3 {κ Λ} hκ hn hW
    {σ D} hσ hD => ?_⟩
  obtain ⟨k, Kw, wt, τ, T, hk, hT, hwt, hbY, hmY, hτ, I, hI, hc⟩ :=
    X.exists_waited_close h0 hκ hn hW hσ hD hb (m := w) hm hw
  set l₀ := Nat.clog 2 ((w + 162) * (Λ + 1)) with hl₀
  have hl₁ : (w + 162) * (Λ + 1) ≤ 2 ^ l₀ := Nat.le_pow_clog one_lt_two _
  have hl₂ : 2 ^ l₀ ≤ 2 * ((w + 162) * (Λ + 1)) := two_pow_clog_le (Nat.mul_pos (by omega)
    (by omega))
  clear_value l₀
  refine ⟨k, l₀, fun l hl => ?_⟩
  -- the growth of the numbers of wires and time steps
  have hsize : 4 * 193 ^ k * B ^ l ≤ (A * B) ^ (l - l₀ + 1) * (Λ + 1) ^ (B + 8) := by
    have g1 : 193 ^ k ≤ (8 * (Λ + 1)) ^ 8 := by
      calc 193 ^ k ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ = (2 ^ k) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (8 * (Λ + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have g2 : B ^ l₀ ≤ (2 * ((w + 162) * (Λ + 1))) ^ B := by
      calc B ^ l₀ ≤ (2 ^ B) ^ l₀ := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = (2 ^ l₀) ^ B := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left hl₂ B
    have g3 : A * B ^ (l - l₀) ≤ (A * B) ^ (l - l₀ + 1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow (by omega) A) (Nat.pow_le_pow_right hB1 (by omega))
    calc 4 * 193 ^ k * B ^ l = 4 * 193 ^ k * (B ^ (l - l₀) * B ^ l₀) := by
          rw [← pow_add, Nat.sub_add_cancel hl]
      _ ≤ 4 * (8 * (Λ + 1)) ^ 8 * (B ^ (l - l₀) * (2 * ((w + 162) * (Λ + 1))) ^ B) := by gcongr
      _ = A * B ^ (l - l₀) * (Λ + 1) ^ (B + 8) := by
          rw [hA, ← mul_assoc 2 (w + 162), mul_pow, mul_pow _ (Λ + 1), pow_add]
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ g3
  obtain ⟨Z, τ', T', hZ, -, hmZ, hWZ, hTZ, hτ', I', hI', hr⟩ := K.exists_timeTower ht hM hK _
    ((WaitTower.base.padded).waited Kw wt hwt) hbY hmY hτ hI l
  refine ⟨Z, τ', T' + 1, hZ, hmZ, ?_, ?_, hτ', I', hI', ?_⟩
  · have g1 : Fintype.card ((distN X k).prepared.padded.waited Kw wt).W =
        Fintype.card X.W * 49 ^ k :=
      ((distN X k).prepared.padded.card_waited_W Kw wt).trans (card_distN_W X k)
    rw [hWZ, g1]
    calc Fintype.card X.W * 49 ^ k * Fintype.card K.X ^ l
        ≤ Fintype.card X.W * (4 * 193 ^ k) * B ^ l := by
          gcongr
          exact (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.le_mul_of_pos_left _ (by norm_num))
      _ = 4 * 193 ^ k * B ^ l * Fintype.card X.W := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
  · calc T' + 1 ≤ (T + 1) * K.period ^ l := hTZ
      _ ≤ 4 * 193 ^ k * D * B ^ l := by gcongr
      _ = 4 * 193 ^ k * B ^ l * D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
  have hD := K.timeD_nonneg m
  have hE := K.timeE_pos m
  -- the rate of the tower
  have hel : 2 / K.timeE m * (K.timeE m / 2 * e) ^ 2 ^ l ≤ (1 / 2) ^ ((w + 162) * (Λ + 1)) := by
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 :=
      ⟨2 ^ l - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    have g1 : (w + 162) * (Λ + 1) ≤ n + 1 :=
      hn ▸ hl₁.trans (Nat.pow_le_pow_right two_pos hl)
    have g2 : (K.timeE m / 2 * e) ^ n ≤ (1 / 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have g3 : e ≤ 1 / 2 := by linarith [mul_nonneg (mul_nonneg zero_le_two hD) he.le]
    calc 2 / K.timeE m * (K.timeE m / 2 * e) ^ 2 ^ l = (K.timeE m / 2 * e) ^ n * e := by
          rw [hn, pow_succ]
          field_simp
      _ ≤ (1 / 2) ^ n * (1 / 2) := mul_le_mul g2 g3 he.le (by positivity)
      _ = (1 / 2) ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) g1
  have h4 := (hr e e he.le he.le h1 h2).cohClose (fun _ => by split_ifs <;> exact he.le)
    (hc (e + 2 * K.timeD m * e) _ (by positivity) h3 (by positivity) hel)
  simpa only [ite_self] using h4

end MFKit

end HilbertMB
