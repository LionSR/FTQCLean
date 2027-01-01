/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.TowerSchedule
import FTQCLean.FT.MeasurementFree.Universal.Magic.Coherent

/-!
# The tower of a kit in time steps, for noise close to the ideal circuit (Sections 15.3.1, 15.8.3)

Gottesman, Section 15.3.1 with Section 10.1.3: the tower of compilations of a circuit in which every
wire waits in every time step in which it is not used. One level is the compilation with the kit, in
which every wire is used at least once in every period (`MFKit.inTimeSteps_next`), followed by the
waits in the idle time steps, whose number before a location depends on the kit only
(`MFGad.LvlT.InTimeSteps.waited`).

The noise is any noise close to the ideal circuit (`CohReduces`, Section 15.8.3). One level maps the
rates `(q, e)` of the preparations of magic states and of the other locations to
`(q + D e, E e ^ 2 / 2)` for `E e ≤ 1`, `D` and `E` constants of the kit. So `l` levels take the
rate `e` to a rate of the order `(1 / 2) ^ (2 ^ l)`, while the numbers of wires and of time steps
grow by a constant factor at every level.

## Main definitions

* `MFKit.waitK m`: the number of waits before a location, for locations on at most `m` wires.
* `MFKit.timeD m`, `MFKit.timeE m`: the constant `D` and the bound of `1 / e`.
* `MFKit.WaitTower l X Z`: the circuit `Z` is obtained from `X` by `l` levels of the kit, with waits
  before the locations.

## Main statements

* `MFKit.exists_timeStep`: one level.
* `MFKit.exists_timeTower`: **every number of levels**, with the numbers of wires and time steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.6, Sections 10.1.3, 13.5, 15.3.1, 15.8.3.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

/-- The circuit with waits has as many wires as the circuit. -/
theorem MFGad.LvlT.card_waited_W {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)
    (k : ℕ) (wt : Fin (X.n + 2) → ℕ → Option X.W) :
    Fintype.card (X.waited k wt).W = Fintype.card X.W :=
  (Fintype.card_prod X.W Unit).trans (by rw [Fintype.card_unit, mul_one])

namespace MFKit

variable {t : ℕ} (K : MFKit t) {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The number of waits before a location of the tower**, for circuits whose locations act on at
most `m` wires. -/
def waitK (m : ℕ) : ℕ :=
  K.wires m * K.period

/-- The growth `D` of the rate of the preparations of magic states at one level. -/
def timeD (m : ℕ) : ℝ :=
  4 * K.waitK m + (K.encN + 2 * K.exSize m + 1) * (2 * (K.waitK m + 1))

/-- **The inverse of the threshold** of the rate of the other locations. -/
def timeE (m : ℕ) : ℝ :=
  128 * (K.exSize m : ℝ) ^ 2 * ((K.waitK m : ℝ) + 1) ^ 2

/-- The growth `D` is nonnegative. -/
theorem timeD_nonneg (m : ℕ) : 0 ≤ K.timeD m := by
  unfold timeD
  positivity

/-- The threshold is positive. -/
theorem timeE_pos (m : ℕ) : 0 < K.timeE m := by
  have : (0 : ℝ) < K.exSize m := by
    exact_mod_cast (Nat.succ_pos t).trans_le (le_max_left _ _)
  unfold timeE
  positivity

/-- **The circuit `Z` is the tower of `l` levels of the kit over `X` with waits**: it is obtained
from `X` by `l` compilations with the kit, waits of wires before locations that act on them, and
waits of all wires at the end. -/
inductive WaitTower (X : LvlT Out) : ℕ → LvlT Out → Prop
  | base : WaitTower X 0 X
  | padded {l : ℕ} {Y : LvlT Out} (h : WaitTower X l Y) : WaitTower X l Y.padded
  | waited {l : ℕ} {Y : LvlT Out} (h : WaitTower X l Y) (k : ℕ)
      (wt : Fin (Y.n + 2) → ℕ → Option Y.W) (hwt : ∀ j s w, wt j s = some w → w ∈ Y.Ws.supp j) :
      WaitTower X l (Y.waited k wt)
  | next {l : ℕ} {Y : LvlT Out} (h : WaitTower X l Y) : WaitTower X (l + 1) (K.next Y)

/-- The bound of the number of wires of a location does not grow. -/
theorem wires_wires (m : ℕ) : K.wires (K.wires m) = K.wires m := by
  unfold wires
  omega

/-- **One level of the tower in time steps** (Gottesman, Sections 10.1.3, 15.3.1, 15.8.3): the
compilation with the kit, with waits in all idle time steps, is a circuit in time steps with every
wire in exactly one location in every time step, and maps the rates `(q, e)` to
`(q + D e, E e ^ 2 / 2)`. Every wire becomes a block, and every time step a period. Faults at an
initial set of locations only change what happens at an initial set of locations of the circuit. -/
theorem exists_timeStep (ht : 1 ≤ t) (hM : t ≤ K.M) (hK : K.EndsInWaits) {m : ℕ} {X : LvlT Out}
    {l : ℕ} (Y : LvlT Out) (hXY : K.WaitTower X l Y)
    (hb : Y.Ws.ReadsOn K.code.Read) (hm : ∀ j, (Y.Ws.supp j).card ≤ K.wires m)
    {τ : Fin (Y.n + 2) → ℕ} {T : ℕ} (hτ : Y.InTimeSteps τ (T + 1) 0)
    {I : Finset (Fin (Y.n + 2))} (hI : Y.Ws.IsInitial I) :
    ∃ (Z : LvlT Out) (τ' : Fin (Z.n + 2) → ℕ) (T' : ℕ), K.WaitTower X (l + 1) Z ∧
      Z.Ws.ReadsOn K.code.Read ∧ (∀ j, (Z.Ws.supp j).card ≤ K.wires m) ∧
      Fintype.card Z.W = Fintype.card Y.W * Fintype.card K.X ∧ T' + 1 ≤ (T + 1) * K.period ∧
      Z.InTimeSteps τ' (T' + 1) 0 ∧ ∃ I' : Finset (Fin (Z.n + 2)), Z.Ws.IsInitial I' ∧
      ∀ q e : ℝ, 0 ≤ q → 0 ≤ e → K.timeE m * e ≤ 1 → 16 * (q + K.timeD m * e) ≤ 1 →
        CohReduces Z.Ws.noisy Y.Ws.noisy I' I (fun x => if Z.isT x then q else e)
          fun j => if Y.isT j then q + K.timeD m * e else K.timeE m / 2 * e ^ 2 := by
  obtain ⟨τ₁, hτ₁⟩ := K.inTimeSteps_next hK hτ
  have hw1 : 1 ≤ K.wires m := by
    have : 15 ≤ K.wires m := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hcard : ∀ j, ((K.next Y).Ws.supp j).card ≤ K.wires m := fun j =>
    (K.card_supp_tower_le (L := Y) (m := K.wires m) (fun j => (hm j).trans (le_max_left _ _)) 1
      j).trans_eq (K.wires_wires m)
  have hwt := (K.next Y).mem_supp_of_waitAt (τ := τ₁) (m := K.wires m) (K := K.period)
  refine ⟨(K.next Y).waited (K.waitK m) ((K.next Y).waitAt τ₁ (K.wires m) K.period),
    (K.next Y).waitTime τ₁ (K.wires m) K.period, T * K.period + K.M, hXY.next.waited _ _ hwt,
    (K.next Y).waited_readsOn _ _ (K.tower_readsOn hb 1), fun j => ?_, ?_, ?_, hτ₁.waited hcard, _,
    (K.isInitial_next hK hb hI).waited (K.waitK m) _ hwt, ?_⟩
  · exact ((K.next Y).card_supp_waited_le _ _ hcard j).trans_eq (max_eq_left hw1)
  · refine ((K.next Y).card_waited_W _ _).trans ?_
    exact Fintype.card_prod Y.W K.X
  · rw [add_one_mul, period]
    omega
  intro q e hq he hE hD
  -- the constants
  set k : ℝ := (K.waitK m : ℝ) with hk
  set A : ℝ := (K.exSize m : ℝ) with hA
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le t)).trans (le_max_left _ _)
  have hE' : 128 * A ^ 2 * (k + 1) ^ 2 * e ≤ 1 := hE
  have hDe : K.timeD m * e = 4 * k * e + (K.encN + 2 * A + 1) * (2 * (k + 1) * e) := by
    rw [timeD]
    ring
  have hN0 : (0 : ℝ) ≤ K.encN := Nat.cast_nonneg _
  have hke : (k + 1) * e ≤ 1 := by
    have h1 : 1 * (k + 1) ≤ 128 * A ^ 2 * (k + 1) ^ 2 := by
      have h2 : (1 : ℝ) ≤ 128 * A ^ 2 := by nlinarith
      have h3 : (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
      exact mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  have hX : 0 ≤ (K.encN + 2 * A + 1) * (2 * (k + 1) * e) := by positivity
  have hq16 : 16 * (q + 4 * k * e) ≤ 1 := by
    rw [hDe] at hD
    linarith
  -- the waits
  have h1 := (K.next Y).cohReduces_waited (K.waitK m)
    ((K.next Y).waitAt τ₁ (K.wires m) K.period) hwt ((K.level Y hb).freePre I)
    (r := fun b => if b then q else e)
    (fun b => by cases b <;> assumption)
  have hr1 : ∀ b, waitStep (K.waitK m) (fun b => if b then q else e) b ≤
      if b then q + 4 * k * e else 2 * (k + 1) * e := by
    have hp := one_add_pow_le_one_add_two_mul he (n := K.waitK m) (by nlinarith)
    have hp' := one_add_pow_le_one_add_two_mul he (n := K.waitK m + 1) (by push_cast; exact hke)
    intro b
    cases b
    · simp only [waitStep, Bool.false_eq_true, ite_false]
      rw [← pow_succ]
      push_cast at hp'
      linarith
    · simp only [waitStep, Bool.false_eq_true, ite_false, ite_true]
      have hq1 : q ≤ 1 := by nlinarith [mul_nonneg hk0 he]
      have hke0 := mul_nonneg hk0 he
      nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 + q)]
  -- the kit
  have h2 := (K.level Y hb).cohReduces hI.prod_mem ht (A := K.exSize m) (N := K.encN)
    (fun j hj => ?_)
    ((Nat.succ_le_succ (Nat.zero_le t)).trans (le_max_left _ _))
    (fun j => (FragLevel.card_exRecPre_le _ j).trans
      ((Y.Ws.card_exRec_ft_le (K.gadget Y.W) hm j).trans (le_max_right _ _)))
    (K.next Y).isT Y.isT (fun _ h => K.level_frag_of_isT_eq_false _ _ h)
    (K.level_isT_eq_false _ _) (K.card_fragPre_isT_le _ _) (K.card_fragPre_not_isT_le _ _)
    (e := 2 * (k + 1) * e) (q := q + 4 * k * e) (η := 32 * A ^ 2 * (k + 1) * e) (by positivity)
    (by positivity) (le_of_eq (by ring)) ?_ hq16
  · have h3 := (h1.mono_right (fun j => waitStep_nonneg _ (fun b => by cases b <;> assumption) _)
      (ρ' := fun j => if (K.next Y).isT j = true then q + 4 * k * e else 2 * (k + 1) * e)
      fun j => hr1 _).trans h2 fun l => by split_ifs <;> assumption
    refine h3.mono_right (fun j => ?_) fun j => ?_
    · split_ifs <;> positivity
    · split_ifs
      · rw [hDe]
        linarith
      · refine le_of_eq ?_
        change _ = 128 * A ^ 2 * (k + 1) ^ 2 / 2 * e ^ 2
        ring
  · have hf : (K.level Y hb).frag j = univ := by
      by_contra hne
      refine hj.ne_empty ?_
      cases hT : Y.isT j with
      | false => exact K.level_frag_of_isT_eq_false _ _ hT
      | true => exact absurd (WSpec.fragOf_of_mem (by simpa [LvlT.isT] using hT)) hne
    rw [hf, card_univ, Fintype.card_fin]
    exact Nat.succ_le_succ hM
  · have h3 : 32 * A ^ 2 * (k + 1) * e * 1 ≤ 32 * A ^ 2 * (k + 1) * e * (k + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

/-- **The tower of a kit in time steps** (Gottesman, Sections 10.1.3, 13.5, 15.3.1, 15.8.3, with
eq. (14.60)): for a circuit in time steps with every wire in exactly one location in every time
step, `l` levels of the kit with waits give such a circuit, with `|X| ^ l` times as many wires, `X`
the wires of a block, and at most `P ^ l` times as many time steps, `P` the number of time steps of
a period. Any noise close to it with rates `(q, e)` is noise close to the circuit with the rates
`(q + 2 D e, (2 / E) (E e / 2) ^ (2 ^ l))`. The faults at an initial set of locations do not
contribute if those at an initial set of locations of the circuit do not. -/
theorem exists_timeTower (ht : 1 ≤ t) (hM : t ≤ K.M) (hK : K.EndsInWaits) {m : ℕ} {X : LvlT Out}
    (Y : LvlT Out) (hXY : K.WaitTower X 0 Y)
    (hb : Y.Ws.ReadsOn K.code.Read) (hm : ∀ j, (Y.Ws.supp j).card ≤ K.wires m)
    {τ : Fin (Y.n + 2) → ℕ} {T : ℕ} (hτ : Y.InTimeSteps τ (T + 1) 0)
    {I : Finset (Fin (Y.n + 2))} (hI : Y.Ws.IsInitial I) (l : ℕ) :
    ∃ (Z : LvlT Out) (τ' : Fin (Z.n + 2) → ℕ) (T' : ℕ), K.WaitTower X l Z ∧
      Z.Ws.ReadsOn K.code.Read ∧ (∀ j, (Z.Ws.supp j).card ≤ K.wires m) ∧
      Fintype.card Z.W = Fintype.card Y.W * Fintype.card K.X ^ l ∧
      T' + 1 ≤ (T + 1) * K.period ^ l ∧
      Z.InTimeSteps τ' (T' + 1) 0 ∧ ∃ I' : Finset (Fin (Z.n + 2)), Z.Ws.IsInitial I' ∧
      ∀ q e : ℝ, 0 ≤ q → 0 ≤ e → K.timeE m * e ≤ 1 → 16 * (q + 2 * K.timeD m * e) ≤ 1 →
        CohReduces Z.Ws.noisy Y.Ws.noisy I' I (fun x => if Z.isT x then q else e) fun j =>
          if Y.isT j then q + 2 * K.timeD m * e
          else 2 / K.timeE m * (K.timeE m / 2 * e) ^ 2 ^ l := by
  have hD := K.timeD_nonneg m
  have hE := K.timeE_pos m
  induction l with
  | zero =>
    refine ⟨Y, τ, T, hXY, hb, hm, by rw [pow_zero, mul_one], by rw [pow_zero, mul_one], hτ, I, hI,
      fun q e hq he _ _ =>
      ⟨id, fun r => ⟨r, rfl⟩, fun _ _ h => h, fun S => ?_⟩⟩
    refine (AmplitudeRep.hasRepW_subset _ S).mono (subset_univ _)
      (prod_le_prod₀ (fun j _ => by split_ifs <;> assumption) fun j _ => ?_)
    split_ifs
    · have := mul_nonneg hD he
      linarith
    · rw [pow_zero, pow_one]
      refine le_of_eq ?_
      field_simp
  | succ l ih =>
    obtain ⟨Z, τ₁, T₁, hX₁, hb₁, hm₁, hW₁, hT₁, hτ₁, I₁, hI₁, h₁⟩ := ih
    obtain ⟨Z', τ', T', hX', hb', hm', hW', hT', hτ', I', hI', h'⟩ :=
      K.exists_timeStep ht hM hK Z hX₁ hb₁ hm₁ hτ₁ hI₁
    refine ⟨Z', τ', T', hX', hb', hm', by rw [hW', hW₁, pow_succ, mul_assoc],
      hT'.trans ((Nat.mul_le_mul_right _ hT₁).trans_eq (by rw [pow_succ, mul_assoc])), hτ', I',
      hI', fun q e hq he h2 h3 => ?_⟩
    have hDe := mul_nonneg hD he
    have h4 := h' q e hq he h2 (by linarith)
    have h6 : K.timeE m / 2 * e ^ 2 ≤ e / 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 hD
    have h5 := h₁ (q + K.timeD m * e) (K.timeE m / 2 * e ^ 2) (by positivity) (by positivity)
      (by nlinarith) (by linarith)
    refine (h4.trans h5 fun x => by split_ifs <;> assumption).mono_right (fun j => ?_) fun j => ?_
    · split_ifs <;> positivity
    · split_ifs
      · linarith
      · rw [show 2 ^ (l + 1) = 2 * 2 ^ l from pow_succ' 2 l, pow_mul]
        refine le_of_eq (congrArg (fun x => 2 / K.timeE m * x ^ 2 ^ l) ?_)
        ring

end MFKit

end HilbertMB
