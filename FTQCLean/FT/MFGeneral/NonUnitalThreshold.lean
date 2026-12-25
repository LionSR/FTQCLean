/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonUnitalRegister
import FTQCLean.FT.MFGeneral.StabThreshold
import FTQCLean.FT.MFGeneral.TimeTower
import FTQCLean.FT.MFUniversal.CoolingDevice
import FTQCLean.FT.MFUniversal.DistCoherent
import FTQCLean.FT.MFUniversal.FinalWaits

/-!
# Non-unital noise without fresh ancillas, measurements or classical control (Section 15.4.3)

Gottesman, Section 15.4.3: if every qubit is subject to a non-unital channel in every time step,
fault-tolerant computation is possible with unitary gates only, without fresh ancillas. The used
ancillas wait until they are near the fixed state of the noise, algorithmic cooling extracts cold
ancillas, and these are used again. This file proves the statement for the measurement-free gadgets
of a general protocol and the noise that acts in every time step on every qubit.

The computer has the wires of the simulation, which hold the encoded data, and for every wire a
fixed number of registers of `3 ^ L` qubits. In the first time steps there are only the registers,
in any joint state; they wait and are cooled. Then the wires arrive in the input state of the
circuit, encoded blocks of `|0⟩`. In every time step every wire and every register is in one gate of
a layer of unitary gates, waiting being the identity gate, and after every layer the noise acts on
every qubit. There is no measurement before the end, no reset and no classical computer: bits of the
classical processing are wires like the others. The registers are a common pool, used and cooled
again and again: the register at the disposal of a location contains what an earlier location left
in it, so the cooled qubits may be correlated with the rest of the computer.

**Scope restriction (input).** The encoded blocks of `|0⟩` in which the wires arrive are without
error; they are prepared once, at the beginning, and their preparation from the registers is not
part of the simulation. The bits are read without error after the last layer of noise.

The threshold depends on the code and on the length of the Bloch vector of the fixed state, the
time of a cycle of a register depends also on the noise; neither depends on the circuit.

## Main definitions

* `MeasKit.NonUnitalSim`: the statement that the simulation of a word by the circuit of unitary
  gates under the noise is close to a given distribution.

## Main statements

* `HilbertMB.isUnitaryLoc_or_isEraseLoc`: a location of a circuit without measurement is a unitary
  gate or erases one wire.
* `MFKit.exists_closeTower`: the tower in time steps for noise close to the ideal circuit.
* `MeasKit.threshold_nonUnital_gateSet`, `StabKit.threshold_nonUnital_stabCode`: **the threshold
  theorem for non-unital noise with unitary control**, for a general protocol and for every
  stabilizer code with a logical qubit and distance at least `3`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, with Sections 10.1.1, 15.3.1, 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg
open NonUnitalQubit FreshAncilla IndependentNoise NonUnital
open WaitingAncillas hiding M2
open BravyiKoenig (IsLayer layerMat)
open scoped ComplexOrder

/-! ### The locations -/

/-- **A location of a circuit without measurement is a unitary gate or erases one wire**, which it
prepares in a pure state. -/
theorem isUnitaryLoc_or_isEraseLoc {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool}
    {k : WLoc W} (hk : k ∈ mfDomT bit) : IsUnitaryLoc k ∨ IsEraseLoc k := by
  have h := ok_of_mem_mfDomT hk
  cases k with
  | idle S =>
    exact Or.inl ⟨1, ∅, rfl, by rw [conjTranspose_one, Matrix.one_mul], isSupportedOn_one S⟩
  | hold S =>
    exact Or.inl ⟨1, S, rfl, by rw [conjTranspose_one, Matrix.one_mul], isSupportedOn_one S⟩
  | cnot a b =>
    exact Or.inl ⟨_, ∅, rfl, conjTranspose_permM_mul_self (cnotMap_involutive h.1).injective,
      isSupportedOn_cnotMap (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self b))⟩
  | had a =>
    refine Or.inl ⟨_, ∅, rfl, ?_, ?_⟩
    · rw [on1_eq_ctl1]
      exact conjTranspose_ctl1_mul_self (notMem_empty a) fun _ => by
        rw [hadM_conjTranspose, hadM_mul_self]
    · rw [on1_eq_ctl1]
      exact isSupportedOn_ctl1 (mem_singleton_self a) (empty_subset _)
  | prep S ζ =>
    have hS : ∃ q, S = {q} := by
      rcases hk with hk | ⟨a, -, e⟩
      · obtain ⟨q, hq, -⟩ := hk.2 S ζ rfl
        exact ⟨q, hq⟩
      · cases e
        exact ⟨a, rfl⟩
    obtain ⟨q, rfl⟩ := hS
    exact Or.inr ⟨q, ζ, rfl, rfl, h.2⟩
  | reset c => exact Or.inr ⟨c, _, rfl, rfl, sum_normSq_reset c⟩
  | copy q c =>
    have hqc : q ≠ c := fun e => by
      subst e
      exact Bool.false_ne_true (h.1.symm.trans h.2)
    exact Or.inl ⟨_, {q, c}, rfl, conjTranspose_permM_mul_self (cnotMap_involutive hqc).injective,
      isSupportedOn_cnotMap (mem_insert_self q {c}) (mem_insert_of_mem (mem_singleton_self c))⟩
  | bgate S g =>
    exact Or.inl ⟨_, S, rfl, conjTranspose_permM_mul_self (bgMap_injective S g),
      isSupportedOn_bgMap S g⟩
  | cpauli S q a b =>
    exact Or.inl ⟨_, S, rfl, conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_pauli1_mul_self _ _,
      isSupportedOn_ctl1 (mem_insert_self q S) (subset_insert q S)⟩
  | cphase c q j =>
    exact Or.inl ⟨_, c.toFinset, rfl, conjTranspose_ctl1_mul_self
      (fun hq => Bool.false_ne_true (h.2.symm.trans (h.1 q hq)))
      fun _ => conjTranspose_phaseM_mul_self _,
      isSupportedOn_ctl1 (mem_insert_self q _) (subset_insert q _)⟩

/-! ### The tower -/

/-- A power of `1 + x` is close to `1` for small `x`. -/
theorem exists_one_add_pow_le (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ x, 0 ≤ x → x ≤ s → (1 + x) ^ N ≤ 1 + a := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨min (1 / (N + 1)) (a / (2 * (N + 1))), lt_min (by positivity) (by positivity),
    fun x hx hxs => ?_⟩
  have h1 := (le_div_iff₀ hN).1 (hxs.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity)).1 (hxs.trans (min_le_right _ _))
  have h3 := one_add_pow_le_one_add_two_mul hx (n := N) (by nlinarith)
  nlinarith

/-- A product of factors between `0` and `c`. -/
theorem prod_le_pow_of_le {I : Type} (s : Finset I) {f : I → ℝ} {c : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ #s :=
  (prod_le_prod₀ h0 h).trans_eq (prod_const c)

section Waits

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)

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
sufficiently pure magic states and with waits in all idle time steps: it is as small as desired if
the magic states have the rate `q ≤ 1 / 500` and the other locations a sufficiently small rate. The
circuit is in time steps and has every wire in exactly one location in every time step. -/
theorem MFGad.LvlT.exists_waited_close {κ : ℝ} (hκ : 0 < κ) {R : Bool → Prop}
    (hb : X.Ws.ReadsOn R) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m) (hm15 : 15 ≤ m) :
    ∃ (k Kw : ℕ) (wt : Fin ((distN X k).padded.n + 2) → ℕ → Option (distN X k).padded.W)
      (τ : Fin (((distN X k).padded.waited Kw wt).n + 2) → ℕ) (T : ℕ),
      (∀ j s w, wt j s = some w → w ∈ (distN X k).padded.Ws.supp j) ∧
      ((distN X k).padded.waited Kw wt).Ws.ReadsOn R ∧
      (∀ j, (((distN X k).padded.waited Kw wt).Ws.supp j).card ≤ m) ∧
      ((distN X k).padded.waited Kw wt).InTimeSteps τ (T + 1) 0 ∧
      ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ q e : ℝ, 0 ≤ q → q ≤ 1 / 500 → 0 ≤ e → e ≤ e₀ →
        CohClose ((distN X k).padded.waited Kw wt).Ws.noisy X.Ws.circuit.ideal
          (fun j => if ((distN X k).padded.waited Kw wt).isT j then q else e) κ := by
  -- the rate at the locations of the circuit with magic states
  set a : ℝ := min κ 1 / 3 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : (1 + a) * (1 + a) - 1 ≤ κ := by
    have h1 := min_le_left κ 1
    have h2 := min_le_right κ 1
    nlinarith
  obtain ⟨s₁, hs₁, h₁⟩ := exists_one_add_pow_le (X.n + 2) ha0
  obtain ⟨k, e₁, he₁, hk⟩ := exists_dStepC_iterate_le hs₁
  set Y := (distN X k).padded with hY
  obtain ⟨s₂, hs₂, h₂⟩ := exists_one_add_pow_le (Fintype.card (distN X k).W) ha0
  set e' := min e₁ s₂ with he'
  have he'0 : 0 < e' := lt_min he₁ hs₂
  set Kw := m * ((distN X k).n + 2) with hKw
  have hmY : ∀ j, (Y.Ws.supp j).card ≤ m := (distN X k).card_supp_padded_le
    (fun j => (card_supp_distN_le X hm k j).trans (max_le le_rfl hm15)) (by omega)
  let τ₀ : Fin (Y.n + 2) → ℕ := fun l => min l.val ((distN X k).n + 2)
  have hτ₀ : Y.InTimeSteps τ₀ ((distN X k).n + 2 + 1) ((distN X k).n + 2) :=
    (distN X k).inTimeSteps_padded
  have hwt := Y.mem_supp_of_waitAt (τ := τ₀) (m := m) (K := (distN X k).n + 2)
  obtain ⟨s₃, hs₃, h₃⟩ := exists_one_add_pow_le Kw (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨s₄, hs₄, h₄⟩ := exists_one_add_pow_le (Kw + 1) he'0
  refine ⟨k, Kw, Y.waitAt τ₀ m ((distN X k).n + 2), Y.waitTime τ₀ m ((distN X k).n + 2),
    (distN X k).n + 2, hwt, Y.waited_readsOn _ _ (distN_readsOn hb k), fun j =>
      (Y.card_supp_waited_le _ _ hmY j).trans (max_le le_rfl (by omega)), hτ₀.waited hmY,
    min s₃ s₄, lt_min hs₃ hs₄, fun q e hq hq' he hee => ?_⟩
  have hr : ∀ b, 0 ≤ (fun b : Bool => if b then q else e) b := fun b => by
    cases b <;> assumption
  -- the circuit before the distillation
  have c0 : ∀ r : Bool → ℝ, (∀ b, 0 ≤ r b) → CohClose X.Ws.noisy X.Ws.circuit.ideal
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
    · exact add_le_add le_rfl (hk e' he'0.le (min_le_left _ _) _)
    · rw [card_univ, Fintype.card_fin]
      exact h₁ s₁ hs₁.le le_rfl
  -- the waits at the end
  let ρ : Fin (Y.n + 2) → ℝ := fun l => if Y.isT l then 1 / 250 else e'
  have hρ : ∀ l, 0 ≤ ρ l := fun l => hr1 (Y.isT l)
  have hT : ∀ j, Y.isT ((distN X k).padEmb j) = (distN X k).isT j := fun j => by
    classical
    exact congrArg (fun κ : WLoc (distN X k).W => decide (κ ∈ (tFr : Set (WLoc (distN X k).W))))
      ((distN X k).kind_padEmb j)
  have c2 : CohClose Y.Ws.noisy X.Ws.circuit.ideal ρ _ :=
    (distN X k).cohClose_padded hρ (κ := ∏ j, (1 + dStepC^[k]
      (fun b : Bool => if b then 1 / 250 else e') (X.isT j)) - 1) (by
        have h : (fun j => ρ ((distN X k).padEmb j)) = fun j =>
            (fun b : Bool => if b then 1 / 250 else e') ((distN X k).isT j) :=
          funext fun j => by simp only [ρ, hT]
        rw [h]
        exact c1)
  have b2 : ∏ l ∈ (distN X k).pads, (1 + ρ l) ≤ 1 + a := by
    have hpad : ∀ l ∈ (distN X k).pads, 1 + ρ l ≤ 1 + s₂ := fun l hl => by
      have h : ¬l.val < (distN X k).n + 2 := (mem_filter.1 hl).2
      obtain ⟨w, hw⟩ := (distN X k).padKind_of_ge h
      have h5 : Y.isT l = false := by
        rw [LvlT.isT, decide_eq_false_iff_not]
        exact fun h => WLoc.wait_notMem_tFr _ _ (Set.mem_of_eq_of_mem hw.symm h)
      have h6 : ρ l = e' := by simp [ρ, h5]
      rw [h6]
      exact add_le_add le_rfl (min_le_right _ _)
    refine (prod_le_pow_of_le _ (fun l _ => add_nonneg zero_le_one (hρ l)) hpad).trans ?_
    refine (pow_le_pow_right₀ (by linarith) (distN X k).card_pads_le).trans (h₂ s₂ hs₂.le le_rfl)
  -- the waits
  have c3 := Y.cohReduces_waited Kw (Y.waitAt τ₀ m ((distN X k).n + 2)) hwt hr
  have b3 : ∀ j, waitStep Kw (fun b : Bool => if b then q else e) (Y.isT j) ≤ ρ j := fun j => by
    have h5 := h₃ e he (hee.trans (min_le_left _ _))
    have h6 := h₄ e he (hee.trans (min_le_right _ _))
    simp only [ρ]
    cases Y.isT j
    · simp only [waitStep, Bool.false_eq_true, ite_false]
      rw [← pow_succ]
      linarith
    · simp only [waitStep, Bool.false_eq_true, ite_false, ite_true]
      nlinarith
  have c4 := (c3.mono_right (fun j => waitStep_nonneg _ hr _) b3).cohClose (fun j => hr _) c2
  refine c4.mono (le_trans (sub_le_sub_right (mul_le_mul b2 (by linarith) ?_ (by positivity)) 1)
    ha1)
  rw [add_sub_cancel]
  exact prod_nonneg fun j _ => add_nonneg zero_le_one (dStepC_iterate_nonneg hr1 k _)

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

/-- **The tower in time steps for noise close to the ideal circuit** (Gottesman, Sections 10.1.3,
15.3.1, 15.8.3): at a rate `e` that depends on the kit only, every circuit `X` whose outcome is read
from its bits is simulated with any accuracy by a sufficiently high tower over `X` with distilled
magic states, in time steps with every wire in exactly one location in every time step. -/
theorem exists_closeTower (ht : 1 ≤ t) (hM : t ≤ K.M) (hK : K.EndsInWaits) {Out : Type}
    [Fintype Out] [DecidableEq Out] (X : LvlT Out) (hb : X.Ws.ReadsOn K.code.Read) {m : ℕ}
    (hm : ∀ j, (X.Ws.supp j).card ≤ K.wires m) {e : ℝ} (he : 0 < e) (h1 : K.timeE m * e ≤ 1)
    (h2 : 16 * (e + 2 * K.timeD m * e) ≤ 1) (h3 : e + 2 * K.timeD m * e ≤ 1 / 500) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∃ (Z : LvlT Out) (τ : Fin (Z.n + 2) → ℕ) (T : ℕ),
      K.WaitTower (distN X k) l Z ∧ (∀ j, (Z.Ws.supp j).card ≤ K.wires m) ∧
      Z.InTimeSteps τ T 0 ∧ CohClose Z.Ws.noisy X.Ws.circuit.ideal (fun _ => e) κ := by
  have hw : 15 ≤ K.wires m := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨k, Kw, wt, τ, T, hwt, hbY, hmY, hτ, e₀, he₀, hc⟩ := X.exists_waited_close hκ hb
    (m := K.wires m) hm hw
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (e / e₀)
  refine ⟨k, l₀, fun l hl => ?_⟩
  obtain ⟨Z, τ', T', hZ, -, hmZ, hτ', hr⟩ := K.exists_timeTower ht hM hK _
    ((WaitTower.base.padded).waited Kw wt hwt) hbY hmY hτ l
  refine ⟨Z, τ', T' + 1, hZ, hmZ, hτ', ?_⟩
  have hel : e / 2 ^ l ≤ e₀ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he₀] at hl₀
    have h5 : (l₀ : ℝ) ≤ 2 ^ l := by
      exact_mod_cast hl.trans l.lt_two_pow_self.le
    nlinarith
  have hD := K.timeD_nonneg m
  have h4 := (hr e e he.le he.le h1 h2).cohClose (fun _ => by split_ifs <;> exact he.le)
    (hc (e + 2 * K.timeD m * e) (e / 2 ^ l) (by positivity) h3 (by positivity) hel)
  simpa only [ite_self] using h4

end MFKit

/-! ### The threshold theorem -/

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The simulation of the word `gl` with unitary gates only under the noise `Λ`** (Gottesman,
Section 15.4.3) has an outcome distribution within `ε` of `τ₀`, for `k` rounds of distillation, `l`
levels of concatenation and registers of `3 ^ L` qubits for the cooling, `N + 1` for every wire. The
wires are those of a tower `Z` of `l` levels of the kit, with waits, over the circuit of the word.
There are layers `Rs` of unitary gates on the registers and layers `Ls` of unitary gates on the
wires and the registers, every gate on at most `K.toMFKit.wires 2 * (1 + 3 ^ L)` qubits. For every
joint state `σ` of the registers at the beginning, the registers run through `Rs`, the wires arrive
in the input state of `Z`, encoded blocks in the state `|0⟩`, wires and registers run through `Ls`,
and the bits among the wires are read. The noise `Λ` acts on every qubit after every layer. -/
def NonUnitalSim {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (k l N L : ℕ)
    (Λ : KrausFamily F2 F2) (τ₀ : (ι → F2) → ℝ) (ε : ℝ) : Prop :=
  ∃ (Z : LvlT (ι → F2)) (Rs : List (List (BravyiKoenig.Gate (PoolQ Z.W N L))))
    (Ls : List (List (BravyiKoenig.Gate (CoolQ Z.W N L)))),
    K.toMFKit.WaitTower (distN (wordMF gl).comp k) l Z ∧
    (∀ gs ∈ Rs, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ 3 ^ L) ∧
    (∀ gs ∈ Ls, IsLayer gs ∧ ∀ g ∈ gs, g.supp.card ≤ K.toMFKit.wires 2 * (1 + 3 ^ L)) ∧
    ∀ σ : Op (PoolQ Z.W N L), σ.PosSemidef → σ.trace = 1 →
      statDist (poolOut Z.Ws.read ((noisyRun Λ (Ls.map layerMat)).map
        (withPool (vecMulVec Z.Ws.input (star Z.Ws.input))
          ((noisyRun Λ (Rs.map layerMat)).map σ)))) τ₀ ≤ ε

/-- **The threshold theorem for non-unital noise with unitary control and without fresh ancillas**
(Gottesman, Section 15.4.3). Let `K` be a kit of gadgets of a general protocol that tolerates `t ≥
1` faults. For every `r > 0` there are a number `L` of levels of cooling and a strength `δ₀ > 0` of
the noise with the following property. Let `Λ` be a non-unital channel on a qubit within `δ₀` of the
identity in diamond norm, with a fixed state whose Bloch vector has length at least `r`. There is a
time `N` of a cycle of waiting and cooling such that for every finite family of unitary gates, every
circuit `c` of gates of the family applied to `|0…0⟩` and every `ε > 0` there are a word `gl` of at
most `Ks |c| log (2 + 2 |c| / ε) ^ 4` elementary gates and a number `k` of rounds of distillation
such that for all sufficiently high numbers `l` of levels the circuit of unitary gates
`NonUnitalSim`, in which `Λ` acts on every qubit in every time step and the ancillas are taken from
a pool of qubits that wait, are cooled, are used, and wait again, has an outcome distribution within
`ε` of the measurement distribution of `c`. -/
theorem threshold_nonUnital_gateSet (ht : 1 ≤ t) {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ Λ : KrausFamily F2 F2, Λ.IsTP → Λ.map half ≠ half →
      diamondNorm (Λ.map - LinearMap.id) ≤ δ₀ → ∀ ρ : M2, ρ.trace = 1 → Λ.map ρ = ρ →
      r ^ 2 ≤ 2 * hsNormSq (ρ - half) →
      ∃ N : ℕ, ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
        [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
        ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (c : List (Σ g, κ g ↪ ι)) {ε : ℝ}, 0 < ε →
          ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
            (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
            ∀ l, l₀ ≤ l → K.NonUnitalSim gl k l N L Λ (gateSetLaw U c) ε := by
  obtain ⟨e, he, h1, h2, h3⟩ := K.toMFKit.exists_rate 2
  obtain ⟨L, δ₁, hδ₁, hcool⟩ := exists_cycle_close hr (half_pos he)
  set w := K.toMFKit.wires 2 with hw
  have hw15 : 15 ≤ w := (le_max_right _ _).trans (le_max_left _ _)
  clear_value w
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  refine ⟨L, min δ₁ (e / (2 * (w * (1 + 3 ^ L)))), lt_min hδ₁ (by positivity),
    fun Λ hΛ hnon hδ ρ hρ1 hρΛ hrρ => ?_⟩
  obtain ⟨W, k₀, hW, hcyc⟩ := hcool Λ hΛ hnon (hδ.trans (min_le_left _ _)) ρ hρ1 hρΛ hrρ
  -- the steps of a cycle
  set l₁ : List (Op (CIdx L)) := List.replicate k₀ 1 ++ coolSteps W L with hl₁
  have hiso : ∀ U ∈ l₁, Uᴴ * U = 1 := fun U hU => by
    rcases List.mem_append.1 hU with hU | hU
    · rw [List.eq_of_mem_replicate hU, conjTranspose_one, Matrix.one_mul]
    · exact coolSteps_isometry hW U hU
  let u : ℕ → Matrix.unitaryGroup (Bits L) ℂ := fun i =>
    if h : i < l₁.length then
      ⟨l₁[i], mem_unitaryGroup_iff'.2 (hiso _ (List.getElem_mem h))⟩ else 1
  have hu : (List.range l₁.length).map (fun i => (u i).val) = l₁ := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range]
    exact congrArg Subtype.val (dite_eq_left hi')
  refine ⟨l₁.length, fun {G} _ {κ} _ _ _ U => ?_⟩
  obtain ⟨Ks, hK0, hKs⟩ := exists_word_approx U
  refine ⟨Ks, hK0, fun {ι} _ _ c {ε} hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hKs c (half_pos hε)
  have hM : t ≤ K.toMFKit.M := by
    have h5 := K.two_mul_lt
    change t ≤ K.bodyM + 2 * Fintype.card K.X
    rw [bodyM]
    omega
  obtain ⟨k, l₀, hkl⟩ := K.toMFKit.exists_closeTower ht hM K.endsInWaits (wordMF gl).comp
    (CTSpec.comp_readsOn fun _ _ h => awMF_readsBits _ _ _ _ fun w hw => h w (K.toMFKit.code.reads _
      hw)) (m := 2) (fun j =>
      ((wordMF gl).card_supp_comp_le (card_supp_wordMF_le gl) j).trans (le_max_left _ _)) he h1 h2
    h3
    (κ := min ε (1 / 2)) (by positivity)
  refine ⟨gl, k, l₀, hlen, fun l hl => ?_⟩
  obtain ⟨Z, τ, T, hZ, hmZ, ⟨hτ1, hτ2, hτ3⟩, hc⟩ := hkl l hl
  rw [CTSpec.ideal_comp, ideal_wordMF] at hc
  have hrate : ∀ j, ((Z.Ws.supp j).card : ℝ) * (1 + 3 ^ L) * (e / (2 * (w * (1 + 3 ^ L)))) +
      e / 2 ≤ e := fun j => by
    have h5 : ((Z.Ws.supp j).card : ℝ) ≤ w := by exact_mod_cast (hmZ j).trans_eq hw.symm
    have h6 : ((Z.Ws.supp j).card : ℝ) * (1 + 3 ^ L) * (e / (2 * (w * (1 + 3 ^ L)))) ≤
        w * (1 + 3 ^ L) * (e / (2 * (w * (1 + 3 ^ L)))) := by gcongr
    have h7 : w * (1 + 3 ^ L) * (e / (2 * (w * (1 + 3 ^ L)))) = e / 2 := by field_simp
    linarith
  obtain ⟨Rs, Ls, hRs, hLs, h⟩ := Z.Ws.exists_coolCircuit hΛ hτ1 hτ2
    (fun w s hs => by
      obtain ⟨j, hj, h5, h6⟩ := hτ3 w s hs
      exact ⟨j, hj, by omega⟩) (fun j => isUnitaryLoc_or_isEraseLoc (Z.hdom j))
    (k := w) (by omega) (fun j => (hmZ j).trans_eq hw.symm) u (hδ.trans (min_le_right _ _))
    (half_pos he).le (by rw [hu]; exact hcyc) (ρ := fun _ => e) hrate hc
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨Z, Rs, Ls, hZ, hRs, hw ▸ hLs, fun σ hσ hσ1 => ?_⟩
  have h5 := (h σ hσ hσ1).trans (min_le_left _ _)
  refine (statDist_triangle _ (wordLaw gl) _).trans ?_
  have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [statDist]
  linarith

end MeasKit

namespace StabKit

/-- **The threshold theorem for non-unital noise with unitary control, for every stabilizer code**
(Gottesman, Section 15.4.3, with Section 15.3.1): the statement of
`MeasKit.threshold_nonUnital_gateSet` for the gadgets of a stabilizer code with at least one logical
qubit and distance at least `2 t + 1`, `t ≥ 1`. If the code has several logical qubits, the gadgets
are those of a subcode with one logical qubit. -/
theorem threshold_nonUnital_stabCode {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀}
    {t : ℕ} (hk : 0 < S.numLogical) (ht : 1 ≤ t) (hd : S.DistGE (2 * t + 1)) :
    ∃ (S' : StabCode ι₀) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)), ∀ {r : ℝ}, 0 < r →
      ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ Λ : KrausFamily F2 F2, Λ.IsTP → Λ.map half ≠ half →
        diamondNorm (Λ.map - LinearMap.id) ≤ δ₀ → ∀ ρ : M2, ρ.trace = 1 → Λ.map ρ = ρ →
        r ^ 2 ≤ 2 * hsNormSq (ρ - half) →
        ∃ N : ℕ, ∀ {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
          [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
          (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ),
          ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
            (c : List (Σ g, κ g ↪ ι)) {ε : ℝ}, 0 < ε →
            ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
              (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
              ∀ l, l₀ ≤ l → (stabKit hk' hd').NonUnitalSim gl k l N L Λ (gateSetLaw U c) ε := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  exact ⟨S', hk', hd', fun hr => (stabKit hk' hd').threshold_nonUnital_gateSet ht hr⟩

end StabKit

end HilbertMB
