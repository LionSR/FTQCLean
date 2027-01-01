/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.UnivLevel

/-!
# The rates along the levels of the simulation of a universal circuit

The rates of the locations that are not arriving states follow the flow `AGP.Grid.flow` of the
circuits without arriving states, so they tend to zero below the same threshold. The rate of an
arriving state increases at every level by the rate of its encoder. The increments are proportional
to the rates of the level, so their sum converges; it is computed along the list of rates that the
kernel checks (`AGP.Grid.injN`).

## Main definitions

* `AGP.Grid.profU`: the rates of the kinds of locations with the rate `w` of the arriving states.
* `AGP.Grid.injN`: the sum of the rates of the encoders along a list of rates.

## Main statements

* `AGP.Grid.ideal_gl_zero`: **the ideal outcome distribution of the simulation is that of the
  circuit.**
* `AGP.Grid.exists_reduceU_chain`: several levels, along a list of rates checked by the kernel.
* `AGP.Grid.exists_reduceU_small`: any number of levels for small rates.
* `AGP.Grid.card_levA_le`: the number of locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 14.6 and 14.7, Sections 13.4 and 15.2.3; K. M. Svore, D. P. DiVincenzo and
B. M. Terhal, arXiv:quant-ph/0604090, Section 4; A. M. Stephens, A. G. Fowler and
L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

open Finset Matrix

namespace AGP

namespace Grid

open CSSTower (Sch)

variable {Out : Type} {tw : Bool} {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}
  {bas : (x.1.L → Bool) → x.1.L → Bool} {rk : x.1.L → ℕ} {fr : x.1.L → Bool}
  {hc : CSSInput.CausalB (arrC x.1 x.2) bas rk} {ρ : Matrix (x.1.Q → F2) (x.1.Q → F2) ℂ}
  {hρ : MTower.IsDensity ρ}

/-! ### Level zero -/

/-- **Level zero is the universal circuit.** -/
theorem gl_zero (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) :
    gl tw fr hc hρ 0 = BS5Tower.ulevel0 (univ hc hρ) := by
  have h1 : (gl tw fr hc hρ 0).basK = bas := by
    funext κ s
    change (if bas κ s then freeB x.1.basis fr s else x.1.basis s) = bas κ s
    cases hfr : fr s with
    | false =>
      rw [hb κ s hfr]
      simp [freeB, hfr]
    | true =>
      obtain ⟨⟨s, op⟩, hx, rfl⟩ := List.mem_map.mp (x.1.complete s)
      rw [((hf s op hx).1 hfr).1]
      cases bas κ s <;> simp [freeB, hfr]
  have h2 : (gl tw fr hc hρ 0).roK = fun _ r => r := by
    funext κ r l
    exact ite_self _
  have h3 : (gl tw fr hc hρ 0).inp = ρ := by
    funext U V
    have h0 : ∀ W : x.1.Q → F2, CSSInput.offL (id : x.1.Q → x.1.Q) W = 0 := fun W => by
      funext q
      simp [CSSInput.offL]
    change (if CSSInput.offL (id : x.1.Q → x.1.Q) U = 0 ∧
      CSSInput.offL (id : x.1.Q → x.1.Q) V = 0 then ρ (U ∘ id) (V ∘ id) else 0) = ρ U V
    rw [ite_eq_left ⟨h0 U, h0 V⟩]
    rfl
  change (⟨(gl tw fr hc hρ 0).B, (gl tw fr hc hρ 0).basK, (gl tw fr hc hρ 0).roK,
    (gl tw fr hc hρ 0).own, (gl tw fr hc hρ 0).inp⟩ : BS5Tower.ULevel (univ hc hρ)) = _
  rw [h1, h2, h3]
  rfl

variable [DecidableEq Out]

/-- **The outcome distribution of level zero with faults** is that of the universal circuit with
these faults, by the Born rule. -/
theorem physLaw_gl_zero (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) (F : x.1.L → CSSTower.Fault) (o : Out) :
    (gl tw fr hc hρ 0).physLaw F o = ∑ r, if x.1.readout r = o then
      CSSInput.recDistI (CSSInput.rebase (arrC x.1 x.2) (bas r)) ρ F r else 0 := by
  have key : ∀ lv : BS5Tower.ULevel (univ hc hρ), lv = BS5Tower.ulevel0 (univ hc hρ) →
      ∀ (F : lv.B.L → CSSTower.Fault) (G : x.1.L → CSSTower.Fault), HEq F G →
        lv.physLaw F o = ∑ r, if x.1.readout r = o then
          CSSInput.recDistI (CSSInput.rebase (arrC x.1 x.2) (bas r)) ρ G r else 0 := by
    rintro _ rfl F G h
    obtain rfl := eq_of_heq h
    have hd : ∀ r, (BS5Tower.ulevel0 (univ hc hρ)).dec r = r := fun r =>
      ((BS5Tower.ULevel.roK_eq_iff (BS5Tower.ugood_level0 (univ hc hρ)) r r).mp rfl).symm
    unfold BS5Tower.ULevel.physLaw
    refine sum_congr rfl fun r _ => ?_
    rw [hd]
    rfl
  exact key _ (gl_zero hf hb) F F HEq.rfl

/-- **The ideal outcome distribution of the simulation is that of the universal circuit**, by the
Born rule. -/
theorem ideal_gl_zero (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) :
    (gl tw fr hc hρ 0).physLaw 0 = (univ hc hρ).bornLaw :=
  funext fun o => physLaw_gl_zero hf hb 0 o

/-! ### The kinds and the number of the locations -/

omit [DecidableEq Out] in
theorem kindU_lt (C : CSSTower.Circuit Out) (σ : C.L → Sch) (l : C.L) : kindU C σ l < 4 := by
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (C.complete l)
  rw [kindU_eq hx]
  have h := opKind_lt (σ l).1 op
  split_ifs <;> omega

omit [DecidableEq Out] in
/-- **The number of locations of a level** of the simulation of a circuit with arriving states. -/
theorem card_levA_le (h : PlacedA tw x.1 x.2) :
    ∀ k, Fintype.card (lev tw x k).1.L ≤ 1737 ^ k * Fintype.card x.1.L
  | 0 => (one_mul _).ge
  | k + 1 => by
    refine (card_ft_le (h.lev k)).trans ((Nat.mul_le_mul_left _ (card_levA_le h k)).trans_eq ?_)
    rw [pow_succ]
    ring

/-! ### The rates along the levels -/

/-- **The rates of the kinds of locations**, with the rate `w` of the arriving states. -/
noncomputable def profU (a : ℕ × ℕ × ℕ) (w : ℝ) (j : ℕ) : ℝ := if j = 3 then w else prof a j

/-- **The sum of the rates of the encoders** of an arriving state along a list of rates, in units of
`1 / 10 ^ 14`. -/
def injN : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | _, [] => 0
  | a, b :: l => b.2.1 + 7 * a.1 + 6 * a.2.1 + 14 * a.2.2 + injN b l

omit [DecidableEq Out] in
/-- The kinds of the locations of a level, with the arriving states. -/
abbrev kindA (tw : Bool) (x : (C : CSSTower.Circuit Out) × (C.L → Sch)) (k : ℕ) :
    (lev tw x k).1.L → ℕ :=
  kindU (lev tw x k).1 (lev tw x k).2

/-- One step of the flow reads the rates of the locations that are not arriving states. -/
theorem flow_congr {R R' : ℕ → ℝ} (h0 : R 0 = R' 0) (h1 : R 1 = R' 1) (h2 : R 2 = R' 2) (j : ℕ) :
    flow tw j R = flow tw j R' := by
  have h : rates tw j R = rates tw j R' := by
    funext k
    simp only [rates, placeRate, h0, h1, h2]
  rw [flow, flow, h]

variable [Fintype Out]

/-- **Several levels of the simulation of a universal circuit**, along a list of rates checked by
the kernel: from the rates `a` to the rates at most `AGP.Grid.small tw`, and from the rate `w` of an
arriving state to `w` and the rates of its encoders. -/
theorem exists_reduceU_chain (hp : PlacedA tw x.1 x.2)
    (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) {I : Type*} [Fintype I] (k : ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ) (w : ℝ), 0 ≤ w → chain tw a l = true →
      ∀ ν : AdvNoise (BS5Tower.pnoisy (gl tw fr hc hρ (k + l.length))
          (ugood_gl hf hb (k + l.length))) I,
        (∀ s, ν.rate s ≤ profU a w (kindA tw x (k + l.length) s)) →
        ∃ ν' : AdvNoise (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)) I,
          ν'.out = ν.out ∧ ∀ s, ν'.rate s ≤
            if kindA tw x k s = 3 then w + injN a l / den else small tw
  | [], a, w, hw, ha, ν, hν => by
    have hν' : ∀ s, ν.rate s ≤ profU a w (kindA tw x k s) := hν
    refine ⟨ν, rfl, fun s => (hν' s).trans ?_⟩
    simp only [chain, Bool.and_eq_true, Nat.ble_eq] at ha
    have hd := den_pos
    have key : ∀ n : ℕ, n ≤ den / (if tw then 10 ^ 7 else 10 ^ 6) → (n : ℝ) / den ≤ small tw := by
      intro n hn
      rw [div_le_iff₀ hd]
      refine (Nat.cast_le (α := ℝ).mpr hn).trans ?_
      cases tw <;> norm_num [small, den]
    unfold profU
    split_ifs with h3
    · simp [injN]
    · unfold prof
      split
      · exact key _ ha.1.1
      · exact key _ ha.1.2
      · exact key _ ha.2
  | b :: l, a, w, hw, ha, ν, hν => by
    rw [chain, Bool.and_eq_true] at ha
    have hd := den_pos
    have hfl : ∀ j, flow tw j (profU a w) = flow tw j (prof a) := flow_congr rfl rfl rfl
    have hflow : ∀ j < 3, flow tw j (profU a w) ≤ profU b (w + (b.2.1 + 7 * a.1 + 6 * a.2.1 +
        14 * a.2.2 : ℕ) / den) j := fun j hj => by
      rw [hfl, profU, ite_eq_right (by omega)]
      exact flow_le_of_stepOK ha.1 hj (prof_nonneg a 0) (prof_le_of_stepOK ha.1) (prof_nonneg a 2)
        fun _ => le_rfl
    obtain ⟨ν₁, h1, h2⟩ := exists_reduceU (hc := hc) (hρ := hρ) hp hf hb (k + l.length)
      (R := profU a w)
      (R' := profU b (w + (b.2.1 + 7 * a.1 + 6 * a.2.1 + 14 * a.2.2 : ℕ) / den))
      (prof_nonneg a 0) (prof_le_of_stepOK ha.1) (prof_nonneg a 2) hw hflow (by
        have h4 := flow_le_of_stepOK ha.1 (j := 1) (by norm_num) (prof_nonneg a 0)
          (prof_le_of_stepOK ha.1) (prof_nonneg a 2) fun _ => le_rfl
        rw [hfl]
        change _ + (w + 7 * prof a 0 + 6 * prof a 1 + 14 * prof a 2) ≤ w + _
        push_cast
        simp only [prof, add_div, mul_div_assoc] at h4 ⊢
        linarith) I ν hν
    obtain ⟨ν₂, h3, h4⟩ := exists_reduceU_chain hp hf hb k l b _ (by positivity) ha.2 ν₁ h2
    refine ⟨ν₂, h3.trans h1, fun s => (h4 s).trans_eq ?_⟩
    simp only [injN]
    push_cast
    split_ifs
    · ring
    · rfl

theorem sqC_mul_le_half {q : ℝ} (hq : q ≤ small tw) : sqC tw * q ≤ 1 / 2 := by
  have h : (sqC tw : ℝ) * small tw ≤ 1 / 2 := by cases tw <;> norm_num [sqC, small]
  exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans h

/-- **Any number of levels for small rates**: the rates of the locations that are not arriving
states decrease quadratically, and the rate of an arriving state increases by at most `55` times
the initial rate. -/
theorem exists_reduceU_small (hp : PlacedA tw x.1 x.2)
    (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l) {I : Type*} [Fintype I] (k : ℕ) :
    ∀ (m : ℕ) (q w : ℝ), 0 ≤ q → q ≤ small tw → 0 ≤ w →
      ∀ ν : AdvNoise (BS5Tower.pnoisy (gl tw fr hc hρ (k + m)) (ugood_gl hf hb (k + m))) I,
        (∀ s, ν.rate s ≤ if kindA tw x (k + m) s = 3 then w else q) →
        ∃ ν' : AdvNoise (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)) I,
          ν'.out = ν.out ∧ ∀ s, ν'.rate s ≤
            if kindA tw x k s = 3 then w + 55 * q else (fun q : ℝ => sqC tw * q ^ 2)^[m] q
  | 0, q, w, hq0, _, _, ν, hν => by
    have hν' : ∀ s, ν.rate s ≤ if kindA tw x k s = 3 then w else q := hν
    refine ⟨ν, rfl, fun s => (hν' s).trans ?_⟩
    split_ifs
    · linarith
    · exact le_rfl
  | m + 1, q, w, hq0, hq, hw, ν, hν => by
    have hc2 := sqC_mul_le_half hq
    have hc0 : (0 : ℝ) ≤ sqC tw := Nat.cast_nonneg _
    have hs : (sqC tw : ℝ) * q ^ 2 ≤ q / 2 := by nlinarith
    have hfl : ∀ j < 3, flow tw j (fun j => if j = 3 then w else q) ≤ sqC tw * q ^ 2 :=
      fun j hj => (flow_congr (R' := fun _ => q) rfl rfl rfl j).trans_le
        (flow_le_sq tw hj hq0 le_rfl hq0 hq fun _ => le_rfl)
    obtain ⟨ν₁, h1, h2⟩ := exists_reduceU (hc := hc) (hρ := hρ) hp hf hb (k + m)
      (R := fun j => if j = 3 then w else q)
      (R' := fun j => if j = 3 then w + 27 * q + sqC tw * q ^ 2 else sqC tw * q ^ 2)
      hq0 le_rfl hq0 hw (fun j hj => (hfl j hj).trans_eq (ite_eq_right (by omega)).symm) (by
        have h4 := hfl 1 (by norm_num)
        change _ + (w + 7 * q + 6 * q + 14 * q) ≤ w + 27 * q + sqC tw * q ^ 2
        linarith) I ν hν
    obtain ⟨ν₂, h3, h4⟩ := exists_reduceU_small hp hf hb k m (sqC tw * q ^ 2)
      (w + 27 * q + sqC tw * q ^ 2) (by positivity) (by linarith) (by positivity) ν₁ h2
    refine ⟨ν₂, h3.trans h1, fun s => (h4 s).trans ?_⟩
    split_ifs
    · linarith
    · exact le_rfl

/-- **The rates tend to zero doubly exponentially.** -/
theorem iterate_sq_le (tw : Bool) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ small tw) (m : ℕ) :
    0 ≤ (fun q : ℝ => sqC tw * q ^ 2)^[m] q ∧
      (fun q : ℝ => sqC tw * q ^ 2)^[m] q ≤ (1 / 2) ^ 2 ^ m := by
  have hc1 : (1 : ℝ) ≤ sqC tw := by cases tw <;> norm_num [sqC]
  have key : ∀ m : ℕ, 0 ≤ (fun q : ℝ => sqC tw * q ^ 2)^[m] q ∧
      sqC tw * (fun q : ℝ => sqC tw * q ^ 2)^[m] q ≤ (1 / 2) ^ 2 ^ m := fun m => by
    induction m with
    | zero => exact ⟨hq0, by simpa using sqC_mul_le_half hq⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨mul_nonneg (by positivity) (sq_nonneg _), ?_⟩
      calc (sqC tw : ℝ) * (sqC tw * ((fun q : ℝ => sqC tw * q ^ 2)^[m] q) ^ 2)
          = (sqC tw * (fun q : ℝ => sqC tw * q ^ 2)^[m] q) ^ 2 := by ring
        _ ≤ ((1 / 2) ^ 2 ^ m) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by positivity) ih.1) ih.2 2
        _ = (1 / 2) ^ 2 ^ (m + 1) := by rw [← pow_mul, pow_succ]
  exact ⟨(key m).1, (le_mul_of_one_le_left (key m).1 hc1).trans (key m).2⟩

end Grid

end AGP
