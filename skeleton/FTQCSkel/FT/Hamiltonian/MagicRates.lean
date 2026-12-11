/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.MagicAmplitude
import FTQCSkel.FT.Hamiltonian.MagicReduction

/-!
# Coherent level reduction for a tower with magic states: two rates

Lemma 15.7 for the injection rectangles. In the tower `MInj.jlevel` a fault in the encoder of a
register qubit makes the first rectangle on this qubit bad at the level below. The fault-path
operators are therefore locally bounded with two rates: `ω` at the first location on every
register qubit and `c` at the other locations. One level maps

`c ↦ p_c = 10484640 c ^ 2`,  `ω ↦ (1 + ω) (1 + c) ^ 17 (1 + p_c) - 1`:

the first is the bound of the truncated extended rectangles of the Clifford tower; the second
counts the `18` locations of an encoder (its first location at the rate `ω`) and one bad
rectangle. Down the tower `c` decreases doubly exponentially and `ω` stays below
`ω + 36 c (1 + ω)`.

## Main definitions

* `QHam.rate2 lv c ω`: the two rates of a level.
* `QHam.cAmp`, `QHam.wAmp`: the rates at the level `0` after `n` level reductions.
* `QHam.jpush M n Wt`: the fault-path operators of the level `n` grouped by their bad set at the
  level `0`.

## Main statements

* `QHam.jbad_eq`: the bad locations for faults `Φ` are those of the faults of `Φ` in the
  simulation, and the first rectangles of the register qubits whose encoder has a fault.
* `QHam.norm_sum_superset_jbad_le`: Lemma 15.7 for one level with two rates.
* `QHam.isLocallyBounded_jpush`: the same down the tower.
* `QHam.cAmp_eq`, `QHam.wAmp_le`: the rates in closed form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312) with eqs. (15.59)-(15.104), applied to the gadgets with
magic states of Section 13.2.
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh CoherentTower

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The two rates of a level**: `ω` at the first location on every register qubit, `c` at
the other locations. -/
noncomputable def rate2 (lv : JLevel A R) (c ω : ℝ) (l : lv.B.L) : ℝ :=
  open Classical in if ∃ r, lv.wl r = l then ω else c

/-- The rate of the ordinary locations at the level `0` after `n` level reductions. -/
noncomputable def cAmp : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => cAmp n (cohS * c ^ 2)

/-- The rate of the first locations on the register qubits at the level `0` after `n` level
reductions. -/
noncomputable def wAmp : ℕ → ℝ → ℝ → ℝ
  | 0, _, ω => ω
  | n + 1, c, ω => wAmp n (cohS * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)

/-- The rate of the ordinary locations in closed form: `p_th (c / p_th) ^ (2 ^ n)` with
`p_th = 1 / 10484640`. -/
theorem cAmp_eq : ∀ (n : ℕ) (c : ℝ), cAmp n c = (cohS * c) ^ (2 ^ n) / cohS
  | 0, c => by
    rw [cAmp, pow_zero, pow_one, mul_div_cancel_left₀ _ cohS_pos.ne']
  | n + 1, c => by
    rw [cAmp, cAmp_eq n, Nat.pow_succ', pow_mul]
    ring

/-- The rate of the first locations on the register qubits is nonnegative. -/
theorem wAmp_nonneg : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → 0 ≤ wAmp n c ω
  | 0, _, _, _, hω => hω
  | n + 1, c, ω, hc, hω => by
    have h1 : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) := by
      have := cohS_pos
      refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith))) (by nlinarith [sq_nonneg c])
    exact wAmp_nonneg n (by have := cohS_pos; positivity) (by linarith)

/-- For `0 ≤ c ≤ 1 / 20969280`, `(1 + c) ^ 17 ≤ 1 + 17 c + 289 c ^ 2`. -/
theorem one_add_pow_seventeen_le {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 1 / 20969280) :
    (1 + c) ^ 17 ≤ 1 + 17 * c + 289 * c ^ 2 := by
  have h1 : (1 + c) ^ 17 ≤ Real.exp (17 * c) := by
    rw [show 17 * c = (17 : ℕ) * c by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) _
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 17 * c)
    (by rw [abs_le]; constructor <;> linarith))).2
  nlinarith

/-- The step of `wAmp_le`: for `0 ≤ c ≤ 1 / 20969280` and `0 ≤ c' ≤ c / 2`,
`(1 + c) ^ 17 (1 + c') (1 + 36 c') ≤ 1 + 36 c`. -/
theorem wAmp_step_le {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ 1 / 20969280) (hc' : 0 ≤ c')
    (hcc : c' ≤ c / 2) : (1 + c) ^ 17 * (1 + c') * (1 + 36 * c') ≤ 1 + 36 * c := by
  have e1 : (1 + c) ^ 17 * (1 + c') * (1 + 36 * c') ≤
      (1 + 17 * c + 289 * c ^ 2) * (1 + c / 2) * (1 + 18 * c) := by
    have : 1 + 36 * c' ≤ 1 + 18 * c := by linarith
    gcongr
    exact one_add_pow_seventeen_le hc h
  refine e1.trans ?_
  nlinarith [mul_nonneg hc hc, mul_nonneg (mul_nonneg hc hc) hc]

/-- The bound of `wAmp_le` in multiplicative form: `1 + ω_n ≤ (1 + ω) (1 + 36 c)`. -/
theorem one_add_wAmp_le : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → cohS * c ≤ 1 / 2 → 0 ≤ ω →
    1 + wAmp n c ω ≤ (1 + ω) * (1 + 36 * c)
  | 0, c, ω, hc, _, hω => by
    rw [wAmp]
    nlinarith
  | n + 1, c, ω, hc, hh, hω => by
    have hS := cohS_pos
    have hc2 : c ≤ 1 / 20969280 := by
      rw [cohS_eq] at hh
      linarith
    have hc' : 0 ≤ cohS * c ^ 2 := by positivity
    have hcc : cohS * c ^ 2 ≤ c / 2 := by
      have : cohS * c ^ 2 = (cohS * c) * c := by ring
      rw [this]
      nlinarith
    have hh' : cohS * (cohS * c ^ 2) ≤ 1 / 2 := by
      have : cohS * (cohS * c ^ 2) = (cohS * c) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hS.le hc]
    have hω' : 0 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 := by
      have : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith))) (by linarith)
      linarith
    rw [wAmp]
    refine (one_add_wAmp_le n hc' hh' hω').trans ?_
    have hstep := wAmp_step_le hc hc2 hc' hcc
    calc (1 + ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)) * (1 + 36 * (cohS * c ^ 2))
        = (1 + ω) * ((1 + c) ^ 17 * (1 + cohS * c ^ 2) * (1 + 36 * (cohS * c ^ 2))) := by
          ring
      _ ≤ (1 + ω) * (1 + 36 * c) := by gcongr

/-- **The rate of the first locations on the register qubits stays bounded down the tower**:
below half the threshold, `ω_n ≤ ω + 36 c (1 + ω)` at every level. -/
theorem wAmp_le : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → cohS * c ≤ 1 / 2 → 0 ≤ ω →
    wAmp n c ω ≤ ω + 36 * c * (1 + ω) := fun n _ _ hc hh hω => by
  have := one_add_wAmp_le n hc hh hω
  nlinarith

open Classical in
-- SKEL unit=g15.magic_rates size=L route=wl r consumes no link; gadget sites lie in one exRec
/-- **The bad locations of a level with an injection prefix.** For faults `Φ` of the next level,
the bad locations are the bad locations of the faults of `Φ` in the simulation, together with
the first location on every register qubit whose encoder has a fault: such a location consumes
no error correction of an earlier rectangle, so its seven faulty gadget locations make it bad
and change no other truncated extended rectangle. -/
theorem jbad_eq (lv : JLevel A R) (hg : JGood A lv) (Φ : Finset lv.next.B.L) :
    jbad lv Φ = badX (fixT lv.B lv.regT).nodup
        (Φ.preimage (Sum.inr : (sft (fixT lv.B lv.regT)).L → lv.next.B.L)
          Sum.inr_injective.injOn) ∪
      (univ.filter fun r => ∃ k, (Sum.inl (r, k) : lv.next.B.L) ∈ Φ).image lv.wl := by
  sorry

section Push

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.magic_rates size=L route=jbad_eq, expand over the register qubits, HasRepW
/-- **Lemma 15.7 for one level of a tower with magic states** (eqs. (15.91)-(15.96) with two
rates). If the fault-path operators of the next level are locally bounded with the rates
`(c, ω)` and `(1 + 4 c) ^ 810 ≤ 2`, the sum of the operators whose bad set contains `T` has norm
at most the product over `T` of the rates `(10484640 c ^ 2, (1 + ω) (1 + c) ^ 17
(1 + 10484640 c ^ 2) - 1)` of the level. -/
theorem norm_sum_superset_jbad_le (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω))
    (T : Finset lv.B.L) :
    ‖∑ Φ with T ⊆ jbad lv Φ, Wt Φ‖ ≤ ∏ l ∈ T, rate2 lv (cohS * c ^ 2)
      ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) l := by
  sorry

/-- **The level weights of one level are locally bounded** with the rates of the level. -/
theorem isLocallyBounded_jbad (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω)) :
    IsLocallyBounded (fun Ω : Finset lv.B.L => ∑ Φ with jbad lv Φ = Ω, Wt Φ)
      (rate2 lv (cohS * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)) :=
  NonMarkovianLevel.isLocallyBounded_levelWeight (bad := jbad lv) (AddMonoidHom.id E)
    (fun _ => le_rfl) (norm_sum_superset_jbad_le lv hg hc hω hsmall hW)

/-- **The fault-path operators of the level `n`, grouped by their bad set at the level `0`.** -/
noncomputable def jpush (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevel M n).B.L → E)
    (Ω : Finset (jlevel M 0).B.L) : E :=
  ∑ Φ with jbadTo M n Φ = Ω, Wt Φ

omit [NormedSpace ℝ E] in
/-- A sum over the fault paths of the level `n` whose bad set at the level `0` satisfies `P` is
the sum of the grouped operators over the sets satisfying `P`. -/
theorem sum_jpush (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevel M n).B.L → E)
    (P : Finset (jlevel M 0).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpush M n Wt Ω = ∑ Φ with P (jbadTo M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadTo M n Φ))
    (t := univ.filter P) (g := jbadTo M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpush, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

/-- **Lemma 15.7 for every level of a tower with magic states, concatenated.** If the
fault-path operators of the level `n` are locally bounded with the rates `(c, ω)` and `c` is at
most half the threshold `1 / 10484640`, the operators grouped at the level `0` are locally
bounded with the rates `(cAmp n c, wAmp n c ω)`. -/
theorem isLocallyBounded_jpush (M : MagicIn A R) :
    ∀ (n : ℕ) (Wt : Finset (jlevel M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      cohS * c ≤ 1 / 2 → IsLocallyBounded Wt (rate2 (jlevel M n) c ω) →
        IsLocallyBounded (jpush M n Wt) (rate2 (jlevel M 0) (cAmp n c) (wAmp n c ω)) := by
  intro n
  induction n with
  | zero =>
    intro Wt c ω _ _ _ hW
    have h : jpush M 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h]
    exact hW
  | succ n ih =>
    intro Wt c ω hc hω hh hW
    have hS := cohS_pos
    have hc2 : c ≤ 1 / 10484640 := by
      rw [cohS_eq] at hh
      linarith
    have hstep := isLocallyBounded_jbad (jlevel M n) (jgood_level M n) hc hω
      (small_cohS hc hc2) hW
    have hh' : cohS * (cohS * c ^ 2) ≤ 1 / 2 := by
      have : cohS * (cohS * c ^ 2) = (cohS * c) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hS.le hc]
    have hω' : 0 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 := by
      have : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith))) (by nlinarith [sq_nonneg c])
      linarith
    have h := ih _ (by positivity) hω' hh' hstep
    have he : jpush M (n + 1) Wt =
        jpush M n (fun Ω => ∑ Φ with jbad (jlevel M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact sum_filter_comp_eq (jbad (jlevel M n)) (jbadTo M n) Wt Ω
    rw [he]
    exact h

end Push

end QHam
