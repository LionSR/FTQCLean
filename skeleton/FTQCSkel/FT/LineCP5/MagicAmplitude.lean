/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicPaths
import FTQCLean.FT.LineCP5.UnivPaths
import FTQCLean.FT.Hamiltonian.MagicRates
/-!
# Fault-path amplitudes of the line tower with magic states prepared on the line

Gottesman, Section 15.8.3 (Lemma 15.7, eqs. (15.67) and (15.97)-(15.102)) for the tower of
`FTQCSkel.FT.LineCP5.MagicPaths`. A location of the logical circuit is bad if its extended
rectangles are bad at every level, or if it is the first wait of a register qubit one of whose
encoders has a fault. The encoders are not protected, so the first waits of the register keep an
amplitude of the order of the physical one, while every other location has the amplitude of the
universal line tower, which vanishes with the level.

## Main definitions

* `BS5Inj.regRate`: the amplitude `ω` on a set of locations and `c` elsewhere.

## Main statements

* `BS5Inj.exists_isLocallyBounded_badJ` (**Lemma 15.7 for one line level with noisy
  encoders**).
* `BS5Inj.exists_isLocallyBounded_sum_cbadJ` (**the same concatenated**): the level-`0`
  operators are locally bounded with `cohRate q m` off the first waits of the register and
  `K q` on them, `K` an absolute constant.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, pp. 310-316), Section 13.4.
-/

open Finset Matrix BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)

set_option synthInstance.maxSize 1024

namespace BS5Inj

/-- **The amplitudes of a circuit with a register**: `ω` on the locations of `S` (the first
waits of the register), `c` on every other location. -/
def regRate {L : Type} [DecidableEq L] (S : Finset L) (c ω : ℝ) (l : L) : ℝ :=
  if l ∈ S then ω else c

theorem regRate_nonneg {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (hc : 0 ≤ c)
    (hω : 0 ≤ ω) (l : L) : 0 ≤ regRate S c ω l := by
  unfold regRate
  split_ifs <;> assumption

theorem regRate_le {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (h : c ≤ ω) (l : L) :
    regRate S c ω l ≤ ω := by
  unfold regRate
  split_ifs
  · exact le_rfl
  · exact h

theorem regRate_self {L : Type} [DecidableEq L] (S : Finset L) (c : ℝ) :
    regRate S c c = fun _ => c := by
  funext l
  simp [regRate]

/-- **Lemma 15.7 for one line level with noisy encoders, with an explicit constant**: the
statement of `BS5Inj.exists_isLocallyBounded_badJ` with `K = 16000`. -/
theorem isLocallyBounded_badJ {Out : Type} (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) {N : ℕ} (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Finset (lineRJ C R e).L → E) {c ω : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60)
    (hcω : c ≤ ω) (hω : ω ≤ 1)
    (hW : IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
      (regRate (R.image wl) (cohStep c) (ω * (1 + 16000 * c) + 16000 * c)) := by
  sorry

-- SKEL unit=g15.lm5_amp size=L route=Möbius on exRec bad ∪ encoder hit; isLocallyBounded_lineLevel
/-- **Lemma 15.7 for one line level with noisy encoders** (eq. (15.67)). There is an absolute
constant `K` such that, for every circuit `C` on neighbours of a line with a register `R`: if
the fault-path operators of the line level with injection are locally bounded with the
amplitude `c ≤ 10⁻⁶⁰` off the input waits of the encoders and `ω ≤ 1` on them, the operators of
`C` (with the bad locations of `BS5Line.badJ`) are locally bounded with the amplitude
`cohStep c` off the first waits of the register and `ω (1 + K c) + K c` on them. A fault of an
encoder is charged to the first wait of its register qubit and to no other location, so the
amplitude of the register stays linear in the physical one. -/
theorem exists_isLocallyBounded_badJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L} (_ : InjOK C R wl)
      {N : ℕ} (e : C.Q ≃ Fin N) (_ : LineNN e C.prog)
      {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (W : Finset (lineRJ C R e).L → E) {c ω : ℝ}, 0 ≤ c → c ≤ 1 / 10 ^ 60 → c ≤ ω → ω ≤ 1 →
      IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω) →
        IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
          (regRate (R.image wl) (cohStep c) (ω * (1 + K * c) + K * c)) :=
  ⟨16000, by norm_num, fun C R _ hok _ e hNN _ _ _ W _ _ hc hc' hcω hω hW =>
    isLocallyBounded_badJ C R hok e hNN W hc hc' hcω hω hW⟩

/-- **The line tower with noisy encoders, by induction on the number of levels**: if the
fault-path operators of the level `m` are locally bounded with the amplitude `c ≤ 10⁻⁶⁰` off the
first waits of the register and `ω` on them, the level-`0` operators are locally bounded with
`cohRate c m` off the first waits of the register and `(1 + ω) ∏_{j < m} (1 + K cohRate c j) - 1`
on them, `K = 16000`, as long as that product stays at most `2`. -/
theorem isLocallyBounded_sum_cbadJ_aux {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 10 ^ 60) (hcω : c ≤ ω)
    (h2 : (1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRate c j) ≤ 2)
    (hW : IsLocallyBounded Wt
      (regRate ((jltower M e₀ m).X.R.image (jltower M e₀ m).X.wl) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
      (regRate (M.R.image M.wl) (cohRate c m)
        ((1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRate c j) - 1)) := by
  induction m generalizing c ω with
  | zero =>
    have h : (fun Ω => ∑ Φ with cbadJ M e₀ 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset A.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRate_zero, range_zero, prod_empty, mul_one, add_sub_cancel_left]
    exact hW
  | succ m ih =>
    have hp : 1 ≤ ∏ j ∈ range (m + 1), (1 + 16000 * cohRate c j) :=
      one_le_prod₀ fun j _ => le_add_of_nonneg_right (by positivity [cohRate_nonneg hc j])
    have hω0 : 0 ≤ ω := hc.trans hcω
    have hω1 : ω ≤ 1 := by nlinarith
    have hstep := isLocallyBounded_badJ ((jltower M e₀ m).X.lv.slice 0) (jltower M e₀ m).X.R
      ((jgood_jltower M e₀ h0 m).ok_slice 0) (jltower M e₀ m).e (lineNN_jltower M e₀ h0 m) Wt hc
      hc' hcω hω1 hW
    have h1 := cohStep_le_half hc hc'
    have hs0 := cohStep_nonneg hc
    have hsc : cohStep c ≤ c := h1.trans (half_le_self hc)
    have hprod : ∀ n, ∏ j ∈ range n, (1 + 16000 * cohRate (cohStep c) j) =
        ∏ j ∈ range n, (1 + 16000 * cohRate c (j + 1)) := fun n =>
      prod_congr rfl fun j _ => by rw [cohRate_succ]
    have hsplit : (1 + (ω * (1 + 16000 * c) + 16000 * c)) *
        ∏ j ∈ range m, (1 + 16000 * cohRate (cohStep c) j) =
        (1 + ω) * ∏ j ∈ range (m + 1), (1 + 16000 * cohRate c j) := by
      rw [hprod, prod_range_succ', cohRate_zero]
      ring
    have h := ih _ (cohStep_nonneg hc) (hsc.trans hc')
      (hsc.trans (hcω.trans (by nlinarith))) (by rw [hsplit]; exact h2) hstep
    rw [hsplit, ← cohRate_succ] at h
    refine fun S => le_trans (le_of_eq ?_) (h S)
    refine congrArg _ (sum_congr rfl fun Ω _ => ?_)
    exact QCoh.sum_filter_comp_eq _ (cbadJ M e₀ m) Wt Ω

-- SKEL unit=g15.lm5_amp size=M route=induction on m as isLocallyBounded_sum_cbadU; ∑ cohRate ≤ 2q
/-- **Lemma 15.7 for the line tower with magic states prepared on the line, concatenated**.
There is an absolute constant `K` such that: if the fault-path operators of the level `m` are
locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the level-`0` operators (eq. (15.67) iterated,
with the level-`0` fault paths of `BS5Inj.cbadJ`) are locally bounded with the amplitude
`cohRate q m` off the first waits of the register and `K q` on them. -/
theorem exists_isLocallyBounded_sum_cbadJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
      (_ : LineNN e₀ A.C.prog) (m : ℕ) {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {q : ℝ}, 0 ≤ q → q ≤ 1 / 10 ^ 60 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
          (regRate (M.R.image M.wl) (cohRate q m) (K * q)) := by
  refine ⟨2 * (2 * 16000 + 1), by norm_num, fun M _ e₀ h0 m E _ _ Wt q hq hq' hW => ?_⟩
  have hsum : ∑ j ∈ range m, cohRate q j ≤ 2 * q := by
    calc ∑ j ∈ range m, cohRate q j ≤ ∑ j ∈ range m, q * (1 / 2) ^ j :=
          sum_le_sum fun j _ =>
            (cohRate_le hq hq' j).trans_eq (by rw [_root_.one_div_pow, mul_one_div])
      _ = q * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
      _ = 2 * q := mul_comm _ _
  have hexp : (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) ≤
      Real.exp ((2 * 16000 + 1) * q) := by
    calc (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) ≤
          Real.exp q * ∏ j ∈ range m, Real.exp (16000 * cohRate q j) :=
          mul_le_mul (by linarith [Real.add_one_le_exp q])
            (prod_le_prod₀ (fun j _ => by positivity [cohRate_nonneg hq j])
              fun j _ => by linarith [Real.add_one_le_exp (16000 * cohRate q j)])
            (prod_nonneg fun j _ => by positivity [cohRate_nonneg hq j]) (Real.exp_nonneg _)
      _ = Real.exp (q + 16000 * ∑ j ∈ range m, cohRate q j) := by
          rw [← Real.exp_sum, ← Real.exp_add, mul_sum]
      _ ≤ Real.exp ((2 * 16000 + 1) * q) := Real.exp_le_exp.mpr (by nlinarith)
  have hy : (2 * 16000 + 1) * q ≤ 1 := by
    nlinarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 100000 by norm_num]
  have hy0 : 0 ≤ (2 * 16000 + 1) * q := by positivity
  have hexp1 : Real.exp ((2 * 16000 + 1) * q) - 1 ≤ 2 * ((2 * 16000 + 1) * q) := by
    have h := Real.abs_exp_sub_one_le (x := (2 * 16000 + 1) * q) (by rwa [abs_of_nonneg hy0])
    rw [abs_of_nonneg hy0] at h
    exact (le_abs_self _).trans h
  have h := isLocallyBounded_sum_cbadJ_aux M e₀ h0 m Wt hq hq' le_rfl (hexp.trans (by linarith))
    (by rw [regRate_self]; exact hW)
  have hp : 0 ≤ (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRate q j) - 1 := by
    have h1 : 1 ≤ ∏ j ∈ range m, (1 + 16000 * cohRate q j) := one_le_prod₀ fun j _ =>
      le_add_of_nonneg_right (by positivity [cohRate_nonneg hq j])
    nlinarith
  refine fun S => (h S).trans (prod_le_prod₀ (fun l _ => regRate_nonneg _
    (cohRate_nonneg hq m) hp l) fun l _ => ?_)
  unfold regRate
  split_ifs
  · linarith
  · exact le_rfl

end BS5Inj
