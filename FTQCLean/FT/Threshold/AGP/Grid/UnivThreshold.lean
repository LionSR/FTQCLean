/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Threshold
import FTQCLean.FT.Threshold.AGP.Grid.WordSize

/-!
# The thresholds of universal computation on the square grid and on two lines

`AGP.Grid.univFamily` is the family of the concatenated simulations of the circuits of `H`, `S`,
`T` and `CNOT` with intermediate measurements and feed-forward, with nearest-neighbour gates on the
square grid or on two lines, for the `[[7, 1, 3]]` code. All circuits of instruments follow in
`AGP.Grid.threshold_instrument`. A circuit is compiled to preparations, `CNOT`s, measurements and
magic states
`|Y⟩`, `|A⟩` (`BS5Compile`), the magic states are distilled (`BS5Fac`), and the qubits are routed by
moves (`AGP.Grid.routeC`). The magic states arrive bare at every level and are encoded there
(`AGP.Grid.gl`). At the level `l` the circuit has `l` rounds of distillation.

The thresholds are those of the placed CSS circuits (`AGP.Grid.placedFamily`): the magic states only
have to reach the level `0` with a rate of at most `1/250`, and the rates of all other locations
flow as before.

| geometry and rates            | cited in 15.2.3 | proved here   |
|-------------------------------|-----------------|---------------|
| grid, equal rates             | `1.1 × 10⁻⁵`    | `1.22 × 10⁻⁵` |
| grid, rests at a tenth        | `1.8 × 10⁻⁵`    | `1.87 × 10⁻⁵` |
| two lines, equal rates        |                 | `1.5 × 10⁻⁶`  |
| two lines, rests at a tenth   | `2 × 10⁻⁶`      | `5.7 × 10⁻⁶`  |

**Scope restriction (Pauli noise):** a fault path is an adversarial local stochastic choice of
locations with arbitrary Pauli faults, as in arXiv:quant-ph/0604090 and arXiv:quant-ph/0702201;
Definition 14.1 of the book allows any operation that also acts on an environment. See
`docs/paper-gaps/local_threshold_values.tex`.

## Main definitions

* `AGP.Grid.univFamily`: the family of the simulations of the circuits of `H`, `S`, `T`, `CNOT`,
  intermediate measurements and gates controlled by their outcomes.
* `AGP.Grid.univRestsAt`, `AGP.Grid.univQuietRests`: the noises with a smaller rate at the rests.

## Main statements

* `AGP.Grid.ideal_univFamily`: the ideal outcome distribution is that of the circuit.
* `AGP.Grid.placed_univFamily`: **every level is placed on the grid or on two lines.**
* `AGP.Grid.card_univFamily_le`: this placement has polynomial overhead.
* `AGP.Grid.univ_grid_threshold_ge`, `AGP.Grid.univ_lines_threshold_ge`: **the thresholds for equal
  rates.**
* `AGP.Grid.univ_grid_tolerates`, `AGP.Grid.univ_lines_tolerates`: **the tolerated rates with rests
  at a tenth of the rate.**
* `AGP.Grid.univ_grid_quiet_threshold_ge`, `AGP.Grid.univ_lines_quiet_threshold_ge`: the thresholds
  of these noises.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.3, Theorem 10.4, Definition 14.10, Sections 13.2 and 13.4; K. M. Svore,
D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090; A. M. Stephens, A. G. Fowler and
L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

open Finset
open BS5Fac (roundsU FCirc wf_adaptF tol_adaptF)
open CRec (ALetter)

namespace AGP

namespace Grid

/-! ### The number of levels -/

/-- For every `M` some power of two exceeds `M (c + 1)`, with `c` its exponent. -/
theorem exists_mul_le_two_pow (M : ℝ) : ∃ c : ℕ, M * (c + 1) ≤ 2 ^ c := by
  obtain ⟨b, hb⟩ := exists_nat_ge (2 * M)
  refine ⟨2 * b, ?_⟩
  have h1 : ((b : ℝ) + 1) ≤ 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
  have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc M * (((2 * b : ℕ) : ℝ) + 1) ≤ b / 2 * (2 * b + 1) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ((b : ℝ) + 1) ^ 2 := by nlinarith
    _ ≤ (2 ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]

/-- **The choice of the level** (Gottesman, Theorem 10.4): if a level multiplies the size `N` by at
most `D`, and the failure probability at the level `m + t` is at most `A D^(m + t) N (1/2)^(2^t)`,
then a level of polylogarithmic overhead reaches the accuracy `ε`. -/
theorem exists_level {A D : ℝ} (hA : 1 ≤ A) (hD : 1 ≤ D) (m : ℕ) :
    ∃ K d : ℝ, 0 ≤ K ∧ 0 ≤ d ∧ ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ t : ℕ,
      D ^ (m + t) ≤ K * max 1 (Real.log (N / ε)) ^ d ∧
        A * D ^ (m + t) * N * (1 / 2) ^ 2 ^ t ≤ ε := by
  have hA0 : 0 < A := by linarith
  have hD0 : 0 < D := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD
  obtain ⟨c, hc⟩ := exists_mul_le_two_pow
    ((Real.log A + (m + 1) * Real.log D + 1) / Real.log 2)
  rw [div_mul_eq_mul_div, div_le_iff₀ hl2] at hc
  refine ⟨D ^ (m + c) * D, Real.logb 2 D, by positivity, Real.logb_nonneg one_lt_two hD,
    fun N ε hN hε => ?_⟩
  set X := max 1 (Real.log (N / ε))
  have hX : 1 ≤ X := le_max_left _ _
  set u := ⌈Real.logb 2 X⌉₊
  have hXu : X ≤ 2 ^ u := by
    calc X = (2 : ℝ) ^ Real.logb 2 X :=
          (Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le hX)).symm
      _ ≤ (2 : ℝ) ^ ((u : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ u := Real.rpow_natCast 2 _
  refine ⟨c + u, ?_, ?_⟩
  · have h1 := pow_natCeil_logb_le one_lt_two hD hX
    calc D ^ (m + (c + u)) = D ^ (m + c) * D ^ u := by rw [← add_assoc, pow_add]
      _ ≤ D ^ (m + c) * (D * X ^ Real.logb 2 D) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · rcases hN.eq_or_lt with rfl | hN
    · simpa using hε.le
    · have hu : ((u : ℕ) : ℝ) + 1 ≤ 2 ^ u := by exact_mod_cast Nat.lt_two_pow_self (n := u)
      have hu1 : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ one_le_two
      have h1 : Real.log (A * D ^ (m + (c + u)) * (N / ε)) ≤ 2 ^ (c + u) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        have h2 : Real.log (N / ε) ≤ 2 ^ u := (le_max_right _ _).trans hXu
        have h3 := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 ^ u by positivity)
        have h4 : Real.log A ≤ 2 ^ u * Real.log A := le_mul_of_one_le_left hlA hu1
        have h5 : ((m : ℝ) + (c + u)) * Real.log D ≤
            2 ^ u * ((m + 1) * (c + 1) * Real.log D) := by
          have h6 : (m : ℝ) + (c + u) ≤ 2 ^ u * ((m + 1) * (c + 1)) := by
            have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
            have h7 : (m : ℝ) + c + u ≤ (u + 1) * ((m + 1) * (c + 1)) := by
              have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
              have h8 : 0 ≤ (m : ℝ) * c := mul_nonneg hm hc0
              have h9 : 0 ≤ (u : ℝ) * ((m + 1) * (c + 1) - 1) :=
                mul_nonneg hu0 (by nlinarith)
              nlinarith
            calc (m : ℝ) + (c + u) = m + c + u := by ring
              _ ≤ (u + 1) * ((m + 1) * (c + 1)) := h7
              _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
          calc _ ≤ 2 ^ u * ((m + 1) * (c + 1)) * Real.log D := mul_le_mul_of_nonneg_right h6 hlD
            _ = _ := by ring
        have h6 : (0 : ℝ) ≤ 2 ^ u * (Real.log A * c) := by positivity
        have h7 : (0 : ℝ) ≤ 2 ^ u * (c : ℝ) := by positivity
        rw [pow_add]
        nlinarith
      have h2 : A * D ^ (m + (c + u)) * (N / ε) ≤ 2 ^ 2 ^ (c + u) := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        exact_mod_cast h1
      have h3 : A * D ^ (m + (c + u)) * N ≤ ε * 2 ^ 2 ^ (c + u) := by
        rw [mul_div_assoc', div_le_iff₀ hε] at h2
        linarith
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact h3

/-! ### The level reduction for a circuit with magic slots -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out] {F : FCirc Out}

/-- **The failure probability** at the level `s + len` with `5 + r` rounds of distillation, for the
rates of a list checked by the kernel. -/
theorem statDist_roundsN_le_of_chain {tw : Bool} {a : ℕ × ℕ × ℕ} {c : List (ℕ × ℕ × ℕ)}
    (h : chain tw a c = true) {ω : ℝ} (hω : 0 ≤ ω)
    (hω1 : ω + injN a c / den + 55 * small tw ≤ 1 / 250) (hF : F.WF) (hP : PlainF F)
    {P : Out → ℝ} (hT : F.Tol (fun B => B = ∅) P) {r s j i : ℕ} (hj : j = 5 + r)
    (hi : i = s + c.length) {I : Type} [Fintype I] (ν : AdvNoise (roundsN hF hP j tw i) I)
    (hν : ∀ x, ν.rate x ≤ profU a ω (kindA tw (routeX (roundsU hF j)) i x)) :
    statDist ν.out P ≤
      Fintype.card (routeX (roundsU hF j)).1.L * (1 / 2) ^ 2 ^ s +
        Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r) := by
  subst hj hi
  have hp := placed_routeC (plain_roundsU hF hP (5 + r)) tw
  have hb := routeB_eq (plain_roundsU hF hP (5 + r))
  have hw : 0 ≤ ω + injN a c / den := by positivity
  obtain ⟨ν1, h1, h2⟩ := exists_reduceU_chain hp free_routeC hb s c a ω hω h ν hν
  have key : ∀ (i : ℕ) (ν : AdvNoise (roundsN hF hP (5 + r) tw i) I), i = 0 + s →
      (∀ x, ν.rate x ≤ if kindA tw (routeX (roundsU hF (5 + r))) i x = 3 then
        ω + injN a c / den else small tw) → ∃ ν' : AdvNoise (roundsN hF hP (5 + r) tw 0) I,
      ν'.out = ν.out ∧ ∀ x, ν'.rate x ≤ if kindA tw (routeX (roundsU hF (5 + r))) 0 x = 3 then
        ω + injN a c / den + 55 * small tw else (fun q : ℝ => sqC tw * q ^ 2)^[s] (small tw) := by
    rintro _ ν rfl hν
    exact exists_reduceU_small hp free_routeC hb 0 s (small tw) _ small_pos.le le_rfl hw ν hν
  obtain ⟨ν2, h3, h4⟩ := key s ν1 (Nat.zero_add s).symm h2
  obtain ⟨h5, h6⟩ := iterate_sq_le tw small_pos.le le_rfl s
  have h7 := statDist_roundsN_le hT ν2 h5 (by linarith [small_pos (tw := tw)]) hω1 h4
  rw [ideal_roundsN hT, h3.trans h1] at h7
  exact h7.trans (by gcongr)

/-- **The rates of a list checked by the kernel are tolerated by every circuit with magic slots**
that can be routed: with `N` the number of locations of the routed circuit with bare magic states,
some level has polylogarithmic overhead and an outcome distribution within `ε` of the ideal one for
all noises with the rate `p` for all locations, the arriving magic states among them, and `q` for
the rests. The constants `K` and `d` depend only on the list. -/
theorem exists_level_of_chain {tw : Bool} {a : ℕ × ℕ × ℕ} {c : List (ℕ × ℕ × ℕ)}
    (h : chain tw a c = true) {p q : ℝ} (hp0 : 0 ≤ p) (hq : q ≤ prof a 0) (h1 : p ≤ prof a 1)
    (h2 : p ≤ prof a 2) (hω1 : p + injN a c / den + 55 * small tw ≤ 1 / 250) :
    ∃ K d : ℝ, 0 ≤ K ∧ 0 ≤ d ∧ ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {F : FCirc Out}
      (hF : F.WF) (hP : PlainF F) {P : Out → ℝ}, F.Tol (fun B => B = ∅) P → Starts F →
      F.size ≤ 5 * Fintype.card F.Q → ∀ {ε : ℝ}, 0 < ε → ∃ l : ℕ,
        (Fintype.card (lev tw (routeX (roundsU hF l)) l).1.L : ℝ) ≤
          K * max 1 (Real.log (Fintype.card (routeX (roundsU hF 0)).1.L / ε)) ^ d *
            Fintype.card (routeX (roundsU hF 0)).1.L ∧
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (roundsN hF hP l tw l) I),
          (∀ s, kindA tw (routeX (roundsU hF l)) l s = 0 → ν.rate s ≤ q) →
            (∀ s, ν.rate s ≤ p) → statDist ν.out P ≤ ε := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 1737 * 241 ^ 3 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD]
    norm_num
  obtain ⟨K, d, hK0, hd0, hK⟩ := exists_level (A := 751) (by norm_num) hD1 (5 + c.length)
  refine ⟨750 * K, d, by positivity, hd0, fun {Out} _ _ {F} hF hP {P} hT hS hsz {ε} hε => ?_⟩
  set N : ℝ := (Fintype.card (routeX (roundsU hF 0)).1.L : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨t, ht1, ht2⟩ := hK N ε hN hε
  have hN3 := pow_three_le_card_routeX hF hP hS
  refine ⟨5 + c.length + t, ?_, fun I _ ν hν hp => ?_⟩
  · have h3 : (Fintype.card (lev tw (routeX (roundsU hF (5 + c.length + t)))
        (5 + c.length + t)).1.L : ℝ) ≤ 750 * (D : ℝ) ^ (5 + c.length + t) * N := by
      have e : ∀ i M : ℕ, 1737 ^ i * (750 * (241 ^ 3) ^ i * M) = 750 * D ^ i * M := fun i M => by
        rw [hD, mul_pow]
        ring
      have h4 := Nat.cast_le (α := ℝ).mpr
        (((card_roundsN_le_pow hF hP hsz tw (5 + c.length + t) (5 + c.length + t)).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN3))).trans_eq (e _ _))
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h4
    calc _ ≤ 750 * (D : ℝ) ^ (5 + c.length + t) * N := h3
      _ ≤ 750 * (K * max 1 (Real.log (N / ε)) ^ d) * N := by gcongr
      _ = _ := by ring
  · have h3 := statDist_roundsN_le_of_chain h hp0 hω1 hF hP hT (r := c.length + t) (s := 5 + t)
      (Nat.add_assoc _ _ _) (by omega) ν fun x => by
        have h4 := kindU_lt (lev tw (routeX (roundsU hF (5 + c.length + t)))
          (5 + c.length + t)).1 (lev tw (routeX (roundsU hF (5 + c.length + t)))
          (5 + c.length + t)).2 x
        have h5 := hν x
        change kindA tw (routeX (roundsU hF (5 + c.length + t))) (5 + c.length + t) x < 4 at h4
        unfold profU
        generalize kindA tw (routeX (roundsU hF (5 + c.length + t))) (5 + c.length + t) x = m
          at h4 h5 ⊢
        interval_cases m
        · exact (h5 rfl).trans hq
        · exact (hp x).trans h1
        · exact (hp x).trans h2
        · exact hp x
    refine h3.trans (le_trans ?_ ht2)
    have h5 : (Fintype.card (routeX (roundsU hF (5 + c.length + t))).1.L : ℝ) ≤
        750 * (D : ℝ) ^ (5 + c.length + t) * N := by
      have h6 := Nat.cast_le (α := ℝ).mpr ((card_routeX_roundsU_le_pow hF hsz
        (5 + c.length + t)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (show 241 ^ 3 ≤ D by rw [hD]; norm_num) (5 + c.length + t))) hN3))
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h6
    have h6 : (Fintype.card F.S : ℝ) ≤ N := by
      refine Nat.cast_le.mpr ((Fintype.card_le_of_injective _ F.sq_inj).trans (le_trans ?_ hN3))
      exact Nat.le_self_pow three_ne_zero _
    have h7 : (1 : ℝ) ≤ (D : ℝ) ^ (5 + c.length + t) := one_le_pow₀ hD1
    have h8 : ∀ i, t ≤ i → ((1 : ℝ) / 2) ^ 2 ^ i ≤ (1 / 2) ^ 2 ^ t := fun i hi =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right two_pos hi)
    have h9 := h8 (5 + t) (by omega)
    have h10 := h8 (c.length + t) (by omega)
    set H : ℝ := (1 / 2) ^ 2 ^ t
    have hH : 0 ≤ H := by positivity
    have h11 : 0 ≤ N * H := mul_nonneg hN hH
    calc _ ≤ 750 * (D : ℝ) ^ (5 + c.length + t) * N * H + N * (1 / 450 * H) := by gcongr
      _ ≤ 750 * (D : ℝ) ^ (5 + c.length + t) * N * H + (D : ℝ) ^ (5 + c.length + t) * (N * H) := by
          refine add_le_add_right ?_ _
          linarith [le_mul_of_one_le_left h11 h7]
      _ = _ := by ring

end Level

/-! ### The family -/

/-- **The family of the concatenated simulations of the circuits of `H`, `S`, `T`, `CNOT` with
intermediate measurements and feed-forward** on the square grid (`tw = false`) or on two lines
(`tw = true`) (Gottesman, Definition 14.10 and Section 15.2.2). A circuit is an adaptive word
(`CRec.ALetter`) on `n` qubits with `r` record bits: gates `H`, `S`, `T`, `T†`, `CNOT`, `Z`
measurements into distinct record bits, and gates `S` controlled by a Boolean function of the
records. The qubits start in `|0⟩` and are measured at the end; the outcome consists of these
measurements and the records. The level `l` of its tower is the simulation with `l` levels of the
`[[7, 1, 3]]` code of the routed circuit with `l` rounds of distillation; the level `0` is the
routed circuit with bare magic states. -/
noncomputable def univFamily (tw : Bool) : ProtocolFamily.{0, 0, 0, 0} where
  Circ := Σ n r : ℕ, {l : List (ALetter (Fin n) (Fin r)) // (l.filterMap ALetter.slot).Nodup}
  Out C := (Fin C.1 → F2) × (Fin C.2.1 → F2)
  Loc C l := (lev tw (routeX (roundsU (wf_adaptF C.2.2.property Prod.mk) l)) l).1.L
  tower C l := roundsN (wf_adaptF C.2.2.property Prod.mk) (plainF_adaptF _ C.2.2.property) l tw l
  nonempty_real _ _ := ⟨⟨0, fun _ _ => rfl⟩⟩

/-- **The noises with rates at most `q` at the rests.** -/
def univRestsAt (tw : Bool) (q : ℝ) : (univFamily tw).NoiseClass := fun C l _ _ ν =>
  ∀ s, kindA tw (routeX (roundsU (wf_adaptF C.2.2.property Prod.mk) l)) l s = 0 → ν.rate s ≤ q

/-- **The noises whose rate at a rest is at most a tenth of the rate of some location.** -/
def univQuietRests (tw : Bool) : (univFamily tw).NoiseClass := fun C l _ _ ν =>
  ∀ s, kindA tw (routeX (roundsU (wf_adaptF C.2.2.property Prod.mk) l)) l s = 0 →
    ∃ s', 10 * ν.rate s ≤ ν.rate s'

variable {tw : Bool}

/-- **The ideal outcome distribution of the family is that of the circuit**: the joint law of the
final measurements and of the records. -/
theorem ideal_univFamily (C : (univFamily tw).Circ) :
    ((univFamily tw).tower C 0).ideal =
      (CRec.awLaw C.2.2.val.get Prod.mk : (Fin C.1 → F2) × (Fin C.2.1 → F2) → ℝ) := by
  have h := ideal_roundsN (hF := wf_adaptF C.2.2.property Prod.mk)
    (hP := plainF_adaptF _ C.2.2.property) (r := 0) (tw := tw) (tol_adaptF C.2.2.property Prod.mk)
  exact h

/-- **Every level of the family is a circuit on the square grid or on two lines**: a qubit is at one
site at a time and moves by one unit in a time step, a `CNOT` acts on neighbours, and the locations
of a time step are on disjoint sites. -/
theorem placed_univFamily (C : (univFamily tw).Circ) (l : ℕ) :
    PlacedA tw (lev tw (routeX (roundsU (wf_adaptF C.2.2.property Prod.mk) l)) l).1
      (lev tw (routeX (roundsU (wf_adaptF C.2.2.property Prod.mk) l)) l).2 :=
  (placed_routeC (plain_roundsU _ (plainF_adaptF _ C.2.2.property) l) tw).lev l

/-- **Routing has polynomial overhead**: a circuit of `k` gates and measurements on `n` qubits with
`r` record bits becomes a circuit on the grid or on two lines with at most `750 (n + r + 12k)³`
locations. -/
theorem card_univFamily_le (C : (univFamily tw).Circ) :
    Fintype.card ((univFamily tw).Loc C 0) ≤ 750 * (C.1 + C.2.1 + 12 * C.2.2.val.length) ^ 3 := by
  have h := card_Q_adaptF_le (l := C.2.2.val) (rd := Prod.mk)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have h1 := card_routeX_roundsU_le_pow (wf_adaptF C.2.2.property Prod.mk) (size_adaptF_le _) 0
  rw [pow_zero, mul_one] at h1
  exact h1.trans (by gcongr)

/-- **The rates of a list checked by the kernel are tolerated for universal computation**: `p` for
all locations, the arriving magic states among them, and `q` for the rests. -/
theorem univ_toleratesOn_of_chain {a : ℕ × ℕ × ℕ} {c : List (ℕ × ℕ × ℕ)}
    (h : chain tw a c = true) {p q : ℝ} (hp0 : 0 ≤ p) (hq : q ≤ prof a 0) (h1 : p ≤ prof a 1)
    (h2 : p ≤ prof a 2) (hω1 : p + injN a c / den + 55 * small tw ≤ 1 / 250) :
    (univFamily tw).ToleratesOn (univRestsAt tw q) p := by
  obtain ⟨K, d, -, -, hK⟩ := exists_level_of_chain h hp0 hq h1 h2 hω1
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, h3, h4⟩ := hK (wf_adaptF C.2.2.property Prod.mk) (plainF_adaptF _ C.2.2.property)
    (tol_adaptF C.2.2.property Prod.mk) (starts_adaptF _) (size_adaptF_le _) hε
  refine ⟨l, h3, fun I _ ν hν hp => ?_⟩
  rw [ideal_univFamily]
  exact h4 I ν hν hp

/-- One rate for all locations. -/
theorem univ_tolerates_of_chain {n : ℕ} {c : List (ℕ × ℕ × ℕ)}
    (h : chain tw (n, n, n) c = true)
    (hω : (n : ℝ) / den + injN (n, n, n) c / den + 55 * small tw ≤ 1 / 250) :
    (univFamily tw).Tolerates (n / den) := by
  obtain ⟨K, d, h1⟩ := univ_toleratesOn_of_chain h (p := n / den) (q := n / den) (by positivity)
    le_rfl le_rfl le_rfl hω
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, h2, h3⟩ := h1 C ε hε
  exact ⟨l, h2, fun I _ ν hν => h3 I ν (fun s _ => hν s) hν⟩

/-- Rests at a tenth of the rate of some location are rests at a tenth of the largest rate. -/
theorem univQuietRests_restsAt {p : ℝ}
    (h : (univFamily tw).ToleratesOn (univRestsAt tw (p / 10)) p) :
    (univFamily tw).ToleratesOn (univQuietRests tw) p := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, h2, h3⟩ := h C ε hε
  refine ⟨l, h2, fun I _ ν hν hp => h3 I ν (fun s hs => ?_) hp⟩
  obtain ⟨s', h4⟩ := hν s hs
  linarith [hp s']

/-- The rate of an arriving state after a list of levels, for a list whose sum is checked by the
kernel. -/
theorem arrive_le {a : ℕ × ℕ × ℕ} {c : List (ℕ × ℕ × ℕ)} (_ : chain tw a c = true) {p : ℝ}
    (hp : p ≤ 1.87e-5) (h : injN a c ≤ 360000000000) :
    p + injN a c / den + 55 * small tw ≤ 1 / 250 := by
  have h1 : (injN a c : ℝ) / den ≤ 360000000000 / 10 ^ 14 := by
    rw [show (den : ℝ) = 10 ^ 14 by norm_num [den]]
    gcongr
    exact_mod_cast h
  have h2 : small tw ≤ 1 / 10 ^ 6 := by cases tw <;> norm_num [small]
  norm_num at hp h1 h2 ⊢
  linarith

/-! ### The square grid -/

/-- **The threshold of universal computation on the square grid is at least `1.22 × 10⁻⁵`** for
adversarial local stochastic noise with one rate for all locations (Gottesman, Section 15.2.3, cites
`1.1 × 10⁻⁵` from arXiv:quant-ph/0604090). -/
theorem univ_grid_threshold_ge : 1.22e-5 ≤ (univFamily false).threshold := by
  have h := (univFamily false).le_threshold (p := (1220000000 : ℕ) / den)
    (by positivity) (by norm_num [den]) (univ_tolerates_of_chain chain_grid
      (arrive_le chain_grid (by norm_num [den]) (by decide +kernel)))
  norm_num [den] at h ⊢
  exact h

/-- **On the square grid the rate `1.87 × 10⁻⁵` is tolerated by universal computation if the rests
have at most a tenth of this rate** (Gottesman, Section 15.2.3, cites `1.8 × 10⁻⁵` from
arXiv:quant-ph/0604090, which prints `1.85 × 10⁻⁵`). -/
theorem univ_grid_tolerates :
    (univFamily false).ToleratesOn (univRestsAt false 1.87e-6) 1.87e-5 :=
  univ_toleratesOn_of_chain chain_grid_storage (by norm_num) (by norm_num [prof, den])
    (by norm_num [prof, den]) (by norm_num [prof, den])
    (arrive_le chain_grid_storage le_rfl (by decide +kernel))

/-- **The threshold of universal computation on the square grid is at least `1.87 × 10⁻⁵` if a rest
has at most a tenth of the rate of the other locations.** -/
theorem univ_grid_quiet_threshold_ge :
    1.87e-5 ≤ (univFamily false).thresholdOn (univQuietRests false) := by
  refine le_csSup ⟨1, fun _ hp => hp.1.2⟩ ⟨by norm_num, univQuietRests_restsAt ?_⟩
  have h := univ_grid_tolerates
  norm_num at h ⊢
  exact h

/-! ### Two lines -/

/-- **The threshold of universal computation on two lines is at least `1.5 × 10⁻⁶`** for adversarial
local stochastic noise with one rate for all locations. Gottesman, Section 15.2.3, cites no value
for this case. -/
theorem univ_lines_threshold_ge : 1.5e-6 ≤ (univFamily true).threshold := by
  have h := (univFamily true).le_threshold (p := (150000000 : ℕ) / den)
    (by positivity) (by norm_num [den]) (univ_tolerates_of_chain chain_lines
      (arrive_le chain_lines (by norm_num [den]) (by decide +kernel)))
  norm_num [den] at h ⊢
  exact h

/-- **On two lines the rate `5.7 × 10⁻⁶` is tolerated by universal computation if the rests have at
most a tenth of this rate** (Gottesman, Section 15.2.3, cites `2 × 10⁻⁶` from
arXiv:quant-ph/0702201, which prints `2.05 × 10⁻⁶`). -/
theorem univ_lines_tolerates :
    (univFamily true).ToleratesOn (univRestsAt true 5.7e-7) 5.7e-6 :=
  univ_toleratesOn_of_chain chain_lines_storage (by norm_num) (by norm_num [prof, den])
    (by norm_num [prof, den]) (by norm_num [prof, den])
    (arrive_le chain_lines_storage (by norm_num) (by decide +kernel))

/-- **The threshold of universal computation on two lines is at least `5.7 × 10⁻⁶` if a rest has at
most a tenth of the rate of the other locations.** -/
theorem univ_lines_quiet_threshold_ge :
    5.7e-6 ≤ (univFamily true).thresholdOn (univQuietRests true) := by
  refine le_csSup ⟨1, fun _ hp => hp.1.2⟩ ⟨by norm_num, univQuietRests_restsAt ?_⟩
  have h := univ_lines_tolerates
  norm_num at h ⊢
  exact h

end Grid

end AGP
