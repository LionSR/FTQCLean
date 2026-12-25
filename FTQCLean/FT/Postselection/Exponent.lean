/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.FowlerCircuit
import FTQCLean.FT.Postselection.TradeOff

/-!
# Postselection multiplies the exponent by exactly `1 + g`

Upper and lower bounds with the same exponent, uniform in the distance `d`, for matching decoders
that reject a run if the gap is at most the fraction `g` of its scale. Write `F` for the probability
that a run is accepted and fails, and `R` for the probability that it is rejected. For every `η > 0`
and every rate `p` below a constant that depends on `η` only,

  `p ^ ((1 + g + η) d / 2 + 1) / 4 ≤ F ≤ C ^ d p ^ ((1 + g) d / 2)`,
  `p ^ ((1 - g + η) d / 2 + 1) / 2 ≤ R ≤ C ^ d p ^ ((1 - g) d / 2)`.

So `log F / (d log p)` tends to `(1 + g) / 2` and `log R / (d log p)` to `(1 - g) / 2`, if first `d`
goes to infinity and then `p` to zero.

* `Toric.postselection_exponents`: the toric code with perfect syndromes, `C = 66`.
* `FowlerCircuit.postselection_exponents`: the printed circuit of Fowler, `1206.0800v2`, with
  depolarizing noise on every operation, `C = 39200`, for at most `2 ^ d - 1` rounds.

The upper bounds are those of `FT/Postselection/ToricCode.lean` and `FowlerCircuit.lean`. The lower
bounds come from the trade-off of `TradeOff.lean`, which holds for every decoder and every rule. For
Fowler's circuit it is applied to preparation errors on a row of data qubits
(`FowlerCircuit.pow_le_rejected_add`). A fixed rate below the threshold is not covered: there the
rate of the decay in `d` is not known.
-/

open Finset Matrix

namespace Decoding

/-- **Lower bounds from the trade-off and the upper bounds.** -/
theorem exponent_lower_bounds {R F p C g η : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (hC : 0 ≤ C) (hη : 0 ≤ η) (hg1 : g ≤ 1) (hpη : 4 * C * p ^ (η / 2) ≤ 1)
    (htrade : ∀ j : ℕ, 2 * j ≤ d → p ^ j ≤ R + 2 / p ^ (d - 2 * j) * F)
    (hR : R ≤ C ^ d * p ^ ((1 - g) * d / 2)) (hF : F ≤ C ^ d * p ^ ((1 + g) * d / 2)) :
    (0 ≤ g → g + η ≤ 1 → p ^ ((1 + g + η) * d / 2 + 1) / 4 ≤ F) ∧
      (2 ≤ (g - η) * d → p ^ ((1 - g + η) * d / 2 + 1) / 2 ≤ R) := by
  have hp1' : p ≤ 1 := by linarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → p ^ y ≤ p ^ x := fun h =>
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1' h
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the constant is absorbed
  have hsmall : ∀ x : ℝ, C ^ d * p ^ (x + η * d / 2) ≤ p ^ x / 4 := by
    intro x
    have h1 : C ^ d * p ^ (η * d / 2) = (C * p ^ (η / 2)) ^ d := by
      rw [mul_pow, ← Real.rpow_natCast (p ^ (η / 2)) d, ← Real.rpow_mul hp0.le]
      congr 2
      ring
    have h0 : 0 ≤ C * p ^ (η / 2) := by positivity
    have h2 : (C * p ^ (η / 2)) ^ d ≤ C * p ^ (η / 2) :=
      pow_le_of_le_one h0 (by linarith) (by omega)
    have h3 : 0 < p ^ x := by positivity
    rw [Real.rpow_add hp0, mul_left_comm, h1]
    nlinarith
  have hsplit : ∀ j : ℕ, 2 * j ≤ d → p ^ (d - j) = p ^ j * p ^ (d - 2 * j) := fun j hj => by
    rw [← pow_add]; congr 1; omega
  constructor
  · intro hg0 hgη
    set x := (1 - g - η) * d / 2 with hx
    have hx0 : 0 ≤ x := by
      have : 0 ≤ (1 - g - η) * d := mul_nonneg (by linarith) (by linarith)
      linarith
    have hfl := Nat.floor_le hx0
    have hfl' := Nat.lt_floor_add_one x
    set j := ⌊x⌋₊
    have hxd : 2 * x ≤ d := by
      rw [hx]
      nlinarith
    have hj : 2 * j ≤ d := by
      have : (2 * j : ℝ) ≤ d := by linarith
      exact_mod_cast this
    have hr : 0 < p ^ (d - 2 * j) := by positivity
    have h1 : R ≤ p ^ j / 4 := by
      refine hR.trans ?_
      rw [show (1 - g) * d / 2 = x + η * d / 2 by rw [hx]; ring]
      refine (hsmall x).trans ?_
      rw [← Real.rpow_natCast p j]
      linarith [hmono hfl]
    have h2 := htrade j hj
    have h3 : 3 / 4 * p ^ j * p ^ (d - 2 * j) ≤ 2 * F := by
      rw [← le_div_iff₀ hr, ← div_mul_eq_mul_div]
      linarith
    have h4 : p ^ ((1 + g + η) * d / 2 + 1) ≤ p ^ (d - j) := by
      rw [← Real.rpow_natCast p (d - j)]
      refine hmono ?_
      rw [Nat.cast_sub (by omega)]
      have : (d : ℝ) - x = (1 + g + η) * d / 2 := by rw [hx]; ring
      linarith
    rw [hsplit j hj] at h4
    have h5 : 0 < p ^ j * p ^ (d - 2 * j) := by positivity
    linarith
  · intro hgη
    set x := (1 - g + η) * d / 2 with hx
    have hx0 : 0 ≤ x := by
      have : 0 ≤ (1 - g + η) * d := mul_nonneg (by linarith) (by linarith)
      linarith
    have hce := Nat.le_ceil x
    have hce' := Nat.ceil_lt_add_one hx0
    set j := ⌈x⌉₊
    have hxd : 2 * x + 2 ≤ d := by
      rw [hx]
      linarith
    have hj : 2 * j ≤ d := by
      have : (2 * j : ℝ) ≤ d := by linarith
      exact_mod_cast this
    have hr : 0 < p ^ (d - 2 * j) := by positivity
    have h1 : F ≤ p ^ (d - j) / 4 := by
      refine hF.trans ?_
      rw [show (1 + g) * d / 2 = (d - x) + η * d / 2 by rw [hx]; ring]
      refine (hsmall _).trans ?_
      rw [← Real.rpow_natCast p (d - j)]
      have h2 : p ^ ((d : ℝ) - x) ≤ p ^ ((d - j : ℕ) : ℝ) := by
        refine hmono ?_
        rw [Nat.cast_sub (by omega)]
        linarith
      linarith
    have h2 := htrade j hj
    have h3 : 2 / p ^ (d - 2 * j) * F ≤ p ^ j / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      rw [hsplit j hj] at h1
      linarith
    have h4 : p ^ (x + 1) ≤ p ^ j := by
      rw [← Real.rpow_natCast p j]
      exact hmono hce'.le
    linarith

end Decoding

/-! ### The toric code -/

namespace Toric

variable {L : ℕ}

theorem sq_le_four_mul_two_pow (L : ℕ) : L ^ 2 ≤ 4 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rcases Nat.lt_or_ge L 3 with h | h
    · interval_cases L <;> norm_num
    · rw [pow_succ 2 L]
      nlinarith

/-- **Postselection multiplies the exponent by exactly `1 + g`: the toric code.** For independent
`Z` errors of rate `p ≤ 1/4260` with `264 p ^ (η / 2) ≤ 1`, perfect syndromes and a minimum-weight
decoder that rejects a run if the gap is at most `g L`, the probabilities `F` that a run is accepted
and fails and `R` that it is rejected satisfy

* `F ≤ 66 ^ L p ^ ((1 + g) L / 2)`, and `F ≥ p ^ ((1 + g + η) L / 2 + 1) / 4` if `g + η ≤ 1`;
* `R ≤ 66 ^ L p ^ ((1 - g) L / 2)`, and `R ≥ p ^ ((1 - g + η) L / 2 + 1) / 2` if
  `2 ≤ (g - η) L`. -/
theorem postselection_exponents (hL : 2 ≤ L) {p g η : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4260)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hη : 0 ≤ η) (hpη : 264 * p ^ (η / 2) ≤ 1)
    {dec : Decoder (zProblem hL)} (hdec : dec.IsMinCost fun _ => 1) {F R : ℝ}
    (hF : F = eventProb (faultWeight fun _ => p) (fun Φ =>
      ¬ (zProblem hL).SmallGap (fun _ => 1) (g * L) ((zProblem hL).H *ᵥ F2.indicator Φ) ∧
        (zProblem hL).L *ᵥ (F2.indicator Φ +
          dec.decode ((zProblem hL).H *ᵥ F2.indicator Φ)) ≠ 0))
    (hR : R = eventProb (faultWeight fun _ => p) (fun Φ =>
      (zProblem hL).SmallGap (fun _ => 1) (g * L) ((zProblem hL).H *ᵥ F2.indicator Φ))) :
    (F ≤ 66 ^ L * p ^ ((1 + g) * L / 2) ∧
      (g + η ≤ 1 → p ^ ((1 + g + η) * L / 2 + 1) / 4 ≤ F)) ∧
    R ≤ 66 ^ L * p ^ ((1 - g) * L / 2) ∧
      (2 ≤ (g - η) * L → p ^ ((1 - g + η) * L / 2 + 1) / 2 ≤ R) := by
  have hw := isLocalStochastic_faultWeight (Loc := Edge L) (p := fun _ => p) (fun _ => hp0.le)
    fun _ => by linarith
  have hs : 0 < √p := Real.sqrt_pos.2 hp0
  obtain ⟨hr, hb⟩ := bound_le hL hp0.le (by linarith : p < 1 / 1065)
  -- the prefactor
  have hpre : (L : ℝ) ^ 2 / 8 * √(p * 1065) ^ L / (1 - √(p * 1065)) ≤ 66 ^ L * √p ^ L := by
    have h1 : √(p * 1065) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have h2 : √(p * 1065) ≤ 33 * √p := by
      rw [mul_comm p, Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hs.le
    have h3 : (L : ℝ) ^ 2 ≤ 4 * 2 ^ L := by exact_mod_cast sq_le_four_mul_two_pow L
    rw [div_le_iff₀ (by linarith)]
    calc (L : ℝ) ^ 2 / 8 * √(p * 1065) ^ L ≤ 4 * 2 ^ L / 8 * (33 * √p) ^ L := by gcongr
      _ = 66 ^ L * √p ^ L * (1 / 2) := by
          rw [mul_pow, show (66 : ℝ) = 2 * 33 by norm_num, mul_pow 2 33]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow : ∀ a : ℝ, √p ^ (a * L) * √p ^ L = p ^ ((1 + a) * L / 2) := by
    intro a
    rw [← Real.rpow_natCast (√p) L, ← Real.rpow_add hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hFu : F ≤ 66 ^ L * p ^ ((1 + g) * L / 2) := by
    rw [hF, ← hpow g]
    refine (DistProblem.prob_accepted_fail_le hdec (zProblem_degree_le hL) (by norm_num)
      (zProblem_distGE hL) (by omega) hw hp0 hr).trans
      ((mul_le_mul_of_nonneg_left (hb.trans hpre) (by positivity)).trans_eq (by ring))
  have hRu : R ≤ 66 ^ L * p ^ ((1 - g) * L / 2) := by
    rw [hR, sub_eq_add_neg, ← hpow (-g), neg_mul]
    refine (DistProblem.prob_rejected_le (by positivity) (zProblem_degree_le hL) (by norm_num)
      (zProblem_distGE hL) (by omega) hw hp0 hr).trans
      ((mul_le_mul_of_nonneg_left (hb.trans hpre) (by positivity)).trans_eq (by ring))
  obtain ⟨ℓ, hℓ, hcard⟩ := DistProblem.exists_logical_card_eq (zProblem_distGE hL)
    (zProblem_not_distGE hL)
  have h := Decoding.exponent_lower_bounds (R := R) (F := F) (C := 66) (g := g) (η := η)
    (by omega : 1 ≤ L) hp0 (by linarith) (by norm_num) hη hg1 (by linarith) (fun j hj => by
      rw [hR, hF]
      have := DistProblem.pow_le_rejected_add hℓ (by omega : 2 * j ≤ #ℓ) hp0 (by linarith) dec
        ((zProblem hL).SmallGap (fun _ => 1) (g * L))
      rwa [hcard] at this) hRu hFu
  exact ⟨⟨hFu, h.1 hg0⟩, hRu, h.2⟩

end Toric

/-! ### Fowler's circuit -/

/-- The errors of one operation have total probability at most one. -/
theorem TimedCircuit.sum_faultRate_le {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)
    {p : ℕ → ℝ} (hp1 : ∀ n, p n ≤ 1) (s : Fin C.N × TimedOp ι) :
    ∑ μ : C.Mech with (μ.1, μ.2.1) = s, C.faultRate p μ ≤ 1 := by
  obtain ⟨n, op⟩ := s
  have h : ∑ μ : C.Mech with (μ.1, μ.2.1) = (n, op), C.faultRate p μ =
      ∑ P, C.faultRate p (n, op, P) := by
    refine sum_bij' (fun μ _ => μ.2.2) (fun P _ => (n, op, P)) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨n', op', P⟩ hμ
      obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa using hμ
      rfl
    · simp
    · rintro ⟨n', op', P⟩ hμ
      obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa using hμ
      rfl
  rw [h]
  by_cases hop : op ∈ C.ops n
  · simp only [TimedCircuit.faultRate, hop, ite_true, ← mul_sum, TimedOp.sum_errorProb, mul_one]
    exact hp1 n
  · simp [TimedCircuit.faultRate, hop]

namespace FowlerCircuit

open QuantumCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The preparation error of the data qubit with the role `h X 0`. -/
def prepError (b : CheckBasis) (m T : ℕ) (X : Fin (m + 1)) : (circuit b m T).Mech :=
  (⟨0, by simp⟩, .prep b ((Qubit.h X 0).role b), (b.flipError, (0, 0)))

theorem prep_mem_ops (X : Fin (m + 1)) :
    TimedOp.prep b ((Qubit.h X 0 : Qubit m T).role b) ∈ (circuit b m T).ops 0 := by
  rw [mem_ops]
  cases b <;> exact ⟨rfl, rfl⟩

theorem prepError_injective : Function.Injective (prepError b m T) := by
  intro X Y h
  have h1 : TimedOp.prep b ((Qubit.h X 0 : Qubit m T).role b) =
      TimedOp.prep b ((Qubit.h Y 0).role b) := congrArg (fun μ => μ.2.1) h
  have h2 := congrArg (Qubit.role b) (TimedOp.prep.inj h1).2
  rw [Qubit.role_role, Qubit.role_role] at h2
  exact (Qubit.h.inj h2).1

/-- The line of a preparation error. -/
theorem lab_prepError (X : Fin (m + 1)) : (matchingGraph b m T).lab (prepError b m T X) =
    some s((0, (X : ℤ), 0), (0, (X : ℤ) + 1, 0)) := by
  have hf : (frame b 1 ((Qubit.h X 0 : Qubit m T).role b)).flips b.flipError = 1 := by
    cases b <;> rfl
  have hwire : (circuit b m T).wire (frame b) (prepError b m T X) =
      some (1, (Qubit.h X 0).role b) := by
    exact (ite_eq_left (prep_mem_ops X)).trans (ite_eq_left hf)
  change ((circuit b m T).wire (frame b) (prepError b m T X)).bind _ = _
  rw [hwire, Option.bind_some, Qubit.role_role]
  have h1 : (1 + lag b) / 8 = 0 := by have := lag_mem b; omega
  have h2 : (1 + (7 - lag b)) / 8 = 0 := by have := lag_mem b; omega
  simp [link, h1, h2]

/-- The row of preparation errors. -/
noncomputable def prepRow (b : CheckBasis) (m T : ℕ) : Finset (circuit b m T).Mech :=
  univ.image (prepError b m T)

theorem card_prepRow : #(prepRow b m T) = m + 1 := by
  rw [prepRow, card_image_of_injective _ prepError_injective, card_univ, Fintype.card_fin]

open Classical in
/-- A row of lines meets a set of vertices in the parity of its two ends. -/
theorem sum_row_incidence (S : Set (ℤ × ℤ × ℤ)) :
    ∑ X : Fin (m + 1), Sym2.incidence S s((0, (X : ℤ), 0), (0, (X : ℤ) + 1, 0)) =
      (if ((0, 0, 0) : ℤ × ℤ × ℤ) ∈ S then 1 else 0) +
        if ((0, (m : ℤ) + 1, 0) : ℤ × ℤ × ℤ) ∈ S then 1 else 0 := by
  set f : ℕ → F2 := fun k => if ((0, (k : ℤ), 0) : ℤ × ℤ × ℤ) ∈ S then 1 else 0 with hf
  have h1 : ∀ n : ℕ, ∑ k ∈ range (n + 1), (f k + f (k + 1)) = f 0 + f (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, add_assoc, ← add_assoc (f (n + 1)), F2.add_self, zero_add]
  have h2 := h1 m
  rw [← Fin.sum_univ_eq_sum_range fun k => f k + f (k + 1)] at h2
  simp only [hf, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h2
  refine Eq.trans (sum_congr rfl fun X _ => ?_) h2
  rw [Sym2.incidence_mk]

/-- **The row of preparation errors is a logical operator**: it flips no detector and flips the
logical operator. -/
theorem isLogical_prepRow : (problem b m T).IsLogical (F2.indicator (prepRow b m T)) := by
  classical
  have hsum : ∀ (c : (circuit b m T).Mech → F2) (S : Set (ℤ × ℤ × ℤ)),
      (∀ μ, c μ = ((matchingGraph b m T).lab μ).elim 0 (Sym2.incidence S)) →
      ∑ μ, c μ * F2.indicator (prepRow b m T) μ =
        (if ((0, 0, 0) : ℤ × ℤ × ℤ) ∈ S then 1 else 0) +
          if ((0, (m : ℤ) + 1, 0) : ℤ × ℤ × ℤ) ∈ S then 1 else 0 := by
    intro c S hc
    simp only [F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [prepRow, sum_image prepError_injective.injOn, ← sum_row_incidence S]
    refine sum_congr rfl fun X _ => ?_
    rw [hc, lab_prepError, Option.elim_some]
  constructor
  · funext d
    refine (hsum _ _ ((matchingGraph b m T).H_eq d)).trans ?_
    have hd := d.2.1.isLt
    rw [ite_eq_right, ite_eq_right, add_zero, Pi.zero_apply] <;>
      simp only [matchingGraph, detPos, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega
  · intro h
    have h0 := congrFun h 0
    have h1 := (hsum _ _ ((matchingGraph b m T).L_eq 0)).symm.trans h0
    rw [ite_eq_left (by simp [matchingGraph, boundaryA]), ite_eq_right, add_zero] at h1
    · exact one_ne_zero h1
    · simp only [matchingGraph, boundaryA, Set.mem_ofPred_eq]
      omega

/-- **The trade-off between rejection and failure for Fowler's circuit** with depolarizing noise of
rate `p ≤ 1/2` on every operation (and `h ≤ 1` in the steps with Hadamard gates). Every decoder and
every rule that rejects syndromes satisfy
`p ^ j ≤ P(rejected) + 2 P(accepted and fail) / p ^ (d - 2 j)` for `2 j ≤ d = m + 1`. -/
theorem pow_le_rejected_add {p h : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {j : ℕ} (hj : 2 * j ≤ m + 1) (dec : Decoder (problem b m T)) (rej : (Det m T → F2) → Prop) :
    p ^ j ≤ eventProb ((circuit b m T).depolWeight (strength p h))
        (fun Φ => rej ((problem b m T).H *ᵥ F2.indicator Φ)) +
      2 / p ^ (m + 1 - 2 * j) * eventProb ((circuit b m T).depolWeight (strength p h)) (fun Φ =>
        ¬ rej ((problem b m T).H *ᵥ F2.indicator Φ) ∧
          (problem b m T).L *ᵥ (F2.indicator Φ +
            dec.decode ((problem b m T).H *ᵥ F2.indicator Φ)) ≠ 0) := by
  classical
  have hs1 : ∀ n, strength p h n ≤ 1 := fun n => by unfold strength; split_ifs <;> linarith
  have hs0 := strength_nonneg hp0.le hh0
  have hrate : ∀ X, (circuit b m T).faultRate (strength p h) (prepError b m T X) = p := by
    intro X
    refine (ite_eq_left (prep_mem_ops X)).trans ?_
    simp [prepError, TimedOp.errorProb, strength]
  have hsite : ∀ s : Fin (circuit b m T).N × TimedOp (Qubit m T),
      ∑ μ : (circuit b m T).Mech with (μ.1, μ.2.1) = s,
        (circuit b m T).faultRate (strength p h) μ ≤ 1 :=
    (circuit b m T).sum_faultRate_le hs1
  have key := DistProblem.exclusive_pow_le_rejected_add (P := problem b m T)
    (σ := fun μ : (circuit b m T).Mech => (μ.1, μ.2.1)) (ℓ := prepRow b m T)
    (q := (circuit b m T).faultRate (strength p h)) (p := p) (j := j)
    ((circuit b m T).faultRate_nonneg hs0) hsite ?_ ?_ ?_ isLogical_prepRow
    (by rwa [card_prepRow]) hp0 hp1 dec rej
  · rwa [card_prepRow] at key
  · intro μ hμ ν hν h1
    obtain ⟨X, -, rfl⟩ := mem_image.1 (mem_coe.1 hμ)
    obtain ⟨Y, -, rfl⟩ := mem_image.1 (mem_coe.1 hν)
    have h2 := (Prod.mk.inj h1).2
    unfold prepError at h2 ⊢
    simp only at h2
    rw [h2]
  · intro μ hμ
    obtain ⟨X, -, rfl⟩ := mem_image.1 hμ
    exact hrate X
  · intro μ hμ ν hν hne
    obtain ⟨X, -, rfl⟩ := mem_image.1 hμ
    obtain ⟨n, op, P⟩ := ν
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hν
    have hP : P ≠ (b.flipError, (0, 0)) := fun h => hne (by rw [h]; rfl)
    unfold TimedCircuit.faultRate
    simp [prepError, TimedOp.errorProb, hP]

/-- **Postselection multiplies the exponent by exactly `1 + g`: circuit-level noise.** Every
operation of the printed circuit fails with probability `p ≤ 1/3920`, with
`156800 p ^ (η / 2) ≤ 1`, and there are `T + 1 < 2 ^ d` rounds, `d = m + 1`. A matching decoder
rejects a run if the gap is at most `g d log (1 / (980 p))`. The probabilities `F` that a run is
accepted and fails and `R` that it is rejected satisfy

* `F ≤ 39200 ^ d p ^ ((1 + g) d / 2)`, and `F ≥ p ^ ((1 + g + η) d / 2 + 1) / 4` if `g + η ≤ 1`;
* `R ≤ 39200 ^ d p ^ ((1 - g) d / 2)`, and `R ≥ p ^ ((1 - g + η) d / 2 + 1) / 2` if
  `2 ≤ (g - η) d`. -/
theorem postselection_exponents (hm : 1 ≤ m) (hT : T + 2 ≤ 2 ^ (m + 1)) {p g η : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 3920) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hη : 0 ≤ η)
    (hpη : 156800 * p ^ (η / 2) ≤ 1) {dec : Decoder (problem b m T)}
    (hdec : IsMatchingDecoder p p dec) {F R : ℝ}
    (hF : F = acceptedFail p p (gapThreshold 980 m p g) dec)
    (hR : R = rejected b m T p p (gapThreshold 980 m p g)) :
    (F ≤ 39200 ^ (m + 1) * p ^ ((1 + g) * (m + 1 : ℕ) / 2) ∧
      (g + η ≤ 1 → p ^ ((1 + g + η) * (m + 1 : ℕ) / 2 + 1) / 4 ≤ F)) ∧
    R ≤ 39200 ^ (m + 1) * p ^ ((1 - g) * (m + 1 : ℕ) / 2) ∧
      (2 ≤ (g - η) * (m + 1 : ℕ) → p ^ ((1 - g + η) * (m + 1 : ℕ) / 2 + 1) / 2 ≤ R) := by
  have hp' : p < 1 / 980 := by linarith
  have h980 : 0 < p * 980 := by positivity
  have hρ : √(p * 980) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  -- the prefactor
  have hpre : ∀ a : ℝ, a ≤ 2 →
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (a * (m + 1)) / (1 - √(p * 980)) ≤
        39200 ^ (m + 1) * p ^ (a * (m + 1 : ℕ) / 2) := by
    intro a ha
    have h1 : √(p * 980) ^ (a * (m + 1)) = p ^ (a * (m + 1 : ℕ) / 2) *
        (980 : ℝ) ^ (a * (m + 1 : ℕ) / 2) := by
      rw [← Real.mul_rpow hp0.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul h980.le]
      push_cast
      congr 1
      ring
    have h2 : (980 : ℝ) ^ (a * (m + 1 : ℕ) / 2) ≤ 980 ^ (m + 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    have h3 : ((T : ℝ) + 2) ≤ 2 ^ (m + 1) := by exact_mod_cast hT
    have h4 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
    have h5 : (10 : ℝ) ≤ 10 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
    rw [h1, div_le_iff₀ (by linarith)]
    calc 5 * ((T : ℝ) + 2) * (m + 1) * (p ^ (a * (m + 1 : ℕ) / 2) *
          (980 : ℝ) ^ (a * (m + 1 : ℕ) / 2))
        ≤ 5 * 2 ^ (m + 1) * 2 ^ (m + 1) * (p ^ (a * (m + 1 : ℕ) / 2) * 980 ^ (m + 1)) := by
          gcongr
      _ = 10 * (2 ^ (m + 1) * 2 ^ (m + 1) * 980 ^ (m + 1)) * p ^ (a * (m + 1 : ℕ) / 2) *
            (1 / 2) := by ring
      _ ≤ 10 ^ (m + 1) * (2 ^ (m + 1) * 2 ^ (m + 1) * 980 ^ (m + 1)) *
            p ^ (a * (m + 1 : ℕ) / 2) * (1 - √(p * 980)) := by
          gcongr
          linarith
      _ = _ := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          norm_num
  have hFu := (eightStep_acceptedFail_le g hp0 hp' hm hdec).trans (hpre (1 + g) (by linarith))
  have hRu := (eightStep_rejected_le (b := b) (T := T) hg0 hp0 hp' hm).trans
    (hpre (1 - g) (by linarith))
  rw [← hF] at hFu
  rw [← hR] at hRu
  have h := Decoding.exponent_lower_bounds (R := R) (F := F) (C := 39200) (g := g) (η := η)
    (by omega : 1 ≤ m + 1) hp0 (by linarith) (by norm_num) hη hg1 (by linarith) (fun j hj => by
      rw [hR, hF]
      exact pow_le_rejected_add hp0 (by linarith) hp0.le (by linarith) hj dec _) hRu hFu
  exact ⟨⟨hFu, h.1 hg0⟩, hRu, h.2⟩

end FowlerCircuit
