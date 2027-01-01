/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CoherentAcceptance

/-!
# Postselection hardly distinguishes code states under coherent noise: one gadget

A postselected gadget can act as a weak measurement of a logical operator. Under coherent noise
it may accept one code state more often than another, and over many gadgets this bias can move
the logical state. This file bounds the bias of one gadget: if the Knill–Laflamme pairing
condition of order `d` holds, the acceptance probabilities of two inputs differ only at order
`q ^ d`.

## The model and the hypothesis

The model is that of `FTQCLean.FT.Postselection.CoherentAcceptance`.
* The output for each of the two inputs is a sum over fault paths, `∑ Φ, W₁ Φ` and
  `∑ Φ, W₂ Φ`, with `‖W Φ‖ ≤ q ^ #Φ`. For local Markovian noise with contractive ideal
  operations this is `norm_markovOut_le`.
* Acceptance is the orthogonal projection onto `K`.
* The hypothesis is the **Knill–Laflamme pairing condition** `KnillLaflammePairing K W₁ W₂ d`:
  pairs of fault paths with fewer than `d` faults in all have the same accepted inner products
  for both inputs.
  * For two code states of a code of distance `d`, and a circuit in which each fault spreads to
    at most one data qubit, this is what the Knill–Laflamme conditions give. That derivation is
    not proved here.
  * For a circuit with hook errors, `d` must be replaced by the least number of faults whose
    propagated errors can combine to a logical operator.

## Results

* `CoherentLogicalBias.abs_acceptProb_sub_le`: the acceptance probabilities differ by at most
  `2 ∑ q ^ (#Φ + #Φ')` over the pairs with `#Φ + #Φ' ≥ d`.
* `CoherentLogicalBias.abs_acceptProb_sub_le_choose`: they differ by at most
  `2 C(2 L, t + 1) (e q) ^ (t + 1)` for `d = t + 1` and `q (2 L - t - 1) ≤ t + 1`.
* `CoherentLogicalBias.knillLaflammePairing_one`: the hypothesis is satisfiable. For local
  Markovian noise, two inputs whose ideal outputs are accepted with the same norm satisfy it with
  `d = 1`. This only shows that the hypothesis is not vacuous; the useful orders `d ≥ 2` need a
  code.

## Status

This is the coherent counterpart, for **one** gadget, of the Bayes step in Lemma 4 of
Aliferis, Gottesman and Preskill (quant-ph/0703264). Combined with
`CoherentPostselection.acceptProb_ge` (`p_acc ≥ 1 - ((1 + q) ^ L - 1) ^ 2`), it bounds by
`1 + O((2 L q) ^ d)` how much one gadget moves the odds between two code states. A postselected
threshold for Markovian coherent noise, carried through concatenation, remains open. With a bath
there is none (`FTQCLean.FT.Postselection.CoherentNoThreshold`), and in that construction the
bias is of order `q` at every distance.

Numerical evidence (single-ancilla syndrome extraction, bias of order `q ^ 2` for `[[4,2,2]]`
and for Steane's code because of hook errors) is in
`docs/research/postselection/coherent_postselection.md`, section (C).

Sources: P. Aliferis, D. Gottesman and J. Preskill, quant-ph/0703264, Lemma 4 and Section 14;
E. Knill and R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A 55, 900 (1997);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Sections 15.2
and 16.3.
-/

open Finset

namespace CoherentLogicalBias

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Loc : Type*} [Fintype Loc]
  [DecidableEq Loc]

/-- **The Knill–Laflamme pairing condition** of order `d` for two inputs (two code states) of a
gadget with fault-path outputs `W₁` and `W₂`: for every pair of fault paths with fewer than `d`
faults in all, the inner product of their accepted parts is the same for both inputs. For a code
of distance `d` and a circuit in which each fault spreads to at most one data qubit, this is the
Knill–Laflamme condition applied to the propagated data errors. -/
def KnillLaflammePairing (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (W₁ W₂ : Finset Loc → H) (d : ℕ) : Prop :=
  ∀ Φ Φ' : Finset Loc, #Φ + #Φ' < d →
    inner ℂ (K.starProjection (W₁ Φ)) (K.starProjection (W₁ Φ')) =
      inner ℂ (K.starProjection (W₂ Φ)) (K.starProjection (W₂ Φ'))

omit [DecidableEq Loc] in
/-- The acceptance probability as a double sum over fault paths. -/
theorem acceptProb_eq_sum (K : Submodule ℂ H) [K.HasOrthogonalProjection] (W : Finset Loc → H) :
    ((‖K.starProjection (∑ Φ, W Φ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Finset Loc × Finset Loc,
        inner ℂ (K.starProjection (W p.1)) (K.starProjection (W p.2)) := by
  rw [Fintype.sum_prod_type, map_sum]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ x, K.starProjection (W x))
  rw [sum_inner] at h
  simp_rw [inner_sum] at h
  exact_mod_cast h.symm

omit [DecidableEq Loc] in
/-- **The logical bias of one postselected gadget.** If the fault-path outputs for two inputs
satisfy `‖W Φ‖ ≤ q ^ #Φ` and the Knill–Laflamme pairing condition of order `d`, their
acceptance probabilities differ by at most twice the weight of the pairs of fault paths with at
least `d` faults in all. -/
theorem abs_acceptProb_sub_le (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {W₁ W₂ : Finset Loc → H} {q : ℝ} (hq : 0 ≤ q) (hW₁ : ∀ Φ, ‖W₁ Φ‖ ≤ q ^ #Φ)
    (hW₂ : ∀ Φ, ‖W₂ Φ‖ ≤ q ^ #Φ) {d : ℕ} (hKL : KnillLaflammePairing K W₁ W₂ d) :
    |‖K.starProjection (∑ Φ, W₁ Φ)‖ ^ 2 - ‖K.starProjection (∑ Φ, W₂ Φ)‖ ^ 2| ≤
      2 * ∑ p : Finset Loc × Finset Loc with d ≤ #p.1 + #p.2, q ^ (#p.1 + #p.2) := by
  set f : (Finset Loc → H) → Finset Loc × Finset Loc → ℂ :=
    fun W p => inner ℂ (K.starProjection (W p.1)) (K.starProjection (W p.2)) with hf
  have hterm : ∀ (W : Finset Loc → H), (∀ Φ, ‖W Φ‖ ≤ q ^ #Φ) → ∀ p,
      ‖f W p‖ ≤ q ^ (#p.1 + #p.2) := fun W hW p => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [pow_add]
    exact mul_le_mul ((K.norm_starProjection_apply_le _).trans (hW _))
      ((K.norm_starProjection_apply_le _).trans (hW _)) (norm_nonneg _) (pow_nonneg hq _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, acceptProb_eq_sum,
    acceptProb_eq_sum,
    ← sum_sub_distrib, ← sum_filter_of_ne (p := fun p : Finset Loc × Finset Loc =>
      d ≤ #p.1 + #p.2) fun p _ hp => by
        by_contra h
        exact hp (sub_eq_zero.2 (hKL p.1 p.2 (by omega))), mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  refine (norm_sub_le _ _).trans ?_
  have h1 := hterm W₁ hW₁ p
  have h2 := hterm W₂ hW₂ p
  simp only [hf] at h1 h2
  linarith

omit [DecidableEq Loc] in
/-- Pairs of fault paths are the fault paths of two copies of the gadget. -/
theorem sum_pairs_eq (q : ℝ) (d : ℕ) :
    ∑ p : Finset Loc × Finset Loc with d ≤ #p.1 + #p.2, q ^ (#p.1 + #p.2) =
      ∑ S : Finset (Loc ⊕ Loc) with d ≤ #S, q ^ #S := by
  refine sum_nbij' (fun p => p.1.disjSum p.2) (fun S => (S.toLeft, S.toRight)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa [card_disjSum] using hp
  · intro S hS
    simpa [card_toLeft_add_card_toRight] using hS
  · intro p _
    simp
  · intro S _
    simp [toLeft_disjSum_toRight]
  · intro p _
    rw [card_disjSum]

omit [DecidableEq Loc] in
/-- **The logical bias with explicit constants.** With `L` locations, the Knill–Laflamme pairing
condition of order `t + 1` and `q (2 L - t - 1) ≤ t + 1`, the acceptance probabilities of two
inputs differ by at most `2 C(2 L, t + 1) (e q) ^ (t + 1)`. -/
theorem abs_acceptProb_sub_le_choose (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {W₁ W₂ : Finset Loc → H} {q : ℝ} (hq : 0 ≤ q) (hW₁ : ∀ Φ, ‖W₁ Φ‖ ≤ q ^ #Φ)
    (hW₂ : ∀ Φ, ‖W₂ Φ‖ ≤ q ^ #Φ) {t : ℕ} (hKL : KnillLaflammePairing K W₁ W₂ (t + 1))
    (hsmall : q * ((2 * Fintype.card Loc : ℕ) - t - 1 : ℝ) ≤ t + 1) :
    |‖K.starProjection (∑ Φ, W₁ Φ)‖ ^ 2 - ‖K.starProjection (∑ Φ, W₂ Φ)‖ ^ 2| ≤
      2 * (((2 * Fintype.card Loc).choose (t + 1) : ℝ) * (Real.exp 1 * q) ^ (t + 1)) := by
  refine (abs_acceptProb_sub_le K hq hW₁ hW₂ hKL).trans ?_
  rw [sum_pairs_eq]
  have h := NonMarkovianThreshold.sum_powerset_card_gt_le
    (R := (univ : Finset (Loc ⊕ Loc))) (A := 2 * Fintype.card Loc) (t := t)
    (by simp [two_mul]) hq hsmall
  rw [powerset_univ] at h
  linarith

end Abstract

/-! ## An instance: local Markovian noise, order `1` -/

section Markov

open MarkovianNoise CoherentPostselection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {n : ℕ}

/-- The fault paths of local Markovian noise with ideal operations of norm at most `1` and
deviations of norm at most `q` have outputs of norm at most `q ^ #Φ`. -/
theorem norm_markovOut_le {U D : Fin n → H →L[ℂ] H} {q : ℝ}
    (hU : ∀ l, ‖U l‖ ≤ 1) (hD : ∀ l, ‖D l‖ ≤ q) {ψ : H} (hψ : ‖ψ‖ ≤ 1) (Φ : Finset (Fin n)) :
    ‖markovOut U D ψ Φ‖ ≤ q ^ #Φ := by
  refine (ContinuousLinearMap.le_opNorm_of_le _ hψ).trans ?_
  rw [mul_one]
  refine (norm_mkPiAlgebraFin_le _).trans ?_
  calc ∏ j, ‖Φ.piecewise D U j‖ ≤ ∏ j, (if j ∈ Φ then q else 1) := by
        refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
        by_cases hj : j ∈ Φ
        · rw [piecewise_eq_of_mem _ _ _ hj, ite_eq_left hj]
          exact hD j
        · rw [piecewise_eq_of_notMem _ _ _ hj, ite_eq_right hj]
          exact hU j
    _ = q ^ #Φ := by rw [prod_ite_mem, univ_inter, prod_const]

omit [Nontrivial H] in
/-- **The pairing condition is satisfiable**: for two inputs whose ideal outputs are accepted and
have the same norm, the Knill–Laflamme pairing condition of order `1` holds. -/
theorem knillLaflammePairing_one (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (U D : Fin n → H →L[ℂ] H) {ψ₁ ψ₂ : H}
    (h₁ : MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ₁ ∈ K)
    (h₂ : MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ₂ ∈ K)
    (hn : ‖MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ₁‖ =
      ‖MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ₂‖) :
    KnillLaflammePairing K (markovOut U D ψ₁) (markovOut U D ψ₂) 1 := by
  intro Φ Φ' h
  obtain rfl : Φ = ∅ := card_eq_zero.1 (by omega)
  obtain rfl : Φ' = ∅ := card_eq_zero.1 (by omega)
  have he : ∀ ψ, markovOut U D ψ ∅ = MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ :=
    fun ψ => by simp [markovOut, markovWeight]
  rw [he, he, (Submodule.starProjection_eq_self_iff).2 h₁,
    (Submodule.starProjection_eq_self_iff).2 h₂, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hn]

end Markov

end CoherentLogicalBias
