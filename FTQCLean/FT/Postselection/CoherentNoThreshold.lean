/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CoherentAcceptance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unbounded postselection has no threshold under coherent noise with a bath

`FTQCLean.FT.Postselection.CoherentAcceptance` bounds the rejection of one postselected gadget of
`L` locations under coherent noise with an arbitrary bath by `((1 + q) ^ L - 1) ^ 2`, and the
error of its accepted output by `C(L, t + 1) (2 e q) ^ (t + 1) / √p_acc`. The bound is useful
only while `L q` is small. This file shows that, in the same model, it cannot be extended to
unbounded postselection. For every distance `w ≥ 1` and every rate `q > 0`, a gadget of about
`w + π / (2 q)` locations is accepted with positive probability, and every accepted run has the
logical error (`CoherentNoThreshold.exists_accepted_fails`).

## The model

The model is that of `CoherentPostselection.markov_acceptProb_ge` (Gottesman, Section 16.3):
* location operations `D l + 1` that are ideally the identity (resting locations);
* contractions whose deviations satisfy `‖D l‖ ≤ q`, so the fault-path weights
  `CoherentPostselection.markovOut` are locally bounded with rate `q`;
* acceptance is the orthogonal projection onto `accK`, flag `0`;
* the correct outputs form the subspace `corrS`, with no component on the logical error;
* the input `e0` is accepted and correct.

## The gadget

There are three registers: a logical operator of weight `w` (the data qubits it flips), a check
ancilla (the flag), and a bath.
* **The `w` locations of the logical operator.** Location `p` rotates, by an angle `θ`, its data
  qubit together with a bath counter, from `p` to `p + 1` recorded faults. The bath thus records
  how many faults occurred; the full logical error carries the amplitude `sin θ ^ w` and the
  record `w`.
* **The `N` resting locations of the flag**, after them. Each rotates the flag by `θ` towards `1`
  unless the bath records `w` faults. With `N θ = π / 2`, every branch with fewer than `w` faults
  ends with flag `1` and is rejected. The branch with the full logical error is accepted, with
  probability `sin θ ^ (2 w)`.

All rotations are unitary and differ from the identity by at most `θ ≤ q` (`norm_rot_le`,
`norm_dev_le`). Each acts on the qubits of its location and on the bath. The Hilbert space here
is the span of the states the circuit reaches: the basis state `(k, f)` has `k` recorded faults
(the data qubits of the first `k` locations flipped) and flag `f`. The physical operators leave
this span invariant and act on it as here. The model has no notion of locality, so that part of
the description is not checked by Lean.

## The hypotheses of the acceptance bound hold

The fault paths with fewer than `w` faults give correct accepted outputs (`good_devs`): the record
of `w` faults is reached only through all `w` locations of the logical operator (`below_prodL`).
So the hypotheses of `CoherentPostselection.infDist_accepted_le_choose` with `t + 1 = w` hold for
this gadget, while its conclusion fails (`exists_hyps_hold_accepted_fails`). There is no
contradiction with that theorem: here the number `L` of locations is at least `π / (2 q)`, so
`(1 + q) ^ L - 1 ≥ π / 2` and its remaining condition `((1 + q) ^ L - 1) ^ 2 < 1` fails.

## Not proved

The ideal circuit is the identity: the checks of a code are not modelled, and "logical error"
means the complete record.

## Remark

The construction uses the bath as a memory: it carries the record of the faults at the logical
operator to the later locations of the flag. A noise model without that memory (a Markovian
bath), the restriction on correlations under which Aliferis, Gottesman and Preskill prove their
postselected threshold (quant-ph/0703264, Section 4.2), or a cap on the size of each
postselected block (the case of `CoherentAcceptance`) would exclude it. This is a remark, not a
theorem.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 15.2 and 16.3; P. Aliferis, D. Gottesman and J. Preskill, quant-ph/0703264, Sections 2-4;
H. K. Ng and J. Preskill, arXiv:0810.4953, Section VI.3.
-/

open Finset

namespace CoherentNoThreshold

/-! ## Rotations of pairs of basis vectors -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator acting on the coordinates in `A` as `α v ω + β s ω v (σ ω)` and as `γ v ω`
outside `A`. With `α = cos θ`, `β = sin θ`, `γ = 1` it rotates each pair `{ω, σ ω}` of `A` by the
angle `θ`; with `α = cos θ - 1`, `β = sin θ`, `γ = 0` it is the deviation of that rotation from
the identity. -/
noncomputable def blk (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (α β γ : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun ω =>
        if ω ∈ A then (α : ℂ) * v ω + ((β * s ω : ℝ) : ℂ) * v (σ ω) else (γ : ℂ) * v ω
      map_add' := by
        intro x y
        ext ω
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro c x
        ext ω
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

theorem blk_apply (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (α β γ : ℝ)
    (v : EuclideanSpace ℂ ι) (ω : ι) :
    blk A σ s α β γ v ω =
      if ω ∈ A then (α : ℂ) * v ω + ((β * s ω : ℝ) : ℂ) * v (σ ω) else (γ : ℂ) * v ω :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The pairing of `A` by `σ`, with signs `s` of opposite values on each pair. -/
structure IsPairing (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) : Prop where
  mem : ∀ ω ∈ A, σ ω ∈ A
  invol : ∀ ω, σ (σ ω) = ω
  sign : ∀ ω ∈ A, s (σ ω) = - s ω
  sq : ∀ ω ∈ A, s ω ^ 2 = 1

omit [Fintype ι] [DecidableEq ι] in
theorem IsPairing.sum_comp {A : Finset ι} {σ : ι → ι} {s : ι → ℝ} (h : IsPairing A σ s)
    (f : ι → ℝ) : ∑ ω ∈ A, f (σ ω) = ∑ ω ∈ A, f ω :=
  Finset.sum_nbij' σ σ h.mem h.mem (fun ω _ => h.invol ω) (fun ω _ => h.invol ω)
    (fun _ _ => rfl)

/-- **The rotation of pairs preserves the sum of squares**: on `A` the operator `blk` multiplies
the squared norm by `α ^ 2 + β ^ 2`, outside `A` by `γ ^ 2`. -/
theorem norm_sq_blk {A : Finset ι} {σ : ι → ι} {s : ι → ℝ} (h : IsPairing A σ s) (α β γ : ℝ)
    (v : EuclideanSpace ℂ ι) :
    ‖blk A σ s α β γ v‖ ^ 2 =
      (α ^ 2 + β ^ 2) * ∑ ω ∈ A, ‖v ω‖ ^ 2 + γ ^ 2 * ∑ ω ∈ Aᶜ, ‖v ω‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_add_sum_compl A]
  congr 1
  · -- the cross terms cancel in pairs
    have hX : ∑ ω ∈ A, s ω * (v ω * (starRingEnd ℂ) (v (σ ω))).re = 0 := by
      have h1 := h.sum_comp fun ω => s ω * (v ω * (starRingEnd ℂ) (v (σ ω))).re
      have h2 : ∑ ω ∈ A, s (σ ω) * (v (σ ω) * (starRingEnd ℂ) (v (σ (σ ω)))).re =
          - ∑ ω ∈ A, s ω * (v ω * (starRingEnd ℂ) (v (σ ω))).re := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun ω hω => ?_
        rw [h.invol, h.sign ω hω]
        have : (v (σ ω) * (starRingEnd ℂ) (v ω)).re = (v ω * (starRingEnd ℂ) (v (σ ω))).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [this]
        ring
      simp only at h1
      linarith
    have hN := h.sum_comp fun ω => ‖v ω‖ ^ 2
    simp only at hN
    have hexp : ∀ ω ∈ A, ‖blk A σ s α β γ v ω‖ ^ 2 = α ^ 2 * ‖v ω‖ ^ 2 + β ^ 2 * ‖v (σ ω)‖ ^ 2 +
        2 * (α * β) * (s ω * (v ω * (starRingEnd ℂ) (v (σ ω))).re) := by
      intro ω hω
      rw [blk_apply, ite_eq_left hω, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.sq_norm,
        Complex.sq_norm, map_mul, Complex.conj_ofReal]
      have hs := h.sq ω hω
      have : ((α : ℂ) * v ω * ((β * s ω : ℝ) * (starRingEnd ℂ) (v (σ ω)))).re =
          α * β * s ω * (v ω * (starRingEnd ℂ) (v (σ ω))).re := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [this]
      linear_combination (β ^ 2 * Complex.normSq (v (σ ω))) * hs
    rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      hN, hX]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    rw [blk_apply, ite_eq_right (mem_compl.1 hω), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]

/-- The rotation of the pairs of `A` by the angle `θ`. -/
noncomputable abbrev rot (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (θ : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  blk A σ s (Real.cos θ) (Real.sin θ) 1

/-- Its deviation from the identity. -/
noncomputable abbrev dev (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (θ : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  blk A σ s (Real.cos θ - 1) (Real.sin θ) 0

theorem rot_eq_dev_add_one (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (θ : ℝ) :
    rot A σ s θ = dev A σ s θ + 1 := by
  ext v ω
  simp only [add_apply, one_apply_eq_self, PiLp.add_apply,
    blk_apply]
  split_ifs <;> push_cast <;> ring

theorem rot_sub_one (A : Finset ι) (σ : ι → ι) (s : ι → ℝ) (θ : ℝ) :
    rot A σ s θ - 1 = dev A σ s θ := by
  rw [rot_eq_dev_add_one, add_sub_cancel_right]

private theorem norm_sq_split (A : Finset ι) (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ ω ∈ A, ‖v ω‖ ^ 2 + ∑ ω ∈ Aᶜ, ‖v ω‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_add_sum_compl A]

/-- A rotation is an isometry. -/
theorem norm_rot_apply {A : Finset ι} {σ : ι → ι} {s : ι → ℝ} (h : IsPairing A σ s) (θ : ℝ)
    (v : EuclideanSpace ℂ ι) : ‖rot A σ s θ v‖ = ‖v‖ := by
  have h1 := norm_sq_blk h (Real.cos θ) (Real.sin θ) 1 v
  rw [Real.cos_sq_add_sin_sq, one_pow, one_mul, one_mul, ← norm_sq_split] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem norm_rot_le {A : Finset ι} {σ : ι → ι} {s : ι → ℝ} (h : IsPairing A σ s) (θ : ℝ) :
    ‖rot A σ s θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [norm_rot_apply h, one_mul]

/-- The deviation of a rotation by `θ` has norm at most `|θ|`. -/
theorem norm_dev_le {A : Finset ι} {σ : ι → ι} {s : ι → ℝ} (h : IsPairing A σ s) (θ : ℝ) :
    ‖dev A σ s θ‖ ≤ |θ| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg θ) fun v => by
    have h1 := norm_sq_blk h (Real.cos θ - 1) (Real.sin θ) 0 v
    have h2 := norm_sq_split A v
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hs := Real.cos_sq_add_sin_sq θ
    have hA : 0 ≤ ∑ ω ∈ A, ‖v ω‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hAc : 0 ≤ ∑ ω ∈ Aᶜ, ‖v ω‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ‖dev A σ s θ v‖ ^ 2 ≤ (|θ| * ‖v‖) ^ 2 := by
      rw [h1, mul_pow, sq_abs, h2]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Block

/-! ## The circuit

The basis states `(k, f)` of the space `EuclideanSpace ℂ (Fin (w + 1) × Bool)` stand for: the
bath has recorded faults at the first `k` of the `w` locations of the logical operator (and the
corresponding data qubits are flipped), and the check ancilla (the flag) is `f`. -/

/-- Basis labels: fault count and flag. -/
abbrev Idx (w : ℕ) := Fin (w + 1) × Bool

/-- The joint space of data, flag and bath, restricted to the states the circuit reaches. -/
abbrev Hs (w : ℕ) := EuclideanSpace ℂ (Idx w)

/-- Operators on it. -/
abbrev Op (w : ℕ) := Hs w →L[ℂ] Hs w

variable {w : ℕ}

/-- The `p`-th step of the logical fault: it moves the record from `p` to `p + 1` faults. -/
def ladA (p : Fin w) : Finset (Idx w) := univ.filter fun ω => ω.1 = p.castSucc ∨ ω.1 = p.succ

/-- The pairing `(p, f) ↔ (p + 1, f)`. -/
def ladσ (p : Fin w) (ω : Idx w) : Idx w :=
  if ω.1 = p.castSucc then (p.succ, ω.2) else if ω.1 = p.succ then (p.castSucc, ω.2) else ω

/-- Signs: `+1` on the larger count. -/
def ladS (p : Fin w) (ω : Idx w) : ℝ := if ω.1 = p.succ then 1 else -1

theorem isPairing_lad (p : Fin w) : IsPairing (ladA p) (ladσ p) (ladS p) := by
  have hne : p.castSucc ≠ p.succ := (Fin.castSucc_lt_succ (i := p)).ne
  refine ⟨fun ω hω => ?_, fun ⟨a, b⟩ => ?_, fun ω hω => ?_, fun ω hω => ?_⟩
  · simp only [ladA, mem_filter, mem_univ, true_and] at hω ⊢
    unfold ladσ
    split_ifs <;> simp_all
  · unfold ladσ
    split_ifs <;> simp_all
  · simp only [ladA, mem_filter, mem_univ, true_and] at hω
    unfold ladS ladσ
    split_ifs <;> simp_all
  · unfold ladS
    split_ifs <;> norm_num

/-- The flag rotation acts on the records with fewer than `w` faults. -/
def flagA (w : ℕ) : Finset (Idx w) := univ.filter fun ω => ω.1 ≠ Fin.last w

/-- The pairing `(k, 0) ↔ (k, 1)` of the flag. -/
def flagσ (ω : Idx w) : Idx w := (ω.1, !ω.2)

/-- Signs: `+1` on the flag value `1`. -/
def flagS (ω : Idx w) : ℝ := if ω.2 then 1 else -1

theorem isPairing_flag (w : ℕ) : IsPairing (flagA w) flagσ flagS := by
  refine ⟨fun ω hω => ?_, fun ω => ?_, fun ω _ => ?_, fun ω _ => ?_⟩
  · simpa [flagA, flagσ] using hω
  · simp [flagσ]
  · unfold flagS flagσ
    cases ω.2 <;> norm_num
  · unfold flagS
    split_ifs <;> norm_num

/-- The noisy step `p` of the logical fault, a rotation by `θ`. -/
noncomputable abbrev ladR (θ : ℝ) (p : Fin w) : Op w := rot (ladA p) (ladσ p) (ladS p) θ

/-- The noisy resting location of the flag, a rotation by `θ` unless the record is complete. -/
noncomputable abbrev flagR (w : ℕ) (θ : ℝ) : Op w := rot (flagA w) flagσ flagS θ

theorem ladσ_snd (p : Fin w) (ω : Idx w) : (ladσ p ω).2 = ω.2 := by
  unfold ladσ
  split_ifs <;> rfl

/-- The product of the first `m` steps of a family, the step `0` acting first. -/
noncomputable def prodL (f : Fin w → Op w) : (m : ℕ) → m ≤ w → Op w
  | 0, _ => 1
  | m + 1, h => f ⟨m, h⟩ * prodL f m (Nat.le_of_succ_le h)

theorem ofFn_prod_eq_prodL (f : Fin w → Op w) : ∀ (m : ℕ) (h : m ≤ w),
    (List.ofFn fun i : Fin m => f ⟨m - 1 - i, by have := i.isLt; omega⟩).prod = prodL f m h
  | 0, _ => by simp [prodL]
  | m + 1, h => by
    rw [List.ofFn_succ, List.prod_cons, prodL, ← ofFn_prod_eq_prodL f m]
    congr 2
    exact congrArg List.ofFn
      (funext fun i => congrArg f (Fin.ext (by simp only [Fin.val_succ]; omega)))

/-- The input: no fault recorded, flag `0`. -/
noncomputable def e0 (w : ℕ) : Hs w := EuclideanSpace.single ((0 : Fin (w + 1)), false) 1

theorem e0_apply (ω : Idx w) : e0 w ω = if ω = ((0 : Fin (w + 1)), false) then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

/-- **The logical fault, applied coherently.** After the first `m` steps the flag is `0`, no
record beyond `m` faults is present, and the record of `m` faults has amplitude `sin θ ^ m`. -/
theorem prodL_ladR (θ : ℝ) : ∀ (m : ℕ) (h : m ≤ w),
    (∀ k, prodL (ladR θ) m h (e0 w) (k, true) = 0) ∧
    (∀ k : Fin (w + 1), m < k.val → prodL (ladR θ) m h (e0 w) (k, false) = 0) ∧
    prodL (ladR θ) m h (e0 w) (⟨m, by omega⟩, false) = (Real.sin θ : ℂ) ^ m
  | 0, h => by
    have h0 : prodL (ladR θ) 0 h (e0 w) = e0 w := rfl
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩ <;> rw [h0, e0_apply]
    · simp
    · rw [ite_eq_right]
      simp only [Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_zero]
      omega
    · simp
  | m + 1, h => by
    obtain ⟨ha, hb, hc⟩ := prodL_ladR θ m (by omega)
    set u := prodL (ladR θ) m (by omega) (e0 w)
    have hu : prodL (ladR θ) (m + 1) h (e0 w) = ladR θ ⟨m, h⟩ u := rfl
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩ <;> rw [hu, blk_apply]
    · have ht : ∀ ω : Idx w, ω.2 = true → u ω = 0 := fun ⟨k', b⟩ hb' => by
        simp only at hb'
        subst hb'
        exact ha k'
      rw [ha, ht _ (by rw [ladσ_snd])]
      split_ifs <;> simp
    · have hk' : (k, false) ∉ ladA (⟨m, h⟩ : Fin w) := by
        simp [ladA, Fin.ext_iff]
        omega
      rw [ite_eq_right hk', hb k (by omega), mul_zero]
    · have hin : ((⟨m + 1, by omega⟩ : Fin (w + 1)), false) ∈ ladA (⟨m, h⟩ : Fin w) := by
        simp [ladA, Fin.ext_iff]
      have hσ : ladσ ⟨m, h⟩ (⟨m + 1, by omega⟩, false) = (⟨m, by omega⟩, false) := by
        simp [ladσ, Fin.ext_iff]
      have hs : ladS ⟨m, h⟩ ((⟨m + 1, by omega⟩ : Fin (w + 1)), false) = 1 := by
        simp [ladS]
      rw [ite_eq_left hin, hσ, hs, hc, hb _ (by simp)]
      push_cast
      ring

/-- **The flag rotations** act on the records of fewer than `w` faults as rotations by `r θ`. -/
theorem flagR_pow (θ : ℝ) : ∀ (r : ℕ) (v : Hs w) (k : Fin (w + 1)), k ≠ Fin.last w →
    (flagR w θ ^ r) v (k, false) =
        (Real.cos (r * θ) : ℂ) * v (k, false) - (Real.sin (r * θ) : ℂ) * v (k, true) ∧
      (flagR w θ ^ r) v (k, true) =
        (Real.cos (r * θ) : ℂ) * v (k, true) + (Real.sin (r * θ) : ℂ) * v (k, false)
  | 0, v, k, _ => by simp
  | r + 1, v, k, hk => by
    obtain ⟨h1, h2⟩ := flagR_pow θ r v k hk
    have hin : ∀ b, (k, b) ∈ flagA w := fun b => by simp [flagA, hk]
    rw [pow_succ', mul_apply_eq_comp, blk_apply, blk_apply, ite_eq_left (hin _),
      ite_eq_left (hin _)]
    simp only [flagσ, flagS, Bool.not_false, Bool.not_true, h1, h2, Bool.false_eq_true,
      ite_false, ite_true]
    have hc : Real.cos ((↑(r + 1) : ℝ) * θ) =
        Real.cos (r * θ) * Real.cos θ - Real.sin (r * θ) * Real.sin θ := by
      rw [← Real.cos_add]
      push_cast
      ring_nf
    have hs : Real.sin ((↑(r + 1) : ℝ) * θ) =
        Real.sin (r * θ) * Real.cos θ + Real.cos (r * θ) * Real.sin θ := by
      rw [← Real.sin_add]
      push_cast
      ring_nf
    rw [hc, hs]
    constructor <;> push_cast <;> ring

/-- The flag rotations leave the complete record alone. -/
theorem flagR_pow_last (θ : ℝ) (b : Bool) : ∀ (r : ℕ) (v : Hs w),
    (flagR w θ ^ r) v (Fin.last w, b) = v (Fin.last w, b)
  | 0, v => by simp
  | r + 1, v => by
    have hout : (Fin.last w, b) ∉ flagA w := by simp [flagA]
    rw [pow_succ', mul_apply_eq_comp, blk_apply, ite_eq_right hout,
      flagR_pow_last θ b r v]
    simp

/-! ## Acceptance and correctness -/

/-- Accepted: the flag is `0`. -/
def accK (w : ℕ) : Submodule ℂ (Hs w) where
  carrier := {v | ∀ k, v (k, true) = 0}
  add_mem' := fun ha hb k => by simp [ha k, hb k]
  zero_mem' := fun k => by simp
  smul_mem' := fun c v hv k => by simp [hv k]

/-- Correct: no component with the complete record, that is with the logical error. -/
def corrS (w : ℕ) : Submodule ℂ (Hs w) where
  carrier := {v | ∀ b, v (Fin.last w, b) = 0}
  add_mem' := fun ha hb b => by simp [ha b, hb b]
  zero_mem' := fun b => by simp
  smul_mem' := fun c v hv b => by simp [hv b]

/-- The projection onto the accepted subspace sets the coordinates of flag `1` to `0`. -/
theorem starProjection_accK (v : Hs w) :
    (accK w).starProjection v = WithLp.toLp 2 fun ω => if ω.2 then 0 else v ω := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun k => by simp) fun y hy => ?_
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun ⟨k, b⟩ _ => ?_
  cases b
  · simp
  · simp [show y (k, true) = 0 from hy k]

theorem e0_mem_accK : e0 w ∈ accK w := fun k => by simp [e0]

theorem e0_mem_corrS (hw : 1 ≤ w) : e0 w ∈ corrS w := fun b => by
  simp [e0, PiLp.single_apply, Fin.ext_iff]
  omega

theorem norm_e0 : ‖e0 w‖ = 1 := by simp [e0]

/-- **Every accepted output has the logical error.** With `N θ = π / 2`, after the logical fault
and `N` flag rotations, the accepted part of the output is `sin θ ^ w` times the state with the
complete record: it is orthogonal to the correct subspace. -/
theorem accepted_of_flag_ladder {θ : ℝ} {N : ℕ} (hN : N * θ = Real.pi / 2) :
    (accK w).starProjection ((flagR w θ ^ N * prodL (ladR θ) w le_rfl) (e0 w)) ∈ (corrS w)ᗮ ∧
    (accK w).starProjection ((flagR w θ ^ N * prodL (ladR θ) w le_rfl) (e0 w))
      (Fin.last w, false) = (Real.sin θ : ℂ) ^ w := by
  obtain ⟨ha, -, hc⟩ := prodL_ladR θ w le_rfl
  rw [mul_apply_eq_comp, starProjection_accK]
  refine ⟨(Submodule.mem_orthogonal _ _).2 fun y hy => ?_, ?_⟩
  · rw [PiLp.inner_apply]
    refine sum_eq_zero fun ⟨k, b⟩ _ => ?_
    cases b
    · by_cases hk : k = Fin.last w
      · subst hk
        simp [show y (Fin.last w, false) = 0 from hy false]
      · have h1 := (flagR_pow θ N (prodL (ladR θ) w le_rfl (e0 w)) k hk).1
        rw [hN, Real.cos_pi_div_two, Real.sin_pi_div_two, ha] at h1
        simp [h1]
    · simp
  · simp only [Bool.false_eq_true, ite_false]
    rw [flagR_pow_last]
    exact hc

/-! ## The gadget in the model of `CoherentAcceptance` -/

/-- The location operations: `N` resting locations of the flag, preceded in time by the `w`
locations of the logical fault (the product puts later locations to the left). -/
noncomputable def ops (w N : ℕ) (θ : ℝ) : Fin (N + w) → Op w :=
  Fin.append (fun _ : Fin N => flagR w θ) fun i : Fin w => ladR θ (Fin.rev i)

theorem mkPiAlgebraFin_ops (N : ℕ) (θ : ℝ) :
    MultilinearMap.mkPiAlgebraFin ℂ (N + w) (Op w) (ops w N θ) =
      flagR w θ ^ N * prodL (ladR θ) w le_rfl := by
  rw [MultilinearMap.mkPiAlgebraFin_apply, ops, List.ofFn_fin_append, List.prod_append,
    List.ofFn_const, List.prod_replicate, ← ofFn_prod_eq_prodL]
  exact congrArg _ (congrArg _ (congrArg List.ofFn
    (funext fun i => congrArg _ (Fin.ext (by simp only [Fin.val_rev]; omega)))))

/-- The deviations of the location operations from the identity. -/
noncomputable def devs (w N : ℕ) (θ : ℝ) : Fin (N + w) → Op w := fun l => ops w N θ l - 1

/-- The conclusion of `exists_accepted_fails` for given deviations `D`. -/
def Fails (q : ℝ) {n : ℕ} (D : Fin n → Op w) : Prop :=
  (∀ l, ‖D l + 1‖ ≤ 1) ∧ (∀ l, ‖D l‖ ≤ q) ∧
    IsLocallyBounded (CoherentPostselection.markovOut (fun _ => 1) D (e0 w)) (fun _ => q) ∧
    0 < ‖(accK w).starProjection
      (MultilinearMap.mkPiAlgebraFin ℂ n (Op w) (D + fun _ => 1) (e0 w))‖ ∧
    (accK w).starProjection (MultilinearMap.mkPiAlgebraFin ℂ n (Op w) (D + fun _ => 1) (e0 w))
      ∈ (corrS w)ᗮ

theorem fails_devs {q : ℝ} (hq : 0 < q) : ∃ (N : ℕ) (θ : ℝ), Fails q (devs w N θ) := by
  set N := ⌈Real.pi / (2 * q)⌉₊ + 1 with hN
  set θ := Real.pi / (2 * N) with hθ
  have hNpos : (0 : ℝ) < N := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθq : θ ≤ q := by
    rw [hθ, div_le_iff₀ (by positivity)]
    have h1 : Real.pi / (2 * q) ≤ N := by
      rw [hN]
      push_cast
      linarith [Nat.le_ceil (Real.pi / (2 * q))]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h1N : (1 : ℝ) ≤ N := by
    have := Nat.cast_nonneg (α := ℝ) ⌈Real.pi / (2 * q)⌉₊
    rw [hN]
    push_cast
    linarith
  have hθπ : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hNθ : (N : ℝ) * θ = Real.pi / 2 := by
    rw [hθ]
    field_simp
  have hD : ((fun l => ops w N θ l - 1) + fun _ => (1 : Op w)) = ops w N θ :=
    funext fun l => by simp
  have hops : ∀ l, ‖ops w N θ l‖ ≤ 1 ∧ ‖ops w N θ l - 1‖ ≤ q := fun l => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · have h := norm_dev_le (isPairing_flag w) θ
      rw [← rot_sub_one] at h
      rw [ops, Fin.append_left]
      exact ⟨norm_rot_le (isPairing_flag w) θ, h.trans (by rwa [abs_of_pos hθ0])⟩
    · have h := norm_dev_le (isPairing_lad (Fin.rev i)) θ
      rw [← rot_sub_one] at h
      rw [ops, Fin.append_right]
      exact ⟨norm_rot_le (isPairing_lad _) θ, h.trans (by rwa [abs_of_pos hθ0])⟩
  refine ⟨N, θ, fun l => show ‖ops w N θ l - 1 + 1‖ ≤ 1 by rw [sub_add_cancel]; exact (hops l).1,
    fun l => (hops l).2, fun S => ?_, ?_⟩
  · refine (CoherentPostselection.isLocallyBounded_markovOut (fun _ => 1) _
      (fun l => show ‖ops w N θ l - 1 + 1‖ ≤ 1 by
        rw [sub_add_cancel]; exact (hops l).1) (by rw [norm_e0]) S).trans ?_
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => (hops l).2
  · rw [show (devs w N θ + fun _ => (1 : Op w)) = ops w N θ from hD, mkPiAlgebraFin_ops]
    obtain ⟨h1, h2⟩ := accepted_of_flag_ladder (w := w) hNθ
    refine ⟨norm_pos_iff.2 fun h0 => ?_, h1⟩
    rw [h0] at h2
    have : (Real.sin θ : ℂ) ^ w ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne')
    exact this (by simpa using h2.symm)

/-- **Unbounded postselection has no threshold under coherent noise with a bath.** For every
`w ≥ 1` and every rate `q > 0` there is a postselected gadget in the model of
`CoherentPostselection.markov_acceptProb_ge` (location operations `D l + 1`, ideally the
identity, contractions with deviations `‖D l‖ ≤ q`, so locally bounded weights with rate `q`;
the input `e0 w` is accepted and correct, `e0_mem_accK`, `e0_mem_corrS`) whose noisy output is
accepted with positive probability while its accepted part is orthogonal to the correct subspace:
every accepted run has the logical error. The gadget has `w + ⌈π / (2 q)⌉ + 1` locations. -/
theorem exists_accepted_fails {q : ℝ} (hq : 0 < q) :
    ∃ (n : ℕ) (D : Fin n → Op w), (∀ l, ‖D l + 1‖ ≤ 1) ∧ (∀ l, ‖D l‖ ≤ q) ∧
      IsLocallyBounded (CoherentPostselection.markovOut (fun _ => 1) D (e0 w)) (fun _ => q) ∧
      0 < ‖(accK w).starProjection
        (MultilinearMap.mkPiAlgebraFin ℂ n (Op w) (D + fun _ => 1) (e0 w))‖ ∧
      (accK w).starProjection (MultilinearMap.mkPiAlgebraFin ℂ n (Op w) (D + fun _ => 1) (e0 w))
        ∈ (corrS w)ᗮ := by
  obtain ⟨N, θ, h⟩ := fails_devs (w := w) hq
  exact ⟨N + w, devs w N θ, h⟩

/-! ## Fault paths with fewer than `w` faults are correct -/

/-- No record of more than `j` faults. -/
def Below (j : ℕ) (v : Hs w) : Prop := ∀ k : Fin (w + 1), j < k.val → ∀ b, v (k, b) = 0

theorem blk_zero_apply {A : Finset (Idx w)} {σ : Idx w → Idx w} {s : Idx w → ℝ} {α β : ℝ}
    {v : Hs w} {ω : Idx w} (h : ω ∈ A → v ω = 0 ∧ v (σ ω) = 0) : blk A σ s α β 0 v ω = 0 := by
  rw [blk_apply]
  split_ifs with hω
  · rw [(h hω).1, (h hω).2]
    simp
  · simp

/-- A factor of the logical fault (the deviation of step `p`, or the identity) keeps the record
below `j ≠ p`, and raises the bound `p` by one. -/
theorem below_lad {θ : ℝ} {p : Fin w} {f : Op w}
    (hf : f = dev (ladA p) (ladσ p) (ladS p) θ ∨ f = 1) {j : ℕ} {v : Hs w} (hv : Below j v) :
    (j ≠ p.val → Below j (f v)) ∧ (j = p.val → Below (j + 1) (f v)) := by
  rcases hf with rfl | rfl
  · refine ⟨fun hj k hk b => blk_zero_apply fun hω => ?_,
      fun hj k hk b => blk_zero_apply fun hω => ?_⟩ <;>
      simp only [ladA, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at hω
    · refine ⟨hv k hk b, ?_⟩
      rcases hω with h | h
      · obtain rfl : k = p.castSucc := Fin.ext (by simp [h])
        rw [show ladσ p (p.castSucc, b) = (p.succ, b) by simp [ladσ]]
        exact hv _ (by simp; omega) b
      · obtain rfl : k = p.succ := Fin.ext (by simp [h])
        rw [show ladσ p (p.succ, b) = (p.castSucc, b) by
          simp [ladσ, (Fin.castSucc_lt_succ (i := p)).ne']]
        exact hv _ (by simp; omega) b
    · omega
  · exact ⟨fun _ => hv, fun _ k hk => hv k (by omega)⟩

/-- **The record of `w` faults needs all `w` steps.** After the first `m` factors the record is
at most `m`, and at most `p` if the factor of step `p < m` is the identity. -/
theorem below_prodL (θ : ℝ) (f : Fin w → Op w)
    (hf : ∀ p, f p = dev (ladA p) (ladσ p) (ladS p) θ ∨ f p = 1) : ∀ (m : ℕ) (h : m ≤ w),
    Below m (prodL f m h (e0 w)) ∧
      ∀ p : Fin w, p.val < m → f p = 1 → Below p.val (prodL f m h (e0 w))
  | 0, h => ⟨fun k hk b => by
      rw [show prodL f 0 h (e0 w) = e0 w from rfl, e0_apply, ite_eq_right]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      omega, fun p hp => absurd hp (by omega)⟩
  | m + 1, h => by
    obtain ⟨h1, h2⟩ := below_prodL θ f hf m (by omega)
    have hu : prodL f (m + 1) h (e0 w) = f ⟨m, h⟩ (prodL f m (by omega) (e0 w)) := rfl
    rw [hu]
    refine ⟨(below_lad (hf _) h1).2 rfl, fun p hp hfp => ?_⟩
    rcases Nat.lt_or_ge p.val m with hpm | hpm
    · exact (below_lad (hf _) (h2 p hpm hfp)).1 (by simp; omega)
    · obtain rfl : p = ⟨m, h⟩ := Fin.ext (by simp; omega)
      rw [hfp]
      exact h1

/-- **The good fault paths give correct accepted outputs**: the hypothesis of
`CoherentPostselection.infDist_accepted_le_choose` with `t + 1 = w`, for this gadget. -/
theorem good_devs (N : ℕ) (θ : ℝ) :
    (accK w).starProjection (∑ Φ with ¬ w ≤ #Φ,
      CoherentPostselection.markovOut (fun _ => 1) (devs w N θ) (e0 w) Φ) ∈ corrS w := by
  have hP : ∀ v ∈ corrS w, (accK w).starProjection v ∈ corrS w := fun v hv b => by
    rw [starProjection_accK]
    simp [show v (Fin.last w, b) = 0 from hv b]
  refine hP _ (Submodule.sum_mem _ fun Φ hΦ => ?_)
  have hcard : #Φ < w := by simpa using hΦ
  obtain ⟨i, hi⟩ : ∃ i : Fin w, Fin.natAdd N i ∉ Φ := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hsub : univ.image (Fin.natAdd N : Fin w → Fin (N + w)) ⊆ Φ := fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      exact hcon j
    have := card_le_card hsub
    rw [card_image_of_injective _ (Fin.natAdd_injective w N), card_univ, Fintype.card_fin] at this
    omega
  set f : Fin w → Op w := fun p => Φ.piecewise (devs w N θ) (fun _ => 1) ((Fin.rev p).natAdd N)
  have hf : ∀ p, f p = dev (ladA p) (ladσ p) (ladS p) θ ∨ f p = 1 := fun p => by
    by_cases hp : (Fin.rev p).natAdd N ∈ Φ
    · left
      simp only [f, piecewise_eq_of_mem _ _ _ hp, devs, ops, Fin.append_right, Fin.rev_rev]
      exact rot_sub_one _ _ _ _
    · right
      simp only [f, piecewise_eq_of_notMem _ _ _ hp]
  have hlad : (List.ofFn fun j : Fin w =>
      Φ.piecewise (devs w N θ) (fun _ => 1) (j.natAdd N)).prod (e0 w) ∈ corrS w := by
    rw [show (List.ofFn fun j : Fin w => Φ.piecewise (devs w N θ) (fun _ => 1) (j.natAdd N)) =
        List.ofFn fun j : Fin w => f ⟨w - 1 - j, by omega⟩ from
      congrArg List.ofFn (funext fun j => by
        simp only [f]
        congr 2
        exact Fin.ext (by simp [Fin.val_rev]; omega)),
      ofFn_prod_eq_prodL f w le_rfl]
    have hb := (below_prodL θ f hf w le_rfl).2 (Fin.rev i) (Fin.rev i).isLt
      (by simp only [f]; rw [Fin.rev_rev]; exact piecewise_eq_of_notMem _ _ _ hi)
    exact fun b => hb (Fin.last w) (by simp; omega) b
  have hflag : ∀ L : List (Op w), (∀ g ∈ L, g = dev (flagA w) flagσ flagS θ ∨ g = 1) →
      ∀ v ∈ corrS w, L.prod v ∈ corrS w := by
    intro L
    induction L with
    | nil => exact fun _ v hv => hv
    | cons g L ih =>
      intro hL v hv
      rw [List.prod_cons, mul_apply_eq_comp]
      have hv' := ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')) v hv
      rcases hL g (List.mem_cons_self) with rfl | rfl
      · exact fun b => blk_zero_apply fun hω => absurd hω (by simp [flagA])
      · exact hv'
  simp only [CoherentPostselection.markovOut, MarkovianNoise.markovWeight,
    MultilinearMap.mkPiAlgebraFin_apply]
  rw [List.ofFn_add, List.prod_append, mul_apply_eq_comp]
  refine hflag _ (fun g hg => ?_) _ hlad
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
  by_cases hj : j.castLE (Nat.le_add_right N w) ∈ Φ
  · left
    have : j.castLE (Nat.le_add_right N w) = Fin.castAdd w j := rfl
    rw [piecewise_eq_of_mem _ _ _ hj, devs, this, ops, Fin.append_left]
    exact rot_sub_one _ _ _ _
  · right
    exact piecewise_eq_of_notMem _ _ _ hj

/-- **The acceptance bound of `CoherentAcceptance` does not extend to unbounded
postselection.** For every `w ≥ 1` and every rate `q > 0` there is a gadget in the model of
`CoherentPostselection.markov_acceptProb_ge` for which the hypotheses of
`CoherentPostselection.infDist_accepted_le_choose` with `t + 1 = w` hold (rate `q`, the input
accepted, the fault paths with fewer than `w` faults giving correct accepted outputs), but whose
accepted output is nonzero and orthogonal to the correct subspace. -/
theorem exists_hyps_hold_accepted_fails (hw : 1 ≤ w) {q : ℝ} (hq : 0 < q) :
    ∃ (n : ℕ) (D : Fin n → Op w), Fails q D ∧ e0 w ∈ accK w ∧ e0 w ∈ corrS w ∧
      (accK w).starProjection (∑ Φ with ¬ w ≤ #Φ,
        CoherentPostselection.markovOut (fun _ => 1) D (e0 w) Φ) ∈ corrS w := by
  obtain ⟨N, θ, h⟩ := fails_devs (w := w) hq
  exact ⟨N + w, devs w N θ, h, e0_mem_accK, e0_mem_corrS hw, good_devs N θ⟩

end CoherentNoThreshold
