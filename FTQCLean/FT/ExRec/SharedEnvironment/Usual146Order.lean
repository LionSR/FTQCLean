/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Printed146Order

/-!
# Theorem 14.6 as printed fails for transversal gates and the usual Steane error corrections

Gottesman's Theorem 14.6 (Level Reduction, eq. (14.42)) bounds the rate of the reduced noise at
a location `L` of `C` by the sum, over the minimal malignant sets `S` of the untruncated
extended rectangle of `L`, of `∏_{M ∈ S} p_M`, for adversarial stochastic noise in the sense of
Definition 14.1, in which every faulty location, those of error corrections included,
interacts with one persistent environment. `Printed146` refutes this with an error correction
made for the purpose. Here the gadgets are the usual ones of the Steane kit: transversal gates
and the Steane error correction with verified `|0̄⟩` ancillas (`ecOp`, 226 locations).

**Book erratum:** the statement is false also for these gadgets (`t = 1`). Only the last step
is derived in Lean: the decoded run below cannot come from reduced noise with the rates of
(14.42). The facts on the gadgets (the four faults and the benign pairs) are argued here and in
the design note, not derived from the compiled circuit of the Steane kit.

## The faults

In the error correction `e_b` of `b` between `u` and `v` (all three of rate `p`):

* `r₁` (location 103, the `CNOT` from qubit `3` to qubit `1` in the encoder of the kept block
  of the second ancilla): the error `X₁`, and `X₃` when an environment qubit `q`, in `|+⟩`, is
  `1`; the encoder makes them `X₁` and `X₁X₂X₃`;
* `r₂` (location 163, a measurement of the first copy of that ancilla): the two records
  disagree and the kept block is not corrected; after the Hadamards the second ancilla carries
  `Z₁`, resp. `Z₁Z₂Z₃ ≡ Z₁ Z₆ Z̄`, which reach the data after its phase syndrome was taken;
* `l₃` (location 225, the correction of the data qubit `6`): `Z₆` when `q = 1`.

The residual error of `b` is `Z₁ Z̄ ^ q`: `q` learns the logical `Z` value of `b` (in the `X`
basis of `q`). In the error correction `e_a` of `a` before `v` the fault `m` (location 211, the
`X` measurement of the qubit `6` of the first ancilla, rate `p`) leaves `Z₆` on `a`. The
transversal `CNOT` of `v` from `a` to `b` moves `Z₁` from `b` to `a`, and `Z₁Z₆ ≡ Z₀ Z̄` is
decoded to a logical phase flip of `a`. Two faults of rate `1` at `w` on `c` flip the logical
bit of `c` by the `X` value of `q`. The four faults of rate `p` occur together with
probability `p ^ 4`, and no fault otherwise.

## The circuit `C` and the rates of (14.42)

`C`: `b`, `d` in `(|00⟩ + |11⟩)/√2`, `c` in `|0⟩`, `a` in `|+⟩`; waits `u` on `b` and `w` on
`c`; then `v = CNOT (a → b)`; `a`, `b` read out in the `X` basis, `c`, `d` in the `Z` basis.
Every single fault is benign (`HilbertMB.steane_isFT`), so the rate of (14.42) at `u` is at most
`3 p ^ 2 + p ^ 3` (its faulty locations are `r₁`, `r₂`, `l₃`). Every pair of `r₁, r₂, l₃, m` is
benign for `v`: three of them lie in `e_b` with `a` clean, the others leave a residual error of
`X` type on `b` and of `Z` type on `a`, or none on `b`, or both on the qubit `6`; so the rate at
`v` is at most `4 p ^ 3 + p ^ 4`. The rate at `w` may be as large as `1`; every other location
has at most one fault of nonzero rate in its extended rectangle: rate `0`.

## The decoded model and the theorem

In the `X` basis of `b` and `a` (written `b`, `a` below) the gate of `v` is `a ← a + b`, `a`
starts in `0`, and the state of `b`, `d` has amplitude `(-1) ^ (b d) / 2` (`initX`). The run
reads out, with probability `p ^ 4`, `c = d` and `a = b + 1` (`ftStateX`), and otherwise
`c = 0`, `a = b`, with `b`, `d` uniform and independent (`ftDistX`).

* `Usual146.IsRunX.sum_readout_d`: if `u` is not faulty, `c` and `d` are independent;
* `Usual146.IsRunX.readout_eq_zero`: if `v` is not faulty, `a = b`;
* `Usual146.not_reduced_noise`: no adversarial stochastic noise on `C` with the rates of (14.42)
  has the outcome distribution `ftDistX p`, for `0 < p` with `(3 + p) (4 + p) p < 1 / 4`;
* `Usual146.readout_ftStateX`: the decoded faulty run has the outcomes above.

The facts on the gadgets are stated here and in the design note; the realization of the four
faults on the compiled circuit of the Steane kit is not derived here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Definition 14.7, Lemma 14.5, Theorem 14.6, eq. (14.42).
-/

open Finset Matrix
open scoped ComplexOrder

namespace Usual146

open Printed146

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The sign `(-1) ^ (b d)`. -/
def sgn (b d : Fin 2) : ℂ := if b = 1 ∧ d = 1 then -1 else 1

/-- The square of a sign is `1`. -/
theorem sgn_mul_self (b d : Fin 2) : sgn b d * sgn b d = 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- A sign is real. -/
theorem star_sgn (b d : Fin 2) : star (sgn b d) = sgn b d := by
  unfold sgn
  split_ifs <;> simp

/-- A sign is real: its complex conjugate is itself. -/
theorem conj_sgn (b d : Fin 2) : starRingEnd ℂ (sgn b d) = sgn b d := by
  unfold sgn
  split_ifs <;> simp

/-- Adding `1` to both second arguments keeps the product of two signs with the same first
argument. -/
theorem sgn_add_one_mul (b d d' : Fin 2) :
    sgn b (d + 1) * sgn b (d' + 1) = sgn b d * sgn b d' := by
  fin_cases b <;> fin_cases d <;> fin_cases d' <;> simp [sgn]

/-- **The initial state in the readout bases**: on `b` and `d` the amplitude `sgn b d / 2`, the
state `|0⟩` on `c` and on `a`, the state `ε` of the environment. -/
noncomputable def initX (ε : Matrix R R ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => if (x.2.1 = 0 ∧ x.2.2.2.1 = 0) ∧ (y.2.1 = 0 ∧ y.2.2.2.1 = 0) then
    (1 / 4 : ℂ) * (sgn x.1 x.2.2.1 * sgn y.1 y.2.2.1) * ε x.2.2.2.2 y.2.2.2.2 else 0

/-- The map `|e⟩ ↦ ∑_{b, d} sgn b d |b, 0, d, 0, e⟩` from the environment to the register; the
initial state is a quarter of its conjugation of `ε`. -/
def initMapX : Matrix (Reg R) R ℂ :=
  fun x e => if x.2.1 = 0 ∧ x.2.2.2.1 = 0 then sgn x.1 x.2.2.1 * (1 : Matrix R R ℂ) x.2.2.2.2 e
    else 0

/-- The initial state is a quarter of the conjugation of the state of the environment by
`initMapX`. -/
theorem initX_eq (ε : Matrix R R ℂ) : initX ε = (1 / 4 : ℂ) • (initMapX * ε * initMapXᴴ) := by
  ext x y
  by_cases hx : x.2.1 = 0 ∧ x.2.2.2.1 = 0 <;> by_cases hy : y.2.1 = 0 ∧ y.2.2.2.1 = 0 <;>
    simp [initX, initMapX, Matrix.mul_apply, hx, hy, Matrix.one_apply, conj_sgn,
      apply_ite (starRingEnd ℂ)]
  ring

omit [Fintype R] [DecidableEq R] in
/-- The initial state is positive semidefinite when the state of the environment is. -/
theorem posSemidef_initX [Finite R] {ε : Matrix R R ℂ} (hε : ε.PosSemidef) :
    (initX ε).PosSemidef := by
  classical
  have := Fintype.ofFinite R
  rw [initX_eq]
  exact (hε.mul_mul_conjTranspose_same _).smul (by rw [Complex.nonneg_iff]; norm_num)

omit [DecidableEq R] in
/-- The initial state has the trace of the state of the environment. -/
theorem trace_initX (ε : Matrix R R ℂ) : (initX ε).trace = ε.trace := by
  simp only [Matrix.trace, initX, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [sgn_mul_self, ← Finset.mul_sum]
  ring

omit [DecidableEq R] in
/-- After an operation on `b`, `c` and the environment the state is supported on `a = 0`. -/
theorem evolve_onBCE_initX_apply {ι : Type} [Fintype ι]
    (S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) (ε : Matrix R R ℂ)
    {x : Reg R} (hx : x.2.2.2.1 ≠ 0) (y : Reg R) :
    evolve (fun i => onBCE (S i)) (initX ε) x y = 0 := by
  simp only [evolve, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases h : x.2.2.2.1 = p.2.2.2.1
  · simp [initX, ← h, hx]
  · simp [onBCE, h]

/-! ### Realizations of `C` -/

/-- **The realizations of `C` in the sense of Definition 14.1** whose faulty locations are among
`u` (if `uf`), `w` and `v` (if `vf`), in the readout bases: as `Printed146.IsRun`, from the
initial state `initX`. -/
def IsRunX (uf vf : Bool) (ρ : Matrix (Reg R) (Reg R) ℂ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
    (S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ)
    (V : κ → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) (ε : Matrix R R ℂ),
    ε.PosSemidef ∧ ε.trace = 1 ∧ IsTP S ∧ IsTP V ∧
      (uf = false → ∃ W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ, ∀ i, S i = offB (W i)) ∧
      (vf = false → ∀ k, V k = cnot) ∧
      ρ = evolve (fun k => onBAE (V k)) (evolve (fun i => onBCE (S i)) (initX ε))

/-- **The outcome distribution of the run of `FT(C)`**, in the readout bases: `b`, `d` uniform
and independent; with probability `1 - p ^ 4` also `c = 0` and `a = b`, with probability `p ^ 4`
also `c = d` and `a = b + 1`. -/
noncomputable def ftDistX (p : ℝ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : ℝ :=
  (1 - p ^ 4) * (if o.2.1 = 0 ∧ o.2.2.2 = o.1 then 1 / 4 else 0) +
    p ^ 4 * (if o.2.1 = o.2.2.1 ∧ o.2.2.2 = o.1 + 1 then 1 / 4 else 0)

/-! ### Independence of `c` and `d` when `u` is not faulty -/

/-- The relabelling of the basis adding `1` to `d`. -/
def flipD : Reg R ≃ Reg R where
  toFun x := (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2)
  invFun x := (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2)
  left_inv x := by simp [add_assoc]
  right_inv x := by simp [add_assoc]

omit [Fintype R] [DecidableEq R] in
/-- Flipping `d` in both arguments keeps the entries of the initial state between basis states
with the same value of `b`. -/
theorem initX_flipD (ε : Matrix R R ℂ) {p q : Reg R} (h : p.1 = q.1) :
    initX ε (flipD p) (flipD q) = initX ε p q := by
  by_cases hx : p.2.1 = 0 ∧ p.2.2.2.1 = 0 <;> by_cases hy : q.2.1 = 0 ∧ q.2.2.2.1 = 0 <;>
    simp [initX, flipD, hx, hy, h, sgn_add_one_mul]

omit [Fintype R] [DecidableEq R] in
/-- An operator on `c` and the environment does not see `d`. -/
theorem onBCE_offB_flipD (W : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (x y : Reg R) :
    onBCE (offB W) (flipD x) (flipD y) = onBCE (offB W) x y := by
  by_cases h1 : x.2.2.1 = y.2.2.1 <;> by_cases h2 : x.2.2.2.1 = y.2.2.2.1 <;>
    by_cases h3 : x.1 = y.1 <;> simp [onBCE, offB, flipD, h1, h2, h3]

omit [Fintype R] [DecidableEq R] in
/-- An operator on `c` and the environment does not change `b`. -/
theorem onBCE_offB_eq_zero (W : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) {x y : Reg R}
    (h : x.1 ≠ y.1) : onBCE (offB W) x y = 0 := by
  simp [onBCE, offB, h]

omit [DecidableEq R] in
/-- **After an operation on `c` and the environment, the diagonal of the state does not see
`d`.** The signs of the initial state cancel on the diagonal, since the operation keeps `b`. -/
theorem evolve_offB_initX_flipD {ι : Type} [Fintype ι]
    (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (ε : Matrix R R ℂ) (x : Reg R) :
    evolve (fun i => onBCE (offB (W i))) (initX ε) (flipD x) (flipD x) =
      evolve (fun i => onBCE (offB (W i))) (initX ε) x x := by
  have hsum : ∀ F : Reg R → Reg R → ℂ,
      ∑ q, ∑ p, F p q = ∑ q, ∑ p, F (flipD p) (flipD q) := by
    intro F
    rw [← Equiv.sum_comp flipD (fun q => ∑ p, F p q)]
    exact sum_congr rfl fun q _ => (Equiv.sum_comp flipD (fun p => F p (flipD q))).symm
  simp only [evolve, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine sum_congr rfl fun i _ => (hsum _).trans (sum_congr rfl fun q _ =>
    sum_congr rfl fun p _ => ?_)
  rw [onBCE_offB_flipD, onBCE_offB_flipD]
  by_cases hp : x.1 = p.1
  · by_cases hq : x.1 = q.1
    · rw [initX_flipD ε (hp.symm.trans hq)]
    · simp [onBCE_offB_eq_zero _ hq]
  · simp [onBCE_offB_eq_zero _ hp]

/-- **If `u` is not faulty, `c` and `d` are independent**: the total weights of the outcomes
with a given `c` and `d = 0`, and with the same `c` and `d = 1`, agree. -/
theorem IsRunX.sum_readout_d {vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRunX false vf ρ)
    (c : Fin 2) :
    ∑ b, ∑ a, readout ρ (b, c, 0, a) = ∑ b, ∑ a, readout ρ (b, c, 1, a) := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, -, -, hV, hS, -, rfl⟩ := h
  obtain ⟨W, hW⟩ := hS rfl
  have h1 : ∀ d, ∑ b, ∑ a, readout (evolve (fun k => onBAE (V k))
        (evolve (fun i => onBCE (S i)) (initX ε))) (b, c, d, a) =
      ∑ b, ∑ a, readout (evolve (fun i => onBCE (S i)) (initX ε)) (b, c, d, a) := fun d => by
    rw [sum_readout_eq_trace_projCD, sum_readout_eq_trace_projCD,
      hV.onBAE.trace_mul_evolve fun k => commute_projCD_onBAE c d (V k)]
  rw [h1, h1]
  simp only [hW]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
  have h2 := evolve_offB_initX_flipD W ε (b, c, 0, a, e)
  simp only [flipD, Equiv.coe_fn_mk, zero_add] at h2
  rw [h2]

/-! ### The readout when `v` is not faulty -/

/-- **If `v` is not faulty, the readout has `a = b`.** -/
theorem IsRunX.readout_eq_zero {uf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ}
    (h : IsRunX uf false ρ) {b a : Fin 2} (hab : a ≠ b) (c d : Fin 2) :
    readout ρ (b, c, d, a) = 0 := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, -, -, -, -, hV, rfl⟩ := h
  have hσ : ∀ p q : Reg R, p.2.2.2.1 ≠ 0 →
      evolve (fun i => onBCE (S i)) (initX ε) p q = 0 :=
    fun p q hp => evolve_onBCE_initX_apply S ε hp q
  refine sum_eq_zero fun e _ => ?_
  generalize evolve (fun i => onBCE (S i)) (initX ε) = σ₁ at hσ
  suffices H : evolve (fun k => onBAE (V k)) σ₁ (b, c, d, a, e) (b, c, d, a, e) = 0 by
    rw [H, Complex.zero_re]
  simp only [evolve, Matrix.sum_apply, Matrix.mul_apply, hV rfl]
  refine sum_eq_zero fun k _ => sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases hp : p.2.2.2.1 = 0
  · simp only [onBAE, cnot, hp, zero_add, Prod.ext_iff]
    split_ifs with h1 h2
    · exact absurd (h2.2.1.trans h2.1.symm) hab
    · rw [zero_mul]
    · rw [zero_mul]
  · rw [hσ p q hp, mul_zero]

/-! ### Outcome weights -/

/-- The outcome weights of a realization are nonnegative. -/
theorem IsRunX.readout_nonneg {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRunX uf vf ρ)
    (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : 0 ≤ readout ρ o := by
  obtain ⟨ι, κ, _, _, S, V, ε, hε, -, -, -, -, -, rfl⟩ := h
  have hρ := posSemidef_evolve (posSemidef_evolve (posSemidef_initX hε) fun i => onBCE (S i))
    fun k => onBAE (V k)
  exact sum_nonneg fun e _ => (Complex.nonneg_iff.1 hρ.diag_nonneg).1

/-- The outcome weights of a realization sum to `1`. -/
theorem IsRunX.sum_readout {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRunX uf vf ρ) :
    ∑ o, readout ρ o = 1 := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, hε1, hS, hV, -, -, rfl⟩ := h
  rw [sum_readout_eq, hV.onBAE.trace_evolve, hS.onBCE.trace_evolve, trace_initX, hε1,
    Complex.one_re]

/-- An outcome weight of a realization is at most `1`. -/
theorem IsRunX.readout_le_one {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ}
    (h : IsRunX uf vf ρ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : readout ρ o ≤ 1 := by
  rw [← h.sum_readout]
  exact single_le_sum (fun i _ => h.readout_nonneg i) (mem_univ o)

/-! ### The theorem -/

/-- **Theorem 14.6 as printed fails for the Steane kit with one environment shared by every
location** (Gottesman, Definition 14.1, Theorem 14.6, eq. (14.42)). No adversarial stochastic
noise on `C` with the rates of (14.42) for the run of the module docstring has its outcome
distribution `ftDistX p`: for weights `q` of the fault paths of `C` (whether `u`, whether `v` is
faulty; `w` has rate at most `1`, every other location rate `0`), with both `u` and `v` faulty
with probability at most `(3 p ^ 2 + p ^ 3) (4 p ^ 3 + p ^ 4)`, and any realizations `ρ` with
these faulty locations, each with its own environment, the mixture is not `ftDistX p`. -/
theorem not_reduced_noise {R : Bool × Bool → Type} [∀ Ψ, Fintype (R Ψ)]
    [∀ Ψ, DecidableEq (R Ψ)] {p : ℝ} (hp0 : 0 < p) (hp : (3 + p) * (4 + p) * p < 1 / 4)
    (q : Bool × Bool → ℝ) (hq : ∀ Ψ, 0 ≤ q Ψ)
    (hq2 : q (true, true) ≤ (3 * p ^ 2 + p ^ 3) * (4 * p ^ 3 + p ^ 4))
    (ρ : ∀ Ψ, Matrix (Reg (R Ψ)) (Reg (R Ψ)) ℂ) (hρ : ∀ Ψ, IsRunX Ψ.1 Ψ.2 (ρ Ψ)) :
    (fun o => ∑ Ψ, q Ψ * readout (ρ Ψ) o) ≠ ftDistX p := by
  intro h
  have hnn : ∀ Ψ o, 0 ≤ q Ψ * readout (ρ Ψ) o := fun Ψ o =>
    mul_nonneg (hq Ψ) ((hρ Ψ).readout_nonneg o)
  have key : ∀ vf b a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 1, a) = 0 := by
    intro vf b a
    have h0 : ∀ b a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 0, a) = 0 := by
      intro b a
      have h1 := congrFun h (b, 1, 0, a)
      have h2 : ftDistX p (b, 1, 0, a) = 0 := by simp [ftDistX]
      rw [h2] at h1
      exact (sum_eq_zero_iff_of_nonneg fun Ψ _ => hnn Ψ _).1 h1 _ (mem_univ _)
    have hs : ∑ b, ∑ a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 1, a) = 0 := by
      simp_rw [← mul_sum]
      rw [← (hρ (false, vf)).sum_readout_d 1]
      simp_rw [mul_sum]
      exact sum_eq_zero fun b _ => sum_eq_zero fun a _ => h0 b a
    have hs' := (sum_eq_zero_iff_of_nonneg fun b _ => sum_nonneg fun a _ => hnn _ _).1 hs b
      (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg fun a _ => hnn _ _).1 hs' a (mem_univ _)
  have h1 := congrFun h (1, 1, 1, 0)
  have h2 : ftDistX p (1, 1, 1, 0) = p ^ 4 / 4 := by
    simp [ftDistX]
    ring
  have h3 : readout (ρ (true, false)) (1, 1, 1, 0) = 0 :=
    (hρ (true, false)).readout_eq_zero (by decide) 1 1
  have h4 := (hρ (true, true)).readout_le_one (1, 1, 1, 0)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, key, h3, h2] at h1
  have h5 : q (true, true) * readout (ρ (true, true)) (1, 1, 1, 0) ≤ q (true, true) :=
    mul_le_of_le_one_right (hq _) h4
  have h6 : (3 * p ^ 2 + p ^ 3) * (4 * p ^ 3 + p ^ 4) = p ^ 4 * ((3 + p) * (4 + p) * p) := by
    ring
  have h7 : p ^ 4 * ((3 + p) * (4 + p) * p) < p ^ 4 * (1 / 4) :=
    mul_lt_mul_of_pos_left hp (by positivity)
  linarith

/-! ### The decoded runs of `FT(C)` -/

/-- The state `|+⟩` of the environment qubit `q`. -/
noncomputable def envPlus : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1 / 2

/-- The faults `r₁`, `r₂`, `l₃` in the error correction of `b`, decoded: the logical `Z` of `b`
if `q = 1`, which in the readout basis of `b` adds the value of `q` to that of `b`. -/
def leakX (x : Reg (Fin 2)) : Reg (Fin 2) :=
  (x.1 + x.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)

/-- The state after the Hadamard gate on the environment qubit `q`. -/
noncomputable def hadE (σ : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ) :
    Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  fun x y => (1 / 2 : ℂ) * ∑ e, ∑ e', sgn x.2.2.2.2 e * sgn e' y.2.2.2.2 *
    σ (x.1, x.2.1, x.2.2.1, x.2.2.2.1, e) (y.1, y.2.1, y.2.2.1, y.2.2.2.1, e')

/-- **The decoded state of the faulty run of `FT(C)`**, in the order of time: the leak in the
error correction of `b`; at `w` the Hadamard gate on `q` and the flip of the logical bit of `c`
by `q`; the gate of `v`; the phase flip of `a` (a flip of its value in its readout basis). -/
noncomputable def ftStateX : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  relabel flipA (relabel gate (relabel trigger (hadE (relabel leakX (initX envPlus)))))

/-- The state of the fault-free run. -/
noncomputable def idealStateX : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  relabel gate (initX env0)

/-- **The faulty run of `FT(C)` reads out `c = d` and `a = b + 1`**, with `b` and `d` uniform and
independent. -/
theorem readout_ftStateX (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    readout ftStateX o = if o.2.1 = o.2.2.1 ∧ o.2.2.2 = o.1 + 1 then 1 / 4 else 0 := by
  obtain ⟨b, c, d, a⟩ := o
  simp only [readout, ftStateX, relabel, hadE, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases a <;>
    norm_num [initX, envPlus, flipA, gate, trigger, leakX, sgn]

/-- The fault-free run reads out `c = 0` and `a = b`, with `b` and `d` uniform and
independent. -/
theorem readout_idealStateX (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    readout idealStateX o = if o.2.1 = 0 ∧ o.2.2.2 = o.1 then 1 / 4 else 0 := by
  obtain ⟨b, c, d, a⟩ := o
  simp only [readout, idealStateX, relabel, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases a <;>
    norm_num [initX, env0, gate, sgn]

/-- The outcome distribution of the noise on `FT(C)`: the faulty run with probability `p ^ 4`,
the fault-free run otherwise. -/
theorem ftDistX_eq (p : ℝ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    ftDistX p o = (1 - p ^ 4) * readout idealStateX o + p ^ 4 * readout ftStateX o := by
  rw [readout_idealStateX, readout_ftStateX, ftDistX]

end Usual146
