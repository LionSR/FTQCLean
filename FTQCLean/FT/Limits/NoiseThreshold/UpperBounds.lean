/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.Noise.FreshAncillas.FreshAncilla
import QICLean.Analysis.TraceNorm.TraceNormContractivity
import Mathlib.Algebra.Order.Chebyshev
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Algebra.PartialTrace

/-!
# Upper bounds on fault tolerance

Gottesman's Section 16.4 ("Upper bounds on fault tolerance", only titled in the 2026 draft)
collects the results showing that fault tolerance is impossible for some noise models or above
some noise rates. Three of them are formalized here, on the register of qubits `ι` used in
`FTQCLean.FT.Noise.FreshAncillas.FreshAncilla` (operators on `ℂ^(ι → ZMod 2)`, depolarizing noise
`ρ ↦ (1 - q) ρ + q (I / 2 ⊗ Tr_i ρ)` on each qubit, `q = 4 p / 3` for the channel of eq. (1.20)).

**No fresh qubits (Aharonov, Ben-Or, Impagliazzo and Nisan).** Theorem 15.4 of the library
(`FreshAncilla.hsNormSq_evolve_le`) contracts the Hilbert-Schmidt distance to the maximally mixed
state by `(1 - q) ^ t`. With the purity bound `Tr ρ² ≤ 1` (`hsNormSq_le_one`) and Cauchy-Schwarz,
the output distribution of a computational-basis measurement of all `n` qubits is within `ℓ¹`
distance `2 ^ (n / 2) (1 - q) ^ t` of uniform, for every circuit of unitaries
(`sum_norm_diag_evolve_sub_le`), hence `ε`-close to uniform after
`t ≥ (n log 2 / 2 + log (1 / ε)) / q` steps (`sum_norm_diag_evolve_sub_le_of_le`). This is the
Hilbert-Schmidt (Rényi-2) form of the ABIN theorem; it gives linear depth for the full output.
For circuits of local gates above Razborov's bound below, every set of output qubits is close to
uniform already after logarithmic depth (`abs_prob_sub_uniform_le`).

**Razborov's upper bound on the threshold.** A *test* on a set `S` of qubits is an effect
`0 ≤ M ≤ 1` acting as the identity on the other qubits (`IsLocal S M`, characterized as being
fixed by the twirl of every qubit outside `S`; `IsLocal.apply_eq` gives the matrix form, and
operators on disjoint sets commute, `IsLocal.commute_of_disjoint`). In the Heisenberg picture the
twirl is self-adjoint (`trace_mul_twirl`) and positive (`posSemidef_twirl`), so depolarizing a
qubit of `S` replaces the test by `(1 - q) M + q twirl_i M`, the second test acting on `S \ {i}`.
This gives the contraction lemma (`abs_re_trace_depolList_le`): if every test on `R` qubits sees
an operator with weight at most `a |R|`, then after depolarizing every qubit a test on `S` sees it
with weight at most `(1 - q) a |S|`. A layer of gates on blocks of at most `k` qubits maps a test
on `R` to a test on at most `k |R|` qubits (`hasLightCone_layer`). Together
(`abs_sub_le_card_mul_pow`): for any two inputs, the probabilities of any test on `S` after `t`
noisy layers differ by at most `|S| (k (1 - q)) ^ t`. For `q > 1 - 1 / k`
(`mul_one_sub_lt_one_iff`) the output forgets the input in logarithmic depth
(`abs_sub_le_of_log_le`): the threshold for `k`-qubit gates with depolarizing noise is at most
`1 - 1 / k`; for eq. (1.20) and two-qubit gates, `p > 3 / 8` suffices
(`abs_sub_le_card_mul_pow_depolarizing`, `two_mul_one_sub_lt_one`).

**Noisy two-qubit gates cannot entangle (Harrow and Nielsen).** In the Pauli expansion
`ρ = (1 / 4) ∑ c_{ab} σ_a ⊗ σ_b` (`pauli_expansion`) the coefficients of a state are real and in
`[-1, 1]` (`coeff_im_eq_zero`, `abs_coeff_re_le_one`), an operator with `c_{00} = 1` and
`∑_{ab ≠ 00} |c_{ab}| ≤ 1` is separable (`isSeparable_of_sum_abs_le_one`), and depolarizing both
qubits with strength `q` multiplies `c_{ab}` by `(1 - q) ^ (number of non-identity factors)`
(`coeff_depol2`). Hence when `6 (1 - q) + 9 (1 - q) ^ 2 ≤ 1`, in particular for `q ≥ 7 / 8`, the
output of every noisy two-qubit gate is separable on every input (`isSeparable_depol2`,
`isSeparable_depol2_gate`).

Sources: D. Aharonov, M. Ben-Or, R. Impagliazzo and N. Nisan, *Limitations of noisy reversible
computation*, arXiv:quant-ph/9611028 (1996); A. A. Razborov, *An upper bound on the threshold
quantum decoherence rate*, Quantum Inf. Comput. 4 (2004) 222-228, arXiv:quant-ph/0310136;
J. Kempe, O. Regev, F. Unger and R. de Wolf, *Upper bounds on the noise threshold for
fault-tolerant quantum computing*, ICALP 2008, arXiv:0802.1464; A. W. Harrow and M. A. Nielsen,
*Robustness of quantum gates in the presence of noise*, Phys. Rev. A 68, 012308 (2003);
K. Zyczkowski, P. Horodecki, A. Sanpera and M. Lewenstein, Phys. Rev. A 58, 883 (1998);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 16.4
(titled only) and Theorem 15.4.

## Main definitions

* `UpperBounds.IsLocal`, `UpperBounds.IsEffect`: tests on a set of qubits.
* `UpperBounds.HasLightCone`, `UpperBounds.blockSet`, `UpperBounds.blockClosure`: light cones of
  layers of gates.
* `UpperBounds.TwoQubit.pauli2`, `UpperBounds.TwoQubit.coeff`, `UpperBounds.TwoQubit.IsSeparable`,
  `UpperBounds.TwoQubit.depol2`.

## Main statements

* `UpperBounds.trace_mul_twirl`, `UpperBounds.trace_mul_depolList`: the Heisenberg picture.
* `UpperBounds.IsLocal.commute_of_disjoint`, `UpperBounds.hasLightCone_layer`.
* `UpperBounds.abs_re_trace_depolList_le`: the contraction lemma.
* `UpperBounds.abs_sub_le_card_mul_pow`, `UpperBounds.abs_prob_sub_le`,
  `UpperBounds.abs_sub_le_of_log_le`, `UpperBounds.abs_sub_le_card_mul_pow_depolarizing`:
  Razborov's theorem.
* `UpperBounds.hsNormSq_le_one`, `UpperBounds.sum_norm_diag_evolve_sub_le`,
  `UpperBounds.sum_norm_diag_evolve_sub_le_of_le`, `UpperBounds.abs_prob_sub_uniform_le`: no
  fresh qubits.
* `UpperBounds.TwoQubit.pauli_expansion`, `UpperBounds.TwoQubit.isSeparable_of_sum_abs_le_one`,
  `UpperBounds.TwoQubit.coeff_depol2`, `UpperBounds.TwoQubit.isSeparable_depol2_gate`.

The sharper results of Kempe, Regev, Unger and de Wolf (the `35.7%` bound for two-qubit gates,
`KRUW.noisyGate_threshold`, and the `29.3%` bound for `CNOT` circuits, `KRUW.cnot_threshold`) and
of Harrow and Nielsen (their constant and the classical simulation of
circuits of separable gates, `FTQCLean.FT.Limits.NoiseThreshold.HarrowNielsen`) are in separate
files.

## Not formalized

The entropy form of the ABIN theorem (the entropy deficit `n - S(ρ_t)` contracts by `1 - q` per
step, which gives logarithmic depth for arbitrary global circuits; it needs strong
subadditivity), the bounds of Kempe, Regev, Unger and de Wolf for circuits with classical
control, the identification of the trace distance of the reduced
states with the supremum over local tests (the statements are in terms of tests), and Razborov's
theorem for gates that are arbitrary quantum operations rather than unitaries (his Theorem 2.4
allows operations of fan-in at most `k`, including the preparation of fresh qubits).
-/

open Matrix Finset FreshAncilla
open scoped ComplexOrder MatrixOrder

namespace UpperBounds

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The twirl as a map on observables -/

section TwirlDual

/-- The trace pairing `Tr (A * twirl i B)` in coordinates: a sum over pairs of basis states
agreeing at `i` of the averages of `A` and `B`. -/
theorem trace_mul_twirl_eq_sum (i : ι) (A B : QubitOp ι) :
    (A * twirl i B).trace =
      ∑ x, ∑ y, if x i = y i then avg i A x y * avg i B y x else 0 := by
  have h1 : (A * twirl i B).trace =
      ∑ x, ∑ y, if x i = y i then A x y * avg i B y x else 0 := by
    simp only [trace, diag_apply, Matrix.mul_apply, twirl_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : x i = y i
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 := sum_diag_update i fun x y => A x y * avg i B y x
  have h3 : ∀ x y, (if x i = y i then
      ∑ c, A (Function.update x i c) (Function.update y i c) *
        avg i B (Function.update y i c) (Function.update x i c) else 0) =
      2 * (if x i = y i then avg i A x y * avg i B y x else 0) := by
    intro x y
    split_ifs
    · simp only [avg_update]
      rw [← sum_mul]
      simp only [avg]
      ring
    · simp
  simp only [h3, ← mul_sum] at h2
  rw [h1]
  exact (mul_left_cancel₀ two_ne_zero h2).symm

/-- **The twirl is self-adjoint** for the trace pairing: `Tr (A twirl_i(B)) = Tr (twirl_i(A) B)`.
In the Heisenberg picture, replacing qubit `i` by the maximally mixed state acts on an
observable by the same twirl. -/
theorem trace_mul_twirl (i : ι) (A B : QubitOp ι) :
    (A * twirl i B).trace = (twirl i A * B).trace := by
  rw [trace_mul_twirl_eq_sum, trace_mul_comm, trace_mul_twirl_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x i = y i
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fintype ι] in
/-- The twirl is the depolarizing map of strength `q = 1`. -/
theorem twirl_eq_depolSite_one (i : ι) (X : QubitOp ι) : twirl i X = depolSite 1 i X := by
  simp [depolSite_apply]

omit [Fintype ι] in
/-- The twirl of a positive semidefinite matrix is positive semidefinite: it is the depolarizing
channel of eq. (1.20) with `p = 3 / 4`. -/
theorem posSemidef_twirl [Finite ι] (i : ι) {M : QubitOp ι} (hM : M.PosSemidef) :
    (twirl i M).PosSemidef := by
  have := Fintype.ofFinite ι
  have h := map_siteKraus_depolarizingChannel (p := 3 / 4) (by norm_num) (by norm_num) i M
  rw [show (4 : ℝ) * (3 / 4) / 3 = 1 by norm_num] at h
  rw [twirl_eq_depolSite_one, ← h]
  exact KrausFamily.map_posSemidef _ hM

/-- The depolarizing map is self-adjoint for the trace pairing. -/
theorem trace_mul_depolSite (q : ℝ) (i : ι) (A B : QubitOp ι) :
    (A * depolSite q i B).trace = (depolSite q i A * B).trace := by
  simp only [depolSite_apply, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, trace_mul_twirl]

omit [Fintype ι] in
/-- Depolarizing one qubit commutes with depolarizing a list of qubits. -/
theorem depolSite_depolList (q : ℝ) (i : ι) (l : List ι) (X : QubitOp ι) :
    depolSite q i (depolList q l X) = depolList q l (depolSite q i X) := by
  rw [depolSite_apply, depolSite_apply, map_add, map_smul, map_smul, twirl_depolList]

/-- Depolarizing a list of qubits is self-adjoint for the trace pairing. -/
theorem trace_mul_depolList (q : ℝ) :
    ∀ (l : List ι) (A B : QubitOp ι), (A * depolList q l B).trace = (depolList q l A * B).trace
  | [], _, _ => rfl
  | i :: l, A, B => by
    simp only [depolList, LinearMap.comp_apply]
    rw [trace_mul_depolList q l, trace_mul_depolSite, depolSite_depolList]

end TwirlDual

/-! ## Observables acting on a set of qubits -/

section Locality

/-- An operator *acts on the qubits `S`* (is `S`-local) when it acts as the identity on every
other qubit: the twirl of every qubit outside `S` fixes it. Equivalently it has the form
`A ⊗ I` with `A` an operator on the qubits of `S`. -/
def IsLocal (S : Finset ι) (M : QubitOp ι) : Prop := ∀ i, i ∉ S → twirl i M = M

omit [Fintype ι] in
theorem IsLocal.mono {S T : Finset ι} {M : QubitOp ι} (h : IsLocal S M) (hST : S ⊆ T) :
    IsLocal T M :=
  fun i hi => h i fun hS => hi (hST hS)

theorem isLocal_one (S : Finset ι) : IsLocal S (1 : QubitOp ι) := fun i _ => twirl_one i

omit [Fintype ι] in
/-- Twirling the qubit `i` of an `S`-local operator gives an operator acting on `S \ {i}`. -/
theorem IsLocal.twirl_erase {S : Finset ι} {M : QubitOp ι} (h : IsLocal S M) (i : ι) :
    IsLocal (S.erase i) (twirl i M) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; exact twirl_twirl j M
  · have hjS : j ∉ S := fun hS => hj (mem_erase.2 ⟨hji, hS⟩)
    rw [twirl_comm, h j hjS]

/-- An operator acting on no qubit is a multiple of the identity. -/
theorem IsLocal.eq_smul_one_of_empty {M : QubitOp ι} (h : IsLocal ∅ M) : M = M 0 0 • 1 :=
  eq_smul_one_of_forall_twirl_eq fun i => h i (notMem_empty i)

omit [Fintype ι] in
/-- The operators fixed by the twirl of qubit `i` are those of the form `A ⊗ I_i`. -/
theorem twirl_eq_self_iff (i : ι) (A : QubitOp ι) :
    twirl i A = A ↔ ∀ x y, A x y =
      if x i = y i then A (Function.update x i 0) (Function.update y i 0) else 0 := by
  constructor
  · intro h x y
    have e : A (Function.update x i 0) (Function.update y i 0) = avg i A x y := by
      rw [← avg_update i A x y 0]
      conv_lhs => rw [← h]
      rw [twirl_apply]
      simp
    conv_lhs => rw [← h]
    rw [twirl_apply, e]
  · intro h
    ext x y
    rw [twirl_apply]
    split_ifs with hxy
    · simp only [avg]
      have : ∀ c : ZMod 2, A (Function.update x i c) (Function.update y i c) =
          A (Function.update x i 0) (Function.update y i 0) := by
        intro c
        rw [h]
        simp
      simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      rw [h x y, ite_eq_left hxy]
      push_cast
      ring
    · rw [h x y, ite_eq_right hxy]

omit [Fintype ι] in
theorem update_flipAt (i : ι) (z : ι → ZMod 2) (c : ZMod 2) :
    Function.update (flipAt i z) i c = Function.update z i c := by
  simp [flipAt]

/-- A sum over the basis states with a prescribed value of bit `i` of a function that does not
depend on bit `i` does not depend on the prescribed value. -/
theorem sum_ite_update_eq (i : ι) (G : (ι → ZMod 2) → ℂ) (c d : ZMod 2) :
    (∑ z, if z i = c then G (Function.update z i 0) else 0) =
      ∑ z, if z i = d then G (Function.update z i 0) else 0 := by
  have hstep : ∀ c : ZMod 2, (∑ z, if z i = c then G (Function.update z i 0) else 0) =
      ∑ z, if z i = c + 1 then G (Function.update z i 0) else 0 := by
    intro c
    rw [← sum_flipAt i]
    refine sum_congr rfl fun z _ => ?_
    have hz : (flipAt i z) i = z i + 1 := by simp [flipAt]
    have hiff : (z i + 1 = c) ↔ z i = c + 1 := by
      rcases F2.eq_zero_or_eq_one (z i) with h | h <;>
        rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rw [h] <;> decide
    rw [update_flipAt, hz]
    exact if_congr hiff rfl rfl
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rcases F2.eq_zero_or_eq_one d with rfl | rfl
  · rfl
  · exact hstep 0
  · rw [hstep 1]; rfl
  · rfl

/-- The product of two operators acting trivially on qubit `i` acts trivially on qubit `i`. -/
theorem twirl_mul_of_eq {i : ι} {A B : QubitOp ι} (hA : twirl i A = A) (hB : twirl i B = B) :
    twirl i (A * B) = A * B := by
  rw [twirl_eq_self_iff] at hA hB ⊢
  have hprod : ∀ x y, (A * B) x y = ∑ z, if x i = z i then (if z i = y i then
      A (Function.update x i 0) (Function.update z i 0) *
        B (Function.update z i 0) (Function.update y i 0) else 0) else 0 := by
    intro x y
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [hA x z, hB z y]
    split_ifs <;> simp
  intro x y
  rw [hprod, hprod]
  simp only [Function.update_self, Function.update_idem]
  split_ifs with hxy
  · have e1 : ∀ c : ZMod 2, (∑ z, if c = z i then (if z i = c then
        A (Function.update x i 0) (Function.update z i 0) *
          B (Function.update z i 0) (Function.update y i 0) else 0) else 0) =
        ∑ z, if z i = c then A (Function.update x i 0) (Function.update z i 0) *
          B (Function.update z i 0) (Function.update y i 0) else 0 := by
      intro c
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z i = c
      · simp [h]
      · simp [h, Ne.symm h]
    have e2 := e1 (x i)
    rw [show (fun z : ι → ZMod 2 => if x i = z i then (if z i = y i then
        A (Function.update x i 0) (Function.update z i 0) *
          B (Function.update z i 0) (Function.update y i 0) else 0) else 0) =
        fun z => if x i = z i then (if z i = x i then
        A (Function.update x i 0) (Function.update z i 0) *
          B (Function.update z i 0) (Function.update y i 0) else 0) else 0 by
      rw [hxy]] at ⊢
    rw [e2, e1 0, sum_ite_update_eq i (fun w => A (Function.update x i 0) w *
      B w (Function.update y i 0)) (x i) 0]
  · refine sum_eq_zero fun z _ => ?_
    by_cases h1 : x i = z i
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hxy (h1.trans h2))]
    · rw [ite_eq_right h1]

omit [Fintype ι] in
/-- The adjoint of an operator acting trivially on qubit `i` acts trivially on qubit `i`. -/
theorem twirl_conjTranspose_of_eq {i : ι} {A : QubitOp ι} (hA : twirl i A = A) :
    twirl i Aᴴ = Aᴴ := by
  rw [twirl_eq_self_iff] at hA ⊢
  intro x y
  rw [conjTranspose_apply, hA y x, conjTranspose_apply]
  by_cases h : y i = x i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- Splitting a sum over the basis states according to the value of bit `i`. -/
theorem sum_sum_ite_eq {M : Type*} [AddCommMonoid M] (i : ι) (G : (ι → ZMod 2) → M) :
    ∑ b : ZMod 2, ∑ w, (if w i = b then G w else 0) = ∑ w, G w := by
  rw [sum_comm]
  simp

/-- Summing a function averaged over bit `i` over the basis states with a prescribed bit `i`. -/
theorem sum_ite_sum_update (i : ι) (a : ZMod 2) (F : (ι → ZMod 2) → ℂ) :
    ∑ w, (if w i = a then ∑ c, F (Function.update w i c) else 0) = ∑ z, F z := by
  set H : (ι → ZMod 2) → ℂ := fun v => ∑ c, F (Function.update v i c)
  have hH : ∀ w, ∑ c, F (Function.update w i c) = H (Function.update w i 0) := by
    intro w
    simp [H, Function.update_idem]
  have htot : ∑ w, H (Function.update w i 0) = 2 * ∑ z, F z := by
    rw [← sum_sum_update i F]
    exact sum_congr rfl fun w _ => (hH w).symm
  have hsplit : ∑ w, H (Function.update w i 0) =
      ∑ b : ZMod 2, ∑ w, if w i = b then H (Function.update w i 0) else 0 :=
    (sum_sum_ite_eq i fun w => H (Function.update w i 0)).symm
  rw [F2.sum_eq, sum_ite_update_eq i H 0 a, sum_ite_update_eq i H 1 a] at hsplit
  simp only [hH]
  linear_combination (hsplit.symm.trans htot) / 2

/-- **An operator acting trivially on qubit `i` passes through its twirl**, on the left. -/
theorem twirl_mul_left {i : ι} {A : QubitOp ι} (hA : twirl i A = A) (X : QubitOp ι) :
    twirl i (A * X) = A * twirl i X := by
  have hA' := (twirl_eq_self_iff i A).1 hA
  ext x y
  simp only [twirl_apply, avg, Matrix.mul_apply]
  by_cases hxy : x i = y i
  · rw [ite_eq_left hxy]
    set F : (ι → ZMod 2) → ℂ := fun z => A (Function.update x i 0) (Function.update z i 0) *
      X z (Function.update y i (z i))
    have hL : ∑ c, ∑ z, A (Function.update x i c) z * X z (Function.update y i c) =
        ∑ z, F z := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have : ∀ c, A (Function.update x i c) z * X z (Function.update y i c) =
          if c = z i then F z else 0 := by
        intro c
        rw [hA' (Function.update x i c) z, Function.update_self, Function.update_idem]
        by_cases hc : c = z i
        · rw [ite_eq_left hc, ite_eq_left hc, hc]
        · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
      simp only [this, sum_ite_eq', mem_univ, ite_true]
    have hR : ∑ w, A x w * (if w i = y i then
          (2 : ℂ)⁻¹ * ∑ c, X (Function.update w i c) (Function.update y i c) else 0) =
        (2 : ℂ)⁻¹ * ∑ w, if w i = x i then ∑ c, F (Function.update w i c) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [hA' x w]
      by_cases hw : w i = x i
      · rw [ite_eq_left hw.symm, ite_eq_left (hw.trans hxy), ite_eq_left hw, mul_sum, mul_sum,
          mul_sum]
        refine sum_congr rfl fun c _ => ?_
        simp only [F, Function.update_self, Function.update_idem]
        ring
      · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw, zero_mul, mul_zero]
    rw [hL, hR, sum_ite_sum_update]
  · rw [ite_eq_right hxy]
    symm
    refine sum_eq_zero fun w _ => ?_
    rw [hA' x w]
    by_cases hw : x i = w i
    · rw [ite_eq_right (fun h => hxy (hw.trans h)), mul_zero]
    · rw [ite_eq_right hw, zero_mul]

omit [Fintype ι] in
/-- The twirl commutes with taking adjoints. -/
theorem twirl_conjTranspose (i : ι) (X : QubitOp ι) : twirl i Xᴴ = (twirl i X)ᴴ := by
  ext x y
  simp only [twirl_apply, avg, conjTranspose_apply]
  by_cases h : x i = y i
  · rw [ite_eq_left h, ite_eq_left h.symm, star_mul', star_sum]
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- An operator acting trivially on qubit `i` passes through its twirl, on the right. -/
theorem twirl_mul_right {i : ι} {A : QubitOp ι} (hA : twirl i A = A) (X : QubitOp ι) :
    twirl i (X * A) = twirl i X * A := by
  calc twirl i (X * A) = (twirl i (Aᴴ * Xᴴ))ᴴ := by
        rw [← twirl_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_conjTranspose]
    _ = (Aᴴ * twirl i Xᴴ)ᴴ := by rw [twirl_mul_left (twirl_conjTranspose_of_eq hA)]
    _ = twirl i X * A := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, twirl_conjTranspose,
          conjTranspose_conjTranspose]

theorem IsLocal.mul {S : Finset ι} {A B : QubitOp ι} (hA : IsLocal S A) (hB : IsLocal S B) :
    IsLocal S (A * B) :=
  fun i hi => twirl_mul_of_eq (hA i hi) (hB i hi)

omit [Fintype ι] in
theorem IsLocal.conjTranspose {S : Finset ι} {A : QubitOp ι} (hA : IsLocal S A) :
    IsLocal S Aᴴ :=
  fun i hi => twirl_conjTranspose_of_eq (hA i hi)

/-- Keep the bits of `x` on `S` and set the others to `0`. -/
def keepOn (S : Finset ι) (x : ι → ZMod 2) : ι → ZMod 2 := fun i => if i ∈ S then x i else 0

/-- The entries of an operator acting trivially on every qubit of `R`. -/
theorem apply_eq_of_forall_twirl (A : QubitOp ι) :
    ∀ (R : Finset ι), (∀ i ∈ R, twirl i A = A) → ∀ x y, A x y =
      if ∀ i ∈ R, x i = y i then
        A (fun j => if j ∈ R then 0 else x j) (fun j => if j ∈ R then 0 else y j) else 0 := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ x y
    simp
  | insert a R ha ih =>
    intro hR x y
    have hA := (twirl_eq_self_iff a A).1 (hR a (mem_insert_self a R))
    rw [ih (fun i hi => hR i (mem_insert_of_mem hi)) x y]
    have hupd : ∀ z : ι → ZMod 2, Function.update (fun j => if j ∈ R then 0 else z j) a 0 =
        fun j => if j ∈ insert a R then 0 else z j := by
      intro z
      funext j
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]
    by_cases hall : ∀ i ∈ R, x i = y i
    · rw [ite_eq_left hall, hA, hupd, hupd]
      simp only [ha, ite_false]
      by_cases hxa : x a = y a
      · have h2 : ∀ i ∈ insert a R, x i = y i := by
          intro i hi
          rcases mem_insert.1 hi with rfl | hi
          · exact hxa
          · exact hall i hi
        rw [ite_eq_left hxa, ite_eq_left h2]
      · have h2 : ¬ ∀ i ∈ insert a R, x i = y i := fun h => hxa (h a (mem_insert_self a R))
        rw [ite_eq_right hxa, ite_eq_right h2]
    · have h2 : ¬ ∀ i ∈ insert a R, x i = y i :=
        fun h => hall fun i hi => h i (mem_insert_of_mem hi)
      rw [ite_eq_right hall, ite_eq_right h2]

/-- The entries of an `S`-local operator: `A x y` vanishes unless `x` and `y` agree outside `S`,
and then only depends on the bits of `x` and `y` in `S`. -/
theorem IsLocal.apply_eq {S : Finset ι} {A : QubitOp ι} (h : IsLocal S A) (x y : ι → ZMod 2) :
    A x y = if ∀ i, i ∉ S → x i = y i then A (keepOn S x) (keepOn S y) else 0 := by
  have hR : ∀ i ∈ Sᶜ, twirl i A = A := fun i hi => h i (mem_compl.1 hi)
  have hk : ∀ z : ι → ZMod 2, (fun j => if j ∉ S then 0 else z j) = keepOn S z := by
    intro z
    funext j
    by_cases hj : j ∈ S <;> simp [keepOn, hj]
  have := apply_eq_of_forall_twirl A Sᶜ hR x y
  simp only [mem_compl] at this
  rw [hk, hk] at this
  exact this

/-- The entries of a product of operators acting on disjoint sets of qubits. -/
theorem IsLocal.mul_apply_of_disjoint {S T : Finset ι} {A B : QubitOp ι} (hA : IsLocal S A)
    (hB : IsLocal T B) (hST : Disjoint S T) (x y : ι → ZMod 2) :
    (A * B) x y = if ∀ i, i ∉ S → i ∉ T → x i = y i then
      A (keepOn S x) (keepOn S y) * B (keepOn T x) (keepOn T y) else 0 := by
  set m : ι → ZMod 2 := fun i => if i ∈ S then y i else x i with hm
  have hnT : ∀ i ∈ S, i ∉ T := fun i hi hT => disjoint_left.1 hST hi hT
  rw [Matrix.mul_apply, sum_eq_single m]
  · have hxm : ∀ i, i ∉ S → x i = m i := fun i hi => by simp [hm, hi]
    have hkm : keepOn S m = keepOn S y := by
      funext j
      by_cases hj : j ∈ S <;> simp [keepOn, hm, hj]
    have hkm' : keepOn T m = keepOn T x := by
      funext j
      by_cases hj : j ∈ T
      · have : j ∉ S := fun hS => hnT j hS hj
        simp [keepOn, hm, hj, this]
      · simp [keepOn, hj]
    rw [hA.apply_eq, ite_eq_left hxm, hkm, hB.apply_eq, hkm']
    have hiff : (∀ i, i ∉ T → m i = y i) ↔ ∀ i, i ∉ S → i ∉ T → x i = y i := by
      constructor
      · intro h i hS hT
        have := h i hT
        simpa [hm, hS] using this
      · intro h i hT
        by_cases hS : i ∈ S
        · simp [hm, hS]
        · simpa [hm, hS] using h i hS hT
    by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc, mul_zero]
  · intro z _ hz
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ m i := by
      by_contra hc
      push Not at hc
      exact hz (funext hc)
    by_cases hS : i ∈ S
    · have hzy : z i ≠ y i := by simpa [hm, hS] using hi
      rw [hB.apply_eq z y, ite_eq_right (fun h => hzy (h i (hnT i hS))), mul_zero]
    · have hxz : x i ≠ z i := by
        have : z i ≠ x i := by simpa [hm, hS] using hi
        exact Ne.symm this
      rw [hA.apply_eq x z, ite_eq_right (fun h => hxz (h i hS)), zero_mul]
  · intro h
    exact absurd (mem_univ m) h

/-- **Operators acting on disjoint sets of qubits commute.** -/
theorem IsLocal.commute_of_disjoint {S T : Finset ι} {A B : QubitOp ι} (hA : IsLocal S A)
    (hB : IsLocal T B) (hST : Disjoint S T) : A * B = B * A := by
  ext x y
  rw [hA.mul_apply_of_disjoint hB hST, hB.mul_apply_of_disjoint hA hST.symm]
  by_cases h : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [ite_eq_left h, ite_eq_left (fun i a b => h i b a), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun i a b => h' i b a)]

/-- A diagonal operator whose entries only depend on the bits in `S` acts on `S`: the
computational-basis measurement of the qubits of `S`. -/
theorem isLocal_diagonal {S : Finset ι} {f : (ι → ZMod 2) → ℂ}
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : IsLocal S (diagonal f) := by
  intro i hi
  rw [twirl_eq_self_iff]
  intro x y
  by_cases hxy : x i = y i
  · rw [ite_eq_left hxy]
    have hiff : Function.update x i 0 = Function.update y i 0 ↔ x = y := by
      constructor
      · intro h
        funext j
        by_cases hj : j = i
        · subst hj; exact hxy
        · simpa [Function.update_of_ne hj] using congrFun h j
      · rintro rfl; rfl
    by_cases he : x = y
    · subst he
      rw [diagonal_apply_eq, diagonal_apply_eq]
      refine hf _ _ fun j hj => ?_
      have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne this]
    · rw [diagonal_apply_ne _ he, diagonal_apply_ne _ (fun h => he (hiff.1 h))]
  · rw [ite_eq_right hxy, diagonal_apply_ne _ (fun h => hxy (congrFun h i))]

end Locality

/-! ## Effects -/

section Effects

/-- An *effect*: an operator `M` with `0 ≤ M ≤ 1`, the operator of one outcome of a
measurement (a two-outcome test). -/
def IsEffect (M : QubitOp ι) : Prop := M.PosSemidef ∧ (1 - M).PosSemidef

theorem IsEffect.twirl {M : QubitOp ι} (h : IsEffect M) (i : ι) :
    IsEffect (FreshAncilla.twirl i M) := by
  refine ⟨posSemidef_twirl i h.1, ?_⟩
  have : 1 - FreshAncilla.twirl i M = FreshAncilla.twirl i (1 - M) := by
    rw [map_sub, twirl_one]
  rw [this]
  exact posSemidef_twirl i h.2

theorem IsEffect.conj {M : QubitOp ι} (h : IsEffect M) {U : QubitOp ι} (hU : Uᴴ * U = 1) :
    IsEffect (Uᴴ * M * U) := by
  refine ⟨h.1.conjTranspose_mul_mul_same U, ?_⟩
  have : 1 - Uᴴ * M * U = Uᴴ * (1 - M) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  rw [this]
  exact h.2.conjTranspose_mul_mul_same U

/-- The probability of an effect in a state lies in `[0, 1]`. -/
theorem IsEffect.re_trace_mul_mem {M : QubitOp ι} (h : IsEffect M) {ρ : QubitOp ι}
    (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : 0 ≤ ((M * ρ).trace).re ∧ ((M * ρ).trace).re ≤ 1 := by
  refine ⟨h.1.re_trace_mul_nonneg hρ, ?_⟩
  have h2 := h.2.re_trace_mul_nonneg hρ
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr, Complex.one_re] at h2
  linarith

/-- Two states give probabilities within `1` of each other to every effect. -/
theorem IsEffect.abs_sub_le_one {M : QubitOp ι} (h : IsEffect M) {ρ σ : QubitOp ι}
    (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    |((M * ρ).trace).re - ((M * σ).trace).re| ≤ 1 := by
  have h1 := h.re_trace_mul_mem hρ hρ1
  have h2 := h.re_trace_mul_mem hσ hσ1
  rw [abs_sub_le_iff]
  constructor <;> linarith

omit [DecidableEq ι] in
/-- The indicator of a set of outcomes of a computational-basis measurement is an effect. -/
theorem isEffect_diagonal_indicator (E : (ι → ZMod 2) → Prop) [DecidablePred E] :
    IsEffect (diagonal fun x => if E x then (1 : ℂ) else 0) := by
  constructor
  · refine PosSemidef.diagonal fun x => ?_
    by_cases hx : E x <;> simp [hx]
  · rw [← diagonal_one, diagonal_sub]
    refine PosSemidef.diagonal fun x => ?_
    by_cases hx : E x <;> simp [hx]

end Effects

/-! ## The contraction lemma -/

section Contraction

omit [Fintype ι] in
theorem card_filter_erase_notMem {S : Finset ι} {i : ι} {l : List ι} (hiS : i ∈ S)
    (hil : i ∉ l) :
    ((S.erase i).filter (· ∉ l)).card + 1 = (S.filter (· ∉ l)).card := by
  rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨hiS, hil⟩)]

omit [Fintype ι] in
theorem card_filter_erase_mem {S : Finset ι} {i : ι} {l : List ι} (hil : i ∉ l) :
    ((S.erase i).filter (· ∈ l)).card = (S.filter (· ∈ l)).card := by
  rw [filter_erase, erase_eq_of_notMem (fun h => hil (mem_filter.1 h).2)]

omit [Fintype ι] in
theorem card_filter_cons_notMem {S : Finset ι} {i : ι} {l : List ι} (hiS : i ∈ S)
    (hil : i ∉ l) :
    (S.filter (· ∉ i :: l)).card + 1 = (S.filter (· ∉ l)).card := by
  have : S.filter (· ∉ i :: l) = (S.filter (· ∉ l)).erase i := by
    ext j
    simp only [mem_filter, List.mem_cons, not_or, mem_erase]
    tauto
  rw [this, card_erase_add_one (mem_filter.2 ⟨hiS, hil⟩)]

omit [Fintype ι] in
theorem card_filter_cons_mem {S : Finset ι} {i : ι} {l : List ι} (hiS : i ∈ S)
    (hil : i ∉ l) :
    (S.filter (· ∈ i :: l)).card = (S.filter (· ∈ l)).card + 1 := by
  have : S.filter (· ∈ i :: l) = insert i (S.filter (· ∈ l)) := by
    ext j
    simp only [mem_filter, List.mem_cons, mem_insert]
    constructor
    · rintro ⟨hj, rfl | hj'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hj, hj'⟩
    · rintro (rfl | ⟨hj, hj'⟩)
      · exact ⟨hiS, Or.inl rfl⟩
      · exact ⟨hj, Or.inr hj'⟩
  rw [this, card_insert_of_notMem (fun h => hil (mem_filter.1 h).2)]

omit [Fintype ι] [DecidableEq ι] in
theorem filter_cons_of_notMem {S : Finset ι} {i : ι} {l : List ι} (hiS : i ∉ S)
    (p : ι → List ι → Prop) [∀ j l, Decidable (p j l)]
    (hp : ∀ j, j ≠ i → (p j (i :: l) ↔ p j l)) :
    S.filter (fun j => p j (i :: l)) = S.filter (fun j => p j l) :=
  filter_congr fun j hj => hp j fun h => hiS (h ▸ hj)

/-- **The noise step, in the Heisenberg picture** (Razborov's contraction lemma). Suppose that
every effect acting on a set `R` of qubits sees `Y` with weight at most `a |R|`. Then, after the
qubits of the list `l` (without repetitions) have been depolarized with strength `q`, an effect
acting on `S` sees it with weight at most `a (|S \ l| + (1 - q) |S ∩ l|)`: each qubit of `S` that
has been depolarized contributes only with probability `1 - q`, since with probability `q` it is
replaced by the maximally mixed state and the observable no longer depends on it. -/
theorem abs_re_trace_depolList_le {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {Y : QubitOp ι}
    (hY : ∀ (R : Finset ι) (M : QubitOp ι), IsLocal R M → IsEffect M →
      |((M * Y).trace).re| ≤ a * R.card) :
    ∀ (l : List ι), l.Nodup → ∀ (S : Finset ι) (M : QubitOp ι), IsLocal S M → IsEffect M →
      |((depolList q l M * Y).trace).re| ≤
        a * ((S.filter (· ∉ l)).card + (1 - q) * (S.filter (· ∈ l)).card)
  | [], _, S, M, hM, hE => by
    simpa [depolList] using hY S M hM hE
  | i :: l, hnd, S, M, hM, hE => by
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.1 hnd).2
    simp only [depolList, LinearMap.comp_apply]
    by_cases hiS : i ∈ S
    · have hu := abs_re_trace_depolList_le hq0 hq1 hY l hnd' S M hM hE
      have hv := abs_re_trace_depolList_le hq0 hq1 hY l hnd' (S.erase i) _ (hM.twirl_erase i)
        (hE.twirl i)
      rw [depolSite_apply, map_add, map_smul, map_smul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have e1 := card_filter_erase_notMem (l := l) hiS hil
      have e2 := card_filter_erase_mem (S := S) hil
      have e3 := card_filter_cons_notMem (l := l) hiS hil
      have e4 := card_filter_cons_mem (l := l) hiS hil
      rw [e2] at hv
      set u := ((depolList q l M * Y).trace).re
      set v := ((depolList q l (FreshAncilla.twirl i M) * Y).trace).re
      set A := (S.filter (· ∉ l)).card
      set B := (S.filter (· ∈ l)).card
      set A' := ((S.erase i).filter (· ∉ l)).card
      set A'' := (S.filter (· ∉ i :: l)).card
      have hA' : (A' : ℝ) = A - 1 := by rw [← e1]; push_cast; ring
      have hA'' : (A'' : ℝ) = A - 1 := by rw [← e3]; push_cast; ring
      rw [e4, hA'']
      rw [hA'] at hv
      have h1q : 0 ≤ 1 - q := by linarith
      calc |(1 - q) * u + q * v| ≤ |(1 - q) * u| + |q * v| := abs_add_le _ _
        _ = (1 - q) * |u| + q * |v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1q, abs_of_nonneg hq0]
        _ ≤ (1 - q) * (a * (A + (1 - q) * B)) + q * (a * (A - 1 + (1 - q) * B)) := by
          gcongr
        _ = a * (A - 1 + (1 - q) * ((B + 1 : ℕ) : ℝ)) := by push_cast; ring
    · have hfix : depolSite q i M = M := by
        rw [depolSite_apply, hM i hiS]
        rw [← add_smul]
        push_cast
        simp
      rw [hfix]
      have h1 : S.filter (· ∉ i :: l) = S.filter (· ∉ l) :=
        filter_cons_of_notMem hiS (fun j l => j ∉ l) fun j hj => by simp [hj]
      have h2 : S.filter (· ∈ i :: l) = S.filter (· ∈ l) :=
        filter_cons_of_notMem hiS (fun j l => j ∈ l) fun j hj => by simp [hj]
      rw [h1, h2]
      exact abs_re_trace_depolList_le hq0 hq1 hY l hnd' S M hM hE

/-- Depolarizing every qubit of the register: an effect acting on `S` sees the result with weight
at most `(1 - q) a |S|`. -/
theorem abs_re_trace_mul_depolList_allQubits_le {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {Y : QubitOp ι} (hY : ∀ (R : Finset ι) (M : QubitOp ι), IsLocal R M → IsEffect M →
      |((M * Y).trace).re| ≤ a * R.card) {S : Finset ι} {M : QubitOp ι} (hM : IsLocal S M)
    (hE : IsEffect M) :
    |((M * depolList q (Fintype.univList _) Y).trace).re| ≤ (1 - q) * a * S.card := by
  rw [trace_mul_depolList]
  have h := abs_re_trace_depolList_le hq0 hq1 hY (Fintype.univList _) (nodup_toList _) S M hM hE
  have h1 : S.filter (· ∉ Fintype.univList ι) = ∅ :=
    filter_false_of_mem fun j _ => not_not.2 (Fintype.mem_univList j)
  have h2 : S.filter (· ∈ Fintype.univList ι) = S := filter_true_of_mem fun j _ =>
      Fintype.mem_univList j
  rw [h1, h2, card_empty] at h
  calc _ ≤ a * (((0 : ℕ) : ℝ) + (1 - q) * S.card) := h
    _ = (1 - q) * a * S.card := by push_cast; ring

end Contraction

/-! ## Light cones of layers of gates -/

section LightCone

/-- A unitary `U` has *light cone factor `k`* when, in the Heisenberg picture, it maps every
observable acting on `R` qubits to an observable acting on at most `k |R|` qubits. A layer of
gates on disjoint sets of at most `k` qubits has light cone factor `k`
(`hasLightCone_layer`). -/
def HasLightCone (k : ℕ) (U : QubitOp ι) : Prop :=
  ∀ (R : Finset ι) (M : QubitOp ι), IsLocal R M →
    ∃ R' : Finset ι, R'.card ≤ k * R.card ∧ IsLocal R' (Uᴴ * M * U)

variable {β : Type} [DecidableEq β]

/-- The qubits of the block `b` of a partition of the qubits into blocks. -/
def blockSet (blk : ι → β) (b : β) : Finset ι := univ.filter fun i => blk i = b

/-- The union of the blocks meeting `R`. -/
def blockClosure (blk : ι → β) (R : Finset ι) : Finset ι := R.biUnion fun j => blockSet blk (blk j)

theorem mem_blockClosure {blk : ι → β} {R : Finset ι} {i : ι} :
    i ∈ blockClosure blk R ↔ ∃ j ∈ R, blk i = blk j := by
  simp [blockClosure, blockSet]

theorem subset_blockClosure (blk : ι → β) (R : Finset ι) : R ⊆ blockClosure blk R :=
  fun i hi => mem_blockClosure.2 ⟨i, hi, rfl⟩

/-- If every block has at most `k` qubits, the blocks meeting `R` have at most `k |R|` qubits. -/
theorem card_blockClosure_le {blk : ι → β} {k : ℕ} (hk : ∀ b, (blockSet blk b).card ≤ k)
    (R : Finset ι) : (blockClosure blk R).card ≤ k * R.card := by
  calc (blockClosure blk R).card ≤ ∑ j ∈ R, (blockSet blk (blk j)).card := card_biUnion_le
    _ ≤ R.card • k := sum_le_card_nsmul _ _ _ fun j _ => hk (blk j)
    _ = k * R.card := by rw [smul_eq_mul, mul_comm]

/-- A union of blocks. -/
def IsBlockClosed (blk : ι → β) (N : Finset ι) : Prop :=
  ∀ i j, blk i = blk j → i ∈ N → j ∈ N

theorem isBlockClosed_blockClosure (blk : ι → β) (R : Finset ι) :
    IsBlockClosed blk (blockClosure blk R) := by
  intro i j hij hi
  obtain ⟨m, hm, hmi⟩ := mem_blockClosure.1 hi
  exact mem_blockClosure.2 ⟨m, hm, hij.symm.trans hmi⟩

/-- Conjugating an observable acting on a union of blocks by a gate acting on one block gives an
observable acting on the same union: either the block is inside the union, or the gate commutes
with the observable. -/
theorem IsLocal.conj_block {blk : ι → β} {N : Finset ι} (hN : IsBlockClosed blk N) {M : QubitOp ι}
    (hM : IsLocal N M) {b : β} {V : QubitOp ι} (hV : IsLocal (blockSet blk b) V)
    (hVu : Vᴴ * V = 1) : IsLocal N (Vᴴ * M * V) := by
  by_cases h : ∃ i ∈ blockSet blk b, i ∈ N
  · obtain ⟨i, hi, hiN⟩ := h
    have hsub : blockSet blk b ⊆ N := by
      intro j hj
      refine hN i j ?_ hiN
      simp only [blockSet, mem_filter, mem_univ, true_and] at hi hj
      rw [hi, hj]
    exact ((hV.mono hsub).conjTranspose.mul hM).mul (hV.mono hsub)
  · push Not at h
    have hdisj : Disjoint N (blockSet blk b) := disjoint_left.2 fun i hiN hib => h i hib hiN
    rw [Matrix.mul_assoc, hM.commute_of_disjoint hV hdisj, ← Matrix.mul_assoc, hVu,
      Matrix.one_mul]
    exact hM

theorem IsLocal.conj_prod_block {blk : ι → β} {N : Finset ι} (hN : IsBlockClosed blk N)
    {V : β → QubitOp ι} (hV : ∀ b, IsLocal (blockSet blk b) (V b)) (hVu : ∀ b, (V b)ᴴ * V b = 1) :
    ∀ (L : List β) {M : QubitOp ι}, IsLocal N M →
      IsLocal N ((L.map V).prodᴴ * M * (L.map V).prod)
  | [], M, hM => by simpa using hM
  | b :: L, M, hM => by
    rw [List.map_cons, List.prod_cons, conjTranspose_mul]
    have h := (hM.conj_block hN (hV b) (hVu b))
    have := IsLocal.conj_prod_block hN hV hVu L h
    simpa only [Matrix.mul_assoc] using this

omit [DecidableEq β] in
/-- A product of unitaries is unitary. -/
theorem conjTranspose_mul_self_prod {V : β → QubitOp ι} (hVu : ∀ b, (V b)ᴴ * V b = 1) :
    ∀ L : List β, ((L.map V).prod)ᴴ * (L.map V).prod = 1
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.prod_cons, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V b)ᴴ, hVu b, Matrix.one_mul, conjTranspose_mul_self_prod hVu L]

/-- **A layer of gates on blocks of at most `k` qubits has light cone factor `k`.** The layer is
the product, in any order and with any repetitions, of gates `V b`, each acting on the block `b`
of a partition of the qubits into blocks of at most `k` qubits. -/
theorem hasLightCone_layer {blk : ι → β} {k : ℕ} (hk : ∀ b, (blockSet blk b).card ≤ k)
    {V : β → QubitOp ι} (hV : ∀ b, IsLocal (blockSet blk b) (V b)) (hVu : ∀ b, (V b)ᴴ * V b = 1)
    (L : List β) : HasLightCone k (L.map V).prod :=
  fun R _ hM => ⟨blockClosure blk R, card_blockClosure_le hk R,
    IsLocal.conj_prod_block (isBlockClosed_blockClosure blk R) hV hVu L
      (hM.mono (subset_blockClosure blk R))⟩

end LightCone

/-! ## Razborov's upper bound on the threshold -/

section Razborov

/-- The difference of two noisy evolutions is evolved linearly. -/
theorem evolve_sub_succ (q : ℝ) (U : ℕ → QubitOp ι) (ρ σ : QubitOp ι) (t : ℕ) :
    evolve q U ρ (t + 1) - evolve q U σ (t + 1) =
      depolList q (Fintype.univList _) (U t * (evolve q U ρ t - evolve q U σ t) * (U t)ᴴ) := by
  simp only [evolve]
  rw [← map_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- **Razborov's contraction theorem, for unitary layers** (Razborov 2004, arXiv:quant-ph/0310136,
Theorem 2.4; see also Kempe, Regev, Unger and de Wolf 2008). Razborov allows every gate to be an
arbitrary quantum operation of fan-in at most `k`, fresh qubits included, and bounds the trace
distance of the final states; here the layers are unitary and the bound is for tests. Consider a
noisy circuit in which every time step `t` is a layer `U t` of gates with light cone factor `k` (for
instance gates on disjoint sets of at most `k` qubits) followed by depolarizing noise of strength
`q` on every qubit, each qubit being replaced by the maximally mixed state with probability `q`.
Then for any two input states `ρ` and `σ` and any test `M` acting on a set `S` of output qubits, the
probabilities of `M` after `t` steps differ by at most `|S| (k (1 - q)) ^ t`.

For `q > 1 - 1 / k` the factor `k (1 - q)` is less than `1`: the output of a circuit of depth
`t` on `m` output qubits depends on its input only up to `m (k (1 - q)) ^ t`, so circuits of depth
`O(log m)` already forget their input. No fault-tolerance scheme can work at such noise rates:
the threshold for depolarizing noise with `k`-qubit gates is at most `1 - 1 / k`. -/
theorem abs_sub_le_card_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hk : ∀ t, HasLightCone k (U t))
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) {S : Finset ι} {M : QubitOp ι} (hM : IsLocal S M)
    (hE : IsEffect M) :
    |((M * evolve q U ρ t).trace).re - ((M * evolve q U σ t).trace).re| ≤
      S.card * (k * (1 - q)) ^ t := by
  have key : ∀ t (S : Finset ι) (M : QubitOp ι), IsLocal S M → IsEffect M →
      |((M * (evolve q U ρ t - evolve q U σ t)).trace).re| ≤ S.card * (k * (1 - q)) ^ t := by
    intro t
    induction t with
    | zero =>
      intro S M hM hE
      simp only [evolve_zero, pow_zero, mul_one]
      by_cases hS : S = ∅
      · subst hS
        rw [hM.eq_smul_one_of_empty, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_sub, hρ1,
          hσ1, sub_self, smul_zero]
        simp
      · have h1 : (1 : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hS)
        rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
        exact (hE.abs_sub_le_one hρ hσ hρ1 hσ1).trans h1
    | succ t ih =>
      intro S M hM hE
      rw [evolve_sub_succ]
      set Δ := evolve q U ρ t - evolve q U σ t
      have hY : ∀ (R : Finset ι) (M' : QubitOp ι), IsLocal R M' → IsEffect M' →
          |((M' * (U t * Δ * (U t)ᴴ)).trace).re| ≤ (k * (k * (1 - q)) ^ t) * R.card := by
        intro R M' hM' hE'
        have htr : (M' * (U t * Δ * (U t)ᴴ)).trace = ((U t)ᴴ * M' * U t * Δ).trace := by
          rw [show M' * (U t * Δ * (U t)ᴴ) = (M' * U t * Δ) * (U t)ᴴ by
            simp only [Matrix.mul_assoc], trace_mul_comm]
          simp only [Matrix.mul_assoc]
        obtain ⟨R', hR', hloc⟩ := hk t R M' hM'
        rw [htr]
        calc _ ≤ R'.card * (k * (1 - q)) ^ t := ih R' _ hloc (hE'.conj (hU t))
          _ ≤ ((k * R.card : ℕ) : ℝ) * (k * (1 - q)) ^ t := by
            gcongr
          _ = (k * (k * (1 - q)) ^ t) * R.card := by push_cast; ring
      calc _ ≤ (1 - q) * (k * (k * (1 - q)) ^ t) * S.card :=
            abs_re_trace_mul_depolList_allQubits_le hq0 hq1 hY hM hE
        _ = S.card * (k * (1 - q)) ^ (t + 1) := by ring
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact key t S M hM hE

/-- **The output distribution of the qubits in `S`.** For every event `E` on the outcomes of a
computational-basis measurement of the qubits of `S` (a predicate depending only on the bits in
`S`), the probabilities of `E` for any two inputs differ by at most `|S| (k (1 - q)) ^ t`. -/
theorem abs_prob_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hk : ∀ t, HasLightCone k (U t))
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) (S : Finset ι) (E : (ι → ZMod 2) → Prop) [DecidablePred E]
    (hES : ∀ x y, (∀ i ∈ S, x i = y i) → (E x ↔ E y)) :
    |∑ x with E x, (evolve q U ρ t x x).re - ∑ x with E x, (evolve q U σ t x x).re| ≤
      S.card * (k * (1 - q)) ^ t := by
  have hloc : IsLocal S (diagonal fun x => if E x then (1 : ℂ) else 0) :=
    isLocal_diagonal fun x y hxy => by simp only [hES x y hxy]
  have h := abs_sub_le_card_mul_pow hq0 hq1 hU hk hρ hσ hρ1 hσ1 t hloc
    (isEffect_diagonal_indicator E)
  have htr : ∀ A : QubitOp ι, ((diagonal fun x => if E x then (1 : ℂ) else 0) * A).trace.re =
      ∑ x with E x, (A x x).re := by
    intro A
    simp only [trace, diag_apply, diagonal_mul, ite_mul, one_mul, zero_mul, Complex.re_sum,
      sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rwa [htr, htr] at h

/-- The noise strength above which Razborov's bound forgets the input: `k (1 - q) < 1` exactly
when `q > 1 - 1 / k`. -/
theorem mul_one_sub_lt_one_iff {k : ℕ} (hk : 0 < k) {q : ℝ} :
    k * (1 - q) < 1 ↔ 1 - 1 / k < q := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sub_lt_comm, ← lt_div_iff₀' hk']

/-- **Logarithmic depth suffices to forget the input above the bound.** If `q > 1 - 1 / k`, then
after `t` steps with `|S| (k (1 - q)) ^ t ≤ ε` (in particular after
`t ≥ log (|S| / ε) / log (1 / (k (1 - q)))` steps) no test on the output qubits `S`
distinguishes any two inputs with advantage more than `ε`. -/
theorem abs_sub_le_of_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hkq : 1 - 1 / (k : ℝ) < q) (hk0 : 0 < k)
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hk : ∀ t, HasLightCone k (U t))
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) {S : Finset ι} (hS : S.Nonempty) {M : QubitOp ι} (hM : IsLocal S M)
    (hE : IsEffect M) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : Real.log (S.card / ε) ≤ t * Real.log (1 / (k * (1 - q)))) :
    |((M * evolve q U ρ t).trace).re - ((M * evolve q U σ t).trace).re| ≤ ε := by
  refine (abs_sub_le_card_mul_pow hq0 hq1 hU hk hρ hσ hρ1 hσ1 t hM hE).trans ?_
  have hlam1 : (k : ℝ) * (1 - q) < 1 := (mul_one_sub_lt_one_iff hk0).2 hkq
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ k * (1 - q) by
      have : 0 ≤ 1 - q := by linarith
      positivity) with hlam0 | hlam0
  · rw [← hlam0]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp only [CharP.cast_eq_zero, zero_mul] at ht
      have : S.card / ε ≤ 1 := by
        by_contra hc
        push Not at hc
        exact absurd ht (not_le.2 (Real.log_pos hc))
      rw [div_le_one hε] at this
      simpa using this
    · rw [zero_pow ht0.ne', mul_zero]
      exact hε.le
  · have hlog : Real.log (S.card / ε) ≤ Real.log ((1 / (k * (1 - q))) ^ t) := by
      rwa [Real.log_pow]
    have h2 := (Real.log_le_log_iff (div_pos hS' hε) (by positivity)).1 hlog
    rw [_root_.one_div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hε] at h2
    linarith

/-- The same bound for the depolarizing channel of eq. (1.20) with error probability `p`, which
replaces a qubit by the maximally mixed state with probability `q = 4 p / 3`: the input is
forgotten when `k (1 - 4 p / 3) < 1`. For two-qubit gates (`k = 2`) this happens for
`p > 3 / 8`. -/
theorem abs_sub_le_card_mul_pow_depolarizing {p : ℝ} (hp : 0 ≤ p) (hp34 : p ≤ 3 / 4) {k : ℕ}
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hk : ∀ t, HasLightCone k (U t))
    (ρ σ : ℕ → QubitOp ι)
    (hρ : ∀ t, ρ (t + 1) = depolarizeAll p (Fintype.univList _) (U t * ρ t * (U t)ᴴ))
    (hσ : ∀ t, σ (t + 1) = depolarizeAll p (Fintype.univList _) (U t * σ t * (U t)ᴴ))
    (hρ0 : (ρ 0).PosSemidef) (hσ0 : (σ 0).PosSemidef) (hρ1 : (ρ 0).trace = 1)
    (hσ1 : (σ 0).trace = 1) (t : ℕ) {S : Finset ι} {M : QubitOp ι} (hM : IsLocal S M)
    (hE : IsEffect M) :
    |((M * ρ t).trace).re - ((M * σ t).trace).re| ≤ S.card * (k * (1 - 4 * p / 3)) ^ t := by
  have hev : ∀ (τ : ℕ → QubitOp ι),
      (∀ t, τ (t + 1) = depolarizeAll p (Fintype.univList _) (U t * τ t * (U t)ᴴ)) →
      ∀ t, τ t = evolve (4 * p / 3) U (τ 0) t := by
    intro τ hτ t
    induction t with
    | zero => rfl
    | succ t ih => rw [hτ, depolarizeAll_eq hp (by linarith), ih]; rfl
  rw [hev ρ hρ t, hev σ hσ t]
  exact abs_sub_le_card_mul_pow (by positivity) (by linarith) hU hk hρ0 hσ0 hρ1 hσ1 t hM hE

/-- For two-qubit gates the depolarizing channel of eq. (1.20) erases the input at every error
probability `p > 3 / 8`. -/
theorem two_mul_one_sub_lt_one {p : ℝ} (hp : 3 / 8 < p) : (2 : ℝ) * (1 - 4 * p / 3) < 1 := by
  linarith

end Razborov

/-! ## No fresh qubits: the output becomes uniformly random -/

section NoFreshQubits

/-- **The purity bound** `Tr (ρᴴ ρ) ≤ (Tr ρ) ^ 2` for a positive semidefinite `ρ`. Writing
`ρ = Bᴴ B`, every entry `ρ x y = ⟨b_x, b_y⟩` is bounded by Cauchy-Schwarz. -/
theorem hsNormSq_le_sq_trace {α : Type} [Fintype α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    hsNormSq ρ ≤ ρ.trace.re ^ 2 := by
  classical
  obtain ⟨B, rfl⟩ : ∃ B : Matrix α α ℂ, ρ = Bᴴ * B := by
    refine ⟨CFC.sqrt ρ, ?_⟩
    have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
    rw [hs, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  set c : α → ℝ := fun x => ∑ z, ‖B z x‖ ^ 2
  have hc : ∑ x, c x = (Bᴴ * B).trace.re := by
    simp only [c, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hentry : ∀ x y, Complex.normSq ((Bᴴ * B) x y) ≤ c x * c y := by
    intro x y
    rw [Complex.normSq_eq_norm_sq, Matrix.mul_apply]
    have h1 : ‖∑ z, Bᴴ x z * B z y‖ ≤ ∑ z, ‖B z x‖ * ‖B z y‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
      rw [norm_mul, conjTranspose_apply, norm_star]
    calc ‖∑ z, Bᴴ x z * B z y‖ ^ 2 ≤ (∑ z, ‖B z x‖ * ‖B z y‖) ^ 2 := by
          gcongr
      _ ≤ c x * c y := sum_mul_sq_le_sq_mul_sq _ _ _
  calc hsNormSq (Bᴴ * B) ≤ ∑ x, ∑ y, c x * c y :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hentry x y
    _ = (∑ x, c x) * ∑ y, c y := by rw [sum_mul_sum]
    _ = _ := by rw [hc]; ring

/-- **The purity of a state is at most `1`**. -/
theorem hsNormSq_le_one {α : Type} [Fintype α] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : hsNormSq ρ ≤ 1 := by
  simpa [htr] using hsNormSq_le_sq_trace hρ

/-- The Hilbert-Schmidt distance of a state to the maximally mixed state is at most `1`. -/
theorem hsNormSq_sub_maxMixed_le_one {ρ : QubitOp ι} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    hsNormSq (ρ - maxMixed) ≤ 1 := by
  rw [hsNormSq_sub_maxMixed htr]
  have : (0 : ℝ) ≤ (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by positivity
  linarith [hsNormSq_le_one hρ htr]

/-- The `ℓ¹` norm of the diagonal of a matrix is at most `√N` times its Hilbert-Schmidt norm,
where `N` is the dimension (Cauchy-Schwarz). -/
theorem sum_norm_diag_le {α : Type} [Fintype α] (A : Matrix α α ℂ) :
    ∑ x, ‖A x x‖ ≤ √(Fintype.card α) * √(hsNormSq A) := by
  have h1 : (∑ x, ‖A x x‖) ^ 2 ≤ Fintype.card α * ∑ x, ‖A x x‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x, ‖A x x‖ ^ 2 ≤ hsNormSq A := by
    refine sum_le_sum fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    exact single_le_sum (f := fun y => Complex.normSq (A x y))
      (fun y _ => Complex.normSq_nonneg _) (mem_univ x)
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have h3 : (∑ x, ‖A x x‖) ^ 2 ≤ Fintype.card α * hsNormSq A :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have := Real.abs_le_sqrt h3
  rwa [abs_of_nonneg (sum_nonneg fun x _ => norm_nonneg _)] at this

/-- **The output distribution of a closed noisy system is close to uniform** (Aharonov,
Ben-Or, Impagliazzo and Nisan 1996; Gottesman, Theorem 15.4). Without fresh qubits, after `t`
time steps of arbitrary unitaries followed by depolarizing noise of strength `q` on every qubit,
the distribution of the outcomes of a computational-basis measurement of all `n` qubits is within
`ℓ¹` distance `2 ^ (n / 2) (1 - q) ^ t` of the uniform distribution. -/
theorem sum_norm_diag_evolve_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hU' : ∀ t, U t * (U t)ᴴ = 1)
    {ρ₀ : QubitOp ι} (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1) (t : ℕ) :
    ∑ x, ‖evolve q U ρ₀ t x x - (Fintype.card (ι → ZMod 2) : ℂ)⁻¹‖ ≤
      √(Fintype.card (ι → ZMod 2)) * (1 - q) ^ t := by
  have hd : ∀ x, evolve q U ρ₀ t x x - (Fintype.card (ι → ZMod 2) : ℂ)⁻¹ =
      (evolve q U ρ₀ t - (maxMixed : QubitOp ι)) x x := by
    intro x
    simp [maxMixed]
  simp only [hd]
  refine (sum_norm_diag_le _).trans ?_
  have hev := hsNormSq_evolve_le hq0 hq1 hU hU' htr t
  have h0 := hsNormSq_sub_maxMixed_le_one hρ htr
  have h1q : 0 ≤ (1 - q) ^ t := pow_nonneg (by linarith) t
  have hsq : √(hsNormSq (evolve q U ρ₀ t - maxMixed)) ≤ (1 - q) ^ t := by
    rw [Real.sqrt_le_left h1q]
    calc hsNormSq (evolve q U ρ₀ t - maxMixed) ≤ (1 - q) ^ (2 * t) * 1 :=
          hev.trans (mul_le_mul_of_nonneg_left h0 (by rw [pow_mul]; positivity))
      _ = ((1 - q) ^ t) ^ 2 := by ring
  exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)

/-- **Linear depth suffices** (Aharonov, Ben-Or, Impagliazzo and Nisan 1996): without fresh
qubits, with depolarizing noise of strength `q > 0` on every qubit at every step, after
`t ≥ (n log 2 / 2 + log (1 / ε)) / q` steps the output distribution of the `n` qubits is
`ε`-close to uniform in `ℓ¹` distance, whatever the circuit. -/
theorem sum_norm_diag_evolve_sub_le_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hU' : ∀ t, U t * (U t)ᴴ = 1)
    {ρ₀ : QubitOp ι} (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : Fintype.card ι * Real.log 2 / 2 + Real.log (1 / ε) ≤ q * t) :
    ∑ x, ‖evolve q U ρ₀ t x x - (Fintype.card (ι → ZMod 2) : ℂ)⁻¹‖ ≤ ε := by
  refine (sum_norm_diag_evolve_sub_le hq0 hq1 hU hU' hρ htr t).trans ?_
  have hN : √(Fintype.card (ι → ZMod 2) : ℝ) = Real.exp (Fintype.card ι * Real.log 2 / 2) := by
    rw [card_basis, Real.sqrt_eq_iff_mul_self_eq (by positivity) (Real.exp_pos _).le,
      ← Real.exp_add]
    push_cast
    rw [show (Fintype.card ι : ℝ) * Real.log 2 / 2 + Fintype.card ι * Real.log 2 / 2 =
      Real.log (2 ^ Fintype.card ι) by rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
  have hpow : (1 - q) ^ t ≤ Real.exp (-(q * t)) := by
    calc (1 - q) ^ t ≤ Real.exp (-q) ^ t := by
          have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
          exact pow_le_pow_left₀ (by linarith) h1 t
      _ = Real.exp (-(q * t)) := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [hN]
  calc Real.exp (Fintype.card ι * Real.log 2 / 2) * (1 - q) ^ t
      ≤ Real.exp (Fintype.card ι * Real.log 2 / 2) * Real.exp (-(q * t)) := by gcongr
    _ = Real.exp (Fintype.card ι * Real.log 2 / 2 - q * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (by linarith)
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- The maximally mixed state is a fixed point of the noisy evolution. -/
theorem evolve_maxMixed (q : ℝ) {U : ℕ → QubitOp ι} (hU' : ∀ t, U t * (U t)ᴴ = 1) :
    ∀ t, evolve q U maxMixed t = maxMixed
  | 0 => rfl
  | t + 1 => by
    rw [evolve, evolve_maxMixed q hU' t, maxMixed, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU' t, depolList_smul_one]

theorem posSemidef_maxMixed : (maxMixed : QubitOp ι).PosSemidef := by
  rw [maxMixed]
  refine PosSemidef.one.smul ?_
  rw [card_basis]
  positivity

/-- **Local circuits forget everything in logarithmic depth above Razborov's bound**: for layers
of gates with light cone factor `k` and depolarizing strength `q`, every event on the outcomes of
the qubits of `S` has probability within `|S| (k (1 - q)) ^ t` of its probability `#E / 2 ^ n`
under the uniform distribution, for every input state. -/
theorem abs_prob_sub_uniform_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    {U : ℕ → QubitOp ι} (hU : ∀ t, (U t)ᴴ * U t = 1) (hU' : ∀ t, U t * (U t)ᴴ = 1)
    (hk : ∀ t, HasLightCone k (U t)) {ρ : QubitOp ι} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (t : ℕ) (S : Finset ι) (E : (ι → ZMod 2) → Prop) [DecidablePred E]
    (hES : ∀ x y, (∀ i ∈ S, x i = y i) → (E x ↔ E y)) :
    |∑ x with E x, (evolve q U ρ t x x).re -
        (univ.filter E).card / (Fintype.card (ι → ZMod 2) : ℝ)| ≤
      S.card * (k * (1 - q)) ^ t := by
  have h := abs_prob_sub_le hq0 hq1 hU hk hρ posSemidef_maxMixed hρ1 trace_maxMixed t S E hES
  rw [evolve_maxMixed q hU' t] at h
  have hmm : ∑ x with E x, ((maxMixed : QubitOp ι) x x).re =
      (univ.filter E).card / (Fintype.card (ι → ZMod 2) : ℝ) := by
    have hd : ∀ x, ((maxMixed : QubitOp ι) x x).re = (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by
      intro x
      rw [maxMixed, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    simp only [hd, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rwa [hmm] at h

end NoFreshQubits

end UpperBounds

/-! ## Noisy two-qubit gates cannot entangle (Harrow and Nielsen) -/

namespace UpperBounds.TwoQubit

open Matrix
open scoped Kronecker ComplexOrder

/-- One-qubit operators. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrices `σ_0 = I`, `σ_1 = X`, `σ_2 = Y`, `σ_3 = Z`. -/
def pauli : Fin 4 → M2 :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- **Completeness of the Pauli matrices**: `∑ₐ (σ_a)_{ij} (σ_a)_{lk} = 2 δ_{ik} δ_{jl}`. -/
theorem sum_pauli_mul_pauli (i j k l : Fin 2) :
    ∑ a, pauli a i j * pauli a l k = if i = k ∧ j = l then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauli, Fin.sum_univ_four] <;> norm_num

theorem conjTranspose_pauli (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_mul_self (a : Fin 4) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem trace_pauli (a : Fin 4) : (pauli a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli, trace, Fin.sum_univ_two]

/-- The two-qubit Pauli operator `σ_a ⊗ σ_b`. -/
def pauli2 (p : Fin 4 × Fin 4) : TwoQubitMat := pauli p.1 ⊗ₖ pauli p.2

/-- The Pauli coefficient `Tr ((σ_a ⊗ σ_b) ρ)`. -/
def coeff (p : Fin 4 × Fin 4) (ρ : TwoQubitMat) : ℂ := (pauli2 p * ρ).trace

/-- The kernel of the two-qubit Pauli expansion. -/
theorem sum_pauli2_mul_pauli2 (u v x y : Fin 2 × Fin 2) :
    (1 / 4 : ℂ) * ∑ p, pauli2 p u v * pauli2 p x y = if u = y ∧ v = x then 1 else 0 := by
  have h : ∑ p : Fin 4 × Fin 4, pauli2 p u v * pauli2 p x y =
      (∑ a, pauli a u.1 v.1 * pauli a x.1 y.1) * ∑ b, pauli b u.2 v.2 * pauli b x.2 y.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [pauli2, kroneckerMap_apply]
    ring
  rw [h, sum_pauli_mul_pauli, sum_pauli_mul_pauli]
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v; obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq]
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- **The Pauli expansion** of a two-qubit operator:
`ρ = (1 / 4) ∑_{a, b} Tr ((σ_a ⊗ σ_b) ρ) σ_a ⊗ σ_b`. -/
theorem pauli_expansion (ρ : TwoQubitMat) : ρ = (1 / 4 : ℂ) • ∑ p, coeff p ρ • pauli2 p := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, coeff, trace, diag_apply,
    Matrix.mul_apply]
  have h : ∀ p : Fin 4 × Fin 4, (∑ u, ∑ v, pauli2 p u v * ρ v u) * pauli2 p x y =
      ∑ u, ∑ v, ρ v u * (pauli2 p u v * pauli2 p x y) := by
    intro p
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 × Fin 4))), ← Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (1 / 4 : ℂ), mul_assoc, ← Finset.mul_sum,
    sum_pauli2_mul_pauli2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro v _ hv; rw [ite_eq_right]; exact fun h => hv h.2
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right]; exact fun h => hu h.1
  · intro h; exact absurd (Finset.mem_univ y) h

theorem conjTranspose_pauli2 (p : Fin 4 × Fin 4) : (pauli2 p)ᴴ = pauli2 p := by
  rw [pauli2, conjTranspose_kronecker, conjTranspose_pauli, conjTranspose_pauli]

theorem pauli2_mul_self (p : Fin 4 × Fin 4) : pauli2 p * pauli2 p = 1 := by
  rw [pauli2, ← mul_kronecker_mul, pauli_mul_self, pauli_mul_self, one_kronecker_one]

/-- A Hermitian operator squaring to the identity has the projections `(1 ± P) / 2` onto its
eigenspaces, which are positive semidefinite. -/
theorem posSemidef_half_one_add {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : Pᴴ = P) (hP2 : P * P = 1) (s : ℝ) (hs : s * s = 1) :
    ((1 / 2 : ℂ) • (1 + (s : ℂ) • P)).PosSemidef := by
  set X : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + (s : ℂ) • P) with hX
  have hH : Xᴴ = X := by
    simp [X, conjTranspose_smul, hP]
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have h : X = Xᴴ * X := by
    rw [hH]
    calc X = (1 / 4 : ℂ) • (1 + (2 * s : ℂ) • P + ((s : ℂ) * s) • (P * P)) := by
          rw [hP2, hs', hX]; module
      _ = X * X := by
          simp only [X, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one]
          module
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- **The Pauli coefficients of a state are real numbers in `[-1, 1]`.** -/
theorem coeff_im_eq_zero {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (p : Fin 4 × Fin 4) :
    (coeff p ρ).im = 0 := by
  have h : star (coeff p ρ) = coeff p ρ := by
    rw [coeff, ← trace_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq,
      conjTranspose_pauli2, trace_mul_comm]
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

theorem abs_coeff_re_le_one {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (p : Fin 4 × Fin 4) : |(coeff p ρ).re| ≤ 1 := by
  have hplus := (posSemidef_half_one_add (conjTranspose_pauli2 p) (pauli2_mul_self p) 1
    (by norm_num)).re_trace_mul_nonneg hρ
  have hminus := (posSemidef_half_one_add (conjTranspose_pauli2 p) (pauli2_mul_self p) (-1)
    (by norm_num)).re_trace_mul_nonneg hρ
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul, trace_add,
    smul_eq_mul, Complex.mul_re, Complex.add_re] at hplus hminus
  rw [htr] at hplus hminus
  simp only [coeff] at *
  norm_num at hplus hminus
  rw [abs_le]
  constructor <;> linarith

/-! ### The separable states -/

/-- A one-qubit state. -/
def IsState (A : M2) : Prop := A.PosSemidef ∧ A.trace = 1

/-- The cone of (unnormalized) separable two-qubit operators: sums of nonnegative multiples of
products of one-qubit states. -/
def sepCone : AddSubmonoid TwoQubitMat :=
  AddSubmonoid.closure {X | ∃ t : ℝ, 0 ≤ t ∧ ∃ A B : M2, IsState A ∧ IsState B ∧
    X = (t : ℂ) • (A ⊗ₖ B)}

/-- A two-qubit operator is *separable* when it lies in the separable cone; for a state, it is
a convex combination of product states. -/
def IsSeparable (ρ : TwoQubitMat) : Prop := ρ ∈ sepCone

theorem isSeparable_kronecker {A B : M2} (hA : IsState A) (hB : IsState B) {t : ℝ}
    (ht : 0 ≤ t) : IsSeparable ((t : ℂ) • (A ⊗ₖ B)) :=
  AddSubmonoid.subset_closure ⟨t, ht, A, B, hA, hB, rfl⟩

theorem IsSeparable.smul {X : TwoQubitMat} (hX : IsSeparable X) {t : ℝ} (ht : 0 ≤ t) :
    IsSeparable ((t : ℂ) • X) := by
  induction hX using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨s, hs, A, B, hA, hB, rfl⟩ := hX
    rw [smul_smul, ← Complex.ofReal_mul]
    exact isSeparable_kronecker hA hB (mul_nonneg ht hs)
  | zero => rw [smul_zero]; exact zero_mem _
  | add X Y _ _ hX hY => rw [smul_add]; exact add_mem hX hY

/-- The maximally mixed one-qubit state. -/
noncomputable def half : M2 := (1 / 2 : ℂ) • 1

theorem isState_half : IsState half := by
  refine ⟨PosSemidef.one.smul ?_, ?_⟩
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.2 (by norm_num)
  · simp [half, trace_one]

/-- The eigenstate `(1 + s σ_a) / 2` of a non-identity Pauli matrix. -/
noncomputable def proj (a : Fin 4) (s : ℝ) : M2 := (1 / 2 : ℂ) • (1 + (s : ℂ) • pauli a)

theorem isState_proj {a : Fin 4} (ha : a ≠ 0) {s : ℝ} (hs : s * s = 1) : IsState (proj a s) := by
  refine ⟨posSemidef_half_one_add (conjTranspose_pauli a) (pauli_mul_self a) s hs, ?_⟩
  rw [proj, trace_smul, trace_add, trace_smul, trace_pauli, ite_eq_right ha, trace_one]
  simp

/-- **The building blocks are separable**: `(1 + s σ_a ⊗ σ_b) / 4` for `s = ±1` and
`(a, b) ≠ (0, 0)`. -/
theorem isSeparable_quarter_one_add {p : Fin 4 × Fin 4} (hp : p ≠ (0, 0)) {s : ℝ}
    (hs : s * s = 1) : IsSeparable ((1 / 4 : ℂ) • (1 + (s : ℂ) • pauli2 p)) := by
  obtain ⟨a, b⟩ := p
  have hs' : (-s) * (-s) = 1 := by linarith
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb => hp (by rw [hb])
    have : (1 / 4 : ℂ) • (1 + (s : ℂ) • pauli2 (0, b)) = ((1 : ℝ) : ℂ) • (half ⊗ₖ proj b s) := by
      simp only [pauli2, half, proj, smul_kronecker, kronecker_smul, kronecker_add, smul_add,
        smul_smul, ← one_kronecker_one (m := Fin 2) (n := Fin 2) (α := ℂ)]
      simp [pauli]
      module
    rw [this]
    exact isSeparable_kronecker isState_half (isState_proj hb hs) zero_le_one
  · by_cases hb : b = 0
    · subst hb
      have : (1 / 4 : ℂ) • (1 + (s : ℂ) • pauli2 (a, 0)) =
          ((1 : ℝ) : ℂ) • (proj a s ⊗ₖ half) := by
        simp only [pauli2, half, proj, smul_kronecker, kronecker_smul, add_kronecker, smul_add,
          smul_smul, ← one_kronecker_one (m := Fin 2) (n := Fin 2) (α := ℂ)]
        simp [pauli]
        module
      rw [this]
      exact isSeparable_kronecker (isState_proj ha hs) isState_half zero_le_one
    · have : (1 / 4 : ℂ) • (1 + (s : ℂ) • pauli2 (a, b)) =
          ((1 / 2 : ℝ) : ℂ) • (proj a 1 ⊗ₖ proj b s) +
            ((1 / 2 : ℝ) : ℂ) • (proj a (-1) ⊗ₖ proj b (-s)) := by
        simp only [pauli2, proj, smul_kronecker, kronecker_smul, add_kronecker, kronecker_add,
          smul_add, smul_smul, ← one_kronecker_one (m := Fin 2) (n := Fin 2) (α := ℂ)]
        push_cast
        module
      rw [this]
      exact add_mem (isSeparable_kronecker (isState_proj ha (by norm_num))
          (isState_proj hb hs) (by norm_num))
        (isSeparable_kronecker (isState_proj ha (by norm_num)) (isState_proj hb hs')
          (by norm_num))

/-- **The separable ball** (Pauli `ℓ¹` form of the result of Zyczkowski, Horodecki, Sanpera and
Lewenstein): a two-qubit operator `(1 / 4) ∑ c_p σ_p` with `c_{00} = 1` and
`∑_{p ≠ 00} |c_p| ≤ 1` is separable. -/
theorem isSeparable_of_sum_abs_le_one (c : Fin 4 × Fin 4 → ℝ) (hc0 : c (0, 0) = 1)
    (hc : ∑ p ∈ Finset.univ.erase (0, 0), |c p| ≤ 1) :
    IsSeparable ((1 / 4 : ℂ) • ∑ p, (c p : ℂ) • pauli2 p) := by
  set E := Finset.univ.erase ((0, 0) : Fin 4 × Fin 4)
  have hsgn : ∀ p, ∃ s : ℝ, s * s = 1 ∧ |c p| * s = c p := by
    intro p
    rcases le_or_gt 0 (c p) with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
  choose s hs1 hs2 using hsgn
  have hdecomp : (1 / 4 : ℂ) • ∑ p, (c p : ℂ) • pauli2 p =
      ∑ p ∈ E, ((|c p| : ℝ) : ℂ) • ((1 / 4 : ℂ) • (1 + (s p : ℂ) • pauli2 p)) +
        ((1 - ∑ p ∈ E, |c p| : ℝ) : ℂ) • ((1 / 4 : ℂ) • 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : Fin 4 × Fin 4))]
    have h00 : pauli2 (0, 0) = 1 := by
      simp [pauli2, pauli]
    rw [hc0, h00]
    have hterm : ∀ p ∈ E, ((|c p| : ℝ) : ℂ) • ((1 / 4 : ℂ) • (1 + (s p : ℂ) • pauli2 p)) =
        (1 / 4 : ℂ) • (((|c p| : ℝ) : ℂ) • 1 + (c p : ℂ) • pauli2 p) := by
      intro p _
      have hcp : (c p : ℂ) = ((|c p| : ℝ) : ℂ) * (s p : ℂ) := by exact_mod_cast (hs2 p).symm
      rw [hcp]
      module
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul]
    push_cast
    module
  rw [hdecomp]
  refine add_mem (AddSubmonoid.sum_mem _ fun p hp => ?_) ?_
  · exact (isSeparable_quarter_one_add (Finset.ne_of_mem_erase hp) (hs1 p)).smul (abs_nonneg _)
  · have hq : (1 / 4 : ℂ) • (1 : TwoQubitMat) = ((1 : ℝ) : ℂ) • (half ⊗ₖ half) := by
      simp only [half, smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
      norm_num
    rw [hq]
    exact (isSeparable_kronecker isState_half isState_half zero_le_one).smul (by linarith)

/-! ### Depolarizing both qubits of a gate -/

/-- Depolarizing noise of strength `q` on each of the two qubits: each qubit is independently
replaced by the maximally mixed state with probability `q`. -/
noncomputable def depol2 (q : ℝ) (ρ : TwoQubitMat) : TwoQubitMat :=
  (((1 - q) ^ 2 : ℝ) : ℂ) • ρ + (((1 - q) * q : ℝ) : ℂ) • (partialTraceRight ρ ⊗ₖ half) +
    ((q * (1 - q) : ℝ) : ℂ) • (half ⊗ₖ partialTraceLeft ρ) + ((q ^ 2 : ℝ) : ℂ) • (half ⊗ₖ half)

/-- The number of non-identity factors of a two-qubit Pauli operator. -/
def weight (p : Fin 4 × Fin 4) : ℕ := (if p.1 = 0 then 0 else 1) + (if p.2 = 0 then 0 else 1)

theorem coeff_kronecker (p : Fin 4 × Fin 4) (A B : M2) :
    coeff p (A ⊗ₖ B) = (pauli p.1 * A).trace * (pauli p.2 * B).trace := by
  rw [coeff, pauli2, ← mul_kronecker_mul, trace_kronecker]

theorem trace_pauli_mul_half (a : Fin 4) : (pauli a * half).trace = if a = 0 then 1 else 0 := by
  rw [half, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_pauli]
  split_ifs <;> norm_num

theorem trace_pauli_mul_partialTraceRight (a : Fin 4) (ρ : TwoQubitMat) :
    (pauli a * partialTraceRight ρ).trace = coeff (a, 0) ρ := by
  rw [trace_mul_comm, trace_partialTraceRight_mul, coeff, trace_mul_comm, pauli2]
  simp [pauli]

theorem trace_pauli_mul_partialTraceLeft (b : Fin 4) (ρ : TwoQubitMat) :
    (pauli b * partialTraceLeft ρ).trace = coeff (0, b) ρ := by
  rw [trace_mul_comm, trace_partialTraceLeft_mul, coeff, trace_mul_comm, pauli2]
  simp [pauli]

/-- **Depolarizing shrinks every Pauli coefficient by `1 - q` per non-identity factor.** -/
theorem coeff_depol2 (q : ℝ) {ρ : TwoQubitMat} (htr : ρ.trace = 1) (p : Fin 4 × Fin 4) :
    coeff p (depol2 q ρ) = ((1 - q) ^ weight p : ℝ) * coeff p ρ := by
  have hlin : ∀ (t : ℝ) (X : TwoQubitMat), coeff p ((t : ℂ) • X) = t * coeff p X := by
    intro t X; rw [coeff, Matrix.mul_smul, trace_smul, smul_eq_mul]; rfl
  have hadd : ∀ X Y : TwoQubitMat, coeff p (X + Y) = coeff p X + coeff p Y := by
    intro X Y; rw [coeff, Matrix.mul_add, trace_add]; rfl
  have h00 : coeff (0, 0) ρ = 1 := by
    rw [coeff, pauli2]; simp [pauli, htr]
  simp only [depol2, hadd, hlin, coeff_kronecker, trace_pauli_mul_half,
    trace_pauli_mul_partialTraceRight, trace_pauli_mul_partialTraceLeft]
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    simp only [weight, ite_true, h00]
    push_cast
    ring
  · subst ha
    simp only [weight, hb, ite_true, ite_false]
    push_cast
    ring
  · subst hb
    simp only [weight, ha, ite_true, ite_false]
    push_cast
    ring
  · simp only [weight, ha, hb, ite_false]
    push_cast
    ring

/-- The sum over the fifteen non-identity Pauli operators of `x ^ weight`. -/
theorem sum_pow_weight (x : ℝ) :
    ∑ p ∈ Finset.univ.erase ((0, 0) : Fin 4 × Fin 4), x ^ weight p = 6 * x + 9 * x ^ 2 := by
  have hall : ∑ p : Fin 4 × Fin 4, x ^ weight p = (1 + 3 * x) ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, weight]
    norm_num
    ring
  have h := Finset.sum_erase_add Finset.univ (fun p => x ^ weight p)
    (Finset.mem_univ ((0, 0) : Fin 4 × Fin 4))
  have hw : weight ((0, 0) : Fin 4 × Fin 4) = 0 := rfl
  rw [hall, hw, pow_zero] at h
  linear_combination h

/-- **Harrow-Nielsen-type bound: above a noise level, two-qubit gates cannot entangle.** If both
qubits of a two-qubit gate are depolarized with strength `q` and `6 (1 - q) + 9 (1 - q) ^ 2 ≤ 1`,
the output is separable for every two-qubit input state: every Pauli correlation coefficient is
shrunk below the separable ball. -/
theorem isSeparable_depol2 {q : ℝ} (hq1 : q ≤ 1) (hq : 6 * (1 - q) + 9 * (1 - q) ^ 2 ≤ 1)
    {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : IsSeparable (depol2 q ρ) := by
  set r : Fin 4 × Fin 4 → ℝ := fun p => (1 - q) ^ weight p * (coeff p ρ).re
  have hc : ∀ p, coeff p (depol2 q ρ) = (r p : ℂ) := by
    intro p
    rw [coeff_depol2 q htr]
    apply Complex.ext <;> simp [r, coeff_im_eq_zero hρ p]
  rw [pauli_expansion (depol2 q ρ)]
  simp only [hc]
  refine isSeparable_of_sum_abs_le_one r ?_ ?_
  · have h00 : coeff (0, 0) ρ = 1 := by
      rw [coeff, pauli2]; simp [pauli, htr]
    simp [r, weight, h00]
  · have h1q : 0 ≤ 1 - q := by linarith
    calc ∑ p ∈ Finset.univ.erase (0, 0), |r p| ≤
          ∑ p ∈ Finset.univ.erase ((0, 0) : Fin 4 × Fin 4), (1 - q) ^ weight p := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg h1q _)]
          calc (1 - q) ^ weight p * |(coeff p ρ).re| ≤ (1 - q) ^ weight p * 1 :=
                mul_le_mul_of_nonneg_left (abs_coeff_re_le_one hρ htr p) (pow_nonneg h1q _)
            _ = (1 - q) ^ weight p := mul_one _
      _ = 6 * (1 - q) + 9 * (1 - q) ^ 2 := sum_pow_weight _
      _ ≤ 1 := hq

/-- **A noisy two-qubit gate is entanglement-breaking across its qubits** (Harrow and Nielsen
2003, with a weaker constant): every two-qubit unitary `U` followed by depolarizing noise of
strength `q ≥ 7 / 8` on both qubits (for the channel of eq. (1.20), error probability
`p ≥ 21 / 32`) outputs a separable state on every input. -/
theorem isSeparable_depol2_gate {q : ℝ} (hq : 7 / 8 ≤ q) (hq1 : q ≤ 1) {U : TwoQubitMat}
    (hU : Uᴴ * U = 1) {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsSeparable (depol2 q (U * ρ * Uᴴ)) := by
  have hx0 : 0 ≤ 1 - q := by linarith
  have hx1 : 1 - q ≤ 1 / 8 := by linarith
  refine isSeparable_depol2 hq1 (by nlinarith) (hρ.mul_mul_conjTranspose_same U) ?_
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, htr]

end UpperBounds.TwoQubit
