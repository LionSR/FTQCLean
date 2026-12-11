/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UpperBounds

/-!
# The Kempe-Regev-Unger-de Wolf upper bound on the threshold

Gottesman's Section 16.4 ("Upper bounds on fault tolerance", only titled in the 2026 draft)
collects the results showing that fault tolerance is impossible above some noise rates.
`FTQCLean.FT.UpperBounds` has Razborov's bound: with `k`-qubit gates and depolarizing noise of
strength `q` on every qubit, a circuit forgets its input when `q > 1 - 1 / k`
(`UpperBounds.abs_sub_le_card_mul_pow`), that is `q > 1 / 2` for two-qubit gates. Kempe, Regev,
Unger and de Wolf improved this to `q > 1 - √(2 ^ (1 / k) - 1) = 1 - Θ(1 / √k)`, about `35.7%`
for two-qubit gates. This file formalizes their argument for circuits of noisy gates.

**The model.** The register and the noise are those of `FTQCLean.FT.Assumptions.FreshAncilla`:
operators on `ℂ^(ι → ZMod 2)`, and depolarizing noise `depolSite q i = (1 - q) id + q twirl_i`
replacing qubit `i` by `I / 2` with probability `q` (the `p` of Kempe et al.; for the channel of
Gottesman's eq. (1.20), `q = 4 p / 3`). In `noisyRun q W ρ` every level depolarizes every qubit
(the noise on the input wires of the gates) and then applies the layer `W t`, a product of
unitaries on blocks of at most `k` qubits.

**The Pauli basis decomposition**, in the language of twirls. `twirlSet S X = (I / 2 ^ |S|) ⊗
Tr_S X` (the twirls of the qubits commute and are orthogonal projections for the Hilbert-Schmidt
inner product), and `localNormSq V X = ‖twirlSet Vᶜ X‖²` is `2 ^ (-n)` times the sum of the
squares of the Pauli coefficients of `X` supported in `V`, the quantity `∑_{S ∈ P^V} δ̂_V(S) ^ 2`
of the paper. The proof uses:

* noise in the Pauli basis (Observation 4): with `μ = 1 - q`,
  `‖N_B Y‖² = ∑_{a ⊆ B} μ^(2|a|) (1 - μ²)^(|B| - |a|) ‖twirl_{B \ a} Y‖²` (`hsNormSq_depolSet`),
  so that `L_B(N X) = ∑_{a ⊆ B} μ^(2|a|) (1 - μ²)^(|B|-|a|) L_a(X)`
  (`localNormSq_depolSet_univ`);
* unitaries preserve the sum of squares, and partial traces do not see gates on the traced
  qubits (Observations 2 and 3): an operator acting trivially on a qubit passes through its twirl
  (`twirl_mul_left`, `twirl_mul_right`), the twirl of the qubits of a unitary erases it
  (`twirlSet_conj_self`), so a layer of `k`-qubit gates preserves `L_B` for the union `B` of the
  blocks meeting `V`, of at most `k |V|` qubits (`localNormSq_conj_block`,
  `hasNormLightCone_layer`); and `L_V` grows with `V` (`localNormSq_mono`);
* the base case: a reduced state has purity at most one, `‖(I / 2 ^ |R|) ⊗ Y‖² ≤ (Tr Y) ² / 2 ^ |R|`
  (`hsNormSq_le_of_forall_twirl`, by induction on `R`, doubling the purity at each step with
  `cut`), so `L_V(ρ - σ) ≤ 2 · 2 ^ |V| / 2 ^ n` for states (`localNormSq_le_of_state`,
  `hsNormSq_sub_le_add`).

**Lemma 7** (`localNormSq_noisyRun_sub_le`): if `(1 + μ²) ^ k ≤ 2 θ` and `θ ≤ 1`, then
`L_V(ρ_t - σ_t) ≤ 2 · 2 ^ |V| θ ^ t / 2 ^ n` for every set `V`: the light cone of `V` has at most
`k |V|` qubits, the noise gives the binomial sum `∑_a (2 μ²)^|a| (1 - μ²)^(|B|-|a|) =
(1 + μ²)^|B|`, and `(1 + μ²)^(k |V|) ≤ (2 θ)^|V| ≤ 2 ^ |V| θ`.

**Theorem 1** (`sq_sub_le`, `sq_sub_le_of_layers`): for every test `M` on the output qubits `S`
and any two inputs, `(Tr (M ρ_t) - Tr (M σ_t)) ^ 2 ≤ 2 ^ (|S| + 1) θ ^ t`, by Cauchy-Schwarz
(`normSq_trace_mul_le`) and `‖M‖² ≤ 2 ^ n` (`hsNormSq_le_of_isEffect`). When
`(1 + (1 - q) ^ 2) ^ k < 2`, which is `q > 1 - √(2 ^ (1 / k) - 1)`
(`one_add_sq_pow_lt_two_iff`), the output forgets the input in depth `O(log (1 / ε))`
(`exists_sq_sub_le`). For `k = 2` this holds for `q ≥ 0.357` (`one_add_sq_sq_lt_two`); in
general `k (1 - q) ^ 2 < log 2` suffices (`one_add_sq_pow_lt_two_of_mul_sq_lt_log_two`), the
`1 - Θ(1 / √k)` behaviour; Razborov's condition `k (1 - q) < 1` implies it
(`one_add_sq_pow_lt_two_of_mul_lt_one`), strictly so for `k = 2`, `q = 2 / 5`
(`two_mul_one_sub_gt_one_and_one_add_sq_sq_lt_two`).

Sources: J. Kempe, O. Regev, F. Unger and R. de Wolf, *Upper bounds on the noise threshold for
fault-tolerant quantum computing*, ICALP 2008, arXiv:0802.1464 (Observations 2-6, Lemma 7,
Theorem 1); A. A. Razborov, *An upper bound on the threshold quantum decoherence rate*, Quantum
Inf. Comput. 4 (2004) 222-228; D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (2026 draft), Section 16.4 (titled only).

## Main definitions

* `KRUW.twirlSet`, `KRUW.depolSet`: twirling and depolarizing a set of qubits.
* `KRUW.localNormSq`: the Pauli weight of an operator on a set of qubits.
* `KRUW.HasNormLightCone`: layers whose light cones have at most `k |V|` qubits.
* `KRUW.noisyRun`: the circuit model.

## Main statements

* `KRUW.hsNormSq_depolSet`, `KRUW.localNormSq_depolSet_univ`: the contraction identity.
* `KRUW.twirl_mul_left`, `KRUW.twirlSet_conj_self`, `KRUW.hasNormLightCone_layer`.
* `KRUW.hsNormSq_le_of_forall_twirl`: reduced states have purity at most one.
* `KRUW.localNormSq_noisyRun_sub_le`: Lemma 7.
* `KRUW.sq_sub_le`, `KRUW.sq_sub_le_of_layers`, `KRUW.exists_sq_sub_le`: Theorem 1.
* `KRUW.one_add_sq_pow_lt_two_iff`, `KRUW.one_add_sq_sq_lt_two`,
  `KRUW.one_add_sq_pow_lt_two_of_mul_sq_lt_log_two`, `KRUW.one_add_sq_pow_lt_two_of_mul_lt_one`:
  the value of the threshold bound.

## Not formalized

The paper's circuits also contain arbitrary one-qubit CPTP gates with only `ε₁` noise; Case 2 of
Lemma 7 needs the Ruskai-Szarek-Werner normal form of qubit channels (Lemma 8). Here every qubit
is depolarized at every level, one-qubit gates being blocks of size one. Probabilistic mixtures of
unitaries as gates (Observation 6, convexity of the squared norm), non-layered circuits (the
induction over consistent sets), and the CNOT-only bound `29.3%` of Section 4 are not covered.
The final bound has an extra factor `2` (squared) compared with the paper, from
`‖M‖² ≤ 2 ^ n` for the test.
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace KRUW

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Twirling and depolarizing a set of qubits -/

section Sets

omit [Fintype ι] in
/-- Twirls commute, so twirling a list of qubits only depends on the list up to permutation. -/
theorem twirlList_perm {l l' : List ι} (h : l.Perm l') (X : Op ι) :
    twirlList l X = twirlList l' X := by
  induction h generalizing X with
  | nil => rfl
  | cons i _ ih => exact ih (twirl i X)
  | swap i j l =>
    simp only [twirlList, LinearMap.comp_apply]
    rw [twirl_comm]
  | trans _ _ ih1 ih2 => exact (ih1 X).trans (ih2 X)

omit [Fintype ι] in
/-- Depolarizing two qubits in either order gives the same result. -/
theorem depolSite_comm (q : ℝ) (i j : ι) (X : Op ι) :
    depolSite q i (depolSite q j X) = depolSite q j (depolSite q i X) := by
  simp only [depolSite_apply, map_add, map_smul, twirl_comm i j]
  module

omit [Fintype ι] in
theorem depolList_perm (q : ℝ) {l l' : List ι} (h : l.Perm l') (X : Op ι) :
    depolList q l X = depolList q l' X := by
  induction h generalizing X with
  | nil => rfl
  | cons i _ ih => exact ih (depolSite q i X)
  | swap i j l =>
    simp only [depolList, LinearMap.comp_apply]
    rw [depolSite_comm]
  | trans _ _ ih1 ih2 => exact (ih1 X).trans (ih2 X)

/-- Twirling every qubit of the set `S`: `X ↦ (I / 2 ^ |S|) ⊗ Tr_S X`. -/
noncomputable def twirlSet (S : Finset ι) : Op ι →ₗ[ℂ] Op ι := twirlList S.toList

/-- Depolarizing every qubit of the set `S` with strength `q`. -/
noncomputable def depolSet (q : ℝ) (S : Finset ι) : Op ι →ₗ[ℂ] Op ι := depolList q S.toList

omit [Fintype ι] in
@[simp] theorem twirlSet_empty (X : Op ι) : twirlSet ∅ X = X := by
  simp [twirlSet, twirlList]

omit [Fintype ι] in
@[simp] theorem depolSet_empty (q : ℝ) (X : Op ι) : depolSet q ∅ X = X := by
  simp [depolSet, depolList]

omit [Fintype ι] in
theorem twirlSet_insert {i : ι} {S : Finset ι} (h : i ∉ S) (X : Op ι) :
    twirlSet (insert i S) X = twirlSet S (twirl i X) := by
  rw [twirlSet, twirlList_perm (toList_insert h)]
  rfl

omit [Fintype ι] in
theorem depolSet_insert (q : ℝ) {i : ι} {S : Finset ι} (h : i ∉ S) (X : Op ι) :
    depolSet q (insert i S) X = depolSet q S (depolSite q i X) := by
  rw [depolSet, depolList_perm q (toList_insert h)]
  rfl

omit [Fintype ι] in
theorem twirl_twirlSet (i : ι) (S : Finset ι) (X : Op ι) :
    twirl i (twirlSet S X) = twirlSet S (twirl i X) :=
  twirl_twirlList i _ X

omit [Fintype ι] in
theorem twirl_twirlSet_of_mem {i : ι} {S : Finset ι} (h : i ∈ S) (X : Op ι) :
    twirl i (twirlSet S X) = twirlSet S X :=
  twirl_twirlList_of_mem i _ (mem_toList.2 h) X

omit [Fintype ι] in
theorem twirl_depolSet (q : ℝ) (i : ι) (S : Finset ι) (X : Op ι) :
    twirl i (depolSet q S X) = depolSet q S (twirl i X) :=
  twirl_depolList q i _ X

omit [Fintype ι] in
theorem depolSite_depolSet (q : ℝ) (i : ι) (S : Finset ι) (X : Op ι) :
    depolSite q i (depolSet q S X) = depolSet q S (depolSite q i X) :=
  depolSite_depolList q i _ X

omit [Fintype ι] in
theorem twirlSet_comm (S T : Finset ι) (X : Op ι) :
    twirlSet S (twirlSet T X) = twirlSet T (twirlSet S X) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi, twirlSet_insert hi, twirl_twirlSet, ih]

omit [Fintype ι] in
theorem twirlSet_union {S T : Finset ι} (h : Disjoint S T) (X : Op ι) :
    twirlSet (S ∪ T) X = twirlSet S (twirlSet T X) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    have hS : Disjoint S T := disjoint_of_subset_left (subset_insert i S) h
    have hiT : i ∉ T := disjoint_left.1 h (mem_insert_self i S)
    rw [insert_union, twirlSet_insert (by simp [hi, hiT]), ih hS, twirlSet_insert hi,
      twirl_twirlSet]

omit [Fintype ι] in
theorem twirlSet_twirlSet (S : Finset ι) (X : Op ι) :
    twirlSet S (twirlSet S X) = twirlSet S X := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi, twirlSet_insert hi, twirl_twirlSet, twirl_twirl, ih]

omit [Fintype ι] in
/-- Twirling a set absorbs the twirl of a subset. -/
theorem twirlSet_twirlSet_of_subset {S T : Finset ι} (h : S ⊆ T) (X : Op ι) :
    twirlSet T (twirlSet S X) = twirlSet T X := by
  rw [← sdiff_union_of_subset h, twirlSet_union disjoint_sdiff_self_left,
    twirlSet_union disjoint_sdiff_self_left, twirlSet_twirlSet]

omit [Fintype ι] in
/-- An operator fixed by the twirl of every qubit of `S` is fixed by the twirl of `S`. -/
theorem twirlSet_eq_self {S : Finset ι} {X : Op ι} (h : ∀ i ∈ S, twirl i X = X) :
    twirlSet S X = X := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi, h i (mem_insert_self i S),
      ih fun j hj => h j (mem_insert_of_mem hj)]

omit [Fintype ι] in
theorem twirlSet_depolSet (q : ℝ) (S T : Finset ι) (X : Op ι) :
    twirlSet T (depolSet q S X) = depolSet q S (twirlSet T X) := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp
  | insert i T hi ih =>
    rw [twirlSet_insert hi, twirlSet_insert hi, twirl_depolSet, ih]

omit [Fintype ι] in
theorem depolSet_union (q : ℝ) {S T : Finset ι} (h : Disjoint S T) (X : Op ι) :
    depolSet q (S ∪ T) X = depolSet q S (depolSet q T X) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    have hS : Disjoint S T := disjoint_of_subset_left (subset_insert i S) h
    have hiT : i ∉ T := disjoint_left.1 h (mem_insert_self i S)
    rw [insert_union, depolSet_insert q (by simp [hi, hiT]), ← depolSite_depolSet, ih hS,
      depolSet_insert q hi, depolSite_depolSet]

omit [Fintype ι] in
/-- Twirling the qubits of `S` erases the depolarizing noise on them. -/
theorem twirlSet_depolSet_self (q : ℝ) (S : Finset ι) (X : Op ι) :
    twirlSet S (depolSet q S X) = twirlSet S X := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi, depolSet_insert q hi, twirl_depolSet, twirl_depolSite_self, ih,
      twirlSet_insert hi]

theorem trace_twirlSet (S : Finset ι) (X : Op ι) : (twirlSet S X).trace = X.trace :=
  trace_twirlList _ X

theorem trace_depolSet (q : ℝ) (S : Finset ι) (X : Op ι) : (depolSet q S X).trace = X.trace :=
  trace_depolList q _ X

/-- The twirl of a set of qubits is self-adjoint for the trace pairing. -/
theorem trace_mul_twirlSet (S : Finset ι) (A B : Op ι) :
    (A * twirlSet S B).trace = (twirlSet S A * B).trace := by
  induction S using Finset.induction_on generalizing A B with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi, twirlSet_insert hi, ih, ← twirl_twirlSet, trace_mul_twirl,
      twirl_twirlSet]

omit [Fintype ι] in
theorem posSemidef_twirlSet [Finite ι] (S : Finset ι) {X : Op ι} (hX : X.PosSemidef) :
    (twirlSet S X).PosSemidef := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa using hX
  | insert i S hi ih =>
    rw [twirlSet_insert hi]
    exact ih (posSemidef_twirl i hX)

/-- Twirling every qubit gives the multiple of the identity with the same trace. -/
theorem twirlSet_univ (X : Op ι) :
    twirlSet univ X = (X.trace / Fintype.card (ι → ZMod 2)) • 1 :=
  twirlList_allQubits X

theorem hsNormSq_twirl_le (i : ι) (X : Op ι) : hsNormSq (twirl i X) ≤ hsNormSq X := by
  rw [hsNormSq_eq_twirl_add i X]
  linarith [hsNormSq_nonneg (X - twirl i X)]

theorem hsNormSq_twirlSet_le (S : Finset ι) (X : Op ι) : hsNormSq (twirlSet S X) ≤ hsNormSq X := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp
  | insert i S hi ih =>
    rw [twirlSet_insert hi]
    exact (ih _).trans (hsNormSq_twirl_le i X)

end Sets

/-! ## The Pauli-weight decomposition of the noise -/

section Weights

/-- Depolarizing one qubit with strength `q` keeps the part of `X` that does not depend on the
qubit and shrinks the rest by `μ = 1 - q`:
`‖N_i X‖² = μ² ‖X‖² + (1 - μ²) ‖twirl_i X‖²` (Kempe, Regev, Unger and de Wolf, Observation 4). -/
theorem hsNormSq_depolSite_eq (q : ℝ) (i : ι) (X : Op ι) :
    hsNormSq (depolSite q i X) =
      (1 - q) ^ 2 * hsNormSq X + (1 - (1 - q) ^ 2) * hsNormSq (twirl i X) := by
  rw [hsNormSq_depolSite, hsNormSq_eq_twirl_add i X]
  ring

/-- **Depolarizing a set of qubits in the Pauli basis.** With `μ = 1 - q`,
`‖N_B Y‖² = ∑_{a ⊆ B} μ^(2|a|) (1 - μ²)^(|B| - |a|) ‖twirl_{B \ a} Y‖²`: a Pauli string with
support `s` on `B` is shrunk by `μ^|s|`, and `μ^(2|s|) = ∑_{s ⊆ a ⊆ B} μ^(2|a|) (1-μ²)^(|B|-|a|)`.
This is the identity in the proof of Lemma 7 of Kempe, Regev, Unger and de Wolf. -/
theorem hsNormSq_depolSet (q : ℝ) (B : Finset ι) (Y : Op ι) :
    hsNormSq (depolSet q B Y) = ∑ a ∈ B.powerset,
      ((1 - q) ^ 2) ^ a.card * (1 - (1 - q) ^ 2) ^ (B.card - a.card) *
        hsNormSq (twirlSet (B \ a) Y) := by
  induction B using Finset.induction_on generalizing Y with
  | empty => simp
  | insert i B hi ih =>
    rw [depolSet_insert q hi, ← depolSite_depolSet, hsNormSq_depolSite_eq, twirl_depolSet, ih,
      ih, sum_powerset_insert hi, mul_sum, mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      have haB := mem_powerset.1 ha
      have hia : i ∉ a := fun h => hi (haB h)
      have hcard : (insert i B).card - a.card = B.card - a.card + 1 := by
        rw [card_insert_of_notMem hi]
        have := card_le_card haB
        omega
      rw [hcard, insert_sdiff_of_notMem _ hia,
        twirlSet_insert (fun h => hi (mem_sdiff.1 h).1), pow_succ]
      ring
    · refine sum_congr rfl fun a ha => ?_
      have haB := mem_powerset.1 ha
      have hia : i ∉ a := fun h => hi (haB h)
      have hcard : (insert i B).card - (insert i a).card = B.card - a.card := by
        rw [card_insert_of_notMem hi, card_insert_of_notMem hia]
        omega
      rw [hcard, card_insert_of_notMem hia, insert_sdiff_insert, sdiff_insert_of_notMem hi,
        pow_succ]
      ring

/-- The squared Hilbert-Schmidt norm of the part of `X` living on the qubits of `V`,
`‖(I / 2 ^ |Vᶜ|) ⊗ Tr_{Vᶜ} X‖²`. In the Pauli basis it is `2 ^ (-n)` times the sum of the squares
of the coefficients `Tr (σ_s X)` over the Pauli strings `s` supported in `V`, the quantity
`∑_{S ∈ P^V} δ̂_V(S) ^ 2` of Kempe, Regev, Unger and de Wolf up to the factor `2 ^ n`. -/
noncomputable def localNormSq (V : Finset ι) (X : Op ι) : ℝ := hsNormSq (twirlSet Vᶜ X)

theorem localNormSq_nonneg (V : Finset ι) (X : Op ι) : 0 ≤ localNormSq V X :=
  hsNormSq_nonneg _

/-- Enlarging the set of qubits can only increase the local norm (Observation 3). -/
theorem localNormSq_mono {V W : Finset ι} (h : V ⊆ W) (X : Op ι) :
    localNormSq V X ≤ localNormSq W X := by
  rw [localNormSq, localNormSq, ← twirlSet_twirlSet_of_subset (compl_subset_compl.2 h)]
  exact hsNormSq_twirlSet_le _ _

/-- A traceless operator has no part on the empty set of qubits. -/
theorem localNormSq_empty {X : Op ι} (htr : X.trace = 0) : localNormSq ∅ X = 0 := by
  rw [localNormSq, compl_empty, twirlSet_univ, htr, zero_div, zero_smul, hsNormSq_zero]

/-- **Noise on every qubit, seen from a set `B` of qubits.** With `μ = 1 - q`,
`L_B(N X) = ∑_{a ⊆ B} μ^(2|a|) (1 - μ²)^(|B| - |a|) L_a(X)`, where `L` is `localNormSq`. -/
theorem localNormSq_depolSet_univ (q : ℝ) (B : Finset ι) (X : Op ι) :
    localNormSq B (depolSet q univ X) = ∑ a ∈ B.powerset,
      ((1 - q) ^ 2) ^ a.card * (1 - (1 - q) ^ 2) ^ (B.card - a.card) * localNormSq a X := by
  have hsplit : depolSet q univ X = depolSet q B (depolSet q Bᶜ X) := by
    rw [← depolSet_union q disjoint_compl_right, union_compl]
  rw [localNormSq, hsplit, twirlSet_depolSet, twirlSet_depolSet_self, hsNormSq_depolSet]
  refine sum_congr rfl fun a ha => ?_
  have haB := mem_powerset.1 ha
  have hdisj : Disjoint (B \ a) Bᶜ := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have hset : B \ a ∪ Bᶜ = aᶜ := by
    ext j
    simp only [mem_union, mem_sdiff, mem_compl]
    constructor
    · rintro (⟨-, h⟩ | h)
      exacts [h, fun h' => h (haB h')]
    · intro h
      by_cases hj : j ∈ B
      exacts [Or.inl ⟨hj, h⟩, Or.inr hj]
  rw [← twirlSet_union hdisj, hset, localNormSq]

end Weights

/-! ## Gates acting elsewhere commute with the twirl -/

section Bimodule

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
  rw [sum_zmod2, sum_ite_update_eq i H 0 a, sum_ite_update_eq i H 1 a] at hsplit
  simp only [hH]
  linear_combination (hsplit.symm.trans htot) / 2

/-- **An operator acting trivially on qubit `i` passes through its twirl**, on the left. -/
theorem twirl_mul_left {i : ι} {A : Op ι} (hA : twirl i A = A) (X : Op ι) :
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
theorem twirl_conjTranspose (i : ι) (X : Op ι) : twirl i Xᴴ = (twirl i X)ᴴ := by
  ext x y
  simp only [twirl_apply, avg, conjTranspose_apply]
  by_cases h : x i = y i
  · rw [ite_eq_left h, ite_eq_left h.symm, star_mul', star_sum]
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- An operator acting trivially on qubit `i` passes through its twirl, on the right. -/
theorem twirl_mul_right {i : ι} {A : Op ι} (hA : twirl i A = A) (X : Op ι) :
    twirl i (X * A) = twirl i X * A := by
  calc twirl i (X * A) = (twirl i (Aᴴ * Xᴴ))ᴴ := by
        rw [← twirl_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_conjTranspose]
    _ = (Aᴴ * twirl i Xᴴ)ᴴ := by rw [twirl_mul_left (twirl_conjTranspose_of_eq hA)]
    _ = twirl i X * A := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, twirl_conjTranspose,
          conjTranspose_conjTranspose]

/-- A gate acting trivially on the qubits of `T` commutes with their twirl. -/
theorem twirlSet_conj_of_disjoint {S T : Finset ι} {V : Op ι} (hV : IsLocal S V)
    (h : Disjoint T S) (X : Op ι) : twirlSet T (V * X * Vᴴ) = V * twirlSet T X * Vᴴ := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp
  | insert i T hi ih =>
    have hiS : i ∉ S := disjoint_left.1 h (mem_insert_self i T)
    have hVi := hV i hiS
    rw [twirlSet_insert hi, twirlSet_insert hi, twirl_mul_right (twirl_conjTranspose_of_eq hVi),
      twirl_mul_left hVi, ih (disjoint_of_subset_left (subset_insert i T) h)]

/-- The trace pairing separates operators. -/
theorem eq_of_forall_trace_mul_eq {A B : Op ι} (h : ∀ M : Op ι, (M * A).trace = (M * B).trace) :
    A = B := by
  ext x y
  simpa [trace_single_mul] using h (single y x 1)

/-- **Twirling the qubits of a gate erases the gate**: if the unitary `V` acts on `S`, then
`twirl_S (V X Vᴴ) = twirl_S X` (the partial trace over `S` does not see a unitary on `S`). -/
theorem twirlSet_conj_self {S : Finset ι} {V : Op ι} (hV : IsLocal S V) (hVu : Vᴴ * V = 1)
    (X : Op ι) : twirlSet S (V * X * Vᴴ) = twirlSet S X := by
  refine eq_of_forall_trace_mul_eq fun M => ?_
  set T := twirlSet S M
  have hT : IsLocal Sᶜ T := fun i hi => twirl_twirlSet_of_mem (by simpa using hi) M
  have hcomm : T * V = V * T := hT.commute_of_disjoint hV disjoint_compl_left
  rw [trace_mul_twirlSet, trace_mul_twirlSet]
  calc (T * (V * X * Vᴴ)).trace = (Vᴴ * (T * V) * X).trace := by
        rw [show T * (V * X * Vᴴ) = (T * V * X) * Vᴴ by simp only [Matrix.mul_assoc],
          trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (T * X).trace := by rw [hcomm, ← Matrix.mul_assoc Vᴴ V T, hVu, Matrix.one_mul]

variable {β : Type} [DecidableEq β]

/-- Conjugating by a gate on one block does not change the local norm on a union of blocks:
either the gate acts inside the union, and is a unitary there, or it acts outside, and is erased
by the partial trace (Observation 2). -/
theorem localNormSq_conj_block {blk : ι → β} {B : Finset ι} (hB : IsBlockClosed blk B) {b : β}
    {V : Op ι} (hV : IsLocal (blockSet blk b) V) (hVu : Vᴴ * V = 1) (Z : Op ι) :
    localNormSq B (V * Z * Vᴴ) = localNormSq B Z := by
  unfold localNormSq
  by_cases h : ∃ i ∈ blockSet blk b, i ∈ B
  · obtain ⟨i, hi, hiB⟩ := h
    have hsub : blockSet blk b ⊆ B := by
      intro j hj
      refine hB i j ?_ hiB
      simp only [blockSet, mem_filter, mem_univ, true_and] at hi hj
      rw [hi, hj]
    rw [twirlSet_conj_of_disjoint (hV.mono hsub) disjoint_compl_left, hsNormSq_unitary_conj hVu]
  · push Not at h
    have hsub : blockSet blk b ⊆ Bᶜ := fun i hi => mem_compl.2 (h i hi)
    rw [← twirlSet_twirlSet_of_subset hsub, twirlSet_conj_self hV hVu,
      twirlSet_twirlSet_of_subset hsub]

theorem localNormSq_conj_prod_block {blk : ι → β} {B : Finset ι} (hB : IsBlockClosed blk B)
    {V : β → Op ι} (hV : ∀ b, IsLocal (blockSet blk b) (V b)) (hVu : ∀ b, (V b)ᴴ * V b = 1) :
    ∀ (L : List β) (Z : Op ι),
      localNormSq B ((L.map V).prod * Z * ((L.map V).prod)ᴴ) = localNormSq B Z
  | [], Z => by simp
  | b :: L, Z => by
    rw [List.map_cons, List.prod_cons, conjTranspose_mul,
      show V b * (L.map V).prod * Z * (((L.map V).prod)ᴴ * (V b)ᴴ) =
        V b * ((L.map V).prod * Z * ((L.map V).prod)ᴴ) * (V b)ᴴ by simp only [Matrix.mul_assoc],
      localNormSq_conj_block hB (hV b) (hVu b), localNormSq_conj_prod_block hB hV hVu L Z]

/-- A unitary `W` has *norm light cone factor `k`* when every set `V` of qubits is contained in
a set `B` of at most `k |V|` qubits whose local norm `W` preserves: `L_B (W Y Wᴴ) = L_B Y`. A
layer of gates on blocks of at most `k` qubits has this property, with `B` the union of the
blocks meeting `V` (`hasNormLightCone_layer`). -/
def HasNormLightCone (k : ℕ) (W : Op ι) : Prop :=
  ∀ V : Finset ι, ∃ B : Finset ι, V ⊆ B ∧ B.card ≤ k * V.card ∧
    ∀ Y : Op ι, localNormSq B (W * Y * Wᴴ) = localNormSq B Y

/-- **A layer of `k`-qubit gates has norm light cone factor `k`.** The layer is the product, in
any order, of unitaries `V b` each acting on the block `b` of a partition of the qubits into
blocks of at most `k` qubits. -/
theorem hasNormLightCone_layer {blk : ι → β} {k : ℕ} (hk : ∀ b, (blockSet blk b).card ≤ k)
    {V : β → Op ι} (hV : ∀ b, IsLocal (blockSet blk b) (V b)) (hVu : ∀ b, (V b)ᴴ * V b = 1)
    (L : List β) : HasNormLightCone k (L.map V).prod :=
  fun R => ⟨blockClosure blk R, subset_blockClosure blk R, card_blockClosure_le hk R,
    localNormSq_conj_prod_block (isBlockClosed_blockClosure blk R) hV hVu L⟩

end Bimodule

/-! ## The reduced states have purity at most one -/

section Purity

/-- A sum over the basis states with a prescribed bit `i` of a function that does not depend on
bit `i` does not depend on the prescribed value. -/
theorem sum_ite_update_eq' {M : Type*} [AddCommMonoid M] (i : ι) (G : (ι → ZMod 2) → M)
    (c d : ZMod 2) :
    (∑ z, if z i = c then G (Function.update z i 0) else 0) =
      ∑ z, if z i = d then G (Function.update z i 0) else 0 := by
  have hstep : ∀ c : ZMod 2, (∑ z, if z i = c then G (Function.update z i 0) else 0) =
      ∑ z, if z i = c + 1 then G (Function.update z i 0) else 0 := by
    intro c
    rw [← sum_flipAt i]
    refine sum_congr rfl fun z _ => ?_
    have hz : (flipAt i z) i = z i + 1 := by simp [flipAt]
    have hiff : (z i + 1 = c) ↔ z i = c + 1 := by
      rcases Matrix.zmod_two_cases (z i) with h | h <;>
        rcases Matrix.zmod_two_cases c with rfl | rfl <;> rw [h] <;> decide
    rw [update_flipAt, hz]
    exact if_congr hiff rfl rfl
  rcases Matrix.zmod_two_cases c with rfl | rfl <;> rcases Matrix.zmod_two_cases d with rfl | rfl
  · rfl
  · exact hstep 0
  · rw [hstep 1]; rfl
  · rfl

/-- A sum of a function not depending on bit `i` is twice its sum over the states with
bit `i` equal to `0`. -/
theorem sum_update_zero {M : Type*} [AddCommMonoid M] (i : ι) (G : (ι → ZMod 2) → M) :
    ∑ x, G (Function.update x i 0) =
      (∑ x, if x i = 0 then G (Function.update x i 0) else 0) +
        ∑ x, if x i = 0 then G (Function.update x i 0) else 0 := by
  rw [← sum_sum_ite_eq i, sum_zmod2, sum_ite_update_eq' i G 1 0]

/-- The diagonal projection onto the states with bit `i` equal to `0`. -/
noncomputable def zeroProj (i : ι) : Op ι := diagonal fun x => if x i = 0 then 1 else 0

/-- Projecting qubit `i` onto `|0⟩` and doubling, `X ↦ 2 P_i X P_i`. On `(I / 2) ⊗ Y` it gives
`|0⟩⟨0| ⊗ Y`, which has the same trace and twice the purity (`trace_cut`, `hsNormSq_cut`). -/
noncomputable def cut (i : ι) (X : Op ι) : Op ι := (2 : ℂ) • (zeroProj i * X * zeroProj i)

theorem cut_apply (i : ι) (X : Op ι) (x y : ι → ZMod 2) :
    cut i X x y = 2 * ((if x i = 0 then 1 else 0) * X x y * (if y i = 0 then 1 else 0)) := by
  simp only [cut, zeroProj, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]

theorem posSemidef_cut (i : ι) {X : Op ι} (hX : X.PosSemidef) :
    (cut i X).PosSemidef := by
  have hP : (zeroProj i : Op ι)ᴴ = zeroProj i := by
    rw [zeroProj, diagonal_conjTranspose]
    congr 1
    funext x
    by_cases h : x i = 0 <;> simp [h]
  have h := hX.conjTranspose_mul_mul_same (zeroProj i)
  rw [hP] at h
  refine h.smul ?_
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  exact Complex.zero_le_real.2 (by norm_num)

/-- Projecting qubit `i` commutes with the twirl of another qubit. -/
theorem twirl_cut {i j : ι} (hij : j ≠ i) (X : Op ι) : twirl j (cut i X) = cut i (twirl j X) := by
  have hP : twirl j (zeroProj i) = zeroProj i := by
    refine (isLocal_diagonal (S := {i}) fun x y h => ?_) j (by simpa using hij)
    rw [h i (mem_singleton_self i)]
  rw [cut, cut, map_smul, twirl_mul_right hP, twirl_mul_left hP]

omit [Fintype ι] in
theorem update_zero_of_eq {i : ι} {x : ι → ZMod 2} (hx : x i = 0) : Function.update x i 0 = x :=
  Function.update_eq_self_iff.2 hx.symm

theorem trace_cut {i : ι} {X : Op ι} (hX : twirl i X = X) : (cut i X).trace = X.trace := by
  have hX' := (twirl_eq_self_iff i X).1 hX
  have h1 : X.trace = ∑ x, X (Function.update x i 0) (Function.update x i 0) := by
    simp only [trace, diag_apply]
    exact sum_congr rfl fun x _ => by rw [hX' x x, ite_eq_left rfl]
  have h2 : (cut i X).trace = 2 * ∑ x, if x i = 0 then
      X (Function.update x i 0) (Function.update x i 0) else 0 := by
    simp only [trace, diag_apply, cut_apply, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x i = 0
    · simp [hx, update_zero_of_eq hx]
    · simp [hx]
  rw [h1, h2, sum_update_zero i fun v => X v v]
  ring

theorem hsNormSq_cut {i : ι} {X : Op ι} (hX : twirl i X = X) :
    hsNormSq (cut i X) = 2 * hsNormSq X := by
  have hX' := (twirl_eq_self_iff i X).1 hX
  set G : (ι → ZMod 2) → ℝ := fun v =>
    ∑ y, if y i = 0 then Complex.normSq (X v (Function.update y i 0)) else 0
  have h1 : hsNormSq X = ∑ x, G (Function.update x i 0) := by
    unfold hsNormSq
    refine sum_congr rfl fun x _ => ?_
    have hy : ∀ y, Complex.normSq (X x y) = if y i = x i then
        Complex.normSq (X (Function.update x i 0) (Function.update y i 0)) else 0 := by
      intro y
      rw [hX' x y]
      by_cases h : y i = x i
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [hy]
    exact sum_ite_update_eq' i (fun w => Complex.normSq (X (Function.update x i 0) w)) (x i) 0
  have h2 : hsNormSq (cut i X) = 4 * ∑ x, if x i = 0 then G (Function.update x i 0) else 0 := by
    unfold hsNormSq
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x i = 0
    · rw [ite_eq_left hx, update_zero_of_eq hx, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y i = 0
      · rw [cut_apply, ite_eq_left hx, ite_eq_left hy, ite_eq_left hy, update_zero_of_eq hy]
        simp only [one_mul, mul_one, Complex.normSq_mul]
        norm_num [Complex.normSq_apply]
      · rw [cut_apply, ite_eq_right hy, ite_eq_right hy]
        simp
    · rw [ite_eq_right hx, mul_zero]
      refine sum_eq_zero fun y _ => ?_
      rw [cut_apply, ite_eq_right hx]
      simp
  rw [h2, h1, sum_update_zero i G]
  ring

/-- The purity bound `Tr ρ² ≤ (Tr ρ) ²` for positive semidefinite matrices. -/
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

/-- **The reduced state on `n - |R|` qubits has purity at most one**: a positive semidefinite
operator `X` fixed by the twirl of every qubit of `R`, that is `X = (I / 2 ^ |R|) ⊗ Y`, has
`‖X‖² = ‖Y‖² / 2 ^ |R| ≤ (Tr X) ² / 2 ^ |R|`. -/
theorem hsNormSq_le_of_forall_twirl (R : Finset ι) :
    ∀ X : Op ι, X.PosSemidef → (∀ i ∈ R, twirl i X = X) →
      hsNormSq X ≤ X.trace.re ^ 2 / 2 ^ R.card := by
  induction R using Finset.induction_on with
  | empty =>
    intro X hX _
    simpa using hsNormSq_le_sq_trace hX
  | insert i R hi ih =>
    intro X hX hR
    have hXi := hR i (mem_insert_self i R)
    have h := ih (cut i X) (posSemidef_cut i hX) fun j hj => by
      rw [twirl_cut (by rintro rfl; exact hi hj), hR j (mem_insert_of_mem hj)]
    rw [hsNormSq_cut hXi, trace_cut hXi] at h
    rw [card_insert_of_notMem hi, pow_succ (2 : ℝ) R.card]
    have h2 : (0 : ℝ) < 2 ^ R.card := by positivity
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ h2] at h
    calc hsNormSq X * (2 ^ R.card * 2) = 2 * hsNormSq X * 2 ^ R.card := by ring
      _ ≤ _ := h

/-- The local norm of a state on the qubits `V` is at most `2 ^ |V| / 2 ^ n`. -/
theorem localNormSq_le_of_state {ρ : Op ι} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (V : Finset ι) : localNormSq V ρ ≤ 1 / 2 ^ Vᶜ.card := by
  have h := hsNormSq_le_of_forall_twirl Vᶜ (twirlSet Vᶜ ρ) (posSemidef_twirlSet _ hρ)
    fun i hi => twirl_twirlSet_of_mem hi ρ
  rwa [trace_twirlSet, htr, Complex.one_re, one_pow] at h

/-- For positive semidefinite `A` and `B`, `‖A - B‖² ≤ ‖A‖² + ‖B‖²`, since `Tr (A B) ≥ 0`. -/
theorem hsNormSq_sub_le_add {α : Type} [Fintype α] {A B : Matrix α α ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : hsNormSq (A - B) ≤ hsNormSq A + hsNormSq B := by
  have hcross : ∑ x, ∑ y, (A x y * (starRingEnd ℂ) (B x y)).re = (A * B).trace.re := by
    simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← hB.isHermitian.apply y x, Complex.star_def]
  have h := hA.re_trace_mul_nonneg hB
  calc hsNormSq (A - B) = hsNormSq A + hsNormSq B -
        2 * ∑ x, ∑ y, (A x y * (starRingEnd ℂ) (B x y)).re := by
        simp only [hsNormSq, Matrix.sub_apply, Complex.normSq_sub, sum_sub_distrib,
          sum_add_distrib, mul_sum]
    _ ≤ _ := by rw [hcross]; linarith

end Purity

/-! ## The threshold theorem of Kempe, Regev, Unger and de Wolf -/

section Threshold

/-- **The circuit model** of Kempe, Regev, Unger and de Wolf with every gate noisy: at level `t`
every qubit is depolarized with strength `q` (each input wire of each gate is replaced by the
maximally mixed state with probability `q`), then the layer `W t` of gates acts. -/
noncomputable def noisyRun (q : ℝ) (W : ℕ → Op ι) (ρ : Op ι) : ℕ → Op ι
  | 0 => ρ
  | t + 1 => W t * depolSet q univ (noisyRun q W ρ t) * (W t)ᴴ

@[simp] theorem noisyRun_zero (q : ℝ) (W : ℕ → Op ι) (ρ : Op ι) : noisyRun q W ρ 0 = ρ := rfl

/-- The difference of two runs evolves linearly. -/
theorem noisyRun_sub_succ (q : ℝ) (W : ℕ → Op ι) (ρ σ : Op ι) (t : ℕ) :
    noisyRun q W ρ (t + 1) - noisyRun q W σ (t + 1) =
      W t * depolSet q univ (noisyRun q W ρ t - noisyRun q W σ t) * (W t)ᴴ := by
  simp only [noisyRun]
  rw [map_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem trace_noisyRun_sub (q : ℝ) {W : ℕ → Op ι} (hWu : ∀ t, (W t)ᴴ * W t = 1) {ρ σ : Op ι}
    (htr : ρ.trace = σ.trace) :
    ∀ t, (noisyRun q W ρ t - noisyRun q W σ t).trace = 0
  | 0 => by rw [noisyRun_zero, noisyRun_zero, trace_sub, htr, sub_self]
  | t + 1 => by
    rw [noisyRun_sub_succ, trace_unitary_conj (hWu t), trace_depolSet,
      trace_noisyRun_sub q hWu htr t]

/-- **Lemma 7 of Kempe, Regev, Unger and de Wolf.** If every layer has norm light cone factor
`k` (for instance gates on at most `k` qubits) and `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ` with `θ ≤ 1`,
then for any two input states and every set `V` of qubits, the part on `V` of the difference of
the two states after `t` levels satisfies `L_V(ρ_t - σ_t) ≤ 2 · 2 ^ |V| θ ^ t / 2 ^ n`; in the
Pauli normalization of the paper, `∑_{S ∈ P^V} δ̂_V(S) ^ 2 ≤ 2 · 2 ^ |V| θ ^ t`.

Proof: enlarge `V` to the set `B` of at most `k |V|` qubits of its light cone, which the layer
preserves; the noise splits `L_B` into `∑_{a ⊆ B} μ^(2|a|) (1 - μ²)^(|B|-|a|) L_a` with
`μ = 1 - q`; by induction this is at most
`(2 / 2 ^ n) θ ^ t ∑_a (2 μ²)^|a| (1 - μ²)^(|B|-|a|) = (2 / 2 ^ n) θ ^ t (1 + μ²)^|B|`, and
`(1 + μ²) ^ (k |V|) ≤ (2 θ) ^ |V| ≤ 2 ^ |V| θ`. -/
theorem localNormSq_noisyRun_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} {θ : ℝ}
    (hθ1 : θ ≤ 1) (hkθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {W : ℕ → Op ι}
    (hWu : ∀ t, (W t)ᴴ * W t = 1) (hW : ∀ t, HasNormLightCone k (W t))
    {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) (V : Finset ι) :
    localNormSq V (noisyRun q W ρ t - noisyRun q W σ t) ≤
      2 / 2 ^ Fintype.card ι * 2 ^ V.card * θ ^ t := by
  set m : ℝ := (1 - q) ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg _
  have hm1 : m ≤ 1 := by rw [hm]; nlinarith
  have hθ0 : 0 ≤ θ := by
    have : 0 < (1 + m) ^ k := by positivity
    linarith
  set c : ℝ := 2 / 2 ^ Fintype.card ι with hc
  have hc0 : 0 ≤ c := by positivity
  induction t generalizing V with
  | zero =>
    simp only [noisyRun_zero, pow_zero, mul_one]
    have hsplit : (2 : ℝ) ^ Fintype.card ι = 2 ^ Vᶜ.card * 2 ^ V.card := by
      rw [← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ V)]
    calc localNormSq V (ρ - σ) ≤ localNormSq V ρ + localNormSq V σ := by
          unfold localNormSq
          rw [map_sub]
          exact hsNormSq_sub_le_add (posSemidef_twirlSet _ hρ) (posSemidef_twirlSet _ hσ)
      _ ≤ 1 / 2 ^ Vᶜ.card + 1 / 2 ^ Vᶜ.card :=
          add_le_add (localNormSq_le_of_state hρ hρ1 V) (localNormSq_le_of_state hσ hσ1 V)
      _ = c * 2 ^ V.card := by
          rw [hc, hsplit]
          field_simp
          ring
  | succ t ih =>
    rw [noisyRun_sub_succ]
    set δ := noisyRun q W ρ t - noisyRun q W σ t
    by_cases hV : V = ∅
    · subst hV
      have htr : (W t * depolSet q univ δ * (W t)ᴴ).trace = 0 := by
        rw [← noisyRun_sub_succ]
        exact trace_noisyRun_sub q hWu (hρ1.trans hσ1.symm) _
      rw [localNormSq_empty htr]
      positivity
    obtain ⟨B, hVB, hBcard, hBW⟩ := hW t V
    have hVcard : V.card ≠ 0 := by
      rw [Ne, card_eq_zero]
      exact hV
    calc localNormSq V (W t * depolSet q univ δ * (W t)ᴴ)
        ≤ localNormSq B (W t * depolSet q univ δ * (W t)ᴴ) := localNormSq_mono hVB _
      _ = ∑ a ∈ B.powerset, m ^ a.card * (1 - m) ^ (B.card - a.card) * localNormSq a δ := by
          rw [hBW, localNormSq_depolSet_univ]
      _ ≤ ∑ a ∈ B.powerset, m ^ a.card * (1 - m) ^ (B.card - a.card) * (c * 2 ^ a.card * θ ^ t) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a)
            (mul_nonneg (pow_nonneg hm0 _) (pow_nonneg (by linarith) _))
      _ = c * θ ^ t * (1 + m) ^ B.card := by
          rw [show 1 + m = 2 * m + (1 - m) by ring, ← sum_pow_mul_eq_add_pow, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_pow]
          ring
      _ ≤ c * θ ^ t * ((1 + m) ^ k) ^ V.card := by
          rw [← pow_mul]
          gcongr
          · linarith
      _ ≤ c * θ ^ t * (2 * θ) ^ V.card := by gcongr
      _ = c * 2 ^ V.card * θ ^ t * θ ^ V.card := by rw [mul_pow]; ring
      _ ≤ c * 2 ^ V.card * θ ^ t * θ := by
          gcongr
          exact pow_le_of_le_one hθ0 hθ1 hVcard
      _ = c * 2 ^ V.card * θ ^ (t + 1) := by ring

/-- Cauchy-Schwarz for the trace pairing: `|Tr (A B)|² ≤ ‖A‖² ‖B‖²`. -/
theorem normSq_trace_mul_le {α : Type} [Fintype α] (A B : Matrix α α ℂ) :
    Complex.normSq (A * B).trace ≤ hsNormSq A * hsNormSq B := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [trace, diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (le_of_eq (sum_congr rfl fun y _ => norm_mul _ _)))
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun p : α × α => ‖A p.1 p.2‖) fun p => ‖B p.2 p.1‖
  have hA : ∑ p : α × α, ‖A p.1 p.2‖ ^ 2 = hsNormSq A := by
    rw [Fintype.sum_prod_type]
    simp [hsNormSq, Complex.normSq_eq_norm_sq]
  have hB : ∑ p : α × α, ‖B p.2 p.1‖ ^ 2 = hsNormSq B := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [hsNormSq, Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_eq_norm_sq, ← hA, ← hB]
  calc ‖(A * B).trace‖ ^ 2 ≤ (∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := by gcongr
    _ ≤ _ := h2

/-- An effect on `n` qubits has `‖M‖² = Tr M² ≤ Tr M ≤ 2 ^ n`. -/
theorem hsNormSq_le_of_isEffect {M : Op ι} (hE : IsEffect M) :
    hsNormSq M ≤ 2 ^ Fintype.card ι := by
  have h1 := hE.1.re_trace_mul_nonneg hE.2
  have h2 := hE.2.trace_nonneg
  have hH : Mᴴ = M := hE.1.isHermitian.eq
  have h4 : hsNormSq M = (M * M).trace.re := by
    have := ofReal_hsNormSq M
    rw [hH] at this
    rw [← this, Complex.ofReal_re]
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at h1
  rw [trace_sub, trace_one, card_basis] at h2
  have h5 := (Complex.le_def.1 h2).1
  simp only [Complex.zero_re, Complex.sub_re] at h5
  have h6 : ((2 ^ Fintype.card ι : ℕ) : ℂ).re = 2 ^ Fintype.card ι := by
    rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) = ((2 ^ Fintype.card ι : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [h6] at h5
  linarith

/-- **The theorem of Kempe, Regev, Unger and de Wolf** (Theorem 1, for circuits of noisy
gates). In a circuit of `t` levels, each consisting of depolarizing noise of strength `q` on
every qubit followed by a layer of gates with norm light cone factor `k` (gates on at most `k`
qubits), let `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ` with `θ ≤ 1`. For any two input states and any test
`M` on a set `S` of output qubits, the probabilities of `M` differ by at most
`√(2 ^ (|S| + 1) θ ^ t)`: once `(1 + (1 - q) ^ 2) ^ k < 2`, that is
`q > 1 - √(2 ^ (1 / k) - 1)` (`one_add_sq_pow_lt_two_iff`), the output of a circuit of depth
`O(log (1 / ε))` on a bounded number of output qubits is `ε`-independent of its input. -/
theorem sq_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} {θ : ℝ}
    (hθ1 : θ ≤ 1) (hkθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {W : ℕ → Op ι}
    (hWu : ∀ t, (W t)ᴴ * W t = 1) (hW : ∀ t, HasNormLightCone k (W t))
    {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) {S : Finset ι} {M : Op ι} (hM : IsLocal S M)
    (hE : IsEffect M) :
    (((M * noisyRun q W ρ t).trace).re - ((M * noisyRun q W σ t).trace).re) ^ 2 ≤
      2 ^ (S.card + 1) * θ ^ t := by
  set δ := noisyRun q W ρ t - noisyRun q W σ t
  have hloc : (M * δ).trace = (M * twirlSet Sᶜ δ).trace := by
    rw [trace_mul_twirlSet, twirlSet_eq_self fun i hi => hM i (mem_compl.1 hi)]
  have hL := localNormSq_noisyRun_sub_le hq0 hq1 hθ1 hkθ hWu hW hρ hσ hρ1 hσ1 t S
  have hN := hsNormSq_le_of_isEffect hE
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  calc ((M * δ).trace.re) ^ 2 ≤ Complex.normSq (M * δ).trace := by
          rw [Complex.normSq_apply]
          nlinarith [sq_nonneg (M * δ).trace.im]
    _ ≤ hsNormSq M * localNormSq S δ := by rw [hloc]; exact normSq_trace_mul_le _ _
    _ ≤ 2 ^ Fintype.card ι * (2 / 2 ^ Fintype.card ι * 2 ^ S.card * θ ^ t) :=
        mul_le_mul hN hL (localNormSq_nonneg _ _) hpos.le
    _ = 2 ^ (S.card + 1) * θ ^ t := by
        field_simp
        ring

/-- **The theorem for layers of `k`-qubit gates.** At level `t` the gates `V t b` act on the
blocks `b` of a partition `blk t` of the qubits into blocks of at most `k` qubits; every qubit is
depolarized with strength `q` before each level. With `(1 + (1 - q) ^ 2) ^ k ≤ 2 θ` and
`θ ≤ 1`, any test on the output qubits `S` sees any two inputs with probabilities whose squared
difference is at most `2 ^ (|S| + 1) θ ^ t`. -/
theorem sq_sub_le_of_layers {β : Type} [DecidableEq β] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1) (hkθ : (1 + (1 - q) ^ 2) ^ k ≤ 2 * θ) {blk : ℕ → ι → β}
    (hk : ∀ t b, (blockSet (blk t) b).card ≤ k) {V : ℕ → β → Op ι}
    (hV : ∀ t b, IsLocal (blockSet (blk t) b) (V t b)) (hVu : ∀ t b, (V t b)ᴴ * V t b = 1)
    (L : ℕ → List β) {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (t : ℕ) {S : Finset ι} {M : Op ι}
    (hM : IsLocal S M) (hE : IsEffect M) :
    (((M * noisyRun q (fun t => ((L t).map (V t)).prod) ρ t).trace).re -
        ((M * noisyRun q (fun t => ((L t).map (V t)).prod) σ t).trace).re) ^ 2 ≤
      2 ^ (S.card + 1) * θ ^ t :=
  sq_sub_le hq0 hq1 hθ1 hkθ (fun t => conjTranspose_mul_self_prod (hVu t) (L t))
    (fun t => hasNormLightCone_layer (hk t) (hV t) (hVu t) (L t)) hρ hσ hρ1 hσ1 t hM hE

end Threshold

/-! ## The value of the bound -/

section Constants

/-- **The noise rate of Kempe, Regev, Unger and de Wolf**: for `k`-qubit gates,
`(1 + (1 - q) ^ 2) ^ k < 2` exactly when `q > 1 - √(2 ^ (1 / k) - 1)`. -/
theorem one_add_sq_pow_lt_two_iff {q : ℝ} (hq1 : q ≤ 1) {k : ℕ} (hk : 0 < k) :
    (1 + (1 - q) ^ 2) ^ k < 2 ↔ 1 - √(2 ^ ((k : ℝ)⁻¹) - 1) < q := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.lt_rpow_inv_iff_of_pos (by positivity) (by norm_num) hk',
    sub_lt_comm, Real.lt_sqrt (by linarith)]
  constructor <;> intro h <;> linarith

/-- For two-qubit gates the bound is `q > 1 - √(√2 - 1) ≈ 35.7%`: every `q ≥ 0.357` works. -/
theorem one_add_sq_sq_lt_two {q : ℝ} (hq : 357 / 1000 ≤ q) (hq1 : q ≤ 1) :
    (1 + (1 - q) ^ 2) ^ 2 < 2 := by
  have hx0 : 0 ≤ 1 - q := by linarith
  have hx : 1 - q ≤ 643 / 1000 := by linarith
  calc (1 + (1 - q) ^ 2) ^ 2 ≤ (1 + (643 / 1000 : ℝ) ^ 2) ^ 2 := by gcongr
    _ < 2 := by norm_num

/-- **The bound behaves like `1 - Θ(1 / √k)`**: `k (1 - q) ^ 2 < log 2` suffices, since
`(1 + x) ^ k ≤ exp (k x)`. -/
theorem one_add_sq_pow_lt_two_of_mul_sq_lt_log_two {q : ℝ} {k : ℕ}
    (h : k * (1 - q) ^ 2 < Real.log 2) : (1 + (1 - q) ^ 2) ^ k < 2 := by
  calc (1 + (1 - q) ^ 2) ^ k ≤ Real.exp ((1 - q) ^ 2) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp ((1 - q) ^ 2)]
    _ = Real.exp (k * (1 - q) ^ 2) := (Real.exp_natCast_mul k _).symm
    _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 h
    _ = 2 := Real.exp_log two_pos

/-- **The bound improves Razborov's**: whenever Razborov's condition `k (1 - q) < 1` holds
(`UpperBounds.abs_sub_le_card_mul_pow`), so does `(1 + (1 - q) ^ 2) ^ k < 2`. -/
theorem one_add_sq_pow_lt_two_of_mul_lt_one {q : ℝ} (hq1 : q ≤ 1) {k : ℕ} (hk : 0 < k)
    (h : k * (1 - q) < 1) : (1 + (1 - q) ^ 2) ^ k < 2 := by
  set x := 1 - q with hx
  have hx0 : 0 ≤ x := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : x < 1 := by nlinarith
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp only [pow_one]
    nlinarith
  · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    set a := x ^ 2 with ha
    have ha0 : 0 ≤ a := sq_nonneg x
    have ha1 : a ≤ 1 := by rw [ha]; nlinarith
    have hka : k * a < 1 / 2 := by
      have h1 : k * a ≤ x := by rw [ha]; nlinarith
      have h2 : x < 1 / 2 := by nlinarith
      linarith
    have hb : 1 - k * a ≤ (1 - a) ^ k := by
      have := one_add_mul_le_pow (a := -a) (by linarith) k
      simpa [sub_eq_add_neg] using this
    have hprod : (1 + a) ^ k * (1 - a) ^ k ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hpos : 0 < (1 + a) ^ k := by positivity
    have : (1 + a) ^ k * (1 - k * a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb hpos.le).trans hprod
    nlinarith

/-- For two-qubit gates at `q = 2 / 5` Razborov's condition fails (`2 (1 - q) = 6 / 5 > 1`)
while the condition of Kempe, Regev, Unger and de Wolf holds. -/
theorem two_mul_one_sub_gt_one_and_one_add_sq_sq_lt_two :
    1 < (2 : ℝ) * (1 - 2 / 5) ∧ (1 + (1 - 2 / 5 : ℝ) ^ 2) ^ 2 < 2 := by
  norm_num

/-- **Logarithmic depth forgets the input.** If `(1 + (1 - q) ^ 2) ^ k < 2`, then for every
`ε > 0` there is a depth `T` beyond which no test on the output qubits `S` distinguishes any two
inputs: the squared difference of the probabilities is at most `ε`. -/
theorem exists_sq_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    (hk2 : (1 + (1 - q) ^ 2) ^ k < 2) {W : ℕ → Op ι}
    (hWu : ∀ t, (W t)ᴴ * W t = 1) (hW : ∀ t, HasNormLightCone k (W t))
    {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) {S : Finset ι} {M : Op ι} (hM : IsLocal S M) (hE : IsEffect M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t, T ≤ t →
      (((M * noisyRun q W ρ t).trace).re - ((M * noisyRun q W σ t).trace).re) ^ 2 ≤ ε := by
  set θ := (1 + (1 - q) ^ 2) ^ k / 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hC : (0 : ℝ) < 2 ^ (S.card + 1) := by positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hθ1
  refine ⟨T, fun t ht => ?_⟩
  refine (sq_sub_le hq0 hq1 hθ1.le (by rw [hθ]; ring_nf; rfl) hWu hW hρ hσ hρ1 hσ1 t hM
    hE).trans ?_
  calc 2 ^ (S.card + 1) * θ ^ t ≤ 2 ^ (S.card + 1) * θ ^ T :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le ht) hC.le
    _ ≤ 2 ^ (S.card + 1) * (ε / 2 ^ (S.card + 1)) := by gcongr
    _ = ε := by field_simp

end Constants

end KRUW
