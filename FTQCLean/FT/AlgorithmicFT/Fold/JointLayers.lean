/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.JointSurface
import FTQCLean.FT.AlgorithmicFT.Fold.Gates
import FTQCLean.FT.AlgorithmicFT.Decoder.StabStages

/-!
# Concrete layers of joint-frame circuits

Zhou et al., arXiv:2406.17653v2, Definition of the transversal realization and of the
surface-code realization; SI Theorems 10 and 11. The joint-frame circuits of
`FT/AlgorithmicFT/Fold/Joint.lean` carry four layer hypotheses: the gates act on the fold
coordinates by the layer matrix (`hlay`), the layer matrices square to `1` (`hinv`), every product
of checks is carried to a product of checks with sign `+1` (`hstab`), and the layer matrices have
row and column weight `≤ 2`. Here the layers are written out and all four are proved.

## The layers

* transversal `CNOT` from block `c` to block `t`: `CNOT` on every position (`cnotLayerGates`);
* fold `H` on block `b`: `H` on every qubit of the block, then the `SWAP` of every pair
  `{q, σ q}`, each as three `CNOT`s (`foldHGates`, `swapGates`);
* fold `S` on block `b`: `S` on the fixed qubits with `sgn = true`, `S† = S³` on those with
  `sgn = false`, `CZ` on every pair `{q, σ q}` (`foldSGatesB`).

The data `σ`, the chosen qubit of each pair and `sgn` form a `FoldCode`. On the surface code
(`surfaceFoldCode`) `sgn` is `S` on the diagonal of the first sublattice and `S†` on the diagonal
of the second, as in the source.

## Main results

* `AFT.JointCircuit.apply_checkOp_of_unit_phase`: for a fold-symmetric CSS code, `hstab` follows
  from `hlay`, `hinv` and the triviality of the phase of the image of each single check.
* `AFT.FoldCode.hlay_layer`, `AFT.JLayer.lay_mul_self`, `AFT.JLayer.lay_rowWeightLe`,
  `AFT.JLayer.lay_colWeightLe`, `AFT.FoldCode.phase_apply_unit`: the layer hypotheses for each
  layer, generically for fold-symmetric codes (the fold-`S` sign under `FoldCode.SignOK`).
* `AFT.FoldCode.circuit`, `AFT.FoldCode.circuit_detOK`, `AFT.FoldCode.circuit_tvDist_born_le`:
  the joint-frame circuit of any sequence of layers, its deterministic detectors and SI Theorem 10.
* `AFT.surfaceFoldCode_signOK`; `AFT.FoldCode.surface_tvDist_born_le` and
  `AFT.FoldCode.surface_tvDist_commit_born_le`: on `surfaceCode m`, for every sequence of layers,
  the bound `|faults| / (72 e) · (p/p₀)^{(m+1)/2}` and its staged form with no layer hypothesis.
* `AFT.foldSGates_surface_xCheck_neg`: the library's earlier fold `S` (`AFT.foldSGates`, `S` on
  every fixed qubit) carries an `X` check of `surfaceCode (m + 1)` to `-1` times a product of
  checks: a defect of that definition, not of the source.
* `AFT.tvDist_feedForward_le`: the conditioning step for feed-forward circuits.

**Scope restriction (noise model, final logical measurements):** the noise model is that of
`FT/AlgorithmicFT/Fold/Joint.lean` (single-qubit faults between layers, pivot readout errors, ideal
syndrome extraction); faults inside a layer are not modelled. All logical measurements are in the
final round; feed-forward enters only through `tvDist_feedForward_le`, whose branch-wise bound is a
hypothesis. Documented in `docs/paper-gaps/zhou24_aft_frame_model.tex` and
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

namespace AFT

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : JointCircuit B ι κ Lg)

omit [DecidableEq κ] in
/-- **The symplectic vector of a carried check product** (Zhou et al., arXiv:2406.17653v2, SI
Section *Algorithmic fault tolerance*): a list of gates acting on the fold coordinates by an
involution `A` carries the product of the checks with coefficients `K` to an operator whose
symplectic vector is that of the product with coefficients `Aᵀ K`. -/
theorem toSymp_apply_checkOp (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1) (K : Matrix (Fin B × Bool) κ F2) :
    (CliffordCircuit.apply g (C.checkOp K)).toSymp = C.checkSymp (Aᵀ * K) := by
  refine C.eq_of_form_foldSymp fun W => ?_
  have h1 := PauliAut.form_toSymp_apply (CliffordCircuit.toPauliAut g)
    (GenPauli.ofSymp (foldSymp C.σ (A * W))) (C.checkOp K)
  rw [CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply, hlay,
    ← Matrix.mul_assoc, hinv, Matrix.one_mul, GenPauli.toSymp_ofSymp, checkOp,
    GenPauli.toSymp_ofSymp, form_foldSymp_checkSymp] at h1
  rw [show C.checkOp K = ofSymp (C.checkSymp K) from rfl, h1, form_foldSymp_checkSymp,
    trace_mul_transpose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- A carried check product with trivial phase is the check product of `Aᵀ K`. (2406.17653 SI
§B) -/
theorem apply_checkOp_of_phase (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1) (K : Matrix (Fin B × Bool) κ F2)
    (hph : (CliffordCircuit.apply g (C.checkOp K)).phase = 0) :
    CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K) := by
  have h := C.toSymp_apply_checkOp g A hlay hinv K
  ext1
  · exact congrArg Symp.x h
  · exact congrArg Symp.z h
  · exact hph

/-- A list of gates acts multiplicatively. (2406.17653 SI §B) -/
theorem apply_mul (g : List (CliffordGate (Fin B × ι))) (P Q : Pauli (Fin B × ι)) :
    CliffordCircuit.apply g (P * Q) = CliffordCircuit.apply g P * CliffordCircuit.apply g Q := by
  rw [← CliffordCircuit.toPauliAut_apply, ← CliffordCircuit.toPauliAut_apply,
    ← CliffordCircuit.toPauliAut_apply, map_mul]

/-- A list of gates fixes the identity. (2406.17653 SI §B) -/
theorem apply_one (g : List (CliffordGate (Fin B × ι))) :
    CliffordCircuit.apply g (1 : Pauli (Fin B × ι)) = 1 := by
  rw [← CliffordCircuit.toPauliAut_apply, map_one]

/-- Every coefficient matrix is the sum of its entries times the unit matrices. (2406.17653 SI
§B) -/
theorem sum_smul_unitK (K : Matrix (Fin B × Bool) κ F2) :
    ∑ x : (Fin B × Bool) × κ, K x.1 x.2 • unitK x.1 x.2 = K := by
  ext v j
  rw [Matrix.sum_apply, Finset.sum_eq_single (v, j)]
  · simp [unitK]
  · rintro ⟨v', j'⟩ - h
    have : ¬ (v = v' ∧ j = j') := fun hh => h (by rw [hh.1, hh.2])
    simp [unitK, this]
  · simp

/-- **Carried check products from carried checks** (Zhou et al., arXiv:2406.17653v2, SI Section
*Algorithmic fault tolerance*): for a fold-symmetric CSS code, a list of gates acting on the fold
coordinates by an involution `A` carries every product of checks to the product of checks with
coefficients `Aᵀ K`, with trivial phase, as soon as it carries every single check to an operator
with trivial phase. -/
theorem apply_checkOp_of_unit_phase (hC : C.IsCSS) (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1)
    (hph : ∀ v j, (CliffordCircuit.apply g (C.checkOp (unitK v j))).phase = 0)
    (K : Matrix (Fin B × Bool) κ F2) :
    CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K) := by
  rw [← sum_smul_unitK K]
  refine Finset.sum_induction _
    (fun K => CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K)) ?_ ?_ ?_
  · intro K K' h h'
    rw [← C.checkOp_mul hC, apply_mul, h, h', C.checkOp_mul hC, Matrix.mul_add]
  · rw [checkOp_zero, apply_one, Matrix.mul_zero, checkOp_zero]
  · rintro ⟨v, j⟩ -
    rcases F2.eq_zero_or_eq_one (K v j) with h | h
    · rw [h, zero_smul, checkOp_zero, apply_one, Matrix.mul_zero, checkOp_zero]
    · rw [h, one_smul]
      exact C.apply_checkOp_of_phase g A hlay hinv _ (hph v j)

end JointCircuit

/-! ### The layers and their block matrices -/

/-- **The transversal layers of a joint-frame circuit** (Zhou et al., arXiv:2406.17653v2,
transversal and surface-code realizations): transversal `CNOT` from block `c` to block `t`, fold
`H` on block `b` (transversal `H` followed by the reflection), fold `S` on block `b`. -/
inductive JLayer (B : ℕ) where
  /-- Transversal `CNOT` with control block `c` and target block `t`. -/
  | cnot (c t : Fin B) (h : c ≠ t) : JLayer B
  /-- Fold `H` on block `b`. -/
  | foldH (b : Fin B) : JLayer B
  /-- Fold `S` on block `b`. -/
  | foldS (b : Fin B) : JLayer B

namespace JLayer

variable {B : ℕ}

/-- **The action of a layer on the fold coordinates** (module docstring of
`FT/AlgorithmicFT/Fold/Joint.lean`): `CNOT` from `c` to `t` adds `V (c, false)` to `V (t, false)`
and `V (t, true)` to `V (c, true)`; fold `H` on `b` exchanges `V (b, false)` and `V (b, true)`; fold
`S` on `b` adds `V (b, false)` to `V (b, true)`. (2406.17653, transversal and surface-code
realizations) -/
def act {α : Type*} : JLayer B → Matrix (Fin B × Bool) α F2 → Matrix (Fin B × Bool) α F2
  | cnot c t _, V => Matrix.of fun v q => V v q + (if v = (t, false) then V (c, false) q else 0) +
      (if v = (c, true) then V (t, true) q else 0)
  | foldH b, V => Matrix.of fun v q => if v.1 = b then V (b, !v.2) q else V v q
  | foldS b, V => Matrix.of fun v q => V v q + if v = (b, true) then V (b, false) q else 0

/-- **The block matrix of a layer** on the virtual blocks: its action on the identity.
(2406.17653, transversal and surface-code realizations) -/
def lay (L : JLayer B) : Matrix (Fin B × Bool) (Fin B × Bool) F2 :=
  L.act 1

/-- The block matrix acts by `act`. (2406.17653 SI §B) -/
theorem lay_mul {α : Type*} (L : JLayer B) (V : Matrix (Fin B × Bool) α F2) :
    L.lay * V = L.act V := by
  ext v q
  cases L with
  | cnot c t h =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Matrix.one_apply, one_mul]
    simp
  | foldH b =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, ite_mul, Matrix.one_apply, one_mul,
      zero_mul]
    split_ifs <;> simp
  | foldS b =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Matrix.one_apply, one_mul]
    simp

/-- The action of a layer is an involution. (2406.17653 SI §B) -/
theorem act_act {α : Type*} (L : JLayer B) (V : Matrix (Fin B × Bool) α F2) :
    L.act (L.act V) = V := by
  ext v q
  cases L with
  | cnot c t h =>
    have h1 : ((t, false) : Fin B × Bool) ≠ (c, true) := by simp
    have h2 : ((c, false) : Fin B × Bool) ≠ (t, false) := by simp [h]
    have h3 : ((c, false) : Fin B × Bool) ≠ (c, true) := by simp
    have h4 : ((t, true) : Fin B × Bool) ≠ (t, false) := by simp
    have h5 : ((t, true) : Fin B × Bool) ≠ (c, true) := by simp [Ne.symm h]
    simp only [act, Matrix.of_apply, h2, h3, h4, h5, ite_false, add_zero]
    by_cases hv : v = (t, false)
    · subst hv; simp [h1, add_assoc, CharTwo.add_self_eq_zero]
    · by_cases hv' : v = (c, true)
      · subst hv'; simp [add_assoc, CharTwo.add_self_eq_zero]
      · simp [hv, hv']
  | foldH b =>
    obtain ⟨b', s⟩ := v
    simp only [act, Matrix.of_apply]
    by_cases hv : b' = b
    · subst hv; simp
    · simp [hv]
  | foldS b =>
    simp only [act, Matrix.of_apply]
    by_cases hv : v = (b, true)
    · subst hv; simp [add_assoc, CharTwo.add_self_eq_zero]
    · simp [hv]

/-- **The block matrix of a layer squares to the identity.** (2406.17653 SI §B) -/
theorem lay_mul_self (L : JLayer B) : L.lay * L.lay = 1 := by
  rw [lay_mul, lay, act_act]

/-- A vector supported in two given coordinates has Hamming weight at most `2`.
(2406.17653, transversal and surface-code realizations) -/
theorem hammingNorm_le_two {β : Type*} [Fintype β] (x : β → F2) (a b : β)
    (h : ∀ i, x i ≠ 0 → i = a ∨ i = b) : hammingNorm x ≤ 2 := by
  classical
  unfold hammingNorm
  calc #(univ.filter fun i => x i ≠ 0) ≤ #({a, b} : Finset β) :=
        Finset.card_le_card fun i hi => by
          rcases h i (Finset.mem_filter.1 hi).2 with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

/-- **The block matrix of a layer has row weight at most `2`.** (2406.17653 SI §B) -/
theorem lay_rowWeightLe (L : JLayer B) : L.lay.RowWeightLe 2 := by
  intro v
  cases L with
  | cnot c t h =>
    refine hammingNorm_le_two _ v (if v = (t, false) then (c, false) else (t, true)) fun w hw => ?_
    simp only [Matrix.row, lay, act, Matrix.of_apply, Matrix.one_apply] at hw
    by_cases h1 : v = w
    · exact Or.inl h1.symm
    · right
      by_cases h2 : v = (t, false)
      · subst h2
        simp only [h1, ite_true, ite_false, zero_add] at hw
        have : (c, false) = w := by by_contra hc; simp [hc] at hw
        simp [this]
      · simp only [h1, h2, ite_false, zero_add] at hw
        by_cases h3 : v = (c, true)
        · subst h3
          have : (t, true) = w := by by_contra hc; simp [hc] at hw
          simp [this]
        · simp [h3] at hw
  | foldH b =>
    refine hammingNorm_le_two _ (if v.1 = b then (b, !v.2) else v) v fun w hw => ?_
    simp only [Matrix.row, lay, act, Matrix.of_apply, Matrix.one_apply] at hw
    left
    split_ifs at hw ⊢ with h1 h2 h2 <;> first | exact h2.symm | exact absurd rfl hw
  | foldS b =>
    refine hammingNorm_le_two _ v (b, false) fun w hw => ?_
    simp only [Matrix.row, lay, act, Matrix.of_apply, Matrix.one_apply] at hw
    by_cases h1 : v = w
    · exact Or.inl h1.symm
    · right
      simp only [h1, ite_false, zero_add] at hw
      by_cases h2 : v = (b, true)
      · subst h2
        by_contra hc
        simp [Ne.symm hc] at hw
      · simp [h2] at hw

/-- **The block matrix of a layer has column weight at most `2`.** (2406.17653 SI §B) -/
theorem lay_colWeightLe (L : JLayer B) : L.lay.ColWeightLe 2 := by
  intro w
  cases L with
  | cnot c t h =>
    refine hammingNorm_le_two _ w (if w = (c, false) then (t, false) else (c, true))
      fun v hv => ?_
    simp only [Matrix.col, Matrix.transpose_apply, lay, act, Matrix.of_apply, Matrix.one_apply]
      at hv
    by_cases h1 : v = w
    · exact Or.inl h1
    · right
      by_cases h2 : v = (t, false)
      · subst h2
        simp only [h1, ite_false, zero_add, ite_true] at hv
        have : (c, false) = w := by by_contra hc; simp [hc] at hv
        simp [← this]
      · simp only [h1, h2, ite_false, zero_add] at hv
        by_cases h3 : v = (c, true)
        · subst h3
          have : (t, true) = w := by by_contra hc; simp [hc] at hv
          simp [← this]
        · simp [h3] at hv
  | foldH b =>
    refine hammingNorm_le_two _ (if w.1 = b then (b, !w.2) else w) w fun v hv => ?_
    simp only [Matrix.col, Matrix.transpose_apply, lay, act, Matrix.of_apply, Matrix.one_apply]
      at hv
    left
    obtain ⟨b1, s1⟩ := v
    obtain ⟨b2, s2⟩ := w
    by_cases h1 : b1 = b
    · subst h1
      simp only [ite_true] at hv
      have : (b1, !s1) = (b2, s2) := by by_contra hc; simp [hc] at hv
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      simp
    · simp only [h1, ite_false] at hv
      have : (b1, s1) = (b2, s2) := by by_contra hc; simp [hc] at hv
      rw [this]
      simp only [Prod.mk.injEq] at this
      simp [← this.1, h1]
  | foldS b =>
    refine hammingNorm_le_two _ w (b, true) fun v hv => ?_
    simp only [Matrix.col, Matrix.transpose_apply, lay, act, Matrix.of_apply, Matrix.one_apply]
      at hv
    by_cases h1 : v = w
    · exact Or.inl h1
    · right
      simp only [h1, ite_false, zero_add] at hv
      by_contra h2
      simp [h2] at hv

end JLayer

/-! ### Phases of diagonal gates -/

section Diag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase contributed by a diagonal gate for `x` bits `x`: `S j` gives `i ^ (x j)`, `CZ a b`
gives `(-1) ^ (x a x b)`. (2406.17653, transversal and surface-code realizations) -/
def diagPh : CliffordGate ι → (ι → F2) → ZMod 4
  | .S j, x => ((x j).val : ZMod 4)
  | .CZ a b _, x => F2.toPhase (x a * x b)
  | _, _ => 0

/-- **The phase of a diagonal circuit** (Zhou et al., arXiv:2406.17653v2, fold-transversal `S`):
a list of `S` and `CZ` gates multiplies a Pauli operator by the phases of its gates, computed on
the `x` bits, which the gates do not change. -/
theorem apply_diagGates_phase (l : List (CliffordGate ι)) (hl : ∀ g ∈ l, IsDiag g)
    (P : Pauli ι) :
    (CliffordCircuit.apply l P).phase = P.phase + (l.map fun g => diagPh g P.x).sum := by
  induction l generalizing P with
  | nil => simp [CliffordCircuit.apply]
  | cons g l ih =>
    have hg := hl g (by simp)
    have h1 : CliffordCircuit.apply (g :: l) P = CliffordCircuit.apply l (g.apply P) := rfl
    have hgx : (g.apply P).x = P.x := by
      cases g <;> first | rfl | exact absurd hg id
    have hgp : (g.apply P).phase = P.phase + diagPh g P.x := by
      cases g <;> first | rfl | exact absurd hg id
    rw [h1, ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')), hgx, hgp, List.map_cons,
      List.sum_cons, add_assoc]

end Diag

/-! ### Fold-symmetric codes with the data of the fold gates -/

/-- **A fold-symmetric CSS code with the data of its fold gates** (Zhou et al.,
arXiv:2406.17653v2, surface-code realization): `Z` checks the rows of `H`, `X` checks the rows of
`H` composed with the involution `σ`, logical representatives `zLog` (and `zLog ∘ σ`), a readout
pivot of every check; `lo` picks one qubit of every pair `{q, σ q}`, `q ≠ σ q` (the control of
the `CZ` of fold `S` and of the `SWAP` of fold `H`); `sgn q` says whether fold `S` applies `S`
(`true`) or `S†` (`false`) on the fixed qubit `q`. -/
structure FoldCode (ι κ Lg : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The `Z` check matrix; the `X` checks are its rows composed with `σ`. -/
  H : Matrix κ ι F2
  /-- The fold involution of the qubits of a block. -/
  σ : ι ≃ ι
  /-- `σ` is an involution. -/
  hσ : ∀ q, σ (σ q) = q
  /-- The logical `Z̄` representatives. -/
  zLog : Matrix Lg ι F2
  /-- A pivot qubit of every check, for its readout error. -/
  piv : κ → ι
  /-- The pivot lies in the support of the check. -/
  hpiv : ∀ j, H j (piv j) = 1
  /-- The chosen qubit of every pair `{q, σ q}`. -/
  lo : ι → Bool
  /-- Exactly one qubit of each pair `{q, σ q}`, `q ≠ σ q`, is chosen. -/
  hlo : ∀ q, σ q ≠ q → lo (σ q) = !lo q
  /-- `S` (`true`) or `S†` (`false`) on each fixed qubit of `σ`. -/
  sgn : ι → Bool

namespace FoldCode

variable {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] (Q : FoldCode ι κ Lg)

attribute [simp] FoldCode.hσ

/-- The chosen qubits of the pairs `{q, σ q}`, `q ≠ σ q`.
(2406.17653, transversal and surface-code realizations) -/
def reps : Finset ι := univ.filter fun q => Q.σ q ≠ q ∧ Q.lo q = true

/-- The fixed qubits of `σ`. (2406.17653, transversal and surface-code realizations) -/
def fixedPts : Finset ι := univ.filter fun q => Q.σ q = q

/-- The fixed qubits of `σ` on which fold `S` applies `S†`.
(2406.17653, transversal and surface-code realizations) -/
def fixedNeg : Finset ι := univ.filter fun q => Q.σ q = q ∧ Q.sgn q = false

/-- Membership in the chosen qubits. (2406.17653, surface-code realization) -/
theorem mem_reps {q : ι} : q ∈ Q.reps ↔ Q.σ q ≠ q ∧ Q.lo q = true := by simp [reps]

/-- Every qubit is fixed, chosen, or the partner of a chosen qubit, exactly one of the three.
(2406.17653, transversal and surface-code realizations) -/
theorem reps_trichotomy (q : ι) (a : F2) :
    (if Q.σ q = q then a else 0) + (if q ∈ Q.reps then a else 0) +
      (if Q.σ q ∈ Q.reps then a else 0) = a := by
  simp only [mem_reps, Q.hσ]
  by_cases h : Q.σ q = q
  · simp [h]
  · have h' : q ≠ Q.σ q := Ne.symm h
    have hl := Q.hlo q h
    cases hq : Q.lo q <;> simp_all

/-- A chosen qubit is not the partner of a chosen qubit. (2406.17653 SI §B) -/
theorem sigma_notMem_reps {q : ι} (hq : q ∈ Q.reps) : Q.σ q ∉ Q.reps := by
  rw [mem_reps] at hq ⊢
  rw [Q.hlo q hq.1, hq.2]
  simp

/-- The `CNOT` pairs from the chosen qubits of block `b` to their partners.
(2406.17653, transversal and surface-code realizations) -/
noncomputable def swapPairs {B : ℕ} (b : Fin B) : List ((Fin B × ι) × (Fin B × ι)) :=
  Q.reps.toList.map fun q => ((b, q), (b, Q.σ q))

/-- The `CNOT` pairs from the partners to the chosen qubits of block `b`.
(2406.17653, transversal and surface-code realizations) -/
noncomputable def swapPairsRev {B : ℕ} (b : Fin B) : List ((Fin B × ι) × (Fin B × ι)) :=
  Q.reps.toList.map fun q => ((b, Q.σ q), (b, q))

omit [Fintype ι] in
/-- Summing a function over a finset of positions of block `b`.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_ite_blk {B : ℕ} (s : Finset ι) (b : Fin B) (f : ι → F2) (p : Fin B × ι) :
    ∑ q ∈ s, (if ((b, q) : Fin B × ι) = p then f q else 0) =
      if p.1 = b ∧ p.2 ∈ s then f p.2 else 0 := by
  obtain ⟨b', q'⟩ := p
  by_cases hb : b = b'
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- Summing a function over a finset of partner positions of block `b`.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_ite_blk_σ {B : ℕ} (s : Finset ι) (b : Fin B) (f : ι → F2) (p : Fin B × ι) :
    ∑ q ∈ s, (if ((b, Q.σ q) : Fin B × ι) = p then f q else 0) =
      if p.1 = b ∧ Q.σ p.2 ∈ s then f (Q.σ p.2) else 0 := by
  obtain ⟨b', q'⟩ := p
  have hiff : ∀ q, (Q.σ q = q') ↔ (q = Q.σ q') :=
    fun q => ⟨fun h => by rw [← h, Q.hσ], fun h => by rw [h, Q.hσ]⟩
  by_cases hb : b = b'
  · subst hb; simp [hiff]
  · simp [hb, Ne.symm hb]

/-- The first and third `CNOT` layers of a `SWAP` layer. (2406.17653 SI §B) -/
theorem apply_cnotGates_swapPairs {B : ℕ} (b : Fin B) (P : Pauli (Fin B × ι)) :
    CliffordCircuit.apply (LOp.cnotGates (Q.swapPairs b)) P =
      ⟨fun p => P.x p + if p.1 = b ∧ Q.σ p.2 ∈ Q.reps then P.x (b, Q.σ p.2) else 0,
        fun p => P.z p + if p.1 = b ∧ p.2 ∈ Q.reps then P.z (b, Q.σ p.2) else 0, P.phase⟩ := by
  rw [LOp.apply_cnotGates]
  · ext1
    · funext p
      simp only [swapPairs, List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [Q.sum_ite_blk_σ Q.reps b (fun q => P.x (b, q)) p]
    · funext p
      simp only [swapPairs, List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [sum_ite_blk Q.reps b (fun q => P.z (b, Q.σ q)) p]
    · rfl
  · intro a ha a' ha'
    simp only [swapPairs, List.mem_map, Finset.mem_toList] at ha ha'
    obtain ⟨q, hq, rfl⟩ := ha
    obtain ⟨q', hq', rfl⟩ := ha'
    intro h
    simp only [Prod.mk.injEq, true_and] at h
    exact Q.sigma_notMem_reps hq' (h ▸ hq)

/-- The second `CNOT` layer of a `SWAP` layer. (2406.17653 SI §B) -/
theorem apply_cnotGates_swapPairsRev {B : ℕ} (b : Fin B) (P : Pauli (Fin B × ι)) :
    CliffordCircuit.apply (LOp.cnotGates (Q.swapPairsRev b)) P =
      ⟨fun p => P.x p + if p.1 = b ∧ p.2 ∈ Q.reps then P.x (b, Q.σ p.2) else 0,
        fun p => P.z p + if p.1 = b ∧ Q.σ p.2 ∈ Q.reps then P.z (b, Q.σ p.2) else 0,
        P.phase⟩ := by
  rw [LOp.apply_cnotGates]
  · ext1
    · funext p
      simp only [swapPairsRev, List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [sum_ite_blk Q.reps b (fun q => P.x (b, Q.σ q)) p]
    · funext p
      simp only [swapPairsRev, List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [Q.sum_ite_blk_σ Q.reps b (fun q => P.z (b, q)) p]
    · rfl
  · intro a ha a' ha'
    simp only [swapPairsRev, List.mem_map, Finset.mem_toList] at ha ha'
    obtain ⟨q, hq, rfl⟩ := ha
    obtain ⟨q', hq', rfl⟩ := ha'
    intro h
    simp only [Prod.mk.injEq, true_and] at h
    exact Q.sigma_notMem_reps hq (h.symm ▸ hq')

/-- **The `SWAP` layer of the fold on block `b`**: three layers of `CNOT`s exchanging each chosen
qubit with its partner. (2406.17653, transversal and surface-code realizations) -/
noncomputable def swapGates {B : ℕ} (b : Fin B) : List (CliffordGate (Fin B × ι)) :=
  LOp.cnotGates (Q.swapPairs b) ++ LOp.cnotGates (Q.swapPairsRev b) ++
    LOp.cnotGates (Q.swapPairs b)

/-- **The `SWAP` layer relabels block `b` by `σ`**, without a sign (Zhou et al.,
arXiv:2406.17653v2, fold `H` as transversal `H` followed by the reflection). -/
theorem apply_swapGates {B : ℕ} (b : Fin B) (P : Pauli (Fin B × ι)) :
    CliffordCircuit.apply (Q.swapGates b) P =
      ⟨fun p => if p.1 = b then P.x (b, Q.σ p.2) else P.x p,
        fun p => if p.1 = b then P.z (b, Q.σ p.2) else P.z p, P.phase⟩ := by
  rw [swapGates, LOp.apply_append, LOp.apply_append, Q.apply_cnotGates_swapPairs,
    Q.apply_cnotGates_swapPairsRev, Q.apply_cnotGates_swapPairs]
  ext1
  · funext p
    obtain ⟨b', q⟩ := p
    by_cases hb : b' = b
    · subst hb
      by_cases h1 : Q.σ q = q
      · have h2 : q ∉ Q.reps := by simp [mem_reps, h1]
        simp [h1, h2]
      · by_cases h2 : q ∈ Q.reps
        · have h3 := Q.sigma_notMem_reps h2
          simp only [h2, h3, and_self, and_false, ite_true, ite_false, add_zero, Q.hσ]
          generalize P.x (b', q) = a; generalize P.x (b', Q.σ q) = c; revert a c; decide
        · have h3 : Q.σ q ∈ Q.reps := by
            have := Q.reps_trichotomy q 1
            simp only [h1, h2, ite_false, zero_add] at this
            by_contra h; simp [h] at this
          simp only [h2, h3, and_self, and_false, ite_true, ite_false, add_zero, Q.hσ]
          generalize P.x (b', q) = a; generalize P.x (b', Q.σ q) = c; revert a c; decide
    · simp [hb]
  · funext p
    obtain ⟨b', q⟩ := p
    by_cases hb : b' = b
    · subst hb
      by_cases h1 : Q.σ q = q
      · have h2 : q ∉ Q.reps := by simp [mem_reps, h1]
        simp [h1, h2]
      · by_cases h2 : q ∈ Q.reps
        · have h3 := Q.sigma_notMem_reps h2
          simp only [h2, h3, and_self, and_false, ite_true, ite_false, add_zero, Q.hσ]
          generalize P.z (b', q) = a; generalize P.z (b', Q.σ q) = c; revert a c; decide
        · have h3 : Q.σ q ∈ Q.reps := by
            have := Q.reps_trichotomy q 1
            simp only [h1, h2, ite_false, zero_add] at this
            by_contra h; simp [h] at this
          simp only [h2, h3, and_self, and_false, ite_true, ite_false, add_zero, Q.hσ]
          generalize P.z (b', q) = a; generalize P.z (b', Q.σ q) = c; revert a c; decide
    · simp [hb]
  · rfl

/-! ### The gates of the layers -/

variable {B : ℕ}

/-- **Transversal `CNOT` from block `c` to block `t`** as gates: `CNOT` from `(c, q)` to `(t, q)`
for every qubit position `q`. (2406.17653, transversal and surface-code realizations) -/
noncomputable def cnotLayerGates (c t : Fin B) : List (CliffordGate (Fin B × ι)) :=
  LOp.cnotGates ((univ : Finset ι).toList.map fun q => ((c, q), (t, q)))

/-- **Fold `H` on block `b`** as gates (Zhou et al., arXiv:2406.17653v2, surface-code
realization): `H` on every qubit of the block, then the `SWAP`s of the pairs `{q, σ q}`. -/
noncomputable def foldHGates (b : Fin B) : List (CliffordGate (Fin B × ι)) :=
  LOp.hadGates ((univ : Finset ι).toList.map fun q => (b, q)) ++ Q.swapGates b

/-- The gate of the pair `{q, σ q}` of fold `S` on block `b`: `CZ` when `q ≠ σ q` (else `S`,
unused). (2406.17653, transversal and surface-code realizations) -/
def pairGate (b : Fin B) (q : ι) : CliffordGate (Fin B × ι) :=
  if h : Q.σ q ≠ q then .CZ (b, q) (b, Q.σ q) (fun h' => h (congrArg Prod.snd h').symm)
  else .S (b, q)

/-- **Fold `S` on block `b`** as gates (Zhou et al., arXiv:2406.17653v2, surface-code
realization, fold-transversal `S`): `S` on every fixed qubit, two more `S` (so `S³ = S†`) on the
fixed qubits with `sgn = false`, and `CZ` on every pair `{q, σ q}`. -/
noncomputable def foldSGatesB (b : Fin B) : List (CliffordGate (Fin B × ι)) :=
  (Q.fixedPts.toList.map fun q => CliffordGate.S (b, q)) ++
    (Q.fixedNeg.toList.map fun q => CliffordGate.S (b, q)) ++
    (Q.fixedNeg.toList.map fun q => CliffordGate.S (b, q)) ++
    Q.reps.toList.map (Q.pairGate b)

/-- **The gates of a layer.** (2406.17653, transversal and surface-code realizations) -/
noncomputable def layerGates : JLayer B → List (CliffordGate (Fin B × ι))
  | .cnot c t _ => cnotLayerGates c t
  | .foldH b => Q.foldHGates b
  | .foldS b => Q.foldSGatesB b

omit [Fintype ι] in
/-- Summing over the positions of block `b`, with the equation the other way round.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_ite_blk' (s : Finset ι) (b : Fin B) (f : ι → F2) (p : Fin B × ι) :
    ∑ q ∈ s, (if p = ((b, q) : Fin B × ι) then f q else 0) =
      if p.1 = b ∧ p.2 ∈ s then f p.2 else 0 := by
  simp_rw [eq_comm (a := p)]
  exact sum_ite_blk s b f p

/-- Summing over partner positions of block `b`, with the equation the other way round.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_ite_blk_σ' (s : Finset ι) (b : Fin B) (f : ι → F2) (p : Fin B × ι) :
    ∑ q ∈ s, (if p = ((b, Q.σ q) : Fin B × ι) then f q else 0) =
      if p.1 = b ∧ Q.σ p.2 ∈ s then f (Q.σ p.2) else 0 := by
  simp_rw [eq_comm (a := p)]
  exact Q.sum_ite_blk_σ s b f p

/-- The gates of fold `S` are diagonal. (2406.17653, transversal and surface-code realizations) -/
theorem isDiag_foldSGatesB (b : Fin B) : ∀ g ∈ Q.foldSGatesB b, IsDiag g := by
  intro g hg
  simp only [foldSGatesB, List.mem_append, List.mem_map] at hg
  rcases hg with ((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
  · trivial
  · trivial
  · trivial
  · unfold pairGate
    split_ifs <;> trivial

/-- The contributions of the gates of fold `S` on block `b` to the `z` bits.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_diagZ_foldSGatesB (b : Fin B) (x : Fin B × ι → F2) (p : Fin B × ι) :
    ((Q.foldSGatesB b).map fun g => diagZ g x).sum p = if p.1 = b then x (b, Q.σ p.2) else 0 := by
  have hpair : ∀ q ∈ Q.reps, diagZ (Q.pairGate b q) x p =
      (if p = (b, q) then x (b, Q.σ q) else 0) + (if p = (b, Q.σ q) then x (b, q) else 0) := by
    intro q hq
    have hne : Q.σ q ≠ q := (Q.mem_reps.1 hq).1
    simp [pairGate, hne, diagZ, Pi.single_apply]
  simp only [foldSGatesB, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
  simp only [diagZ, Pi.single_apply]
  rw [sum_ite_blk' Q.fixedPts b (fun q => x (b, q)), sum_ite_blk' Q.fixedNeg b (fun q => x (b, q)),
    sum_ite_blk' Q.reps b (fun q => x (b, Q.σ q)), Q.sum_ite_blk_σ' Q.reps b (fun q => x (b, q))]
  have hfix : Q.fixedPts = univ.filter fun q => Q.σ q = q := rfl
  obtain ⟨b', q⟩ := p
  by_cases hb : b' = b
  · subst hb
    have h3 := Q.reps_trichotomy q (x (b', Q.σ q))
    by_cases h1 : Q.σ q = q
    · have hr : q ∉ Q.reps := by simp [mem_reps, h1]
      simp only [hfix, mem_filter, mem_univ, true_and, h1, hr, ite_true, ite_false, and_true,
        add_zero]
      generalize (if q ∈ Q.fixedNeg then x (b', q) else 0) = a
      generalize x (b', q) = c
      revert a c; decide
    · have hneg : q ∉ Q.fixedNeg := by simp [fixedNeg, h1]
      simp only [h1, ite_false, zero_add] at h3
      simp only [hfix, mem_filter, mem_univ, true_and, h1, hneg, ite_false, and_false, zero_add]
      exact h3
  · simp [hb]

/-- The phase contributed by the gates of fold `S` on block `b`.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_diagPh_foldSGatesB (b : Fin B) (x : Fin B × ι → F2) :
    ((Q.foldSGatesB b).map fun g => diagPh g x).sum =
      ∑ q ∈ Q.fixedPts, ((x (b, q)).val : ZMod 4) +
        2 * ∑ q ∈ Q.fixedNeg, ((x (b, q)).val : ZMod 4) +
        ∑ q ∈ Q.reps, F2.toPhase (x (b, q) * x (b, Q.σ q)) := by
  have hpair : ∀ q ∈ Q.reps, diagPh (Q.pairGate b q) x = F2.toPhase (x (b, q) * x (b, Q.σ q)) := by
    intro q hq
    have hne : Q.σ q ≠ q := (Q.mem_reps.1 hq).1
    simp [pairGate, hne, diagPh]
  simp only [foldSGatesB, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  rw [Finset.sum_congr rfl hpair]
  simp only [diagPh]
  ring

/-- A Pauli operator with these `x` and `z` bits has the fold coordinates `W`.
(2406.17653, transversal and surface-code realizations) -/
theorem toSymp_eq_foldSymp (P : Pauli (Fin B × ι)) (W : Matrix (Fin B × Bool) ι F2)
    (hx : ∀ p, P.x p = W (p.1, false) p.2) (hz : ∀ p, P.z p = W (p.1, true) (Q.σ p.2)) :
    P.toSymp = foldSymp Q.σ W := by
  funext i
  rcases i with p | p
  · simp [GenPauli.toSymp, foldSymp, blockSymp, hx]
  · simp [GenPauli.toSymp, foldSymp, blockSymp, hz]

/-- **The layer gates act on the fold coordinates by the layer matrix** (Zhou et al.,
arXiv:2406.17653v2, transversal and surface-code realizations): field `hlay` of a joint-frame
circuit, for transversal `CNOT`, fold `H` and fold `S`. -/
theorem hlay_layer (L : JLayer B) (V : Matrix (Fin B × Bool) ι F2) :
    (CliffordCircuit.apply (Q.layerGates L) (ofSymp (foldSymp Q.σ V))).toSymp =
      foldSymp Q.σ (L.lay * V) := by
  rw [JLayer.lay_mul]
  cases L with
  | cnot c t h =>
    rw [layerGates, cnotLayerGates, LOp.apply_cnotGates]
    · refine Q.toSymp_eq_foldSymp _ _ (fun p => ?_) (fun p => ?_)
      · simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
        rw [sum_ite_blk univ t]
        obtain ⟨b', q⟩ := p
        by_cases hb : b' = t
        · subst hb; simp [JLayer.act, foldSymp, blockSymp]
        · simp [JLayer.act, foldSymp, blockSymp, hb]
      · simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
        rw [sum_ite_blk univ c]
        obtain ⟨b', q⟩ := p
        by_cases hb : b' = c
        · subst hb; simp [JLayer.act, foldSymp, blockSymp]
        · simp [JLayer.act, foldSymp, blockSymp, hb]
    · intro a ha a' ha'
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨q, rfl⟩ := ha
      obtain ⟨q', rfl⟩ := ha'
      simp [h]
  | foldH b =>
    rw [layerGates, foldHGates, LOp.apply_append, Q.apply_swapGates,
      LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
    have hmem : ∀ p : Fin B × ι, p ∈ (univ : Finset ι).toList.map (fun q => (b, q)) ↔ p.1 = b :=
      fun p => by
        constructor
        · intro hp; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; rfl
        · intro hp; exact List.mem_map.2 ⟨p.2, by simp, by rw [← hp]⟩
    refine Q.toSymp_eq_foldSymp _ _ (fun p => ?_) (fun p => ?_)
    · obtain ⟨b', q⟩ := p
      by_cases hb : b' = b
      · subst hb; simp [hmem, JLayer.act, foldSymp, blockSymp]
      · simp [hmem, hb, JLayer.act, foldSymp, blockSymp]
    · obtain ⟨b', q⟩ := p
      by_cases hb : b' = b
      · subst hb; simp [hmem, JLayer.act, foldSymp, blockSymp]
      · simp [hmem, hb, JLayer.act, foldSymp, blockSymp]
  | foldS b =>
    obtain ⟨hx, hz⟩ := apply_diagGates _ (Q.isDiag_foldSGatesB b) (ofSymp (foldSymp Q.σ V))
    refine Q.toSymp_eq_foldSymp _ _ (fun p => ?_) (fun p => ?_)
    · rw [layerGates, hx]
      obtain ⟨b', q⟩ := p
      by_cases hb : b' = b
      · subst hb; simp [JLayer.act, foldSymp, blockSymp]
      · simp [JLayer.act, foldSymp, blockSymp, hb]
    · rw [layerGates, hz, Pi.add_apply, Q.sum_diagZ_foldSGatesB]
      obtain ⟨b', q⟩ := p
      by_cases hb : b' = b
      · subst hb; simp [JLayer.act, foldSymp, blockSymp]
      · simp [JLayer.act, foldSymp, blockSymp, hb]

/-! ### The joint-frame circuit of a sequence of layers -/

/-- **The joint-frame circuit of a sequence of layers** (Zhou et al., arXiv:2406.17653v2,
transversal realization): the layers `ls` (transversal `CNOT`, fold `H`, fold `S`) on `B` blocks
of the code `Q`, each written as its gates (`layerGates`) with its block matrix (`JLayer.lay`);
the field `hlay` is `hlay_layer`. -/
noncomputable def circuit (ls : List (JLayer B)) (plusBlk xMeasBlk : Fin B → Bool) :
    JointCircuit B ι κ Lg where
  H := Q.H
  σ := Q.σ
  hσ := Q.hσ
  zLog := Q.zLog
  piv := Q.piv
  hpiv := Q.hpiv
  T := ls.length
  gates n := Q.layerGates (ls.get n)
  lay n := (ls.get n).lay
  hlay n V := Q.hlay_layer (ls.get n) V
  plusBlk := plusBlk
  xMeasBlk := xMeasBlk

/-- **The sign condition of fold `S`** (Zhou et al., arXiv:2406.17653v2, surface-code
realization, fold-transversal `S` with `S` and `S†` on the two diagonal sublattices): for every
check row `h_j`, the phase `i ^ (∑ …)` acquired by the `X` check `h_j ∘ σ` under fold `S` is
trivial: `S` contributes `i` and `S†` contributes `i³` on each fixed qubit of the check, `CZ`
contributes `-1` on each pair `{q, σ q}` inside the check. -/
def SignOK : Prop :=
  ∀ j, ∑ q ∈ Q.fixedPts, ((Q.H j q).val : ZMod 4) + 2 * ∑ q ∈ Q.fixedNeg, ((Q.H j q).val : ZMod 4)
    + ∑ q ∈ Q.reps, F2.toPhase (Q.H j q * Q.H j (Q.σ q)) = 0

variable [Fintype κ] [DecidableEq κ] {Q} {ls : List (JLayer B)} {pb xb : Fin B → Bool}

omit [DecidableEq κ] in
/-- The `x` bits of a check product. (2406.17653 SI §B) -/
theorem checkOp_x (K : Matrix (Fin B × Bool) κ F2) (p : Fin B × ι) :
    ((Q.circuit ls pb xb).checkOp K).x p = (K * Q.H) (p.1, true) (Q.σ p.2) := rfl

omit [DecidableEq κ] in
/-- The `z` bits of a check product. (2406.17653 SI §B) -/
theorem checkOp_z (K : Matrix (Fin B × Bool) κ F2) (p : Fin B × ι) :
    ((Q.circuit ls pb xb).checkOp K).z p = (K * Q.H) (p.1, false) p.2 := rfl

omit [DecidableEq κ] in
/-- The phase of a check product is trivial. (2406.17653 SI §B) -/
theorem checkOp_phase (K : Matrix (Fin B × Bool) κ F2) :
    ((Q.circuit ls pb xb).checkOp K).phase = 0 := rfl

/-- The `x` bits of a single check. (2406.17653 SI §B) -/
theorem unit_x (v : Fin B × Bool) (j : κ) (p : Fin B × ι) :
    ((Q.circuit ls pb xb).checkOp (JointCircuit.unitK v j)).x p =
      if (p.1, true) = v then Q.H j (Q.σ p.2) else 0 :=
  (Q.circuit ls pb xb).unitK_mul_apply v j _ _

/-- The `z` bits of a single check. (2406.17653 SI §B) -/
theorem unit_z (v : Fin B × Bool) (j : κ) (p : Fin B × ι) :
    ((Q.circuit ls pb xb).checkOp (JointCircuit.unitK v j)).z p =
      if (p.1, false) = v then Q.H j p.2 else 0 :=
  (Q.circuit ls pb xb).unitK_mul_apply v j _ _

/-- **A single check is carried by a layer to an operator with trivial phase** (Zhou et al.,
arXiv:2406.17653v2, transversal and surface-code realizations): for transversal `CNOT` and fold
`H` always, for fold `S` under the sign condition `SignOK`. -/
theorem phase_apply_unit (hS : Q.SignOK) (L : JLayer B) (v : Fin B × Bool) (j : κ) :
    (CliffordCircuit.apply (Q.layerGates L)
      ((Q.circuit ls pb xb).checkOp (JointCircuit.unitK v j))).phase = 0 := by
  cases L with
  | cnot c t h =>
    rw [layerGates, cnotLayerGates, LOp.apply_cnotGates]
    · rfl
    · intro a ha a' ha'
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨q, rfl⟩ := ha
      obtain ⟨q', rfl⟩ := ha'
      simp [h]
  | foldH b =>
    rw [layerGates, foldHGates, LOp.apply_append, Q.apply_swapGates,
      LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
    simp only [checkOp_phase, zero_add]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    rw [unit_x, unit_z]
    by_cases h1 : (p.1, true) = v
    · have h2 : (p.1, false) ≠ v := by rw [← h1]; simp
      simp [h2]
    · simp [h1]
  | foldS b =>
    rw [layerGates, apply_diagGates_phase _ (Q.isDiag_foldSGatesB b), checkOp_phase, zero_add,
      Q.sum_diagPh_foldSGatesB]
    by_cases hv : v = (b, true)
    · subst hv
      have h := hS j
      have e1 : ∑ q ∈ Q.fixedPts,
          ((((Q.circuit ls pb xb).checkOp (JointCircuit.unitK (b, true) j)).x (b, q)).val :
            ZMod 4) = ∑ q ∈ Q.fixedPts, ((Q.H j q).val : ZMod 4) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have : Q.σ q = q := (Finset.mem_filter.1 hq).2
        simp [unit_x, this]
      have e2 : ∑ q ∈ Q.fixedNeg,
          ((((Q.circuit ls pb xb).checkOp (JointCircuit.unitK (b, true) j)).x (b, q)).val :
            ZMod 4) = ∑ q ∈ Q.fixedNeg, ((Q.H j q).val : ZMod 4) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have : Q.σ q = q := (Finset.mem_filter.1 hq).2.1
        simp [unit_x, this]
      have e3 : ∑ q ∈ Q.reps, F2.toPhase
          (((Q.circuit ls pb xb).checkOp (JointCircuit.unitK (b, true) j)).x (b, q) *
            ((Q.circuit ls pb xb).checkOp (JointCircuit.unitK (b, true) j)).x (b, Q.σ q)) =
          ∑ q ∈ Q.reps, F2.toPhase (Q.H j q * Q.H j (Q.σ q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [unit_x, mul_comm]
      rw [e1, e2, e3, h]
    · have h0 : ∀ q, ((Q.circuit ls pb xb).checkOp (JointCircuit.unitK v j)).x (b, q) = 0 :=
        fun q => by simp [unit_x, Ne.symm hv]
      simp [h0]

omit [DecidableEq κ] in
/-- **Every layer carries products of checks to products of checks with sign `+1`** (Zhou et
al., arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*): hypothesis `hstab` of
`AFT.JointCircuit.detOK`, discharged for the layers of `circuit`. -/
theorem circuit_hstab (hC : (Q.circuit ls pb xb).IsCSS) (hS : Q.SignOK) :
    ∀ n K, ∃ K', CliffordCircuit.apply ((Q.circuit ls pb xb).gates n)
      ((Q.circuit ls pb xb).checkOp K) = (Q.circuit ls pb xb).checkOp K' := by
  classical
  exact fun n K =>
    ⟨_, (Q.circuit ls pb xb).apply_checkOp_of_unit_phase hC _ _ ((Q.circuit ls pb xb).hlay n)
      (JLayer.lay_mul_self _) (fun v j => phase_apply_unit hS _ v j) K⟩

omit [Fintype κ] [DecidableEq κ] in
/-- **The layer matrices are involutions**: hypothesis `hinv` of `AFT.JointCircuit.detOK`,
discharged for the layers of `circuit`. (2406.17653, transversal and surface-code realizations) -/
theorem circuit_hinv : ∀ n, (Q.circuit ls pb xb).lay n * (Q.circuit ls pb xb).lay n = 1 :=
  fun _ => JLayer.lay_mul_self _

omit [Fintype κ] [DecidableEq κ] in
/-- The layer matrices of `circuit` have row weight at most `2`. (2406.17653 SI §B) -/
theorem circuit_rowWeightLe : ∀ n, ((Q.circuit ls pb xb).lay n).RowWeightLe 2 :=
  fun _ => JLayer.lay_rowWeightLe _

omit [Fintype κ] [DecidableEq κ] in
/-- The layer matrices of `circuit` have column weight at most `2`. (2406.17653 SI §B) -/
theorem circuit_colWeightLe : ∀ n, ((Q.circuit ls pb xb).lay n).ColWeightLe 2 :=
  fun _ => JLayer.lay_colWeightLe _

/-- **The detectors of a circuit of concrete layers are deterministic** (Zhou et al.,
arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*): for a fold-symmetric CSS code and
the sign condition of fold `S`, with no layer hypothesis. -/
theorem circuit_detOK (hC : (Q.circuit ls pb xb).IsCSS) (hS : Q.SignOK) :
    (Q.circuit ls pb xb).DetOK :=
  (Q.circuit ls pb xb).detOK hC circuit_hinv (circuit_hstab hC hS)

variable [Fintype Lg] [DecidableEq Lg]

/-- **SI Theorem 10 for circuits of concrete layers, Born-rule form** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10, transversal `CNOT`, fold `H` and fold `S` layers): for a
fold-symmetric CSS code (`hC`) satisfying the sign condition of fold `S` (`hS`), of distance `d`,
with checks of row weight `≤ r` and column weight `≤ c`, any sequence of layers, local stochastic
noise of rate `p < (121/144) zhouThreshold (max c 3) (r + 2)` and a minimum-weight decoder, the
decoded output distribution computed from the Born rule is within
`|faults| / (4 e · max c 3 · (r + 2)) · (p/p₀)^{d/2}` of the ideal one. No layer hypothesis
remains. -/
theorem circuit_tvDist_born_le (hC : (Q.circuit ls pb xb).IsCSS) (hS : Q.SignOK)
    (L : FOp.StabLaw (LOp.circ (Q.circuit ls pb xb).ops) (LOp.zeroStab (Fin B × ι)))
    {d r c : ℕ} (hd : 0 < d) (hrow : Q.H.RowWeightLe r) (hcol : Q.H.ColWeightLe c)
    (hdist : ∀ x : ι → F2, Q.H *ᵥ x = 0 → ∀ ℓ, Q.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => Q.zLog ℓ)
    {dec : Decoder (L.recordModel (Q.circuit ls pb xb).detP (circuit_detOK hC hS)
      (Q.circuit ls pb xb).outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset (Q.circuit ls pb xb).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c 3) (r + 2)) :
    tvDist (L.bornDecodedDist (L.recordModel (Q.circuit ls pb xb).detP (circuit_detOK hC hS)
        (Q.circuit ls pb xb).outP) w dec.decode)
      (FOp.bornIdealDist (LOp.circ (Q.circuit ls pb xb).ops) (LOp.zeroStab (Fin B × ι))
        (Q.circuit ls pb xb).outP) ≤
      (Fintype.card (Q.circuit ls pb xb).Mech : ℝ) /
          (4 * Real.exp 1 * ((max c 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max c 3) (r + 2)) ^ ((d : ℝ) / 2) :=
  (Q.circuit ls pb xb).tvDist_born_le_of_layers hC circuit_hinv (circuit_hstab hC hS) L hd hrow
    hcol circuit_rowWeightLe circuit_colWeightLe hdist hind hdec hw hp0 hp

end FoldCode

/-! ### The surface code -/

/-- **The unrotated surface code with the data of its fold gates** (Zhou et al.,
arXiv:2406.17653v2, surface-code realization): `Z` checks `surfaceCodeHZ m`, the diagonal
reflection, the logical `Z̄`, the pivots `surfaceZPiv`; the chosen qubit of a pair is the one
above the diagonal; fold `S` applies `S` on the diagonal qubits `(a, a)` of the first sublattice
and `S†` on the diagonal qubits `(a, a)` of the second. -/
def surfaceFoldCode (m : ℕ) : FoldCode (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit where
  H := surfaceCodeHZ m
  σ := surfaceFold m
  hσ := hgpFold_hgpFold
  zLog := fun _ => surfaceCodeZLog m
  piv := surfaceZPiv m
  hpiv := surfaceCodeHZ_surfaceZPiv m
  lo := Sum.elim (fun p => decide (p.1 < p.2)) (fun p => decide (p.1 < p.2))
  hlo := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) h
    · have hab : a ≠ b := fun e => h (by subst e; rfl)
      change decide (b < a) = !decide (a < b)
      rcases lt_or_gt_of_ne hab with h' | h'
      · simp [h', not_lt.2 h'.le]
      · simp [h', not_lt.2 h'.le]
    · have hab : a ≠ b := fun e => h (by subst e; rfl)
      change decide (b < a) = !decide (a < b)
      rcases lt_or_gt_of_ne hab with h' | h'
      · simp [h', not_lt.2 h'.le]
      · simp [h', not_lt.2 h'.le]
  sgn := Sum.elim (fun _ => true) (fun _ => false)

/-- The `Z` check of row `(i, k)` on a diagonal qubit `(a, a)` of the first sublattice.
(2406.17653, transversal and surface-code realizations) -/
theorem surfaceCodeHZ_inl_diag (m : ℕ) (j : Fin (surfaceNumZ m)) (a : Fin (m + 1)) :
    surfaceCodeHZ m j (Sum.inl (a, a)) =
      if (finProdFinEquiv.symm j).1 = a then openRepCheck m (finProdFinEquiv.symm j).2 a
      else 0 := by
  simp [surfaceCodeHZ]

/-- The `Z` check of row `(i, k)` on a diagonal qubit `(a, a)` of the second sublattice.
(2406.17653, transversal and surface-code realizations) -/
theorem surfaceCodeHZ_inr_diag (m : ℕ) (j : Fin (surfaceNumZ m)) (a : Fin m) :
    surfaceCodeHZ m j (Sum.inr (a, a)) =
      if (finProdFinEquiv.symm j).2 = a then openRepCheck m a (finProdFinEquiv.symm j).1
      else 0 := by
  simp [surfaceCodeHZ]

/-- **A surface-code check contains no pair `{q, σ q}`, `q ≠ σ q`.** (2406.17653 SI §B) -/
theorem surfaceCodeHZ_mul_fold (m : ℕ) (j : Fin (surfaceNumZ m)) (q : SurfaceQubit m)
    (hq : surfaceFold m q ≠ q) : surfaceCodeHZ m j q * surfaceCodeHZ m j (surfaceFold m q) = 0 := by
  rcases hj : finProdFinEquiv.symm j with ⟨i, k⟩
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · have hab : a ≠ b := fun e => hq (by subst e; rfl)
    change surfaceCodeHZ m j (Sum.inl (a, b)) * surfaceCodeHZ m j (Sum.inl (b, a)) = 0
    simp only [surfaceCodeHZ, Matrix.submatrix_apply, id_eq, hj, hgpHZ_apply_inl]
    by_cases h : i = a
    · subst h; simp [hab]
    · simp [h]
  · have hab : a ≠ b := fun e => hq (by subst e; rfl)
    change surfaceCodeHZ m j (Sum.inr (a, b)) * surfaceCodeHZ m j (Sum.inr (b, a)) = 0
    simp only [surfaceCodeHZ, Matrix.submatrix_apply, id_eq, hj, hgpHZ_apply_inr]
    by_cases h : k = b
    · subst h; simp [Ne.symm hab]
    · simp [h]

/-- A sum over the fixed qubits of the reflection: the diagonals of the two sublattices.
(2406.17653, transversal and surface-code realizations) -/
theorem sum_fixed_surfaceFold (m : ℕ) {M : Type*} [AddCommMonoid M] (f : SurfaceQubit m → M) :
    ∑ q ∈ univ.filter (fun q => surfaceFold m q = q), f q =
      ∑ a, f (Sum.inl (a, a)) + ∑ a, f (Sum.inr (a, a)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin (m + 1), surfaceFold m (Sum.inl (a, b)) = Sum.inl (b, a) :=
    fun _ _ => rfl
  have h2 : ∀ a b : Fin m, surfaceFold m (Sum.inr (a, b)) = Sum.inr (b, a) := fun _ _ => rfl
  simp only [h1, h2, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> rw [Finset.sum_eq_single a] <;>
    simp (config := { contextual := true }) [eq_comm]

/-- The check row `(i, k)` meets the first diagonal in the value `H k i` (as a sum).
(2406.17653, transversal and surface-code realizations) -/
theorem sum_val_inl_diag (m : ℕ) (j : Fin (surfaceNumZ m)) :
    ∑ a, ((surfaceCodeHZ m j (Sum.inl (a, a))).val : ZMod 4) =
      ((openRepCheck m (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1).val : ZMod 4) := by
  rw [Finset.sum_eq_single (finProdFinEquiv.symm j).1]
  · simp [surfaceCodeHZ_inl_diag]
  · intro a _ ha
    rw [surfaceCodeHZ_inl_diag]
    simp only [Ne.symm ha, ite_false, ZMod.val_zero, Nat.cast_zero]
  · simp

/-- The check row `(i, k)` meets the second diagonal in the value `H k i` (as a sum).
(2406.17653, transversal and surface-code realizations) -/
theorem sum_val_inr_diag (m : ℕ) (j : Fin (surfaceNumZ m)) :
    ∑ a, ((surfaceCodeHZ m j (Sum.inr (a, a))).val : ZMod 4) =
      ((openRepCheck m (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1).val : ZMod 4) := by
  rw [Finset.sum_eq_single (finProdFinEquiv.symm j).2]
  · simp [surfaceCodeHZ_inr_diag]
  · intro a _ ha
    rw [surfaceCodeHZ_inr_diag]
    simp only [Ne.symm ha, ite_false, ZMod.val_zero, Nat.cast_zero]
  · simp

/-- **The sign condition holds on the surface code** (Zhou et al., arXiv:2406.17653v2,
surface-code realization): every check meets the two diagonal sublattices in the same number
(`0` or `1`) of qubits each, so `S` on one and `S†` on the other give `i ^ (1 + 3) = 1`, and no
check contains a pair `{q, σ q}`. -/
theorem surfaceFoldCode_signOK (m : ℕ) : (surfaceFoldCode m).SignOK := by
  intro j
  have hfix : (surfaceFoldCode m).fixedPts = univ.filter fun q => surfaceFold m q = q := rfl
  have hneg : ∑ q ∈ (surfaceFoldCode m).fixedNeg,
      (((surfaceFoldCode m).H j q).val : ZMod 4) =
      ∑ a, ((surfaceCodeHZ m j (Sum.inr (a, a))).val : ZMod 4) := by
    have : (surfaceFoldCode m).fixedNeg =
        (univ.filter fun q => surfaceFold m q = q).filter
          fun q => Sum.elim (fun _ => true) (fun _ => false) q = false := by
      rw [Finset.filter_filter]; rfl
    rw [this, Finset.sum_filter, sum_fixed_surfaceFold]
    simp [surfaceFoldCode]
  have hpair : ∑ q ∈ (surfaceFoldCode m).reps,
      F2.toPhase ((surfaceFoldCode m).H j q * (surfaceFoldCode m).H j ((surfaceFoldCode m).σ q))
        = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [show (surfaceFoldCode m).H j q * (surfaceFoldCode m).H j ((surfaceFoldCode m).σ q) = 0
      from surfaceCodeHZ_mul_fold m j q ((FoldCode.mem_reps _).1 hq).1, map_zero]
  rw [hpair, hneg, hfix, sum_fixed_surfaceFold]
  change ∑ a, ((surfaceCodeHZ m j (Sum.inl (a, a))).val : ZMod 4) +
    ∑ a, ((surfaceCodeHZ m j (Sum.inr (a, a))).val : ZMod 4) +
    2 * ∑ a, ((surfaceCodeHZ m j (Sum.inr (a, a))).val : ZMod 4) + 0 = 0
  rw [sum_val_inl_diag, sum_val_inr_diag]
  generalize ((openRepCheck m (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1).val :
    ZMod 4) = t
  ring_nf
  rw [show (4 : ZMod 4) = 0 from rfl, mul_zero]

namespace FoldCode

variable {B : ℕ}

/-- A circuit of concrete layers on `surfaceFoldCode m` is a joint-frame circuit on the surface
code. (2406.17653, surface-code realization) -/
theorem surface_isSurface (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool) :
    ((surfaceFoldCode m).circuit ls pb xb).IsSurface m :=
  ⟨rfl, rfl, rfl⟩

/-- The detectors of a circuit of concrete layers on the surface code are deterministic.
(2406.17653 SI §B) -/
theorem surface_detOK (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool) :
    ((surfaceFoldCode m).circuit ls pb xb).DetOK :=
  circuit_detOK (surface_isSurface m ls pb xb).isCSS (surfaceFoldCode_signOK m)

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for surface-code circuits of
transversal `CNOT`, fold `H` and fold `S` layers, Born-rule form** (`d = m + 1`, joint frame):
for any sequence `ls` of layers on `B` blocks of `surfaceCode m` (fold `S` with `S` and `S†` on
the two diagonal sublattices), any initialization and final measurement bases, any Born-rule
outcome law `L`, a minimum-weight decoder and local stochastic noise of rate
`0 ≤ p ≤ 3.8 · 10⁻⁸`, the decoded output distribution is within
`|faults| / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`, of the ideal Born-rule output
distribution. No layer hypothesis remains.

**Scope restriction (noise model):** single-qubit faults between layers, pivot readout errors
and ideal syndrome extraction, as in `FT/AlgorithmicFT/Fold/Joint.lean`; non-adaptive circuits with
all logical measurements in the final round. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem surface_tvDist_born_le (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool)
    (L : FOp.StabLaw (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
      (LOp.zeroStab (Fin B × SurfaceQubit m)))
    {dec : Decoder (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
      (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset ((surfaceFoldCode m).circuit ls pb xb).Mech → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (L.bornDecodedDist (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
        (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP) w dec.decode)
      (FOp.bornIdealDist (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
        (LOp.zeroStab (Fin B × SurfaceQubit m)) ((surfaceFoldCode m).circuit ls pb xb).outP) ≤
      (Fintype.card ((surfaceFoldCode m).circuit ls pb xb).Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
  JointCircuit.surface_tvDist_born_le (surface_isSurface m ls pb xb) circuit_hinv
    (circuit_hstab (surface_isSurface m ls pb xb).isCSS (surfaceFoldCode_signOK m))
    circuit_rowWeightLe circuit_colWeightLe L hdec hw hp0 hp

end FoldCode

/-! ### The uncorrected fold-`S` layer of the library -/

/-- The phase contributed by the gates of `AFT.foldSGates σ` (`S` on every fixed qubit, `CZ` on
every pair). (2406.17653, surface-code realization) -/
theorem sum_diagPh_foldSGates {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (σ : ι ≃ ι) (x : ι → F2) :
    ((foldSGates σ).map fun g => diagPh g x).sum =
      ∑ q ∈ univ.filter (fun q => σ q = q), ((x q).val : ZMod 4) +
        ∑ q ∈ univ.filter (fun q => q < σ q), F2.toPhase (x q * x (σ q)) := by
  have hpair : ∀ q ∈ univ.filter (fun q => q < σ q),
      diagPh (foldPairGate σ q) x = F2.toPhase (x q * x (σ q)) := by
    intro q hq
    have hne : q ≠ σ q := (Finset.mem_filter.1 hq).2.ne
    simp [foldPairGate, hne, diagPh]
  simp only [foldSGates, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  rw [Finset.sum_congr rfl hpair]
  rfl

/-- **The carried operator of the library's fold `S` on a surface-code `X` check**: for every
linear order on the qubits, `AFT.foldSGates` maps the `X` check `h_j ∘ σ` of the row `(i, k)` to
`X(h_j ∘ σ) Z(h_j)` with the phase `i ^ (2 H_{k i})`: both diagonal qubits of the check receive
`S`. (2406.17653, surface-code realization) -/
theorem foldSGates_surface_xCheck (m : ℕ) [o : LinearOrder (SurfaceQubit m)]
    (j : Fin (surfaceNumZ m)) :
    CliffordCircuit.apply (foldSGates (surfaceFold m))
        (GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) : Pauli (SurfaceQubit m)) =
      ⟨surfaceCodeHZ m j ∘ surfaceFold m, surfaceCodeHZ m j,
        2 * ((openRepCheck m (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1).val :
          ZMod 4)⟩ := by
  have hσ : ∀ q, surfaceFold m (surfaceFold m q) = q := hgpFold_hgpFold
  obtain ⟨hx, hz⟩ := apply_diagGates _ (isDiag_foldSGates (surfaceFold m))
    (GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) : Pauli (SurfaceQubit m))
  have hph := apply_diagGates_phase _ (isDiag_foldSGates (surfaceFold m))
    (GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) : Pauli (SurfaceQubit m))
  ext1
  · rw [hx]; rfl
  · rw [hz]
    funext i
    simp only [Pi.add_apply, sum_diagZ_foldSGates hσ]
    change 0 + surfaceCodeHZ m j (surfaceFold m (surfaceFold m i)) = surfaceCodeHZ m j i
    rw [hσ, zero_add]
  · rw [hph, sum_diagPh_foldSGates, sum_fixed_surfaceFold]
    have e1 : ∀ a, ((GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) :
        Pauli (SurfaceQubit m))).x (Sum.inl (a, a)) = surfaceCodeHZ m j (Sum.inl (a, a)) :=
      fun _ => rfl
    have e2 : ∀ a, ((GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) :
        Pauli (SurfaceQubit m))).x (Sum.inr (a, a)) = surfaceCodeHZ m j (Sum.inr (a, a)) :=
      fun _ => rfl
    simp only [e1, e2, sum_val_inl_diag, sum_val_inr_diag]
    rw [Finset.sum_eq_zero (s := univ.filter _) fun q hq => ?_]
    · rw [show (GenPauli.ofX (surfaceCodeHZ m j ∘ surfaceFold m) :
        Pauli (SurfaceQubit m)).phase = 0 from rfl]
      ring
    · have hne : surfaceFold m q ≠ q :=
        @LT.lt.ne' _ o.toPartialOrder.toPreorder _ _ (Finset.mem_filter.1 hq).2
      change F2.toPhase (surfaceCodeHZ m j (surfaceFold m q) *
        surfaceCodeHZ m j (surfaceFold m (surfaceFold m q))) = 0
      rw [hσ, mul_comm, surfaceCodeHZ_mul_fold _ _ q hne, map_zero]

/-- **The uncorrected fold `S` of the library flips the sign of a surface-code `X` check**
(library correction, not a defect of the source; Zhou et al., arXiv:2406.17653v2, surface-code
realization). `AFT.foldSGates σ` places `S` on *every* fixed qubit of the reflection. On
`surfaceCode (m + 1)` the `X` check `h ∘ σ` of the row `h` of the `Z` check `(0, 0)` contains the
two diagonal qubits `(0, 0)` of the two sublattices and no pair `{q, σ q}`, so it is carried to
`i² = -1` times the product `X(h ∘ σ) Z(h)` of two checks, an element of the stabilizer group: the
layer maps that element of the stabilizer group to its negative, and the detectors comparing the
check across the layer are not deterministic. This holds for every linear order on the qubits
(the order only selects the `CZ` pairs). The source's fold `S` applies `S` on one diagonal
sublattice and `S†` on the other (`AFT.FoldCode.foldSGatesB` with `AFT.surfaceFoldCode`), which
gives `i ^ (1 + 3) = 1` (`AFT.surfaceFoldCode_signOK`). Recorded in
`docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem foldSGates_surface_xCheck_neg (m : ℕ) [LinearOrder (SurfaceQubit (m + 1))] :
    CliffordCircuit.apply (foldSGates (surfaceFold (m + 1)))
        (GenPauli.ofX (surfaceCodeHZ (m + 1) (finProdFinEquiv (0, 0)) ∘ surfaceFold (m + 1)) :
          Pauli (SurfaceQubit (m + 1))) =
      -(GenPauli.ofX (surfaceCodeHZ (m + 1) (finProdFinEquiv (0, 0)) ∘ surfaceFold (m + 1)) *
        GenPauli.ofZ (surfaceCodeHZ (m + 1) (finProdFinEquiv (0, 0)))) := by
  rw [foldSGates_surface_xCheck, Equiv.symm_apply_apply,
    show openRepCheck (m + 1) 0 0 = 1 by simp [openRepCheck]]
  ext1
  · simp [GenPauli.ofX, GenPauli.ofZ]
  · simp [GenPauli.ofX, GenPauli.ofZ]
  · simp [GenPauli.ofX, GenPauli.ofZ]
    rfl

/-! ### The staged decoder for joint-frame circuits -/

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] {C : JointCircuit B ι κ Lg}

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, staged form, for joint-frame circuits**
(`t = 1`): with deterministic detectors (`hdet`), checks of row weight `≤ r` and column weight
`≤ c`, layers of row and column weight `≤ a`, the logical outputs numbered by `σ` and reliable
parities `W` (`(W i ∘ σ) ᵥ* Λ = 0`), the Born-rule law of the committed readout of the
`N + 1`-stage decoder (`none` for an abort) is within
`(N + 1) · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the Born-rule law of the ideal readout,
`c' = max c (a + 1)`, `r' = r + a`, `p₀ = zhouThreshold c' r'`. Every logical measurement of a
joint-frame circuit is in its final round, so every stage reads the whole record
(`AFT.FOp.StabLaw.tvDist_commit_born_le_zhou_final`).

**Scope restriction (final logical measurements):** logical measurements before the last round
are not modelled by `AFT.JointCircuit`; see `docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem tvDist_commit_born_le (hdet : C.DetOK)
    (L : FOp.StabLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι))) {N r₀ : ℕ}
    (σ : ((Fin B × Bool) × Lg) ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ* (L.recordModel C.detP hdet C.outP).frameLogical = 0)
    {d r c a : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hrow : C.H.RowWeightLe r)
    (hcol : C.H.ColWeightLe c) (hlr : ∀ n, (C.lay n).RowWeightLe a)
    (hlc : ∀ n, (C.lay n).ColWeightLe a)
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    {dec : Decoder (L.recordModel C.detP hdet C.outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c (a + 1)) (r + a)) :
    tvDist
        (FOp.bornPushLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι)) w F2.indicator
          fun v => committedReadout
            ((L.recordModel C.detP hdet C.outP).frameLogical.submatrix σ.symm id) W fun _ i =>
              (L.recordModel C.detP hdet C.outP).decodedOut dec.decode v (σ.symm i))
        (FOp.bornPushLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι)) w (fun _ => 0)
          fun v => idealReadout W fun i => (C.outP *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card C.Mech : ℝ) /
          (4 * Real.exp 1 * ((max c (a + 1) : ℕ) : ℝ) * ((r + a : ℕ) : ℝ)) *
        (p / zhouThreshold (max c (a + 1)) (r + a)) ^ ((d : ℝ) / 2)) := by
  have h := L.tvDist_commit_born_le_zhou_final C.detP hdet C.outP σ W hW
    (t := 1) (c := max c (a + 1)) (r := r + a) (le_max_of_le_right (by omega)) (by omega) hd
    one_pos (dist_spread L hdet hdist hind)
    (fun μ => (degree_le L hdet ha hrow hcol hlr hlc μ).trans
      (show (r + a) * max c (a + 1) ≤ 48 * max c (a + 1) * (r + a) by
        nlinarith [Nat.zero_le ((r + a) * max c (a + 1))]))
    hdec hw hp0 hp
  simpa using h

end JointCircuit

namespace FoldCode

variable {B : ℕ}

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11, staged form, for surface-code
circuits of transversal `CNOT`, fold `H` and fold `S` layers** (`d = m + 1`): for any sequence of
layers, the logical outputs numbered by `σ`, reliable parities `W`, a minimum-weight decoder and
local stochastic noise of rate `0 ≤ p ≤ 3.8 · 10⁻⁸`, the Born-rule law of the committed readout
of the `N + 1`-stage decoder (`none` for an abort) is within
`(N + 1) · |faults| / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`, of the Born-rule law of
the ideal readout. No layer hypothesis remains.

**Scope restriction (noise model, final logical measurements):** as for `surface_tvDist_born_le`;
all logical measurements are in the final round. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem surface_tvDist_commit_born_le (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool)
    (L : FOp.StabLaw (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
      (LOp.zeroStab (Fin B × SurfaceQubit m))) {N r₀ : ℕ}
    (σ : ((Fin B × Bool) × Unit) ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ* (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
      (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP).frameLogical = 0)
    {dec : Decoder (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
      (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset ((surfaceFoldCode m).circuit ls pb xb).Mech → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist
        (FOp.bornPushLaw (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
          (LOp.zeroStab (Fin B × SurfaceQubit m)) w F2.indicator
          fun v => committedReadout
            ((L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
              (surface_detOK m ls pb xb)
              ((surfaceFoldCode m).circuit ls pb xb).outP).frameLogical.submatrix σ.symm id) W
            fun _ i => (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
              (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP).decodedOut
                dec.decode v (σ.symm i))
        (FOp.bornPushLaw (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
          (LOp.zeroStab (Fin B × SurfaceQubit m)) w (fun _ => 0)
          fun v => idealReadout W fun i =>
            (((surfaceFoldCode m).circuit ls pb xb).outP *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card ((surfaceFoldCode m).circuit ls pb xb).Mech : ℝ) /
          (72 * Real.exp 1) * (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold (max 2 (2 + 1)) (4 + 2) :=
    hp.trans_lt lt_zhouThreshold_three_six
  have h := JointCircuit.tvDist_commit_born_le (surface_detOK m ls pb xb) L σ W hW
    (d := m + 1) (r := 4) (c := 2) (a := 2) (Nat.succ_pos m) (by norm_num)
    (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m) circuit_rowWeightLe
    circuit_colWeightLe
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (linearIndependent_unit (surfaceCodeZLog_ne_zero m)) hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max 2 (2 + 1) : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) =
      72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

end FoldCode

/-! ### Feed-forward: conditioning on the committed outcomes -/

/-- **The feed-forward composition bound** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward, the conditioning step of unit 16). A circuit with feed-forward runs a first part
whose committed logical outcome `a` has law `P₁` (noisy, decoded) or `Q₁` (ideal), and then a
second part chosen by `a`, whose committed outcome `b` has the conditional law `K a` (noisy) or
`L a` (ideal). If the second part satisfies the total-variation bound `ε` on every branch `a`,
the joint laws of `(a, b)` are within `d_TV(P₁, Q₁) + ε`: `|P₁ K − Q₁ L| ≤ |P₁ − Q₁| K + Q₁ |K − L|`
summed over `b` and averaged over `Q₁`. Iterating over the stages gives the bound for a circuit
with `N` rounds of feed-forward as the sum of the per-round bounds.

**Scope restriction (feed-forward):** the branch-wise bound `hε` is a hypothesis: that, conditioned
on the committed outcome `a`, the remainder of the physical circuit is a non-adaptive circuit
whose noisy committed readout has the law `K a`, with noise independent of `a`, is not derived
from a labelled adaptive stabilizer circuit. Documented in
`docs/paper-gaps/zhou24_aft_adaptivity.tex`. -/
theorem tvDist_feedForward_le {α β : Type*} [Fintype α] [Fintype β] (P₁ Q₁ : α → ℝ)
    (K L : α → β → ℝ) (hQ₀ : ∀ a, 0 ≤ Q₁ a) (hQ₁ : ∑ a, Q₁ a = 1) (hK₀ : ∀ a b, 0 ≤ K a b)
    (hK₁ : ∀ a, ∑ b, K a b = 1) {ε : ℝ} (hε : ∀ a, tvDist (K a) (L a) ≤ ε) :
    tvDist (fun x : α × β => P₁ x.1 * K x.1 x.2) (fun x => Q₁ x.1 * L x.1 x.2) ≤
      tvDist P₁ Q₁ + ε := by
  unfold ComposableFT.tvDist
  rw [Fintype.sum_prod_type]
  have hb : ∀ a, ∑ b, |P₁ a * K a b - Q₁ a * L a b| ≤
      |P₁ a - Q₁ a| + Q₁ a * (2 * ε) := by
    intro a
    have h1 : ∀ b, |P₁ a * K a b - Q₁ a * L a b| ≤
        |P₁ a - Q₁ a| * K a b + Q₁ a * |K a b - L a b| := by
      intro b
      calc |P₁ a * K a b - Q₁ a * L a b|
          = |(P₁ a - Q₁ a) * K a b + Q₁ a * (K a b - L a b)| := by ring_nf
        _ ≤ |(P₁ a - Q₁ a) * K a b| + |Q₁ a * (K a b - L a b)| := abs_add_le _ _
        _ = |P₁ a - Q₁ a| * K a b + Q₁ a * |K a b - L a b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hK₀ a b), abs_of_nonneg (hQ₀ a)]
    have h2 : ∑ b, |K a b - L a b| ≤ 2 * ε := by
      have := hε a
      unfold ComposableFT.tvDist at this
      linarith
    calc ∑ b, |P₁ a * K a b - Q₁ a * L a b|
        ≤ ∑ b, (|P₁ a - Q₁ a| * K a b + Q₁ a * |K a b - L a b|) := Finset.sum_le_sum fun b _ => h1 b
      _ = |P₁ a - Q₁ a| + Q₁ a * ∑ b, |K a b - L a b| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK₁, mul_one]
      _ ≤ |P₁ a - Q₁ a| + Q₁ a * (2 * ε) := by
        gcongr
        exact hQ₀ a
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ univ) => hb a
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hQ₁, one_mul] at hsum
  linarith

end AFT
