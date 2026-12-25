/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UpperBounds

/-!
# Entanglement-breaking weight of Pauli noise

This file proves the channel half of the entanglement-breaking percolation bound on fault
tolerance (`docs/new-results/percolation-upper-bounds.tex`, Lemma 2.2, Lemma 2.4 and
Lemma 6.1).

A qubit channel `N` has *entanglement-breaking (EB) weight* `r` if `N = (1 - r) M + r E` with
`M` a channel and `E` entanglement breaking. An EB channel is a measure-and-prepare channel
`E ρ = ∑ⱼ Tr (Fⱼ ρ) σⱼ` (`IsMeasurePrepare`); on a wire segment of a circuit it cuts the qubit
from everything it was entangled with. The weight is the probability with which the noise of one
time step cuts the wire.

* **Every Pauli channel has EB weight `2 p_err`** (`pauliChannel_eq`): with
  `p_err = p_X + p_Y + p_Z`,
  `∑ₐ pₐ σₐ ρ σₐ = (1 - 2 p_err) ρ + ∑_{a ≠ 0} 2 pₐ Δₐ ρ`, where `Δₐ ρ = (ρ + σₐ ρ σₐ) / 2` is
  the complete dephasing along the axis `a`, a measure-and-prepare channel
  (`dephaseAxis_eq_measurePrepare`, `isMeasurePrepare_dephaseAxis`). The EB part is again
  measure-and-prepare (`isMeasurePrepare_ebPart`).
* **Dephasing** `(1 - p) ρ + p Z ρ Z = (1 - 2 p) ρ + 2 p Δ_Z ρ` (`dephasing_eq`): EB weight
  `2 p`, positive for every `p > 0`, although the dephasing channel has positive quantum capacity
  `1 - h(p)` for every `p < 1 / 2`.
* **Depolarizing** `(1 - q) ρ + q Tr(ρ) I / 2 = (1 - 3 q / 2) ρ + (q / 2) ∑_{a ≠ 0} Δₐ ρ`
  (`depolarizing_eq`): EB weight `3 q / 2`.
* **A measure-and-prepare qubit channel has entanglement fidelity at most `1 / 2`**
  (`re_entFid_le_half`), and a mixture `(1 - δ) E + δ Λ` with `E` measure-and-prepare and `Λ` of
  entanglement fidelity at most `1` has entanglement fidelity at most `1 / 2 + δ / 2`
  (`re_entFid_mixture_le`). This is what "no stored qubit survives" means quantitatively.
* **Dephasing the control of a CNOT splits the gate** (`dephaseCtrl_cnot`): complete
  `Z`-dephasing of the control after a CNOT is the separable instrument with Kraus operators
  `|j⟩⟨j| ⊗ Xʲ`; complete `X`-dephasing of the target is the separable instrument with Kraus
  operators `Zˢ ⊗ |±⟩⟨±|` (`dephaseTarget_cnot`). Neither merges the clusters of the two
  qubits (used in Section 6 of the note).

## Main definitions

* `PercolationUpperBound.pauliChannel`, `dephaseAxis`, `dephasing`, `depolarizing`.
* `PercolationUpperBound.IsMeasurePrepare`, `entFid`.
* `PercolationUpperBound.cnot`, `dephaseCtrl`, `dephaseTarget`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

/-! ### Pauli channels -/

/-- The Pauli channel with probabilities `p a` of the Pauli matrices `σ_a` (`σ_0 = I`). -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) (ρ : M2) : M2 :=
  ∑ a, (p a : ℂ) • (pauli a * ρ * pauli a)

/-- Complete dephasing along the Pauli axis `a`: `Δₐ ρ = (ρ + σₐ ρ σₐ) / 2`. -/
noncomputable def dephaseAxis (a : Fin 4) (ρ : M2) : M2 := (1 / 2 : ℂ) • (ρ + pauli a * ρ * pauli a)

/-- The sign `±1` of the outcome `s` of a Pauli measurement. -/
def sgn (s : Fin 2) : ℝ := if s = 0 then 1 else -1

theorem sgn_mul_self (s : Fin 2) : sgn s * sgn s = 1 := by
  fin_cases s <;> norm_num [sgn]

/-- A two-by-two identity: `ρ + σₐ ρ σₐ = Tr(ρ) I + Tr(σₐ ρ) σₐ` for a non-identity Pauli
matrix. -/
theorem add_pauli_conj (a : Fin 4) (ha : a ≠ 0) (ρ : M2) :
    ρ + pauli a * ρ * pauli a = ρ.trace • (1 : M2) + (pauli a * ρ).trace • pauli a := by
  rw [Matrix.eta_fin_two ρ]
  fin_cases a
  · exact absurd rfl ha
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, Fin.sum_univ_two, trace] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- **Complete dephasing is measure-and-prepare**: measure `σₐ`, and on outcome `±1` prepare the
eigenstate `(1 ± σₐ) / 2`. -/
theorem dephaseAxis_eq_measurePrepare (a : Fin 4) (ha : a ≠ 0) (ρ : M2) :
    dephaseAxis a ρ = ∑ s : Fin 2, (proj a (sgn s) * ρ).trace • proj a (sgn s) := by
  rw [dephaseAxis, add_pauli_conj a ha, Fin.sum_univ_two]
  simp only [proj, sgn, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.smul_mul, Matrix.add_mul,
    Matrix.one_mul, trace_smul, trace_add, smul_eq_mul]
  push_cast
  simp only [neg_smul, one_smul]
  module

/-- A qubit channel is *measure-and-prepare* (entanglement breaking): it measures a POVM
`F` and prepares the state `σ j` on outcome `j`. -/
def IsMeasurePrepare (E : M2 → M2) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (F σ : κ → M2), (∀ j, (F j).PosSemidef) ∧ ∑ j, F j = 1 ∧
    (∀ j, IsState (σ j)) ∧ ∀ ρ, E ρ = ∑ j, (F j * ρ).trace • σ j

theorem sum_proj (a : Fin 4) : ∑ s : Fin 2, proj a (sgn s) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [proj, sgn, Fin.isValue, ↓reduceIte, one_ne_zero]
  push_cast
  module

theorem isMeasurePrepare_dephaseAxis (a : Fin 4) (ha : a ≠ 0) :
    IsMeasurePrepare (dephaseAxis a) :=
  ⟨Fin 2, inferInstance, fun s => proj a (sgn s), fun s => proj a (sgn s),
    fun s => (isState_proj ha (sgn_mul_self s)).1, sum_proj a,
    fun s => isState_proj ha (sgn_mul_self s), dephaseAxis_eq_measurePrepare a ha⟩

/-- The non-identity Pauli indices `1, 2, 3`. -/
def nonId : Finset (Fin 4) := univ.erase 0

theorem sum_nonId {M : Type*} [AddCommGroup M] (f : Fin 4 → M) :
    ∑ a ∈ nonId, f a = ∑ x : Fin 3, f x.succ := by
  rw [nonId, Finset.sum_erase_eq_sub (mem_univ _), Fin.sum_univ_succ, add_sub_cancel_left]

/-- The entanglement-breaking part `∑_{a ≠ 0} cₐ Δₐ` of a Pauli channel. -/
noncomputable def ebPart (c : Fin 4 → ℝ) (ρ : M2) : M2 := ∑ a ∈ nonId, (c a : ℂ) • dephaseAxis a ρ

/-- **The EB part is measure-and-prepare**: for weights `cₐ ≥ 0` with `c₁ + c₂ + c₃ = 1`, the
mixture `∑_{a ≠ 0} cₐ Δₐ` measures a random Pauli axis and prepares an eigenstate. -/
theorem isMeasurePrepare_ebPart {c : Fin 4 → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hc1 : ∑ a ∈ nonId, c a = 1) : IsMeasurePrepare (ebPart c) := by
  rw [sum_nonId] at hc1
  refine ⟨Fin 3 × Fin 2, inferInstance, fun x => (c x.1.succ : ℂ) • proj x.1.succ (sgn x.2),
    fun x => proj x.1.succ (sgn x.2), fun x => ?_, ?_, fun x => ?_, fun ρ => ?_⟩
  · refine (isState_proj (Fin.succ_ne_zero _) (sgn_mul_self _)).1.smul ?_
    exact Complex.zero_le_real.mpr (hc _)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.smul_sum, sum_proj, ← Finset.sum_smul, ← Complex.ofReal_sum, hc1]
    simp
  · exact isState_proj (Fin.succ_ne_zero _) (sgn_mul_self _)
  · rw [ebPart, sum_nonId, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [dephaseAxis_eq_measurePrepare _ (Fin.succ_ne_zero a), Finset.smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]

/-- **Every Pauli channel has entanglement-breaking weight `2 p_err`** (the note, Lemma 2.2):
`∑ₐ pₐ σₐ ρ σₐ = (1 - 2 p_err) ρ + ∑_{a ≠ 0} 2 pₐ Δₐ ρ` with `p_err = ∑_{a ≠ 0} pₐ`. -/
theorem pauliChannel_eq {p : Fin 4 → ℝ} (hp : ∑ a, p a = 1) (ρ : M2) :
    pauliChannel p ρ =
      ((1 - 2 * ∑ a ∈ nonId, p a : ℝ) : ℂ) • ρ + ebPart (fun a => 2 * p a) ρ := by
  rw [Fin.sum_univ_four] at hp
  have h0 : p 0 = 1 - p 1 - p 2 - p 3 := by linarith
  have hp0 : pauli 0 = 1 := rfl
  rw [pauliChannel, ebPart, sum_nonId, sum_nonId, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_three, hp0, h0]
  simp only [dephaseAxis, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.one_mul,
    Matrix.mul_one]
  have h3 : (Fin.succ (2 : Fin 3)) = 3 := rfl
  rw [h3]
  push_cast
  module

/-- The dephasing channel `(1 - p) ρ + p Z ρ Z`. -/
noncomputable def dephasing (p : ℝ) (ρ : M2) : M2 :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauli 3 * ρ * pauli 3)

/-- **Dephasing has EB weight `2 p`**: `(1 - p) ρ + p Z ρ Z = (1 - 2 p) ρ + 2 p Δ_Z ρ`. -/
theorem dephasing_eq (p : ℝ) (ρ : M2) :
    dephasing p ρ = ((1 - 2 * p : ℝ) : ℂ) • ρ + ((2 * p : ℝ) : ℂ) • dephaseAxis 3 ρ := by
  rw [dephasing, dephaseAxis]
  push_cast
  module

/-- The depolarizing channel `(1 - q) ρ + q Tr(ρ) I / 2` (replacement by the maximally mixed
state with probability `q`; `q = 4 p / 3` for eq. (1.20) of Gottesman's notes). -/
noncomputable def depolarizing (q : ℝ) (ρ : M2) : M2 :=
  ((1 - q : ℝ) : ℂ) • ρ + ((q / 2 : ℝ) * ρ.trace) • (1 : M2)

/-- The three non-identity Pauli conjugations add up to `2 Tr(ρ) I - ρ`. -/
theorem sum_pauli_conj (ρ : M2) :
    pauli 1 * ρ * pauli 1 + pauli 2 * ρ * pauli 2 + pauli 3 * ρ * pauli 3 =
      (2 * ρ.trace) • (1 : M2) - ρ := by
  rw [Matrix.eta_fin_two ρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Fin.sum_univ_two, trace] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- **Depolarizing noise has EB weight `3 q / 2`**:
`(1 - q) ρ + q Tr(ρ) I / 2 = (1 - 3 q / 2) ρ + (q / 2) ∑_{a ≠ 0} Δₐ ρ`. -/
theorem depolarizing_eq (q : ℝ) (ρ : M2) :
    depolarizing q ρ = ((1 - 3 * q / 2 : ℝ) : ℂ) • ρ + ebPart (fun _ => q / 2) ρ := by
  have h := sum_pauli_conj ρ
  have h3 : (Fin.succ (2 : Fin 3)) = 3 := rfl
  rw [depolarizing, ebPart, sum_nonId, Fin.sum_univ_three]
  simp only [dephaseAxis, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
  have e : pauli 3 * ρ * pauli 3 =
      (2 * ρ.trace) • (1 : M2) - ρ - pauli 1 * ρ * pauli 1 - pauli 2 * ρ * pauli 2 := by
    rw [← h]; abel
  rw [e]
  push_cast
  module

/-! ### Entanglement fidelity -/

/-- The entanglement fidelity `⟨Φ| (id ⊗ E)(Φ) |Φ⟩` of a qubit map with the maximally
entangled state `Φ`: `(1 / 4) ∑_{i j} ⟨i| E(|i⟩⟨j|) |j⟩`. -/
noncomputable def entFid (E : M2 → M2) : ℂ := (1 / 4 : ℂ) * ∑ i, ∑ j, E (single i j 1) i j

/-- The entanglement fidelity of a measure-and-prepare map is `(1 / 4) ∑ⱼ Tr (Fⱼ σⱼ)`. -/
theorem entFid_measurePrepare {κ : Type} [Fintype κ] (F σ : κ → M2) :
    entFid (fun ρ => ∑ j, (F j * ρ).trace • σ j) = (1 / 4 : ℂ) * ∑ j, (F j * σ j).trace := by
  rw [entFid]
  congr 1
  have h : ∀ i j, (∑ k, (F k * single i j 1).trace • σ k) i j = ∑ k, F k j i * σ k i j := by
    intro i j
    simp [Matrix.sum_apply, trace_mul_single]
  simp_rw [h]
  have h2 : ∀ k, (F k * σ k).trace = ∑ i, ∑ j, F k j i * σ k i j := by
    intro k
    simp only [trace, diag_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  simp_rw [h2]
  calc ∑ i, ∑ j, ∑ k, F k j i * σ k i j = ∑ i, ∑ k, ∑ j, F k j i * σ k i j :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, F k j i * σ k i j := Finset.sum_comm

/-- For a qubit state, `I - σ = Y σᵀ Y` is positive semidefinite. -/
theorem posSemidef_one_sub {σ : M2} (hσ : IsState σ) : (1 - σ).PosSemidef := by
  have h : 1 - σ = pauli 2 * σᵀ * (pauli 2)ᴴ := by
    have htr := hσ.2
    rw [trace, Fin.sum_univ_two] at htr
    simp only [Matrix.diag_apply] at htr
    rw [conjTranspose_pauli]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.transpose_apply] <;> ring_nf <;> rw [Complex.I_sq] <;>
      first | linear_combination -htr | ring
  rw [h]
  exact hσ.1.transpose.mul_mul_conjTranspose_same _

/-- **A measure-and-prepare qubit channel has entanglement fidelity at most `1 / 2`.** -/
theorem re_entFid_le_half {E : M2 → M2} (hE : IsMeasurePrepare E) : (entFid E).re ≤ 1 / 2 := by
  obtain ⟨κ, _, F, σ, hF, hF1, hσ, hEq⟩ := hE
  have hE' : E = fun ρ => ∑ j, (F j * ρ).trace • σ j := funext hEq
  rw [hE', entFid_measurePrepare]
  have hle : ∀ j, (F j * σ j).trace.re ≤ (F j).trace.re := by
    intro j
    have h := (hF j).re_trace_mul_nonneg (posSemidef_one_sub (hσ j))
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at h
    linarith
  have htr : ∑ j, (F j).trace.re = 2 := by
    rw [← Complex.re_sum, ← trace_sum, hF1, trace_one]; simp
  have hsum : (∑ j, (F j * σ j).trace).re ≤ 2 := by
    rw [Complex.re_sum, ← htr]
    exact sum_le_sum fun j _ => hle j
  have : ((1 / 4 : ℂ) * ∑ j, (F j * σ j).trace).re = (1 / 4) * (∑ j, (F j * σ j).trace).re := by
    simp [Complex.mul_re]
  rw [this]
  linarith

/-- **The fidelity of a mostly entanglement-breaking channel** (the note, Corollary 3.6): if a
storage channel is the mixture `(1 - δ) E + δ Λ` of a measure-and-prepare channel `E` and a map
`Λ` of entanglement fidelity at most `1` (every channel), its entanglement fidelity is at most
`1 / 2 + δ / 2`. -/
theorem re_entFid_mixture_le {E Λ : M2 → M2} (hE : IsMeasurePrepare E)
    (hΛ : (entFid Λ).re ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (entFid fun ρ => ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ ρ).re ≤ 1 / 2 + δ / 2 := by
  have hlin : entFid (fun ρ => ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ ρ) =
      ((1 - δ : ℝ) : ℂ) * entFid E + (δ : ℂ) * entFid Λ := by
    simp only [entFid, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hlin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have h1 := re_entFid_le_half hE
  nlinarith

/-! ### Dephasing splits a CNOT -/

/-- The CNOT gate, control on the first qubit: `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X`. -/
noncomputable def cnot : M4 := proj 3 1 ⊗ₖ 1 + proj 3 (-1) ⊗ₖ pauli 1

/-- Complete `Z`-dephasing of the first qubit (the control). -/
noncomputable def dephaseCtrl (ρ : M4) : M4 :=
  (1 / 2 : ℂ) • (ρ + (pauli 3 ⊗ₖ 1) * ρ * (pauli 3 ⊗ₖ 1))

/-- Complete `X`-dephasing of the second qubit (the target). -/
noncomputable def dephaseTarget (ρ : M4) : M4 :=
  (1 / 2 : ℂ) • (ρ + (1 ⊗ₖ pauli 1) * ρ * (1 ⊗ₖ pauli 1))

/-- **Dephasing the control of a CNOT splits the gate** (the note, Lemma 6.1): complete
`Z`-dephasing of the control after a CNOT is the instrument with the *product* Kraus operators
`|j⟩⟨j| ⊗ Xʲ`. Conditioned on the outcome `j`, the two qubits are acted on separately, so the
gate does not join their clusters. -/
theorem dephaseCtrl_cnot (ρ : M4) :
    dephaseCtrl (cnot * ρ * cnotᴴ) =
      (proj 3 1 ⊗ₖ 1) * ρ * (proj 3 1 ⊗ₖ 1)ᴴ +
        (proj 3 (-1) ⊗ₖ pauli 1) * ρ * (proj 3 (-1) ⊗ₖ pauli 1)ᴴ := by
  have hP : ∀ s : ℝ, (proj 3 s)ᴴ = proj 3 s := fun s => by
    simp [proj, conjTranspose_smul, conjTranspose_add, conjTranspose_pauli]
  simp only [cnot, dephaseCtrl, conjTranspose_add, conjTranspose_kronecker, hP,
    conjTranspose_one, conjTranspose_pauli]
  ext x y
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [proj, pauli, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply] <;> ring

/-- **Dephasing the target of a CNOT in the `X` basis splits the gate**: the instrument has the
product Kraus operators `Zˢ ⊗ |±⟩⟨±|` (phase kickback). -/
theorem dephaseTarget_cnot (ρ : M4) :
    dephaseTarget (cnot * ρ * cnotᴴ) =
      (1 ⊗ₖ proj 1 1) * ρ * (1 ⊗ₖ proj 1 1)ᴴ +
        (pauli 3 ⊗ₖ proj 1 (-1)) * ρ * (pauli 3 ⊗ₖ proj 1 (-1))ᴴ := by
  have hP : ∀ (a : Fin 4) (s : ℝ), (proj a s)ᴴ = proj a s := fun a s => by
    simp [proj, conjTranspose_smul, conjTranspose_add, conjTranspose_pauli]
  simp only [cnot, dephaseTarget, conjTranspose_add, conjTranspose_kronecker, hP,
    conjTranspose_one, conjTranspose_pauli]
  ext x y
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [proj, pauli, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply] <;> ring

end PercolationUpperBound
