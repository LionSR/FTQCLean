/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import FTQCLean.Clifford.Counting
import QICLean.Algebra.PartialTrace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Physical noise models of Chapter 1: `Z ⊗ Z` dephasing, Rabi oscillations, Clifford twirls

Three models from Gottesman's Chapter 1, complementing `FTQCLean.Quantum.Channel.ErrorModels`.

* **Dephasing from an environment qubit** (eqs. (1.14)-(1.15)): the evolution
  `e^{-iωt Z ⊗ Z}` of a system qubit and an environment qubit in `|+⟩`, followed by the partial
  trace over the environment, is the equal mixture of the rotations `R_{±ωt}`, hence the
  dephasing channel `R_{(1 - cos 2ωt)/2}`. The exponential is Mathlib's `NormedSpace.exp` of
  matrices.
* **Damped Rabi oscillations** (eqs. (1.17)-(1.19)): a complete dephasing at time `t₀` in a Rabi
  oscillation `cos(Ω_R t)|0⟩ + sin(Ω_R t)|1⟩` leaves, at time `t₀ + t'`, the state
  `sin²(Ω_R t₀) I + cos(2Ω_R t₀) ρ(t')`.
* **Clifford twirls** (Section 1.2.3, on `n` qubits): averaging a Pauli channel over the
  conjugations by a group acting transitively on the non-identity Pauli operators gives a
  depolarizing channel. Applied to the Clifford group modulo phases (`PauliAut ι`), whose action
  on the binary symplectic vectors is transitive on the nonzero ones (from the transitivity of
  the symplectic group and the surjectivity of `PauliAut.toSymplectic`), this is the `n`-qubit
  Clifford twirl. The one-qubit case with the cyclic Clifford subgroup is
  `map_cliffordTwirl` in `ErrorModels`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 1.2.2 (pp. 12-14), Section 1.2.3 (pp. 14-15); Section 7.1 (proof of Theorem 7.1) for the
transitivity of the Clifford group.

## Main definitions

* `zzCoupling θ`, `plusProj`: the coupling `e^{-iθ Z ⊗ Z}` and the environment state `|+⟩⟨+|`.
* `rabi θ`, `rabiState θ`: the Rabi rotation `e^{-iθY}` and the state `ρ(θ)`.
* `depolDist v₀ p₀ S`: the depolarizing distribution.
* `PauliAut.sympAction`: the action of the Clifford group modulo phases on Pauli labels.
* `cliffordRep φ`: a Clifford unitary acting on the Pauli group as `φ`.

## Main statements

* `exp_zz`: `e^{-iθ Z ⊗ Z} = zzCoupling θ`.
* `partialTraceRight_zzCoupling`, `partialTraceRight_zzCoupling_eq_dephasing`: eq. (1.15).
* `rabi_dephase_rabi`, `rabi_dephase_rabi_apply_one_one`: eqs. (1.17)-(1.19) and the damped
  oscillation of the probability of `1`.
* `sum_inv_smul_mul_eq`: averages over a group acting transitively on the non-identity labels.
* `average_conj_pauliMixture`: twirling a Pauli channel over such a group gives a depolarizing
  channel.
* `PauliAut.exists_symplecticMatrix_mulVec_eq`: the Clifford group acts transitively on the
  non-identity Pauli operators.
* `cliffordTwirl_pauliMixture`: **the `n`-qubit Clifford twirl of a Pauli channel is
  depolarizing**.
-/

open Matrix
open scoped Kronecker

/-! ### Dephasing from an interaction with an environment qubit -/

section ZZCoupling

/-- The sign `±1` of `Z` on a basis state: `Z |a⟩ = zSign a |a⟩`. -/
def zSign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

/-- The evolution `e^{-iθ Z ⊗ Z}` (`θ = ω t`) of a system qubit coupled to an environment
qubit by the Hamiltonian `ω Z ⊗ Z` (Gottesman, eq. (1.14)): the rotation `R_θ` of the system
when the environment is `|0⟩`, and `R_{-θ}` when it is `|1⟩`. -/
noncomputable def zzCoupling (θ : ℝ) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  diagonal fun p => Qubit.rot (if p.2 = 0 then θ else -θ) p.1 p.1

theorem pauliZ_kronecker_pauliZ :
    pauliZ ⊗ₖ pauliZ = diagonal fun p : ZMod 2 × ZMod 2 => zSign p.1 * zSign p.2 := by
  rw [pauliZ, diagonal_kronecker_diagonal]
  rfl

/-- **The coupling is `e^{-iθ Z ⊗ Z}`.** -/
theorem exp_zz (θ : ℝ) :
    NormedSpace.exp ((-(θ : ℂ) * Complex.I) • (pauliZ ⊗ₖ pauliZ)) = zzCoupling θ := by
  rw [pauliZ_kronecker_pauliZ, ← diagonal_smul, exp_diagonal, Pi.exp_def, zzCoupling]
  congr 1
  funext p
  have hv : (1 : ZMod 2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one p.1 with h1 | h1 <;> rcases F2.eq_zero_or_eq_one p.2 with h2 | h2 <;>
    simp only [Pi.smul_apply, smul_eq_mul, h1, h2, zSign, Qubit.rot, diagonal_apply_eq,
      ← Complex.exp_eq_exp_ℂ, ↓reduceIte, one_ne_zero, hv, ZMod.val_zero] <;>
    congr 1 <;> push_cast <;> ring

/-- The environment state `|+⟩⟨+|`. -/
noncomputable def plusProj : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun _ _ => 1 / 2

theorem diagonal_mul_mul_conjTranspose_apply {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℂ) (M : Matrix m m ℂ) (x y : m) :
    (diagonal d * M * (diagonal d)ᴴ) x y = d x * M x y * star (d y) := by
  simp [Matrix.mul_apply, diagonal_apply, mul_comm]

/-- **Dephasing from a `Z ⊗ Z` interaction** (Gottesman, eqs. (1.14)-(1.15)): after the
coupling `e^{-iθ Z ⊗ Z}` to an environment qubit in `|+⟩`, the system is in the equal mixture of
`R_θ ρ R_θ†` and `R_{-θ} ρ R_{-θ}†`. -/
theorem partialTraceRight_zzCoupling (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    partialTraceRight (zzCoupling θ * (ρ ⊗ₖ plusProj) * (zzCoupling θ)ᴴ) =
      (rotationMixture θ).map ρ := by
  have hw : ∀ i, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  ext a b
  rw [partialTraceRight_apply, F2.sum_univ_two, zzCoupling, diagonal_mul_mul_conjTranspose_apply,
    diagonal_mul_mul_conjTranspose_apply, rotationMixture, KrausFamily.map_mixture hw,
    Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, kroneckerMap_apply, plusProj, Matrix.of_apply, Qubit.rot,
    diagonal_mul_mul_conjTranspose_apply, ↓reduceIte, one_ne_zero, diagonal_apply_eq]
  push_cast
  ring

/-- **The dephasing channel from the `Z ⊗ Z` model** (Gottesman, eq. (1.15)): at time `t`
(`θ = ω t`) the system undergoes the dephasing channel `R_{(1 - cos 2θ)/2}`. -/
theorem partialTraceRight_zzCoupling_eq_dephasing (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    partialTraceRight (NormedSpace.exp ((-(θ : ℂ) * Complex.I) • (pauliZ ⊗ₖ pauliZ)) *
        (ρ ⊗ₖ plusProj) * (NormedSpace.exp ((-(θ : ℂ) * Complex.I) • (pauliZ ⊗ₖ pauliZ)))ᴴ) =
      (dephasingChannel ((1 - Real.cos (2 * θ)) / 2)).map ρ := by
  rw [exp_zz, partialTraceRight_zzCoupling, map_rotationMixture]

end ZZCoupling

/-! ### Damped Rabi oscillations -/

section Rabi

/-- The Rabi rotation `e^{-iθY} = cos θ I - i sin θ Y`, which takes `|0⟩` to
`cos θ |0⟩ + sin θ |1⟩` (Gottesman, Section 1.2.2, p. 13, with `θ = Ω_R t`). -/
noncomputable def rabi (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) - (Complex.I * Real.sin θ) • pauliY

@[simp] theorem rabi_apply_zero_zero (θ : ℝ) : rabi θ 0 0 = Real.cos θ := by simp [rabi]
@[simp] theorem rabi_apply_zero_one (θ : ℝ) : rabi θ 0 1 = -Real.sin θ := by
  simp only [rabi, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_zero_one',
    pauliY_apply_zero_one, mul_zero, zero_sub]
  linear_combination (Real.sin θ : ℂ) * Complex.I_sq
@[simp] theorem rabi_apply_one_zero (θ : ℝ) : rabi θ 1 0 = Real.sin θ := by
  simp [rabi, mul_comm Complex.I, mul_assoc]
@[simp] theorem rabi_apply_one_one (θ : ℝ) : rabi θ 1 1 = Real.cos θ := by simp [rabi]

/-- The state `ρ(θ) = |ψ(θ)⟩⟨ψ(θ)|` of a Rabi oscillation started in `|0⟩`,
`|ψ(θ)⟩ = cos θ |0⟩ + sin θ |1⟩`. -/
noncomputable def rabiState (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  rabi θ * single 0 0 1 * (rabi θ)ᴴ

theorem rabiState_apply (θ : ℝ) (a b : ZMod 2) :
    rabiState θ a b = rabi θ a 0 * star (rabi θ b 0) := by
  simp [rabiState, Matrix.mul_apply, F2.sum_univ_two, single_apply]

/-- The probability of `1` in a Rabi oscillation is `sin² θ`. -/
theorem rabiState_apply_one_one (θ : ℝ) : rabiState θ 1 1 = (Real.sin θ ^ 2 : ℝ) := by
  rw [rabiState_apply, rabi_apply_one_zero, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- **Decay of Rabi oscillations by dephasing** (Gottesman, eqs. (1.17)-(1.19)): a complete
dephasing (a "quantum jump") at time `t₀` (`θ₀ = Ω_R t₀`), followed by the Rabi evolution for
the time `t' = t - t₀` (`θ' = Ω_R t'`), leaves the state `sin²(θ₀) I + cos(2θ₀) ρ(θ')`. -/
theorem rabi_dephase_rabi (θ₀ θ' : ℝ) :
    rabi θ' * (dephasingChannel (1 / 2)).map (rabiState θ₀) * (rabi θ')ᴴ =
      ((Real.sin θ₀ ^ 2 : ℝ) : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) +
        ((Real.cos (2 * θ₀) : ℝ) : ℂ) • rabiState θ' := by
  have h1 := Complex.cos_sq_add_sin_sq (θ' : ℂ)
  have hc2 := Real.cos_two_mul' θ₀
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, F2.sum_univ_two, conjTranspose_apply,
        map_dephasingChannel_half_apply,
      rabiState_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
      one_apply_zero_one', one_apply_one_zero', rabi_apply_zero_zero, rabi_apply_zero_one,
      rabi_apply_one_zero, rabi_apply_one_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.star_def, Complex.conj_ofReal, map_neg, hc2] <;>
    push_cast <;>
    first | ring1 | linear_combination Complex.sin (θ₀ : ℂ) ^ 2 * h1

/-- The probability of `1` after a dephasing at `θ₀`: a Rabi oscillation of reduced amplitude,
`sin²(θ₀) + cos(2θ₀) sin²(θ')` (Gottesman, Figure 1.3). -/
theorem rabi_dephase_rabi_apply_one_one (θ₀ θ' : ℝ) :
    (rabi θ' * (dephasingChannel (1 / 2)).map (rabiState θ₀) * (rabi θ')ᴴ) 1 1 =
      ((Real.sin θ₀ ^ 2 + Real.cos (2 * θ₀) * Real.sin θ' ^ 2 : ℝ) : ℂ) := by
  rw [rabi_dephase_rabi, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    rabiState_apply_one_one, one_apply_eq]
  push_cast
  ring

end Rabi

/-! ### Twirling over a group acting transitively on the non-identity Paulis -/

section GroupTwirl

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : Type*} [Group G] [Fintype G]
  [MulAction G V]

/-- For a group acting on the labels, fixing `v₀` and transitive on the other labels, the
average `∑_g p(g⁻¹ w)` over the group is the same for every label `w ≠ v₀`:
`(|V| - 1) ∑_g p(g⁻¹ w) = |G| ∑_{v ≠ v₀} p(v)`. -/
theorem sum_inv_smul_mul_eq (v₀ : V) (hfix : ∀ g : G, g • v₀ = v₀)
    (htrans : ∀ v w : V, v ≠ v₀ → w ≠ v₀ → ∃ g : G, g • v = w) (p : V → ℝ) {w : V}
    (hw : w ≠ v₀) :
    (∑ g : G, p (g⁻¹ • w)) * ((Fintype.card V : ℝ) - 1) =
      Fintype.card G * ∑ v ∈ univ.erase v₀, p v := by
  set f : V → ℝ := fun u => ∑ g : G, p (g⁻¹ • u) with hf
  have hinv : ∀ (h : G) (u : V), f (h • u) = f u := fun h u => by
    simp only [hf]
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => by simp [mul_smul]
  have hconst : ∀ u, u ≠ v₀ → f u = f w := fun u hu => by
    obtain ⟨h, rfl⟩ := htrans u w hu hw
    exact (hinv h u).symm
  have hfix' : ∀ (g : G) (u : V), g • u = v₀ ↔ u = v₀ := fun g u => by
    constructor
    · intro h
      exact (eq_inv_smul_iff.mpr h).trans (hfix g⁻¹)
    · rintro rfl
      exact hfix g
  have hsum : ∑ u ∈ univ.erase v₀, f u = Fintype.card G * ∑ v ∈ univ.erase v₀, p v := by
    simp only [hf]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_nbij' (fun u => g⁻¹ • u) (fun v => g • v) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      exact fun h => hu ((hfix' g⁻¹ u).mp h)
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
      exact fun h => hv ((hfix' g v).mp h)
    · intro u _
      simp
    · intro v _
      simp
    · intro u _
      rfl
  have hcard : ((univ.erase v₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v₀⟩)]
    simp
  rw [← hsum, ← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Nat.cast_one, mul_one]
  exact (hconst u (Finset.ne_of_mem_erase hu)).symm

/-- The depolarizing distribution: probability `p₀` on the identity label `v₀`, and the rest
`S` spread evenly over the other labels. -/
noncomputable def depolDist (v₀ : V) (p₀ S : ℝ) (v : V) : ℝ :=
  if v = v₀ then p₀ else S / ((Fintype.card V : ℝ) - 1)

variable {n : Type} [Fintype n] [DecidableEq n] (F : HermitianErrorBasis V n)

/-- **Twirling a Pauli channel into a depolarizing channel** (Gottesman, Section 1.2.3: the
depolarizing channel is the Pauli channel symmetric under the Clifford group). Let a finite
group `G` act on the labels of a Hermitian error basis, fixing the identity label `v₀` and
transitive on the others, through unitaries `U_g` with `U_g σ_v U_gᴴ = c σ_{g v}`, `|c| = 1`.
Averaging the conjugates `U_g E_p(U_gᴴ ρ U_g) U_gᴴ` of a Pauli channel `E_p` gives the Pauli
channel that keeps `p(v₀)` and spreads the total error probability evenly over the other
labels. -/
theorem average_conj_pauliMixture (v₀ : V) (hfix : ∀ g : G, g • v₀ = v₀)
    (htrans : ∀ v w : V, v ≠ v₀ → w ≠ v₀ → ∃ g : G, g • v = w) (U : G → Matrix n n ℂ)
    (c : G → V → ℂ) (hc : ∀ g v, star (c g v) * c g v = 1)
    (hU : ∀ g v, U g * F.op v * (U g)ᴴ = c g v • F.op (g • v)) {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (ρ : Matrix n n ℂ) :
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, U g * (F.pauliMixture p).map ((U g)ᴴ * ρ * U g) * (U g)ᴴ =
      (F.pauliMixture (depolDist v₀ (p v₀) (∑ v ∈ univ.erase v₀, p v))).map ρ := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hq : ∀ v, 0 ≤ depolDist v₀ (p v₀) (∑ v ∈ univ.erase v₀, p v) v := fun v => by
    unfold depolDist
    split_ifs
    · exact hp v₀
    · exact div_nonneg (Finset.sum_nonneg fun u _ => hp u) (by linarith)
  have hterm : ∀ g : G, U g * (F.pauliMixture p).map ((U g)ᴴ * ρ * U g) * (U g)ᴴ =
      ∑ v, (p (g⁻¹ • v) : ℂ) • (F.op v * ρ * F.op v) := fun g => by
    rw [F.conj_map_pauliMixture (MulAction.toPerm g) (c g) (hc g) (hU g) hp ρ,
      F.map_pauliMixture (p := p ∘ (MulAction.toPerm g).symm) fun v => hp _]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm, F.map_pauliMixture hq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  by_cases hv : v = v₀
  · subst hv
    simp only [depolDist, ↓reduceIte, hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · have h := sum_inv_smul_mul_eq v₀ hfix htrans p hv
    have hV2 : (2 : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨v, v₀, hv⟩
    have hG' : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have heq : ∑ g : G, p (g⁻¹ • v) =
        Fintype.card G * (∑ u ∈ univ.erase v₀, p u) / ((Fintype.card V : ℝ) - 1) := by
      rw [eq_div_iff (by linarith)]
      exact h
    simp only [depolDist, hv, ↓reduceIte]
    rw [← Complex.ofReal_sum, heq]
    push_cast
    field_simp

end GroupTwirl

/-! ### The Clifford twirl of a Pauli channel on `n` qubits -/

section CliffordTwirl

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The action of the Clifford group modulo phases on the binary symplectic vectors labelling the
Pauli operators, through the symplectic matrices. -/
@[instance_reducible]
def PauliAut.sympAction : MulAction (PauliAut ι) (Symp ι F2) where
  smul φ v := φ.symplecticMatrix *ᵥ v
  one_smul v := by
    change (1 : PauliAut ι).symplecticMatrix *ᵥ v = v
    rw [PauliAut.symplecticMatrix_one, one_mulVec]
  mul_smul φ ψ v := by
    change (φ * ψ).symplecticMatrix *ᵥ v = φ.symplecticMatrix *ᵥ (ψ.symplecticMatrix *ᵥ v)
    rw [PauliAut.symplecticMatrix_mul, mulVec_mulVec]

/-- **The Clifford group acts transitively on the non-identity Pauli operators** (Gottesman,
proof of Theorem 7.1: for any two errors `E, F ≠ I` some Clifford element maps `E` to `F`, up to a
sign): for nonzero `v`, `w` some automorphism has symplectic matrix taking `v` to `w`. -/
theorem PauliAut.exists_symplecticMatrix_mulVec_eq {v w : Symp ι F2} (hv : v ≠ 0)
    (hw : w ≠ 0) : ∃ φ : PauliAut ι, φ.symplecticMatrix *ᵥ v = w := by
  obtain ⟨f, hf, hfv⟩ := LinearMap.BilinForm.exists_isometry_apply_eq Symp.form_nondegenerate
    Symp.form_isAlt hv hw
  set A := LinearMap.toMatrix' (f : Symp ι F2 →ₗ[F2] Symp ι F2) with hAdef
  have hcol : ∀ c, (fun r => A r c) = f (Pi.single c 1) := fun c => funext fun r =>
    LinearMap.toMatrix'_apply _ _ _
  have hA : A ∈ Matrix.symplecticGroup ι F2 := by
    rw [SymplecticGroup.mem_iff']
    ext a b
    have hJ := Matrix.transpose_mul_J_mul_apply (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) a b
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at hJ
    have hsingle : ∀ c, (fun r => (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) r c) = Pi.single c 1 :=
      fun c => funext fun r => by simp [Matrix.one_apply, Pi.single_apply]
    rw [Matrix.transpose_mul_J_mul_apply, hJ, hcol, hcol, hf, hsingle, hsingle]
  obtain ⟨φ, hφ⟩ := PauliAut.toSymplectic_surjective ⟨A, hA⟩
  refine ⟨φ, ?_⟩
  have h : φ.symplecticMatrix = A := congrArg Subtype.val hφ
  rw [h, hAdef, LinearMap.toMatrix'_mulVec]
  exact hfv

/-- A Clifford unitary acting on the Pauli group as `φ`. -/
noncomputable def cliffordRep (φ : PauliAut ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  (((Classical.choose (Clifford.conjAut_surjective φ) : Clifford ι) :
    Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)

theorem cliffordRep_conj (φ : PauliAut ι) (P : Pauli ι) :
    cliffordRep φ * toMatrix P * (cliffordRep φ)ᴴ = toMatrix (φ P) := by
  have h := Classical.choose_spec (Clifford.conjAut_surjective φ)
  rw [cliffordRep, ← Clifford.toMatrix_conjAut, h]

/-- A Clifford unitary maps the Hermitian Pauli matrix of `v` to `±` that of `φ v`. -/
theorem cliffordRep_conj_herm (φ : PauliAut ι) (v : Symp ι F2) :
    ∃ c : ℂ, star c * c = 1 ∧ cliffordRep φ * toMatrix (herm v) * (cliffordRep φ)ᴴ =
      c • toMatrix (herm (φ.symplecticMatrix *ᵥ v)) := by
  rw [cliffordRep_conj]
  have hH : (φ (herm v)).IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self, ← map_mul,
      (GenPauli.isHermitian_iff_mul_self).mp (isHermitian_herm v), map_one]
  have hsymp : (φ (herm v)).toSymp = φ.symplecticMatrix *ᵥ v := by
    rw [PauliAut.toSymp_apply, toSymp_herm]
  rcases isHermitian_iff_eq_herm.mp hH with h | h
  · refine ⟨1, by simp, ?_⟩
    rw [one_smul, ← hsymp]
    exact congrArg toMatrix h
  · refine ⟨-1, by simp, ?_⟩
    rw [neg_one_smul, ← hsymp, ← toMatrix_neg]
    exact congrArg toMatrix h

/-- **The `n`-qubit Clifford twirl of a Pauli channel is a depolarizing channel** (Gottesman,
Section 1.2.3, generalized to `n` qubits): averaging the conjugates of a Pauli channel `E_p` by
the Clifford group (modulo phases) gives the Pauli channel that keeps the no-error probability
`p(I)` and spreads the total error probability `∑_{P ≠ I} p(P)` evenly over the `4^n - 1`
non-identity Pauli operators. The key input is the transitivity of the Clifford group on the
non-identity Pauli operators. -/
theorem cliffordTwirl_pauliMixture [Fintype (PauliAut ι)] {p : Symp ι F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    ((Fintype.card (PauliAut ι) : ℂ)⁻¹) • ∑ φ : PauliAut ι, cliffordRep φ *
        ((hermBasis ι).pauliMixture p).map ((cliffordRep φ)ᴴ * ρ * cliffordRep φ) *
        (cliffordRep φ)ᴴ =
      ((hermBasis ι).pauliMixture
        (depolDist 0 (p 0) (∑ v ∈ Finset.univ.erase 0, p v))).map ρ := by
  let _ := PauliAut.sympAction (ι := ι)
  choose c hc hconj using cliffordRep_conj_herm (ι := ι)
  refine average_conj_pauliMixture (hermBasis ι) 0 (fun φ => mulVec_zero _)
    (fun v w hv hw => PauliAut.exists_symplecticMatrix_mulVec_eq hv hw) cliffordRep c hc
    (fun φ v => ?_) hp ρ
  rw [hermBasis_op, hermBasis_op]
  exact hconj φ v

end CliffordTwirl
