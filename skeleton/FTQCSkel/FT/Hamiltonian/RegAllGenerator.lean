/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityChain

/-!
# Continuous generators with the evolution of an integrable one

Definition 15.2 (p. 308) lets every term of the Hamiltonian vary in time and states no regularity.
A term of the system Hamiltonian that is only integrable during its time step is approximated in
`L¹` by terms continuous during the step **with exactly the same evolution over the step**: the
averages of the term over short windows are continuous and converge in `L¹`, their evolutions
converge to that of the term, and the remaining unitary factor, close to the identity, is the
evolution of a small continuous self-adjoint generator, which is absorbed by a conjugation.

## Main statements

* `NonMarkovianModel.dysonExp_mem_unitary_of_nonneg`: the evolution of an integrable self-adjoint
  generator is unitary at every time.
* `NonMarkovianModel.dysonExp_add_conj`: the evolution of `h + P G P⋆`, `P` the evolution of `h`.
* `NonMarkovianModel.exists_generator_of_norm_sub_one_le`: a unitary near the identity is the
  evolution of a small continuous self-adjoint generator.
* `QHam.integrableOn_cellMat`: the operator of a matrix with integrable entries is integrable.
* `QHam.exists_continuous_generator_tendsto`: the approximation of an integrable term of the
  system Hamiltonian by continuous terms with the same evolution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), the proof of Lemma 15.6 (p. 309, eq. (15.43) and the
remark on terms that do not vary smoothly).
-/

open MeasureTheory Set Filter Topology

namespace NonMarkovianModel

variable {A : Type*} [CStarAlgebra A]

-- SKEL unit=g15.ra_generator size=S route=as dysonExp_mem_unitary, with [0, T] for [0, D]
/-- **An integrable self-adjoint generator gives a unitary evolution** at every time `T ≥ 0`. -/
theorem dysonExp_mem_unitary_of_nonneg {X : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) (hsa : ∀ s ∈ Ico (0 : ℝ) T, IsSelfAdjoint (X s)) :
    dysonExp X T ∈ unitary A := by
  sorry

-- SKEL unit=g15.ra_generator size=M route=P t * U_G t solves the integral equation; uniqueness
/-- **The evolution of a generator conjugated by another evolution**: if `P t` is the evolution
of the self-adjoint generator `h`, the generator `h + P G P⋆` has the evolution `P · U_G`. -/
theorem dysonExp_add_conj {h G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hh : IntervalIntegrable h volume 0 T) (hsa : ∀ s ∈ Ico (0 : ℝ) T, IsSelfAdjoint (h s))
    (hG : IntervalIntegrable G volume 0 T) :
    dysonExp (fun s => h s + dysonExp h s * G s * star (dysonExp h s)) T =
      dysonExp h T * dysonExp G T := by
  sorry

-- SKEL unit=g15.ra_generator size=M route=Cayley transform of C, or its logarithm
/-- **A unitary near the identity is the evolution of a small continuous self-adjoint
generator** with values in every closed `*`-subalgebra that contains the unitary. -/
theorem exists_generator_of_norm_sub_one_le {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A))
    {C : A} (hC : C ∈ unitary A) (hCS : C ∈ S) (hC1 : ‖C - 1‖ ≤ 1 / 2) :
    ∃ h : ℝ → A, Continuous h ∧ (∀ s, IsSelfAdjoint (h s)) ∧ (∀ s, h s ∈ S) ∧
      (∀ s, ‖h s‖ ≤ 4 * ‖C - 1‖) ∧ dysonExp h 1 = C := by
  sorry

end NonMarkovianModel

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- SKEL unit=g15.ra_generator size=S route=finite sum of entries times fixed operators
/-- **The operator of a matrix with integrable entries is integrable.** -/
theorem integrableOn_cellMat (l : L) {k : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    {s : Set ℝ} (hk : ∀ a b, IntegrableOn (fun t => k t a b) s) :
    IntegrableOn (fun t => (cellMat l (k t) : CoherentTower.Op (Cfg L Q) H)) s := by
  sorry

-- SKEL unit=g15.ra_generator size=L route=window averages corrected by dysonExp_add_conj
/-- **An integrable term of the system Hamiltonian is a limit in `L¹` of continuous terms with
the same evolution.** Let `k s` be Hermitian matrices on the cell `l` and the qubits, acting on
the qubits of `S` only, with entries integrable on `[0, 1]`. There are Hermitian matrices
`kn n s`, continuous in `s` on `[0, 1]`, acting on the qubits of `S` only, whose evolution over
the step is that of `k`, with `∫₀¹ ‖kn n s - k s‖ ds → 0` (norms of the operators). -/
theorem exists_continuous_generator_tendsto (l : L) (S : Finset Q)
    {k : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hk : ∀ s, (k s).IsHermitian)
    (hint : ∀ a b, IntegrableOn (fun s => k s a b) (Icc 0 1))
    (hloc : ∀ s b b', IsLocalMat S (cellBlock (k s) b b')) :
    ∃ kn : ℕ → ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ,
      (∀ n s, (kn n s).IsHermitian) ∧ (∀ n, ContinuousOn (kn n) (Icc 0 1)) ∧
      (∀ n s b b', IsLocalMat S (cellBlock (kn n s) b b')) ∧
      (∀ n, timeOrderedExp (fun s => (cellMat l (kn n s) : CoherentTower.Op (Cfg L Q) H)) 1 =
        dysonExp (fun s => (cellMat l (k s) : CoherentTower.Op (Cfg L Q) H)) 1) ∧
      Tendsto (fun n => ∫ s in (0 : ℝ)..1,
        ‖(cellMat l (kn n s) : CoherentTower.Op (Cfg L Q) H) - cellMat l (k s)‖) atTop (𝓝 0) := by
  sorry

end QHam
