/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodHamiltonian
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Register

/-!
# The measurement-free 4D memory with Hamiltonian noise and one environment

After every step of the circuit of `Circuit.lean` the ancillas, the data and one environment evolve
for a time `1` with the Hamiltonian `1 ⊗ HB i t + ∑ H l t`. The sum is over the locations of the
step, `H l t` acts on the qubits of the location and on the environment, and has norm at most `η`.
The environment is never renewed, and nothing is assumed about the size of `HB`.

`hamiltonian_threshold`: **for `η ≤ linkedRate` the state of the data and a reference system after
the circuit has trace distance at most `3 * linkedBound T L η` from the state before it.**

The proof: the evolution of a step is a sum over the sets of its locations, with amplitudes that are
locally bounded (`PeriodHamiltonian.amplitudes_hamiltonian`). The product of all steps has such
amplitudes for the fault sets `Φ` of the circuit (`exists_amplitudes`). A harmless fault set gives a
multiple of the encoded state (`exists_scalar_env`). All others contain a large linked set of
faults, and this event has a small expansion with signed weights (`expands_linkedFaults`).
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
  PeriodHamiltonian PersistentEnv NonMarkovianModel
open LocalDecoder.Sweep.Circuit (withBath kronecker_mulVec_withBath)
open scoped Kronecker

namespace SweepRule.Unitary

variable {L T : ℕ} [NeZero L] {E : Type} [Fintype E] [DecidableEq E]

/-! ### The noise -/

/-- The qubits of a location. -/
def qubits (l : CLoc T L) : Finset (Anc L ⊕ Dat L) := {q | cellOf q ∈ supp (stepAt l.1.2) l.2}

open scoped Matrix.Norms.L2Operator in
/-- **Hamiltonian noise** of the strength `η`. `HB i` is the Hamiltonian of the environment after
the step `i`, and `H l` couples the qubits of the location `l` to the environment (`interactionsOn`:
all operators on these qubits and `E`). All are self-adjoint and continuous in time, and the
couplings have operator norm at most `η`. -/
structure IsNoise (HB : ℕ → ℝ → Matrix E E ℂ)
    (H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  isHermitian_bath : ∀ i t, (HB i t).IsHermitian
  continuous_bath : ∀ i, Continuous (HB i)
  mem : ∀ l t, H l t ∈ interactionsOn (qubits l)
  isHermitian : ∀ l t, (H l t).IsHermitian
  continuous : ∀ l, Continuous (H l)
  norm_le : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H l t‖ ≤ η

open scoped Matrix.Norms.L2Operator in
/-- The evolution after the step `i`, a time-ordered exponential. The locations of the step are
those with the number `i`; there are none after `T` rounds. -/
noncomputable def evolution (HB : ℕ → ℝ → Matrix E E ℂ)
    (H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) (i : ℕ) :
    Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ :=
  timeOrderedExp (fun t => (1 : Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ) ⊗ₖ HB i t +
    ∑ l ∈ between T L i (i + 1), H l t) 1

/-! ### Labels for the errors of a location -/

instance : DecidableEq ((Anc L ⊕ Dat L) ⊕ (Anc L ⊕ Dat L)) := instDecidableEqSum

instance : Fintype (Symp (Anc L ⊕ Dat L) F2) := Pi.instFintype

/-- The part of a Pauli error on the qubits `Q`. -/
def restrict (Q : Finset (Anc L ⊕ Dat L)) (v : Symp (Anc L ⊕ Dat L) F2) :
    Symp (Anc L ⊕ Dat L) F2 := fun q => if Sum.elim id id q ∈ Q then v q else 0

/-- The Pauli error of a label at a location. -/
def label (l : CLoc T L) (v : Symp (Anc L ⊕ Dat L) F2) : Pauli (Anc L ⊕ Dat L) :=
  Pauli.herm (restrict (qubits l) v)

theorem isLabelling_label : IsLabelling (label (T := T) (L := L)) := isLabelling_regLabel qubits

theorem support_label (l : CLoc T L) (v : Symp (Anc L ⊕ Dat L) F2) :
    (label l v).support ⊆ qubits l := support_regLabel qubits l v

/-- The coefficients of a coupling: every operator has one label. -/
noncomputable def coeff
    (H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    (l : CLoc T L) (t : ℝ) (v : Symp (Anc L ⊕ Dat L) F2) : Matrix E E ℂ :=
  if Symp.support v ⊆ qubits l then envCoeff (H l t) v else 0

theorem IsNoise.coupled {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ} {η : ℝ}
    (hN : IsNoise HB H η) : IsCoupled qubits HB H η :=
  ⟨hN.nonneg, hN.isHermitian_bath, hN.continuous_bath, hN.mem, hN.isHermitian, hN.continuous,
    hN.norm_le⟩

theorem term_coeff {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ} {η : ℝ}
    (hN : IsNoise HB H η) (l : CLoc T L) (t : ℝ) : term label (coeff H) l t = H l t :=
  term_regCoeff hN.coupled l t

/-- The error operators of a step. -/
noncomputable def errOp (T L : ℕ) [NeZero L] (i : ℕ)
    (v : CLoc T L → Symp (Anc L ⊕ Dat L) F2 → ℂ) :
    Matrix (Anc L ⊕ Dat L → F2) (Anc L ⊕ Dat L → F2) ℂ :=
  listOp label (fun l => i ≤ idx l ∧ idx l < i + 1) univ.toList v

/-- **The evolution of a step has locally bounded amplitudes.** -/
theorem amplitudes_evolution [Nonempty E] [Nonempty (CLoc T L)] {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ} {η : ℝ}
    (hN : IsNoise HB H η) (i : ℕ) : ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
      (between T L i (i + 1)) η (fun Φ _ => K Φ) (fun _ => evolution HB H i)
        fun _ => errOp T L i :=
  amplitudes_regEvolution hN.coupled i

/-- **Locally bounded noise**: the operator `U i` after every step `i` is a sum over the sets of
locations of this step, with locally bounded amplitudes of the rate `ρ`. -/
def IsLocallyBounded (T : ℕ)
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) (ρ : ℝ) : Prop :=
  ∀ i, ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
    (between T L i (i + 1)) ρ (fun Φ _ => K Φ) (fun _ => U i) fun _ => errOp T L i

/-- The amplitudes of all fault sets of the circuit. -/
theorem exists_circuit_amplitudes {η : ℝ}
    {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hU : IsLocallyBounded T U η) :
    ∃ K : Finset (CLoc T L) → (Fin (2 * (T + L) + 1 + 1) → Anc L → F2) → _,
      Amplitudes univ η K (fun k => envFull U (ext k) (2 * (T + L) + 1 + 1))
        fun k v => sysFull (fun i => errOp T L i v) (ext k) (2 * (T + L) + 1 + 1) := by
  set n := 2 * (T + L) + 1 + 1 with hn
  obtain ⟨K, hK⟩ := exists_amplitudes hU n
  have huniv : between T L 0 (11 * n) = univ := by
    refine eq_univ_of_forall fun l => mem_filter.2 ⟨mem_univ _, Nat.zero_le _, ?_⟩
    have h1 := l.1.1.isLt
    have h2 := l.1.2.isLt
    unfold idx
    omega
  exact ⟨K, huniv ▸ hK⟩

/-! ### Harmless fault sets -/

/-- Pauli errors on a harmless fault set multiply encoded states by a scalar. -/
theorem exists_smul_of_harmless {Φ : Finset (CLoc T L)} (hΦ : Harmless Φ)
    {P : ℕ → Pauli (Anc L ⊕ Dat L)}
    (hP : ∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ qubits l) (ks : ℕ → Anc L → F2)
    {ψ : Vec (Dat L)} (hψ : IsCode ψ) : ∃ c : ℂ,
      sysFull (fun i => Pauli.toMatrix (P i)) ks (2 * (T + L) + 1 + 1) *ᵥ ψ = c • ψ := by
  have h2 : ∀ i, (P i).support ⊆ faultyAt Φ i := fun i q hq => by
    obtain ⟨l, hl, h5, h6⟩ := hP i q hq
    have h4 := (mem_filter.1 h6).2
    have h6 := l.1.2.isLt
    unfold idx at h5
    have h7 : i % 11 = l.1.2 := by omega
    exact mem_filter.2 ⟨mem_univ _, l, hl, by omega, h7.symm, h7.symm ▸ h4⟩
  obtain ⟨κ, hκ⟩ := hΦ _ (compat_frames h2)
  obtain ⟨s, -, hs⟩ := hκ ks
  obtain ⟨c, hc⟩ := fullOp_pauli P ks ψ (2 * (T + L) + 1)
  have h3 := hs ψ hψ
  rw [show 2 * (T + 1 + L) = 2 * (T + L) + 1 + 1 by ring] at h3
  rw [hc, h3]
  split_ifs
  · exact ⟨c * s, smul_smul _ _ _⟩
  · exact ⟨0, by rw [smul_zero, zero_smul]⟩

omit [DecidableEq E] in
/-- **The operators of a harmless fault set** act on encoded data as an operator on the
environment. -/
theorem exists_scalar_env {Φ : Finset (CLoc T L)} (hΦ : Harmless Φ) {ks : ℕ → Anc L → F2}
    {M : Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ}
    (hM : M ∈ faultSpan E (fun v => sysFull (fun i => errOp T L i v) ks (2 * (T + L) + 1 + 1)) Φ) :
    ∃ V : Matrix E E ℂ, ∀ ψ : Vec (Dat L), IsCode ψ → ∀ e : E → ℂ,
      M *ᵥ withBath ψ e = withBath ψ (V *ᵥ e) := by
  simp only [sysFull, fullOp_eq_clockOp] at hM
  obtain ⟨V, hV⟩ := exists_scalar_env_of (Q := qubits) (V := 1) (code := codeSp L) (by simp)
    (fun P hP ψ hψ => by
      rw [one_mulVec, ← fullOp_eq_clockOp]
      exact exists_smul_of_harmless hΦ hP ks hψ) hM
  exact ⟨V, fun ψ hψ e => by simpa only [one_mulVec] using hV ψ hψ e⟩

/-! ### The theorem -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The state `ψ` of data and reference, and the state `e` of the environment. -/
def start (ψ : (Dat L → F2) × R → ℂ) (e : E → ℂ) : ((Dat L → F2) × E) × R → ℂ :=
  fun q => ψ (q.1.1, q.2) * e q.1.2

omit [DecidableEq E] in
theorem kronecker_mulVec_ref (M : Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ)
    (ψ : (Dat L → F2) × R → ℂ) (e : E → ℂ) (y : Dat L → F2) (x : E) (r : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ start ψ e) ((y, x), r) =
      (M *ᵥ withBath (fun y => ψ (y, r)) e) (y, x) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rfl

omit [DecidableEq E] [DecidableEq R] in
/-- The norm of a family of vectors, by slices of the reference system. -/
theorem nsq_ref {J : Type} [Fintype J] (u : J → R → (Dat L → F2) × E → ℂ) :
    nsq (fun (q : J × E) (p : (Dat L → F2) × R) => u q.1 p.2 (p.1, q.2)) =
      ∑ r, nsq fun k => u k r :=
  nsq_slices u

open scoped ComplexOrder in
/-- **The measurement-free 4D memory with Hamiltonian noise and one environment that is never
renewed.**

The circuit is that of `circuit_threshold`: Toom's rule on the 4D toric code with fresh ancillas,
CNOT, Hadamard and `CCZ` gates, no measurement and no classical computation. After every step of
`T` rounds the qubits and an environment `E` evolve with the Hamiltonians of `IsNoise`: any
Hamiltonian of the environment, and for every location a coupling of its qubits to the environment
of norm at most `η`. All couplings of a step act at the same time. Then `L + 1` rounds follow in
which only the environment evolves. For `η ≤ linkedRate`, about `10 ^ (-212)`, the state of the data
and of a reference system `R` after the circuit has trace distance at most
`3 (exp (352 T L ^ 4 (η / linkedRate) ^ (⌊L / 4⌋ / 3232768 + 1)) - 1)` from the encoded state `ψ`.

*The noise model* is the local noise of Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218,
Section 11. It contains small systematic rotations. The rate `η` is an amplitude, not a
probability. The bound for fault paths is derived from the norm of the couplings.

*Limits.*
* The ancillas are removed cleanly when they are discarded: afterwards the environment neither acts
  on them nor reads them.
* At the start the environment is in a product state with the data and the reference system.
* Odd half rounds are written on the dual lattice, so that a physical coupling enters conjugated by
  Hadamard gates on its data qubits; this changes neither its qubits nor its norm.
* The steps are instantaneous, between the noise. The environment has finite dimension. The encoded
  state is perfect at the start, and the last `L + 1` rounds have no faults.
* The bound improves with `L` only from `L = 12931072` on.

*Nearest results.* Dünnweber, Styliaris and Trivedi, arXiv:2601.20818: measurement-free, in two
dimensions, with a concatenated code, and with the bound for fault paths as the definition of the
noise. Zhao, Han and Liu, arXiv:2612.22323, name non-Markovian noise as open for single-shot
decoders. Drechsler, Oreg and Aharonov, arXiv:2610.05589, name general (coherent, non-Pauli)
Markovian noise as open for autonomous memories; the circuit here is clocked, with ideal steps, so
it is not an autonomous memory in their sense. -/
theorem hamiltonian_threshold (hL : 8 ≤ L) (hT : 0 < T) {η : ℝ} (hη : η ≤ linkedRate)
    {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hN : IsNoise HB H η) {ψ : (Dat L → F2) × R → ℂ} (hψ : ∀ r, IsCode fun y => ψ (y, r))
    (hψ1 : star ψ ⬝ᵥ ψ = 1) {e : E → ℂ} (he : star e ⬝ᵥ e = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (output (∅ : Finset (CLoc T L)) (fun _ => evolution HB H) (start ψ e)) ≤
        3 * linkedBound T L η := by
  classical
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at he
  have : Nonempty (CLoc T L) := ⟨((⟨0, by omega⟩, 0), (0, ∅))⟩
  set n := 2 * (T + L) + 1 + 1 with hn
  obtain ⟨K, hK⟩ := exists_circuit_amplitudes (amplitudes_evolution hN)
  -- the norm of the state, by slices of the reference system
  have hslice : ∑ r, (star (withBath (fun y => ψ (y, r)) e) ⬝ᵥ
      withBath (fun y => ψ (y, r)) e).re = 1 := by
    have h1 : ∀ r, star (withBath (fun y => ψ (y, r)) e) ⬝ᵥ withBath (fun y => ψ (y, r)) e =
        ∑ y, star (ψ (y, r)) * ψ (y, r) := fun r => by
      have h2 : ∑ x, star (e x) * e x = 1 := he
      simp only [dotProduct, Fintype.sum_prod_type, withBath, Pi.star_apply, star_mul']
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_one (star (ψ (y, r)) * ψ (y, r)), ← h2, mul_sum]
      exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
    rw [← Complex.re_sum, sum_congr rfl fun r _ => h1 r, sum_comm, ← Fintype.sum_prod_type',
      show ∑ q : (Dat L → F2) × R, star (ψ (q.1, q.2)) * ψ (q.1, q.2) = 1 from hψ1, Complex.one_re]
  let y : Finset (CLoc T L) → (Fin n → Anc L → F2) × E → (Dat L → F2) × R → ℂ := fun Φ q p =>
    (K Φ q.1 *ᵥ withBath (fun y => ψ (y, p.2)) e) (p.1, q.2)
  have hsum : ∀ (s : Finset (Finset (CLoc T L))) q, ∑ Φ ∈ s, y Φ q = fun p =>
      ((∑ Φ ∈ s, K Φ q.1) *ᵥ withBath (fun y => ψ (y, p.2)) e) (p.1, q.2) := fun s q => by
    funext p
    rw [sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  have hall : ∀ q, ∑ Φ, y Φ q = fun p =>
      (envFull (evolution HB H) (ext q.1) n *ᵥ withBath (fun y => ψ (y, p.2)) e) (p.1, q.2) :=
    fun q => by rw [hsum, ← powerset_univ, hK.total]
  have hy : ∀ Q, nsq (fun q => ∑ Φ with Q ⊆ Φ, y Φ q) ≤ (η ^ #Q) ^ 2 := fun Q => by
    simp only [hsum]
    rw [nsq_ref fun k r => (∑ Φ with Q ⊆ Φ, K Φ k) *ᵥ withBath (fun y => ψ (y, r)) e]
    have hb := (hK.bounded Q (subset_univ Q)).2
    rw [powerset_univ] at hb
    refine (sum_le_sum fun r _ => hb _).trans (le_of_eq ?_)
    rw [← mul_sum, hslice, mul_one]
  have htotal : ∑ q, star (∑ Φ, y Φ q) ⬝ᵥ ∑ Φ, y Φ q = 1 := by
    have h4 : nsq (fun q => ∑ Φ, y Φ q) = 1 := by
      simp only [hall]
      rw [nsq_ref fun k r => envFull (evolution HB H) (ext k) n *ᵥ withBath (fun y => ψ (y, r)) e,
        ← hslice]
      exact sum_congr rfl fun r _ => hK.preserves _
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum]; exact h4
    · rw [Complex.im_sum, Complex.one_im]
      exact sum_eq_zero fun q _ =>
        (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (∑ Φ, y Φ q))).2.symm
  have hstate : output (∅ : Finset (CLoc T L)) (fun _ => evolution HB H) (start ψ e) =
      ∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
    simp only [hall, envCirc_eq, kronecker_mulVec_ref]
    rfl
  obtain ⟨ε, hε, hexp⟩ := expands_linkedFaults (T := T) (L := L) hN.nonneg hη
  rw [hstate]
  refine (traceDistance_le_of_amplitudes hψ1 hy hN.nonneg hexp (fun Φ hΦ q => ?_) htotal).trans
    (by linarith)
  have h5 := hK.mem Φ q.1
  rw [inter_univ] at h5
  obtain ⟨V, hV⟩ := exists_scalar_env
    (not_not.1 fun h => hΦ (linked_of_not_harmless hL h) : Harmless Φ) h5
  refine ⟨(V *ᵥ e) q.2, funext fun p => ?_⟩
  change (K Φ q.1 *ᵥ withBath (fun y => ψ (y, p.2)) e) (p.1, q.2) = _
  rw [hV _ (hψ p.2)]
  exact mul_comm _ _

end SweepRule.Unitary
