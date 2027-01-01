/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodHamiltonian
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Periods

/-!
# Clocked circuits with resets on any register

The theorems of `Hamiltonian.lean` and `Correlated.lean` use little of the circuit of one block.
Here they are prepared for any register `ι` of qubits, in which a location `l : CLoc T L` has the
qubits `Q l`.

* `IsCoupled`, `amplitudes_regEvolution`: Hamiltonian noise with one environment has locally bounded
  amplitudes.
* `exists_scalar_env_of`: if all Pauli errors on a fault set give multiples of `V ψ`, all operators
  on it act on encoded data as `V` times an operator on the environment.
* `ClockedCircuit`: what is needed from a circuit. The bound for the trace distance is
  `ClockedCircuit.threshold` in `Correlated.lean`, and one block is `oneBlock` there.
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
  PeriodHamiltonian PersistentEnv NonMarkovianModel
open LocalDecoder.Sweep.Circuit (withBath kronecker_mulVec_withBath)
open scoped Kronecker

namespace SweepRule.Unitary

variable {L T : ℕ} [NeZero L] {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
  (Q : CLoc T L → Finset ι)

/-! ### Hamiltonian noise on a register -/

open scoped Matrix.Norms.L2Operator in
/-- Hamiltonian noise of the strength `η` on a register `ι`: as in `IsNoise`, where the location `l`
has the qubits `Q l`. -/
structure IsCoupled (HB : ℕ → ℝ → Matrix E E ℂ)
    (H : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  isHermitian_bath : ∀ i t, (HB i t).IsHermitian
  continuous_bath : ∀ i, Continuous (HB i)
  mem : ∀ l t, H l t ∈ interactionsOn (Q l)
  isHermitian : ∀ l t, (H l t).IsHermitian
  continuous : ∀ l, Continuous (H l)
  norm_le : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H l t‖ ≤ η

open scoped Matrix.Norms.L2Operator in
/-- The evolution after the step `i`. -/
noncomputable def regEvolution (HB : ℕ → ℝ → Matrix E E ℂ)
    (H : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (i : ℕ) :
    Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ :=
  timeOrderedExp (fun t => (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB i t +
    ∑ l ∈ between T L i (i + 1), H l t) 1

/-- The part of a Pauli error on the qubits `S`. -/
def regRestrict (S : Finset ι) (v : Symp ι F2) : Symp ι F2 :=
  fun q => if Sum.elim id id q ∈ S then v q else 0

/-- The Pauli error of a label at a location. -/
def regLabel (l : CLoc T L) (v : Symp ι F2) : Pauli ι := Pauli.herm (regRestrict (Q l) v)

omit [NeZero L] in
theorem isLabelling_regLabel : IsLabelling (regLabel Q) where
  zero l := by
    have h : regRestrict (Q l) 0 = 0 := funext fun q => by simp [regRestrict]
    rw [regLabel, h, Pauli.herm_zero]
  add l a b := by
    simp only [regLabel, Pauli.toSymp_herm]
    funext q
    simp only [regRestrict, Pi.add_apply]
    split_ifs <;> simp

omit [NeZero L] in
theorem support_regLabel (l : CLoc T L) (v : Symp ι F2) : (regLabel Q l v).support ⊆ Q l :=
  fun q hq => by
    by_contra h
    rw [GenPauli.support_def, regLabel, Pauli.toSymp_herm, Symp.mem_support] at hq
    simp [regRestrict, h] at hq

/-- The coefficients of a coupling: every operator has one label. -/
noncomputable def regCoeff (H : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ)
    (l : CLoc T L) (t : ℝ) (v : Symp ι F2) : Matrix E E ℂ :=
  if Symp.support v ⊆ Q l then envCoeff (H l t) v else 0

variable {Q}

omit [NeZero L] in
theorem term_regCoeff {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} {η : ℝ}
    (hN : IsCoupled Q HB H η) (l : CLoc T L) (t : ℝ) :
    term (regLabel Q) (regCoeff Q H) l t = H l t := by
  conv_rhs => rw [eq_sum_envCoeff_of_mem (hN.mem l t)]
  rw [term, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [regCoeff]
  split_ifs with h
  · have h1 : regRestrict (Q l) v = v := funext fun q => by
      by_contra h2
      have h3 : Sum.elim id id q ∉ Q l := fun h3 => h2 (by rw [regRestrict, ite_eq_left h3])
      refine h2 ?_
      rw [regRestrict, ite_eq_right h3]
      by_contra h4
      refine h3 (h (Symp.mem_support.2 ?_))
      rcases q with q | q
      exacts [.inl (Ne.symm h4), .inr (Ne.symm h4)]
    rw [regLabel, h1]
  · rw [kronecker_zero]

variable (Q) in
/-- The error operators of a step. -/
noncomputable def regErr (i : ℕ) (v : CLoc T L → Symp ι F2 → ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  listOp (regLabel Q) (fun l => i ≤ idx l ∧ idx l < i + 1) univ.toList v

variable (Q) in
/-- Locally bounded noise on a register, see `IsLocallyBounded`. -/
def IsLocallyBoundedOn (U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (ρ : ℝ) : Prop :=
  ∀ i, ∃ K : Finset (CLoc T L) → _, Amplitudes (R := Unit)
    (between T L i (i + 1)) ρ (fun Φ _ => K Φ) (fun _ => U i) fun _ => regErr Q i

/-- **The evolution of a step has locally bounded amplitudes.** -/
theorem amplitudes_regEvolution [Nonempty E] [Nonempty (CLoc T L)] {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} {η : ℝ}
    (hN : IsCoupled Q HB H η) : IsLocallyBoundedOn Q (regEvolution HB H) η := fun i => by
  have hA : ((univ : Finset (CLoc T L)).toList.toFinset.filter
      fun l => i ≤ idx l ∧ idx l < i + 1) = between T L i (i + 1) := by
    rw [toList_toFinset]
    rfl
  have hterm : ∀ l, term (regLabel Q) (regCoeff Q H) l = H l :=
    fun l => funext fun t => term_regCoeff hN l t
  have hP : IsPeriod (regLabel Q) ((univ : Finset (CLoc T L)).toList.toFinset.filter
      fun l => i ≤ idx l ∧ idx l < i + 1) (HB i) (regCoeff Q H) η :=
    { nonneg := hN.nonneg
      isHermitian_bath := hN.isHermitian_bath i
      continuous_bath := hN.continuous_bath i
      isHermitian_term := fun l _ t => by rw [hterm]; exact hN.isHermitian l t
      continuous_term := fun l _ v => by
        unfold regCoeff
        split_ifs
        · refine continuous_matrix fun a b => ?_
          simp only [envCoeff_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, envBlock,
            Matrix.of_apply]
          exact continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _
            fun _ _ => continuous_const.mul ((hN.continuous l).matrix_elem _ _))
        · exact continuous_const
      norm_term_le := fun l _ t ht => by rw [hterm]; exact hN.norm_le l t ht }
  obtain ⟨K, hK⟩ := amplitudes_hamiltonian (isLabelling_regLabel Q) (nodup_toList _) hP
  have h1 : hamiltonian (regLabel Q) ((univ : Finset (CLoc T L)).toList.toFinset.filter
      fun l => i ≤ idx l ∧ idx l < i + 1) (HB i) (regCoeff Q H) = fun t =>
        (1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ HB i t +
          ∑ l ∈ between T L i (i + 1), H l t := funext fun t => by
    simp only [hamiltonian, hterm, hA]
  rw [h1, hA] at hK
  exact ⟨K, hK⟩

omit [DecidableEq E] in
/-- **The operators on a fault set `Φ` act on encoded data as `V` times an operator on the
environment**, if all Pauli errors on `Φ` give multiples of `V ψ`. -/
theorem exists_scalar_env_of {D A : Type} [Fintype D] [DecidableEq D]
    {J : ℕ → Matrix (ι → F2) D ℂ} {g : ℕ → Matrix (ι → F2) (ι → F2) ℂ}
    {O : A → Matrix D (ι → F2) ℂ} {V : Matrix D D ℂ} (hV1 : Vᴴ * V = 1)
    {code : Submodule ℂ (D → ℂ)} {n : ℕ} {ks : ℕ → A} {Φ : Finset (CLoc T L)}
    (hr : ∀ P : ℕ → Pauli ι, (∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ Q l) →
      ∀ ψ ∈ code, ∃ c : ℂ, clockOp J g O (fun i => Pauli.toMatrix (P i)) ks n *ᵥ ψ = c • V *ᵥ ψ)
    {M : Matrix (D × E) (D × E) ℂ}
    (hM : M ∈ faultSpan E (fun v => clockOp J g O (fun i => regErr Q i v) ks n) Φ) :
    ∃ W : Matrix E E ℂ, ∀ ψ ∈ code, ∀ e : E → ℂ,
      M *ᵥ withBath ψ e = withBath (V *ᵥ ψ) (W *ᵥ e) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨ω, B, hω, rfl⟩ := hM
    let P : ℕ → Pauli ι := fun i =>
      listPauli (regLabel Q) (fun l : CLoc T L => i ≤ idx l ∧ idx l < i + 1) univ.toList ω
    have h1 : (fun i => regErr Q i (basis ω)) = fun i => Pauli.toMatrix (P i) :=
      funext fun i => listOp_basis ω
    have h2 : ∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ Q l := fun i => by
      have h3 : P i ∈ GenPauli.supportedOn (φ := F2.toPhase)
          {q | ∃ l ∈ Φ, idx l = i ∧ q ∈ Q l} := by
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        split_ifs with hl
        · by_cases hlΦ : l ∈ Φ
          · exact GenPauli.mem_supportedOn_iff_support.2 fun q hq =>
              ⟨l, hlΦ, by omega, support_regLabel Q l _ hq⟩
          · rw [hω l hlΦ, (isLabelling_regLabel Q).zero]
            exact Subgroup.one_mem _
        · exact Subgroup.one_mem _
      exact fun q hq => GenPauli.mem_supportedOn_iff_support.1 h3 hq
    set N := clockOp J g O (fun i => Pauli.toMatrix (P i)) ks n with hN
    have h3 := hr P h2
    have hV : ∀ ψ, Vᴴ *ᵥ V *ᵥ ψ = ψ := fun ψ => by
      rw [mulVec_mulVec, hV1, one_mulVec]
    obtain ⟨c, hc⟩ := exists_scalar (W := code) (f := (Vᴴ * N).mulVecLin) fun ψ hψ => by
      obtain ⟨c, hc⟩ := h3 ψ hψ
      exact ⟨c, by rw [mulVecLin_apply, ← mulVec_mulVec, hN, hc, mulVec_smul, hV]⟩
    refine ⟨c • B, fun ψ hψ e => funext fun ⟨y, x⟩ => ?_⟩
    have h4 : N *ᵥ ψ = c • V *ᵥ ψ := by
      obtain ⟨c', hc'⟩ := h3 ψ hψ
      have h5 := hc ψ hψ
      rw [mulVecLin_apply, ← mulVec_mulVec, hN, hc', mulVec_smul, hV] at h5
      rw [hN, hc', ← mulVec_smul, h5, mulVec_smul]
    rw [kronecker_mulVec_withBath]
    dsimp only
    rw [h1, ← hN, h4, smul_mulVec]
    simp only [withBath, Pi.smul_apply, smul_eq_mul]
    ring
  | zero => exact ⟨0, fun ψ _ e => by funext x; simp [withBath]⟩
  | add M M' _ _ h h' =>
    obtain ⟨W, hW⟩ := h
    obtain ⟨W', hW'⟩ := h'
    refine ⟨W + W', fun ψ hψ e => ?_⟩
    rw [add_mulVec, hW ψ hψ, hW' ψ hψ, add_mulVec]
    funext x
    simp only [withBath, Pi.add_apply]
    ring
  | smul a M _ h =>
    obtain ⟨W, hW⟩ := h
    refine ⟨a • W, fun ψ hψ e => ?_⟩
    rw [smul_mulVec, hW ψ hψ, smul_mulVec]
    funext x
    simp only [withBath, Pi.smul_apply, smul_eq_mul]
    ring

omit [DecidableEq E] in
/-- The norm of a family of vectors, by slices of the reference system. -/
theorem nsq_slices {J D' R : Type} [Fintype J] [Fintype D'] [Fintype R]
    (u : J → R → D' × E → ℂ) :
    nsq (fun (q : J × E) (p : D' × R) => u q.1 p.2 (p.1, q.2)) = ∑ r, nsq fun k => u k r := by
  simp only [nsq_eq, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset R))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine (sum_congr rfl fun y _ => sum_comm).trans ?_
  rw [sum_comm]

/-! ### Clocked circuits -/

/-- **A clocked circuit on the register `ι`** with the locations `CLoc T L`. In the half round `h`
the operator `J h` brings in new ancillas, the steps `g m` follow, and `O a` discards the ancillas
in the state `a` and gives the data. `V` is the ideal action on the data. The last condition is the
only one about error correction: **for a fault set without a large linked set, all Pauli errors on
it give a multiple of `V ψ`**, for every encoded state `ψ`. -/
structure ClockedCircuit (Q : CLoc T L → Finset ι) (D A : Type) [Fintype D] [DecidableEq D]
    [Fintype A] where
  /-- new ancillas -/
  J : ℕ → Matrix (ι → F2) D ℂ
  /-- the steps -/
  g : ℕ → Matrix (ι → F2) (ι → F2) ℂ
  /-- the ancillas are discarded -/
  O : A → Matrix D (ι → F2) ℂ
  /-- the ideal action -/
  V : Matrix D D ℂ
  /-- the code space -/
  code : Submodule ℂ (D → ℂ)
  isometry_J : ∀ h, (J h)ᴴ * J h = 1
  isometry_g : ∀ m < 11, (g m)ᴴ * g m = 1
  complete_O : ∑ a, (O a)ᴴ * O a = 1
  isometry_V : Vᴴ * V = 1
  exists_code : ∃ ψ ∈ code, ψ ≠ 0
  restores : ∀ Φ : Finset (CLoc T L), ¬ LinkedFaults Φ → ∀ P : ℕ → Pauli ι,
    (∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ Q l) → ∀ ks : ℕ → A, ∀ ψ ∈ code,
      ∃ c : ℂ, clockOp J g O (fun i => Pauli.toMatrix (P i)) ks (2 * (T + L) + 1 + 1) *ᵥ ψ =
        c • V *ᵥ ψ

namespace ClockedCircuit

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Zero A]
  (C : ClockedCircuit Q D A)

/-- The circuit with an environment. -/
noncomputable def env (U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) (ks : ℕ → A) (h : ℕ) :
    Matrix (D × E) (D × E) ℂ :=
  clockOp (fun h => C.J h ⊗ₖ (1 : Matrix E E ℂ)) (fun m => C.g m ⊗ₖ 1) (fun a => C.O a ⊗ₖ 1) U ks h

/-- The amplitudes of all fault sets of the circuit. -/
theorem exists_amplitudes {η : ℝ} {U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    (hU : IsLocallyBoundedOn Q U η) :
    ∃ K : Finset (CLoc T L) → (Fin (2 * (T + L) + 1 + 1) → A) → _,
      Amplitudes univ η K (fun k => C.env U (extZ k) (2 * (T + L) + 1 + 1))
        fun k v => clockOp C.J C.g C.O (fun i => regErr Q i v) (extZ k)
          (2 * (T + L) + 1 + 1) := by
  set n := 2 * (T + L) + 1 + 1 with hn
  obtain ⟨K, hK⟩ := exists_amplitudes_of C.isometry_J C.isometry_g C.complete_O hU n
  have huniv : between T L 0 (11 * n) = univ := by
    refine eq_univ_of_forall fun l => mem_filter.2 ⟨mem_univ _, Nat.zero_le _, ?_⟩
    have h1 := l.1.1.isLt
    have h2 := l.1.2.isLt
    unfold idx
    omega
  exact ⟨K, huniv ▸ hK⟩

end ClockedCircuit

end SweepRule.Unitary
