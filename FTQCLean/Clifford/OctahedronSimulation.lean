/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TableauSim
import FTQCLean.Codes.Quantum.MagicPolytope
import FTQCLean.Quantum.Channel.Twirling

/-!
# Clifford circuits with inputs in the stabilizer octahedron

Bravyi–Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*
(arXiv:quant-ph/0403025), §1, Theorem (Gottesman–Knill): if the polarization vector of a
one-qubit state `ρ` lies in the octahedron `|ρ_x| + |ρ_y| + |ρ_z| ≤ 1`, every adaptive
computation of Clifford gates and Pauli measurements on copies of `ρ` (and `|0⟩` ancillas) can
be simulated on a classical probabilistic computer. The proof of the paper: `ρ` is a convex
combination of the six eigenstates of `X`, `Y`, `Z`, each prepared from `|0⟩` by Clifford
gates, so the computation on `ρ_1 ⊗ ⋯ ⊗ ρ_n` is the mixture, with the product weights, of the
computations on product stabilizer states; each of these is simulated by the stabilizer
formalism.

The simulation: sample `w : Fin n → Fin 3 × Bool` from the product weights, prepend to the
circuit the Clifford gates `prepCircuit w` preparing the product of eigenstates `w` from
`|0…0⟩`, and run the tableau simulator `SimTableau.tabSim` from `|0…0⟩`.

## Main statements

* `OctahedronSim.wordMat_prepWord_conj`: the gate word `prepWord v` (of Hadamard and phase
  gates) prepares the eigenprojector `eigenProj v` from `|0⟩⟨0|`.
* `OctahedronSim.branchOp_mul_piKron_mul`: for an adaptive circuit `C` and input
  `⊗ₖ ∑_v p_k(v) E_v`, the unnormalized output of the branch with outcomes `bs` is
  `∑_w (∏ₖ p_k(w_k)) |φ_w⟩⟨φ_w|` with `φ_w` the output on the product stabilizer state `w`; each
  `φ_w` is fixed by the stabilizer the tableau simulator computes, and the branch probability is
  `∑_w (∏ₖ p_k(w_k)) q_w` with `q_w` the probability the simulator returns.
* `OctahedronSim.gottesman_knill_octahedron`: the theorem of the paper. For one-qubit inputs
  `ρ_k` with Bloch vectors in the octahedron there are probability distributions `p_k` on the six
  vertices such that every outcome probability of every adaptive circuit is the mean, over `w`
  drawn from `∏ₖ p_k`, of the probability computed by the tableau simulator, at a cost of at most
  `6 n^2 (4 n + m)` elementary operations per sample for a branch of `m` operations.
-/

open Matrix Pauli MagicTwirl MagicPolytope

namespace StabCircuit

variable {ι : Type*}

/-- A circuit of Clifford gates followed by an adaptive circuit. -/
def ofGates : CliffordCircuit ι → StabCircuit ι → StabCircuit ι
  | [], C => C
  | g :: G, C => gate g (ofGates G C)

theorem measHermitian_ofGates [Fintype ι] (G : CliffordCircuit ι) (C : StabCircuit ι) :
    (ofGates G C).MeasHermitian ↔ C.MeasHermitian := by
  induction G with
  | nil => rfl
  | cons g G ih => exact ih

theorem branchLength_ofGates (G : CliffordCircuit ι) (C : StabCircuit ι) (bs : List F2) :
    (ofGates G C).branchLength bs = C.branchLength bs + G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    change (ofGates G C).branchLength bs + 1 = _
    rw [ih, List.length_cons, add_assoc]

theorem branchOp_ofGates [Fintype ι] [DecidableEq ι] (G : CliffordCircuit ι)
    (C : StabCircuit ι) (bs : List F2) :
    branchOp (ofGates G C) bs = branchOp C bs * CliffordCircuit.toMatrix G := by
  induction G with
  | nil => simp [ofGates, CliffordCircuit.toMatrix]
  | cons g G ih =>
    change branchOp (ofGates G C) bs * g.toMatrix = _
    rw [ih, CliffordCircuit.toMatrix, Matrix.mul_assoc]

end StabCircuit

namespace OctahedronSim

/-! ### One qubit: the six eigenstates from `|0⟩` -/

/-- The one-qubit gates used for the preparation: `true` is the Hadamard gate, `false` the phase
gate `R_{π/4}`. -/
noncomputable def gateMat (t : Bool) : Matrix F2 F2 ℂ :=
  if t then Qubit.hadamard else Qubit.rot (Real.pi / 4)

/-- The matrix of a word of one-qubit gates, the first letter applied first. -/
noncomputable def wordMat : List Bool → Matrix F2 F2 ℂ
  | [] => 1
  | t :: w => wordMat w * gateMat t

/-- The action of a gate on the six signed axes: the Hadamard gate exchanges `X` and `Z` and
negates `Y`; the phase gate sends `X ↦ Y ↦ -X` and fixes `Z`. -/
def act (t : Bool) (v : Fin 3 × Bool) : Fin 3 × Bool :=
  (if t then ![2, 1, 0] v.1 else ![1, 0, 2] v.1, if v.1 = 1 then !v.2 else v.2)

private theorem tPhase_pow_four : tPhase ^ 4 = Complex.I := by
  rw [tPhase, ← Complex.exp_natCast_mul,
    show ((4 : ℕ) : ℂ) * (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem hadamard_apply (a b : F2) :
    Qubit.hadamard a b = invSqrt2 * (-1 : ℂ) ^ (a.val * b.val) := by
  simp [Qubit.hadamard, invSqrt2]

set_option hygiene false in
/-- Two-by-two identities for the Hadamard and phase gates, by entries. -/
local macro "gate2" : tactic => `(tactic| (
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
  simp [Matrix.mul_apply, F2.sum_eq, xzMat_apply, sigmaX, sigmaY, sigmaZ, Matrix.one_apply,
    Matrix.conjTranspose_apply, (F2.add_self 1), (ZMod.val_one 2), one_ne_zero, zero_ne_one,
    hadamard_apply, rot_pi_div_four_apply, star_tPhase, star_invSqrt2, Matrix.neg_apply] <;>
  (try ring_nf) <;>
  (try simp [invSqrt2_sq, invSqrt2_mul_self, tPhase_ne_zero, tPhase_pow_four, Complex.I_sq]) <;>
  (try ring_nf) <;>
  (try simp [invSqrt2_sq, invSqrt2_mul_self, tPhase_ne_zero, tPhase_pow_four, Complex.I_sq]) <;>
  (try ring_nf)))

theorem gateMat_mul_conjTranspose (t : Bool) : gateMat t * (gateMat t)ᴴ = 1 := by
  cases t <;> simp only [gateMat] <;> gate2

theorem gateMat_conj_sigma (t : Bool) (i : Fin 3) :
    gateMat t * sigma i * (gateMat t)ᴴ =
      (if i = 1 then (-1 : ℂ) else 1) • sigma (act t (i, true)).1 := by
  cases t <;> fin_cases i <;> simp only [gateMat, act, sigma] <;> gate2

theorem gateMat_conj_eigenProj (t : Bool) (v : Fin 3 × Bool) :
    gateMat t * eigenProj v * (gateMat t)ᴴ = eigenProj (act t v) := by
  obtain ⟨i, b⟩ := v
  have h : act t (i, b) = ((act t (i, true)).1, if i = 1 then !b else b) := by
    simp [act]
  rw [h, eigenProj_eq, eigenProj_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, gateMat_mul_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, gateMat_conj_sigma, smul_smul]
  congr 3
  by_cases hi : i = 1 <;> cases b <;> simp [hi]

theorem wordMat_conj_eigenProj (w : List Bool) (v : Fin 3 × Bool) :
    wordMat w * eigenProj v * (wordMat w)ᴴ = eigenProj (w.foldl (fun v t ↦ act t v) v) := by
  induction w generalizing v with
  | nil => simp [wordMat]
  | cons t w ih =>
    rw [wordMat, List.foldl_cons, ← ih, Matrix.conjTranspose_mul, ← gateMat_conj_eigenProj]
    simp only [Matrix.mul_assoc]

/-- A word of Hadamard (`true`) and phase (`false`) gates, the first letter applied first,
preparing the eigenstate `v` from `|0⟩` up to a phase: `|±⟩` from `H`, `HS²`; `|±i⟩` from
`HS`, `HS³`; `|0⟩`, `|1⟩` from the empty word and `HS²H`. -/
def prepWord (v : Fin 3 × Bool) : List Bool :=
  ![if v.2 then [true] else [true, false, false],
    if v.2 then [true, false] else [true, false, false, false],
    if v.2 then [] else [true, false, false, true]] v.1

theorem foldl_prepWord (v : Fin 3 × Bool) :
    (prepWord v).foldl (fun v t ↦ act t v) (2, true) = v := by
  revert v
  decide

theorem length_prepWord_le (v : Fin 3 × Bool) : (prepWord v).length ≤ 4 := by
  revert v
  decide

/-- `|0⟩⟨0|` is the eigenprojector of `Z` with eigenvalue `+1`. -/
theorem eigenProj_two_true_apply (a b : F2) :
    eigenProj (2, true) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [eigenProj_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sigma, sigmaZ, xzMat_apply, (ZMod.val_one 2)]
  norm_num

/-- **One qubit.** The word `prepWord v` prepares the eigenprojector `eigenProj v` from
`|0⟩⟨0|`. -/
theorem wordMat_prepWord_conj (v : Fin 3 × Bool) :
    wordMat (prepWord v) * eigenProj (2, true) * (wordMat (prepWord v))ᴴ = eigenProj v := by
  rw [wordMat_conj_eigenProj, foldl_prepWord]

/-! ### The register: product stabilizer states from `|0…0⟩` -/

variable {n : ℕ}

/-- The gate `t` on the qubit `k`. -/
def oneGate (k : Fin n) (t : Bool) : CliffordGate (Fin n) := if t then .H k else .S k

theorem toMatrix_oneGate (k : Fin n) (t : Bool) :
    (oneGate k t).toMatrix = Qubit.onSite k (gateMat t) := by
  cases t <;> rfl

theorem toMatrix_map_oneGate (k : Fin n) (w : List Bool) :
    CliffordCircuit.toMatrix (w.map (oneGate k)) = Qubit.onSite k (wordMat w) := by
  induction w with
  | nil => simp [CliffordCircuit.toMatrix, wordMat]
  | cons t w ih =>
    rw [List.map_cons, CliffordCircuit.toMatrix, ih, toMatrix_oneGate, Qubit.onSite_mul, wordMat]

theorem toMatrix_append (A B : CliffordCircuit (Fin n)) :
    CliffordCircuit.toMatrix (A ++ B) =
      CliffordCircuit.toMatrix B * CliffordCircuit.toMatrix A := by
  induction A with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g A ih => rw [List.cons_append, CliffordCircuit.toMatrix, ih,
      CliffordCircuit.toMatrix, Matrix.mul_assoc]

/-- The Clifford circuit preparing the product of the eigenstates `w k` from `|0…0⟩`. -/
def prepCircuit (w : Fin n → Fin 3 × Bool) : CliffordCircuit (Fin n) :=
  (List.finRange n).flatMap fun k ↦ (prepWord (w k)).map (oneGate k)

private theorem toMatrix_flatMap (w : Fin n → Fin 3 × Bool) (l : List (Fin n)) (hl : l.Nodup) :
    CliffordCircuit.toMatrix (l.flatMap fun k ↦ (prepWord (w k)).map (oneGate k)) =
      piKron fun j ↦ if j ∈ l then wordMat (prepWord (w j)) else 1 := by
  induction l with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, toMatrix_append, ih hl.2, toMatrix_map_oneGate,
      Qubit.onSite, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj
      simp [hl.1]
    · simp [hj]

theorem toMatrix_prepCircuit (w : Fin n → Fin 3 × Bool) :
    CliffordCircuit.toMatrix (prepCircuit w) = piKron fun k ↦ wordMat (prepWord (w k)) := by
  rw [prepCircuit, toMatrix_flatMap w _ (List.nodup_finRange n)]
  simp

theorem length_prepCircuit_le (w : Fin n → Fin 3 × Bool) : (prepCircuit w).length ≤ 4 * n := by
  rw [prepCircuit, List.length_flatMap]
  calc ((List.finRange n).map fun k ↦ ((prepWord (w k)).map (oneGate k)).length).sum
      ≤ ((List.finRange n).map fun _ ↦ 4).sum :=
        List.sum_le_sum fun k _ ↦ by simpa using length_prepWord_le (w k)
    _ = 4 * n := by simp [mul_comm]

/-- The state `|0…0⟩`. -/
noncomputable def zeroState (n : ℕ) : (Fin n → F2) → ℂ := Pi.single 0 1

theorem zeroState_mem_fixedSpace :
    zeroState n ∈ fixedSpace (Set.range (Z : Fin n → Pauli (Fin n))) := by
  rintro _ ⟨k, rfl⟩
  funext t
  simp only [mulVec, dotProduct, toMatrix_Z_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases ht : t = 0
  · subst ht
    simp [zeroState]
  · simp [zeroState, ht]

theorem star_zeroState_dotProduct : star (zeroState n) ⬝ᵥ zeroState n = 1 := by
  simp [zeroState, dotProduct, Pi.single_apply]

theorem vecMulVec_zeroState :
    vecMulVec (zeroState n) (star (zeroState n)) = piKron fun _ ↦ eigenProj (2, true) := by
  ext x y
  simp only [vecMulVec_apply, piKron_apply, eigenProj_two_true_apply, zeroState,
    Pi.star_apply, Pi.single_apply]
  rw [Finset.prod_ite_zero]
  have h : (∀ k ∈ Finset.univ, x k = 0 ∧ y k = 0) ↔ x = 0 ∧ y = 0 := by
    simp [funext_iff, forall_and]
  simp only [h, Finset.prod_const_one]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- The product of the eigenstates `w k`, prepared from `|0…0⟩` by `prepCircuit w`. -/
noncomputable def prepState (w : Fin n → Fin 3 × Bool) : (Fin n → F2) → ℂ :=
  CliffordCircuit.toMatrix (prepCircuit w) *ᵥ zeroState n

theorem vecMulVec_prepState (w : Fin n → Fin 3 × Bool) :
    vecMulVec (prepState w) (star (prepState w)) = piKron fun k ↦ eigenProj (w k) := by
  rw [prepState, star_mulVec, ← vecMulVec_mul, ← mul_vecMulVec, vecMulVec_zeroState,
    toMatrix_prepCircuit, piKron_conjTranspose, piKron_mul, piKron_mul]
  simp only [wordMat_prepWord_conj]

/-- **The input as a mixture of product stabilizer states.** A product of one-qubit operators
`∑_v p_k(v) E_v` is the combination `∑_w (∏ₖ p_k(w_k)) |w⟩⟨w|` of the product stabilizer states
`|w⟩ = prepState w`. -/
theorem piKron_sum_eigenProj (p : Fin n → Fin 3 × Bool → ℝ) :
    piKron (fun k ↦ ∑ v, p k v • eigenProj v) =
      ∑ w : Fin n → Fin 3 × Bool, (∏ k, (p k (w k) : ℂ)) •
        vecMulVec (prepState w) (star (prepState w)) := by
  simp_rw [vecMulVec_prepState, ← HermitianErrorBasis.piKron_smul', ← KrausFamily.sum_piKron,
    Complex.coe_smul]

/-! ### The simulation -/

open StabCircuit SimTableau

/-- The tableau simulation of the branch with outcomes `bs` of the circuit `C` on the product
stabilizer state `w`: the preparation `prepCircuit w` followed by `C`, from `|0…0⟩`. -/
def simProduct (C : StabCircuit (Fin n)) (w : Fin n → Fin 3 × Bool) (bs : List F2) :
    Costed (ℚ × SimTableau n) :=
  tabSim (ofGates (prepCircuit w) C) (zero n) bs

/-- **Gottesman–Knill for product stabilizer inputs.** On the product stabilizer state `w`, the
branch of `C` with outcomes `bs` has probability `(simProduct C w bs).val.1`, its output is fixed
by the stabilizer of the tableau `(simProduct C w bs).val.2`, and the simulation costs at most
`6 n^2 (m + 4 n)` elementary operations for a branch of `m` operations of `C`. -/
theorem simProduct_spec (C : StabCircuit (Fin n)) (hC : C.MeasHermitian)
    (w : Fin n → Fin 3 × Bool) (bs : List F2) :
    star (branchOp C bs *ᵥ prepState w) ⬝ᵥ (branchOp C bs *ᵥ prepState w) =
        ((simProduct C w bs).val.1 : ℂ) ∧
      branchOp C bs *ᵥ prepState w ∈
        fixedSpace ((simProduct C w bs).val.2.stabilizer : Set (Pauli (Fin n))) ∧
      (simProduct C w bs).cost ≤ 6 * n ^ 2 * (C.branchLength bs + 4 * n) := by
  obtain ⟨h1, h2, h3⟩ := gottesman_knill_zero (ofGates (prepCircuit w) C)
    ((measHermitian_ofGates _ C).2 hC) bs zeroState_mem_fixedSpace
  rw [branchOp_ofGates, ← mulVec_mulVec] at h1 h2
  rw [star_zeroState_dotProduct, mul_one] at h1
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [branchLength_ofGates]
  have := length_prepCircuit_le w
  gcongr

/-- **Clifford circuits on mixtures of product stabilizer states** (Bravyi–Kitaev, §1, proof of
the Theorem (Gottesman–Knill)). Let `C` be an adaptive circuit of Clifford gates and
measurements of Hermitian Pauli operators on `n` qubits, with input the product
`ρ = ⊗ₖ ∑_v p_k(v) E_v` of combinations of the six Pauli eigenprojectors `E_v`. For every list
of outcomes `bs`, with `K` the operator of that branch:

* the unnormalized output `K ρ K†` is `∑_w (∏ₖ p_k(w_k)) |φ_w⟩⟨φ_w|`, where `φ_w = K |w⟩` is the
  output on the product stabilizer state `|w⟩ = prepState w`;
* each `φ_w` is fixed by the stabilizer of the tableau computed by `simProduct C w bs`;
* the probability `tr (K ρ K†)` of the outcomes is `∑_w (∏ₖ p_k(w_k)) q_w`, with `q_w` the
  probability computed by `simProduct C w bs`. -/
theorem branchOp_mul_piKron_mul (C : StabCircuit (Fin n)) (hC : C.MeasHermitian)
    (p : Fin n → Fin 3 × Bool → ℝ) (bs : List F2) :
    branchOp C bs * piKron (fun k ↦ ∑ v, p k v • eigenProj v) * (branchOp C bs)ᴴ =
        ∑ w : Fin n → Fin 3 × Bool, (∏ k, (p k (w k) : ℂ)) •
          vecMulVec (branchOp C bs *ᵥ prepState w) (star (branchOp C bs *ᵥ prepState w)) ∧
      (∀ w, branchOp C bs *ᵥ prepState w ∈
        fixedSpace ((simProduct C w bs).val.2.stabilizer : Set (Pauli (Fin n)))) ∧
      trace (branchOp C bs * piKron (fun k ↦ ∑ v, p k v • eigenProj v) *
          (branchOp C bs)ᴴ) =
        ∑ w : Fin n → Fin 3 × Bool, (∏ k, (p k (w k) : ℂ)) * ((simProduct C w bs).val.1 : ℂ) := by
  have hρ : branchOp C bs * piKron (fun k ↦ ∑ v, p k v • eigenProj v) * (branchOp C bs)ᴴ =
      ∑ w : Fin n → Fin 3 × Bool, (∏ k, (p k (w k) : ℂ)) •
        vecMulVec (branchOp C bs *ᵥ prepState w) (star (branchOp C bs *ᵥ prepState w)) := by
    rw [piKron_sum_eigenProj, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]
  refine ⟨hρ, fun w ↦ (simProduct_spec C hC w bs).2.1, ?_⟩
  rw [hρ, trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [trace_smul, trace_vecMulVec, dotProduct_comm, (simProduct_spec C hC w bs).1, smul_eq_mul]

/-- **Bravyi–Kitaev, §1, Theorem (Gottesman–Knill).** Let `ρ_1, …, ρ_n` be one-qubit states
whose polarization vectors `r_k` lie in the octahedron `|r_x| + |r_y| + |r_z| ≤ 1` (for instance
copies of `ρ` and ancillas `|0⟩⟨0|`, of polarization `(0, 0, 1)`). There are probability
distributions `p_k` on the six eigenstates of `X`, `Y`, `Z` such that for every adaptive circuit
`C` of Clifford gates and measurements of Hermitian Pauli operators and every list of outcomes
`bs`, the probability `tr (K ρ K†)` of the outcomes on the input `ρ = ρ_1 ⊗ ⋯ ⊗ ρ_n` is the mean
of the probability computed by the tableau simulator `simProduct C w bs`, over `w` drawn from
the product distribution `∏ₖ p_k`; each run of the simulator costs at most `6 n^2 (m + 4 n)`
elementary operations for a branch of `m` operations of `C`. Sampling `w` and running the
simulator is the classical probabilistic simulation of the paper. -/
theorem gottesman_knill_octahedron (r : Fin n → Fin 3 → ℝ)
    (hr : ∀ k, |r k 0| + |r k 1| + |r k 2| ≤ 1) :
    ∃ p : Fin n → Fin 3 × Bool → ℝ, (∀ k v, 0 ≤ p k v) ∧ (∀ k, ∑ v, p k v = 1) ∧
      ∀ C : StabCircuit (Fin n), C.MeasHermitian → ∀ bs : List F2,
        trace (branchOp C bs * piKron (fun k ↦ bloch (r k)) * (branchOp C bs)ᴴ) =
          ∑ w : Fin n → Fin 3 × Bool,
            (∏ k, (p k (w k) : ℂ)) * ((simProduct C w bs).val.1 : ℂ) ∧
        ∀ w, (simProduct C w bs).cost ≤ 6 * n ^ 2 * (C.branchLength bs + 4 * n) := by
  choose p hp0 hp1 hpr using fun k ↦ (exists_convex_eigenProj_iff (r k)).2 (hr k)
  refine ⟨p, hp0, hp1, fun C hC bs ↦ ⟨?_, fun w ↦ (simProduct_spec C hC w bs).2.2⟩⟩
  have h : (fun k ↦ bloch (r k)) = fun k ↦ ∑ v, p k v • eigenProj v := funext fun k ↦ (hpr k).symm
  rw [h]
  exact (branchOp_mul_piKron_mul C hC p bs).2.2

end OctahedronSim
