/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CliffordPreparation
import FTQCLean.FT.Tower.OutputWait
import FTQCLean.FT.Tower.DistillCircuit
import FTQCLean.FT.Tower.MagicRealize
import FTQCLean.FT.HilbertCliffordTeleport

/-!
# The ancillas of encoded Clifford gates have small circuits

The gate `U` on a code with the projector `Π` is teleported with the ancilla `vecState (U Π)`. This
file writes the ancilla as a Clifford circuit on `|0…0⟩`. The projector is `Π = E P₀ E†`, where `E`
is an encoding circuit and `P₀` projects some qubits on `|0⟩`. The vector of `P₀` consists of Bell
pairs and zeros. A gate on the block `1` multiplies the operator from the left, and a gate on the
block `0` from the right, because the matrices of the three gates are symmetric.

## Main statements

* `STower.gates_one`, `STower.gates_zero`: gates on one half of a vectorized operator.
* `STower.exists_projector_eq`: the projector of a stabilizer code is `E P₀ E†`.
* `STower.exists_prepare_ancilla`: `vecState (U Π)` is `V |0…0⟩` up to a nonzero scalar, for a
  circuit `V` of at most `119 n ^ 2` gates, for every Clifford circuit `U` and stabilizer code.
* `STower.exists_factory_ancilla`: the Steane tower over this circuit delivers the ancilla with a
  Pauli error.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6 (gates by teleportation). The source does not count the gates of the
circuit.
-/

open Finset Matrix PauliFrame.ECCircuit DistillCircuit CSSTower STower HTower

namespace STower

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Gates on one half of a vectorized operator -/

/-- A gate on the block `b` of two blocks. -/
def blockGate (b : Fin 2) : Gate ι → Gate (Fin 2 × ι)
  | ⟨.H j, _⟩ => ⟨.H (b, j), trivial⟩
  | ⟨.S j, _⟩ => ⟨.S (b, j), trivial⟩
  | ⟨.CNOT c t h, _⟩ => ⟨.CNOT (b, c) (b, t) fun e => h (congrArg Prod.snd e), trivial⟩

omit [Fintype ι] in
theorem update_block (b b' : Fin 2) (u : Fin 2 × ι → F2) (j : ι) (c : F2) :
    (fun i => Function.update u (b, j) c (b', i)) =
      if b = b' then Function.update (fun i => u (b', i)) j c else fun i => u (b', i) := by
  funext i
  by_cases hb : b = b'
  · subst hb
    by_cases hi : i = j <;> simp [hi]
  · have : (b', i) ≠ (b, j) := fun h => hb (congrArg Prod.fst h).symm
    simp [hb, Ne.symm hb]

theorem onSite_mul_apply (j : ι) (K : Matrix F2 F2 ℂ) (A : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) : (Qubit.onSite j K * A) t s = ∑ c, K (t j) c * A (Function.update t j c) s :=
  onSite_mulVec_apply j K (fun t => A t s) t

theorem onSite_transpose (j : ι) (K : Matrix F2 F2 ℂ) :
    (Qubit.onSite j K)ᵀ = Qubit.onSite j Kᵀ := by
  ext t s
  simp only [transpose_apply, Qubit.onSite_apply, eq_comm]

theorem mul_onSite_apply (j : ι) (K : Matrix F2 F2 ℂ) (A : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) :
    (A * Qubit.onSite j K) t s = ∑ c, K c (s j) * A t (Function.update s j c) := by
  have h := onSite_mul_apply j Kᵀ Aᵀ s t
  rw [← onSite_transpose, ← transpose_mul] at h
  exact h

theorem onSite_mulVec_vecState_one (j : ι) (K : Matrix F2 F2 ℂ)
    (A : Matrix (ι → F2) (ι → F2) ℂ) :
    Qubit.onSite ((1 : Fin 2), j) K *ᵥ vecState A = vecState (Qubit.onSite j K * A) := by
  funext u
  rw [onSite_mulVec_apply]
  simp only [vecState, onSite_mul_apply, update_block]
  simp

theorem onSite_mulVec_vecState_zero (j : ι) {K : Matrix F2 F2 ℂ} (hK : Kᵀ = K)
    (A : Matrix (ι → F2) (ι → F2) ℂ) :
    Qubit.onSite ((0 : Fin 2), j) K *ᵥ vecState A = vecState (A * Qubit.onSite j K) := by
  funext u
  have h : ∀ a b, K a b = K b a := fun a b => congrFun (congrFun hK b) a
  rw [onSite_mulVec_apply]
  simp only [vecState, mul_onSite_apply, update_block, h (u (0, j))]
  simp

theorem hadamard_transpose : (Qubit.hadamard)ᵀ = Qubit.hadamard := by
  ext a b
  simp [Qubit.hadamard, mul_comm]

theorem rot_transpose (θ : ℝ) : (Qubit.rot θ)ᵀ = Qubit.rot θ := by
  simp [Qubit.rot]

/-- **A gate on the block `1`** multiplies a vectorized operator from the left. -/
theorem blockGate_one (g : Gate ι) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    (blockGate 1 g).val.toMatrix *ᵥ vecState A = vecState (g.val.toMatrix * A) := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H j => exact onSite_mulVec_vecState_one j _ A
  | S j => exact onSite_mulVec_vecState_one j _ A
  | CNOT c t h =>
    funext u
    have h' : ((1 : Fin 2), c) ≠ (1, t) := fun e => h (congrArg Prod.snd e)
    refine (MagicRealize.cnot_mulVec h' _ _).trans ?_
    refine Eq.trans ?_ (MagicRealize.cnot_mulVec h (fun x => A x fun i => u (0, i)) _).symm
    simp only [vecState, update_block]
    simp
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

/-- **A gate on the block `0`** multiplies a vectorized operator from the right. -/
theorem blockGate_zero (g : Gate ι) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    (blockGate 0 g).val.toMatrix *ᵥ vecState A = vecState (A * g.val.toMatrix) := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H j => exact onSite_mulVec_vecState_zero j hadamard_transpose A
  | S j => exact onSite_mulVec_vecState_zero j (rot_transpose _) A
  | CNOT c t h =>
    funext u
    have h' : ((0 : Fin 2), c) ≠ (0, t) := fun e => h (congrArg Prod.snd e)
    refine (MagicRealize.cnot_mulVec h' _ _).trans ?_
    simp only [vecState, update_block]
    simp [Matrix.mul_apply, CliffordGate.toMatrix, Clifford.cnot]
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

theorem gatesMat_append {Q : Type} [Fintype Q] [DecidableEq Q] (W W' : List (Gate Q)) :
    gatesMat (W ++ W') = gatesMat W' * gatesMat W := by
  induction W with
  | nil => simp [gatesMat, CliffordCircuit.toMatrix]
  | cons g W ih =>
    simp only [gatesMat, List.cons_append, List.map_cons, CliffordCircuit.toMatrix] at ih ⊢
    rw [ih, Matrix.mul_assoc]

theorem gatesMat_cons {Q : Type} [Fintype Q] [DecidableEq Q] (g : Gate Q) (W : List (Gate Q)) :
    gatesMat (g :: W) = gatesMat W * g.val.toMatrix := rfl

/-- **Gates on the block `1`** of a vectorized operator. -/
theorem gates_one (W : List (Gate ι)) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    gatesMat (W.map (blockGate 1)) *ᵥ vecState A = vecState (gatesMat W * A) := by
  induction W generalizing A with
  | nil => simp [gatesMat, CliffordCircuit.toMatrix]
  | cons g W ih =>
    rw [List.map_cons, gatesMat_cons, gatesMat_cons, ← Matrix.mulVec_mulVec, blockGate_one, ih,
      Matrix.mul_assoc]

/-- **Gates on the block `0`** of a vectorized operator, in the reverse order. -/
theorem gates_zero (W : List (Gate ι)) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    gatesMat ((W.map (blockGate 0)).reverse) *ᵥ vecState A = vecState (A * gatesMat W) := by
  induction W generalizing A with
  | nil => simp [gatesMat, CliffordCircuit.toMatrix]
  | cons g W ih =>
    rw [List.map_cons, List.reverse_cons, gatesMat_append, gatesMat_cons (W := W),
      ← Matrix.mulVec_mulVec, ih]
    change ((1 : Matrix _ _ ℂ) * _) *ᵥ _ = _
    rw [Matrix.one_mul, blockGate_zero, Matrix.mul_assoc]

/-! ### Bell pairs -/

/-- The projector on the basis vectors that are zero outside `J`. -/
def zeroOff (J : Finset ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun t s => if t = s ∧ ∀ i ∉ J, s i = 0 then 1 else 0

/-- The circuit of a Bell pair on the qubits `j` of the two blocks. -/
def bellGates (j : ι) : List (Gate (Fin 2 × ι)) :=
  [⟨.H (0, j), trivial⟩, ⟨.CNOT (0, j) (1, j) fun h => by simp at h, trivial⟩]

theorem vecState_zeroOff_empty :
    vecState (zeroOff (∅ : Finset ι)) = Pi.single (0 : Fin 2 × ι → F2) 1 := by
  funext u
  have h : ((fun i => u (1, i)) = (fun i => u (0, i)) ∧ ∀ i ∉ (∅ : Finset ι), u (0, i) = 0) ↔
      u = 0 := by
    constructor
    · rintro ⟨h1, h2⟩
      funext ⟨b, i⟩
      have h3 := h2 i (notMem_empty i)
      fin_cases b
      · exact h3
      · exact (congrFun h1 i).trans h3
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩
  simp only [vecState, zeroOff, Matrix.of_apply, h, Pi.single_apply]

/-- **One Bell pair more.** -/
theorem bell_step {J : Finset ι} {j : ι} (hj : j ∉ J) :
    gatesMat (bellGates j) *ᵥ vecState (zeroOff J) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vecState (zeroOff (insert j J)) := by
  have hne : ((0 : Fin 2), j) ≠ (1, j) := fun h => by simp at h
  have e : gatesMat (bellGates j) = Clifford.cnot ((0 : Fin 2), j) (1, j) *
      Qubit.onSite ((0 : Fin 2), j) Qubit.hadamard := congrArg (· * _) (Matrix.one_mul _)
  funext u
  rw [e, ← Matrix.mulVec_mulVec, MagicRealize.cnot_mulVec hne, onSite_mulVec_apply]
  simp only [vecState, zeroOff, Matrix.of_apply, update_block, Pi.smul_apply, smul_eq_mul]
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, ne_eq, hne, not_false_eq_true,
    Function.update_of_ne]
  have key : ∀ x y : F2, (x + y = 0 ↔ x = y) := by decide
  have h1 : ¬ (Function.update (fun i => u (1, i)) j (u (1, j) + u (0, j)) =
      Function.update (fun i => u (0, i)) j 1 ∧
        ∀ i ∉ J, Function.update (fun i => u (0, i)) j 1 i = 0) := fun h => by
    have := h.2 j hj
    simp at this
  have h2 : (Function.update (fun i => u (1, i)) j (u (1, j) + u (0, j)) =
      Function.update (fun i => u (0, i)) j 0 ∧
        ∀ i ∉ J, Function.update (fun i => u (0, i)) j 0 i = 0) ↔
      ((fun i => u (1, i)) = (fun i => u (0, i)) ∧ ∀ i ∉ insert j J, u (0, i) = 0) := by
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨funext fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : i = j
        · subst hi
          have := congrFun h3 i
          simp only [Function.update_self] at this
          exact (key _ _).1 this
        · have := congrFun h3 i
          rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
      · rw [mem_insert, not_or] at hi
        have := h4 i hi.2
        rwa [Function.update_of_ne hi.1] at this
    · rintro ⟨h3, h4⟩
      refine ⟨funext fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          exact (key _ _).2 (congrFun h3 i)
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact congrFun h3 i
      · by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          exact h4 i (by simp [hij, hi])
  have h0 : ∀ x : F2, Qubit.hadamard x 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun x => by
    simp [Qubit.hadamard]
  rw [show (univ : Finset F2) = {0, 1} from rfl, sum_pair (by decide), ite_eq_right h1, h0]
  simp only [h2, mul_zero, add_zero]

theorem exists_bell (J : Finset ι) : ∃ (W : List (Gate (Fin 2 × ι))) (c : ℂ), c ≠ 0 ∧
    W.length = 2 * #J ∧ gatesMat W *ᵥ Pi.single 0 1 = c • vecState (zeroOff J) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨[], 1, one_ne_zero, rfl, by
      rw [vecState_zeroOff_empty, one_smul]
      exact Matrix.one_mulVec _⟩
  | insert j J hj ih =>
    obtain ⟨W, c, hc, hl, h⟩ := ih
    refine ⟨W ++ bellGates j, c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, mul_ne_zero hc (by simp), ?_, ?_⟩
    · rw [List.length_append, hl, card_insert_of_notMem hj]
      rfl
    · rw [gatesMat_append, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, bell_step hj, smul_smul]

/-- **A vectorized operator `M P₀ N`** with Clifford circuits `M` and `N` is prepared by a
circuit. -/
theorem exists_prepare_vecState (J : Finset ι) (WM WN : List (Gate ι)) :
    ∃ (W : List (Gate (Fin 2 × ι))) (c : ℂ), c ≠ 0 ∧
      W.length = 2 * #J + (WM.length + WN.length) ∧
      gatesMat W *ᵥ Pi.single 0 1 = c • vecState (gatesMat WM * zeroOff J * gatesMat WN) := by
  obtain ⟨W, c, hc, hl, h⟩ := exists_bell J
  refine ⟨W ++ (WM.map (blockGate 1) ++ (WN.map (blockGate 0)).reverse), c, hc, ?_, ?_⟩
  · simp [hl]
  · rw [gatesMat_append, gatesMat_append, ← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, gates_one, Matrix.mulVec_smul, gates_zero]

/-! ### The ancilla of a Clifford gate -/

/-- The product of the projectors on `|0⟩` at the qubits of a list. -/
theorem prod_proj_eq (l : List ι) :
    (l.map fun i => (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix (Pauli.Z i))).prod =
      Matrix.of fun t s : ι → F2 => if t = s ∧ ∀ i ∈ l, s i = 0 then (1 : ℂ) else 0 := by
  induction l with
  | nil => ext t s; simp [Matrix.one_apply]
  | cons j l ih =>
    have hZ : (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix (Pauli.Z j)) =
        Matrix.diagonal fun s : ι → F2 => if s j = 0 then (1 : ℂ) else 0 := by
      ext t s
      rw [Matrix.smul_apply, Matrix.add_apply, Pauli.toMatrix_Z_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      by_cases h : t = s
      · subst h
        have : t j = 0 ∨ t j = 1 := by generalize t j = x; revert x; decide
        rcases this with h | h
        · simp only [h, ↓reduceIte, ZMod.val_zero, pow_zero, smul_eq_mul]
          norm_num
        · simp only [h, ↓reduceIte, smul_eq_mul]
          norm_num [ZMod.val_one]
      · simp [h]
    rw [List.map_cons, List.prod_cons, ih, hZ]
    ext t s
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply]
    by_cases h : t = s
    · subst h
      by_cases h1 : t j = 0 <;> simp [h1]
    · simp [h]

theorem conj_list_prod {E : Matrix (ι → F2) (ι → F2) ℂ} (hE : Eᴴ * E = 1) (hE' : E * Eᴴ = 1)
    {α : Type} (f : α → Matrix (ι → F2) (ι → F2) ℂ) (l : List α) :
    (l.map fun a => E * f a * Eᴴ).prod = E * (l.map f).prod * Eᴴ := by
  induction l with
  | nil => simp [hE']
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    calc E * f a * Eᴴ * (E * (l.map f).prod * Eᴴ)
        = E * f a * (Eᴴ * E) * (l.map f).prod * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (f a * (l.map f).prod) * Eᴴ := by rw [hE, Matrix.mul_one, Matrix.mul_assoc E]

/-- **The projector of a code is conjugate to the projector on `|0⟩` at some qubits**, by every
unitary with a certain Clifford action. -/
theorem exists_projector_eq (S : StabCode ι) : ∃ (J : Finset ι) (φ : PauliAut ι),
    ∀ E : Matrix (ι → F2) (ι → F2) ℂ, E ∈ Matrix.unitaryGroup (ι → F2) ℂ →
      (∀ P, E * Pauli.toMatrix P = Pauli.toMatrix (φ P) * E) →
        S.projector = E * zeroOff J * Eᴴ := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  have hr : Fintype.card (Fin S.rank) ≤ Fintype.card ι := by
    have := hM.card_add_numLogical
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hr
  obtain ⟨φ, hφ⟩ := PauliAut.exists_apply_Z_eq M hM.isGeneratedBy.isHermitian
    hM.isGeneratedBy.commute hM.isIndependent e
  refine ⟨(univ.map e)ᶜ, φ, fun E hE h => ?_⟩
  have h1 : Eᴴ * E = 1 := Unitary.star_mul_self_of_mem hE
  have h2 : E * Eᴴ = 1 := Unitary.mul_star_self_of_mem hE
  have h3 : ∀ i, (2 : ℂ)⁻¹ • (1 + Pauli.toMatrix (M i)) =
      E * ((2 : ℂ)⁻¹ • (1 + Pauli.toMatrix (Pauli.Z (e i)))) * Eᴴ := fun i => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, h, hφ, Matrix.mul_one, Matrix.add_mul,
      h2, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [hM.isGeneratedBy.projector_eq_prod, List.ofFn_eq_map]
  simp only [h3]
  rw [conj_list_prod h1 h2]
  have h4 := prod_proj_eq ((List.finRange S.rank).map e)
  rw [List.map_map] at h4
  refine congrArg (E * · * Eᴴ) (h4.trans ?_)
  ext t s
  simp [zeroOff]

theorem exists_gates {C : CliffordCircuit ι} (hC : ∀ g ∈ C, g.IsHSCNOT) :
    ∃ W : List (Gate ι), W.map Subtype.val = C :=
  ⟨C.attachWith _ hC, by simp⟩

/-- At most `39 n ^ 2` gates `H`, `R_{π/4}`, `CNOT` implement a Clifford operation on `n` qubits. -/
theorem exists_gates_toPauliAut (φ : PauliAut ι) : ∃ W : List (Gate ι),
    W.length ≤ 39 * Fintype.card ι ^ 2 ∧
      ∀ P, gatesMat W * Pauli.toMatrix P = Pauli.toMatrix (φ P) * gatesMat W := by
  obtain ⟨C, hg, hl, h⟩ := CliffordCircuit.exists_isHSCNOT_length_le φ
  obtain ⟨W, rfl⟩ := exists_gates hg
  rw [List.length_map] at hl
  have h2 : Fintype.card ι ≤ Fintype.card ι ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨W, by nlinarith, fun P => ?_⟩
  rw [gatesMat, CliffordCircuit.toMatrix_mul_toMatrix, ← CliffordCircuit.toPauliAut_apply, h]

theorem gatesMat_mem {Q : Type} [Fintype Q] [DecidableEq Q] (W : List (Gate Q)) :
    gatesMat W ∈ Matrix.unitaryGroup (Q → F2) ℂ := CliffordCircuit.toMatrix_mem_unitaryGroup _

/-- **The ancilla of a Clifford gate is prepared by a circuit** (Gottesman `1310.2984v3`,
Section 6). For a Clifford circuit `D` and a stabilizer code `S` on `n` qubits, the vector
`vecState (U Π)`, `U` the matrix of `D` and `Π` the projector on the code, is up to a nonzero
scalar `V |0…0⟩`, `V` the matrix of a circuit of at most `119 n ^ 2` Hadamard, phase and
controlled-NOT gates on `2 n` qubits. The bound does not depend on the length of `D`. -/
theorem exists_prepare_ancilla (S : StabCode ι) (D : List (Gate ι)) :
    ∃ (W : List (Gate (Fin 2 × ι))) (c : ℂ), c ≠ 0 ∧
      W.length ≤ 119 * Fintype.card ι ^ 2 ∧
      gatesMat W *ᵥ Pi.single 0 1 = c • vecState (gatesMat D * S.projector) := by
  obtain ⟨J, φ, hφ⟩ := exists_projector_eq S
  obtain ⟨W₁, l₁, cE⟩ := exists_gates_toPauliAut φ
  obtain ⟨W₂, l₂, cN⟩ := exists_gates_toPauliAut φ⁻¹
  obtain ⟨W₃, l₃, cG⟩ := exists_gates_toPauliAut
    (CliffordCircuit.toPauliAut (D.map Subtype.val))
  have cD : ∀ P, gatesMat D * Pauli.toMatrix P =
      Pauli.toMatrix (CliffordCircuit.toPauliAut (D.map Subtype.val) P) * gatesMat D := fun P => by
    rw [gatesMat, CliffordCircuit.toMatrix_mul_toMatrix, ← CliffordCircuit.toPauliAut_apply]
  set E := gatesMat W₁
  set N := gatesMat W₂
  have uE : E ∈ Matrix.unitaryGroup (ι → F2) ℂ := gatesMat_mem _
  have uN : N ∈ Matrix.unitaryGroup (ι → F2) ℂ := gatesMat_mem _
  have e1 : Eᴴ * E = 1 := Unitary.star_mul_self_of_mem uE
  have n2 : N * Nᴴ = 1 := Unitary.mul_star_self_of_mem uN
  have g2 : gatesMat W₃ * (gatesMat W₃)ᴴ = 1 := Unitary.mul_star_self_of_mem (gatesMat_mem _)
  have d2 : gatesMat D * (gatesMat D)ᴴ = 1 := Unitary.mul_star_self_of_mem (gatesMat_mem _)
  obtain ⟨c', hc', hNE⟩ := Clifford.exists_smul_eq_of_forall_conj_eq uN
    (Unitary.star_mem uE) (fun P => by
      rw [cN, Matrix.mul_assoc, n2, Matrix.mul_one]
      change _ = Eᴴ * Pauli.toMatrix P * Eᴴᴴ
      rw [conjTranspose_conjTranspose]
      have h3 := cE (φ⁻¹ P)
      rw [show φ (φ⁻¹ P) = P by rw [← PauliAut.mul_apply, mul_inv_cancel]; rfl] at h3
      rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc, e1, Matrix.one_mul])
  obtain ⟨c₃, hc₃, hG⟩ := Clifford.exists_smul_eq_of_forall_conj_eq (gatesMat_mem W₃)
    (gatesMat_mem D) (fun P => by
      rw [cG, cD, Matrix.mul_assoc, Matrix.mul_assoc, g2, d2])
  have hc0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have hc3 : c₃ ≠ 0 := by
    rintro rfl
    simp at hc₃
  obtain ⟨W, c, hc, hl, h⟩ := exists_prepare_vecState J (W₁ ++ W₃) W₂
  refine ⟨W, c * (c' * c₃), mul_ne_zero hc (mul_ne_zero hc0 hc3), ?_, ?_⟩
  · have h1 : #J ≤ Fintype.card ι := card_le_univ J
    have h2 : Fintype.card ι ≤ Fintype.card ι ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [hl, List.length_append]
    omega
  · have h4 : vecState (gatesMat (W₁ ++ W₃) * zeroOff J * N) =
        (c' * c₃) • vecState (gatesMat D * S.projector) := by
      have h5 : gatesMat (W₁ ++ W₃) * zeroOff J * N =
          (c' * c₃) • (gatesMat D * S.projector) := by
        rw [hφ E uE cE, gatesMat_append, hNE, hG, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.smul_mul, smul_smul]
        simp only [Matrix.mul_assoc]
        rfl
      rw [h5]
      rfl
    rw [h, h4, smul_smul]

/-- **A factory of the ancilla of a Clifford gate.** For every Clifford circuit `D` and stabilizer
code `S` on `n` qubits there are a list `W` of at most `119 n ^ 2` gates on `2 n` qubits and a
number `c ≠ 0` with the following property. Take the tower with any number `k` of levels over
`factory idle W`, and let every output wait `u` steps before it is used. For all faults that, in the
tower, are in `Φ`, where `Φ` contains no set of `common`, the output, corrected as the record says
and averaged over the records, is `c vecState (U Π)` with a Pauli error `e`. The error on the qubit
`q` is zero unless `Φ` contains a set of `wit q` or one of the `u` waits of `q` is faulty. -/
theorem exists_factory_ancilla (S : StabCode ι) (D : List (Gate ι)) :
    ∃ (W : List (Gate (Fin 2 × ι))) (c : ℂ), c ≠ 0 ∧ W.length ≤ 119 * Fintype.card ι ^ 2 ∧
      ∀ (idle : Bool) (w k u : ℕ) {Φ : Finset (((factory idle W).tower w k).C.L)}
        {F : ((factory idle W).tower w k).C.L ⊕ ((Fin 2 × ι) × Fin u) → Fault},
        (∀ s, s ∉ Φ → F (.inl s) = 0) → (∀ M ∈ (factory idle W).common w k, ¬ M ⊆ Φ) →
        ∃ e : (Fin 2 × ι → Bool) × (Fin 2 × ι → Bool),
          (∀ q, (∀ M ∈ (factory idle W).wit w q k, ¬ M ⊆ Φ) → (∀ j, F (.inr (q, j)) = 0) →
            e.1 q = false ∧ e.2 q = false) ∧
          ∀ a a' : Fin 2 × ι → Bool,
            ∑ r : ((factory idle W).tower w k).C.L ⊕ ((Fin 2 × ι) × Fin u) → Bool,
              F2.sign ℂ (F2.ofBool (sgnI ((factory idle W).corT w k (r ∘ Sum.inl)) a a')) *
                (((factory idle W).tower w k).hold u).outVal F
                  (opI ((factory idle W).tower w k).o a a') r =
            F2.sign ℂ (F2.ofBool (sgnI e a a')) *
              (star (c • vecState (gatesMat D * S.projector)) ⬝ᵥ
                pmat (toF a) (toF a') *ᵥ (c • vecState (gatesMat D * S.projector))) := by
  obtain ⟨W, c, hc, hl, h⟩ := exists_prepare_ancilla S D
  refine ⟨W, c, hc, hl, fun idle w k u Φ F hF hΦ => ?_⟩
  obtain ⟨e, he, h1⟩ := factory_out idle w W k (F := F ∘ Sum.inl) hF hΦ
  obtain ⟨f, hf, h3⟩ := ((factory idle W).tower w k).hold_out u F
  refine ⟨f + e, fun q hq hj => ?_, fun a a' => ?_⟩
  · obtain ⟨x1, x2⟩ := he q hq
    obtain ⟨y1, y2⟩ := hf q hj
    exact ⟨(congrArg₂ (· + ·) y1 x1).trans rfl, (congrArg₂ (· + ·) y2 x2).trans rfl⟩
  · refine (h3 (fun ρ => F2.sign ℂ (F2.ofBool (sgnI ((factory idle W).corT w k ρ) a a'))) a
      a').trans ?_
    rw [h1 a a', ← mul_assoc, ← F2.sign_add, ← bf_add, ← sgnI_add]
    refine congrArg _ ?_
    rw [← h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have h2 : star (Pi.single 0 1 : (Fin 2 × ι → F2) → ℂ) = Pi.single 0 1 := by
      rw [← Pi.single_star, star_one]
    rw [h2, single_one_dotProduct, Matrix.mulVec_single_one]
    rfl

end STower
