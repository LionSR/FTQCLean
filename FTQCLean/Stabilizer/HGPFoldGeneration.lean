/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPFoldGadgets
import FTQCLean.Clifford.Generation

/-!
# The fold gadgets and in-block `CNOT`s generate the logical Clifford group

arXiv:2407.18490 (Xu et al.), Thm. `theorem:parallel_Clifford_gates`, first claim, corrected to
symmetric hypergraph product codes (`docs/paper-gaps/xu24_hgp_clifford_generation.tex`): on the
logical qubits `κ × κ` of a symmetric hypergraph product code with the canonical logical basis of
`Stabilizer/HGPLogicalBasis.lean` (one information set `κ` on both factors), the logical actions of

* **H-SWAP**, `(x, z) ↦ (z ∘ τ, x ∘ τ)` with `τ (i, j) = (j, i)` (`HGPFold.hSwap_canonicalX`,
  `HGPFold.hSwap_canonicalZ`),
* **CZ-S**, `(x, z) ↦ (x, z + x ∘ τ)` (`HGPFold.logicalCZS`, `HGPFold.czS_canonicalX`,
  `HGPFold.czS_canonicalZ`), and
* the in-block logical `CNOT`s between any two logical qubits

generate the whole binary symplectic group `Sp(2k, F₂)`, `k = |κ|²`. So every logical Clifford
operation, up to a logical Pauli operator, is a finite product of these gadgets.

The proof produces the phase gate and the Hadamard gate on every single logical qubit and then
uses the generation of `Sp(2k, F₂)` by `H`, `S` and `CNOT` (`Symp.closure_gateSet`, Gottesman
Procedure 6.5). For `i ≠ j`, with `a = (i, i)` (fixed by `τ`) and `b = (i, j)`, conjugating
CZ-S by `CNOT_{b → a}` and by `CNOT_{a → (j, i)}` and multiplying the four lower-triangular
matrices leaves `S_b`; two further `CNOT` conjugations move `S_b` to any qubit, and conjugation by
H-SWAP turns lower-triangular into upper-triangular matrices, with `H_q = U_q S_q U_q`.

## Main results

* `HGPFold.hSwapSp`, `HGPFold.czSSp`, `HGPFold.cnotSp`: the gadgets as elements of
  `Matrix.symplecticGroup (κ × κ) F2`.
* `HGPFold.czSMatrix_mulVec`, `HGPFold.hSwapMatrix_mulVec`: their action on logical Pauli vectors
  is `HGPFold.logicalCZS` and `(x, z) ↦ (z ∘ τ, x ∘ τ)`.
* `HGPFold.closure_gadgetSet`: the gadgets generate `Sp(2k, F₂)`.
* `HGPFold.exists_list_prod_eq`: every binary symplectic matrix on the logical qubits is the
  product of a finite list of gadgets.

**Scope restriction (logical model, in-block CNOTs as primitives):** the gadgets enter through
their logical binary symplectic actions; signs are recovered from logical Pauli corrections. The
in-block logical `CNOT`s are primitives here; the source realizes them by the measurement-based
`CNOT` of Fig. `fig:Clifford_circuits`(c) with grid Pauli product measurements and teleportation
through ancilla blocks, which is not formalized. Documented in
`docs/paper-gaps/xu24_hgp_clifford_generation.tex`.
-/

open Matrix

namespace HGPFold

variable (κ : Type*) [DecidableEq κ]

/-! ### The logical transpose -/

/-- The permutation matrix of the logical transpose `τ (i, j) = (j, i)` of the logical qubits
`κ × κ` (arXiv:2407.18490, Tab. `tab:HGP_gadgets`: H-SWAP swaps `Q̄_{ij}` and `Q̄_{ji}`, CZ-S
couples them). -/
def transposeMatrix : Matrix (κ × κ) (κ × κ) F2 :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

variable {κ}

/-- The entries of the transpose matrix. -/
theorem transposeMatrix_apply (p q : κ × κ) :
    transposeMatrix κ p q = if p = q.swap then 1 else 0 := rfl

/-- The transpose matrix is symmetric. -/
theorem transposeMatrix_transpose : (transposeMatrix κ)ᵀ = transposeMatrix κ := by
  ext p q
  simp only [transpose_apply, transposeMatrix_apply, eq_comm (a := q), Prod.swap_eq_iff_eq_swap]

variable [Fintype κ]

/-- Left multiplication by the transpose matrix permutes the rows. -/
theorem transposeMatrix_mul_apply (M : Matrix (κ × κ) (κ × κ) F2) (p q : κ × κ) :
    (transposeMatrix κ * M) p q = M p.swap q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [transposeMatrix_apply]
  · intro r _ hr
    have : p ≠ r.swap := fun h => hr (by rw [h, Prod.swap_swap])
    simp [transposeMatrix_apply, this]
  · simp

/-- Right multiplication by the transpose matrix permutes the columns. -/
theorem mul_transposeMatrix_apply (M : Matrix (κ × κ) (κ × κ) F2) (p q : κ × κ) :
    (M * transposeMatrix κ) p q = M p q.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q.swap]
  · simp [transposeMatrix_apply]
  · intro r _ hr
    simp [transposeMatrix_apply, hr]
  · simp

/-- The transpose is an involution. -/
theorem transposeMatrix_mul_self : transposeMatrix κ * transposeMatrix κ = 1 := by
  ext p q
  rw [transposeMatrix_mul_apply, transposeMatrix_apply, Matrix.one_apply]
  simp only [Prod.swap_inj]

/-- The transpose matrix acts on vectors by precomposition with the swap. -/
theorem transposeMatrix_mulVec (u : κ × κ → F2) : transposeMatrix κ *ᵥ u = u ∘ Prod.swap := by
  funext p
  rw [mulVec, dotProduct, Finset.sum_eq_single p.swap]
  · simp [transposeMatrix_apply]
  · intro r _ hr
    have : p ≠ r.swap := fun h => hr (by rw [h, Prod.swap_swap])
    simp [transposeMatrix_apply, this]
  · simp

/-! ### Lower and upper unipotent symplectic matrices -/

/-- Over `F₂` every matrix is its own negative. -/
theorem matrix_add_self {m o : Type*} (M : Matrix m o F2) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- Over `F₂`, `-M = M`. -/
theorem matrix_neg_eq {m o : Type*} (M : Matrix m o F2) : -M = M :=
  neg_eq_of_add_eq_zero_left (matrix_add_self M)

variable (κ) in
/-- The lower unipotent matrix `[[1, 0], [B, 1]]`: `(x, z) ↦ (x, z + B x)` (for `B` a matrix unit,
the phase gate; for `B` the transpose matrix, CZ-S). -/
def lowerM (B : Matrix (κ × κ) (κ × κ) F2) : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2 :=
  fromBlocks 1 0 B 1

variable (κ) in
/-- The upper unipotent matrix `[[1, B], [0, 1]]`: `(x, z) ↦ (x + B z, z)`. -/
def upperM (B : Matrix (κ × κ) (κ × κ) F2) : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2 :=
  fromBlocks 1 B 0 1

/-- A lower unipotent matrix with symmetric `B` is symplectic. -/
theorem lowerM_mem {B : Matrix (κ × κ) (κ × κ) F2} (hB : Bᵀ = B) :
    lowerM κ B ∈ symplecticGroup (κ × κ) F2 := by
  rw [lowerM, Symp.fromBlocks_mem_symplecticGroup_iff]
  refine ⟨by rw [hB, transpose_one, one_mul, mul_one], by simp, by simp⟩

/-- An upper unipotent matrix with symmetric `B` is symplectic. -/
theorem upperM_mem {B : Matrix (κ × κ) (κ × κ) F2} (hB : Bᵀ = B) :
    upperM κ B ∈ symplecticGroup (κ × κ) F2 := by
  rw [upperM, Symp.fromBlocks_mem_symplecticGroup_iff]
  refine ⟨by simp, by rw [hB, transpose_one, one_mul, mul_one], by simp⟩

/-- Lower unipotent matrices multiply by adding their blocks. -/
theorem lowerM_mul (B C : Matrix (κ × κ) (κ × κ) F2) :
    lowerM κ B * lowerM κ C = lowerM κ (B + C) := by
  rw [lowerM, lowerM, lowerM, fromBlocks_multiply]
  simp [add_comm]

omit [Fintype κ] in
/-- The phase gate is lower unipotent. -/
theorem phaseMatrix_eq_lowerM (q : κ × κ) : Symp.phaseMatrix q = lowerM κ (single q q 1) := rfl

/-! ### The gadgets -/

variable (κ) in
/-- **H-SWAP** on the logical qubits (arXiv:2407.18490, Tab. `tab:HGP_gadgets`): transversal `H̄`
followed by the swaps `Q̄_{ij} ↔ Q̄_{ji}`, `(x, z) ↦ (z ∘ τ, x ∘ τ)`. -/
def hSwapMatrix : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2 :=
  fromBlocks 0 (transposeMatrix κ) (transposeMatrix κ) 0

variable (κ) in
/-- **CZ-S** on the logical qubits (arXiv:2407.18490, Tab. `tab:HGP_gadgets`): `S̄` on the
diagonal qubits `Q̄_{ii}` and `CZ̄` on the pairs `{Q̄_{ij}, Q̄_{ji}}`, `(x, z) ↦ (x, z + x ∘ τ)`. -/
def czSMatrix : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2 :=
  lowerM κ (transposeMatrix κ)

/-- H-SWAP acts on a logical Pauli vector by `(x, z) ↦ (z ∘ τ, x ∘ τ)`, the logical action of the
physical H-SWAP on the canonical basis (`hSwap_canonicalX`, `hSwap_canonicalZ`). -/
theorem hSwapMatrix_mulVec (a b : κ × κ → F2) :
    hSwapMatrix κ *ᵥ Symp.mk a b = Symp.mk (b ∘ Prod.swap) (a ∘ Prod.swap) := by
  simp only [hSwapMatrix, Symp.mk, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, add_zero, transposeMatrix_mulVec]

/-- CZ-S acts on a logical Pauli vector by `HGPFold.logicalCZS`, the logical action of the
physical CZ-S on the canonical basis (`czS_canonicalX`, `czS_canonicalZ`). -/
theorem czSMatrix_mulVec (v : Symp (κ × κ) F2) : czSMatrix κ *ᵥ v = logicalCZS κ v := by
  rw [← Symp.mk_x_z v, logicalCZS_mk]
  simp only [czSMatrix, lowerM, Symp.mk, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, zero_add, one_mulVec, transposeMatrix_mulVec, add_comm]

/-- H-SWAP is symplectic. -/
theorem hSwapMatrix_mem : hSwapMatrix κ ∈ symplecticGroup (κ × κ) F2 := by
  rw [hSwapMatrix, Symp.fromBlocks_mem_symplecticGroup_iff]
  refine ⟨by simp, by simp, ?_⟩
  rw [transposeMatrix_transpose, transposeMatrix_mul_self, transpose_zero, zero_mul, zero_sub,
    matrix_neg_eq]

/-- CZ-S is symplectic. -/
theorem czSMatrix_mem : czSMatrix κ ∈ symplecticGroup (κ × κ) F2 :=
  lowerM_mem transposeMatrix_transpose

variable (κ) in
/-- The H-SWAP gadget as a symplectic matrix. -/
def hSwapSp : symplecticGroup (κ × κ) F2 := ⟨hSwapMatrix κ, hSwapMatrix_mem⟩

variable (κ) in
/-- The CZ-S gadget as a symplectic matrix. -/
def czSSp : symplecticGroup (κ × κ) F2 := ⟨czSMatrix κ, czSMatrix_mem⟩

/-- The in-block logical `CNOT` from `c` to `t` as a symplectic matrix. -/
def cnotSp {c t : κ × κ} (h : c ≠ t) : symplecticGroup (κ × κ) F2 :=
  ⟨Symp.cnotMatrix c t, Symp.cnotMatrix_mem h⟩

variable (κ) in
/-- **The gadget set** of arXiv:2407.18490, Thm. `theorem:parallel_Clifford_gates`, on a
symmetric hypergraph product code, by logical action: H-SWAP, CZ-S and the in-block logical
`CNOT`s. -/
def gadgetSet : Set (symplecticGroup (κ × κ) F2) :=
  {hSwapSp κ, czSSp κ} ∪ {g | ∃ c t, ∃ h : c ≠ t, g = cnotSp h}

/-! ### Conjugation identities -/

/-- `(1 + E_{tc})² = 1` over `F₂` for `c ≠ t`. -/
theorem one_add_single_mul_self {c t : κ × κ} (h : c ≠ t) :
    (1 + single t c (1 : F2)) * (1 + single t c 1) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one]
  rw [single_mul_single_of_ne (h := h), add_zero, add_assoc, matrix_add_self, add_zero]

/-- `E_{ij} E_{kl} = 0` for `j ≠ k`. -/
theorem single_mul_single_one_of_ne {i j k l : κ × κ} (h : j ≠ k) :
    single i j (1 : F2) * single k l 1 = 0 :=
  single_mul_single_of_ne 1 i j k h 1

/-- **Conjugating a lower unipotent matrix by a `CNOT`**: `CNOT · [[1,0],[B,1]] · CNOT =
[[1,0],[Aᵀ B A]]` with `A = 1 + E_{tc}`. -/
theorem cnotMatrix_mul_lowerM_mul {c t : κ × κ} (h : c ≠ t) (B : Matrix (κ × κ) (κ × κ) F2) :
    Symp.cnotMatrix c t * lowerM κ B * Symp.cnotMatrix c t =
      lowerM κ ((1 + single c t 1) * B * (1 + single t c 1)) := by
  rw [Symp.cnotMatrix, lowerM, lowerM, fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_one, mul_zero, add_zero, zero_mul, zero_add, Matrix.mul_assoc]
  rw [one_add_single_mul_self h, one_add_single_mul_self h.symm]

/-- **Conjugating a lower unipotent matrix by H-SWAP** gives the upper unipotent matrix of
`τ B τ`. -/
theorem hSwapMatrix_mul_lowerM_mul (B : Matrix (κ × κ) (κ × κ) F2) :
    hSwapMatrix κ * lowerM κ B * hSwapMatrix κ =
      upperM κ (transposeMatrix κ * B * transposeMatrix κ) := by
  rw [hSwapMatrix, lowerM, upperM, fromBlocks_multiply, fromBlocks_multiply]
  simp only [zero_mul, mul_one, zero_add, mul_zero, add_zero, transposeMatrix_mul_self]

/-- `E_{yx} τ = E_{y, τ x}`. -/
theorem single_mul_transposeMatrix (y x : κ × κ) :
    single y x (1 : F2) * transposeMatrix κ = single y x.swap 1 := by
  ext p q
  simp only [mul_transposeMatrix_apply, single_apply, Prod.swap_eq_iff_eq_swap]

/-- `τ E_{xy} = E_{τ x, y}`. -/
theorem transposeMatrix_mul_single (x y : κ × κ) :
    transposeMatrix κ * single x y (1 : F2) = single x.swap y 1 := by
  ext p q
  simp only [transposeMatrix_mul_apply, single_apply, Prod.swap_eq_iff_eq_swap]

/-- **The congruence of the transpose by a transvection**: for `x ≠ y`,
`(1 + E_{yx}) τ (1 + E_{xy}) = τ + E_{y, τx} + E_{τx, y} + [τx = x] E_{yy}`. -/
theorem transvection_transposeMatrix {x y : κ × κ} :
    (1 + single y x (1 : F2)) * transposeMatrix κ * (1 + single x y 1) =
      transposeMatrix κ + single y x.swap 1 + single x.swap y 1 +
        (if x.swap = x then single y y 1 else 0) := by
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_transposeMatrix,
    transposeMatrix_mul_single]
  by_cases hx : x.swap = x
  · simp only [hx, ↓reduceIte, single_mul_single_same, mul_one]
    abel
  · rw [single_mul_single_of_ne (h := hx)]
    simp only [hx, ↓reduceIte, add_zero]

/-! ### Generation -/

/-- The gadgets are involutions: H-SWAP squares to `1`. -/
theorem hSwapMatrix_mul_self : hSwapMatrix κ * hSwapMatrix κ = 1 := by
  rw [hSwapMatrix, fromBlocks_multiply]
  simp only [mul_zero, zero_add, transposeMatrix_mul_self, add_zero, zero_mul, fromBlocks_one]

/-- CZ-S squares to `1`. -/
theorem czSMatrix_mul_self : czSMatrix κ * czSMatrix κ = 1 := by
  rw [czSMatrix, lowerM_mul, matrix_add_self, lowerM, fromBlocks_one]

/-- A `CNOT` squares to `1`. -/
theorem cnotMatrix_mul_self {c t : κ × κ} (h : c ≠ t) :
    Symp.cnotMatrix c t * Symp.cnotMatrix c t = 1 := by
  rw [Symp.cnotMatrix, fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_mul, zero_add, one_add_single_mul_self h,
    one_add_single_mul_self h.symm, fromBlocks_one]

variable (κ) in
/-- A matrix lies in the group generated by the gadgets. -/
def InG (M : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2) : Prop :=
  ∃ h : M ∈ symplecticGroup (κ × κ) F2,
    (⟨M, h⟩ : symplecticGroup (κ × κ) F2) ∈ Subgroup.closure (gadgetSet κ)

/-- The generated group is closed under products. -/
theorem InG.mul {M N : Matrix ((κ × κ) ⊕ (κ × κ)) ((κ × κ) ⊕ (κ × κ)) F2} (hM : InG κ M)
    (hN : InG κ N) : InG κ (M * N) := by
  obtain ⟨h1, h2⟩ := hM
  obtain ⟨h3, h4⟩ := hN
  exact ⟨Submonoid.mul_mem _ h1 h3, Subgroup.mul_mem _ h2 h4⟩

/-- H-SWAP lies in the generated group (arXiv:2407.18490, Fig. `fig:Clifford_circuits`(a)). -/
theorem inG_hSwap : InG κ (hSwapMatrix κ) :=
  ⟨hSwapMatrix_mem, Subgroup.subset_closure (Or.inl (Or.inl rfl))⟩

/-- CZ-S lies in the generated group (arXiv:2407.18490, Fig. `fig:Clifford_circuits`(b)). -/
theorem inG_czS : InG κ (czSMatrix κ) :=
  ⟨czSMatrix_mem, Subgroup.subset_closure (Or.inl (Or.inr rfl))⟩

/-- An in-block `CNOT` lies in the generated group (arXiv:2407.18490,
Fig. `fig:Clifford_circuits`(c)). -/
theorem inG_cnot {c t : κ × κ} (h : c ≠ t) : InG κ (Symp.cnotMatrix c t) :=
  ⟨Symp.cnotMatrix_mem h, Subgroup.subset_closure (Or.inr ⟨c, t, h, rfl⟩)⟩

/-- Conjugation by a `CNOT` keeps lower unipotent matrices in the generated group. -/
theorem inG_lowerM_conj {c t : κ × κ} (h : c ≠ t) {B : Matrix (κ × κ) (κ × κ) F2}
    (hB : InG κ (lowerM κ B)) :
    InG κ (lowerM κ ((1 + single c t 1) * B * (1 + single t c 1))) := by
  rw [← cnotMatrix_mul_lowerM_mul h]
  exact ((inG_cnot h).mul hB).mul (inG_cnot h)

/-- **A single-qubit phase gate from CZ-S** (arXiv:2407.18490, App.
`sec:proof_parallel_Clifford_gates`, the role of CZ-S): for `i ≠ j` the phase gate on `(i, j)` is
the product of CZ-S, its conjugate by `CNOT_{(i,j) → (i,i)}`, CZ-S and its conjugate by
`CNOT_{(i,i) → (j,i)}`. -/
theorem inG_phase_of_ne {i j : κ} (hij : i ≠ j) : InG κ (Symp.phaseMatrix (i, j)) := by
  have hab : ((i, j) : κ × κ) ≠ (i, i) := fun h => hij (congrArg Prod.snd h).symm
  have hac : ((i, i) : κ × κ) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
  have h1 := inG_lowerM_conj hab (inG_czS (κ := κ))
  have h2 := inG_lowerM_conj hac (inG_czS (κ := κ))
  rw [transvection_transposeMatrix] at h1 h2
  have hji : ((i, j) : κ × κ) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
  simp only [Prod.swap_prod_mk, ↓reduceIte, hji] at h1 h2
  have h := ((inG_czS.mul h1).mul inG_czS).mul h2
  rw [czSMatrix, lowerM_mul, lowerM_mul, lowerM_mul] at h
  rw [phaseMatrix_eq_lowerM]
  convert h using 2
  have e : transposeMatrix κ + (transposeMatrix κ + single (i, j) (i, i) 1 +
      single (i, i) (i, j) 1 + single (i, j) (i, j) 1) + transposeMatrix κ +
      (transposeMatrix κ + single (i, i) (i, j) 1 + single (i, j) (i, i) 1 + 0) =
      single (i, j) (i, j) 1 + (transposeMatrix κ + transposeMatrix κ) +
        (transposeMatrix κ + transposeMatrix κ) + (single (i, j) (i, i) 1 +
          single (i, j) (i, i) 1) + (single (i, i) (i, j) 1 + single (i, i) (i, j) 1) := by
    abel
  rw [e]
  simp only [matrix_add_self, add_zero]

set_option linter.flexible false in
/-- `(1 + E_{bq}) (1 + E_{qb}) E_{bb} (1 + E_{bq}) (1 + E_{qb}) = E_{qq}` for `b ≠ q`: two `CNOT`
conjugations move a phase gate from `b` to `q`. -/
theorem move_single {b q : κ × κ} (hbq : b ≠ q) :
    (1 + single b q (1 : F2)) * ((1 + single q b 1) * single b b 1 * (1 + single b q 1)) *
      (1 + single q b 1) = single q q 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
    single_mul_single_one_of_ne hbq, single_mul_single_one_of_ne hbq.symm, zero_add, add_zero]
  ext u v
  simp only [Matrix.add_apply, single_apply]
  by_cases hu : b = u <;> by_cases hv : b = v <;> by_cases hu' : q = u <;> by_cases hv' : q = v <;>
    simp only [hu, hv, hu', hv', and_self, and_true, true_and, and_false, false_and,
      ↓reduceIte] <;>
    first | decide | (subst_vars; simp_all; done) | (subst_vars; simp_all; decide)

/-- **Every single-qubit phase gate is generated.** -/
theorem inG_phase (q : κ × κ) : InG κ (Symp.phaseMatrix q) := by
  by_cases hk : ∃ i j : κ, i ≠ j
  · obtain ⟨i, j, hij⟩ := hk
    by_cases hq : q = (i, j)
    · rw [hq]; exact inG_phase_of_ne hij
    have h := inG_lowerM_conj (Ne.symm hq) (inG_lowerM_conj hq (inG_phase_of_ne hij))
    rw [move_single (Ne.symm hq)] at h
    exact h
  · push Not at hk
    have hP : transposeMatrix κ = single q q 1 := by
      ext u v
      have h1 : q = u := Prod.ext (hk _ _) (hk _ _)
      have h2 : q = v := Prod.ext (hk _ _) (hk _ _)
      have h3 : u = v.swap := Prod.ext (hk _ _) (hk _ _)
      simp only [transposeMatrix_apply, single_apply, eq_true h3, eq_true h1, eq_true h2,
        and_self, ↓reduceIte]
    rw [phaseMatrix_eq_lowerM, ← hP]
    exact inG_czS

/-- **Every upper unipotent matrix of a matrix unit is generated**: conjugation of a phase gate
by H-SWAP. -/
theorem inG_upper (q : κ × κ) : InG κ (upperM κ (single q q 1)) := by
  have h := (inG_hSwap.mul (inG_phase q.swap)).mul (inG_hSwap (κ := κ))
  rw [phaseMatrix_eq_lowerM, hSwapMatrix_mul_lowerM_mul, transposeMatrix_mul_single,
    single_mul_transposeMatrix, Prod.swap_swap] at h
  exact h

/-- **Every single-qubit Hadamard gate is generated**: `H_q = U_q S_q U_q` with `U_q` the upper
unipotent matrix of `E_{qq}`. -/
theorem inG_hadamard (q : κ × κ) : InG κ (Symp.hadamardMatrix q) := by
  have h := ((inG_upper q).mul (inG_phase q)).mul (inG_upper q)
  convert h using 1
  rw [phaseMatrix_eq_lowerM, upperM, lowerM, fromBlocks_multiply, fromBlocks_multiply,
    Symp.hadamardMatrix]
  simp only [mul_one, single_mul_single_same, mul_zero, add_zero, one_mul, zero_add,
    sub_eq_add_neg, matrix_neg_eq]
  rw [add_mul, one_mul, single_mul_single_same, mul_one, add_assoc, matrix_add_self, add_zero,
    add_comm (single q q 1) 1]

variable (κ) in
/-- **The fold gadgets and in-block `CNOT`s generate the logical Clifford group**
(arXiv:2407.18490, Thm. `theorem:parallel_Clifford_gates`, first claim, on a symmetric
hypergraph product code; `docs/paper-gaps/xu24_hgp_clifford_generation.tex`): the logical H-SWAP,
the logical CZ-S and the in-block logical `CNOT`s generate the binary symplectic group of the
logical qubits `κ × κ`. -/
theorem closure_gadgetSet : Subgroup.closure (gadgetSet κ) = ⊤ := by
  rw [eq_top_iff, ← Symp.closure_gateSet (κ × κ), Subgroup.closure_le]
  rintro _ ⟨φ, hφ, rfl⟩
  rcases hφ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩
  · obtain ⟨hmem, hm⟩ := inG_hadamard j
    have e : PauliAut.toSymplectic (PauliAut.hadamard j) = ⟨_, hmem⟩ :=
      Subtype.ext (PauliAut.symplecticMatrix_hadamard j)
    rw [SetLike.mem_coe, e]
    exact hm
  · obtain ⟨hmem, hm⟩ := inG_phase j
    have e : PauliAut.toSymplectic (PauliAut.phaseGate j) = ⟨_, hmem⟩ :=
      Subtype.ext (PauliAut.symplecticMatrix_phaseGate j)
    rw [SetLike.mem_coe, e]
    exact hm
  · obtain ⟨hmem, hm⟩ := inG_cnot h
    have e : PauliAut.toSymplectic (PauliAut.cnot c t h) = ⟨_, hmem⟩ :=
      Subtype.ext (PauliAut.symplecticMatrix_cnot c t h)
    rw [SetLike.mem_coe, e]
    exact hm

/-- The gadgets are involutions, so the gadget set is closed under inverses. -/
theorem inv_mem_gadgetSet {g : symplecticGroup (κ × κ) F2} (hg : g ∈ gadgetSet κ) :
    g⁻¹ ∈ gadgetSet κ := by
  have key : g * g = 1 := by
    rcases hg with (rfl | rfl) | ⟨c, t, h, rfl⟩
    · exact Subtype.ext hSwapMatrix_mul_self
    · exact Subtype.ext czSMatrix_mul_self
    · exact Subtype.ext (cnotMatrix_mul_self h)
  rwa [inv_eq_of_mul_eq_one_right key]

open scoped Pointwise in
/-- **Every logical Clifford operation, up to a logical Pauli operator, is a finite sequence of
gadgets** (arXiv:2407.18490, Thm. `theorem:parallel_Clifford_gates`, first claim, symmetric
codes): every binary symplectic matrix on the logical qubits `κ × κ` is the product of a list of
H-SWAPs, CZ-Ss and in-block logical `CNOT`s. -/
theorem exists_list_prod_eq (M : symplecticGroup (κ × κ) F2) :
    ∃ l : List (symplecticGroup (κ × κ) F2), (∀ g ∈ l, g ∈ gadgetSet κ) ∧ l.prod = M := by
  have hM : M ∈ (Subgroup.closure (gadgetSet κ)).toSubmonoid := by
    rw [closure_gadgetSet]; trivial
  rw [Subgroup.closure_toSubmonoid] at hM
  have hS : gadgetSet κ ∪ (gadgetSet κ)⁻¹ = gadgetSet κ :=
    Set.union_eq_left.2 fun g hg => by
      simpa using inv_mem_gadgetSet (Set.mem_inv.1 hg)
  rw [hS] at hM
  exact Submonoid.exists_list_of_mem_closure hM

end HGPFold
