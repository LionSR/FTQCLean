/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRegister

/-!
# The rough (`X̄ X̄`) merge with its split as a witnessed `Step` on the surface-code register

`FTQCLean.FT.SurfaceSplitStep` gives the smooth (`Z̄ Z̄`) merge with its split as a fully
witnessed `SurfaceComputation.Step` (`mergeSplitStep`), and `FTQCLean.FT.SurfaceRegister`
composes it on a register of many patches. `FTQCLean.FT.SurfaceRoughWitness` treats the rough
merge as the Hadamard conjugate of the smooth one, but on the *dual* patches (the transversal
Hadamard image of the code), so it is not a gadget of the register, whose patches are all in
`surfaceCode m`. This file closes that gap.

## Main results

* `SurfaceComputation.Step.conj`: conjugating every Kraus operator and the ideal operation of a
  `Step` by an involution that preserves the code space gives a `Step` with the same failure
  event and prerequisite.
* `SurfaceDual.wordPerm`, `hadamardAll_mul_wordPerm`, `wordPerm_conj_ofX`, `wordPerm_conj_ofZ`:
  permutations of qubits, which commute with the transversal Hadamard and relabel `X` and `Z`
  strings.
* `SurfaceDual.tr`, `hgpHZ_tr`, `hgpHX_tr`, `tr_mem_C_X`, `tr_mem_C_Z`: the **transpose** of the
  hypergraph-product surface code `surfaceCode m` (exchanging the two factors of each qubit
  coordinate) maps every `Z` check to an `X` check and back.
* `SurfaceDual.dual`, `dual_mul_self`, `dual_conj`, `dual_mem_codeSpace`: hence the operator
  `U = H^{⊗ n} P_tr` on two patches (transversal Hadamard after the transpose) is an involution
  that maps the code space of two `surfaceCode m` patches to itself; `dual_conj_ofZ`: it maps
  `Z^v` to `X^{v ∘ tr}`. On one patch it is the logical Hadamard (`dualMask_eq`: the two
  `Z̄` strings of the merge go to `X̄` strings, the bottom row of the left patch and the top
  row `surfaceXLog m` of the right one).
* **`SurfaceComputation.roughMergeSplitStep`**: the conjugate of `mergeSplitStep` by `U`. Its
  Kraus operators are those of the noisy merge along the **rough** boundaries of the same two
  patches: the transpose carries the smooth seam geometry to the rough one and the Hadamard
  exchanges every `X` operation and fault with a `Z` one (bridges in `|0⟩`, vertex seam checks,
  `Z` data faults on the bridges, a `Z` bridge readout and an `X` frame at the split, and the
  two spacetime frame decoders with their roles exchanged). `roughMergeSplitStep_ideal`: its
  ideal operation is the projector onto the decoded eigenvalue of `X̄_L X̄_R`.
* `witnessed_roughMergeSplitStep`, `witnessed_roughMergeSplitStep_uniform`: it is witnessed with
  the same weights as the smooth merge.
* `SurfaceComputation.SurgeryOpXX`, **`surgery_threshold_xx`**: the many-patch threshold theorem
  of `surgery_threshold` for programs of smooth merges, rough merges (each with its split) and
  memory steps, with `X` and `Z` faults and every witness proved.

## Model and restrictions

The noise model of the rough merge is the image of that of the smooth merge under `U`: data
`Z` and `X` faults and flips of the reports of both check types, i.e. again phenomenological
noise with both error types. The transversal Hadamard and the transpose only define the gadget
(no physical Hadamard is applied): the conjugated operators are the operations of the rough
merge themselves. Single-qubit gates and magic-state injection are still not `SurgeryOp`s.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging": the rough merge measures `X̄ X̄`), §17.3.4 ("Hadamard and Lattice
Surgery"), §17.3.5.
-/

open Finset Matrix

namespace SurfaceComputation.Step

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **A gadget conjugated by an involution of the code space.** -/
def conj (U : Matrix V V ℂ) (hS : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) : Step Ω V S where
  op ω := U * g.op ω * U
  ideal ω := U * g.ideal ω * U
  fails := g.fails
  needs := g.needs
  law ω hf hn := by
    obtain ⟨κ, h⟩ := g.law ω hf hn
    refine ⟨κ, fun ψ hψ => ?_⟩
    simp only [← Matrix.mulVec_mulVec]
    rw [h _ (hS ψ hψ), Matrix.mulVec_smul]
  maps ω ψ hψ := by
    simp only [← Matrix.mulVec_mulVec]
    exact hS _ (g.maps ω _ (hS ψ hψ))

@[simp] theorem conj_fails (U : Matrix V V ℂ) (hS : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.conj U hS).fails = g.fails := rfl

@[simp] theorem conj_ideal (U : Matrix V V ℂ) (hS : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S)
    (ω : Ω) : (g.conj U hS).ideal ω = U * g.ideal ω * U := rfl

@[simp] theorem conj_op (U : Matrix V V ℂ) (hS : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S)
    (ω : Ω) : (g.conj U hS).op ω = U * g.op ω * U := rfl

end SurfaceComputation.Step

namespace SurfaceDual

open HierarchyTeleportation CodeDeformation

section Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The relabelling of the qubits by `σ`: `(P_σ ψ)(x) = ψ(x ∘ σ)`. -/
def wordPerm (σ : ι → ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

theorem wordPerm_mulVec (σ : ι → ι) (ψ : (ι → F2) → ℂ) :
    wordPerm σ *ᵥ ψ = fun x => ψ (x ∘ σ) := by
  funext x
  simp [wordPerm, mulVec, dotProduct]

private theorem toMatrix_ofX_mulVec (v : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ = fun x => ψ (x + v) := by
  funext x
  simp only [mulVec, dotProduct, toMatrix_ofX_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x + v)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (by rw [h, add_assoc, F2.vec_add_self, add_zero]))]
  · simp

private theorem toMatrix_ofZ_mulVec (v : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ v) *ᵥ ψ = fun x => sgn (v ⬝ᵥ x) * ψ x := by
  funext x
  simp only [mulVec, dotProduct, toMatrix_ofZ_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy)]
  · simp

variable {σ : ι → ι}

omit [DecidableEq ι] in
theorem dotProduct_comp (hσ : Function.Involutive σ) (u v : ι → F2) :
    (u ∘ σ) ⬝ᵥ v = u ⬝ᵥ (v ∘ σ) := by
  simp only [dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv (hσ.toPerm σ) _ _ fun i => by simp [hσ i]

omit [DecidableEq ι] in
theorem dotProduct_comp_comp (hσ : Function.Involutive σ) (u v : ι → F2) :
    (u ∘ σ) ⬝ᵥ (v ∘ σ) = u ⬝ᵥ v := by
  rw [dotProduct_comp hσ, Function.comp_assoc, hσ.comp_self, Function.comp_id]

theorem wordPerm_mul_self (hσ : Function.Involutive σ) : wordPerm σ * wordPerm σ = 1 := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, wordPerm_mulVec, wordPerm_mulVec, one_mulVec]
  funext x
  simp only [Function.comp_assoc, hσ.comp_self, Function.comp_id]

theorem hadamardAll_mul_wordPerm (hσ : Function.Involutive σ) :
    hadamardAll * wordPerm σ = wordPerm σ * (hadamardAll : Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, wordPerm_mulVec, wordPerm_mulVec]
  funext x
  have hinv : Function.Involutive fun y : ι → F2 => y ∘ σ := fun y => by
    simp only [Function.comp_assoc, hσ.comp_self, Function.comp_id]
  simp only [mulVec, dotProduct]
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun y => ?_
  simp only [Function.Involutive.coe_toPerm, hadamardAll_apply]
  rw [← dotProduct_comp_comp hσ x y]

theorem wordPerm_conj_ofX (hσ : Function.Involutive σ) (v : ι → F2) :
    wordPerm σ * Pauli.toMatrix (Pauli.ofX v) * wordPerm σ =
      Pauli.toMatrix (Pauli.ofX (v ∘ σ)) := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, wordPerm_mulVec, toMatrix_ofX_mulVec, wordPerm_mulVec,
    toMatrix_ofX_mulVec]
  funext x
  change ψ ((x ∘ σ + v) ∘ σ) = ψ (x + v ∘ σ)
  congr 1
  funext i
  simp [hσ i]

theorem wordPerm_conj_ofZ (hσ : Function.Involutive σ) (v : ι → F2) :
    wordPerm σ * Pauli.toMatrix (Pauli.ofZ v) * wordPerm σ =
      Pauli.toMatrix (Pauli.ofZ (v ∘ σ)) := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, wordPerm_mulVec, toMatrix_ofZ_mulVec, wordPerm_mulVec,
    toMatrix_ofZ_mulVec]
  funext x
  simp only [Function.comp_assoc, hσ.comp_self, Function.comp_id]
  rw [dotProduct_comp hσ]

/-- A Pauli operator without phase is `X^x Z^z`. -/
theorem toMatrix_eq_ofX_mul_ofZ (P : Pauli ι) (hP : P.phase = 0) :
    Pauli.toMatrix P = Pauli.toMatrix (Pauli.ofX P.x) * Pauli.toMatrix (Pauli.ofZ P.z) := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, toMatrix_ofZ_mulVec, toMatrix_ofX_mulVec]
  funext t
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, hP, ZMod.val_zero, pow_zero, one_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single (t + P.x)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
    simp [sgn]
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (by rw [h, add_assoc, F2.vec_add_self, add_zero]))]
  · simp

/-- `Z^a X^b = X^b Z^a` when `a ⬝ b = 0`. -/
theorem ofZ_mul_ofX_comm {a b : ι → F2} (h : a ⬝ᵥ b = 0) :
    Pauli.toMatrix (Pauli.ofZ a) * Pauli.toMatrix (Pauli.ofX b) =
      Pauli.toMatrix (Pauli.ofX b) * Pauli.toMatrix (Pauli.ofZ a) := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, toMatrix_ofZ_mulVec, toMatrix_ofX_mulVec,
    toMatrix_ofZ_mulVec, toMatrix_ofX_mulVec]
  funext x
  simp only
  rw [dotProduct_add, h, add_zero]

/-- **Transversal Hadamard after a relabelling.** -/
noncomputable def hperm (σ : ι → ι) : Matrix (ι → F2) (ι → F2) ℂ := hadamardAll * wordPerm σ

theorem hperm_mul_self (hσ : Function.Involutive σ) : hperm σ * hperm σ = 1 := by
  simp only [hperm]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordPerm σ), ← hadamardAll_mul_wordPerm hσ,
    Matrix.mul_assoc, wordPerm_mul_self hσ, Matrix.mul_one, hadamardAll_mul_self]

/-- `U M U = H (P M P) H`. -/
theorem hperm_conj (hσ : Function.Involutive σ) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    hperm σ * M * hperm σ = hadamardAll * (wordPerm σ * M * wordPerm σ) * hadamardAll := by
  simp only [hperm, Matrix.mul_assoc]
  rw [hadamardAll_mul_wordPerm hσ]

theorem hperm_conj_ofZ (hσ : Function.Involutive σ) (v : ι → F2) :
    hperm σ * Pauli.toMatrix (Pauli.ofZ v) * hperm σ = Pauli.toMatrix (Pauli.ofX (v ∘ σ)) := by
  rw [hperm_conj hσ, wordPerm_conj_ofZ hσ, hadamardAll_mul_ofZ, Matrix.mul_assoc,
    hadamardAll_mul_self, Matrix.mul_one]

/-- **`U X^x Z^z U = X^{z ∘ σ} Z^{x ∘ σ}`** for `x ⬝ z = 0`. -/
theorem hperm_conj_xz (hσ : Function.Involutive σ) {x z : ι → F2} (h : x ⬝ᵥ z = 0) :
    hperm σ * (Pauli.toMatrix (Pauli.ofX x) * Pauli.toMatrix (Pauli.ofZ z)) * hperm σ =
      Pauli.toMatrix (Pauli.ofX (z ∘ σ)) * Pauli.toMatrix (Pauli.ofZ (x ∘ σ)) := by
  have hPP : wordPerm σ * (Pauli.toMatrix (Pauli.ofX x) * Pauli.toMatrix (Pauli.ofZ z)) *
      wordPerm σ = Pauli.toMatrix (Pauli.ofX (x ∘ σ)) * Pauli.toMatrix (Pauli.ofZ (z ∘ σ)) := by
    rw [← wordPerm_conj_ofX hσ, ← wordPerm_conj_ofZ hσ]
    have e := wordPerm_mul_self hσ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (wordPerm σ) (wordPerm σ), e, Matrix.one_mul]
  rw [hperm_conj hσ, hPP, ← Matrix.mul_assoc hadamardAll, hadamardAll_mul_ofX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hadamardAll (Pauli.toMatrix (Pauli.ofZ (z ∘ σ))) hadamardAll,
    hadamardAll_mul_ofZ, Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]
  exact ofZ_mul_ofX_comm (by rw [dotProduct_comp_comp hσ, h])

end Perm

/-! ### The transpose symmetry of the hypergraph-product surface code -/

section Transpose

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]

/-- The transpose of the qubits of a square hypergraph product: `(a, b) ↦ (b, a)` on both
sectors. -/
def trq : (n × n) ⊕ (r × r) → (n × n) ⊕ (r × r) := Sum.map Prod.swap Prod.swap

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
theorem trq_involutive : Function.Involutive (trq (r := r) (n := n)) := by
  intro q
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

omit [Fintype r] [Fintype n] in
/-- **The transpose maps `Z` checks to `X` checks.** -/
theorem hgpHZ_trq (H : Matrix r n F2) (k : n × r) (q : (n × n) ⊕ (r × r)) :
    hgpHZ H H k (trq q) = hgpHX H H (k.2, k.1) q := by
  obtain ⟨j, i⟩ := k
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [trq, Sum.map_inl, Prod.swap_prod_mk, hgpHZ_apply_inl, hgpHX_apply_inl]
  · simp only [trq, Sum.map_inr, Prod.swap_prod_mk, hgpHZ_apply_inr, hgpHX_apply_inr]

omit [Fintype r] [Fintype n] in
theorem hgpHX_trq (H : Matrix r n F2) (k : r × n) (q : (n × n) ⊕ (r × r)) :
    hgpHX H H k (trq q) = hgpHZ H H (k.2, k.1) q := by
  have h := hgpHZ_trq H (k.2, k.1) (trq q)
  rw [trq_involutive] at h
  exact h.symm

/-- The transpose maps the `Z`-stabilizer space to the `X`-stabilizer space. -/
theorem trq_mem_C_X (H : Matrix r n F2) {v : (n × n) ⊕ (r × r) → F2}
    (hv : v ∈ (CSSCode.hgp H H).C_X) : v ∘ trq ∈ (CSSCode.hgp H H).C_Z := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator] at hv
  rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  obtain ⟨c, rfl⟩ := hv
  refine ⟨fun k => c (k.2, k.1), ?_⟩
  funext q
  simp only [vecMul, dotProduct, Function.comp_apply, hgpHX_trq]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun k => rfl

theorem trq_mem_C_Z (H : Matrix r n F2) {v : (n × n) ⊕ (r × r) → F2}
    (hv : v ∈ (CSSCode.hgp H H).C_Z) : v ∘ trq ∈ (CSSCode.hgp H H).C_X := by
  rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator] at hv
  rw [CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  obtain ⟨c, rfl⟩ := hv
  refine ⟨fun k => c (k.2, k.1), ?_⟩
  funext q
  simp only [vecMul, dotProduct, Function.comp_apply, hgpHZ_trq]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun k => rfl

/-- The image of a stabilizer element under the transposed Hadamard: `X^x Z^z ↦ X^{z ∘ tr}
Z^{x ∘ tr}`. -/
def swapPauli (g : Pauli ((n × n) ⊕ (r × r))) : Pauli ((n × n) ⊕ (r × r)) :=
  { x := g.z ∘ trq, z := g.x ∘ trq, phase := 0 }

theorem swapPauli_mem (H : Matrix r n F2) {g : Pauli ((n × n) ⊕ (r × r))}
    (hg : g ∈ (CSSCode.hgp H H).toStabCode) : swapPauli g ∈ (CSSCode.hgp H H).toStabCode := by
  rw [CSSCode.mem_toStabCode] at hg ⊢
  exact ⟨trq_mem_C_Z H hg.2.1, trq_mem_C_X H hg.1, rfl⟩

end Transpose

/-! ### The dual operator on two surface-code patches -/

open LatticeSurgery LatticeSurgery.Seam

variable {m : ℕ}

/-- The transpose of both patches. -/
def trP (m : ℕ) : Patches m → Patches m := Sum.map trq trq

theorem trP_involutive (m : ℕ) : Function.Involutive (trP m) := by
  intro q
  rcases q with q | q <;> simp [trP, trq_involutive q]

/-- **The dual operator** `U = H^{⊗ n} P_tr` on two patches. -/
noncomputable def dual (m : ℕ) : Matrix (Early.Word m) (Early.Word m) ℂ := hperm (trP m)

theorem dual_mul_self (m : ℕ) : dual m * dual m = 1 := hperm_mul_self (trP_involutive m)

private theorem dot_elim {α β : Type*} [Fintype α] [Fintype β] (a c : α → F2) (b d : β → F2) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- **`U` conjugates every stabilizer of the two patches to a stabilizer.** -/
theorem dual_conj {P : Pauli (Patches m)} (hP : P ∈ incoming m) :
    ∃ P' ∈ incoming m, dual m * Pauli.toMatrix P * dual m = Pauli.toMatrix P' := by
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := StabCode.mem_sumBlock.1 hP
  refine ⟨GenPauli.tensor (swapPauli g₁, swapPauli g₂),
    StabCode.tensor_mem_sumBlock (swapPauli_mem _ h₁) (swapPauli_mem _ h₂), ?_⟩
  have h1 := CSSCode.mem_toStabCode.1 h₁
  have h2 := CSSCode.mem_toStabCode.1 h₂
  have hph : (GenPauli.tensor (g₁, g₂)).phase = 0 := by
    change g₁.phase + g₂.phase = 0
    rw [h1.2.2, h2.2.2, add_zero]
  have hph' : (GenPauli.tensor (swapPauli g₁, swapPauli g₂)).phase = 0 := by
    change (0 : ZMod 4) + 0 = 0
    rw [add_zero]
  have hdot : (GenPauli.tensor (g₁, g₂)).x ⬝ᵥ (GenPauli.tensor (g₁, g₂)).z = 0 := by
    rw [GenPauli.tensor_x, GenPauli.tensor_z, dot_elim, dotProduct_comm g₁.x,
      dotProduct_comm g₂.x, (surfaceCode m).dotProduct_eq_zero' h1.1 h1.2.1,
      (surfaceCode m).dotProduct_eq_zero' h2.1 h2.2.1, add_zero]
  rw [toMatrix_eq_ofX_mul_ofZ _ hph, toMatrix_eq_ofX_mul_ofZ _ hph', dual,
    hperm_conj_xz (trP_involutive m) hdot]
  congr 3 <;> funext q <;> rcases q with q | q <;> rfl

/-- **`U` maps the code space of the two patches to itself.** -/
theorem dual_mem_codeSpace {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    dual m *ᵥ ψ ∈ (incoming m).codeSpace := by
  rw [StabCode.mem_codeSpace] at hψ ⊢
  intro P hP
  obtain ⟨P', hP', e⟩ := dual_conj hP
  have key : Pauli.toMatrix P * dual m = dual m * Pauli.toMatrix P' := by
    rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dual_mul_self, Matrix.one_mul]
  rw [mulVec_mulVec, key, ← mulVec_mulVec, hψ P' hP']

/-- The `X̄` strings to which `U` maps the `Z̄` strings of the merge. -/
def dualMask (m : ℕ) : Patches m → F2 := mask m ∘ trP m

/-- `dualMask` is `X` on the bottom row of the left patch and on the top row of the right patch
(`surfaceXLog m`): an `X̄ X̄` operator of the two patches. -/
theorem dualMask_eq (m : ℕ) :
    dualMask m = Sum.elim
      (Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.1 = Fin.last m then 1 else 0) 0)
      (surfaceXLog m) := by
  funext q
  rcases q with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩) <;> rfl

theorem dual_conj_ofZ (v : Patches m → F2) :
    dual m * Pauli.toMatrix (Pauli.ofZ v) * dual m = Pauli.toMatrix (Pauli.ofX (v ∘ trP m)) :=
  hperm_conj_ofZ (trP_involutive m) v

/-- **`U` maps the `Z̄ Z̄` parity projector to the `X̄ X̄` parity projector.** -/
theorem dual_parityProj (b : F2) :
    dual m * Split.parityProj m b * dual m = Pauli.measProj (Pauli.ofX (dualMask m)) b := by
  simp only [Split.parityProj, logical_ZZ, Pauli.measProj, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, dual_mul_self]
  rw [Time.toMatrix_signed, Time.toMatrix_signed, Matrix.mul_smul, Matrix.smul_mul,
    dual_conj_ofZ]
  rfl

end SurfaceDual

/-! ### The rough merge-and-split as a `Step` -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ} {Ω : Type*}

/-- **The fault-tolerant `X̄ X̄` (rough) merge-and-split with `X` and `Z` faults**, as a `Step`
on the code space of two `surfaceCode m` patches: the conjugate of `mergeSplitStep` by the
dual operator `U` (transversal Hadamard after the transpose of each patch). Its Kraus operators
are the operations of the noisy merge along the rough boundaries with every `X` operation and
fault exchanged with a `Z` one; it fails exactly when the smooth step on the dual fault history
fails. -/
noncomputable def roughMergeSplitStep (alg : Selection) (dec : Decoder (outProblem m T))
    (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Step Ω (Early.Word m) (incoming m).codeSpace :=
  (mergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).conj (SurfaceDual.dual m)
    fun _ hψ => SurfaceDual.dual_mem_codeSpace hψ

/-- **The ideal operation of the rough merge is the `X̄ X̄` parity projector** for the decoded
outcome. -/
theorem roughMergeSplitStep_ideal (alg : Selection) (dec : Decoder (outProblem m T))
    (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω) :
    (roughMergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).ideal ω =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) (alg.label (o ω)) :=
  SurfaceDual.dual_parityProj _

theorem roughMergeSplitStep_fails (alg : Selection) (dec : Decoder (outProblem m T))
    (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    (roughMergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).fails =
      (mergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).fails := rfl

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **The rough merge-and-split is witnessed** with the weights of the smooth one. -/
theorem witnessed_roughMergeSplitStep (alg : Selection)
    (dec : Decoder (outProblem m T)) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (splitProblem m T)) (hdecZ : decZ.IsClusterHalving)
    (emb : Slot m T ↪ Loc) (embZ : SplitSlot m T ↪ Loc) [DecidableEq Loc]
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (SplitSlot m T)) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Tape m T) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (roughMergeSplitStep alg dec decZ hdecZ.1 loc zloc o xo t w wx).fails
      (clusterBound (Fintype.card (Slot m T)) 10 (LatticeSurgery.Seam.Time.distance m T) p +
        clusterBound (Fintype.card (Slot m T)) 10 (m + 1) p +
        clusterBound (Fintype.card (SplitSlot m T)) 10 (m + 1) p) :=
  witnessed_mergeSplitStep alg dec hdec decZ hdecZ emb embZ hp hr loc hloc zloc hzloc o xo t w wx

theorem witnessed_roughMergeSplitStep_uniform (alg : Selection) {d : ℕ} (hd : 1 ≤ d)
    (dec : Decoder (outProblem (d - 1) (d - 1))) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (splitProblem (d - 1) (d - 1))) (hdecZ : decZ.IsClusterHalving)
    (emb : Slot (d - 1) (d - 1) ↪ Loc) (embZ : SplitSlot (d - 1) (d - 1) ↪ Loc) [DecidableEq Loc]
    {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 36 ≤ c) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (SplitSlot (d - 1) (d - 1))) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Tape (d - 1) (d - 1)) (xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2)
    (t : Ω → Fin (d - 1) → F2) (w : Ω → Early.OldWord (d - 1))
    (wx : Ω → SurfaceMergeXCheck (d - 1) → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (roughMergeSplitStep alg dec decZ hdecZ.1 loc zloc o xo t w wx).fails
      (uniformBound c Δ p d) :=
  witnessed_mergeSplitStep_uniform alg hd dec hdec decZ hdecZ emb embZ hΔ hc hp hr loc hloc zloc
    hzloc o xo t w wx

/-! ### Programs of smooth and rough merges and memory on a many-patch register -/

/-- A lattice-surgery operation of the register: a smooth (`Z̄ Z̄`) merge-and-split, a rough
(`X̄ X̄`) merge-and-split, or a memory step. -/
abbrev SurgeryOpXX (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) :=
  MergeOp Ω Loc n d path ⊕ MergeOp Ω Loc n d path ⊕ MemOp Ω Loc n d path

variable {n d : ℕ}

open scoped Classical in
/-- The gadget of a surgery operation (minimum-weight decoders). -/
noncomputable def SurgeryOpXX.toPairStep :
    SurgeryOpXX Ω Loc n d path → PairStep Ω n (d - 1)
  | .inl g => SurgeryOp.toPairStep (.inl g)
  | .inr (.inl g) => ⟨g.i, g.j, g.ne, roughMergeSplitStep g.alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _) g.loc g.zloc
      g.o g.xo g.t g.w g.wx⟩
  | .inr (.inr g) => SurgeryOp.toPairStep (.inr g)

open scoped Classical in
/-- The locations of a surgery operation. -/
noncomputable def SurgeryOpXX.region : SurgeryOpXX Ω Loc n d path → Finset Loc
  | .inl g => SurgeryOp.region (.inl g)
  | .inr (.inl g) => univ.map g.emb ∪ univ.map g.embZ
  | .inr (.inr g) => SurgeryOp.region (.inr g)

open scoped Classical in
/-- **Every surgery operation, smooth or rough, at distance `d` is witnessed with the uniform
bound** (`Δ ≥ 10`, `c ≥ 36`). -/
theorem SurgeryOpXX.witnessed (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 36 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (g : SurgeryOpXX Ω Loc n d path) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails (uniformBound c Δ p d) := by
  rcases g with g | g | g
  · exact SurgeryOp.witnessed hd hΔ hc hp hr (.inl g)
  · exact witnessed_roughMergeSplitStep_uniform g.alg hd _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving g.emb g.embZ hΔ hc hp hr
      g.loc g.hloc g.zloc g.hzloc g.o g.xo g.t g.w g.wx
  · exact SurgeryOp.witnessed hd hΔ hc hp hr (.inr g)

open scoped Classical in
/-- **§17.3.5 for programs of smooth and rough lattice surgery on a many-patch register.**
Under the hypotheses of `surgery_threshold`, for every `N` and `ε` there is a distance
`d = O(log (N / ε))` such that every program of at most `cG N` smooth (`Z̄ Z̄`) and rough
(`X̄ X̄`) merges-with-split and memory steps at distance `d`, on any pairs of an `n`-patch
register, with `X` and `Z` faults decoded by minimum-weight spacetime decoders, fails to
implement the composite ideal operation (a product of `Z̄ Z̄` and `X̄ X̄` parity projectors for
the decoded outcomes) with probability at most `ε`. Every gadget witness is proved. -/
theorem surgery_threshold_xx {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG p : ℝ} (hc : 36 ≤ c) (hcG : 0 ≤ cG)
    (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n : ℕ) (prog : List (SurgeryOpXX Ω Loc n d path)),
          (prog.length : ℝ) ≤ cG * N →
          ∑ ω with RunWrong ((prog.map SurgeryOpXX.toPairStep).map PairStep.lift) ω,
            μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := register_threshold (Δ := Δ) (c := c) (cR := 0) (ε₀ := 1 / 1000) (by omega)
    (by linarith) hcG le_rfl hp hr (by norm_num) (by norm_num)
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, -, hall⟩ := h N ε hN hε hε1
  refine ⟨d, hd, hda, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n prog hG
  refine hall path μ hμ noise n (d - 1) (prog.map SurgeryOpXX.toPairStep)
    (fun k => (prog.get (Fin.cast (List.length_map _) k)).region) 0 Fin.elim0 Fin.elim0
    (fun g hg ω _ => ?_) (by simpa using hG) (Nat.zero_le _)
    (fun k => ?_) (fun j => Fin.elim0 j)
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    rcases g' with g' | g' | g' <;> trivial
  · have := SurgeryOpXX.witnessed hd hΔ hc hp.le hr (prog.get (Fin.cast (List.length_map _) k))
    simpa using this

end SurfaceComputation
