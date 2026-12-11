/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ResetFirst

/-!
# A circuit that resets every qubit first does not depend on its input

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (the
computation starts with preparations) and Definitions 10.2, 10.3 (faults with a persistent
environment).

For a circuit of the memory model that resets every qubit before using it, the noisy circuit run
on any pure input of the register is no stronger than the noisy circuit run on its own input:
every realization on the other input has the outcome distribution of a realization with the same
fault path on the original input, whose environment carries a copy of the other input and hands
it to the first location of every qubit. Adversarial noise transfers with the same rates.

## Main statements

* `QSpec.withInput`: the circuit on another input.
* `QSpec.exists_real_withInput`: realizations.
* `QSpec.exists_advNoise_withInput`: adversarial noise.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The circuit on another input**: the same locations and readout, started on the pure state
`ψ` of the register. -/
def QSpec.withInput (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    QSpec Q n Out :=
  { A with input := ψ, input_norm := hψ }

@[simp] theorem QSpec.withInput_kind (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : (A.withInput ψ hψ).kind = A.kind := rfl

@[simp] theorem QSpec.withInput_blk (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : (A.withInput ψ hψ).blk = A.blk := rfl

section Copy

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- The configuration equal to `a` on `V` and to `b` elsewhere. -/
def mixOn (V : Finset Q) (a b : Q → F2) : Q → F2 :=
  fun v => if v ∈ V then a v else b v

/-- Mixing on every qubit takes the first configuration. -/
@[simp] theorem mixOn_univ (a b : Q → F2) : mixOn univ a b = a :=
  funext fun _ => ite_eq_left (mem_univ _)

omit [Fintype Q] in
/-- Mixing on no qubit takes the second configuration. -/
@[simp] theorem mixOn_empty (a b : Q → F2) : mixOn ∅ a b = b :=
  funext fun _ => ite_eq_right (notMem_empty _)

/-- **The exchange of the register and the copy register on the qubits of `V`**, the
environment untouched. -/
def swapOn (V : Finset Q) (p : ((Q → F2) × (Q → Eb)) × (Q → F2)) :
    ((Q → F2) × (Q → Eb)) × (Q → F2) :=
  ((mixOn V p.2 p.1.1, p.1.2), mixOn V p.1.1 p.2)

omit [Fintype Q] [Fintype Eb] [DecidableEq Eb] in
/-- The exchange on `V` is its own inverse. -/
theorem swapOn_involutive (V : Finset Q) : Function.Involutive (swapOn (Eb := Eb) V) := by
  rintro ⟨⟨x, e⟩, c⟩
  refine Prod.ext (Prod.ext (funext fun v => ?_) rfl) (funext fun v => ?_) <;>
    simp only [swapOn, mixOn] <;> split_ifs <;> rfl

/-- The exchange of the register and the copy register on `V`, as a permutation. -/
def swapEquiv (V : Finset Q) : Equiv.Perm (((Q → F2) × (Q → Eb)) × (Q → F2)) :=
  (swapOn_involutive V).toPerm _

omit [Fintype Q] [Fintype Eb] [DecidableEq Eb] in
/-- Exchanges on disjoint sets of qubits compose to the exchange on their union. -/
theorem swapOn_comp {V V' : Finset Q} (h : Disjoint V V') :
    swapOn (Eb := Eb) V ∘ swapOn V' = swapOn (V ∪ V') := by
  funext ⟨⟨x, e⟩, c⟩
  refine Prod.ext (Prod.ext (funext fun v => ?_) rfl) (funext fun v => ?_) <;>
    simp only [Function.comp_apply, swapOn, mixOn, mem_union] <;>
    by_cases hv : v ∈ V <;> by_cases hv' : v ∈ V' <;>
    first | exact absurd hv' (disjoint_left.1 h hv) | simp [hv, hv']

/-- The copy register split off the environment: `(x, f) ↦ ((x, f.1), f.2)`. -/
def copyEquiv : (Q → F2) × (Q → Eb × F2) ≃ ((Q → F2) × (Q → Eb)) × (Q → F2) where
  toFun p := ((p.1, fun q => (p.2 q).1), fun q => (p.2 q).2)
  invFun p := (p.1.1, fun q => (p.1.2 q, p.2 q))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The copy register split off the environment of the qubits. -/
def envEquiv : (Q → Eb × F2) ≃ (Q → Eb) × (Q → F2) where
  toFun f := (fun q => (f q).1, fun q => (f q).2)
  invFun p := fun q => (p.1 q, p.2 q)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The state of a run on the original input read as a state of a run on another input**:
the qubits of `V` are read from the copy register, the others from the register; the copy
register is then traced out. -/
noncomputable def readOut (V : Finset Q) :
    Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ →ₗ[ℂ]
      Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ where
  toFun ρ := partialTraceRight
    (ρ.submatrix (copyEquiv.symm ∘ swapOn V) (copyEquiv.symm ∘ swapOn V))
  map_add' _ _ := by
    ext
    simp [partialTraceRight_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext
    simp [partialTraceRight_apply, Finset.mul_sum]

omit [Fintype Eb] [DecidableEq Eb] in
/-- The readout as a partial trace. -/
theorem readOut_apply (V : Finset Q) (ρ : Matrix ((Q → F2) × (Q → Eb × F2))
    ((Q → F2) × (Q → Eb × F2)) ℂ) :
    readOut V ρ = partialTraceRight
      (ρ.submatrix (copyEquiv.symm ∘ swapOn V) (copyEquiv.symm ∘ swapOn V)) :=
  rfl

omit [DecidableEq Eb] in
/-- **A conjugated state read out**: the conjugating operator is seen through the exchange. -/
theorem readOut_conj (V : Finset Q) (N : Matrix (((Q → F2) × (Q → Eb)) × (Q → F2))
    (((Q → F2) × (Q → Eb)) × (Q → F2)) ℂ)
    (ρ : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ) :
    readOut V (N.submatrix copyEquiv copyEquiv * ρ * (N.submatrix copyEquiv copyEquiv)ᴴ) =
      partialTraceRight (N.submatrix (swapOn V) (swapOn V) *
        ρ.submatrix (copyEquiv.symm ∘ swapOn V) (copyEquiv.symm ∘ swapOn V) *
          (N.submatrix (swapOn V) (swapOn V))ᴴ) := by
  set e := (swapEquiv (Eb := Eb) V).trans copyEquiv.symm
  have he : ⇑e = copyEquiv.symm ∘ swapOn V := rfl
  rw [readOut_apply, ← he, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e,
    conjTranspose_submatrix, conjTranspose_submatrix, submatrix_submatrix,
    submatrix_submatrix, he]
  simp only [Function.comp_def, Equiv.apply_symm_apply]

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- Entries of a block-local operator vanish between configurations that differ on a qubit
outside its blocks, or on the environment of such a qubit. -/
theorem _root_.HilbertMB.IsBlockLocal.apply_eq_zero'
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {x x' : Q → F2} {e e' : Q → Eb} {v : Q} (hv : v ∉ S)
    (h : x v ≠ x' v ∨ e v ≠ e' v) : K (x, e) (x', e') = 0 :=
  hK.1 (fun b => (x b, e b)) (fun b => (x' b, e' b))
    ⟨v, hv, fun h' => h.elim (fun h => h (congrArg Prod.fst h')) fun h => h (congrArg Prod.snd h')⟩

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- Entries of a block-local operator depend only on the blocks of its support and the
coincidence pattern elsewhere. -/
theorem _root_.HilbertMB.IsBlockLocal.apply_eq'
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {x x' y y' : Q → F2} {e e' f f' : Q → Eb}
    (h1 : ∀ v ∈ S, x v = y v ∧ e v = f v) (h2 : ∀ v ∈ S, x' v = y' v ∧ e' v = f' v)
    (h3 : ∀ v ∉ S, (x v = x' v ∧ e v = e' v ↔ y v = y' v ∧ f v = f' v)) :
    K (x, e) (x', e') = K (y, f) (y', f') :=
  Matrix.IsSupportedOn.apply_eq (X := fun _ : Q => F2 × Eb) hK
    (σ := fun b => (x b, e b)) (τ := fun b => (x' b, e' b)) (σ' := fun b => (y b, f b))
    (τ' := fun b => (y' b, f' b)) (fun v hv => by simp [h1 v hv]) (fun v hv => by simp [h2 v hv])
    (fun v hv => by simpa using h3 v hv)

omit [Fintype Q] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator on blocks outside `V`, times an operator of the copy register on the same
qubits, is unchanged by the exchange on `V`.** -/
theorem kronecker_submatrix_swapOn {S V : Finset Q} (hSV : Disjoint S V)
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ} (hK : IsBlockLocal K S)
    {Z : Matrix (Q → F2) (Q → F2) ℂ} (hZ : Matrix.IsSupportedOn (X := fun _ : Q => F2) Z S) :
    (K ⊗ₖ Z).submatrix (swapOn V) (swapOn V) = K ⊗ₖ Z := by
  ext ⟨⟨x, e⟩, c⟩ ⟨⟨x', e'⟩, c'⟩
  simp only [submatrix_apply, swapOn, kroneckerMap_apply]
  have hS : ∀ v ∈ S, v ∉ V := fun v hv => disjoint_left.1 hSV hv
  by_cases hc : ∃ v ∈ V, c v ≠ c' v
  · obtain ⟨v, hv, hne⟩ := hc
    have hvS : v ∉ S := fun h => hS v h hv
    rw [hK.apply_eq_zero' hvS (Or.inl (by simpa [mixOn, hv] using hne)),
      hZ.apply_eq_zero hvS hne, zero_mul, mul_zero]
  by_cases hx : ∃ v ∈ V, x v ≠ x' v
  · obtain ⟨v, hv, hne⟩ := hx
    have hvS : v ∉ S := fun h => hS v h hv
    rw [hK.apply_eq_zero' hvS (Or.inl hne),
      hZ.apply_eq_zero (σ := mixOn V x c) (τ := mixOn V x' c') hvS (by simpa [mixOn, hv] using hne),
      zero_mul, mul_zero]
  push Not at hc hx
  congr 1
  · refine hK.apply_eq' (fun v hv => ⟨by simp [mixOn, hS v hv], rfl⟩)
      (fun v hv => ⟨by simp [mixOn, hS v hv], rfl⟩) fun v _ => ?_
    by_cases hvV : v ∈ V
    · simp [mixOn, hvV, hx v hvV, hc v hvV]
    · simp [mixOn, hvV]
  · refine hZ.apply_eq (fun v hv => by simp [mixOn, hS v hv])
      (fun v hv => by simp [mixOn, hS v hv]) fun v _ => ?_
    by_cases hvV : v ∈ V
    · simp [mixOn, hvV, hx v hvV, hc v hvV]
    · simp [mixOn, hvV]

omit [DecidableEq Eb] in
/-- **A location acting on qubits already read from the register** commutes with the readout:
`readOut V ((K ⊗ 1) ρ (K ⊗ 1)†) = K (readOut V ρ) K†` when the blocks of `K` are outside `V`. -/
theorem readOut_conj_kronecker_one {S V : Finset Q} (hSV : Disjoint S V)
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ} (hK : IsBlockLocal K S)
    (ρ : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ) :
    readOut V ((K ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix copyEquiv copyEquiv * ρ *
      ((K ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix copyEquiv copyEquiv)ᴴ) =
        K * readOut V ρ * Kᴴ := by
  rw [readOut_conj, kronecker_submatrix_swapOn hSV hK (Matrix.isSupportedOn_one S),
    conjTranspose_kronecker, conjTranspose_one, partialTraceRight_kronecker_one_mul_mul,
    readOut_apply]

/-- Conjugation by an operator with permuted columns. -/
theorem submatrix_id_conj {X : Type} [Fintype X] (M Y : Matrix X X ℂ) (g : X ≃ X) :
    M.submatrix id g * Y * (M.submatrix id g)ᴴ = M * Y.submatrix g.symm g.symm * Mᴴ := by
  have hY : Y = (Y.submatrix g.symm g.symm).submatrix g g := by
    rw [submatrix_submatrix]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact (submatrix_id_id Y).symm
  conv_lhs => rw [hY]
  rw [submatrix_mul_equiv M _ id g g, conjTranspose_submatrix, submatrix_mul_equiv _ _ id g id,
    submatrix_id_id]

/-- The preparation of the copy of a qubit in `|0⟩`, found in `|y⟩`. -/
noncomputable def copyReset (q : Q) (y : F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  place1 q (ket0bra y)

/-- The preparation of a copy in `|0⟩` is trace preserving. -/
theorem sum_copyReset (q : Q) : ∑ y, (copyReset q y)ᴴ * copyReset q y = 1 :=
  (QK.isProj_gateK (.prep q) (QK.valid_prep q) 0).tp

/-- **The first location of a qubit, on another input**: the qubit `q` of the register is
exchanged with its copy, the location `K` acts, and the copy (holding the qubit `q` of the
input) is prepared in `|0⟩`, found in `|y⟩`. -/
noncomputable def resetOp (q : Q) (K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ)
    (y : F2) : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ :=
  ((K ⊗ₖ copyReset q y).submatrix id (swapOn {q})).submatrix copyEquiv copyEquiv

omit [DecidableEq Eb] in
/-- **The first location of a qubit commutes with the readout**, the qubit being read from the
copy register before and from the register after. -/
theorem sum_readOut_resetOp {q : Q} {V : Finset Q} (hq : q ∈ V)
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ} (hK : IsBlockLocal K {q})
    (ρ : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ) :
    ∑ y, readOut (V.erase q) (resetOp q K y * ρ * (resetOp q K y)ᴴ) = K * readOut V ρ * Kᴴ := by
  classical
  have hd : Disjoint (V.erase q) {q} := by simp
  have h1 : swapOn (Eb := Eb) (V.erase q) ∘ swapOn {q} = swapOn V := by
    rw [swapOn_comp hd, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hq]
  have h2 : swapOn (Eb := Eb) {q} ∘ swapOn (V.erase q) = swapOn V := by
    rw [swapOn_comp hd.symm, ← Finset.insert_eq, Finset.insert_erase hq]
  have key : ∀ y, readOut (V.erase q) (resetOp q K y * ρ * (resetOp q K y)ᴴ) =
      partialTraceRight ((K ⊗ₖ copyReset q y) *
        ρ.submatrix (copyEquiv.symm ∘ swapOn V) (copyEquiv.symm ∘ swapOn V) *
          (K ⊗ₖ copyReset q y)ᴴ) := by
    intro y
    set M := K ⊗ₖ copyReset q y
    have hM : M.submatrix (swapOn (V.erase q)) (swapOn (V.erase q)) = M :=
      kronecker_submatrix_swapOn hd.symm hK (isSupportedOn_place1 q _)
    have hN : (M.submatrix id (swapOn {q})).submatrix (swapOn (V.erase q))
        (swapOn (V.erase q)) = M.submatrix id (swapEquiv (Eb := Eb) {q}) := by
      calc (M.submatrix id (swapOn {q})).submatrix (swapOn (V.erase q)) (swapOn (V.erase q))
          = M.submatrix (swapOn (V.erase q)) (swapOn {q} ∘ swapOn (V.erase q)) := rfl
        _ = M.submatrix (swapOn (V.erase q)) (swapOn (V.erase q) ∘ swapOn {q}) := by rw [h1, h2]
        _ = M.submatrix id (swapEquiv (Eb := Eb) {q}) := by
          conv_rhs => rw [← hM]
          rfl
    rw [resetOp, readOut_conj, hN, submatrix_id_conj, submatrix_submatrix]
    congr 3
    rw [← h1]
    rfl
  simp_rw [key, ptr_kron_conj]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← HilbertExRec.partialTraceRight_sum, ← Finset.mul_sum,
    ← HilbertExRec.kronecker_sum, sum_copyReset, one_kronecker_one, Matrix.mul_one, readOut_apply]

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- The zero operator is block local. -/
theorem isBlockLocal_zero (S : Finset Q) :
    IsBlockLocal (0 : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ) S :=
  Matrix.IsSupportedOn.zero (X := fun _ : Q => F2 × Eb) S

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- **The copy of a qubit belongs to the environment of the qubit**: an operator on blocks and
their environments, times an operator on the copies of the same qubits, is block local for the
environment with copies. -/
theorem isBlockLocal_kronecker_copy {S : Finset Q}
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ} (hK : IsBlockLocal K S)
    {Z : Matrix (Q → F2) (Q → F2) ℂ} (hZ : Matrix.IsSupportedOn (X := fun _ : Q => F2) Z S) :
    IsBlockLocal ((K ⊗ₖ Z).submatrix copyEquiv copyEquiv) S := by
  have h := CompiledEC.isSupportedOn_submatrix_piCongr (isBlockLocal_kronecker hK hZ)
    (Equiv.prodAssoc F2 Eb F2).symm
  exact h

omit [Fintype Q] in
/-- Changing one site of the column configuration as a function of its value keeps an operator
supported on a set containing that site. -/
theorem isSupportedOn_submatrix_update {Y : Type} {M : Matrix (Q → Y) (Q → Y) ℂ}
    {S : Finset Q} (hM : Matrix.IsSupportedOn (X := fun _ : Q => Y) M S) {q : Q} (hq : q ∈ S)
    (g : Y → Y) :
    Matrix.IsSupportedOn (X := fun _ : Q => Y)
      (M.submatrix id fun τ => Function.update τ q (g (τ q))) S := by
  have hne : ∀ v ∉ S, v ≠ q := fun v hv h => hv (h ▸ hq)
  refine ⟨fun σ τ ⟨v, hv, h⟩ => hM.1 _ _ ⟨v, hv, ?_⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => hM.2 _ _ _ _ h1 (fun v hv => ?_) (fun v hv => ?_)
      fun v hv => ?_⟩
  · simpa [Function.update_of_ne (hne v hv)] using h
  · by_cases hvq : v = q
    · subst hvq
      simp [h2 v hv]
    · simp [Function.update_of_ne hvq, h2 v hv]
  · simpa [Function.update_of_ne (hne v hv)] using h3 v hv
  · simpa [Function.update_of_ne (hne v hv)] using h4 v hv

/-- The exchange of the first and last components of a qubit with its environment and copy. -/
def swapSite : F2 × (Eb × F2) → F2 × (Eb × F2) :=
  fun p => (p.2.2, (p.2.1, p.1))

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The first location of a qubit on another input is block local** on that qubit. -/
theorem isBlockLocal_resetOp {q : Q}
    {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ} (hK : IsBlockLocal K {q})
    (y : F2) : IsBlockLocal (resetOp q K y) {q} := by
  have h := isSupportedOn_submatrix_update (isBlockLocal_kronecker_copy hK
    (isSupportedOn_place1 q (ket0bra y))) (mem_singleton_self q) swapSite
  unfold IsBlockLocal
  convert h using 1
  ext σ τ
  simp only [regroupOp_apply, resetOp, submatrix_apply, id]
  congr 1
  refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) (funext fun v => ?_) <;>
    by_cases hv : v = q <;> simp [copyEquiv, swapOn, mixOn, swapSite, hv]

/-- A finite sum of matrices read through maps of the indices. -/
theorem sum_submatrix {ι X Y : Type} (s : Finset ι) (M : ι → Matrix X X ℂ) (f g : Y → X) :
    ∑ i ∈ s, (M i).submatrix f g = (∑ i ∈ s, M i).submatrix f g := by
  ext a b
  simp [Matrix.sum_apply]

/-- A finite sum of matrices in the first factor of a Kronecker product. -/
theorem sum_kronecker {ι X Y : Type} (s : Finset ι) (A : ι → Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- An operator on the register, the environment and the copy register, of product form. -/
theorem kronecker_kronecker_submatrix_copyEquiv (G : Matrix (Q → F2) (Q → F2) ℂ)
    (A : Matrix (Q → Eb) (Q → Eb) ℂ) (Z : Matrix (Q → F2) (Q → F2) ℂ) :
    ((G ⊗ₖ A) ⊗ₖ Z).submatrix copyEquiv copyEquiv =
      G ⊗ₖ (A ⊗ₖ Z).submatrix envEquiv envEquiv := by
  ext a b
  simp [copyEquiv, envEquiv, mul_assoc]

/-- The squares of the lifted operators `K ⊗ 1`. -/
theorem sum_lift_kronecker_one {ι : Type} [Fintype ι]
    (K : ι → Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, ((K k ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix copyEquiv copyEquiv)ᴴ *
      (K k ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix copyEquiv copyEquiv = 1 := by
  simp_rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_submatrix, ← sum_kronecker, hK, one_kronecker_one, submatrix_one_equiv]

/-- **The first locations of a qubit on another input are trace preserving** when the locations
of the original run are. -/
theorem sum_resetOp {ι : Type} [Fintype ι] (q : Q)
    (K : ι → Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, ∑ y, (resetOp q (K k) y)ᴴ * resetOp q (K k) y = 1 := by
  have hR : ∀ k y, resetOp q (K k) y = (K k ⊗ₖ copyReset q y).submatrix copyEquiv
      ((copyEquiv.trans (swapEquiv (Eb := Eb) {q})) : _ → _) := fun _ _ => rfl
  simp_rw [hR, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, sum_submatrix, ← HilbertExRec.kronecker_sum, sum_copyReset,
    ← sum_kronecker, hK, one_kronecker_one, submatrix_one_equiv]

/-- The Kraus operator `|s⟩⟨x|` of a preparation of the state `s` on a qubit found in `|x⟩`. -/
def prepBra (s : F2 → ℂ) (x : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun u v => if v = x then s u else 0

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The first location of a qubit on another input is an ideal preparation** when the
location of the original run is: the qubit is found in `|y⟩` and prepared in `s`, while the
copy, found in `|x⟩`, drives the environment operator. -/
theorem resetOp_prepBra (q : Q) (s : F2 → ℂ) (x y : F2) (A : Matrix (Q → Eb) (Q → Eb) ℂ) :
    resetOp q (place1 q (prepBra s x) ⊗ₖ A) y =
      place1 q (prepBra s y) ⊗ₖ (A ⊗ₖ copyReset q x).submatrix envEquiv envEquiv := by
  have hite : ∀ (a b d : Q → F2), (∀ c, c ≠ q → a c = if c = q then b c else d c) ↔
      ∀ c, c ≠ q → a c = d c :=
    fun a b d => forall_congr' fun c => imp_congr_right fun hc => by simp [hc]
  ext ⟨z, f⟩ ⟨z', f'⟩
  simp only [resetOp, copyReset, submatrix_apply, kroneckerMap_apply, CompiledEC.place1_apply,
    id, swapOn, mixOn, copyEquiv, envEquiv, ket0bra, prepBra, of_apply, mem_singleton,
    Equiv.coe_fn_mk, hite, ite_true]
  by_cases h1 : ∀ c, c ≠ q → z c = z' c <;> by_cases h2 : ∀ c, c ≠ q → (f c).2 = (f' c).2 <;>
    by_cases h3 : (f' q).2 = x <;> by_cases h4 : (f q).2 = 0 <;> by_cases h5 : z' q = y <;>
    simp [h1, h2, h3, h4, h5]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The initial state read out**: the register in `a`, the environment in `E` with the copy
register in `ψ`, read with every qubit taken from the copy register. -/
theorem readOut_univ_init (a : (Q → F2) → ℂ) (ha : (vecMulVec a (star a)).trace = 1)
    (E : Matrix (Q → Eb) (Q → Eb) ℂ) (ψ : (Q → F2) → ℂ) :
    readOut univ (vecMulVec a (star a) ⊗ₖ
      (E ⊗ₖ vecMulVec ψ (star ψ)).submatrix envEquiv envEquiv) = vecMulVec ψ (star ψ) ⊗ₖ E := by
  have hs : ∑ c, a c * star (a c) = 1 := by simpa [trace, vecMulVec_apply] using ha
  ext ⟨x, e⟩ ⟨x', e'⟩
  simp only [readOut_apply, partialTraceRight_apply, submatrix_apply, Function.comp_apply,
    swapOn, mixOn_univ, copyEquiv, envEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    kroneckerMap_apply, vecMulVec_apply, Pi.star_apply]
  rw [← Finset.sum_mul, hs]
  ring

omit [DecidableEq Eb] in
/-- **The final state read out** with every qubit taken from the register: the copies are traced
out. -/
theorem sum_readOut_empty
    (ρ : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ) (x : Q → F2) :
    ∑ e, readOut ∅ ρ (x, e) (x, e) = ∑ f, ρ (x, f) (x, f) := by
  rw [← Equiv.sum_comp envEquiv.symm, Fintype.sum_prod_type]
  rfl

end Copy

/-! ### Preparations -/

/-- The bit of an outcome of a location: the bit found by a preparation or a measurement, and
`0` for a unitary location. -/
def QK.outBit : (a : QK Q) → a.op.O → F2
  | .prep _, x => x
  | .had _, _ => 0
  | .cx _ _, _ => 0
  | .measZ _, x => x
  | .measX _, x => x
  | .pauli _ _, _ => 0
  | .phase _ _, _ => 0
  | .inj _, x => x

section Prep

variable {a : QK Q} {q : Q}

omit [Fintype Q] in
/-- A preparation or an injection acts on its qubit only. -/
theorem QK.supp_of_isPrep (ha : a = .prep q ∨ a = .inj q) : a.supp = {q} := by
  rcases ha with rfl | rfl <;> rfl

omit [Fintype Q] in
/-- A preparation or an injection leaves the classical memory unchanged. -/
theorem QK.upd_of_isPrep (ha : a = .prep q ∨ a = .inj q) (m : Q → F2) (o : a.op.O) :
    a.op.upd m o = m := by
  rcases ha with rfl | rfl <;> rfl

omit [Fintype Q] in
/-- A sum over the outcomes of a preparation or an injection is a sum over the bits found on
the qubit. -/
theorem QK.sum_outBit_of_isPrep {M : Type} [AddCommMonoid M]
    (ha : a = .prep q ∨ a = .inj q) (f : F2 → M) : ∑ o, f (a.outBit o) = ∑ y, f y := by
  rcases ha with rfl | rfl <;> rfl

/-- A preparation or an injection prepares a fixed state on its qubit, found in the
bit of the outcome. -/
theorem QK.gate_of_isPrep (ha : a = .prep q ∨ a = .inj q) :
    ∃ s : F2 → ℂ, ∀ m o, a.op.gate m o = place1 q (prepBra s (a.outBit o)) := by
  rcases ha with rfl | rfl
  · refine ⟨fun u => if u = 0 then 1 else 0, fun m o => ?_⟩
    change place1 q (ket0bra o) = place1 q (prepBra (fun u => if u = 0 then 1 else 0) o)
    congr 1
    ext u v
    simp only [ket0bra, prepBra, of_apply]
    split_ifs <;> tauto
  · refine ⟨magicAmp, fun m o => ?_⟩
    change place1 q (ketAbra o) = _
    rfl

end Prep

/-! ### The run on the original input -/

section State

variable {L M R : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] [Fintype R]
  [DecidableEq R] {C : CMCircuit n L M Out} {F : Finset (Fin (n + 2))}

/-- The state of a realization before the first location: the input with the environment, in
the initial memory. -/
theorem _root_.HilbertStrip.CMCircuit.ViewRealization.state_zero (r : C.ViewRealization R F)
    (m : M) : r.toRealization.state 0 m =
      (Pi.single C.m0 (C.inState ⊗ₖ r.env) : M → Matrix (L × R) (L × R) ℂ) m := by
  exact congrFun (CKFam.step_one (X := L × R) (M := M) (Pi.single C.m0 (C.inState ⊗ₖ r.env))) m

/-- The state of a realization after one more location of the circuit. -/
theorem _root_.HilbertStrip.CMCircuit.ViewRealization.state_succ_of_lt
    (r : C.ViewRealization R F) {t : ℕ} (ht : t < n + 2) (m' : M) :
    r.toRealization.state (t + 1) m' = ∑ m, ∑ k,
      if C.upd ⟨t, ht⟩ m (r.outc ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k) = m' then
        r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k * r.toRealization.state t m *
          (r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k)ᴴ else 0 := by
  rw [CMCircuit.Realization.state_succ, CMCircuit.Realization.locN, dite_eq_left ht]
  rfl

/-- The state of a realization is unchanged after the last location. -/
theorem _root_.HilbertStrip.CMCircuit.ViewRealization.state_succ_of_le
    (r : C.ViewRealization R F) {t : ℕ} (ht : n + 2 ≤ t) :
    r.toRealization.state (t + 1) = r.toRealization.state t := by
  rw [CMCircuit.Realization.state_succ, CMCircuit.Realization.locN,
    dite_eq_right (Nat.not_lt.2 ht), CKFam.step_one]

end State

open Classical in
/-- The qubit whose first location is `j`, if any. -/
noncomputable def firstAt (jq : Q → Fin (n + 2)) (j : Fin (n + 2)) : Option Q :=
  if h : ∃ q, jq q = j then some h.choose else none

omit [DecidableEq Q] in
/-- For injective first locations, the qubit whose first location is `jq q` is `q`. -/
theorem firstAt_eq_some {jq : Q → Fin (n + 2)} (hinj : Function.Injective jq) (q : Q) :
    firstAt jq (jq q) = some q := by
  have h : ∃ q', jq q' = jq q := ⟨q, rfl⟩
  rw [firstAt, dite_eq_left h]
  exact congrArg some (hinj h.choose_spec)

omit [DecidableEq Q] in
/-- A location that is the first location of no qubit holds no qubit. -/
theorem firstAt_eq_none {jq : Q → Fin (n + 2)} {j : Fin (n + 2)} (h : ∀ q, jq q ≠ j) :
    firstAt jq j = none := by
  rw [firstAt, dite_eq_right (not_exists.2 h)]

omit [DecidableEq Q] in
/-- The qubit found at a location has its first location there. -/
theorem eq_of_firstAt_eq_some {jq : Q → Fin (n + 2)} {j : Fin (n + 2)} {q : Q}
    (h : firstAt jq j = some q) : jq q = j := by
  unfold firstAt at h
  split_ifs at h with h'
  cases h
  exact h'.choose_spec

section Run

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
  (hψ : star ψ ⬝ᵥ ψ = 1) {F : Finset (Fin (n + 2))} (jq : Q → Fin (n + 2))
  (r : (A.withInput ψ hψ).circuit.ViewLocalRealization (A.withInput ψ hψ).layout.blk Eb F)

/-- **The Kraus operators of the run on the original input simulating a run on the input `ψ`**:
at the first location of a qubit, the qubit of `ψ` is taken from the copy register
(`resetOp`); elsewhere the location acts as in the run on `ψ`, the copies untouched, reporting
the outcome of its index. -/
noncomputable def copyOp (j : Fin (n + 2))
    (g : (A.withInput ψ hψ).circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (k : r.I j × (A.withInput ψ hψ).circuit.O j) :
    Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ :=
  match firstAt jq j with
  | some q => resetOp q (r.op j g k.1) ((A.kind j).outBit k.2)
  | none => if k.2 = r.outc j g k.1 then
      (r.op j g k.1 ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix copyEquiv copyEquiv else 0

variable {A ψ hψ jq r}

/-- **The locations of the run on another input are trace preserving.** -/
theorem sum_copyOp (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q)
    (j : Fin (n + 2)) (m : Q → F2) :
    ∑ k, (copyOp A ψ hψ jq r j ((A.withInput ψ hψ).circuit.gate j m) k)ᴴ *
      copyOp A ψ hψ jq r j ((A.withInput ψ hψ).circuit.gate j m) k = 1 := by
  rcases hf : firstAt jq j with _ | q
  · simp only [copyOp, hf]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (sum_lift_kronecker_one _ (r.tp j m))
    rw [Finset.sum_eq_single (r.outc j ((A.withInput ψ hψ).circuit.gate j m) k)
      (fun o _ ho => by simp [ho]) (by simp)]
    simp [conjTranspose_submatrix, submatrix_mul_equiv]
  · have hk := hjq q
    rw [eq_of_firstAt_eq_some hf] at hk
    simp only [copyOp, hf]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun k _ => QK.sum_outBit_of_isPrep hk
      (fun y => (resetOp q (r.op j _ k) y)ᴴ * resetOp q (r.op j _ k) y)).trans ?_
    exact sum_resetOp q _ (r.tp j m)

/-- **The locations of the run on another input are block local** on the blocks of the
original locations. -/
theorem isBlockLocal_copyOp (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q)
    (j : Fin (n + 2)) (m : Q → F2) (k : r.I j × (A.withInput ψ hψ).circuit.O j) :
    IsBlockLocal (copyOp A ψ hψ jq r j ((A.withInput ψ hψ).circuit.gate j m) k)
      (A.layout.blk j) := by
  have hK := r.loc_local j m k.1
  rcases hf : firstAt jq j with _ | q
  · simp only [copyOp, hf]
    split_ifs
    · exact isBlockLocal_kronecker_copy hK (Matrix.isSupportedOn_one _)
    · exact isBlockLocal_zero _
  · have hk := hjq q
    rw [eq_of_firstAt_eq_some hf] at hk
    have hb : A.layout.blk j = {q} := QK.supp_of_isPrep hk
    simp only [copyOp, hf]
    change IsBlockLocal _ (A.layout.blk j) at hK
    rw [hb] at hK ⊢
    exact isBlockLocal_resetOp hK _

/-- **The locations of the run on another input are ideal** at the locations outside `F`. -/
theorem idealCM_copyOp (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q)
    {j : Fin (n + 2)} (hj : j ∉ F) (m : Q → F2) :
    IdealCM ((A.withInput ψ hψ).circuit.gateK j m)
      ⟨r.I j × (A.withInput ψ hψ).circuit.O j,
        copyOp A ψ hψ jq r j ((A.withInput ψ hψ).circuit.gate j m)⟩ (fun k => k.2) := by
  obtain ⟨Ak, hop', hsum'⟩ : ∃ Ak : r.I j → Matrix (Q → Eb) (Q → Eb) ℂ,
      (∀ k, r.op j ((A.withInput ψ hψ).circuit.gate j m) k =
        (A.withInput ψ hψ).circuit.gate j m (r.outc j ((A.withInput ψ hψ).circuit.gate j m) k) ⊗ₖ
          Ak k) ∧
      ∀ o, ∑ k with r.outc j ((A.withInput ψ hψ).circuit.gate j m) k = o, (Ak k)ᴴ * Ak k = 1 := by
    obtain ⟨Ak, hop, hsum⟩ := r.ideal j hj m
    exact ⟨Ak, hop, fun o => by convert hsum o; exact Iff.rfl⟩
  set g := (A.withInput ψ hψ).circuit.gate j m with hg
  rcases hf : firstAt jq j with _ | q
  · refine ⟨fun k => if k.2 = r.outc j g k.1 then
      (Ak k.1 ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix envEquiv envEquiv else 0,
      fun k => ?_, fun (a : (A.withInput ψ hψ).circuit.O j) => ?_⟩
    · change copyOp A ψ hψ jq r j g k = g k.2 ⊗ₖ (if k.2 = r.outc j g k.1 then
        (Ak k.1 ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix envEquiv envEquiv else 0)
      simp only [copyOp, hf]
      split_ifs with h
      · rw [hop' k.1, ← h, kronecker_kronecker_submatrix_copyEquiv]
      · rw [kronecker_zero]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun k _ => (Finset.sum_eq_single a
        (fun o _ ho => ite_eq_right ho) (fun h => absurd (mem_univ a) h)).trans
          (ite_eq_left rfl)).trans ?_
      calc _ = ∑ k with r.outc j g k = a,
            ((Ak k ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix envEquiv envEquiv)ᴴ *
              (Ak k ⊗ₖ (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix envEquiv envEquiv := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h : r.outc j g k = a
            · simp [h]
            · simp [h, Ne.symm h]
        _ = ((∑ k with r.outc j g k = a, (Ak k)ᴴ * Ak k) ⊗ₖ
              (1 : Matrix (Q → F2) (Q → F2) ℂ)).submatrix envEquiv envEquiv := by
            rw [sum_kronecker, ← sum_submatrix]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
              conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
        _ = 1 := by rw [hsum' a, one_kronecker_one, submatrix_one_equiv]
  · have hk := hjq q
    rw [eq_of_firstAt_eq_some hf] at hk
    obtain ⟨s, hs⟩ := QK.gate_of_isPrep hk
    have hg' : ∀ o, g o = place1 q (prepBra s ((A.kind j).outBit o)) := hs m
    refine ⟨fun k => (Ak k.1 ⊗ₖ copyReset q ((A.kind j).outBit (r.outc j g k.1))).submatrix
      envEquiv envEquiv, fun k => ?_, fun (a : (A.withInput ψ hψ).circuit.O j) => ?_⟩
    · change copyOp A ψ hψ jq r j g k = g k.2 ⊗ₖ
        (Ak k.1 ⊗ₖ copyReset q ((A.kind j).outBit (r.outc j g k.1))).submatrix envEquiv envEquiv
      simp only [copyOp, hf]
      rw [hop' k.1, hg', hg', resetOp_prepBra]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun k _ => (Finset.sum_eq_single a
        (fun o _ ho => ite_eq_right ho) (fun h => absurd (mem_univ a) h)).trans
          (ite_eq_left rfl)).trans ?_
      simp_rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
        ← mul_kronecker_mul]
      rw [sum_submatrix, ← Finset.sum_fiberwise univ (r.outc j g)]
      calc (∑ o, ∑ k with r.outc j g k = o, ((Ak k)ᴴ * Ak k) ⊗ₖ
            ((copyReset q ((A.kind j).outBit (r.outc j g k)))ᴴ *
              copyReset q ((A.kind j).outBit (r.outc j g k)))).submatrix envEquiv envEquiv
          = (∑ o, (1 : Matrix (Q → Eb) (Q → Eb) ℂ) ⊗ₖ
              ((copyReset q ((A.kind j).outBit o))ᴴ *
                copyReset q ((A.kind j).outBit o))).submatrix envEquiv envEquiv := by
            congr 1
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [← hsum' o, sum_kronecker]
            exact Finset.sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
        _ = 1 := by
            rw [← HilbertExRec.kronecker_sum, QK.sum_outBit_of_isPrep hk
              (fun y => (copyReset q y)ᴴ * copyReset q y), sum_copyReset, one_kronecker_one,
              submatrix_one_equiv]

/-- The qubits whose first location is at the time `t` or later. -/
def unread (jq : Q → Fin (n + 2)) (t : ℕ) : Finset Q :=
  univ.filter fun q => t ≤ (jq q : ℕ)

/-- **One location of the two runs**: the step of the run on `ψ` applied to the read-out state is
the read-out of the step of the run on the original input. -/
theorem sum_readOut_copyOp (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q)
    (hfirst : ∀ q, ∀ i < jq q, q ∉ (A.kind i).supp) (hinj : Function.Injective jq) {t : ℕ}
    (ht : t < n + 2) (m m' : Q → F2)
    (ρ : Matrix ((Q → F2) × (Q → Eb × F2)) ((Q → F2) × (Q → Eb × F2)) ℂ) :
    ∑ k, (if (A.withInput ψ hψ).circuit.upd ⟨t, ht⟩ m
        (r.outc ⟨t, ht⟩ ((A.withInput ψ hψ).circuit.gate ⟨t, ht⟩ m) k) = m' then
      r.op ⟨t, ht⟩ ((A.withInput ψ hψ).circuit.gate ⟨t, ht⟩ m) k * readOut (unread jq t) ρ *
        (r.op ⟨t, ht⟩ ((A.withInput ψ hψ).circuit.gate ⟨t, ht⟩ m) k)ᴴ else 0) =
    ∑ k, readOut (unread jq (t + 1))
      (if (A.withInput ψ hψ).circuit.upd ⟨t, ht⟩ m k.2 = m' then
        copyOp A ψ hψ jq r ⟨t, ht⟩ ((A.withInput ψ hψ).circuit.gate ⟨t, ht⟩ m) k * ρ *
          (copyOp A ψ hψ jq r ⟨t, ht⟩ ((A.withInput ψ hψ).circuit.gate ⟨t, ht⟩ m) k)ᴴ
      else 0) := by
  set j : Fin (n + 2) := ⟨t, ht⟩ with hj
  set g := (A.withInput ψ hψ).circuit.gate j m with hg
  rw [Fintype.sum_prod_type]
  rcases hf : firstAt jq j with _ | q
  · have hne : ∀ q, (jq q : ℕ) ≠ t := fun q h => by
      have h' := firstAt_eq_some hinj q
      rw [show jq q = j from Fin.ext h, hf] at h'
      cases h'
    have hV : unread jq (t + 1) = unread jq t := by
      ext q
      simp only [unread, mem_filter, mem_univ, true_and]
      have := hne q
      omega
    have hdis : Disjoint ((A.withInput ψ hψ).layout.blk j) (unread jq t) := by
      refine disjoint_left.2 fun q hq hq' => ?_
      have hle : t ≤ (jq q : ℕ) := (mem_filter.1 hq').2
      exact hfirst q j (Fin.lt_def.2 (lt_of_le_of_ne hle (hne q).symm)) hq
    simp only [copyOp, hf, hV]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (r.outc j g k) (fun o _ ho => by simp [ho]) (by simp)]
    simp only [ite_true]
    split_ifs
    · exact (readOut_conj_kronecker_one hdis (r.loc_local j m k) ρ).symm
    · exact (map_zero _).symm
  · have hjq' := eq_of_firstAt_eq_some hf
    have hk := hjq q
    rw [hjq'] at hk
    have hupd : ∀ o, (A.withInput ψ hψ).circuit.upd j m o = m := QK.upd_of_isPrep hk m
    have hq : q ∈ unread jq t := by simp [unread, hjq', hj]
    have hV : unread jq (t + 1) = (unread jq t).erase q := by
      ext q'
      simp only [unread, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · intro h
        refine ⟨fun hq' => ?_, by omega⟩
        rw [hq', hjq', hj] at h
        simp at h
      · rintro ⟨hq', h⟩
        have : (jq q' : ℕ) ≠ t := fun h' => hq' (hinj (by rw [hjq', hj]; exact Fin.ext h'))
        omega
    have hK : ∀ k, IsBlockLocal (r.op j g k) {q} := fun k => by
      have := r.loc_local j m k
      rwa [show (A.withInput ψ hψ).layout.blk j = {q} from QK.supp_of_isPrep hk] at this
    simp only [copyOp, hf, hV, hupd]
    by_cases hm : m = m'
    · simp only [hm, ite_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (sum_readOut_resetOp hq (hK k) ρ).symm.trans
        (QK.sum_outBit_of_isPrep hk (fun y => readOut ((unread jq t).erase q)
          (resetOp q (r.op j g k) y * ρ * (resetOp q (r.op j g k) y)ᴴ))).symm
    · simp [hm]

variable (A ψ hψ jq r) in
/-- **The run on the original input simulating a run on the input `ψ`**: the environment of a
qubit carries a copy register, initially holding `ψ`, which the first location of the qubit
hands to the register (`copyOp`). -/
noncomputable def copyReal (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q) :
    A.circuit.ViewLocalRealization A.layout.blk (Eb × F2) F where
  env := (r.env ⊗ₖ vecMulVec ψ (star ψ)).submatrix envEquiv envEquiv
  env_psd := (r.env_psd.kronecker (posSemidef_vecMulVec_self_star ψ)).submatrix _
  env_trace := by
    rw [trace_submatrix_equiv, trace_kronecker, r.env_trace, one_mul]
    exact (A.withInput ψ hψ).circuit.inState_trace
  I j := r.I j × (A.withInput ψ hψ).circuit.O j
  op j g k := copyOp A ψ hψ jq r j g k
  outc _ _ k := k.2
  tp j m := sum_copyOp hjq j m
  ideal _ hj m := idealCM_copyOp hjq hj m
  loc_local j m k := isBlockLocal_copyOp hjq j m k

/-- **The invariant of the two runs**: at every time, the state of the run on `ψ` is the
read-out of the state of the run on the original input, the qubits not yet reset being read from
the copy register. -/
theorem state_copyReal (hjq : ∀ q, A.kind (jq q) = .prep q ∨ A.kind (jq q) = .inj q)
    (hfirst : ∀ q, ∀ i < jq q, q ∉ (A.kind i).supp) (hinj : Function.Injective jq) :
    ∀ t (m : Q → F2), r.toRealization.state t m =
      readOut (unread jq t) ((copyReal A ψ hψ jq r hjq).toRealization.state t m)
  | 0, m => by
    rw [CMCircuit.ViewRealization.state_zero, CMCircuit.ViewRealization.state_zero,
      Pi.single_apply, Pi.single_apply]
    have hU : unread jq 0 = univ := by
      ext
      simp [unread]
    have h0 : (A.withInput ψ hψ).circuit.m0 = 0 := rfl
    have h0' : A.circuit.m0 = 0 := rfl
    rw [hU, h0, h0']
    split_ifs
    · exact (readOut_univ_init A.input A.circuit.inState_trace r.env ψ).symm
    · exact (map_zero _).symm
  | t + 1, m' => by
    by_cases ht : t < n + 2
    · rw [CMCircuit.ViewRealization.state_succ_of_lt _ ht,
        CMCircuit.ViewRealization.state_succ_of_lt _ ht, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_sum, state_copyReal hjq hfirst hinj t m]
      exact sum_readOut_copyOp hjq hfirst hinj ht m m' _
    · have hU : unread jq (t + 1) = unread jq t := by
        ext q
        simp only [unread, mem_filter, mem_univ, true_and]
        have := (jq q).isLt
        omega
      rw [CMCircuit.ViewRealization.state_succ_of_le _ (Nat.not_lt.1 ht),
        CMCircuit.ViewRealization.state_succ_of_le _ (Nat.not_lt.1 ht), hU,
        state_copyReal hjq hfirst hinj t m']

end Run

variable [DecidableEq Out]

/-- **Realizations do not depend on the input of a circuit that resets first**: a realization
with block-local faults of the circuit run on the pure input `ψ` has the outcome distribution of
a realization of the circuit on its own input, with the same fault path. -/
theorem QSpec.exists_real_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))}
    (r : (A.withInput ψ hψ).circuit.ViewLocalRealization (A.withInput ψ hψ).layout.blk Eb F) :
    ∃ r' : A.circuit.AnyViewRealization A.layout.blk F,
      r'.real.toViewRealization.out = r.toViewRealization.out := by
  choose jq hjq hfirst using h
  have hinj : Function.Injective jq := fun q₁ q₂ he => by
    have h1 := hjq q₁
    have h2 := hjq q₂
    rw [he] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp_all
  refine ⟨⟨Eb × F2, copyReal A ψ hψ jq r hjq⟩, funext fun o => ?_⟩
  have hU : unread jq (n + 2) = ∅ := by
    ext q
    simp only [unread, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
    exact (jq q).isLt
  refine Finset.sum_congr rfl fun (m : Q → F2) _ => Finset.sum_congr rfl fun (x : Q → F2) _ => ?_
  change ∑ e : Q → Eb × F2,
      ((copyReal A ψ hψ jq r hjq).toRealization.state (n + 2) m (x, e) (x, e)).re =
    ∑ e : Q → Eb, (r.toRealization.state (n + 2) m (x, e) (x, e)).re
  rw [state_copyReal hjq hfirst hinj (n + 2) m, hU, ← Complex.re_sum, ← Complex.re_sum,
    sum_readOut_empty]


variable [Fintype Out]

/-- **Adversarial noise does not depend on the input of a circuit that resets first**: noise on
the circuit run on the pure input `ψ` has the outcome distribution of noise with the same rates
on the circuit run on its own input. -/
theorem QSpec.exists_advNoise_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk) I) :
    ∃ ν' : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I,
      ν'.out = ν.out ∧ ν'.rate = ν.rate := by
  have key : ∀ i, ∃ rs : A.circuit.AnyViewRealization A.layout.blk (ν.path i),
      rs.real.toViewRealization.out =
        ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk).out
          (ν.real i) := fun i => by
    let ri : (A.withInput ψ hψ).circuit.AnyViewRealization (A.withInput ψ hψ).layout.blk
      (ν.path i) := ν.real i
    exact QSpec.exists_real_withInput h ψ hψ ri.real
  choose rs hrs using key
  refine ⟨⟨ν.w, ν.w_nonneg, ν.w_sum, ν.path, rs, ν.rate, ν.sum_superset_le⟩,
    funext fun o => ?_, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  change ν.w i * (rs i).real.toViewRealization.out o = _
  rw [hrs i]

end MemTower

end HilbertMB
