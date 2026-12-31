/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Logical

/-!
# Logical bases of a CSS code by bit strings

The logical operators of a CSS code can be chosen as `X̄_k = X^{lx k}` and `Z̄_k = Z^{lz k}` with
bit strings `lx k ∈ C_Z^⊥` and `lz k ∈ C_X^⊥` for which `lx k ⬝ lz k' = δ_{k k'}`, one pair for
each logical qubit. `CSSCode.IsLogicalBasis C lx lz` is this condition on two families of bit
strings; `CSSCode.IsLogicalBasis.toLogicalFrame` is the logical frame of the stabilizer code that
they give.

Sources: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, eqs. `kth_logical` and `generator_matrix`; arXiv:2601.20927,
App. `app:basics/phantom_css` (`Q_x Q_zᵀ = 1`).

## Main definitions

* `CSSCode.IsLogicalBasis C lx lz`: the bit strings `lx`, `lz` are the logical operators of `C`.
* `CSSCode.IsLogicalBasis.toLogicalFrame`: the logical frame `X̄_k = X^{lx k}`, `Z̄_k = Z^{lz k}`.

## Main results

* `CSSCode.IsLogicalBasis.sup_span_eq`: `C_X + span (lx) = C_Z^⊥`.
* `CSSCode.IsLogicalBasis.mem_C_X_of_forall`, `CSSCode.IsLogicalBasis.sub_sum_mem`: an element of
  `C_Z^⊥` is an `X` stabilizer plus its logical part `∑_k (v ⬝ lz k) lx k`.
-/

open Finset Matrix Module

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-! ### Logical bases -/

/-- **A logical basis of a CSS code** `C` for the logical qubits `κ`: for each `k : κ`, the bit
string `lx k` of the logical `X̄_k = X^{lx k}` and the bit string `lz k` of the logical
`Z̄_k = Z^{lz k}`. The logical `X` operators commute with the `Z` stabilizers, the logical `Z`
operators with the `X` stabilizers, `lx k ⬝ lz k' = δ_{k k'}`, and there is one pair for each
logical qubit (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `kth_logical` and `generator_matrix`).
The logical frame it gives is `CSSCode.IsLogicalBasis.toLogicalFrame`. -/
def IsLogicalBasis (C : CSSCode ι) {κ : Type*} [Fintype κ] (lx lz : κ → ι → F2) : Prop :=
  (∀ k, lx k ∈ C.C_Z.dual) ∧ (∀ k, lz k ∈ C.C_X.dual) ∧ (∀ k, lx k ⬝ᵥ lz k = 1) ∧
    (∀ k k', k ≠ k' → lx k ⬝ᵥ lz k' = 0) ∧ Fintype.card κ = C.toStabCode.numLogical

namespace IsLogicalBasis

variable {C : CSSCode ι} {κ : Type*} [Fintype κ] {lx lz : κ → ι → F2}

section

variable (b : C.IsLogicalBasis lx lz)

include b

/-- Logical `X` operators commute with the `Z` stabilizers. -/
theorem lx_mem (k : κ) : lx k ∈ C.C_Z.dual := b.1 k

/-- Logical `Z` operators commute with the `X` stabilizers. -/
theorem lz_mem (k : κ) : lz k ∈ C.C_X.dual := b.2.1 k

/-- `X̄_k` and `Z̄_k` anticommute. -/
theorem dotProduct_self (k : κ) : lx k ⬝ᵥ lz k = 1 := b.2.2.1 k

/-- `X̄_k` and `Z̄_{k'}` commute for `k ≠ k'`. -/
theorem dotProduct_of_ne (k k' : κ) (h : k ≠ k') : lx k ⬝ᵥ lz k' = 0 := b.2.2.2.1 k k' h

/-- There is one pair for each logical qubit. -/
theorem card_eq : Fintype.card κ = C.toStabCode.numLogical := b.2.2.2.2

/-- A logical basis of the dual code `C.dual` (the code after transversal Hadamard): the roles
of `lx` and `lz` are exchanged. -/
theorem dual : C.dual.IsLogicalBasis lz lx :=
  ⟨b.lz_mem, b.lx_mem, fun k => by rw [dotProduct_comm]; exact b.dotProduct_self k,
    fun k k' h => by rw [dotProduct_comm]; exact b.dotProduct_of_ne k' k h.symm,
    by rw [numLogical_dual]; exact b.card_eq⟩

/-- The pairing of a logical basis as a Kronecker delta: `lz l ⬝ lx j = δ_{l j}`, the form
`Q_x Q_zᵀ = 1` of arXiv:2601.20927, App. `app:basics/phantom_css`. -/
theorem lz_dotProduct_lx [DecidableEq κ] (l j : κ) :
    lz l ⬝ᵥ lx j = if l = j then 1 else 0 := by
  rw [dotProduct_comm]
  split_ifs with h
  · exact h ▸ b.dotProduct_self l
  · exact b.dotProduct_of_ne j l (Ne.symm h)

end

/-- A logical basis from bit strings `lx k ∈ C_Z^⊥`, `lz k ∈ C_X^⊥` with
`lz l ⬝ lx j = δ_{l j}`, one pair for each logical qubit (arXiv:2601.20927,
App. `app:basics/phantom_css`, `Q_x Q_zᵀ = 1`). -/
theorem ofPairing [DecidableEq κ] (lx_mem : ∀ k, lx k ∈ C.C_Z.dual)
    (lz_mem : ∀ k, lz k ∈ C.C_X.dual) (pairing : ∀ l j, lz l ⬝ᵥ lx j = if l = j then 1 else 0)
    (card_eq : Fintype.card κ = C.toStabCode.numLogical) : C.IsLogicalBasis lx lz :=
  ⟨lx_mem, lz_mem, fun k => by rw [dotProduct_comm, pairing, ite_eq_left rfl],
    fun k k' h => by rw [dotProduct_comm, pairing, ite_eq_right (Ne.symm h)], card_eq⟩

variable (b : C.IsLogicalBasis lx lz)

include b

/-- The coefficient of `lx k` in a combination of the `lx` is read off by `lz k`. -/
theorem sum_smul_dotProduct (c : κ → F2) (k : κ) :
    (∑ k', c k' • lx k') ⬝ᵥ lz k = c k := by
  classical
  rw [sum_dotProduct, Finset.sum_eq_single k]
  · rw [smul_dotProduct, b.dotProduct_self, smul_eq_mul, mul_one]
  · intro k' _ hk
    rw [smul_dotProduct, b.dotProduct_of_ne k' k hk, smul_zero]
  · simp

theorem dotProduct_lz_eq_zero {x : ι → F2} (hx : x ∈ C.C_X) (k : κ) : x ⬝ᵥ lz k = 0 :=
  LinearCode.mem_dual.1 (b.lz_mem k) x hx

theorem dotProduct_lx_eq_zero {z : ι → F2} (hz : z ∈ C.C_Z) (k : κ) : z ⬝ᵥ lx k = 0 :=
  LinearCode.mem_dual.1 (b.lx_mem k) z hz

/-- A combination of the `lx` that is an `X` stabilizer is trivial. -/
theorem eq_zero_of_sum_smul_mem {c : κ → F2} (h : ∑ k, c k • lx k ∈ C.C_X) : c = 0 := by
  funext k
  rw [← b.sum_smul_dotProduct c k, b.dotProduct_lz_eq_zero h, Pi.zero_apply]

theorem linearIndependent_lx : LinearIndependent F2 lx :=
  Fintype.linearIndependent_iff.2 fun _ hc =>
    congrFun (b.eq_zero_of_sum_smul_mem (hc ▸ C.C_X.zero_mem))

/-- The `X` stabilizers and the logical `X` operators span the `X` part of the normalizer:
`C_X + span (lx) = C_Z^⊥`. -/
theorem sup_span_eq : C.C_X ⊔ Submodule.span F2 (Set.range lx) = C.C_Z.dual := by
  have hle : C.C_X ⊔ Submodule.span F2 (Set.range lx) ≤ C.C_Z.dual :=
    sup_le C.orth (Submodule.span_le.2 (Set.range_subset_iff.2 b.lx_mem))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinf : C.C_X ⊓ Submodule.span F2 (Set.range lx) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨hvX, hvS⟩ := Submodule.mem_inf.1 hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hvS
    rw [b.eq_zero_of_sum_smul_mem hvX]
    simp
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 (Set.range lx))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card b.linearIndependent_lx] at h1
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have h3 := C.numLogical_toStabCode_add
  have h4 := b.card_eq
  omega

/-- An element of `C_Z^⊥` orthogonal to every `lz` is an `X` stabilizer. -/
theorem mem_C_X_of_forall {v : ι → F2} (hv : v ∈ C.C_Z.dual) (h : ∀ k, v ⬝ᵥ lz k = 0) :
    v ∈ C.C_X := by
  rw [← b.sup_span_eq] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hy
  have hc : c = 0 := by
    funext k
    have := h k
    rwa [add_dotProduct, b.dotProduct_lz_eq_zero hx, zero_add, b.sum_smul_dotProduct] at this
  subst hc
  simpa using hx

/-- An element of `C_X^⊥` orthogonal to every `lx` is a `Z` stabilizer. -/
theorem mem_C_Z_of_forall {v : ι → F2} (hv : v ∈ C.C_X.dual) (h : ∀ k, lx k ⬝ᵥ v = 0) :
    v ∈ C.C_Z :=
  b.dual.mem_C_X_of_forall hv fun k => by rw [dotProduct_comm]; exact h k

/-- Every element of `C_Z^⊥` is an `X` stabilizer plus its logical part
`∑_k (v ⬝ lz k) lx k`. -/
theorem sub_sum_mem {v : ι → F2} (hv : v ∈ C.C_Z.dual) :
    v - ∑ k, (v ⬝ᵥ lz k) • lx k ∈ C.C_X := by
  refine b.mem_C_X_of_forall
    (sub_mem hv (sum_mem fun k _ => Submodule.smul_mem _ _ (b.lx_mem k))) fun k => ?_
  rw [sub_dotProduct, b.sum_smul_dotProduct, sub_self]

end IsLogicalBasis

/-! ### Logical frames from logical bases -/

namespace IsLogicalBasis

variable {C : CSSCode ι} {κ : Type*} [Fintype κ] {lx lz : κ → ι → F2}
  (b : C.IsLogicalBasis lx lz)

/-- The logical frame `X̄_k = X^{lx k}`, `Z̄_k = Z^{lz k}` of the stabilizer code of `C` given by
a logical basis (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `kth_logical`). -/
def toLogicalFrame : C.toStabCode.LogicalFrame κ where
  xbar k := Pauli.ofX (lx k)
  zbar k := Pauli.ofZ (lz k)
  isHermitian_xbar _ := Pauli.isHermitian_iff_phase.2 (by simp)
  isHermitian_zbar _ := Pauli.isHermitian_iff_phase.2 (by simp)
  xbar_mem k := ofX_mem_normalizer_toStabCode_iff.2 (b.lx_mem k)
  zbar_mem k := ofZ_mem_normalizer_toStabCode_iff.2 (b.lz_mem k)
  isSymplecticFamily :=
    { apply_x_x := fun k k' => by simp [GenPauli.toSymp_ofX]
      apply_z_z := fun k k' => by simp [GenPauli.toSymp_ofZ]
      apply_z_x_self := fun k => by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, dotProduct_comm (lz k),
          b.dotProduct_self]
      apply_z_x_of_ne := fun k k' h => by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, dotProduct_comm (lz k),
          b.dotProduct_of_ne k' k (Ne.symm h)] }
  card_eq := b.card_eq

@[simp] theorem toLogicalFrame_xbar (k : κ) : b.toLogicalFrame.xbar k = Pauli.ofX (lx k) := rfl

@[simp] theorem toLogicalFrame_zbar (k : κ) : b.toLogicalFrame.zbar k = Pauli.ofZ (lz k) := rfl

end IsLogicalBasis

/-- The vector on `ι₁ × κ` equal to `v` on the column `k` and to zero elsewhere. -/
def placeColumn {ι₁ κ : Type*} [DecidableEq κ] (k : κ) (v : ι₁ → F2) : ι₁ × κ → F2 :=
  fun p => if p.2 = k then v p.1 else 0

end CSSCode
