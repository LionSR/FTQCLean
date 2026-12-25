/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FoldTransversal
import FTQCLean.Stabilizer.EvenField

/-!
# Fold-transversal `S` and `H` on planar surface codes of every distance

The planar (unrotated) surface code of distance `L + 1` on an `m × m` grid, `m = 2L + 1`: the
qubits sit at the sites `(r, c)` with `r + c` even (`FoldSurface.Qb`), the `X`-checks at the
sites with `r` even and `c` odd and the `Z`-checks at the sites with `r` odd and `c` even, each
on its neighbours in the grid. The reflection `(r, c) ↦ (c, r)` in the diagonal
(`FoldSurface.tau`) exchanges the two kinds of checks: it is a ZX-duality, so fold-`H` is a
logical gate (`FoldSurface.mapAut_foldH`). With `S` on the diagonal qubits `(r, r)`, `r` even, and
`S†` on those with `r` odd, and `CZ` across the diagonal, fold-`S` is a logical gate as well
(`FoldSurface.mapAut_foldS`): an `X`-check next to the diagonal meets it in two consecutive
diagonal qubits, one carrying `S` and one `S†`, and no `X`-check contains a mirror pair.

The logical operators are `X̄` on the left column and `Z̄`, its reflection, on the top row.
Fold-`S` maps `X̄` to `Ȳ = i X̄ Z̄` and fixes `Z̄` (logical `S`, `FoldSurface.foldS_xBar`), and
fold-`H` exchanges `X̄` and `Z̄` (logical `H`, `FoldSurface.foldH_xBar`,
`FoldSurface.foldH_zBar`). All statements hold for every odd `m`.

Source: J. E. Moussa, *Transversal Clifford gates on folded surface codes*, Phys. Rev. A 94,
042316 (2016); N. P. Breuckmann and S. Burton, *Fold-transversal Clifford gates for quantum
codes*, Quantum 8, 1372 (2024).
-/

open Matrix

namespace FoldTransversal

variable {ι : Type*} [Fintype ι] {τ : Equiv.Perm ι}

/-- The reflection of a logical `Z̄`-type representative of a code with a ZX-duality is an
`X̄`-type one: `ℓ ∈ C_Z^⊥` gives `ℓ ∘ τ ∈ C_X^⊥`. -/
theorem comp_mem_dual (hτ : ∀ i, τ (τ i) = i) {C : CSSCode ι} (hd : IsZXDual C τ)
    {ℓ : ι → F2} (hℓ : ℓ ∈ C.C_Z.dual) : ℓ ∘ τ ∈ C.C_X.dual := by
  rw [LinearCode.mem_dual] at hℓ ⊢
  intro x hx
  have h := hℓ _ ((hd x).1 hx)
  rw [← h, dotProduct, dotProduct]
  conv_rhs => rw [← Equiv.sum_comp τ]
  simp only [Function.comp_apply, hτ]

end FoldTransversal

namespace FoldSurface

open FoldTransversal Pauli

variable {m : ℕ}

/-- The qubits: the sites `(r, c)` of the `m × m` grid with `r + c` even. -/
abbrev Qb (m : ℕ) := {p : Fin m × Fin m // (p.1.val + p.2.val) % 2 = 0}

/-- `p` is a neighbour of `u` in the grid. -/
def Adj (u p : Fin m × Fin m) : Prop :=
  (p.1.val = u.1.val ∧ (p.2.val + 1 = u.2.val ∨ u.2.val + 1 = p.2.val)) ∨
    (p.2.val = u.2.val ∧ (p.1.val + 1 = u.1.val ∨ u.1.val + 1 = p.1.val))

instance (u p : Fin m × Fin m) : Decidable (Adj u p) := by
  unfold Adj
  infer_instance

/-- The sites of the `X`-checks: `r` even and `c` odd. -/
def IsXSite (u : Fin m × Fin m) : Prop := u.1.val % 2 = 0 ∧ u.2.val % 2 = 1

instance (u : Fin m × Fin m) : Decidable (IsXSite u) := by
  unfold IsXSite
  infer_instance

/-- The reflection of a qubit in the diagonal. -/
def swapQ (q : Qb m) : Qb m := ⟨(q.val.2, q.val.1), by have := q.property; dsimp only; omega⟩

theorem swapQ_swapQ (q : Qb m) : swapQ (swapQ q) = q := rfl

/-- The diagonal reflection, a ZX-duality. -/
def tau (m : ℕ) : Equiv.Perm (Qb m) := ⟨swapQ, swapQ, swapQ_swapQ, swapQ_swapQ⟩

theorem tau_tau (q : Qb m) : tau m (tau m q) = q := rfl

@[simp] theorem tau_val (q : Qb m) : (tau m q).val = (q.val.2, q.val.1) := rfl

/-- The `X`-check matrix, with a (possibly zero) row for every site. -/
def HX (m : ℕ) : Matrix (Fin m × Fin m) (Qb m) F2 :=
  Matrix.of fun u q => if IsXSite u ∧ Adj u q.val then 1 else 0

/-- The `Z`-check matrix: the `X`-checks reflected in the diagonal. -/
def HZ (m : ℕ) : Matrix (Fin m × Fin m) (Qb m) F2 := Matrix.of fun u q => HX m u (tau m q)

theorem sum_ite_mul_ite {α : Type*} [Fintype α] (P R : α → Prop) [DecidablePred P]
    [DecidablePred R] :
    ∑ a, (if P a then (1 : F2) else 0) * (if R a then 1 else 0) =
      ((Finset.univ.filter fun a => P a ∧ R a).card : F2) := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hP : P a <;> by_cases hR : R a <;> simp [hP, hR]

theorem adj_swap (u p : Fin m × Fin m) : Adj u (p.2, p.1) ↔ Adj (u.2, u.1) p := by
  unfold Adj
  dsimp only
  omega

/-- Two sites of opposite check types have an even number of common neighbours among the
qubits: two if they are diagonal neighbours, none otherwise. -/
theorem card_common_even (u w : Fin m × Fin m) (hu : IsXSite u)
    (hw : w.1.val % 2 = 1 ∧ w.2.val % 2 = 0) :
    2 ∣ (Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj w q.val).card := by
  unfold IsXSite at hu
  by_cases h : (u.1.val + 1 = w.1.val ∨ w.1.val + 1 = u.1.val) ∧
      (u.2.val + 1 = w.2.val ∨ w.2.val + 1 = u.2.val)
  · have hf : (Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj w q.val) =
        {⟨(u.1, w.2), by dsimp only; omega⟩, ⟨(w.1, u.2), by dsimp only; omega⟩} := by
      ext q
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
      unfold Adj
      have := q.property
      omega
    rw [hf, Finset.card_pair]
    intro he
    simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at he
    omega
  · have hf : (Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj w q.val) = ∅ := by
      ext q
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold Adj
      have := q.property
      omega
    rw [hf, Finset.card_empty]
    exact dvd_zero 2

theorem HX_mul_HZ_transpose (m : ℕ) : HX m * (HZ m)ᵀ = 0 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, HZ, HX, Matrix.of_apply, Matrix.zero_apply]
  rw [sum_ite_mul_ite, ZMod.natCast_eq_zero_iff]
  by_cases hu : IsXSite u
  · by_cases hv : IsXSite v
    · have hc := card_common_even u (v.2, v.1) hu (by unfold IsXSite at hv; exact ⟨hv.2, hv.1⟩)
      convert hc using 3
      rename_i q
      rw [tau_val, adj_swap]
      simp only [hu, hv, true_and]
    · convert dvd_zero 2
      simp [hv]
  · convert dvd_zero 2
    simp [hu]

/-- The planar surface code on the `m × m` grid. -/
def code (m : ℕ) : CSSCode (Qb m) := CSSCode.ofCheck (HX m) (HZ m) (HX_mul_HZ_transpose m)

theorem isZXDual (m : ℕ) : IsZXDual (code m) (tau m) := isZXDual_ofCheck tau_tau fun _ _ => rfl

/-- **Fold-`H` on the planar surface code of every size.** -/
theorem mapAut_foldH (m : ℕ) :
    (code m).toStabCode.mapAut (PauliAut.perm (tau m) * PauliAut.transversalH (Qb m)) =
      (code m).toStabCode :=
  FoldTransversal.mapAut_foldH tau_tau (isZXDual m)

/-! ### Fold-`S` -/

/-- `S†` on the diagonal qubits `(r, r)` with `r` odd, `S` on the other diagonal qubits. -/
def tS (m : ℕ) : Qb m → F2 := fun q => if q.val.1 = q.val.2 ∧ q.val.1.val % 2 = 1 then 1 else 0

theorem lift_ite (P : Prop) [Decidable P] : EvenFieldPauli.bitToPhase (if P then 1 else 0) =
    if P then 1 else 0 := by
  split_ifs <;> rfl

theorem foldPhase_row (u : Fin m × Fin m) : foldPhase (tau m) (tS m) ((HX m).row u) = 0 := by
  by_cases hu : IsXSite u
  · have hrow : (HX m).row u = fun q => if Adj u q.val then 1 else 0 := by
      funext q
      simp [HX, Matrix.row, hu]
    rw [hrow, foldPhase, foldQ]
    simp only [lift_ite]
    have hQ : ∑ q : Qb m, (if Adj u q.val then (1 : ZMod 4) else 0) *
        (if Adj u (tau m q).val then 1 else 0) =
        ((Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj u (tau m q).val).card : ZMod 4) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [tau_val]
      by_cases h1 : Adj u q.val <;> by_cases h2 : Adj u (q.val.2, q.val.1) <;> simp [h1, h2]
    have hT : tS m ⬝ᵥ (fun q => if Adj u q.val then 1 else 0) =
        ((Finset.univ.filter fun q : Qb m =>
          (q.val.1 = q.val.2 ∧ q.val.1.val % 2 = 1) ∧ Adj u q.val).card : F2) := by
      rw [dotProduct, ← sum_ite_mul_ite]
      rfl
    rw [hQ, hT]
    unfold IsXSite at hu
    by_cases hd : u.1.val + 1 = u.2.val ∨ u.2.val + 1 = u.1.val
    · have h1 : (Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj u (tau m q).val) =
          {⟨(u.1, u.1), by dsimp only; omega⟩, ⟨(u.2, u.2), by dsimp only; omega⟩} := by
        ext q
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, tau_val]
        unfold Adj
        dsimp only
        have := q.property
        omega
      have h2 : (Finset.univ.filter fun q : Qb m =>
          (q.val.1 = q.val.2 ∧ q.val.1.val % 2 = 1) ∧ Adj u q.val) =
          {⟨(u.2, u.2), by dsimp only; omega⟩} := by
        ext q
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff,
          Prod.ext_iff, Fin.ext_iff]
        unfold Adj
        have := q.property
        omega
      rw [h1, h2, Finset.card_pair, Finset.card_singleton]
      · rfl
      · intro he
        simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at he
        omega
    · have h1 : (Finset.univ.filter fun q : Qb m => Adj u q.val ∧ Adj u (tau m q).val) = ∅ := by
        ext q
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, tau_val]
        unfold Adj
        dsimp only
        have := q.property
        omega
      have h2 : (Finset.univ.filter fun q : Qb m =>
          (q.val.1 = q.val.2 ∧ q.val.1.val % 2 = 1) ∧ Adj u q.val) = ∅ := by
        ext q
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.ext_iff]
        unfold Adj
        have := q.property
        omega
      rw [h1, h2, Finset.card_empty]
      rfl
  · have hrow : (HX m).row u = 0 := by
      funext q
      simp [HX, Matrix.row, hu]
    rw [hrow, foldPhase_zero]

theorem foldPhase_eq_zero : ∀ x ∈ (code m).C_X, foldPhase (tau m) (tS m) x = 0 :=
  foldPhase_eq_zero_of_span tau_tau (isZXDual m) rfl fun _ ⟨u, hu⟩ => hu ▸ foldPhase_row u

/-- **Fold-`S` on the planar surface code of every size**: `S` and `S†` alternating along the
diagonal and `CZ` across it preserve the code. -/
theorem mapAut_foldS (m : ℕ) :
    (code m).toStabCode.mapAut (foldS (tau m) tau_tau (tS m)) = (code m).toStabCode :=
  FoldTransversal.mapAut_foldS tau_tau (isZXDual m) foldPhase_eq_zero

/-! ### The logical operators -/

/-- `X̄`: `X` on the left column. -/
def xBar (m : ℕ) : Qb m → F2 := fun q => if q.val.2.val = 0 then 1 else 0

/-- `Z̄`: `Z` on the top row, the reflection of `X̄`. -/
def zBar (m : ℕ) : Qb m → F2 := fun q => if q.val.1.val = 0 then 1 else 0

theorem xBar_comp_tau : xBar m ∘ tau m = zBar m := rfl

theorem zBar_comp_tau : zBar m ∘ tau m = xBar m := rfl

theorem xBar_mem_dual (hm : m % 2 = 1) : xBar m ∈ (code m).C_Z.dual := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext v
  simp only [mulVec, dotProduct, HZ, HX, xBar, Matrix.of_apply, Pi.zero_apply]
  rw [sum_ite_mul_ite, ZMod.natCast_eq_zero_iff]
  by_cases hv : IsXSite v
  · unfold IsXSite at hv
    by_cases h0 : v.1.val = 0
    · have hf : (Finset.univ.filter fun q : Qb m =>
          (IsXSite v ∧ Adj v (tau m q).val) ∧ q.val.2.val = 0) =
          {⟨(⟨v.2.val - 1, by omega⟩, ⟨0, by omega⟩), by dsimp only; omega⟩,
            ⟨(⟨v.2.val + 1, by omega⟩, ⟨0, by omega⟩), by dsimp only; omega⟩} := by
        ext q
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, tau_val]
        unfold Adj IsXSite
        dsimp only
        have := q.property
        omega
      rw [hf, Finset.card_pair]
      intro he
      simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at he
      omega
    · convert dvd_zero 2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      rw [tau_val]
      unfold Adj IsXSite
      dsimp only
      omega
  · convert dvd_zero 2
    simp [hv]

theorem zBar_mem_dual (hm : m % 2 = 1) : zBar m ∈ (code m).C_X.dual :=
  comp_mem_dual tau_tau (isZXDual m) (xBar_mem_dual hm)

theorem zBar_dotProduct_xBar (hm : 0 < m) : zBar m ⬝ᵥ xBar m = 1 := by
  simp only [dotProduct, zBar, xBar]
  rw [sum_ite_mul_ite]
  have hf : (Finset.univ.filter fun q : Qb m => q.val.1.val = 0 ∧ q.val.2.val = 0) =
      {⟨(⟨0, hm⟩, ⟨0, hm⟩), rfl⟩} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
  rw [hf, Finset.card_singleton, Nat.cast_one]

/-- `X̄` is a nontrivial logical operator. -/
theorem xBar_notMem (hm : m % 2 = 1) : xBar m ∉ (code m).C_X := fun h => by
  have := LinearCode.mem_dual.1 (zBar_mem_dual hm) _ h
  rw [dotProduct_comm, zBar_dotProduct_xBar (by omega)] at this
  exact one_ne_zero this

/-- `Z̄` is a nontrivial logical operator. -/
theorem zBar_notMem (hm : m % 2 = 1) : zBar m ∉ (code m).C_Z := fun h => by
  have := LinearCode.mem_dual.1 (xBar_mem_dual hm) _ h
  rw [zBar_dotProduct_xBar (by omega)] at this
  exact one_ne_zero this

theorem foldPhase_xBar (hm : 0 < m) : foldPhase (tau m) (tS m) (xBar m) = 1 := by
  rw [foldPhase, foldQ]
  have hQ : ∑ q : Qb m, EvenFieldPauli.bitToPhase (xBar m q) * EvenFieldPauli.bitToPhase
    (xBar m (tau m q)) =
      ((Finset.univ.filter fun q : Qb m => q.val.2.val = 0 ∧ q.val.1.val = 0).card : ZMod 4) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [xBar, lift_ite]
    change (if q.val.2.val = 0 then (1 : ZMod 4) else 0) * (if q.val.1.val = 0 then 1 else 0) = _
    by_cases h1 : q.val.2.val = 0 <;> by_cases h2 : q.val.1.val = 0 <;> simp [h1, h2]
  have hf : (Finset.univ.filter fun q : Qb m => q.val.2.val = 0 ∧ q.val.1.val = 0) =
      {⟨(⟨0, hm⟩, ⟨0, hm⟩), rfl⟩} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
    omega
  have hT : tS m ⬝ᵥ xBar m = 0 := by
    simp only [dotProduct, tS, xBar]
    rw [sum_ite_mul_ite, ZMod.natCast_eq_zero_iff]
    convert dvd_zero 2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _
    rw [Fin.ext_iff]
    omega
  rw [hQ, hf, Finset.card_singleton, hT, map_zero, Nat.cast_one, add_zero]

/-- **Fold-`S` is the logical `S`**: it maps `X̄` to `Ȳ = i X̄ Z̄` and fixes `Z̄`. -/
theorem foldS_xBar (hm : 0 < m) :
    foldS (tau m) tau_tau (tS m) (ofX (xBar m)) = ⟨xBar m, zBar m, 1⟩ := by
  rw [foldS_ofX, xBar_comp_tau, foldPhase_xBar hm]

theorem foldS_zBar : foldS (tau m) tau_tau (tS m) (ofZ (zBar m)) = ofZ (zBar m) :=
  foldS_ofZ tau_tau _

/-- **Fold-`H` is the logical Hadamard**: it exchanges `X̄` and `Z̄`. -/
theorem foldH_xBar :
    (PauliAut.perm (tau m) * PauliAut.transversalH (Qb m)) (ofX (xBar m)) = ofZ (zBar m) :=
  foldH_ofX _

theorem foldH_zBar :
    (PauliAut.perm (tau m) * PauliAut.transversalH (Qb m)) (ofZ (zBar m)) = ofX (xBar m) :=
  foldH_ofZ _

end FoldSurface
