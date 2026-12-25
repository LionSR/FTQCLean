/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LogicalClifford
import FTQCLean.Stabilizer.EvenField

/-!
# Fold-transversal Clifford gates

A CSS code has a **ZX-duality** `τ` when `τ` is an involution of the qubits that maps the
`X`-stabilizers onto the `Z`-stabilizers: `x ∈ C_X ↔ x ∘ τ ∈ C_Z` (`FoldTransversal.IsZXDual`).
Folding the code along `τ` gives two logical Clifford gates made of one- and two-qubit gates
(Moussa; Breuckmann and Burton):

* **fold-`H`**: transversal Hadamard followed by the permutation `τ` of the qubits
  (`FoldTransversal.mapAut_foldH`);
* **fold-`S`**: the phase gate `S` or `S†` on every fixed point of `τ` and `CZ` on every pair
  `{i, τ i}` (`FoldTransversal.foldS`), provided a phase condition holds on `C_X`
  (`FoldTransversal.mapAut_foldS`).

The fold-`S` operation acts on a Pauli operator `i^k X^x Z^z` by `X^x ↦ X^x Z^{x ∘ τ}` with the
phase `i^{q(x)}`, `q(x) = Σᵢ x̂ᵢ x̂_{τ i} + 2 (t · x)` (`FoldTransversal.foldPhase`), where `x̂` is
the lift of a bit to `ZMod 4` and `t` marks the fixed points carrying `S†`. Each pair contributes
`2 x_a x_b` (a `CZ`) and each fixed point `x_i` (an `S`). The map `q` is a quadratic refinement
of the form `(x, y) ↦ (x ∘ τ) · y` (`FoldTransversal.foldPhase_add`), so the phase condition only
needs to be checked on generators of `C_X` (`FoldTransversal.foldPhase_eq_zero_of_span`).

## Main statements

* `FoldTransversal.mapAut_foldH`: fold-`H` preserves every CSS code with a ZX-duality.
* `FoldTransversal.mapAut_foldS`: fold-`S` preserves it when `q` vanishes on `C_X`.
* `FoldTransversal.foldS_ofX`, `FoldTransversal.foldS_ofZ`, `FoldTransversal.foldH_ofX`,
  `FoldTransversal.foldH_ofZ`: the action on `X`- and `Z`-type operators, hence on logical
  operators.
* `FoldTransversal.Surface13`: the distance-3 planar surface code `[[13, 1, 3]]` with the
  diagonal reflection. Fold-`S` with `S` and `S†` alternating along the diagonal is a logical
  `S` (`Surface13.foldS_xBar`: `X̄ ↦ Ȳ`, `Z̄ ↦ Z̄`), and fold-`H` is a logical Hadamard
  (`Surface13.foldH_xBar`, `Surface13.foldH_zBar`). Both are circuits of elementary gates
  (`Surface13.foldCircuit`: four `CZ`, three `S`, two `S†`; `Surface13.foldHCircuit`: 13 `H`
  and four swaps), and these circuits map the code space onto itself
  (`Surface13.map_codeSpace_foldCircuit`, `Surface13.map_codeSpace_foldHCircuit`).

Source: N. P. Breuckmann and S. Burton, *Fold-transversal Clifford gates for quantum codes*,
Quantum 8, 1372 (2024), arXiv:2202.06647; J. E. Moussa, *Transversal Clifford gates on folded
surface codes*, Phys. Rev. A 94, 042316 (2016).
-/

open Matrix
open EvenFieldPauli (bitToPhase)

namespace FoldTransversal

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The phase of fold-`S` -/

@[simp] theorem lift_zero : bitToPhase 0 = 0 := rfl

theorem lift_mul (a b : F2) : bitToPhase (a * b) = bitToPhase a * bitToPhase b := by
  revert a b
  decide

theorem two_mul_lift (a : F2) : 2 * bitToPhase a = F2.toPhase a := by
  revert a
  decide

/-- The quadratic part of the phase: `Σᵢ x̂ᵢ x̂_{τ i}`, counting `x_i` at every fixed point and
`2 x_a x_b` at every pair `{a, b}`. -/
def foldQ (τ : Equiv.Perm ι) (x : ι → F2) : ZMod 4 := ∑ i, bitToPhase (x i) * bitToPhase (x (τ i))

/-- The phase exponent of fold-`S` on `X^x`: `Σᵢ x̂ᵢ x̂_{τ i} + 2 (t · x)`. -/
def foldPhase (τ : Equiv.Perm ι) (t x : ι → F2) : ZMod 4 := foldQ τ x + F2.toPhase (t ⬝ᵥ x)

omit [DecidableEq ι] in
@[simp] theorem foldPhase_zero (τ : Equiv.Perm ι) (t : ι → F2) : foldPhase τ t 0 = 0 := by
  simp [foldPhase, foldQ]

omit [DecidableEq ι] in
private theorem foldQ_term (a b c d : ZMod 4) :
    (a + b + 2 * a * b) * (c + d + 2 * c * d) =
      a * c + b * d + (c * b + a * d) + 2 * (a * b * (c + d)) + 2 * (c * d * (a + b)) := by
  revert a b c d
  decide

omit [DecidableEq ι] in
theorem lift_add (a b : F2) : bitToPhase (a + b) = bitToPhase a + bitToPhase b + 2 * bitToPhase a *
    bitToPhase b := by
  revert a b
  decide

omit [DecidableEq ι] in
/-- `q` is a quadratic refinement of `(x, y) ↦ (x ∘ τ) · y`. -/
theorem foldQ_add {τ : Equiv.Perm ι} (hτ : ∀ i, τ (τ i) = i) (x y : ι → F2) :
    foldQ τ (x + y) = foldQ τ x + foldQ τ y + F2.toPhase ((x ∘ τ) ⬝ᵥ y) := by
  have h1 : ∑ i, bitToPhase (x i) * bitToPhase (y (τ i)) = ∑ i, bitToPhase (x (τ i)) * bitToPhase
    (y i) := by
    conv_rhs => rw [← Equiv.sum_comp τ]
    simp only [hτ]
  have h2 : ∑ i, 2 * (bitToPhase (x (τ i)) * bitToPhase (y (τ i)) *
    (bitToPhase (x i) + bitToPhase (y i))) =
      ∑ i, 2 * (bitToPhase (x i) * bitToPhase (y i) *
      (bitToPhase (x (τ i)) + bitToPhase (y (τ i)))) := by
    conv_lhs => rw [← Equiv.sum_comp τ]
    simp only [hτ]
  have h3 : F2.toPhase ((x ∘ τ) ⬝ᵥ y) =
      ∑ i, bitToPhase (x (τ i)) * bitToPhase (y i) + ∑ i, bitToPhase (x (τ i)) * bitToPhase
      (y i) := by
    rw [dotProduct, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, ← two_mul_lift, lift_mul, two_mul]
  have h4 : ∑ i, 2 * (bitToPhase (x i) * bitToPhase (y i) *
    (bitToPhase (x (τ i)) + bitToPhase (y (τ i)))) +
      ∑ i, 2 * (bitToPhase (x i) * bitToPhase (y i) * (bitToPhase (x (τ i)) + bitToPhase (y (τ i))))
      = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← two_mul, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
  unfold foldQ
  simp only [Pi.add_apply, lift_add, foldQ_term, Finset.sum_add_distrib, h1, h2]
  rw [h3, add_assoc _ (∑ i, 2 * _), h4, add_zero]

omit [DecidableEq ι] in
theorem foldPhase_add {τ : Equiv.Perm ι} (hτ : ∀ i, τ (τ i) = i) (t x y : ι → F2) :
    foldPhase τ t (x + y) = foldPhase τ t x + foldPhase τ t y + F2.toPhase ((x ∘ τ) ⬝ᵥ y) := by
  rw [foldPhase, foldPhase, foldPhase, foldQ_add hτ, dotProduct_add, map_add]
  abel

/-! ### Fold-`S` as an automorphism of the Pauli group -/

/-- The action of fold-`S`: `i^k X^x Z^z ↦ i^{k + q(x)} X^x Z^{z + x ∘ τ}`. -/
def foldSFun (τ : Equiv.Perm ι) (t : ι → F2) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x ∘ τ, P.phase + foldPhase τ t P.x⟩

/-- The inverse action of fold-`S`. -/
def foldSInvFun (τ : Equiv.Perm ι) (t : ι → F2) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x ∘ τ, P.phase - foldPhase τ t P.x⟩

variable {τ : Equiv.Perm ι} {t : ι → F2}

omit [DecidableEq ι] in
theorem foldSInvFun_foldSFun (P : Pauli ι) : foldSInvFun τ t (foldSFun τ t P) = P := by
  ext1
  · rfl
  · simp [foldSInvFun, foldSFun, add_assoc, F2.vec_add_self]
  · simp [foldSInvFun, foldSFun]

omit [DecidableEq ι] in
theorem foldSFun_foldSInvFun (P : Pauli ι) : foldSFun τ t (foldSInvFun τ t P) = P := by
  ext1
  · rfl
  · simp [foldSInvFun, foldSFun, add_assoc, F2.vec_add_self]
  · simp [foldSInvFun, foldSFun]

omit [DecidableEq ι] in
theorem foldSFun_scalar (k : ZMod 4) : foldSFun τ t (scalar k : Pauli ι) = scalar k := by
  ext1 <;> simp [foldSFun]

omit [DecidableEq ι] in
theorem foldSFun_mul (hτ : ∀ i, τ (τ i) = i) (P Q : Pauli ι) :
    foldSFun τ t (P * Q) = foldSFun τ t P * foldSFun τ t Q := by
  ext1
  · rfl
  · change P.z + Q.z + (P.x + Q.x) ∘ τ = P.z + P.x ∘ τ + (Q.z + Q.x ∘ τ)
    funext i
    simp only [Pi.add_apply, Function.comp_apply]
    abel
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) + foldPhase τ t (P.x + Q.x) =
      P.phase + foldPhase τ t P.x + (Q.phase + foldPhase τ t Q.x) +
        F2.toPhase ((P.z + P.x ∘ τ) ⬝ᵥ Q.x)
    rw [foldPhase_add hτ, add_dotProduct, map_add]
    abel

/-- **Fold-`S`**: `S` (or `S†` where `t = 1`) on the fixed points of the involution `τ` and
`CZ` on the pairs `{i, τ i}`, as an automorphism of the Pauli group. -/
def foldS (τ : Equiv.Perm ι) (hτ : ∀ i, τ (τ i) = i) (t : ι → F2) : PauliAut ι :=
  PauliAut.mk { toFun := foldSFun τ t
                invFun := foldSInvFun τ t
                left_inv := foldSInvFun_foldSFun
                right_inv := foldSFun_foldSInvFun
                map_mul' := foldSFun_mul hτ }
    foldSFun_scalar

variable (hτ : ∀ i, τ (τ i) = i)
include hτ

omit [DecidableEq ι] in
@[simp] theorem foldS_apply (P : Pauli ι) : foldS τ hτ t P = foldSFun τ t P := rfl

omit [DecidableEq ι] in
theorem foldS_inv_apply (P : Pauli ι) : (foldS τ hτ t)⁻¹ P = foldSInvFun τ t P :=
  (foldS τ hτ t).injective (by
    rw [PauliAut.apply_inv_apply, foldS_apply, foldSFun_foldSInvFun])

omit [DecidableEq ι] in
/-- Fold-`S` maps `X^x` to `i^{q(x)} X^x Z^{x ∘ τ}`. -/
theorem foldS_ofX (x : ι → F2) : foldS τ hτ t (ofX x) = ⟨x, x ∘ τ, foldPhase τ t x⟩ := by
  ext1 <;> simp [foldSFun]

omit [DecidableEq ι] in
/-- Fold-`S` fixes every `Z`-type operator. -/
theorem foldS_ofZ (z : ι → F2) : foldS τ hτ t (ofZ z) = ofZ z := by
  ext1
  · rfl
  · funext i
    simp [foldSFun]
  · simp [foldSFun]

omit hτ in
/-- A ZX-duality of a CSS code: an involution of the qubits mapping `C_X` onto `C_Z`. -/
def IsZXDual (C : CSSCode ι) (τ : Equiv.Perm ι) : Prop :=
  ∀ x : ι → F2, x ∈ C.C_X ↔ x ∘ τ ∈ C.C_Z

omit [DecidableEq ι] in
/-- **Fold-`S` is a logical gate**: if `τ` is a ZX-duality of `C` and the phase `q` vanishes on
`C_X`, fold-`S` preserves the stabilizer. -/
theorem mapAut_foldS {C : CSSCode ι} (hd : IsZXDual C τ)
    (hq : ∀ x ∈ C.C_X, foldPhase τ t x = 0) :
    C.toStabCode.mapAut (foldS τ hτ t) = C.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, foldS_inv_apply, CSSCode.mem_toStabCode, CSSCode.mem_toStabCode]
  change P.x ∈ C.C_X ∧ P.z + P.x ∘ τ ∈ C.C_Z ∧ P.phase - foldPhase τ t P.x = 0 ↔ _
  constructor
  · rintro ⟨hx, hz, hp⟩
    refine ⟨hx, ?_, ?_⟩
    · have h := C.C_Z.add_mem hz ((hd P.x).1 hx)
      rwa [add_assoc, F2.vec_add_self, add_zero] at h
    · rwa [hq _ hx, sub_zero] at hp
  · rintro ⟨hx, hz, hp⟩
    exact ⟨hx, C.C_Z.add_mem hz ((hd P.x).1 hx), by rw [hp, hq _ hx, sub_zero]⟩

omit [DecidableEq ι] in
/-- The phase condition of fold-`S` needs to be checked only on a spanning set of `C_X`. -/
theorem foldPhase_eq_zero_of_span {C : CSSCode ι} (hd : IsZXDual C τ) {s : Set (ι → F2)}
    (hs : C.C_X = Submodule.span F2 s) (h0 : ∀ x ∈ s, foldPhase τ t x = 0) :
    ∀ x ∈ C.C_X, foldPhase τ t x = 0 := by
  intro x hx
  rw [hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h0 x hx
  | zero => exact foldPhase_zero τ t
  | add x y hx hy ihx ihy =>
    rw [← hs] at hx hy
    rw [foldPhase_add hτ, ihx, ihy, C.dotProduct_eq_zero' hy ((hd x).1 hx)]
    rfl
  | smul c x _ ihx =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul]
      exact foldPhase_zero τ t
    · rwa [one_smul]

/-! ### Fold-`H` -/

omit [DecidableEq ι] hτ in
theorem perm_inv_apply (P : Pauli ι) :
    (PauliAut.perm τ)⁻¹ P = ⟨P.x ∘ τ, P.z ∘ τ, P.phase⟩ :=
  (PauliAut.perm τ).injective (by
    rw [PauliAut.apply_inv_apply, PauliAut.perm_apply]
    ext1
    · funext i
      change P.x i = P.x (τ (τ.symm i))
      rw [Equiv.apply_symm_apply]
    · funext i
      change P.z i = P.z (τ (τ.symm i))
      rw [Equiv.apply_symm_apply]
    · rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_comp_self (x : ι → F2) : (x ∘ τ) ∘ τ = x := funext fun i => congrArg x (hτ i)

/-- **Fold-`H` is a logical gate**: transversal Hadamard followed by a ZX-duality preserves the
stabilizer. -/
theorem mapAut_foldH {C : CSSCode ι} (hd : IsZXDual C τ) :
    C.toStabCode.mapAut (PauliAut.perm τ * PauliAut.transversalH ι) = C.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, _root_.mul_inv_rev, PauliAut.mul_apply, perm_inv_apply,
    PauliAut.inv_transversalH, PauliAut.transversalH_apply, CSSCode.mem_toStabCode,
    CSSCode.mem_toStabCode]
  change P.z ∘ τ ∈ C.C_X ∧ P.x ∘ τ ∈ C.C_Z ∧
      P.phase + F2.toPhase ((P.x ∘ τ) ⬝ᵥ (P.z ∘ τ)) = 0 ↔ _
  have hz : P.z ∘ τ ∈ C.C_X ↔ P.z ∈ C.C_Z := by
    rw [hd, comp_comp_self hτ]
  have hdot : (P.x ∘ τ) ⬝ᵥ (P.z ∘ τ) = P.x ⬝ᵥ P.z := by
    simp only [dotProduct, Function.comp_apply]
    exact Equiv.sum_comp τ fun i => P.x i * P.z i
  rw [hz, ← hd, hdot]
  constructor
  · rintro ⟨hzC, hxC, hp⟩
    rw [C.dotProduct_eq_zero hxC hzC, map_zero, add_zero] at hp
    exact ⟨hxC, hzC, hp⟩
  · rintro ⟨hxC, hzC, hp⟩
    exact ⟨hzC, hxC, by rw [hp, C.dotProduct_eq_zero hxC hzC, map_zero, add_zero]⟩

omit hτ in
theorem foldH_ofX (x : ι → F2) :
    (PauliAut.perm τ * PauliAut.transversalH ι) (ofX x) = ofZ (x ∘ τ.symm) := by
  rw [PauliAut.mul_apply, PauliAut.transversalH_ofX, PauliAut.perm_apply]
  ext1 <;> rfl

omit hτ in
theorem foldH_ofZ (z : ι → F2) :
    (PauliAut.perm τ * PauliAut.transversalH ι) (ofZ z) = ofX (z ∘ τ.symm) := by
  rw [PauliAut.mul_apply, PauliAut.transversalH_ofZ, PauliAut.perm_apply]
  ext1 <;> rfl

omit hτ in
omit [DecidableEq ι] in
/-- A CSS code whose `Z`-checks are the `X`-checks read through `τ` has the ZX-duality `τ`. -/
theorem isZXDual_ofCheck {κ : Type*} [Fintype κ] {HX HZ : Matrix κ ι F2} {h : HX * HZᵀ = 0}
    (hτ : ∀ i, τ (τ i) = i) (hHZ : ∀ k j, HZ k j = HX k (τ j)) :
    IsZXDual (CSSCode.ofCheck HX HZ h) τ := by
  intro x
  rw [CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator,
    LinearCode.mem_ofGenerator]
  have hc : ∀ c : κ → F2, c ᵥ* HZ = (c ᵥ* HX) ∘ τ := fun c => by
    funext j
    simp only [vecMul, dotProduct, Function.comp_apply, hHZ]
  refine exists_congr fun c => ?_
  rw [hc]
  constructor
  · rintro rfl
    rfl
  · intro h
    funext j
    simpa [hτ] using congrFun h (τ j)

end FoldTransversal

/-! ### The distance-3 planar surface code -/

namespace FoldTransversal

open Pauli

namespace Surface13

/-- The qubits sit at the sites `(r, c)` of a `5 × 5` grid with `r + c` even, numbered row by
row: `(0,0), (0,2), (0,4), (1,1), (1,3), (2,0), …, (4,4)`. The reflection `(r, c) ↦ (c, r)` in
the diagonal, on these labels. -/
def tauFun : Fin 13 → Fin 13 := ![0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7, 12]

/-- The diagonal reflection, an involution with the five diagonal qubits `0, 3, 6, 9, 12` as
fixed points. -/
def tau : Equiv.Perm (Fin 13) := ⟨tauFun, tauFun, by decide, by decide⟩

theorem tau_tau : ∀ i, tau (tau i) = i := by decide

/-- The `X`-checks, at the sites `(r, c)` with `r` even and `c` odd, on their neighbours. -/
def xSupp : Fin 6 → Finset (Fin 13) :=
  ![{0, 1, 3}, {1, 2, 4}, {3, 5, 6, 8}, {4, 6, 7, 9}, {8, 10, 11}, {9, 11, 12}]

/-- The `X`-check matrix. -/
def HX : Matrix (Fin 6) (Fin 13) F2 := Matrix.of fun k j => if j ∈ xSupp k then 1 else 0

/-- The `Z`-check matrix: the `X`-checks reflected in the diagonal, which are the checks at the
sites with `r` odd and `c` even (`{0, 3, 5}`, `{1, 3, 4, 6}`, `{2, 4, 7}`, `{5, 8, 10}`,
`{6, 8, 9, 11}`, `{7, 9, 12}`). -/
def HZ : Matrix (Fin 6) (Fin 13) F2 := Matrix.of fun k j => HX k (tau j)

theorem HX_mul_HZ_transpose : HX * HZᵀ = 0 := by decide

/-- The `[[13, 1, 3]]` planar surface code. -/
def code : CSSCode (Fin 13) := CSSCode.ofCheck HX HZ HX_mul_HZ_transpose

theorem isZXDual : IsZXDual code tau := isZXDual_ofCheck tau_tau fun _ _ => rfl

/-- `S†` on the diagonal qubits `(1, 1)` and `(3, 3)`, `S` on the other three. -/
def tS : Fin 13 → F2 := fun j => if j = 3 ∨ j = 9 then 1 else 0

theorem foldPhase_row (k : Fin 6) : foldPhase tau tS (HX.row k) = 0 := by
  revert k
  decide

theorem foldPhase_eq_zero : ∀ x ∈ code.C_X, foldPhase tau tS x = 0 :=
  foldPhase_eq_zero_of_span tau_tau isZXDual rfl fun _ ⟨k, hk⟩ => hk ▸ foldPhase_row k

/-- **Fold-`S` on the planar surface code**: `S` and `S†` alternating along the diagonal and `CZ`
across it preserve the code. -/
theorem mapAut_foldS : code.toStabCode.mapAut (foldS tau tau_tau tS) = code.toStabCode :=
  FoldTransversal.mapAut_foldS tau_tau isZXDual foldPhase_eq_zero

/-- **Fold-`H` on the planar surface code.** -/
theorem mapAut_foldH :
    code.toStabCode.mapAut (PauliAut.perm tau * PauliAut.transversalH (Fin 13)) =
      code.toStabCode :=
  FoldTransversal.mapAut_foldH tau_tau isZXDual

/-- The logical `X̄`: `X` on the left column `(0,0), (2,0), (4,0)`. -/
def xBar : Fin 13 → F2 := fun j => if j = 0 ∨ j = 5 ∨ j = 10 then 1 else 0

/-- The logical `Z̄`: `Z` on the top row `(0,0), (0,2), (0,4)`, the reflection of `X̄`. -/
def zBar : Fin 13 → F2 := fun j => if j = 0 ∨ j = 1 ∨ j = 2 then 1 else 0

theorem xBar_mem_dual : xBar ∈ code.C_Z.dual := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem zBar_mem_dual : zBar ∈ code.C_X.dual := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem zBar_dotProduct_xBar : zBar ⬝ᵥ xBar = 1 := by decide

/-- `X̄` and `Z̄` are nontrivial logical operators: they anticommute. -/
theorem xBar_notMem : xBar ∉ code.C_X := fun h => by
  have := LinearCode.mem_dual.1 zBar_mem_dual xBar h
  rw [dotProduct_comm, zBar_dotProduct_xBar] at this
  exact one_ne_zero this

theorem zBar_notMem : zBar ∉ code.C_Z := fun h => by
  have := LinearCode.mem_dual.1 xBar_mem_dual zBar h
  rw [zBar_dotProduct_xBar] at this
  exact one_ne_zero this

theorem xBar_comp_tau : xBar ∘ tau = zBar := by decide

theorem xBar_comp_tau_symm : xBar ∘ tau.symm = zBar := by decide

theorem zBar_comp_tau_symm : zBar ∘ tau.symm = xBar := by decide

/-- **Fold-`S` is the logical `S`**: it maps `X̄` to `Ȳ = i X̄ Z̄` and fixes `Z̄`. -/
theorem foldS_xBar : foldS tau tau_tau tS (ofX xBar) = ⟨xBar, zBar, 1⟩ := by
  rw [foldS_ofX, xBar_comp_tau, show foldPhase tau tS xBar = 1 by decide]

theorem foldS_zBar : foldS tau tau_tau tS (ofZ zBar) = ofZ zBar := foldS_ofZ tau_tau zBar

/-- **Fold-`H` is the logical Hadamard**: it exchanges `X̄` and `Z̄`. -/
theorem foldH_xBar :
    (PauliAut.perm tau * PauliAut.transversalH (Fin 13)) (ofX xBar) = ofZ zBar := by
  rw [foldH_ofX, xBar_comp_tau_symm]

theorem foldH_zBar :
    (PauliAut.perm tau * PauliAut.transversalH (Fin 13)) (ofZ zBar) = ofX xBar := by
  rw [foldH_ofZ, zBar_comp_tau_symm]

/-! #### The circuit -/

/-- Fold-`S` as a circuit of elementary gates: `CZ` across the four mirror pairs, `S` on the
diagonal qubits `0, 6, 12` and `S† = S³` on the diagonal qubits `3, 9`. -/
def foldCircuit : CliffordCircuit (Fin 13) :=
  [.CZ 1 5 (by decide), .CZ 2 10 (by decide), .CZ 4 8 (by decide), .CZ 7 11 (by decide),
    .S 0, .S 6, .S 12, .S 3, .S 3, .S 3, .S 9, .S 9, .S 9]

/-- The circuit acts on the Pauli group as fold-`S`. -/
theorem toPauliAut_foldCircuit :
    CliffordCircuit.toPauliAut foldCircuit = foldS tau tau_tau tS := by
  refine PauliAut.ext_gen (fun j => ?_) fun j => ?_ <;>
    rw [CliffordCircuit.toPauliAut_apply, foldS_apply] <;> revert j <;> decide

/-- **The fold-`S` circuit maps the code space of the planar surface code onto itself.** -/
theorem map_codeSpace_foldCircuit :
    code.toStabCode.codeSpace.map (CliffordCircuit.toMatrix foldCircuit).mulVecLin =
      code.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
    (CliffordCircuit.toPauliAut foldCircuit) fun P => by
      rw [CliffordCircuit.toPauliAut_apply]
      exact CliffordCircuit.toMatrix_mul_toMatrix _ P]
  change (code.toStabCode.mapAut (CliffordCircuit.toPauliAut foldCircuit)).codeSpace = _
  rw [toPauliAut_foldCircuit, mapAut_foldS]

/-- The swap of two qubits as three `CNOT`s. -/
def swapGates (a b : Fin 13) (h : a ≠ b) : CliffordCircuit (Fin 13) :=
  [.CNOT a b h, .CNOT b a h.symm, .CNOT a b h]

/-- Fold-`H` as a circuit: transversal Hadamard, then the four mirror pairs swapped. -/
def foldHCircuit : CliffordCircuit (Fin 13) :=
  (List.finRange 13).map .H ++ swapGates 1 5 (by decide) ++ swapGates 2 10 (by decide) ++
    swapGates 4 8 (by decide) ++ swapGates 7 11 (by decide)

theorem toPauliAut_foldHCircuit :
    CliffordCircuit.toPauliAut foldHCircuit =
      PauliAut.perm tau * PauliAut.transversalH (Fin 13) := by
  refine PauliAut.ext_gen (fun j => ?_) fun j => ?_ <;>
    rw [CliffordCircuit.toPauliAut_apply, PauliAut.mul_apply, PauliAut.perm_apply,
      PauliAut.transversalH_apply] <;> revert j <;> decide

/-- **The fold-`H` circuit maps the code space of the planar surface code onto itself.** -/
theorem map_codeSpace_foldHCircuit :
    code.toStabCode.codeSpace.map (CliffordCircuit.toMatrix foldHCircuit).mulVecLin =
      code.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
    (CliffordCircuit.toPauliAut foldHCircuit) fun P => by
      rw [CliffordCircuit.toPauliAut_apply]
      exact CliffordCircuit.toMatrix_mul_toMatrix _ P]
  change (code.toStabCode.mapAut (CliffordCircuit.toPauliAut foldHCircuit)).codeSpace = _
  rw [toPauliAut_foldHCircuit, mapAut_foldH]

end Surface13

end FoldTransversal
