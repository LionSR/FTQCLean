/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Gadgets
import FTQCLean.FT.Tower.Gadgets.FrameReduction

/-!
# The logical frame action of the gadgets of a self-dual CSS code

For a self-dual CSS code `C` (`C_X = C_Z`) on the block `B` with one logical qubit, the logical
coordinates of a Pauli frame of a block are its commutation bits with the logical operators
`Z̄ = Z^L` and `X̄ = X^L` of one vector `L ∈ C_X^⊥` (`CSS.lxOf L`, `CSS.lzOf L`): the products
`x ⬝ L` and `z ⬝ L` of its two parts with `L`. They vanish on the stabilizer space because
`L ∈ C_X^⊥ = C_Z^⊥`.

The targets of the preparations are the stabilizer spaces of `|0̄⟩` and `|+̄⟩`
(`CSS.zeroSpace`, `CSS.plusSpace`): for `|0̄⟩` the frames with `X` part in `C_X` and `Z` part in
`C_X^⊥` (the `Z`-type stabilizers and the logical `Z̄`), and the conjugate for `|+̄⟩`
(Gottesman, Section 5.1).

The logical action of the gadgets (`Gadgets.IsFrameLogical`) is then proved once
(`CSS.isFrameLogical`) from code-level conditions: `L ∈ C_X^⊥`, the exponent `m` of the
transversal phase gate `S ^ m` is odd (on frames `S ^ m` acts as `S` exactly when `m` is odd),
and the decoders read the logical bit `x ⬝ L` of a string of the normalizer. The distance of
the code is not part of the logical action.

**Scope restriction:** self-dual CSS codes with one logical qubit described by one vector `L`
for both logical operators, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.1 (CSS codes
and their logical operators), Table 6.1 and Section 6.4 (transversal gates on Pauli frames),
Definition 10.8 and Section 13.1.

## Main definitions

* `FTQCLean.Tower.CSS.lxOf`, `FTQCLean.Tower.CSS.lzOf`: the logical coordinates.
* `FTQCLean.Tower.CSS.zeroSpace`, `FTQCLean.Tower.CSS.plusSpace`, `FTQCLean.Tower.CSS.prepT`:
  the targets of the preparations.

## Main statements

* `FTQCLean.Tower.CSS.isFrameLogical`: the logical action of the gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.CSS

open Frag

variable {B : Type} [Fintype B]

/-! ### Logical coordinates -/

/-- The product with a vector `L`, as a linear functional. -/
def dotL (L : B → F2) : (B → F2) →ₗ[F2] F2 where
  toFun u := u ⬝ᵥ L
  map_add' u v := add_dotProduct u v L
  map_smul' c u := smul_dotProduct c u L

/-- **The logical `X` coordinate** of a frame: the product of its `X` part with `L`, its
commutation bit with `Z̄ = Z^L`. -/
def lxOf (L : B → F2) : Symp B F2 →ₗ[F2] F2 := (dotL L).comp Symp.x

/-- **The logical `Z` coordinate** of a frame: the product of its `Z` part with `L`, its
commutation bit with `X̄ = X^L`. -/
def lzOf (L : B → F2) : Symp B F2 →ₗ[F2] F2 := (dotL L).comp Symp.z

/-! ### Targets of the preparations -/

variable (C : CSSCode B)

/-- **The stabilizer space of `|0̄⟩`**: `X` part in `C_X`, `Z` part in `C_X^⊥`. -/
def zeroSpace : Submodule F2 (Symp B F2) := C.C_X.comap Symp.x ⊓ C.C_X.dual.comap Symp.z

/-- **The stabilizer space of `|+̄⟩`**: `X` part in `C_Z^⊥`, `Z` part in `C_Z`. -/
def plusSpace : Submodule F2 (Symp B F2) := C.C_Z.dual.comap Symp.x ⊓ C.C_Z.comap Symp.z

/-- **The targets of the preparations**: the stabilizer spaces of `|0̄⟩` and `|+̄⟩` on the block,
and the stabilizer space of the code for the other kinds. -/
def prepT (k : Kind) : Submodule F2 (Symp (Fin k.arity × B) F2) :=
  match k with
  | .prep0 => blockHat 1 (zeroSpace C)
  | .prepPlus => blockHat 1 (plusSpace C)
  | k => blockHat k.arity C.toStabCode.hat

theorem mem_zeroSpace {v : Symp B F2} :
    v ∈ zeroSpace C ↔ Symp.x v ∈ C.C_X ∧ Symp.z v ∈ C.C_X.dual := Submodule.mem_inf

theorem mem_plusSpace {v : Symp B F2} :
    v ∈ plusSpace C ↔ Symp.x v ∈ C.C_Z.dual ∧ Symp.z v ∈ C.C_Z := Submodule.mem_inf

variable {C}

theorem le_dual_X (hC : C.IsSelfDual) : C.C_X ≤ C.C_X.dual := by
  have h := C.orth
  rwa [← hC] at h

theorem hat_le_zeroSpace (hC : C.IsSelfDual) : C.toStabCode.hat ≤ zeroSpace C := fun v hv => by
  rw [CSSCode.mem_hat_toStabCode] at hv
  rw [mem_zeroSpace]
  exact ⟨hv.1, le_dual_X hC (hC ▸ hv.2)⟩

theorem hat_le_plusSpace (hC : C.IsSelfDual) : C.toStabCode.hat ≤ plusSpace C := fun v hv => by
  rw [CSSCode.mem_hat_toStabCode] at hv
  rw [mem_plusSpace]
  refine ⟨?_, hv.2⟩
  rw [← hC]
  exact le_dual_X hC hv.1

theorem zeroSpace_le_dual : zeroSpace C ≤ Symp.dual C.toStabCode.hat :=
  fun v hv => by
  rw [mem_zeroSpace] at hv
  rw [CSSCode.mem_dual_hat_toStabCode]
  exact ⟨C.orth hv.1, hv.2⟩

theorem plusSpace_le_dual (hC : C.IsSelfDual) : plusSpace C ≤ Symp.dual C.toStabCode.hat :=
  fun v hv => by
  rw [mem_plusSpace] at hv
  rw [CSSCode.mem_dual_hat_toStabCode]
  refine ⟨hv.1, ?_⟩
  rw [hC]
  exact C.orth (hC ▸ hv.2)

/-! ### The logical action -/

theorem dotL_eq_zero {L : B → F2} (hL : L ∈ C.C_X.dual) {c : B → F2} (hc : c ∈ C.C_X) :
    dotL L c = 0 :=
  LinearCode.mem_dual.1 hL c hc

variable (D : Data)

theorem logFrame_colAct (L : D.B → F2) (hS : (D.sPow : F2) = 1) (k : Kind) (hm : ¬k.IsMeas)
    (hp : ¬k.IsPrep) (m : Symp (Fin k.arity × D.B) F2) :
    logFrame (lxOf L) (lzOf L) (colAct (colCircuit D.sPow k) m) =
      (Op.loc k).act (logFrame (lxOf L) (lzOf L) m) := by
  funext s
  cases k
  case H =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, blockFrame_colAct_H, Op.act, Op.loc, hAct, lxOf, lzOf]
  case S =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, blockFrame_colAct_S, Op.act, Op.loc, sAct, lxOf, lzOf, hS]
  case cnot =>
    rcases s with j | j <;> fin_cases j <;>
      simp [logFrame, blockFrame_colAct_cnot, Op.act, Op.loc, Symp.cnotAct, lxOf, lzOf, Fin.ext_iff]
  case wait =>
    rw [colAct_colCircuit_of_trivial (by simp)]
    rfl
  all_goals first | exact absurd trivial hm | exact absurd trivial hp

variable {D} {C : CSSCode D.B}

/-- **The logical action of the gadgets of a self-dual CSS code** (Gottesman, Definition 10.8,
Table 6.1, Section 13.1), with the logical coordinates `CSS.lxOf L` and `CSS.lzOf L` of a vector
`L ∈ C_X^⊥`, the columnwise action of the transversal gates, the targets `CSS.prepT C`, and the
readout of the measurements as ideal outcome: from the oddness of the exponent of the
transversal phase gate and the decoders reading `x ⬝ L` on the normalizer. The distance of the
code is not needed here; it is a separate hypothesis of the threshold theorem.

**Scope restriction:** self-dual CSS codes, as for `CSS.gadgets`. -/
theorem isFrameLogical (hC : C.IsSelfDual) (L : D.B → F2)
    (hL : L ∈ C.C_X.dual) (hS : (D.sPow : F2) = 1)
    (hZ : ∀ l ∈ C.C_Z.dual, D.decZ l = dotL L l) (hX : ∀ l ∈ C.C_X.dual, D.decX l = dotL L l) :
    (gadgets D).IsFrameLogical C.toStabCode.hat
      (fun k => ⇑(colAct (B := D.B) (colCircuit D.sPow k))) (prepT C)
      (fun k ρ l => (gadgets D).readout k l ρ) (lxOf L) (lzOf L) where
  iso := C.toStabCode.hat_le_dual
  lx_eq_zero v hv := dotL_eq_zero hL (CSSCode.mem_hat_toStabCode.1 hv).1
  lz_eq_zero v hv := dotL_eq_zero hL (hC ▸ (CSSCode.mem_hat_toStabCode.1 hv).2)
  w_dual k _ _ m hm := mem_dual_blockHat.2 fun j =>
    colAct_mem_dual_hat C hC D.sPow k m (mem_dual_blockHat.1 hm) j
  w_logical k hm hp m _ := logFrame_colAct D L hS k hm hp m
  T_ge k hk := by
    cases k
    case prep0 => exact blockHat_mono (hat_le_zeroSpace hC)
    case prepPlus => exact blockHat_mono (hat_le_plusSpace hC)
    all_goals exact absurd hk id
  T_le k hk := by
    cases k
    case prep0 =>
      exact fun v hv => mem_dual_blockHat.2 fun j => zeroSpace_le_dual (mem_blockHat.1 hv j)
    case prepPlus =>
      exact fun v hv => mem_dual_blockHat.2 fun j => plusSpace_le_dual hC (mem_blockHat.1 hv j)
    all_goals exact absurd hk id
  T_logical k hk m hm := by
    cases k
    case prep0 =>
      refine ⟨logFrame (lxOf L) (lzOf L) m, ?_, rfl⟩
      funext j
      exact dotL_eq_zero hL ((mem_zeroSpace C).1 (mem_blockHat.1 hm j)).1
    case prepPlus =>
      refine ⟨Symp.mk (Symp.z (logFrame (lxOf L) (lzOf L) m))
        (Symp.x (logFrame (lxOf L) (lzOf L) m)), ?_, ?_⟩
      · funext j
        exact dotL_eq_zero hL (hC ▸ ((mem_plusSpace C).1 (mem_blockHat.1 hm j)).2)
      · funext s
        rcases s with j | j <;> fin_cases j <;> simp [Op.act, Op.loc, hAct] <;> rfl
    all_goals exact absurd hk id
  ideal_logical k hk m hm := by
    have h := CSSCode.mem_dual_hat_toStabCode.1 (mem_dual_blockHat.1 hm ⟨0, k.arity_pos⟩)
    change D.dec k (D.str k 0 + D.part k (blockFrame m ⟨0, k.arity_pos⟩)) = _
    rw [map_zero, zero_add]
    cases k <;> try exact absurd hk id
    · exact hZ _ h.1
    · exact hX _ h.2

end CSS

end FTQCLean.Tower
