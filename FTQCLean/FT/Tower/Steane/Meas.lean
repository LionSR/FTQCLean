/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Prep
import FTQCLean.FT.Tower.Measurement

/-!
# Measurements of the gadgets of the Steane code

The transversal measurements of the gadgets of the Steane code satisfy MCP on the record `0`
(Gottesman, Definition 10.15, in the form of `Gadgets.IsFT.meas`): the outcome string of a
measurement of `Z` is the `X` part of the error on the block plus the flips of the faults, and
the readout decodes it with the Hamming decoder and returns its parity. With `r + s ≤ 1` the
string differs from the `X` part of the logical frame by a codeword of `C₃` and an error of
weight at most one, which the decoder removes. This is the generic statement
`Gadgets.meas_of_decoder`; the instance supplies the decoder identities (finite checks on the
classes of words) and the check that a single fault flips at most one outcome
(`Steane.meas_single`, by the kernel on the masks of every location); the generic statement is
applied through the certificate `Steane.steaneCertificate`.

## Main statements

* `FTQCLean.Tower.Steane.readout_eq`: the readout decodes the string of outcomes.
* `FTQCLean.Tower.Steane.meas_single`: a single fault flips at most one outcome.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The logical value of a string -/

/-- The logical value of a string from its class. -/
def lvN (c : ℕ) : F2 := b2f ((c ^^^ clsOf (decN c).testBit).testBit 3)

theorem logicalValue_eq (w : Fin 7 → F2) : logicalValue w = lvN (cls w) := rfl

/-- The classes of the strings of weight at most one. -/
def Small (c : ℕ) : Prop := c = 0 ∨ 9 ≤ c

instance (c : ℕ) : Decidable (Small c) := by unfold Small; infer_instance

theorem lvN_xor_small (cu cd : ℕ) (hu : cu < 16) (hu8 : cu % 8 = 0) (hd : cd < 16)
    (hs : Small cd) : lvN (cu ^^^ cd) = lvN cu := by
  have key : ∀ cu < 16, cu % 8 = 0 → ∀ cd < 16, Small cd → lvN (cu ^^^ cd) = lvN cu := by
    decide
  exact key cu hu hu8 cd hd hs

theorem strG_add (k : Kind) (ρ ρ' : (gateFrag k).Loc → F2) (s : ℕ) :
    strG k (ρ + ρ') s = strG k ρ s + strG k ρ' s := by
  funext i
  by_cases h : s + i.val < (gateOps k).length
  · simp only [strG, h, dite_true, Pi.add_apply]; rfl
  · simp [strG, h]

@[simp] theorem strG_zero (k : Kind) (s : ℕ) : strG k 0 s = 0 := by
  funext i; unfold strG; split_ifs <;> rfl

/-! ### The measurement fragments -/

/-- The measured part of a frame: `X` for `measZ`, `Z` for `measX`. -/
def part (k : Kind) : Symp (Fin 7) F2 →ₗ[F2] (Fin 7 → F2) :=
  if k = .measX then Symp.z else Symp.x

/-- The flips of the outcomes of a measurement fragment caused by an input frame. -/
def measFlip (k : Kind) : Symp (Fin k.arity × Fin 7) F2 →+ ((gateFrag k).Loc → F2) where
  toFun e m := if k = .measX then e (.inr (⟨0, Kind.arity_pos k⟩, ⟨m.val % 7, by omega⟩))
    else e (.inl (⟨0, Kind.arity_pos k⟩, ⟨m.val % 7, by omega⟩))
  map_zero' := by funext m; split_ifs <;> rfl
  map_add' a b := by funext m; split_ifs <;> rfl

set_option maxRecDepth 20000 in
theorem meas_flip (k : Kind) (hk : k.IsMeas) (e : Symp (Fin k.arity × Fin 7) F2) :
    (gateFrag k).flipIn (extendInl e) 0 = measFlip k e := by
  refine Frag.flipIn_of_basis _ _ ?_ e
  cases k <;> first | exact absurd hk id | decide +kernel

theorem length_meas (k : Kind) (hk : k.IsMeas) : (gateOps k).length = 7 := by
  cases k <;> first | exact absurd hk id | rfl

theorem strG_measFlip (k : Kind) (hk : k.IsMeas) (e : Symp (Fin k.arity × Fin 7) F2) :
    strG k (measFlip k e) 0 = part k (blockFrame e ⟨0, Kind.arity_pos k⟩) := by
  funext i
  have hl := length_meas k hk
  have h1 : i.val < (gateOps k).length := by omega
  simp only [strG, zero_add, h1, ↓reduceDIte, measFlip, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    part, Nat.mod_eq_of_lt i.isLt]
  split_ifs <;> rfl

theorem readout_eq (k : Kind) (hk : k.IsMeas) (f : Symp (Fin k.arity × Fin 7) F2)
    (ρ : (gateFrag k).Loc → F2) :
    readout k f ρ = logicalValue (strG k ρ 0 + part k (blockFrame f ⟨0, Kind.arity_pos k⟩)) := by
  cases k <;> first | exact absurd hk id | rfl

theorem cls_part_V (k : Kind) {v : Symp (Fin 7) F2} (hv : v ∈ V) : cls (part k v) = 0 := by
  rw [mem_V_iff] at hv
  unfold part; split_ifs
  · exact hv.2
  · exact hv.1

theorem cls_part_dual (k : Kind) {v : Symp (Fin 7) F2} (hv : v ∈ Symp.dual V) :
    cls (part k v) % 8 = 0 := by
  rw [mem_dualV_iff] at hv
  unfold part; split_ifs
  · exact hv.2
  · exact hv.1

/-! ### The decoder -/

/-- The outcomes of the seven measurements of a gate fragment from `s` on, as an additive map. -/
def strGHom (k : Kind) (s : ℕ) : ((gateFrag k).Loc → F2) →+ (Fin 7 → F2) where
  toFun ρ := strG k ρ s
  map_zero' := strG_zero k s
  map_add' ρ ρ' := strG_add k ρ ρ' s

theorem small_of_hammingNorm_le_one :
    ∀ d : Fin 7 → F2, hammingNorm d ≤ 1 → Small (cls d) := by decide +kernel

theorem hammingNorm_part_le (k : Kind) (v : Symp (Fin 7) F2) :
    hammingNorm (part k v) ≤ Symp.weight v := by
  unfold part; split_ifs
  · exact hammingNorm_z_le v
  · exact hammingNorm_x_le v

/-- The decoder ignores the measured parts of the stabilizer space. -/
theorem logicalValue_part_add (k : Kind) {n : Symp (Fin 7) F2} (hn : n ∈ V) (u : Fin 7 → F2) :
    logicalValue (part k n + u) = logicalValue u := by
  rw [logicalValue_eq, logicalValue_eq, cls_add, cls_part_V k hn, Nat.zero_xor]

/-- The decoder corrects one error on the measured part of a logical frame. -/
theorem logicalValue_part_add_small (k : Kind) {l : Symp (Fin 7) F2} (hl : l ∈ Symp.dual V)
    (d : Fin 7 → F2) (hd : hammingNorm d ≤ 1) :
    logicalValue (part k l + d) = logicalValue (part k l) := by
  rw [logicalValue_eq, logicalValue_eq, cls_add]
  exact lvN_xor_small _ _ (cls_lt _) (cls_part_dual k hl) (cls_lt _)
    (small_of_hammingNorm_le_one d hd)

/-- The finite check of the single faults of a measurement fragment: they flip at most one
outcome. -/
def measFaultOK (k : Kind) : Prop :=
  ∀ l : Fin (gateOps k).length, ∀ m ∈ masksAt (gateOps k)[l],
    hammingNorm (strG k ((gateFrag k).flipIn 0 fun i : Fin (gateOps k).length =>
      (numG k).dec (single l.val m i.val)) 0) ≤ 1

set_option maxRecDepth 20000 in
theorem measFaultOK_of_meas (k : Kind) (hk : k.IsMeas) : measFaultOK k := by
  unfold measFaultOK
  cases k <;> first | exact absurd hk id | decide +kernel

/-- **A single fault of a measurement fragment flips at most one outcome**, from the finite
check on the masks of every location (`Reflect.Num.forall_single_of_masks`). -/
theorem meas_single (k : Kind) (hk : k.IsMeas) (l : (gateFrag k).Loc)
    (p : Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2) (_ : p ≠ 0)
    (hs : Symp.support p ⊆ ((gateFrag k).op l).support) :
    hammingNorm (strG k ((gateFrag k).flipIn 0 (Pi.single l p)) 0) ≤ 1 :=
  (numG k).forall_single_of_masks (gateOps k) (valid_gateOps k)
    (Pr := fun F => hammingNorm (strG k ((gateFrag k).flipIn 0 F) 0) ≤ 1)
    (measFaultOK_of_meas k hk) l p hs

end FTQCLean.Tower.Steane
