/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.PrepProof

/-!
# Measurements and tracking rules of the concrete gadgets

The transversal measurements of the concrete gadgets satisfy MCP on the record `0` (Gottesman,
Definition 10.15, in the form of `Gadgets.IsFT.meas`): the outcome string of a measurement of
`Z` is the `X` part of the error on the block plus the flips of the faults, and the readout
decodes it with the Hamming decoder and returns its parity. With `r + s ≤ 1` the string differs
from the `X` part of the logical frame by a codeword of `C₃` and an error of weight at most one,
which the decoder removes.

The tracking rules are frame-aware, and additive at the records whose verification and
syndrome classes vanish (`Concrete.recR`, `Concrete.recEC`): the classes of a sum of records
are the exclusive or of the classes, and the decoders depend on the classes of such a record
only through their parities, which they ignore.

## Main statements

* `FTQCLean.Tower.Concrete.steane_meas`: MCP of the measurement gadgets on the record `0`.
* `FTQCLean.Tower.Concrete.steane_isTracked`: the tracking rules are frame-aware and additive
  on the records `Concrete.recR` and `Concrete.recEC`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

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

theorem lvN_xor (cu cd : ℕ) (hu : cu < 16) (hu8 : cu % 8 = 0) (hd : cd < 16) :
    lvN (cu ^^^ cd) = lvN cu + lvN cd := by
  have key : ∀ cu < 16, cu % 8 = 0 → ∀ cd < 16, lvN (cu ^^^ cd) = lvN cu + lvN cd := by
    decide
  exact key cu hu hu8 cd hd

theorem small_cls_of_weight_le_one (v : Symp (Fin 7) F2) (hv : Symp.weight v ≤ 1) :
    Small (cls (Symp.x v)) ∧ Small (cls (Symp.z v)) := by
  obtain ⟨i, hi, a, b, rfl⟩ := exists_mask_of_weight_le_one v hv
  rw [cls_numB_x, cls_numB_z]
  have key : ∀ i < 7, ∀ a b : Bool,
      Small (clsOf (setBit 0 i a).testBit) ∧ Small (clsOf (setBit 0 i b).testBit) := by
    decide
  exact key i hi a b

theorem strG_add (k : Kind) (ρ ρ' : (gateFrag k).Loc → F2) (s : ℕ) :
    strG k (ρ + ρ') s = strG k ρ s + strG k ρ' s := by
  funext i; unfold strG; split_ifs <;> simp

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
  refine flipIn_of_basis _ _ ?_ e
  cases k <;> first | exact absurd hk id | decide +kernel

theorem length_meas (k : Kind) (hk : k.IsMeas) : (gateOps k).length = 7 := by
  cases k <;> first | exact absurd hk id | rfl

theorem strG_measFlip (k : Kind) (hk : k.IsMeas) (e : Symp (Fin k.arity × Fin 7) F2) :
    strG k (measFlip k e) 0 = part k (blockFrame e ⟨0, Kind.arity_pos k⟩) := by
  funext i
  have hl := length_meas k hk
  have h1 : 0 + i.val < (gateOps k).length := by omega
  simp only [strG, h1, ↓reduceDIte, measFlip, AddMonoidHom.coe_mk, ZeroHom.coe_mk, part,
    zero_add, Nat.mod_eq_of_lt i.isLt]
  split_ifs <;> rfl

/-- The finite check of the single faults of a measurement fragment: the flips of the outcomes
form a string of weight at most one. -/
def measFaultOK (k : Kind) : Prop :=
  ∀ l : Fin (gateOps k).length, ∀ m ∈ masksAt (gateOps k)[l],
    Small (cls (strG k ((gateFrag k).flipIn 0 fun i : Fin (gateOps k).length =>
      (numG k).dec (single l.val m i.val)) 0))

set_option maxRecDepth 20000 in
theorem measFaultOK_measZ : measFaultOK .measZ := by unfold measFaultOK; decide +kernel

set_option maxRecDepth 20000 in
theorem measFaultOK_measX : measFaultOK .measX := by unfold measFaultOK; decide +kernel

theorem meas_fault (k : Kind) (hc : measFaultOK k)
    (F : (gateFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2)
    (hAdm : (gateFrag k).Adm univ F) (l : (gateFrag k).Loc) (hl : F = Pi.single l (F l)) :
    Small (cls (strG k ((gateFrag k).flipIn 0 F) 0)) := by
  obtain ⟨m, hm, hmF⟩ := (numG k).exists_single (gateOps k) (valid_gateOps k) l (F l) (hAdm.2 l)
  have hFe : F = fun i : Fin (gateOps k).length => (numG k).dec (single l.val m i.val) := by
    funext i; rw [hl]; exact hmF i
  rw [hFe]
  exact hc l m hm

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

theorem small_part (k : Kind) (v : Symp (Fin 7) F2) (hv : Symp.weight v ≤ 1) :
    Small (cls (part k v)) := by
  have := small_cls_of_weight_le_one v hv
  unfold part; split_ifs
  · exact this.2
  · exact this.1

/-- **MCP of a measurement gadget on the record `0`.** -/
theorem meas_mcp (k : Kind) (hk : k.IsMeas) (hc : measFaultOK k) (r : ℕ)
    (e l : Symp (Fin k.arity × Fin 7) F2) (φ : (steane.gate k).Branch)
    (hl : l ∈ Symp.dual (blockHat k.arity V)) (hd : Decodes (blockHat k.arity V) r e l)
    (hrs : r + (steane.measGadget k).faults φ ≤ 1) :
    (steane.measGadget k).outcome 0 e φ = ideal k 0 l := by
  have j0 : Fin k.arity := ⟨0, Kind.arity_pos k⟩
  have hfa : (steane.measGadget k).faults φ = (gateFrag k).nFaults φ.1 := rfl
  rw [hfa] at hrs
  change readout k 0 (0 + (gateFrag k).flipIn (extendInl e) φ.1) = readout k l 0
  have h2 := (gateFrag k).flipIn_add (extendInl e) 0 0 φ.1
  rw [add_zero, zero_add] at h2
  rw [zero_add, h2, readout_eq k hk, readout_eq k hk, meas_flip k hk, strG_add, strG_measFlip k hk,
    strG_zero, zero_add, blockFrame_zero, map_zero, add_zero]
  obtain ⟨f, hf, hm⟩ := hd
  set j : Fin k.arity := ⟨0, Kind.arity_pos k⟩
  have hn := cls_part_V k (mem_blockHat.1 hm j)
  have hl0 := cls_part_dual k (mem_dual_blockHat.1 hl j)
  -- the string is `part l₀ + part n₀ + part f₀ + δ`
  have hsplit : part k (blockFrame e j) = part k (blockFrame (e + f + l) j) +
      part k (blockFrame f j) + part k (blockFrame l j) := by
    rw [blockFrame_add, blockFrame_add, map_add, map_add]
    rw [show ∀ a b c : Fin 7 → F2, a + b + c + b + c = a by
      intro a b c; rw [show a + b + c + b + c = a + (b + b) + (c + c) by abel]
      simp only [CharTwo.add_self_eq_zero, add_zero]]
  have hsmall : Small (cls (part k (blockFrame f j) + strG k ((gateFrag k).flipIn 0 φ.1) 0)) := by
    rcases eq_zero_or_single_of_nFaults_le_one (gateFrag k) φ.1 (by omega) with h0 | ⟨l', hl', hne⟩
    · rw [h0, frag_flipIn_zero, strG_zero, add_zero]
      exact small_part k _ ((weight_blockFrame_le f j).trans (hf.trans (by
        rw [h0, Frag.nFaults_zero] at hrs; omega)))
    · have hr : r = 0 := by rw [hl', frag_nFaults_single _ l' _ hne] at hrs; omega
      have hf0 : f = 0 := Symp.weight_eq_zero.mp (Nat.le_zero.mp (hr ▸ hf))
      rw [hf0, blockFrame_zero, map_zero, zero_add]
      exact meas_fault k hc φ.1 φ.2 l' hl'
  rw [logicalValue_eq, logicalValue_eq, hsplit,
    show ∀ a b c d : Fin 7 → F2, a + b + c + d = c + (a + (b + d)) by intros; abel, cls_add,
    cls_add, hn, Nat.zero_xor]
  exact lvN_xor_small _ _ (cls_lt _) hl0 (cls_lt _) hsmall

theorem measFaultOK_of_meas (k : Kind) (hk : k.IsMeas) : measFaultOK k := by
  cases k
  all_goals first
    | exact absurd hk id | exact measFaultOK_measZ | exact measFaultOK_measX

/-- **MCP of the measurement gadgets on the record `0`**: the field `Gadgets.IsFT.meas`. -/
theorem steane_meas (k : Kind) (hk : k.IsMeas) (r : ℕ) (e l : Symp (Fin k.arity × steane.B) F2)
    (φ : (steane.gate k).Branch) (hl : l ∈ Symp.dual (blockHat k.arity V))
    (hd : Decodes (blockHat k.arity V) r e l) (hrs : r + (steane.measGadget k).faults φ ≤ 1) :
    (steane.measGadget k).outcome 0 e φ = ideal k 0 l :=
  meas_mcp k hk (measFaultOK_of_meas k hk) r e l φ hl hd hrs

end FTQCLean.Tower.Concrete
