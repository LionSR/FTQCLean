/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.MeasProof

/-!
# The tracking rules of the concrete gadgets

The classical rules of the concrete gadgets for the Steane code track Pauli frames
(`Gadgets.IsTracked`, Gottesman, Section 10.2 and Definition 10.8; Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3). Each rule reads a record as the record of the tracked frame plus the
physical error, so it is frame-aware by construction. Tracking from the frame `0` is additive at
the records with trivial syndromes:

* for a preparation, the records whose two verification blocks have class `0`
  (`Concrete.recR`): the correction depends on the record only through these two classes;
* for a measurement, the records whose outcome string has syndrome `0`: the Hamming decoder
  depends on the string only through its syndrome, and the parity is additive;
* for the other gates, every record: their rule from `0` is `0`;
* for error correction, the records whose five classes vanish up to the parities of the two
  syndrome blocks, which the decoder ignores (`Concrete.recEC`).

These are the largest sets of the form described: a record whose verification classes agree but
do not vanish, or whose syndrome classes do not vanish, changes the comparisons made by the
decoder, so that tracking from it is not additive.

## Main statements

* `FTQCLean.Tower.Concrete.steane_isTracked`: the tracking rules track Pauli frames.
* `FTQCLean.Tower.Concrete.steane_isFT`: the concrete gadgets are fault tolerant.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

/-! ### The records with trivial syndromes -/

/-- **The records of the gate fragments with trivial syndromes**: the verification classes of a
preparation vanish, the syndrome of the outcome string of a measurement vanishes, and every
record of the other gates. -/
def recR : (k : Kind) → Set ((gateFrag k).Loc → F2)
  | .prep0 => {ρ | cls (strG .prep0 ρ 55) = 0 ∧ cls (strG .prep0 ρ 69) = 0}
  | .prepPlus => {ρ | cls (strG .prepPlus ρ 55) = 0 ∧ cls (strG .prepPlus ρ 69) = 0}
  | .measZ => {ρ | cls (strG .measZ ρ 0) % 8 = 0}
  | .measX => {ρ | cls (strG .measX ρ 0) % 8 = 0}
  | _ => Set.univ

/-- **The records of error correction with trivial syndromes**: the syndromes of the two
syndrome blocks and the classes of the three verification blocks vanish. -/
def recEC : Set (Fin ecOps.length → F2) :=
  {ρ | cls (strV ρ 53) % 8 = 0 ∧ cls (strV ρ 39) = 0 ∧ cls (strV ρ 143) % 8 = 0 ∧
    cls (strV ρ 99) = 0 ∧ cls (strV ρ 129) = 0}

/-! ### The gate rules -/

theorem gateTrack_zero (k : Kind) (ρ : (gateFrag k).Loc → F2) :
    gateTrack k 0 ρ = prepCorr k ρ := by
  unfold gateTrack
  rw [Concrete.extendInl_zero, frag_outFrame_zero, frag_flipIn_zero, restrictInl_zero, zero_add,
    add_zero]

theorem prepCorr_congr (k : Kind) {ρ ρ' : (gateFrag k).Loc → F2}
    (h : checkCorr k ρ = checkCorr k ρ') : prepCorr k ρ = prepCorr k ρ' := by
  cases k <;> simp only [prepCorr, h]

theorem checkCorr_congr (k : Kind) {ρ ρ' : (gateFrag k).Loc → F2}
    (h55 : cls (strG k ρ 55) = cls (strG k ρ' 55)) (h69 : cls (strG k ρ 69) = cls (strG k ρ' 69)) :
    checkCorr k ρ = checkCorr k ρ' := by
  unfold checkCorr; rw [h55, h69]

theorem prepCorr_add_of (k : Kind) (s₀ δ : (gateFrag k).Loc → F2) (h55 : cls (strG k s₀ 55) = 0)
    (h69 : cls (strG k s₀ 69) = 0) :
    prepCorr k (s₀ + δ) = prepCorr k s₀ + prepCorr k δ := by
  rw [prepCorr_congr k (checkCorr_congr k (ρ' := δ) (by rw [strG_add, cls_add, h55, Nat.zero_xor])
    (by rw [strG_add, cls_add, h69, Nat.zero_xor])),
    prepCorr_congr k (checkCorr_congr k (ρ' := 0) (by rw [h55, strG_zero, cls_zero])
      (by rw [h69, strG_zero, cls_zero])), prepCorr_zero, zero_add]

theorem prepCorr_add (k : Kind) (s₀ : (gateFrag k).Loc → F2) (hs : s₀ ∈ recR k)
    (δ : (gateFrag k).Loc → F2) : prepCorr k (s₀ + δ) = prepCorr k s₀ + prepCorr k δ := by
  cases k
  case prep0 => exact prepCorr_add_of _ s₀ δ hs.1 hs.2
  case prepPlus => exact prepCorr_add_of _ s₀ δ hs.1 hs.2
  all_goals exact (add_zero 0).symm

/-! ### The readout -/

theorem readout_frame (k : Kind) (hk : k.IsMeas) (f : Symp (Fin k.arity × Fin 7) F2)
    (r : (gateFrag k).Loc → F2) :
    readout k f r = readout k 0 (r + (gateFrag k).flipIn (extendInl f) 0) := by
  rw [readout_eq k hk, readout_eq k hk, meas_flip k hk, strG_add, strG_measFlip k hk,
    blockFrame_zero, map_zero, add_zero]

theorem cls_strG_of_mem_recR (k : Kind) (hk : k.IsMeas) {s₀ : (gateFrag k).Loc → F2}
    (hs : s₀ ∈ recR k) : cls (strG k s₀ 0) % 8 = 0 := by
  cases k <;> first | exact absurd hk id | exact hs

theorem readout_add (k : Kind) (hk : k.IsMeas) (s₀ : (gateFrag k).Loc → F2) (hs : s₀ ∈ recR k)
    (δ : (gateFrag k).Loc → F2) : readout k 0 (s₀ + δ) = readout k 0 s₀ + readout k 0 δ := by
  simp only [readout_eq k hk, blockFrame_zero, map_zero, add_zero, logicalValue_eq, strG_add,
    cls_add]
  exact lvN_xor _ _ (cls_lt _) (cls_strG_of_mem_recR k hk hs) (cls_lt _)

/-! ### The error-correction rule -/

theorem ecT_congr {ρ ρ' : Fin ecOps.length → F2} (h53 : cls (strV ρ 53) % 8 = cls (strV ρ' 53) % 8)
    (h39 : cls (strV ρ 39) = cls (strV ρ' 39))
    (h143 : cls (strV ρ 143) % 8 = cls (strV ρ' 143) % 8)
    (h99 : cls (strV ρ 99) = cls (strV ρ' 99)) (h129 : cls (strV ρ 129) = cls (strV ρ' 129)) :
    ecT ρ = ecT ρ' := by
  unfold ecT
  rw [← ecCorr_mod (cls (strV ρ 53)), ← ecCorr_mod (cls (strV ρ' 53)), h53, h39, h143, h99, h129]

theorem ecT_zero : ecT 0 = 0 := by
  unfold ecT; simp only [strV_zero, cls_zero]; decide +kernel

theorem ecT_add {s₀ : Fin ecOps.length → F2} (hs : s₀ ∈ recEC) (δ : Fin ecOps.length → F2) :
    ecT (s₀ + δ) = ecT s₀ + ecT δ := by
  obtain ⟨h53, h39, h143, h99, h129⟩ := hs
  have hm : ∀ start, cls (strV s₀ start) % 8 = 0 →
      cls (strV (s₀ + δ) start) % 8 = cls (strV δ start) % 8 := fun start h => by
    rw [strV_add, cls_add, xor_mod_eight _ _ (cls_lt _) (cls_lt _), h, Nat.zero_xor]
  have he : ∀ start, cls (strV s₀ start) = 0 →
      cls (strV (s₀ + δ) start) = cls (strV δ start) := fun start h => by
    rw [strV_add, cls_add, h, Nat.zero_xor]
  rw [ecT_congr (hm 53 h53) (he 39 h39) (hm 143 h143) (he 99 h99) (he 129 h129),
    ecT_congr (ρ' := 0) (by rw [h53, strV_zero, cls_zero]) (by rw [h39, strV_zero, cls_zero])
      (by rw [h143, strV_zero, cls_zero]) (by rw [h99, strV_zero, cls_zero])
      (by rw [h129, strV_zero, cls_zero]), ecT_zero, zero_add]

/-! ### Tracking -/

/-- **The tracking rules of the concrete gadgets track Pauli frames**, with the records of
trivial syndromes `Concrete.recR` and `Concrete.recEC`. -/
theorem steane_isTracked : steane.IsTracked recR recEC where
  track_frame k f r := by
    change gateTrack k f r = restrictInl ((gateFrag k).outFrame (extendInl f) 0) +
      gateTrack k 0 (r + (gateFrag k).flipIn (extendInl f) 0)
    rw [gateTrack_zero]; rfl
  track_add k s₀ hs δ := by
    change gateTrack k 0 (s₀ + δ) = gateTrack k 0 s₀ + gateTrack k 0 δ
    rw [gateTrack_zero, gateTrack_zero, gateTrack_zero]
    exact prepCorr_add k s₀ hs δ
  ecTrack_frame f r := by
    change ecTrack f r = restrictInl (ecFrag.outFrame (extendInl f) 0) +
      ecTrack 0 (r + ecFrag.flipIn (extendInl f) 0)
    rw [(ec_input f).1, (ec_input f).2, ecTrack_zero]; rfl
  ecTrack_add s₀ hs δ := by
    change ecTrack 0 (s₀ + δ) = ecTrack 0 s₀ + ecTrack 0 δ
    rw [ecTrack_zero, ecTrack_zero, ecTrack_zero]
    exact ecT_add hs δ
  readout_frame k hk f r := readout_frame k hk f r
  readout_add k hk s₀ hs δ := readout_add k hk s₀ hs δ

/-! ### Fault tolerance -/

/-- **The concrete gadgets for the Steane code are fault tolerant** for the stabilizer space
`Concrete.V` of the Steane code, the logical action `Concrete.wAct` of the gates, the targets
`Concrete.prepT` of the preparations and the ideal outcome `Concrete.ideal` of the
measurements: ECRP and ECCP of error correction, block-wise GPP and GCP of the gates, PPP and
PCP of the preparations and MCP of the measurements on the record `0`, all for `t = 1`
(Gottesman, Definitions 10.10–10.18). -/
theorem steane_isFT : steane.IsFT V wAct prepT ideal where
  ec := steane_ec
  gate := steane_gate
  prep := steane_prep
  meas := steane_meas

end FTQCLean.Tower.Concrete
