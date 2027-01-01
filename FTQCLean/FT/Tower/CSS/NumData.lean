/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Encoder
import FTQCLean.FT.Tower.Certificates.Reflect.Cert
import FTQCLean.FT.Tower.Certificates.Reflect.Iso
import FTQCLean.FT.Tower.Certificates.Tableau.Gadgets

/-!
# Numbered copies of the fragments of a CSS code and their kernel checks

The certificate of the fault-free fragments of the gadgets of a CSS code
(`Gadgets.TableauCert0`) is a finite check on numbered copies of the fragments: every fragment of
`CSS.gadgets D` is isomorphic (`Frag.Iso`) to the fragment of an instruction list on numbered
qubits (`Reflect.Num.frag`), and the checks run on bit masks
(`FTQCLean.FT.Tower.Certificates.Reflect.Cert`). This file fixes, once for every CSS code,
everything the checks are made of:

* the numberings (`CSS.Numbering`): the qubits of every gate fragment, then one reference qubit
  per block (`CSS.Numbering.NG`), and the qubits of error correction, then its reference qubit
  (`CSS.Numbering.NE`);
* the initial tableaus as masks, from a list `checks` of generators of `C_X = C_Z` and the support
  `lg` of the logical vector: the stabilizer of every encoded block in the Choi picture (the `X`
  and `Z` checks, and `X^L ⊗ X`, `Z^L ⊗ Z` on the block and its reference qubit) and `Z` on every
  ancilla (`CSS.Numbering.S0m`), and `Z` on every qubit for a preparation
  (`CSS.Numbering.S0f`);
* the inputs as indicators of kernels (`CSS.Numbering.vec_gIn`, `CSS.Numbering.vec_gFresh`,
  `CSS.Numbering.vec_eIn`), from the description of the encoder by the checks
  (`CSS.encV_eq_ite`);
* the descriptions of the outputs: the logical operation run on the reference qubits (gates and
  preparations), the eigenstate of the measured operator with the outcome read from the record
  (measurements), the input itself (error correction);
* the Boolean checks of a kind (`CSS.Numbering.kindOK`) and of error correction
  (`CSS.Numbering.ecOK`): that the initial tableaus fix the inputs, that the listed parities are
  detectors, and that the data found by an elimination over `F₂` certify the factorizations.

**Scope restriction:** CSS codes with one logical qubit, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.1 (CSS codes),
Section 6.4 (the stabilizer formalism and its simulation), Section 13.1 (the gadgets of a CSS
code); Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`
(detectors).

## Main definitions

* `FTQCLean.Tower.CSS.Numbering`: the numbered copies of the fragments.
* `FTQCLean.Tower.CSS.Numbering.kindOK`, `FTQCLean.Tower.CSS.Numbering.ecOK`: the checks.

## Main statements

* `FTQCLean.Tower.CSS.Numbering.fixes_S0`, `FTQCLean.Tower.CSS.Numbering.fixes_S0_prep`,
  `FTQCLean.Tower.CSS.Numbering.fixes_ecS0m`: the initial tableaus fix the inputs.
* `FTQCLean.Tower.CSS.Numbering.sgnBit_eq_zero_of_detOK`: the listed parities vanish on the
  detector-consistent records.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace Frag.Iso

variable {Q : Type}

/-- The identity isomorphism of a fragment. -/
def refl (P : Frag Q) : Frag.Iso P P where
  e := Equiv.refl _
  op_e _ := rfl
  order_e := (List.map_id _).symm

end Frag.Iso

namespace CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-- **Numbered copies of the fragments of the gadgets of a CSS code**: a numbering of the qubits
of every gate fragment below `gBase k` and of error correction below `eBase`, onto an initial
segment, an instruction list on the numbers isomorphic to the fragment, and the lists of the
ancillas. -/
structure Numbering (D : Data) where
  /-- The numbering of the qubits of the gate fragment of a kind. -/
  nG : (k : Kind) → Num (Fin k.arity × D.B ⊕ D.GAnc)
  /-- The number of the qubits of the gate fragment of a kind. -/
  gBase : Kind → ℕ
  nG_lt : ∀ k q, (nG k).ι q < gBase k
  nG_cover : ∀ k, ∀ i < gBase k, (nG k).ι ((nG k).dq i) = i
  /-- The instruction list of the gate fragment of a kind. -/
  gOps : Kind → List RawOp
  valid_g : ∀ k, ∀ o ∈ gOps k, (nG k).Valid o
  /-- The numbered copy of the gate fragment of a kind is isomorphic to it. -/
  isoG : ∀ k, Frag.Iso ((nG k).frag (gOps k) (valid_g k)) (D.gate k)
  /-- The ancillas of a gate fragment. -/
  as : List D.GAnc
  mem_as : ∀ a, a ∈ as
  /-- The numbering of the qubits of error correction. -/
  nE : Num (D.B ⊕ D.EAnc)
  /-- The number of the qubits of error correction. -/
  eBase : ℕ
  nE_lt : ∀ q, nE.ι q < eBase
  nE_cover : ∀ i < eBase, nE.ι (nE.dq i) = i
  /-- The instruction list of error correction. -/
  eOps : List RawOp
  valid_e : ∀ o ∈ eOps, nE.Valid o
  /-- The numbered copy of error correction is isomorphic to it. -/
  isoE : Frag.Iso (nE.frag eOps valid_e) D.ec
  /-- The ancillas of error correction. -/
  es : List D.EAnc
  mem_es : ∀ a, a ∈ es

namespace Numbering

variable {D : Data} (N : Numbering D)

/-! ### Numberings with the reference qubits -/

/-- The numbering of the qubits and the reference qubits of the gate fragment of a kind. -/
def NG (k : Kind) : Num ((Fin k.arity × D.B ⊕ D.GAnc) ⊕ Fin k.arity) :=
  Num.sum (N.nG k) (Num.fin k.arity k.arity_pos) (N.gBase k) (N.nG_lt k)

/-- The numbering of the qubits and the reference qubit of error correction. -/
def NE : Num ((D.B ⊕ D.EAnc) ⊕ Unit) := Num.sum N.nE Num.unit N.eBase N.nE_lt

/-- The numbers of the gate fragment of a kind. -/
def gpos (k : Kind) : List ℕ := List.range (N.gBase k + k.arity)

/-- The numbers of error correction. -/
def epos : List ℕ := List.range (N.eBase + 1)

theorem enum_NG (k : Kind) : Enum (N.NG k) (N.gpos k) := by
  refine enum_range _ _ (fun q => ?_) fun i hi => ?_
  · rcases q with q | j
    · exact lt_of_lt_of_le (N.nG_lt k q) (Nat.le_add_right _ _)
    · change N.gBase k + j.val < _
      have := j.isLt
      omega
  · by_cases h : i < N.gBase k
    · change (N.NG k).ι (if i < N.gBase k then _ else _) = i
      simp only [h, ↓reduceIte]
      exact N.nG_cover k i h
    · change (N.NG k).ι (if i < N.gBase k then _ else _) = i
      simp only [h, ↓reduceIte]
      change N.gBase k + (i - N.gBase k) % k.arity = i
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem enum_NE : Enum N.NE N.epos := by
  refine enum_range _ _ (fun q => ?_) fun i hi => ?_
  · rcases q with q | u
    · exact lt_of_lt_of_le (N.nE_lt q) (Nat.le_add_right _ _)
    · change N.eBase + 0 < _
      omega
  · by_cases h : i < N.eBase
    · change N.NE.ι (if i < N.eBase then _ else _) = i
      simp only [h, ↓reduceIte]
      exact N.nE_cover i h
    · change N.NE.ι (if i < N.eBase then _ else _) = i
      simp only [h, ↓reduceIte]
      change N.eBase + 0 = i
      omega

/-- The numbered copy of the gate fragment of a kind. -/
abbrev nf (k : Kind) : Frag (Fin k.arity × D.B ⊕ D.GAnc) := (N.nG k).frag (N.gOps k) (N.valid_g k)

/-- The numbered copy of error correction. -/
abbrev ef : Frag (D.B ⊕ D.EAnc) := N.nE.frag N.eOps N.valid_e

/-- The qubits of the gate fragment of a kind: the blocks, then the ancillas. -/
def gQs (k : Kind) : List (Fin k.arity × D.B ⊕ D.GAnc) :=
  (List.finRange k.arity).flatMap (fun j => D.bs.map fun b => .inl (j, b)) ++ N.as.map .inr

theorem mem_gQs (k : Kind) (q : Fin k.arity × D.B ⊕ D.GAnc) : q ∈ N.gQs k := by
  rcases q with ⟨j, b⟩ | a
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_finRange _,
      List.mem_map.2 ⟨b, D.mem b, rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨a, N.mem_as a, rfl⟩)

/-- The numbers of the ancillas of the gate fragment of a kind. -/
def gAncN (k : Kind) : List ℕ := N.as.map fun a => (N.nG k).ι (.inr a)

/-- The numbers of the qubits of the gate fragment of a kind. -/
def gQN (k : Kind) : List ℕ := (N.gQs k).map (N.nG k).ι

/-- The numbers of the ancillas of error correction. -/
def eAncN : List ℕ := N.es.map fun a => N.nE.ι (.inr a)

/-- The length of the instruction list of the gate fragment of a kind. -/
abbrev len (k : Kind) : ℕ := (N.gOps k).length

/-! ### Masks -/

variable (checks : List (List D.B)) (lg : List D.B)

/-- The masked operator `Z` on a qubit. -/
def zMq {Q' : Type} [Fintype Q'] [DecidableEq Q'] (M : Num Q') (q : Q') : MP :=
  ⟨0, 2 ^ M.ι q, 0, []⟩

/-- The stabilizer of one encoded block with qubits `blk` and reference qubit `r`, as masks: the
`X` and the `Z` checks, and the logical `X` and `Z` times their reference operators. -/
def stabM {Q' : Type} [Fintype Q'] [DecidableEq Q'] (M : Num Q') (blk : D.B → Q') (r : Q') :
    List MP :=
  checks.map (fun ch => (⟨maskQ M (ch.map blk), 0, 0, []⟩ : MP)) ++
    checks.map (fun ch => (⟨0, maskQ M (ch.map blk), 0, []⟩ : MP)) ++
    [⟨maskQ M (lg.map blk ++ [r]), 0, 0, []⟩, ⟨0, maskQ M (lg.map blk ++ [r]), 0, []⟩]

/-- The stabilizer of the encoded input of the gate fragment of a kind, as masks. -/
def S0m (k : Kind) : List MP :=
  (List.finRange k.arity).flatMap (fun j =>
      stabM checks lg (N.NG k) (fun b => .inl (.inl (j, b))) (.inr j)) ++
    N.as.map (fun a => zMq (N.NG k) (.inl (.inr a)))

/-- The stabilizer of the fresh input of a preparation, as masks: `Z` on every qubit. -/
def S0f (k : Kind) : List MP :=
  (N.gQs k).map (fun q => zMq (N.NG k) (.inl q)) ++
    (List.finRange k.arity).map (fun j => zMq (N.NG k) (.inr j))

/-- The initial tableau of the gate fragment of a kind, as masks. -/
def S0 : Kind → List MP
  | .prep0 => N.S0f .prep0
  | .prepPlus => N.S0f .prepPlus
  | k => N.S0m checks lg k

/-- The initial tableau of error correction, as masks. -/
def ecS0m : List MP :=
  stabM checks lg N.NE (fun b => .inl (.inl b)) (.inr ()) ++
    N.es.map (fun a => zMq N.NE (.inl (.inr a)))

/-! ### The inputs as indicators -/

/-- The checks of the encoded input of the gate fragment of a kind. -/
def HG (k : Kind) : List ℕ :=
  encH (N.NG k) (fun j (b : D.B) => .inl (j, b)) Sum.inr checks lg N.as (List.finRange k.arity)

/-- The checks of a fresh block: every qubit. -/
def frChecks (D : Data) : List (List D.B) := D.bs.map ([·])

/-- The checks of the fresh input of a preparation. -/
def HF (k : Kind) : List ℕ :=
  encH (N.NG k) (fun j (b : D.B) => .inl (j, b)) Sum.inr (frChecks D) [] N.as
    (List.finRange k.arity)

/-- The checks of the input of the gate fragment of a kind. -/
def HIn : Kind → List ℕ
  | .prep0 => N.HF .prep0
  | .prepPlus => N.HF .prepPlus
  | k => N.HG checks lg k

/-- The checks of the input of error correction. -/
def HE : List ℕ :=
  encH N.NE (fun (_ : Unit) (b : D.B) => .inl b) Sum.inr checks lg N.es [()]

omit N in
theorem freshEnc_eq_ite (y : D.B → F2) (w : F2) : freshEnc D.B y w =
    if (∀ ch ∈ frChecks D, (ch.map y).sum = 0) ∧ (([] : List D.B).map y).sum + w = 0 then 1
      else 0 := by
  unfold freshEnc
  refine if_congr ?_ rfl rfl
  simp only [frChecks, List.forall_mem_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, zero_add]
  exact and_congr ⟨fun h b _ => by rw [h]; rfl, fun h => funext fun b => h b (D.mem b)⟩ Iff.rfl

variable {C : CSSCode D.B} {L : D.B → F2}

theorem vec_gIn (hc : ∀ y w, y + w • L ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0) (k : Kind) :
    Tableau.vec (encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
      (fun _ => CSS.enc C L 0)) =
      kerInd (N.NG k) (N.HG checks lg k) (encNorm C ^ k.arity) := by
  rw [enc_zero]
  have h := vec_encLoc_eq_kerInd (N.NG k) (fun j (b : D.B) => .inl (j, b)) Sum.inr (encV C L)
    checks lg (encNorm C) (encV_eq_ite checks lg hc) N.as N.mem_as (List.finRange k.arity)
    List.mem_finRange
  rw [Fintype.card_fin] at h
  exact h

theorem vec_gFresh (k : Kind) :
    Tableau.vec (encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
      (fun _ => freshEnc D.B)) =
      kerInd (N.NG k) (N.HF k) 1 := by
  have h := vec_encLoc_eq_kerInd (N.NG k) (fun j (b : D.B) => .inl (j, b)) Sum.inr
    (freshEnc D.B) (frChecks D) [] 1 (freshEnc_eq_ite) N.as N.mem_as (List.finRange k.arity)
    List.mem_finRange
  rw [one_pow] at h
  exact h

theorem vec_eIn (hc : ∀ y w, y + w • L ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0) :
    Tableau.vec (encLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc)) Sum.inr
      (fun _ => CSS.enc C L 0)) =
      kerInd N.NE (N.HE checks lg) (encNorm C) := by
  rw [enc_zero]
  have h := vec_encLoc_eq_kerInd N.NE (fun (_ : Unit) (b : D.B) => .inl b) Sum.inr (encV C L)
    checks lg (encNorm C) (encV_eq_ite checks lg hc) N.es N.mem_es [()]
    (fun _ => List.mem_singleton_self _)
  rw [Fintype.card_unit, pow_one] at h
  exact h

/-! ### The checks -/

/-- The check that the masks `S` fix the indicator of the checks `H`. -/
def indOK (pos H : List ℕ) (S : List MP) : Bool := S.all fun m => indCheck pos H m (indSearch H m)

/-- The mirrored run of the gate fragment of a kind from its initial tableau. -/
def runG (k : Kind) : List MP := runM (N.gpos k) (N.gOps k) 0 (N.S0 checks lg k)

/-- The mirrored run of error correction from its initial tableau. -/
def runE : List MP := runM N.epos N.eOps 0 (N.ecS0m checks lg)

/-- The check that the parities at the positions `ds` are detectors of the gate fragment of a
kind. -/
def detOK (k : Kind) (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck (N.gpos k) (N.runG checks lg k) d (detSearch (N.runG checks lg k) d)

/-- The check that the parities at the positions `ds` are detectors of error correction. -/
def ecDetOK (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck N.epos (N.runE checks lg) d (detSearch (N.runE checks lg) d)

/-- The positions of the outcomes of a transversal measurement read by the checks. -/
def synPos : List (List ℕ) := checks.map (·.map D.bs.idxOf)

/-- The positions of the outcomes of a transversal measurement read by the logical operator. -/
def readPos : List ℕ := lg.map D.bs.idxOf

/-- The description of the output of a gate that neither prepares nor measures, as masks: the
logical gate run on the reference qubits. -/
def gateTm (k : Kind) : List MP :=
  (runM (N.gpos k) [refOp k (N.gBase k)] (N.len k) (N.S0 checks lg k)).map (stripM (N.len k))

/-- The logical preparation on the reference qubit followed by a measurement of `Z` with
outcome `0`, as raw instructions. -/
def prepL (k : Kind) : List RawOp := [refOp k (N.gBase k), ⟨.measZ, N.gBase k, N.gBase k⟩]

/-- The description of the output of a preparation, as masks: the logical preparation run on the
reference qubit of the input with frame `0`. -/
def prepTm (k : Kind) : List MP :=
  (runM (N.gpos k) (N.prepL k) (N.len k) (N.S0m checks lg k)).map (stripM (N.len k))

/-- The description of the reference qubit of the output of a measurement: the eigenstate of the
measured operator with the outcome read from the record. -/
def measLast (k : Kind) : MP :=
  match k with
  | .measX => ⟨2 ^ N.gBase k, 0, 0, readPos lg⟩
  | _ => ⟨0, 2 ^ N.gBase k, 0, readPos lg⟩

/-- The description of the output of a measurement, as masks: every qubit of the fragment is `0`
and the reference qubit is in the eigenstate of the measured operator. -/
def measTm (k : Kind) : List MP :=
  (N.gQs k).map (fun q => zMq (N.NG k) (.inl q)) ++ [N.measLast lg k]

/-- The base configuration of the output of a measurement with outcome `m`. -/
def measCm (k : Kind) (m : F2) : ℕ :=
  match k with
  | .measZ => if m = 0 then 0 else 2 ^ N.gBase k
  | _ => 0

/-- The check of the factorization of the gate fragment of a kind through the description `Tm`
of its output, along the ancilla numbers `anc`, with the base configuration `cm`. -/
def certOK (k : Kind) (anc : List ℕ) (Tm : List MP) (cm : ℕ) : Bool :=
  checkCert (N.gpos k) anc (N.runG checks lg k) Tm cm
    (search (N.gpos k) anc (N.runG checks lg k) Tm)

/-- **The checks of the gate fragment of a kind**: the initial tableau fixes the input, the
parities `ds` are detectors, and the factorization of the fragment through its output. -/
def kindOK (dZero dPlus : List (List ℕ)) : Kind → Bool
  | .prep0 => indOK (N.gpos .prep0) (N.HF .prep0) (N.S0 checks lg .prep0) &&
      indOK (N.gpos .prep0) (N.HG checks lg .prep0) (N.S0m checks lg .prep0) &&
      N.detOK checks lg .prep0 dZero &&
      N.certOK checks lg .prep0 (N.gAncN .prep0) (N.prepTm checks lg .prep0) 0
  | .prepPlus => indOK (N.gpos .prepPlus) (N.HF .prepPlus) (N.S0 checks lg .prepPlus) &&
      indOK (N.gpos .prepPlus) (N.HG checks lg .prepPlus) (N.S0m checks lg .prepPlus) &&
      N.detOK checks lg .prepPlus dPlus &&
      N.certOK checks lg .prepPlus (N.gAncN .prepPlus) (N.prepTm checks lg .prepPlus) 0
  | .measZ => indOK (N.gpos .measZ) (N.HG checks lg .measZ) (N.S0 checks lg .measZ) &&
      N.detOK checks lg .measZ (synPos checks) &&
      N.certOK checks lg .measZ (N.gQN .measZ) (N.measTm lg .measZ) (N.measCm .measZ 0) &&
      N.certOK checks lg .measZ (N.gQN .measZ) (N.measTm lg .measZ) (N.measCm .measZ 1)
  | .measX => indOK (N.gpos .measX) (N.HG checks lg .measX) (N.S0 checks lg .measX) &&
      N.detOK checks lg .measX (synPos checks) &&
      N.certOK checks lg .measX (N.gQN .measX) (N.measTm lg .measX) (N.measCm .measX 0)
  | k => indOK (N.gpos k) (N.HG checks lg k) (N.S0 checks lg k) &&
      N.certOK checks lg k (N.gAncN k) (N.gateTm checks lg k) 0

/-- **The checks of error correction**: the initial tableau fixes the input, the parities `ds`
are detectors, and the factorization through the input. -/
def ecOK (ds : List (List ℕ)) : Bool :=
  indOK N.epos (N.HE checks lg) (N.ecS0m checks lg) && N.ecDetOK checks lg ds &&
    checkCert N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg) 0
      (search N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg))

end Numbering

end CSS

end FTQCLean.Tower
