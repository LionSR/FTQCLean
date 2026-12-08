/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Action
import FTQCLean.FT.Tower.Certificate
import FTQCLean.FT.Tower.WellFormedTransversal

/-!
# Gadgets of a self-dual CSS code

The gadgets of one level of encoding in a self-dual CSS code `C` on the block `B`
(`CSS.gadgets`): the wait, `H`, `S ^ m`, `CNOT` and the measurements of `Z` and `X` are the
columnwise fragments of their column circuits (`CSS.colCircuit`), the measurements read by a
classical decoder of the string of outcomes; the preparations of `|0̄⟩` and `|+̄⟩` and error
correction are code-specific fragments, with their classical rules, supplied by an instance
(`CSS.Data`).

Every field of a certificate (`Gadgets.Certificate`) that concerns the transversal fragments is
proved here once, for every such code (`CSS.certificate`):

* transversality, the rule tracking no frame from a record, the fault-free action (the columnwise
  action `Frag.colAct`), and the preservation of the stabilizer space and of the normalizer
  (`CSS.colAct_mem_hat`, `CSS.colAct_mem_dual_hat`; this is where self-duality enters, for `H`
  and `S`);
* the measurements: the readout decodes the string plus the measured part of the frame, the
  fault-free fragment reads the measured part of its input, the measured part has no more
  nonzero entries than the weight, and a single fault flips at most one outcome;
* well-formedness of the transversal fragments (`Frag.qubitWF_columnwise_inr`,
  `Frag.pairwise_columnwise_data`).

What remains for an instance (`CSS.Checks`) is code-specific: the decoders of the measurements
(two identities each, finite checks on the code: the decoder ignores the stabilizers and
corrects one error), well-formedness of the preparation and error-correction fragments, and
the fields of a certificate that concern these fragments or the logical action
(`ec_*`, `prep`, `frameLogical`, `tracked`, `cert`).

**Scope restriction:** self-dual CSS codes (`C_X = C_Z`), so that `H` is transversal; `t = 1`
(the decoders correct one error), as for `Gadgets.Certificate`. Whether the transversal `S ^ m`
is the logical phase gate (for instance `m = 3` on a doubly even code such as the Steane code) is
part of the logical action, `frameLogical` and `cert`, and is left to the instance.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.1 (CSS
codes), Section 6.4 (transversal gates), Definitions 10.10–10.18 and Section 13.1 (gadgets of the
Steane code: transversal gates and measurements with a classical decoder); Theorem 10.4.

## Main definitions

* `FTQCLean.Tower.CSS.Data`: the code-specific fragments and classical rules.
* `FTQCLean.Tower.CSS.gadgets`: the gadgets.
* `FTQCLean.Tower.CSS.Checks`: the code-specific part of a certificate.
* `FTQCLean.Tower.CSS.certificate`: the certificate of the gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The code-specific data of the gadgets of a CSS code**: the block, its positions in
order, the ancillas, the exponent of the transversal phase gate, the preparation fragments of
`|0̄⟩` and `|+̄⟩` with their rules, the error-correction fragment with its rule, and the decoders
of the measurements of `Z` and `X` (functions of the string of outcomes). -/
structure Data where
  /-- The qubits of one block. -/
  B : Type
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  /-- The positions of the block, in the order of the transversal fragments. -/
  bs : List B
  nodup : bs.Nodup
  mem : ∀ b, b ∈ bs
  /-- The ancillas of a gate fragment. -/
  GAnc : Type
  [fintypeGAnc : Fintype GAnc]
  [decEqGAnc : DecidableEq GAnc]
  /-- The ancillas of error correction. -/
  EAnc : Type
  [fintypeEAnc : Fintype EAnc]
  [decEqEAnc : DecidableEq EAnc]
  /-- The exponent `m` of the transversal phase gate `S ^ m`. -/
  sPow : ℕ
  /-- The preparation of `|0̄⟩`. -/
  prepZero : Frag (Fin 1 × B ⊕ GAnc)
  /-- The preparation of `|+̄⟩`. -/
  prepPlus : Frag (Fin 1 × B ⊕ GAnc)
  /-- The rule of the preparation of `|0̄⟩`. -/
  trackZero : Symp (Fin 1 × B) F2 → (prepZero.Loc → F2) → Symp (Fin 1 × B) F2
  /-- The rule of the preparation of `|+̄⟩`. -/
  trackPlus : Symp (Fin 1 × B) F2 → (prepPlus.Loc → F2) → Symp (Fin 1 × B) F2
  /-- The error-correction fragment. -/
  ec : Frag (B ⊕ EAnc)
  /-- The rule of error correction. -/
  ecTrack : Symp B F2 → (ec.Loc → F2) → Symp B F2
  /-- The decoder of a measurement of `Z`: the logical outcome from the string of outcomes. -/
  decZ : (B → F2) → F2
  /-- The decoder of a measurement of `X`. -/
  decX : (B → F2) → F2

namespace Data

attribute [instance] fintypeB decEqB fintypeGAnc decEqGAnc fintypeEAnc decEqEAnc

variable (D : Data)

/-- The columnwise fragment of a kind. -/
abbrev colFrag (k : Kind) : Frag (Fin k.arity × D.B ⊕ D.GAnc) :=
  Frag.columnwise D.GAnc D.bs D.nodup D.mem (colCircuit D.sPow k)

/-- The gate fragment of a kind: the preparation fragments, and the columnwise fragment of the
other kinds. -/
def gate : (k : Kind) → Frag (Fin k.arity × D.B ⊕ D.GAnc)
  | .prep0 => D.prepZero
  | .prepPlus => D.prepPlus
  | .wait => D.colFrag .wait
  | .H => D.colFrag .H
  | .S => D.colFrag .S
  | .cnot => D.colFrag .cnot
  | .measZ => D.colFrag .measZ
  | .measX => D.colFrag .measX

/-- The string of outcomes of a columnwise measurement: the outcome at every position. -/
def measStr (k : Kind) (hk : k.IsMeas) : ((D.colFrag k).Loc → F2) →+ (D.B → F2) where
  toFun ρ b := ρ (b, ⟨0, by cases k <;> first | exact absurd hk id | exact Nat.zero_lt_one⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The string of outcomes of a measurement fragment (`0` for the other kinds). -/
def str : (k : Kind) → ((D.gate k).Loc → F2) →+ (D.B → F2)
  | .measZ => D.measStr .measZ trivial
  | .measX => D.measStr .measX trivial
  | .prep0 => 0
  | .prepPlus => 0
  | .wait => 0
  | .H => 0
  | .S => 0
  | .cnot => 0

/-- The measured part of a frame: `X` for a measurement of `Z`, `Z` for a measurement of `X`. -/
def part (k : Kind) : Symp D.B F2 →+ (D.B → F2) :=
  if k = .measX then (Symp.z : Symp D.B F2 →ₗ[F2] _).toAddMonoidHom
  else (Symp.x : Symp D.B F2 →ₗ[F2] _).toAddMonoidHom

/-- The decoder of a kind. -/
def dec (k : Kind) : (D.B → F2) → F2 := if k = .measX then D.decX else D.decZ

/-- The rule of a gate fragment: the rules of the preparations, and the columnwise action of the
circuit of the other kinds (the propagated frame; no record enters). -/
def track : (k : Kind) → Symp (Fin k.arity × D.B) F2 → ((D.gate k).Loc → F2) →
    Symp (Fin k.arity × D.B) F2
  | .prep0 => D.trackZero
  | .prepPlus => D.trackPlus
  | .wait => fun f _ => colAct (colCircuit D.sPow .wait) f
  | .H => fun f _ => colAct (colCircuit D.sPow .H) f
  | .S => fun f _ => colAct (colCircuit D.sPow .S) f
  | .cnot => fun f _ => colAct (colCircuit D.sPow .cnot) f
  | .measZ => fun f _ => colAct (colCircuit D.sPow .measZ) f
  | .measX => fun f _ => colAct (colCircuit D.sPow .measX) f

/-- The readout of a measurement: the decoder applied to the string of outcomes plus the measured
part of the tracked frame of its block. -/
def readout (k : Kind) (f : Symp (Fin k.arity × D.B) F2) (ρ : (D.gate k).Loc → F2) : F2 :=
  D.dec k (D.str k ρ + D.part k (blockFrame f ⟨0, k.arity_pos⟩))

end Data

/-- **The gadgets of a CSS code** (Gottesman, Section 13.1): transversal gates and measurements,
and the preparation and error-correction fragments of the instance. -/
def gadgets (D : Data) : Gadgets where
  B := D.B
  GAnc := D.GAnc
  EAnc := D.EAnc
  gate := D.gate
  ec := D.ec
  track := D.track
  ecTrack := D.ecTrack
  readout := D.readout

variable (D : Data)

/-! ### The transversal gate fragments -/

theorem gate_transversal (k : Kind) (hm : ¬k.IsMeas) (hp : ¬k.IsPrep) :
    ((gadgets D).gate k).IsTransversal := by
  cases k <;> first | exact absurd trivial hm | exact absurd trivial hp |
    exact Frag.isTransversal_columnwise (hnd := D.nodup) (hmem := D.mem)

theorem gate_track (k : Kind) (hm : ¬k.IsMeas) (hp : ¬k.IsPrep)
    (r : ((gadgets D).gate k).Loc → F2) :
    (gadgets D).track k 0 r = 0 := by
  cases k <;> first | exact absurd trivial hm | exact absurd trivial hp |
    exact map_zero (colAct (B := D.B) (colCircuit D.sPow _))

theorem gate_action (k : Kind) (hm : ¬k.IsMeas) (hp : ¬k.IsPrep)
    (e : Symp (Fin k.arity × D.B) F2) :
    restrictInl (((gadgets D).gate k).outFrame (extendInl e) 0) =
      colAct (colCircuit D.sPow k) e := by
  cases k <;> first | exact absurd trivial hm | exact absurd trivial hp |
    exact Frag.restrictInl_columnwise_outFrame (hnd := D.nodup) (hmem := D.mem) e

/-! ### The measurements -/

theorem meas_read (k : Kind) (_ : k.IsMeas) (f : Symp (Fin k.arity × D.B) F2)
    (ρ : ((gadgets D).gate k).Loc → F2) :
    (gadgets D).readout k f ρ =
      D.dec k (D.str k ρ + D.part k (blockFrame f ⟨0, k.arity_pos⟩)) := rfl

theorem meas_flip (k : Kind) (hk : k.IsMeas) (e : Symp (Fin k.arity × D.B) F2) :
    D.str k (((gadgets D).gate k).flipIn (extendInl e) 0) =
      D.part k (blockFrame e ⟨0, k.arity_pos⟩) := by
  cases k <;> try exact absurd hk id
  · funext b
    exact Frag.flipIn_columnwise_of_meas (hnd := D.nodup) (hmem := D.mem)
      (by simp [colCircuit, Op.loc, Kind.IsMeas]) (extendInl e)
      ((b, ⟨0, Nat.zero_lt_one⟩) : (D.colFrag .measZ).Loc)
  · funext b
    exact Frag.flipIn_columnwise_of_meas (hnd := D.nodup) (hmem := D.mem)
      (by simp [colCircuit, Op.loc, Kind.IsMeas]) (extendInl e)
      ((b, ⟨0, Nat.zero_lt_one⟩) : (D.colFrag .measX).Loc)

theorem part_le (k : Kind) (v : Symp D.B F2) : hammingNorm (D.part k v) ≤ Symp.weight v := by
  unfold Data.part; split_ifs
  · exact hammingNorm_z_le v
  · exact hammingNorm_x_le v

theorem meas_single (k : Kind) (hk : k.IsMeas) (l : ((gadgets D).gate k).Loc) (p) (_ : p ≠ 0)
    (hp : Symp.support p ⊆ (((gadgets D).gate k).op l).support) :
    hammingNorm (D.str k (((gadgets D).gate k).flipIn 0 (Pi.single l p))) ≤ 1 := by
  cases k <;> try exact absurd hk id
  all_goals
    refine (Finset.card_le_card (t := {l.1}) fun b hb => ?_).trans (Finset.card_singleton _).le
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_singleton]
    by_contra hne
    exact hb.2 (Frag.flipIn_columnwise_single_eq_zero (hnd := D.nodup) (hmem := D.mem) l
      (b, ⟨0, Nat.zero_lt_one⟩) hne p hp)

variable (C : CSSCode D.B)

theorem dec_V (k : Kind) (hk : k.IsMeas)
    (hZ : ∀ c ∈ C.C_X, ∀ u, D.decZ (c + u) = D.decZ u)
    (hX : ∀ c ∈ C.C_Z, ∀ u, D.decX (c + u) = D.decX u)
    (n : Symp D.B F2) (hn : n ∈ C.toStabCode.hat) (u : D.B → F2) :
    D.dec k (D.part k n + u) = D.dec k u := by
  have hn' := CSSCode.mem_hat_toStabCode.1 hn
  cases k <;> try exact absurd hk id
  · exact hZ _ hn'.1 u
  · exact hX _ hn'.2 u

theorem dec_dual (k : Kind) (hk : k.IsMeas)
    (hZ : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decZ (l + d) = D.decZ l)
    (hX : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decX (l + d) = D.decX l)
    (l : Symp D.B F2) (hl : l ∈ Symp.dual C.toStabCode.hat) (d : D.B → F2)
    (hd : hammingNorm d ≤ 1) : D.dec k (D.part k l + d) = D.dec k (D.part k l) := by
  have hl' := CSSCode.mem_dual_hat_toStabCode.1 hl
  cases k <;> try exact absurd hk id
  · exact hZ _ hl'.1 d hd
  · exact hX _ hl'.2 d hd

/-! ### Well-formedness -/

theorem colCircuit_pairwise (k : Kind) :
    (colCircuit D.sPow k).Pairwise fun o o' => Kind.MayPrecede o.kind o'.kind := by
  cases k <;> simp only [colCircuit, List.pairwise_singleton, List.Pairwise.nil]
  exact List.pairwise_replicate.2 (Or.inr ⟨id, id⟩)

theorem not_prep_colCircuit (k : Kind) : ∀ o ∈ colCircuit D.sPow k, ¬o.kind.IsPrep := by
  cases k <;> simp [colCircuit, Op.loc, Kind.IsPrep]

theorem not_meas_colCircuit (k : Kind) (hk : ¬k.IsMeas) :
    ∀ o ∈ colCircuit D.sPow k, ¬o.kind.IsMeas := by
  cases k <;> simp [colCircuit, Op.loc, Kind.IsMeas] at hk ⊢

theorem colFrag_data (k : Kind) (x : Fin k.arity × D.B) :
    (D.colFrag k).order.Pairwise fun l l' => .inl x ∈ ((D.colFrag k).op l).support →
      .inl x ∈ ((D.colFrag k).op l').support →
        Kind.MayPrecede ((D.colFrag k).op l).kind ((D.colFrag k).op l').kind :=
  Frag.pairwise_columnwise_data (colCircuit_pairwise D k) x

/-- **Well-formedness of the gadgets of a CSS code**, from the well-formedness of the preparation
and error-correction fragments. -/
theorem isWellFormed (h0 : D.prepZero.PrepWF) (hP : D.prepPlus.PrepWF) (hE : D.ec.ECWF) :
    (gadgets D).IsWellFormed where
  gate_anc k a := by
    cases k
    · exact h0.anc a
    · exact hP.anc a
    all_goals exact Frag.qubitWF_columnwise_inr (hnd := D.nodup) (hmem := D.mem) a
  ec_anc := hE.anc
  gate_data k x := by
    cases k
    · exact h0.data x
    · exact hP.data x
    all_goals exact colFrag_data D _ x
  gate_prep k hk x := by
    cases k
    · exact h0.first x
    · exact hP.first x
    all_goals exact absurd hk id
  gate_not_prep k hk l x _ := by
    cases k
    · exact absurd trivial hk
    · exact absurd trivial hk
    all_goals exact not_prep_colCircuit D _ _ (List.getElem_mem _)
  gate_not_meas k hk l x hx := by
    cases k
    · exact h0.not_meas l x hx
    · exact hP.not_meas l x hx
    all_goals first | exact absurd trivial hk |
      exact not_meas_colCircuit D _ hk _ (List.getElem_mem _)
  ec_data := hE.data

/-! ### The certificate -/

/-- **The code-specific part of a certificate of the gadgets of a CSS code `C`**: the frames
left by the preparations, the logical operators, the records on which the rules are additive,
well-formedness of the preparation and error-correction fragments, the decoders (they ignore the
stabilizers and correct one error), and the fields of `Gadgets.Certificate` on error correction,
the preparations, the logical action and the fault-free fragments, with the stabilizer space
`V = C.toStabCode.hat` and the columnwise action of the column circuits.

**Scope restriction:** `t = 1`, as for `Gadgets.Certificate`. -/
structure Checks (D : Data) (C : CSSCode D.B) where
  /-- The frames left by a preparation without faults. -/
  T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × D.B) F2)
  /-- The logical `X` operator. -/
  lx : Symp D.B F2 →ₗ[F2] F2
  /-- The logical `Z` operator. -/
  lz : Symp D.B F2 →ₗ[F2] F2
  /-- The records of the gate fragments on which the rules are additive. -/
  R : (k : Kind) → Set (((gadgets D).gate k).Loc → F2)
  /-- The records of the error-correction fragment on which its rule is additive. -/
  Rec : Set ((gadgets D).ec.Loc → F2)
  /-- Well-formedness of the preparation of `|0̄⟩`. -/
  prepZeroWF : D.prepZero.PrepWF
  /-- Well-formedness of the preparation of `|+̄⟩`. -/
  prepPlusWF : D.prepPlus.PrepWF
  /-- Well-formedness of error correction. -/
  ecWF : D.ec.ECWF
  /-- The decoder of `Z` ignores the `X`-stabilizers. -/
  decZ_V : ∀ c ∈ C.C_X, ∀ u, D.decZ (c + u) = D.decZ u
  /-- The decoder of `X` ignores the `Z`-stabilizers. -/
  decX_V : ∀ c ∈ C.C_Z, ∀ u, D.decX (c + u) = D.decX u
  /-- The decoder of `Z` corrects one error on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects one error on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decX (l + d) = D.decX l
  /-- Error correction leaves its input unchanged without faults. -/
  ec_in : ∀ e, restrictInl ((gadgets D).ec.outFrame (extendInl e) 0) = e
  /-- The rule of error correction does not see the flip of an element of the normalizer. -/
  ec_shift : ∀ n ∈ Symp.dual C.toStabCode.hat, ∀ ρ,
    (gadgets D).ecTrack 0 ((gadgets D).ec.flipIn (extendInl n) 0 + ρ) = (gadgets D).ecTrack 0 ρ
  /-- The index type of the syndrome representatives. -/
  S : Type
  /-- The syndrome representatives. -/
  rep : S → Symp D.B F2
  /-- Every error is a representative up to the normalizer. -/
  rep_spec : ∀ e, ∃ s, e + rep s ∈ Symp.dual C.toStabCode.hat
  /-- ECRP without fault, on the representatives. -/
  ec_rp0 : ∀ s, PassesFilter C.toStabCode.hat 0
    ((gadgets D).ec.ecOut ((gadgets D).ecTrack 0) (rep s) 0)
  /-- ECRP with one fault, on the representatives. -/
  ec_rp1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ ((gadgets D).ec.op l).support →
    PassesFilter C.toStabCode.hat 1
      ((gadgets D).ec.ecOut ((gadgets D).ecTrack 0) (rep s) (Pi.single l p))
  /-- ECCP without fault, on the errors of weight at most one. -/
  ec_cp0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧
    (gadgets D).ec.ecOut ((gadgets D).ecTrack 0) f 0 + g ∈ C.toStabCode.hat
  /-- ECCP with one fault and no input error. -/
  ec_cp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((gadgets D).ec.op l).support → ∃ g,
    Symp.weight g ≤ 1 ∧
      (gadgets D).ec.ecOut ((gadgets D).ecTrack 0) 0 (Pi.single l p) + g ∈ C.toStabCode.hat
  /-- PPP and PCP of the preparations. -/
  prep : ∀ k, k.IsPrep → ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) 1 ∧
    ((gadgets D).prepGadget k).IsPCP (T k) 1
  /-- The logical action of the gadgets. -/
  frameLogical : (gadgets D).IsFrameLogical C.toStabCode.hat
    (fun k => ⇑(colAct (B := D.B) (colCircuit D.sPow k))) T
    (fun k ρ l => (gadgets D).readout k l ρ) lx lz
  /-- The rules track Pauli frames on the records `R` and `Rec`. -/
  tracked : (gadgets D).IsTracked R Rec
  /-- The certificates of the fault-free fragments at frame `0`. -/
  cert : (gadgets D).TableauCert0
  /-- The detector-consistent records of the gate fragments lie in `R`. -/
  cert_R : ∀ k, cert.R k ⊆ R k
  /-- The detector-consistent records of the error-correction fragment lie in `Rec`. -/
  cert_Rec : cert.Rec ⊆ Rec

/-- **The certificate of the gadgets of a self-dual CSS code** (Gottesman, Theorem 10.4 with
Section 6.4 and Section 13.1): every field on the transversal gates and the measurements is
proved here; the rest comes from the code-specific checks.

**Scope restriction:** self-dual CSS codes, `t = 1`. -/
def certificate (hC : C.IsSelfDual) (X : Checks D C) : (gadgets D).Certificate where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := X.T
  lx := X.lx
  lz := X.lz
  R := X.R
  Rec := X.Rec
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  iso := C.toStabCode.hat_le_dual
  ec_in := X.ec_in
  ec_shift := X.ec_shift
  S := X.S
  rep := X.rep
  rep_spec := X.rep_spec
  ec_rp0 := X.ec_rp0
  ec_rp1 := X.ec_rp1
  ec_cp0 := X.ec_cp0
  ec_cp1 := X.ec_cp1
  gate_transversal := gate_transversal D
  gate_track := gate_track D
  gate_action := gate_action D
  w_V k _ _ e he j := colAct_mem_hat C hC D.sPow k e he j
  w_dual k _ _ e he j := colAct_mem_dual_hat C hC D.sPow k e he j
  prep := X.prep
  str := D.str
  part := D.part
  dec := D.dec
  meas_read := meas_read D
  meas_flip := meas_flip D
  part_le k _ := part_le D k
  dec_V k hk := dec_V D C k hk X.decZ_V X.decX_V
  dec_dual k hk := dec_dual D C k hk X.decZ_dual X.decX_dual
  meas_single := meas_single D
  frameLogical := X.frameLogical
  tracked := X.tracked
  cert := X.cert
  cert_R := X.cert_R
  cert_Rec := X.cert_Rec

end CSS

end FTQCLean.Tower
