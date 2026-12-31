/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.NumCert

/-!
# Kernel checks of the fragments of a CSS code without a bound on the number of qubits

The finite checks `CSS.Numbering.kindOK` and `CSS.Numbering.ecOK` verify certificates that an
unverified search (`Reflect.search`, `Reflect.detSearch`) finds by an elimination over `F₂` on
vectors `x ‖ z ‖ signs` packed into one natural number with the `z` part at bit `64` and the signs
at bit `128` (`Reflect.vecM`). The soundness proofs never look at the search, but for fragments
with more than `64` qubit numbers the packed parts overlap and the search finds nothing: the
checks are sound but cannot succeed.

This file removes the bound. `Reflect.vecMW w` packs the parts at the offsets `w` and `2 w`;
`Reflect.searchW` and `Reflect.detSearchW` choose `w` above every qubit number of their input,
so they are the searches of `Reflect` for every width (natural numbers are unbounded). A wide
numbering `CSS.WNumbering D` is a `CSS.Numbering D` whose checks `CSS.WNumbering.kindOK`,
`CSS.WNumbering.ecOK` run these searches; everything else is the numbering's. The soundness
statements of `FTQCLean/FT/Tower/CSS/NumCert.lean` are re-derived for it with the same proofs
(`CSS.WNumbering.tableauCert0`); the `64`-bit checks are untouched.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4 and
13.1; Delfosse and Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2`;
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

**Scope restriction:** self-dual CSS codes with one logical qubit, as for `CSS.gadgets`.

## Main definitions

* `FTQCLean.Tower.Reflect.searchW`, `FTQCLean.Tower.Reflect.detSearchW`: the searches for every
  width.
* `FTQCLean.Tower.CSS.WNumbering`, `FTQCLean.Tower.CSS.WNumbering.kindOK`,
  `FTQCLean.Tower.CSS.WNumbering.ecOK`, `FTQCLean.Tower.CSS.WNumbering.tableauCert0`.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace Reflect

/-- The `x` part, the `z` part (at bit `w`) and the sign positions (at bit `2 w`) of a masked
operator as one vector; `vecM` is `vecMW 64`. -/
def vecMW (w : ℕ) (m : MP) : ℕ := m.x ||| (m.z <<< w) ||| (rpar m.r <<< (2 * w))

/-- A width above every qubit number of a list of masked operators. -/
def maskWidth (ms : List MP) : ℕ := ms.foldr (fun m a => max a (Nat.log2 (m.x ||| m.z) + 1)) 0

/-- **The search for a certificate of factorization for every width** (not verified; its output
is checked by `checkCert`): `search` with the parts packed at the offsets `w` and `2 w`, for a
width `w` above the qubit numbers `pos` and the masks of `runL` and `Tm`. -/
def searchW (pos anc : List ℕ) (runL Tm : List MP) : CertData :=
  let w := max (pos.foldr max 0 + 1) (maskWidth (runL ++ Tm))
  let b := buildRows (Tm.map (·.x))
  let dg := b.2.map (bits · Tm.length)
  let tr := b.1.map (fun row => bits row.2.2 Tm.length)
  let rd := b.1.map (fun row => 2 ^ row.1)
  let dgM := dg.map (prodIdx pos Tm)
  let trM := tr.map (prodIdx pos Tm)
  let zs := dgM.map (·.z) ++ rd
  let ab := (List.range (pos.foldr max 0 + 1)).map fun n =>
    match solve zs (2 ^ n) with
    | some c => (c % 2 ^ dgM.length, c >>> dgM.length)
    | none => (0, 0)
  let rv := runL.map (vecMW w)
  let rep := (dgM ++ trM).map fun g =>
    if diagAncOK pos anc g then [] else match solve rv (vecMW w g) with
      | some c => bits c runL.length
      | none => []
  ⟨dg, tr, rd, ab, rep⟩

/-- The search for a detector with the sign positions `D` for every width (not verified; its
output is checked by `detCheck`). -/
def detSearchW (runL : List MP) (D : List ℕ) : List ℕ :=
  let w := maskWidth runL
  match solve (runL.map (vecMW w)) (rpar D <<< (2 * w)) with
  | some c => bits c runL.length
  | none => []

end Reflect

namespace CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-- **A wide numbering of the fragments of the gadgets of a CSS code**: a numbering
(`CSS.Numbering`) whose finite checks run the searches for every width. -/
structure WNumbering (D : Data) extends Numbering D

namespace WNumbering

open Numbering (indOK synPos readPos dPrep gIn0 gFr eIn0 measTm measCm measLast gateTm prepTm
  prepL mOut_apply valid_prepL prod_toOps_prepL mem_dual_of_checks
  readout_zero)

variable {D : Data} (N : WNumbering D) (checks : List (List D.B)) (lg : List D.B)

/-! ### The checks -/

/-- The check that the parities at the positions `ds` are detectors of the gate fragment of a
kind. -/
def detOK (k : Kind) (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck (N.gpos k) (N.runG checks lg k) d (detSearchW (N.runG checks lg k) d)

/-- The check that the parities at the positions `ds` are detectors of error correction. -/
def ecDetOK (ds : List (List ℕ)) : Bool :=
  ds.all fun d => detCheck N.epos (N.runE checks lg) d (detSearchW (N.runE checks lg) d)

/-- The check of the factorization of the gate fragment of a kind through the description `Tm`
of its output, along the ancilla numbers `anc`, with the base configuration `cm`. -/
def certOK (k : Kind) (anc : List ℕ) (Tm : List MP) (cm : ℕ) : Bool :=
  checkCert (N.gpos k) anc (N.runG checks lg k) Tm cm
    (searchW (N.gpos k) anc (N.runG checks lg k) Tm)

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
      (searchW N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg))

variable
  {C : CSSCode D.B} {L : D.B → F2}

/-! ### The inputs -/


/-! ### Detectors -/

/-- **The listed parities vanish on the detector-consistent records** of a gate fragment. -/
theorem sgnBit_eq_zero_of_detOK (k : Kind) (ds : List (List ℕ))
    (h : N.detOK checks lg k ds = true) {t : (D.gate k).Loc → F2}
    (ht : t ∈ detRecords (D.gate k) (Fin k.arity) ((N.S0 checks lg k).map (decP (N.NG k)))) :
    ∀ d ∈ ds, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0 := by
  intro d hd
  have ht' := ((N.isoG k).mem_detRecords_iff _ _ t).1 ht
  rw [(N.isoG k).posRec_eq]
  exact sgnBit_eq_zero_of_detCheck (N.nG k) (N.NG k) (N.enum_NG k) (fun _ => rfl) (N.gOps k)
    (N.valid_g k) (N.S0 checks lg k) ht' d _ (List.all_eq_true.1 h d hd)

/-- **The listed parities vanish on the detector-consistent records** of error correction. -/
theorem sgnBit_eq_zero_of_ecDetOK (ds : List (List ℕ)) (h : N.ecDetOK checks lg ds = true)
    {t : D.ec.Loc → F2}
    (ht : t ∈ detRecords D.ec Unit ((N.ecS0m checks lg).map (decP N.NE))) :
    ∀ d ∈ ds, sgnBit d (Frag.posOfLoc D.ec t) = 0 := by
  intro d hd
  have ht' := (N.isoE.mem_detRecords_iff _ _ t).1 ht
  rw [N.isoE.posRec_eq]
  exact sgnBit_eq_zero_of_detCheck N.nE N.NE N.enum_NE (fun _ => rfl) N.eOps N.valid_e
    (N.ecS0m checks lg) ht' d _ (List.all_eq_true.1 h d hd)

/-- The checks of the string of outcomes of a transversal measurement vanish on its
detector-consistent records. -/
theorem checks_str (k : Kind) (hk : k.IsMeas) (h : N.detOK checks lg k (synPos checks) = true)
    {t : (D.gate k).Loc → F2}
    (ht : t ∈ detRecords (D.gate k) (Fin k.arity) ((N.S0 checks lg k).map (decP (N.NG k)))) :
    ∀ ch ∈ checks, (ch.map (D.str k t)).sum = 0 := by
  intro ch hch
  have h0 := N.sgnBit_eq_zero_of_detOK checks lg k _ h ht _ (List.mem_map.2 ⟨ch, hch, rfl⟩)
  rw [sgnBit, List.map_map] at h0
  rw [← h0]
  congr 1
  exact List.map_congr_left fun b _ => str_eq_posRec D k hk t b

/-! ### The checks of a kind -/

variable (dZero dPlus : List (List ℕ))

variable {checks lg dZero dPlus}

theorem kindOK_in {k : Kind} (h : N.kindOK checks lg dZero dPlus k = true) :
    indOK (N.gpos k) (N.HIn checks lg k) (N.S0 checks lg k) = true := by
  cases k <;> simp only [kindOK, Bool.and_eq_true] at h
  all_goals first | exact h.1.1.1 | exact h.1.1 | exact h.1

theorem kindOK_gate {k : Kind} (h : N.kindOK checks lg dZero dPlus k = true) (hp : ¬k.IsPrep)
    (hm : ¬k.IsMeas) : N.certOK checks lg k (N.gAncN k) (N.gateTm checks lg k) 0 = true := by
  cases k <;> first | exact absurd trivial hp | exact absurd trivial hm |
    (simp only [kindOK, Bool.and_eq_true] at h; exact h.2)

theorem kindOK_prep {k : Kind} (h : N.kindOK checks lg dZero dPlus k = true) (hk : k.IsPrep) :
    indOK (N.gpos k) (N.HG checks lg k) (N.S0m checks lg k) = true ∧
      N.detOK checks lg k (dPrep dZero dPlus k) = true ∧
      N.certOK checks lg k (N.gAncN k) (N.prepTm checks lg k) 0 = true := by
  cases k <;> first | exact absurd hk id |
    (simp only [kindOK, Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.1.2, h.2⟩)

theorem kindOK_meas {k : Kind} (h : N.kindOK checks lg dZero dPlus k = true) (hk : k.IsMeas) :
    N.detOK checks lg k (synPos checks) = true ∧
      ∀ m, N.certOK checks lg k (N.gQN k) (N.measTm lg k) (N.measCm k m) = true := by
  cases k <;> try exact absurd hk id
  · simp only [kindOK, Bool.and_eq_true] at h
    refine ⟨h.1.1.2, fun m => ?_⟩
    rcases F2.eq_zero_or_eq_one m with rfl | rfl
    · exact h.1.2
    · exact h.2
  · simp only [kindOK, Bool.and_eq_true] at h
    exact ⟨h.1.2, fun _ => h.2⟩

theorem ecOK_parts {dEC : List (List ℕ)} (h : N.ecOK checks lg dEC = true) :
    indOK N.epos (N.HE checks lg) (N.ecS0m checks lg) = true ∧
      N.ecDetOK checks lg dEC = true ∧
      checkCert N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg) 0
        (searchW N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg)) = true := by
  simp only [ecOK, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### Auxiliary facts -/

/-! ### The factorizations -/

variable (hc : ∀ y w, y + w • L ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0) (hL1 : L ∉ C.C_X)
include hc hL1

/-- **The factorization of a gate fragment** that neither prepares nor measures: its output is
its input followed by the logical gate, up to a junk state on the ancillas. -/
theorem gate_cert (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas)
    (hok : N.kindOK checks lg dZero dPlus k = true) (t : (D.gate k).Loc → F2) :
    ∃ χ, (D.gate k).locOp t * gIn0 C L k = junkMat Function.Embedding.inr χ
      (gIn0 C L k * (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0) := by
  have hin := N.kindOK_in hok
  rw [N.HIn_of_not_prep hp] at hin
  have hS : ∀ e ∈ (N.S0 checks lg k).map (decP (N.NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (gIn0 C L k)) := by
    rw [N.S0_of_not_prep hp]
    rw [N.S0_of_not_prep hp] at hin
    exact N.fixes_S0m checks lg hc k hin
  rw [(N.isoG k).locOp_eq t]
  set t' := t ∘ (N.isoG k).e
  have hT := fixes_runM_ref (Num.ref k (N.gBase k)) (N.NG k) (N.enum_NG k) (fun _ => rfl)
    [refOp k (N.gBase k)] (valid_refOp k (N.gBase k)) (N.len k) (Frag.posOfLoc (N.nf k) t')
    (N.posRec_nf_eq_zero k t') (N.S0 checks lg k) (gIn0 C L k) (fun e he => hS e he _)
  simp only [Num.toOps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    toOp_refOp k (N.gBase k)] at hT
  apply exists_eq_junkMat_of_cert
  have hck := N.kindOK_gate hok hp hm
  have hnz := N.vec_gIn0_mul_ne_zero hc hL1 k _ (locMat_zero_zero_ne_zero k hm)
  exact factorCert_of_checkCert (N.nG k) (N.NG k) (N.enum_NG k) (fun _ => rfl) (N.gOps k)
    (N.valid_g k) Function.Embedding.inr (N.gAncN k) (N.mem_gAncN k) (N.exists_of_mem_gAncN k)
    (N.S0 checks lg k) (N.gateTm checks lg k) _ _ t' (fun e he => hS e he _) hT 0 hnz _ hck

omit hL1 in
/-- **The tracked frame of a preparation is `0` at a detector-consistent record**, given that the
listed parities determine the rule. -/
theorem prep_track (k : Kind) (hk : k.IsPrep) (hok : N.kindOK checks lg dZero dPlus k = true)
    (htr : ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    {t : (D.gate k).Loc → F2}
    (ht : t ∈ detRecords (D.gate k) (Fin k.arity) ((N.S0 checks lg k).map (decP (N.NG k)))) :
    (gadgets D).track k 0 t = 0 :=
  htr t (N.sgnBit_eq_zero_of_detOK checks lg k _ (N.kindOK_prep hok hk).2.1 ht)

/-- **The factorization of a preparation**: its output is the encoded fresh qubit prepared by the
logical preparation, up to a junk state on the ancillas. -/
theorem prep_cert (k : Kind) (hk : k.IsPrep) (hok : N.kindOK checks lg dZero dPlus k = true)
    (htr : ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    (t : (D.gate k).Loc → F2) (hE : (D.gate k).locOp t * gFr (D := D) k ≠ 0) :
    ∃ χ, (D.gate k).locOp t * gFr (D := D) k = junkMat Function.Embedding.inr χ
      (encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
        (fun j => CSS.enc C L (blockFrame ((gadgets D).track k 0 t) j)) *
        ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)) := by
  obtain ⟨hin, -, hck⟩ := N.kindOK_prep hok hk
  have hinF := N.kindOK_in hok
  rw [N.HIn_of_prep hk, N.S0_of_prep hk] at hinF
  have hS : ∀ e ∈ (N.S0 checks lg k).map (decP (N.NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (gFr (D := D) k)) := by
    rw [N.S0_of_prep hk]
    exact N.fixes_S0f k hinF
  have hR := mem_detRecords_of_ne_zero (D.gate k) _ _ t (fun e he => hS e he _) hE
  have htr0 := N.prep_track hc k hk hok htr hR
  have h1 : (fun j => CSS.enc C L (blockFrame ((gadgets D).track k 0 t) j)) =
      fun _ => CSS.enc C L 0 := by
    funext j
    rw [htr0]
    exact congrArg _ (blockFrame_zero (B := D.B) j)
  rw [h1]
  rw [(N.isoG k).locOp_eq t]
  set t' := t ∘ (N.isoG k).e
  have hT := fixes_runM_ref (Num.ref k (N.gBase k)) (N.NG k) (N.enum_NG k) (fun _ => rfl)
    [refOp k (N.gBase k), ⟨.measZ, N.gBase k, N.gBase k⟩] (valid_prepL k hk (N.gBase k))
    (N.len k) (Frag.posOfLoc (N.nf k) t') (N.posRec_nf_eq_zero k t') (N.S0m checks lg k)
        (gIn0 C L k)
    (fun e he => N.fixes_S0m checks lg hc k hin e he _)
  rw [prod_toOps_prepL k hk] at hT
  have hnz := N.vec_gIn0_mul_ne_zero hc hL1 k
    ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
      ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)
    (by rw [mul_placeAt_freshProj_zero]
        exact locMat_zero_zero_ne_zero k (by cases k <;> first | exact absurd hk id | exact id))
  apply exists_eq_junkMat_of_cert
  exact factorCert_of_checkCert (N.nG k) (N.NG k) (N.enum_NG k) (fun _ => rfl) (N.gOps k)
    (N.valid_g k) Function.Embedding.inr (N.gAncN k) (N.mem_gAncN k) (N.exists_of_mem_gAncN k)
    (N.S0 checks lg k) (N.prepTm checks lg k) _ _ t' (fun e he => hS e he _) hT 0 hnz _ hck

/-- **The factorization of a measurement**: its output is the block in `|0…0⟩` with the reference
qubit in the eigenstate of the measured operator with the outcome read from the record, up to a
junk state on the whole fragment. -/
theorem meas_cert (hC : C.IsSelfDual) (hLd : L ∈ C.C_X.dual) (hLL : L ⬝ᵥ L = 1)
    (hdec : ∀ k, k.IsMeas → ∀ u ∈ C.C_X.dual, D.dec k u = dotL L u)
    (k : Kind) (hk : k.IsMeas) (hok : N.kindOK checks lg dZero dPlus k = true)
    (t : (D.gate k).Loc → F2) (hE : (D.gate k).locOp t * gIn0 C L k ≠ 0) :
    ∃ χ, (D.gate k).locOp t * gIn0 C L k = junkMat (Function.Embedding.refl _) χ
      (encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
        (fun _ => measEnc D.B k ((gadgets D).readout k 0 t)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat ((gadgets D).readout k 0 t)) := by
  have hp := Kind.not_isPrep_of_isMeas hk
  have hin := N.kindOK_in hok
  rw [N.HIn_of_not_prep hp] at hin
  have hS : ∀ e ∈ (N.S0 checks lg k).map (decP (N.NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (gIn0 C L k)) := by
    rw [N.S0_of_not_prep hp]
    rw [N.S0_of_not_prep hp] at hin
    exact N.fixes_S0m checks lg hc k hin
  obtain ⟨hdet, hck⟩ := N.kindOK_meas hok hk
  have hR := mem_detRecords_of_ne_zero (D.gate k) _ _ t (fun e he => hS e he _) hE
  have hch := N.checks_str checks lg k hk hdet hR
  obtain ⟨hmem, hlg⟩ := mem_dual_of_checks hC hLd hLL hc _ hch
  have hrd : (gadgets D).readout k 0 t =
      sgnBit (readPos lg) (Frag.posOfLoc (N.nf k) (t ∘ (N.isoG k).e)) := by
    rw [readout_zero, hdec k hk _ hmem, ← hlg, ← (N.isoG k).posRec_eq, readPos, sgnBit,
      List.map_map]
    congr 1
    exact List.map_congr_left fun b _ => str_eq_posRec D k hk t b
  rw [(N.isoG k).locOp_eq t]
  set t' := t ∘ (N.isoG k).e
  generalize (gadgets D).readout k 0 t = m at hrd ⊢
  rw [locMat_meas k hk]
  have hW : ∀ u : (Fin k.arity × D.B ⊕ D.GAnc) ⊕ Fin k.arity → F2,
      Tableau.vec (encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc))
        Sum.inr (fun _ => measEnc D.B k m) *
      ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ (measP k m)) u =
      if (fun q => u (Sum.inl q)) = 0 then star (measPsi k m (u (Sum.inr ⟨0, k.arity_pos⟩)))
      else 0 := by
    cases k <;> first | exact absurd hk id | exact fun u => mOut_apply _ _ _ _
  have hdq := N.dq_gBase k
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert (N.nG k) (N.NG k) (N.enum_NG k) (fun _ => rfl) (N.gOps k)
    (N.valid_g k) (Function.Embedding.refl _) (N.gQN k) (fun j => List.mem_map.2
      ⟨j, N.mem_gQs k j, rfl⟩) (fun n hn => ?_) (N.S0 checks lg k) (N.measTm lg k) _ _ t'
    (fun e he => hS e he _) ?_ (N.measCm k m) ?_ _ (hck m)
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hn
    exact ⟨q, rfl⟩
  · intro g hg
    simp only [measTm, List.map_append, List.mem_append, List.map_map, List.mem_map,
      List.map_cons, List.map_nil, List.mem_singleton] at hg
    rcases hg with ⟨q, -, rfl⟩ | rfl
    · refine fixes_zM (N.NG k) (by rw [Num.dq_ι]) [] _ _ fun u hu => ?_
      replace hu := (hW u).symm.trans_ne hu
      rw [Num.dq_ι, sgnBit_nil]
      by_cases h : (fun q => u (Sum.inl q)) = 0
      · exact congrFun h q
      · exact absurd (ite_eq_right fun h' => absurd h' h) hu
    · cases k <;> try exact absurd hk id
      · refine fixes_zM (N.NG _) (N.ι_dq_gBase _) _ _ _ fun u hu => ?_
        replace hu := (hW u).symm.trans_ne hu
        rw [hdq, ← hrd]
        by_cases h : (fun q => u (Sum.inl q)) = 0
        · rw [ite_eq_left h] at hu
          by_contra h'
          exact hu (by simp [measPsi, h'])
        · exact absurd (ite_eq_right fun h' => absurd h' h) hu
      · refine fixes_xM (N.NG _) (N.ι_dq_gBase _) _ _ _ fun u => ?_
        rw [hdq, ← hrd]
        refine (hW _).trans (Eq.trans ?_ (congrArg (F2.sign ℂ m * ·) (hW u)).symm)
        simp only [Pi.add_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs
        · simp only [measPsi, star_mul', star_c2, F2.star_sign]
          generalize u (Sum.inr ⟨0, Kind.measX.arity_pos⟩) = w
          rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
            rcases F2.eq_zero_or_eq_one w with rfl | rfl <;> norm_num
          rw [show (2 : F2) = 0 by decide, F2.sign_zero, mul_one]
        · simp
  · refine (hW _).trans_ne ?_
    cases k <;> try exact absurd hk id
    · rcases F2.eq_zero_or_eq_one m with rfl | rfl
      · rw [show N.measCm .measZ 0 = 0 by simp [measCm], decV_zero]
        split_ifs with h
        · simp [measPsi]
        · exact absurd rfl h
      · have h1 : decV (N.NG .measZ) (N.measCm .measZ 1) =
            Pi.single (Sum.inr ⟨0, Kind.measZ.arity_pos⟩) 1 := by
          rw [show N.measCm .measZ 1 = 2 ^ N.gBase .measZ by
            simp [measCm],
            decV_two_pow _ (N.ι_dq_gBase _), hdq]
        rw [h1, ite_eq_left (funext fun q => by simp)]
        simp [measPsi]
    · rw [show N.measCm .measX m = 0 from rfl, decV_zero]
      split_ifs with h
      · simp [measPsi, c2]
      · exact absurd rfl h

omit hL1 in
/-- **The factorization of error correction**: its output is its input, up to a junk state on the
ancillas, at a record where the tracked frame is `0`. -/
theorem ec_cert {dEC : List (List ℕ)} (hok : N.ecOK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) → D.ecTrack 0 t =
      0)
    (t : D.ec.Loc → F2) (hE : D.ec.locOp t * eIn0 C L ≠ 0) :
    ∃ χ, D.ec.locOp t * eIn0 C L = junkMat Function.Embedding.inr χ
      (encLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc)) Sum.inr
        (fun _ => CSS.enc C L (D.ecTrack 0 t))) := by
  obtain ⟨hin, hdet, hck⟩ := N.ecOK_parts hok
  have hS := N.fixes_ecS0m checks lg hc hin
  have hR := mem_detRecords_of_ne_zero D.ec _ _ t (fun e he => hS e he _) hE
  rw [hecT t (N.sgnBit_eq_zero_of_ecDetOK checks lg dEC hdet hR)]
  rw [N.isoE.locOp_eq t]
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert N.nE N.NE N.enum_NE (fun _ => rfl) N.eOps N.valid_e
    Function.Embedding.inr N.eAncN (fun j => List.mem_map.2 ⟨j, N.mem_es j, rfl⟩) ?_
    (N.ecS0m checks lg) (N.ecS0m checks lg) _ _ _ (fun e he => hS e he _)
    (fun e he => hS e he _) 0 ?_ _ hck
  · intro n hn
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
    exact ⟨j, rfl⟩
  · rw [N.vec_eIn checks lg hc, decV_zero, kerInd_zero]
    exact encNorm_ne_zero

/-! ### The certificate of the fault-free fragments -/

/-- **The certificate of the fault-free fragments of the gadgets of a CSS code** at frame `0`,
from the finite checks of a numbering (Gottesman, Section 13.1): the encoder is the CSS encoder
`CSS.enc C L`, the initial tableaux are the masks of the numbering, and every factorization is
read from a finite check (`Reflect.factorCert_of_checkCert`).

**Scope restriction:** self-dual CSS codes with one logical qubit, `t = 1`. -/
noncomputable def tableauCert0 (hC : C.IsSelfDual) (hLd : L ∈ C.C_X.dual) (hLL : L ⬝ᵥ L = 1)
    (hdec : ∀ k, k.IsMeas → ∀ u ∈ C.C_X.dual, D.dec k u = dotL L u)
    (hok : ∀ k, N.kindOK checks lg dZero dPlus k = true)
    (htr : ∀ k, k.IsPrep → ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    {dEC : List (List ℕ)} (hecok : N.ecOK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) →
      D.ecTrack 0 t = 0) :
    (gadgets D).TableauCert0 where
  enc := CSS.enc C L
  enc_isometry := enc_isometry hL1
  enc_frame := enc_frame
  measEnc := measEnc D.B
  measEnc_zero _ _ _ _ h := measEnc_ne_zero _ h
  measEnc_proj := measEnc_proj D.B
  gate_cert k hp hm t _ := by
    rw [CSS.gate_track D k hm hp t]
    simp only [blockFrame_zero]
    exact N.gate_cert hc hL1 k hp hm (hok k) t
  prep_cert k hk t hE := N.prep_cert hc hL1 k hk (hok k) (htr k hk) t hE
  meas_cert k hk t hE := N.meas_cert hc hL1 hC hLd hLL hdec k hk (hok k) t hE
  ec_cert t hE := N.ec_cert hc hecok hecT t hE
  S₀ k := (N.S0 checks lg k).map (decP (N.NG k))
  ecS₀ := (N.ecS0m checks lg).map (decP N.NE)
  S₀_fixes k hk := by
    have hin := N.kindOK_in (hok k)
    rw [N.HIn_of_not_prep hk, N.S0_of_not_prep hk] at hin
    rw [N.S0_of_not_prep hk]
    exact N.fixes_S0m checks lg hc k hin
  S₀_fixes_prep k hk := by
    have hin := N.kindOK_in (hok k)
    rw [N.HIn_of_prep hk, N.S0_of_prep hk] at hin
    rw [N.S0_of_prep hk]
    exact N.fixes_S0f k hin
  ecS₀_fixes := N.fixes_ecS0m checks lg hc (N.ecOK_parts hecok).1

end WNumbering

end CSS

end FTQCLean.Tower
