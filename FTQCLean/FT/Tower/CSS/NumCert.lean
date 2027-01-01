/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.NumData
import FTQCLean.FT.Tower.Certificates.Tableau.MeasEnc

/-!
# The certificate of the fault-free fragments of a CSS code from kernel checks

From the numbered copies of the fragments of the gadgets of a CSS code (`CSS.Numbering`) and the
Boolean checks `CSS.Numbering.kindOK`, `CSS.Numbering.ecOK`, the certificate of the fault-free
fragments (`Gadgets.TableauCert0`, `CSS.Numbering.tableauCert0`) is assembled once, for every CSS
code with one logical qubit:

* the encoder is the generic encoder `CSS.enc C L` of the code, the encoders of measured blocks
  are `Tableau.measEnc`;
* the initial tableaus are the stabilizers of the inputs as masks; they fix the inputs by the
  checks `Reflect.indCheck`;
* every fragment, at a record where its branch operator does not annihilate its input, factors
  through its ideal output up to a junk state on its ancillas (`Reflect.factorCert_of_checkCert`,
  carried from the numbered copy to the fragment by `Frag.Iso`). The record is then
  detector-consistent: the parities listed for the rule of a preparation or of error correction
  vanish (`CSS.Numbering.sgnBit_eq_zero_of_detOK`), so its tracked frame is `0` (a hypothesis on
  the rules, supplied by `CSS.Checks`); the checks of the string of outcomes of a measurement
  vanish, so the string lies in `C_X^⊥` and the readout is its parity along `L`.

**Scope restriction:** self-dual CSS codes with one logical qubit, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4 and
13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.CSS.Numbering.tableauCert0`: the certificate of the fault-free fragments.

## Main statements

* `FTQCLean.Tower.CSS.Numbering.str_eq_posRec`: the string of outcomes of a transversal
  measurement read by positions.
* `FTQCLean.Tower.CSS.Numbering.gate_cert`, `FTQCLean.Tower.CSS.Numbering.prep_cert`,
  `FTQCLean.Tower.CSS.Numbering.meas_cert`, `FTQCLean.Tower.CSS.Numbering.ec_cert`: the
  factorizations.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### The string of outcomes of a transversal measurement -/

/-- **The string of outcomes of a transversal measurement read by positions**: the outcome at
the position `b` of the block is the outcome of the measurement at the position of `b` in the list
of positions. -/
theorem str_eq_posRec (D : Data) (k : Kind) (hk : k.IsMeas) (t : (D.gate k).Loc → F2) (b : D.B) :
    D.str k t b = Frag.posOfLoc (D.gate k) t (D.bs.idxOf b) := by
  have hb : D.bs.idxOf b < D.bs.length := List.idxOf_lt_length_of_mem (D.mem b)
  have hfm : ∀ l : List D.B,
      l.flatMap (fun b => [(b, (0 : Fin 1))]) = l.map (fun b => (b, 0)) := by
    intro l; induction l <;> simp_all
  cases k <;> try exact absurd hk id
  · have hord : (D.gate .measZ).order =
        D.bs.map fun b => (show (D.gate .measZ).Loc from (b, (0 : Fin 1))) := by
      change D.bs.flatMap (fun b => (List.finRange 1).map (b, ·)) = _
      rw [show List.finRange 1 = [0] from rfl]
      exact hfm D.bs
    have hb' : D.bs.idxOf b < (D.gate .measZ).order.length := by
      rw [hord, List.length_map]; exact hb
    unfold Frag.posOfLoc
    rw [dite_eq_left_of_eq_true (eq_true hb')]
    simp only [hord]
    erw [List.getElem_map, List.getElem_idxOf]
    rfl
  · have hord : (D.gate .measX).order =
        D.bs.map fun b => (show (D.gate .measX).Loc from (b, (0 : Fin 1))) := by
      change D.bs.flatMap (fun b => (List.finRange 1).map (b, ·)) = _
      rw [show List.finRange 1 = [0] from rfl]
      exact hfm D.bs
    have hb' : D.bs.idxOf b < (D.gate .measX).order.length := by
      rw [hord, List.length_map]; exact hb
    unfold Frag.posOfLoc
    rw [dite_eq_left_of_eq_true (eq_true hb')]
    simp only [hord]
    erw [List.getElem_map, List.getElem_idxOf]
    rfl

namespace Numbering

variable {D : Data} (N : Numbering D) (checks : List (List D.B)) (lg : List D.B)
  {C : CSSCode D.B} {L : D.B → F2}

/-! ### The inputs -/

/-- The input with frame `0` of the gate fragment of a kind. -/
noncomputable abbrev gIn0 (C : CSSCode D.B) (L : D.B → F2) (k : Kind) :
    Matrix (Fin k.arity × D.B ⊕ D.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
    (fun _ => CSS.enc C L 0)

/-- The fresh input of the gate fragment of a kind. -/
noncomputable abbrev gFr (k : Kind) :
    Matrix (Fin k.arity × D.B ⊕ D.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
    (fun _ => freshEnc D.B)

/-- The input with frame `0` of error correction. -/
noncomputable abbrev eIn0 (C : CSSCode D.B) (L : D.B → F2) :
    Matrix (D.B ⊕ D.EAnc → F2) (Unit → F2) ℂ :=
  encLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc)) Sum.inr (fun _ => CSS.enc C L 0)

variable (hc : ∀ y w, y + w • L ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0)
include hc

theorem fixes_S0m (k : Kind) (h : indOK (N.gpos k) (N.HG checks lg k) (N.S0m checks lg k) = true) :
    ∀ e ∈ (N.S0m checks lg k).map (decP (N.NG k)), ∀ τ, e.Fixes τ (Tableau.vec (gIn0 C L k)) := by
  intro e he τ
  rw [N.vec_gIn checks lg hc k]
  exact fixes_of_all _ (N.enum_NG k) _ _ _ h e he τ

theorem fixes_ecS0m (h : indOK N.epos (N.HE checks lg) (N.ecS0m checks lg) = true) :
    ∀ e ∈ (N.ecS0m checks lg).map (decP N.NE), ∀ τ, e.Fixes τ (Tableau.vec (eIn0 C L)) := by
  intro e he τ
  rw [N.vec_eIn checks lg hc]
  exact fixes_of_all _ N.enum_NE _ _ _ h e he τ

omit hc in
theorem fixes_S0f (k : Kind) (h : indOK (N.gpos k) (N.HF k) (N.S0f k) = true) :
    ∀ e ∈ (N.S0f k).map (decP (N.NG k)), ∀ τ, e.Fixes τ (Tableau.vec (gFr (D := D) k)) := by
  intro e he τ
  rw [N.vec_gFresh k]
  exact fixes_of_all _ (N.enum_NG k) _ _ _ h e he τ

omit hc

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

/-- The parities listed for the rule of a preparation. -/
def dPrep : Kind → List (List ℕ)
  | .prep0 => dZero
  | .prepPlus => dPlus
  | _ => []

variable {checks lg dZero dPlus}

theorem S0_of_not_prep {k : Kind} (hk : ¬k.IsPrep) : N.S0 checks lg k = N.S0m checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

theorem S0_of_prep {k : Kind} (hk : k.IsPrep) : N.S0 checks lg k = N.S0f k := by
  cases k <;> first | exact absurd hk id | rfl

theorem HIn_of_not_prep {k : Kind} (hk : ¬k.IsPrep) : N.HIn checks lg k = N.HG checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

theorem HIn_of_prep {k : Kind} (hk : k.IsPrep) : N.HIn checks lg k = N.HF k := by
  cases k <;> first | exact absurd hk id | rfl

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
        (search N.epos N.eAncN (N.runE checks lg) (N.ecS0m checks lg)) = true := by
  simp only [ecOK, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### Auxiliary facts -/

theorem mem_gAncN (k : Kind) (j : D.GAnc) : (N.NG k).ι (.inl (.inr j)) ∈ N.gAncN k :=
  List.mem_map.2 ⟨j, N.mem_as j, rfl⟩

theorem exists_of_mem_gAncN (k : Kind) :
    ∀ n ∈ N.gAncN k, ∃ j, (N.NG k).ι (.inl (Sum.inr j)) = n := by
  intro n hn
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
  exact ⟨j, rfl⟩

theorem posRec_nf_eq_zero (k : Kind) (t : (N.nf k).Loc → F2) (m : ℕ) (hm : N.len k ≤ m) :
    Frag.posOfLoc (N.nf k) t m = 0 := by
  rw [posRec_frag, dite_eq_right_iff]
  intro h
  exact absurd h (Nat.not_lt.2 hm)

theorem dq_gBase (k : Kind) : (N.NG k).dq (N.gBase k) = .inr ⟨0, k.arity_pos⟩ := by
  have h : (N.NG k).ι (.inr ⟨0, k.arity_pos⟩) = N.gBase k := by
    change N.gBase k + 0 = _
    rfl
  rw [← h, Num.dq_ι]

theorem ι_dq_gBase (k : Kind) : (N.NG k).ι ((N.NG k).dq (N.gBase k)) = N.gBase k := by
  rw [N.dq_gBase]
  rfl

/-- **A word passing the checks is in the normalizer**, and its logical parity along `lg` is its
product with `L`. -/
theorem mem_dual_of_checks (hC : C.IsSelfDual) (hLd : L ∈ C.C_X.dual) (hLL : L ⬝ᵥ L = 1)
    (hc : ∀ y w, y + w • L ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0)
    (y : D.B → F2) (hy : ∀ ch ∈ checks, (ch.map y).sum = 0) :
    y ∈ C.C_X.dual ∧ (lg.map y).sum = dotL L y := by
  set w := (lg.map y).sum
  have hcw : y + w • L ∈ C.C_X := (hc y w).2 ⟨hy, CharTwo.add_self_eq_zero w⟩
  have hy' : y = (y + w • L) + w • L := by
    rw [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hy']
    exact C.C_X.dual.add_mem (le_dual_X hC hcw) (C.C_X.dual.smul_mem w hLd)
  · have h0 : dotL L (y + w • L) = 0 := dotL_eq_zero hLd hcw
    conv_rhs => rw [hy']
    rw [map_add, h0, zero_add, map_smul]
    simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, hLL, smul_eq_mul, mul_one]

theorem valid_prepL (k : Kind) (hk : k.IsPrep) (base : ℕ) :
    ∀ o ∈ [refOp k base, (⟨.measZ, base, base⟩ : RawOp)], (Num.ref k base).Valid o := by
  cases k <;> first | exact absurd hk id |
    simp [Num.Valid, Num.ref, Num.shift, Num.fin, refOp, Kind.arity]

theorem prod_toOps_prepL (k : Kind) (hk : k.IsPrep) (base : ℕ) :
    (((Num.ref k base).toOps [refOp k base, ⟨.measZ, base, base⟩] (valid_prepL k hk base)).map
      (·.locMat 0)).prod =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj := by
  rw [Num.prod_map_toOps_pair, toOp_refOp]
  congr 1
  rw [← measProj_Z_zero]
  have hq : (Num.ref k base).dq base = ⟨0, k.arity_pos⟩ :=
    Fin.ext (by simp [Num.ref, Num.shift, Num.fin])
  simp only [Num.toOp, Op.locMat, Num.emb, ite_self, hq]
  rfl

/-- The output of a measurement with outcome `m` on a block in `|0…0⟩`. -/
theorem mOut_apply {B A : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (k : Kind) (m : F2) (x : Fin 1 × B ⊕ A → F2) (y : Fin 1 → F2) :
    (encLoc (fun (j : Fin 1) (b : B) => (.inl (j, b) : Fin 1 × B ⊕ A)) Sum.inr
      (fun _ => measEnc B k m) *
        ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 (measP k m)) x y =
      if x = 0 then star (measPsi k m (y 0)) else 0 := by
  rw [Matrix.mul_apply]
  simp only [placeAt_fin1_apply, encLoc, Finset.univ_unique, Finset.prod_singleton, measEnc,
    measP]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, implies_true, ↓reduceIte, one_mul]
    have h : (fun _ : B => (0 : F2)) = 0 := rfl
    simp only [h, ↓reduceIte]
    refine ((Equiv.funUnique (Fin 1) F2).sum_comp
      (fun w => star (measPsi k m w) * (measPsi k m w * star (measPsi k m (y 0))))).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, norm_measPsi, one_mul]
  · rw [ite_eq_right (fun h => absurd h hx)]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases ha : ∀ a, x (Sum.inr a) = 0
    · have hb : (fun b => x (Sum.inl ((0 : Fin 1), b))) ≠ 0 := by
        intro hb
        apply hx
        funext q
        rcases q with ⟨j, b⟩ | a
        · rw [Subsingleton.elim j 0]
          exact congrFun hb b
        · exact ha a
      simp [hb]
    · simp [ha]

theorem readout_zero (k : Kind) (t : (D.gate k).Loc → F2) :
    (gadgets D).readout k 0 t = D.dec k (D.str k t) := by
  change D.dec k (D.str k t + D.part k (blockFrame 0 _)) = _
  rw [blockFrame_zero, map_zero, add_zero]

/-! ### The factorizations -/

variable (hc : ∀ y w, y + w • L ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0) (hL1 : L ∉ C.C_X)
include hc hL1

theorem vec_gIn0_mul_ne_zero (k : Kind) (M : Matrix (Fin k.arity → F2) (Fin k.arity → F2) ℂ)
    (hM : M 0 0 ≠ 0) : Tableau.vec (gIn0 C L k * M) (decV (N.NG k) 0) ≠ 0 := by
  rw [decV_zero]
  have h := vec_encG_mul_zero (n := k.arity) (Anc := D.GAnc) (encV C L) (encNorm C)
    (encV_zero hL1) M
  rw [← enc_zero] at h
  rw [show Tableau.vec (gIn0 C L k * M) 0 = _ from h]
  exact mul_ne_zero (pow_ne_zero _ encNorm_ne_zero) hM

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

end Numbering

end FTQCLean.Tower.CSS
