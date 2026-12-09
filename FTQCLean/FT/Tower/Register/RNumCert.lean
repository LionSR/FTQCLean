/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.RNumData
import FTQCLean.FT.Tower.Register.CSS

/-!
# The certificate of the fault-free register fragments of a CSS code from kernel checks

The register form of `FTQCLean.FT.Tower.CSS.NumCertW`: from a wide numbering of the fragments
of the gadgets of a CSS code (`CSS.WNumbering`) with `K` logical qubits per block, given by
logical vectors `L a` with supports `lg a`, the Boolean checks `CSS.WNumbering.kindOKR` and
`CSS.WNumbering.ecOKR` give the certificate of the fault-free fragments of the register gadgets
(`RGadgets.RTableauCert0`, `CSS.WNumbering.tableauCert0R`), once for every code and every `K`:

* the encoder is the register encoder `CSS.renc C L`, the encoders of measured blocks are
  `LaneRef.measEncR`;
* the initial tableaus are the masks of `FTQCLean.FT.Tower.Register.RNumData` on the reference
  lanes `Fin n × Fin K`; they fix the inputs, read with their logical columns as reference
  qubits (`Noiseless.colCurry`), by the checks `Reflect.indCheck`;
* every fragment factors through its ideal output (`Reflect.factorCert_of_checkCert`); the
  output of a gate is the input followed by one logical instruction per lane, whose product is
  `Kind.laneMat` (`CSS.WNumbering.prod_toOps_laneOps`); the output of a measurement is the block
  in `|0…0⟩` with every lane in the eigenstate of the measured operator, with the outcome of the
  lane `a` read along `lg a`.

**Scope restriction (Yamasaki–Koashi, register gadgets of CSS codes):** self-dual CSS codes
whose gadgets act on all logical qubits of a block at once, with logical vectors orthonormal for
the dot product. Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1, 6.4 and
13.1; Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its `K_{r_l}` logical
qubits; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.CSS.WNumbering.tableauCert0R`: the certificate of the fault-free register
  fragments.

## Main statements

* `FTQCLean.Tower.CSS.WNumbering.gate_certR`, `FTQCLean.Tower.CSS.WNumbering.prep_certR`,
  `FTQCLean.Tower.CSS.WNumbering.meas_certR`, `FTQCLean.Tower.CSS.WNumbering.ec_certR`: the
  factorizations.
* `FTQCLean.Tower.CSS.WNumbering.tableauCert0R_R`, `FTQCLean.Tower.CSS.WNumbering.tableauCert0R_Rec`:
  the listed parities vanish on its detector-consistent records.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace Reflect

variable {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q')

/-- **A decoded mask of distinct qubits** is the indicator of the qubits. -/
theorem decV_maskQ_apply (qs : List Q') (hqs : qs.Nodup) (q : Q') :
    decV N (maskQ N qs) q = if q ∈ qs then 1 else 0 := by
  rw [← dotProduct_single_one (decV N (maskQ N qs)) q, dotProduct_decV_maskQ]
  induction qs with
  | nil => simp
  | cons q' qs ih =>
    rw [List.nodup_cons] at hqs
    rw [List.map_cons, List.sum_cons, ih hqs.2, Pi.single_apply]
    by_cases h : q' = q
    · subst h
      simp [hqs.1]
    · simp [h, Ne.symm h]

/-- The check of a certificate without translations does not depend on the base
configuration. -/
theorem checkCert_of_tr_eq_nil (pos anc : List ℕ) (runL Tm : List MP) (cm : ℕ) (D : CertData)
    (h : D.tr = []) : checkCert pos anc runL Tm cm D = checkCert pos anc runL Tm 0 D := by
  simp only [checkCert, h, List.map_nil, List.length_nil, List.range_zero, List.all_nil,
    Bool.and_true]

/-- The operations of a concatenation of instruction lists. -/
theorem Num.toOps_append {Q : Type} (M : Num Q) (l₁ l₂ : List RawOp)
    (h : ∀ o ∈ l₁ ++ l₂, M.Valid o) :
    M.toOps (l₁ ++ l₂) h = M.toOps l₁ (fun o ho => h o (List.mem_append_left _ ho)) ++
      M.toOps l₂ (fun o ho => h o (List.mem_append_right _ ho)) := by
  induction l₁ with
  | nil => rfl
  | cons o l ih =>
    simp only [List.cons_append, Num.toOps]
    rw [ih]

/-- **The product of the operations of a concatenation of instruction lists**, block by
block. -/
theorem Num.prod_map_toOps_flatMap {Q α : Type} (M : Num Q) {R : Type*} [Monoid R]
    (f : Op Q → R) (g : α → List RawOp) (c : α → R) (l : List α)
    (h : ∀ o ∈ l.flatMap g, M.Valid o)
    (hc : ∀ a ∈ l, ∀ h' : ∀ o ∈ g a, M.Valid o, ((M.toOps (g a) h').map f).prod = c a) :
    ((M.toOps (l.flatMap g) h).map f).prod = (l.map c).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons] at h ⊢
    rw [Num.toOps_append, List.map_append, List.prod_append, hc a List.mem_cons_self,
      ih _ (fun b hb => hc b (List.mem_cons_of_mem _ hb)), List.map_cons, List.prod_cons]

end Reflect

namespace CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Logical vectors orthonormal for the dot product -/

section Logical

variable {B : Type} [Fintype B] [DecidableEq B] {K : ℕ} {C : CSSCode B} {L : Fin K → B → F2}

/-- The logical vector `L a` reads the coefficient of `L a` in a logical word, for orthonormal
logical vectors. -/
theorem dotL_lword (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (x : Fin K → F2)
    (a : Fin K) : dotL (L a) (lword L x) = x a := by
  simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, lword, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h : ∀ c, ∑ i, L c i * L a i = if c = a then 1 else 0 := fun c => hLL c a
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **No nonzero logical word is a stabilizer**, for orthonormal logical vectors in the
normalizer. -/
theorem lword_mem_X (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (x : Fin K → F2)
    (hx : lword L x ∈ C.C_X) : x = 0 := by
  funext a
  rw [← dotL_lword hLL x a]
  exact dotL_eq_zero (hLd a) hx

/-- **A word passing the checks is in the normalizer**, and its logical parity along `lg a` is
its product with `L a` (the register form of `CSS.Numbering.mem_dual_of_checks`). -/
theorem mem_dual_of_rchecks (hC : C.IsSelfDual) (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (checks : List (List B))
    (lg : Fin K → List B)
    (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0)
    (y : B → F2) (hy : ∀ ch ∈ checks, (ch.map y).sum = 0) :
    y ∈ C.C_X.dual ∧ ∀ a, ((lg a).map y).sum = dotL (L a) y := by
  set w : Fin K → F2 := fun a => ((lg a).map y).sum
  have hcw : y + lword L w ∈ C.C_X := (hc y w).2 ⟨hy, fun a => CharTwo.add_self_eq_zero _⟩
  have hy' : y = (y + lword L w) + lword L w := by
    funext b
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hlw : lword L w ∈ C.C_X.dual := by
    have : lword L w = ∑ a, w a • L a := by
      funext b
      simp [lword, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hLd a)
  refine ⟨?_, fun a => ?_⟩
  · rw [hy']
    exact C.C_X.dual.add_mem (le_dual_X hC hcw) hlw
  · have h0 : dotL (L a) (y + lword L w) = 0 := dotL_eq_zero (hLd a) hcw
    conv_rhs => rw [hy']
    rw [map_add, h0, zero_add, dotL_lword hLL]

end Logical

namespace WNumbering

open Numbering (indOK synPos readPos dPrep zMq readout_zero not_isPrep_of_isMeas mem_gAncN
  exists_of_mem_gAncN posRec_nf_eq_zero)

variable {D : Data} (N : WNumbering D) {K : ℕ} (hK : 0 < K) (checks : List (List D.B))
  (lg : Fin K → List D.B) {C : CSSCode D.B} {L : Fin K → D.B → F2}

/-! ### The inputs -/

/-- The input with frame `0` of the gate fragment of a kind, on `K` logical qubits per block. -/
noncomputable abbrev gIn0R (C : CSSCode D.B) (L : Fin K → D.B → F2) (k : Kind) :
    Matrix (Fin k.arity × D.B ⊕ D.GAnc → F2) (Fin k.arity → Fin K → F2) ℂ :=
  regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
    (fun _ => renc C L 0)

/-- The fresh input of the gate fragment of a kind, on `K` logical qubits per block. -/
noncomputable abbrev gFrR (K : ℕ) (k : Kind) :
    Matrix (Fin k.arity × D.B ⊕ D.GAnc → F2) (Fin k.arity → Fin K → F2) ℂ :=
  regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
    (fun _ => regFreshEnc D.B (Fin K → F2))

/-- The input with frame `0` of error correction, on `K` logical qubits. -/
noncomputable abbrev eIn0R (C : CSSCode D.B) (L : Fin K → D.B → F2) :
    Matrix (D.B ⊕ D.EAnc → F2) (Unit → Fin K → F2) ℂ :=
  regEncLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc)) Sum.inr (fun _ => renc C L 0)

variable (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0)
include hc

theorem fixes_S0mR (k : Kind)
    (h : indOK (N.gposR K k) (N.HGR hK checks lg k) (N.S0mR hK checks lg k) = true) :
    ∀ e ∈ (N.S0mR hK checks lg k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gIn0R C L k))) := by
  intro e he τ
  rw [N.vec_gInR hK checks lg hc k]
  exact fixes_of_all _ (N.enum_NGR hK k) _ _ _ h e he τ

theorem fixes_ecS0mR (h : indOK (N.eposR K) (N.HER hK checks lg) (N.ecS0mR hK checks lg) = true) :
    ∀ e ∈ (N.ecS0mR hK checks lg).map (decP (N.NER hK)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (eIn0R C L))) := by
  intro e he τ
  rw [N.vec_eInR hK checks lg hc]
  exact fixes_of_all _ (N.enum_NER hK) _ _ _ h e he τ

omit hc in
theorem fixes_S0fR (k : Kind) (h : indOK (N.gposR K k) (N.HFR hK k) (N.S0fR hK k) = true) :
    ∀ e ∈ (N.S0fR hK k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gFrR (D := D) K k))) := by
  intro e he τ
  rw [N.vec_gFrR hK k]
  exact fixes_of_all _ (N.enum_NGR hK k) _ _ _ h e he τ

omit hc

/-- **The input read at `|0…0⟩`**: the register encoder has amplitude `encNorm C` on every
block there, for orthonormal logical vectors. -/
theorem vec_gIn0R_mul_zero (hL : ∀ x, lword L x ∈ C.C_X → x = 0) (k : Kind)
    (M : Matrix (Fin k.arity × Fin K → F2) (Fin k.arity × Fin K → F2) ℂ) :
    Tableau.vec (colCurry (gIn0R C L k) * M) (decV (N.NGR hK k) 0) = encNorm C ^ k.arity * M 0 0 := by
  rw [decV_zero]
  change (colCurry (gIn0R C L k) * M) 0 0 = _
  have hrow : ∀ x : Fin k.arity × Fin K → F2, colCurry (gIn0R C L k) 0 x =
      ∏ p : Fin k.arity, (if (fun a => x (p, a)) = 0 then encNorm C else 0) := fun x => by
    simp only [colCurry, regEncLoc, Pi.zero_apply, implies_true, ↓reduceIte, one_mul, renc_zero]
    exact Finset.prod_congr rfl fun p _ => rencV_zero hL _
  rw [mul_apply, Finset.sum_eq_single 0]
  · rw [hrow]
    congr 1
    calc _ = ∏ _p : Fin k.arity, encNorm C := Finset.prod_congr rfl fun p _ => ite_eq_left rfl
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro x _ hx
    rw [hrow]
    obtain ⟨p, hp⟩ : ∃ p : Fin k.arity, (fun a => x (p, a)) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (funext fun q => congrFun (hn q.1) q.2)
    rw [Finset.prod_eq_zero (mem_univ p) (ite_eq_right hp), zero_mul]
  · simp

theorem vec_eIn0R_zero (hL : ∀ x, lword L x ∈ C.C_X → x = 0) :
    Tableau.vec (colCurry (eIn0R C L)) (decV (N.NER hK) 0) ≠ 0 := by
  rw [decV_zero]
  change colCurry (eIn0R C L) 0 0 ≠ 0
  simp only [colCurry, regEncLoc, Pi.zero_apply, implies_true, ↓reduceIte, one_mul, renc_zero]
  rw [Finset.prod_eq_single_of_mem () (mem_univ _) (fun u _ hu => absurd (Subsingleton.elim u ())
    hu), show (fun _ : D.B => (0 : F2)) = 0 from rfl,
    show (fun _ : Fin K => (0 : F2)) = 0 from rfl, rencV_zero hL]
  simp only [↓reduceIte]
  exact encNorm_ne_zero

/-! ### Detectors -/

/-- **The listed parities vanish on the detector-consistent records** of a gate fragment. -/
theorem sgnBit_eq_zero_of_detOKR (k : Kind) (ds : List (List ℕ))
    (h : N.detOKR hK checks lg k ds = true) {t : (D.gate k).Loc → F2}
    (ht : t ∈ detRecords (D.gate k) (Fin k.arity × Fin K)
      ((N.S0R hK checks lg k).map (decP (N.NGR hK k)))) :
    ∀ d ∈ ds, sgnBit d (posRec (D.gate k) t) = 0 := by
  intro d hd
  have ht' := ((N.isoG k).mem_detRecords_iff _ _ t).1 ht
  rw [(N.isoG k).posRec_eq]
  exact sgnBit_eq_zero_of_detCheck (N.nG k) (N.NGR hK k) (N.enum_NGR hK k) (fun _ => rfl)
    (N.gOps k) (N.valid_g k) (N.S0R hK checks lg k) ht' d _ (List.all_eq_true.1 h d hd)

/-- **The listed parities vanish on the detector-consistent records** of error correction. -/
theorem sgnBit_eq_zero_of_ecDetOKR (ds : List (List ℕ)) (h : N.ecDetOKR hK checks lg ds = true)
    {t : D.ec.Loc → F2}
    (ht : t ∈ detRecords D.ec (Unit × Fin K) ((N.ecS0mR hK checks lg).map (decP (N.NER hK)))) :
    ∀ d ∈ ds, sgnBit d (posRec D.ec t) = 0 := by
  intro d hd
  have ht' := (N.isoE.mem_detRecords_iff _ _ t).1 ht
  rw [N.isoE.posRec_eq]
  exact sgnBit_eq_zero_of_detCheck N.nE (N.NER hK) (N.enum_NER hK) (fun _ => rfl) N.eOps
    N.valid_e (N.ecS0mR hK checks lg) ht' d _ (List.all_eq_true.1 h d hd)

/-- The checks of the string of outcomes of a transversal measurement vanish on its
detector-consistent records. -/
theorem checks_strR (k : Kind) (hk : k.IsMeas)
    (h : N.detOKR hK checks lg k (synPos checks) = true) {t : (D.gate k).Loc → F2}
    (ht : t ∈ detRecords (D.gate k) (Fin k.arity × Fin K)
      ((N.S0R hK checks lg k).map (decP (N.NGR hK k)))) :
    ∀ ch ∈ checks, (ch.map (D.str k t)).sum = 0 := by
  intro ch hch
  have h0 := N.sgnBit_eq_zero_of_detOKR hK checks lg k _ h ht _ (List.mem_map.2 ⟨ch, hch, rfl⟩)
  rw [sgnBit, List.map_map] at h0
  rw [← h0]
  congr 1
  exact List.map_congr_left fun b _ => str_eq_posRec D k hk t b

/-! ### The checks of a kind -/

variable {dZero dPlus : List (List ℕ)}

variable {checks lg}

theorem S0R_of_not_prep {k : Kind} (hk : ¬k.IsPrep) :
    N.S0R hK checks lg k = N.S0mR hK checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

theorem S0R_of_prep {k : Kind} (hk : k.IsPrep) : N.S0R hK checks lg k = N.S0fR hK k := by
  cases k <;> first | exact absurd hk id | rfl

theorem HInR_of_not_prep {k : Kind} (hk : ¬k.IsPrep) :
    N.HInR hK checks lg k = N.HGR hK checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

theorem HInR_of_prep {k : Kind} (hk : k.IsPrep) : N.HInR hK checks lg k = N.HFR hK k := by
  cases k <;> first | exact absurd hk id | rfl

theorem kindOKR_in {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true) :
    indOK (N.gposR K k) (N.HInR hK checks lg k) (N.S0R hK checks lg k) = true := by
  cases k <;> simp only [kindOKR, Bool.and_eq_true] at h
  all_goals first | exact h.1.1.1 | exact h.1.1 | exact h.1

theorem kindOKR_gate {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true)
    (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) :
    N.certOKR hK checks lg k (N.gAncN k) (N.gateTmR hK checks lg k) 0 = true := by
  cases k <;> first | exact absurd trivial hp | exact absurd trivial hm |
    (simp only [kindOKR, Bool.and_eq_true] at h; exact h.2)

theorem kindOKR_prep {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true)
    (hk : k.IsPrep) :
    indOK (N.gposR K k) (N.HGR hK checks lg k) (N.S0mR hK checks lg k) = true ∧
      N.detOKR hK checks lg k (dPrep dZero dPlus k) = true ∧
      N.certOKR hK checks lg k (N.gAncN k) (N.prepTmR hK checks lg k) 0 = true := by
  cases k <;> first | exact absurd hk id |
    (simp only [kindOKR, Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.1.2, h.2⟩)

theorem kindOKR_meas {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true)
    (hk : k.IsMeas) :
    N.detOKR hK checks lg k (synPos checks) = true ∧
      N.certOKR hK checks lg k (N.gQN k) (N.measTmR hK lg k) 0 = true ∧
      (k = .measZ → N.noTrR hK checks lg k (N.gQN k) (N.measTmR hK lg k) = true) := by
  cases k <;> try exact absurd hk id
  · simp only [kindOKR, Bool.and_eq_true] at h
    exact ⟨h.1.1.2, h.1.2, fun _ => h.2⟩
  · simp only [kindOKR, Bool.and_eq_true] at h
    exact ⟨h.1.2, h.2, fun h' => absurd h' (by decide)⟩

theorem ecOKR_parts {dEC : List (List ℕ)} (h : N.ecOKR hK checks lg dEC = true) :
    indOK (N.eposR K) (N.HER hK checks lg) (N.ecS0mR hK checks lg) = true ∧
      N.ecDetOKR hK checks lg dEC = true ∧
      checkCert (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg) 0
        (searchW (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg)) = true := by
  simp only [ecOKR, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end WNumbering

end CSS

end FTQCLean.Tower
