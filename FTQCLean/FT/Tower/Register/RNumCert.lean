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
the dot product. Documented in `docs/paper-gaps/yk22_registers.tex`.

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
* `FTQCLean.Tower.CSS.WNumbering.tableauCert0R_R`,
  `FTQCLean.Tower.CSS.WNumbering.tableauCert0R_Rec`: the listed parities vanish on its
  detector-consistent records.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

namespace Reflect

variable {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q')

omit [Fintype Q'] in
/-- **A decoded mask of distinct qubits** is the indicator of the qubits. -/
theorem decV_maskQ_apply (qs : List Q') (hqs : qs.Nodup) (q : Q') :
    decV N (maskQ N qs) q = if q ∈ qs then 1 else 0 := by
  induction qs with
  | nil => simp [maskQ, decV]
  | cons q' qs ih =>
    rw [List.nodup_cons] at hqs
    have hstep : decV N (maskQ N (q' :: qs)) q =
        F2.ofBool (decide (N.ι q' = N.ι q)) + decV N (maskQ N qs) q := by
      simp only [maskQ, List.foldr_cons, decV, b2f_testBit_xor, Nat.testBit_two_pow]
    rw [hstep, ih hqs.2]
    by_cases h : q' = q
    · subst h
      simp [hqs.1]
    · have hne : N.ι q' ≠ N.ι q := fun e => h (N.ι_injective e)
      simp [Ne.symm h, hne]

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

namespace LaneRef

section ColCurry

variable {T P μ : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype μ]
  [DecidableEq μ]

omit [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype μ] [DecidableEq μ] in
/-- Reading the logical columns as reference qubits is injective. -/
theorem colCurry_inj : Function.Injective
    (Noiseless.colCurry : Matrix (T → F2) (P → μ → F2) ℂ → Matrix (T → F2) (P × μ → F2) ℂ) := by
  intro A B h
  ext z w
  exact congrFun (congrFun h z) fun x => w x.1 x.2

omit [Fintype T] [Fintype P] [DecidableEq P] [Fintype μ] [DecidableEq μ] in
/-- Reading the logical columns as reference qubits commutes with junk states. -/
theorem colCurry_junk {J : Type} [Fintype J] [DecidableEq J] (a : J ↪ T) (χ : (J → F2) → ℂ)
    (M : Matrix (T → F2) (P → μ → F2) ℂ) :
    Noiseless.colCurry (Noiseless.junkMat a χ M) = Noiseless.junkMat a χ (Noiseless.colCurry M) :=
  rfl

end ColCurry

/-- A product over the lanes read at `|0…0⟩`. -/
theorem laneT_zero_zero {n K : ℕ} (M : Fin K → Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    laneT M 0 0 = ∏ a, M a 0 0 := rfl

end LaneRef

namespace CSS

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Logical vectors orthonormal for the dot product -/

section Logical

variable {B : Type} [Fintype B] [DecidableEq B] {K : ℕ} {C : CSSCode B} {L : Fin K → B → F2}

omit [DecidableEq B] in
/-- The logical vector `L a` reads the coefficient of `L a` in a logical word, for orthonormal
logical vectors. -/
theorem dotL_lword (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (x : Fin K → F2)
    (a : Fin K) : dotL (L a) (lword L x) = x a := by
  simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, lword, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h : ∀ c, ∑ i, L c i * L a i = if c = a then 1 else 0 := fun c => hLL c a
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [DecidableEq B] in
/-- **No nonzero logical word is a stabilizer**, for orthonormal logical vectors in the
normalizer. -/
theorem lword_mem_X (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (x : Fin K → F2)
    (hx : lword L x ∈ C.C_X) : x = 0 := by
  funext a
  rw [← dotL_lword hLL x a]
  exact dotL_eq_zero (hLd a) hx

omit [DecidableEq B] in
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

open Numbering (indOK synPos readPos dPrep zMq readout_zero mem_gAncN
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

section

variable (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0)
include hc

/-- **The initial tableau fixes the input** of a gate fragment that does not prepare, from the
check `Reflect.indCheck` (Gottesman, Section 5.1: the stabilizer of the encoded blocks). -/
theorem fixes_S0mR (k : Kind)
    (h : indOK (N.gposR K k) (N.HGR hK checks lg k) (N.S0mR hK checks lg k) = true) :
    ∀ e ∈ (N.S0mR hK checks lg k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gIn0R C L k))) := by
  intro e he τ
  rw [N.vec_gInR hK checks lg hc k]
  exact fixes_of_all _ (N.enum_NGR hK k) _ _ _ h e he τ

/-- **The initial tableau fixes the input** of error correction, from the check
`Reflect.indCheck` (Gottesman, Section 5.1). -/
theorem fixes_ecS0mR (h : indOK (N.eposR K) (N.HER hK checks lg) (N.ecS0mR hK checks lg) = true) :
    ∀ e ∈ (N.ecS0mR hK checks lg).map (decP (N.NER hK)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (eIn0R C L))) := by
  intro e he τ
  rw [N.vec_eInR hK checks lg hc]
  exact fixes_of_all _ (N.enum_NER hK) _ _ _ h e he τ

omit hc in
/-- **The initial tableau fixes the fresh input** of a preparation, from the check
`Reflect.indCheck`. -/
theorem fixes_S0fR (k : Kind) (h : indOK (N.gposR K k) (N.HFR hK k) (N.S0fR hK k) = true) :
    ∀ e ∈ (N.S0fR hK k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gFrR (D := D) K k))) := by
  intro e he τ
  rw [N.vec_gFrR hK k]
  exact fixes_of_all _ (N.enum_NGR hK k) _ _ _ h e he τ

end

/-- **The input read at `|0…0⟩`**: the register encoder has amplitude `encNorm C` on every
block there, for orthonormal logical vectors. -/
theorem vec_gIn0R_mul_zero (hL : ∀ x, lword L x ∈ C.C_X → x = 0) (k : Kind)
    (M : Matrix (Fin k.arity × Fin K → F2) (Fin k.arity × Fin K → F2) ℂ) :
    Tableau.vec (colCurry (gIn0R C L k) * M) (decV (N.NGR hK k) 0) =
      encNorm C ^ k.arity * M 0 0 := by
  rw [decV_zero]
  change (colCurry (gIn0R C L k) * M) 0 0 = _
  have hrow : ∀ x : Fin k.arity × Fin K → F2, colCurry (gIn0R C L k) 0 x =
      ∏ p : Fin k.arity, (if (fun a => x (p, a)) = 0 then encNorm C else 0) := fun x => by
    simp only [colCurry, regEncLoc, Pi.zero_apply, implies_true, ↓reduceIte, one_mul, renc_zero]
    exact Finset.prod_congr rfl fun p _ => rencV_zero hL _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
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

/-- The input of error correction is nonzero at `|0…0⟩` (Gottesman, Section 5.1). -/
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
    ∀ d ∈ ds, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0 := by
  intro d hd
  have ht' := ((N.isoG k).mem_detRecords_iff _ _ t).1 ht
  rw [(N.isoG k).posRec_eq]
  exact sgnBit_eq_zero_of_detCheck (N.nG k) (N.NGR hK k) (N.enum_NGR hK k) (fun _ => rfl)
    (N.gOps k) (N.valid_g k) (N.S0R hK checks lg k) ht' d _ (List.all_eq_true.1 h d hd)

/-- **The listed parities vanish on the detector-consistent records** of error correction. -/
theorem sgnBit_eq_zero_of_ecDetOKR (ds : List (List ℕ)) (h : N.ecDetOKR hK checks lg ds = true)
    {t : D.ec.Loc → F2}
    (ht : t ∈ detRecords D.ec (Unit × Fin K) ((N.ecS0mR hK checks lg).map (decP (N.NER hK)))) :
    ∀ d ∈ ds, sgnBit d (Frag.posOfLoc D.ec t) = 0 := by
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

/-- The initial tableau of a kind that does not prepare is the stabilizer of the encoded input. -/
theorem S0R_of_not_prep {k : Kind} (hk : ¬k.IsPrep) :
    N.S0R hK checks lg k = N.S0mR hK checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

/-- The initial tableau of a preparation is `Z` on every qubit. -/
theorem S0R_of_prep {k : Kind} (hk : k.IsPrep) : N.S0R hK checks lg k = N.S0fR hK k := by
  cases k <;> first | exact absurd hk id | rfl

/-- The checks of the input of a kind that does not prepare are those of the encoded input. -/
theorem HInR_of_not_prep {k : Kind} (hk : ¬k.IsPrep) :
    N.HInR hK checks lg k = N.HGR hK checks lg k := by
  cases k <;> first | exact absurd trivial hk | rfl

/-- The checks of the input of a preparation are those of the fresh input. -/
theorem HInR_of_prep {k : Kind} (hk : k.IsPrep) : N.HInR hK checks lg k = N.HFR hK k := by
  cases k <;> first | exact absurd hk id | rfl

/-- The checks of a kind contain the check that its initial tableau fixes its input. -/
theorem kindOKR_in {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true) :
    indOK (N.gposR K k) (N.HInR hK checks lg k) (N.S0R hK checks lg k) = true := by
  cases k <;> simp only [kindOKR, Bool.and_eq_true] at h
  all_goals first | exact h.1.1.1 | exact h.1.1 | exact h.1

/-- The checks of a gate that neither prepares nor measures contain its factorization. -/
theorem kindOKR_gate {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true)
    (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) :
    N.certOKR hK checks lg k (N.gAncN k) (N.gateTmR hK checks lg k) 0 = true := by
  cases k <;> first | exact absurd trivial hp | exact absurd trivial hm |
    (simp only [kindOKR, Bool.and_eq_true] at h; exact h.2)

/-- The parts of the checks of a preparation. -/
theorem kindOKR_prep {k : Kind} (h : N.kindOKR hK checks lg dZero dPlus k = true)
    (hk : k.IsPrep) :
    indOK (N.gposR K k) (N.HGR hK checks lg k) (N.S0mR hK checks lg k) = true ∧
      N.detOKR hK checks lg k (dPrep dZero dPlus k) = true ∧
      N.certOKR hK checks lg k (N.gAncN k) (N.prepTmR hK checks lg k) 0 = true := by
  cases k <;> first | exact absurd hk id |
    (simp only [kindOKR, Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.1.2, h.2⟩)

/-- The parts of the checks of a measurement. -/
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

/-- The parts of the checks of error correction. -/
theorem ecOKR_parts {dEC : List (List ℕ)} (h : N.ecOKR hK checks lg dEC = true) :
    indOK (N.eposR K) (N.HER hK checks lg) (N.ecS0mR hK checks lg) = true ∧
      N.ecDetOKR hK checks lg dEC = true ∧
      checkCert (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg) 0
        (searchW (N.eposR K) N.eAncN (N.runER hK checks lg) (N.ecS0mR hK checks lg)) = true := by
  simp only [ecOKR, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### The logical instructions of a preparation on the reference lanes -/

/-- The logical preparations on the lanes are valid instructions on the reference qubits. -/
theorem valid_prepLR (k : Kind) : ∀ o ∈ N.prepLR hK k, (N.refR hK k).Valid o := by
  intro o ho
  obtain ⟨a, -, ho⟩ := List.mem_flatMap.1 ho
  simp only [prepLane, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · exact N.valid_laneOp hK k a
  · exact ⟨by rw [Num.dq_ι], by rw [Num.dq_ι], fun h => by simp at h, fun _ => rfl⟩

omit N in
/-- The projection of a measurement of `Z` with outcome `0` is `|0⟩⟨0|`. -/
theorem measP_Z_zero : measP .measZ 0 = freshProj := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [measP, measPsi, freshProj]

/-- **The logical preparations on every lane, each followed by a measurement of `Z` with
outcome `0`, multiply to the product over the lanes** of the one-qubit preparation followed by
`|0⟩⟨0|`. -/
theorem prod_toOps_prepLR (k : Kind) :
    (((N.refR hK k).toOps (N.prepLR hK k) (N.valid_prepLR hK k)).map (·.locMat 0)).prod =
      LaneRef.laneT fun _ => (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj := by
  rw [← LaneRef.prod_placeAlong_lanes]
  refine Num.prod_map_toOps_flatMap _ _ _ _ _ _ fun a _ => ?_
  unfold prepLane
  intro h'
  rw [Num.prod_map_toOps_pair, toOp_laneOp, Op.locMat_map, ManyBody.placeAlong_mul]
  refine congrArg (_ * ·) ?_
  have hq : (N.refR hK k).toOp ⟨.measZ, (N.refR hK k).ι (⟨0, k.arity_pos⟩, a),
      (N.refR hK k).ι (⟨0, k.arity_pos⟩, a)⟩ (h' _ (by simp)) =
      (⟨.measZ, .refl _⟩ : Op (Fin Kind.measZ.arity)).map
        (⟨fun _ => (⟨0, k.arity_pos⟩, a), by
          intro i j _
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          exact Fin.ext (by omega)⟩ :
          Fin Kind.measZ.arity ↪ Fin k.arity × Fin K) := by
    simp only [Num.toOp, Op.map]
    congr 1
    exact Function.Embedding.ext fun i => by
      change (N.refR hK k).dq (if i.val = 0 then _ else _) = _
      split_ifs <;> exact Num.dq_ι _ _
  rw [hq, Op.locMat_map, locMat_meas .measZ trivial, measP_Z_zero, Op.placeAlong_placeAt,
    Op.placeAlong_placeAt]
  rfl

omit N in
/-- The logical preparation on every lane followed by `|0⟩⟨0|`, as a product over the lanes. -/
theorem prepMat_submatrix (k : Kind) (hk : k.IsPrep) :
    (k.laneMat (0 : Fin K → F2) * ManyBody.placeAt (X := fun _ : Fin k.arity => Fin K → F2)
        ⟨0, k.arity_pos⟩ (regFreshProj (Fin K → F2))).submatrix (LaneRef.cur k.arity K)
        (LaneRef.cur k.arity K) =
      LaneRef.laneT fun _ => (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj := by
  rw [← submatrix_mul_equiv _ _ _ (LaneRef.cur k.arity K), LaneRef.laneMat_submatrix,
    ← LaneRef.laneT_mul]
  congr 1
  cases k <;> first | exact absurd hk id | exact LaneRef.placeAt_regFreshProj_submatrix

/-! ### The outputs of the measurements -/

omit N in
/-- **The output of a measurement with outcomes `m`** on a block in `|0…0⟩`: every lane is in the
eigenstate of the measured operator (the register form of `CSS.Numbering.mOut_apply`). -/
theorem mOutR_apply {B A : Type} [Fintype B] [Fintype A]
    (k : Kind) (hk : k.IsMeas) (m : Fin K → F2) (x : Fin k.arity × B ⊕ A → F2)
    (y : Fin k.arity → Fin K → F2) :
    (regEncLoc (fun j (b : B) => (.inl (j, b) : Fin k.arity × B ⊕ A)) Sum.inr
      (fun _ => LaneRef.measEncR B k m) * k.laneMat m) x y =
      if x = 0 then ∏ a, star (measPsi k (m a) (y ⟨0, k.arity_pos⟩ a)) else 0 := by
  classical
  have h1 : ∀ i : Fin k.arity, i = ⟨0, k.arity_pos⟩ := fun i => by
    cases k <;> first | exact absurd hk id |
      exact Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
  let _ : Unique (Fin k.arity) := ⟨⟨⟨0, k.arity_pos⟩⟩, h1⟩
  set p0 : Fin k.arity := ⟨0, k.arity_pos⟩
  rw [Matrix.mul_apply]
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl]
    have hs : ∀ w : Fin k.arity → Fin K → F2,
        regEncLoc (fun j (b : B) => (.inl (j, b) : Fin k.arity × B ⊕ A)) Sum.inr
          (fun _ => LaneRef.measEncR B k m) 0 w * k.laneMat m w y =
        ∏ a, (star (measPsi k (m a) (w p0 a)) *
          (measPsi k (m a) (w p0 a) * star (measPsi k (m a) (y p0 a)))) := fun w => by
      rw [LaneRef.laneMat_meas_apply hk]
      simp only [regEncLoc, Pi.zero_apply, implies_true, ↓reduceIte, one_mul,
        Fintype.prod_unique, LaneRef.measEncR, measP]
      rw [ite_eq_left (show (fun _ : B => (0 : F2)) = 0 from rfl), ← prod_mul_distrib]
      rfl
    rw [Finset.sum_congr rfl fun w _ => hs w]
    rw [Kind.sum_prod_lanes (μ := Fin K) (n := k.arity) (fun a z =>
      star (measPsi k (m a) (z p0)) * (measPsi k (m a) (z p0) * star (measPsi k (m a) (y p0 a))))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin k.arity) F2) (fun z =>
      star (measPsi k (m a) (z p0)) * (measPsi k (m a) (z p0) * star (measPsi k (m a) (y p0 a))))
      (fun v =>
      star (measPsi k (m a) v) * (measPsi k (m a) v * star (measPsi k (m a) (y p0 a))))
      (fun z => rfl)]
    simp only [← mul_assoc, ← Finset.sum_mul, norm_measPsi, one_mul]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : regEncLoc (fun j (b : B) => (.inl (j, b) : Fin k.arity × B ⊕ A)) Sum.inr
        (fun _ => LaneRef.measEncR B k m) x w = 0 := by
      simp only [regEncLoc, Fintype.prod_unique]
      by_cases ha : ∀ a, x (Sum.inr a) = 0
      · have hb : (fun b => x (Sum.inl (default, b))) ≠ 0 := by
          intro hb
          apply hx
          funext q
          rcases q with ⟨j, b⟩ | a
          · rw [Subsingleton.elim j default]
            exact congrFun hb b
          · exact ha a
        simp [LaneRef.measEncR, hb]
      · simp [ha]
    rw [h0, zero_mul]

omit N in
/-- Flipping the lane `a` multiplies the eigenstates of `X` on all lanes by the sign of the
outcome of `a` (Gottesman, Section 13.1: `X|±⟩ = ±|±⟩`). -/
theorem prod_measPsi_X_flip (m v : Fin K → F2) (a : Fin K) :
    ∏ b, star (measPsi .measX (m b) ((v + Pi.single a 1 : Fin K → F2) b)) =
      F2.sign ℂ (m a) * ∏ b, star (measPsi .measX (m b) (v b)) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ a), ← Finset.mul_prod_erase univ _ (mem_univ a),
    Finset.prod_congr rfl fun b hb => by
      rw [Pi.add_apply, Pi.single_apply, ite_eq_right (Finset.ne_of_mem_erase hb), add_zero],
    ← mul_assoc]
  congr 1
  rw [Pi.add_apply, Pi.single_eq_same]
  generalize m a = x
  generalize v a = w
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one w with rfl | rfl <;>
    simp [measPsi, star_c2, CharTwo.add_self_eq_zero]

omit N in
/-- The normalization `1/√2` is nonzero. -/
theorem c2_ne_zero : c2 ≠ 0 := by
  intro h
  have := c2_mul_c2
  rw [h, zero_mul] at this
  norm_num at this

/-! ### The factorizations -/

variable (hc : ∀ y x, y + lword L x ∈ C.C_X ↔
  (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0)
  (hL : ∀ x, lword L x ∈ C.C_X → x = 0)
include hc hL

/-- **The factorization of a gate fragment** that neither prepares nor measures, on `K` logical
qubits: its output is its input followed by the logical gate on every lane, up to a junk state
on the ancillas. -/
theorem gate_certR (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas)
    (hok : N.kindOKR hK checks lg dZero dPlus k = true) (t : (D.gate k).Loc → F2) :
    ∃ χ, (D.gate k).locOp t * gIn0R C L k = junkMat Function.Embedding.inr χ
      (gIn0R C L k * k.laneMat 0) := by
  have hin := N.kindOKR_in hK hok
  rw [N.HInR_of_not_prep hK hp, N.S0R_of_not_prep hK hp] at hin
  have hS : ∀ e ∈ (N.S0R hK checks lg k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gIn0R C L k))) := by
    rw [N.S0R_of_not_prep hK hp]
    exact N.fixes_S0mR hK checks lg hc k hin
  set t' := t ∘ (N.isoG k).e
  have hT := fixes_runM_ref (N.refR hK k) (N.NGR hK k) (N.enum_NGR hK k) (N.NGR_inr hK k)
    (N.laneOps hK k) (N.valid_laneOps hK k) (N.len k) (Frag.posOfLoc (N.nf k) t')
    (N.posRec_nf_eq_zero k t') (N.S0R hK checks lg k) (colCurry (gIn0R C L k))
    (fun e he => hS e he _)
  rw [N.prod_toOps_laneOps hK k 0] at hT
  have hnz := N.vec_gIn0R_mul_zero hK hL k (LaneRef.laneT fun _ =>
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)
  obtain ⟨χ, hχ⟩ := exists_eq_junkMat_of_cert (factorCert_of_checkCert (N.nG k) (N.NGR hK k)
    (N.enum_NGR hK k) (fun _ => rfl) (N.gOps k) (N.valid_g k) Function.Embedding.inr
    (N.gAncN k) (N.mem_gAncN k) (N.exists_of_mem_gAncN k) (N.S0R hK checks lg k)
    (N.gateTmR hK checks lg k) _ _ t' (fun e he => hS e he _) hT 0
    (by rw [hnz, LaneRef.laneT_zero_zero]; exact mul_ne_zero (pow_ne_zero _ encNorm_ne_zero)
          (Finset.prod_ne_zero_iff.2 fun _ _ => locMat_zero_zero_ne_zero k hm))
    _ (N.kindOKR_gate hK hok hp hm))
  refine ⟨χ, LaneRef.colCurry_injective ?_⟩
  rw [← mul_colCurry, (N.isoG k).locOp_eq t, hχ, LaneRef.colCurry_junkMat, LaneRef.colCurry_mul,
    LaneRef.laneMat_submatrix]
  rfl

/-- **The factorization of a preparation**, on `K` logical qubits: its output is the encoded
fresh block prepared by the logical preparation on every lane, up to a junk state on the
ancillas, at a record where the listed parities determine the tracked frame. -/
theorem prep_certR (k : Kind) (hk : k.IsPrep) (hok : N.kindOKR hK checks lg dZero dPlus k = true)
    (htr : ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    (t : (D.gate k).Loc → F2) (hE : (D.gate k).locOp t * gFrR (D := D) K k ≠ 0) :
    ∃ χ, (D.gate k).locOp t * gFrR (D := D) K k = junkMat Function.Embedding.inr χ
      (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
        (fun j => renc C L (blockFrame ((gadgets D).track k 0 t) j)) *
        (k.laneMat 0 * ManyBody.placeAt (X := fun _ : Fin k.arity => Fin K → F2)
          ⟨0, k.arity_pos⟩ (regFreshProj (Fin K → F2)))) := by
  obtain ⟨hin, hdet, hck⟩ := N.kindOKR_prep hK hok hk
  have hinF := N.kindOKR_in hK hok
  rw [N.HInR_of_prep hK hk, N.S0R_of_prep hK hk] at hinF
  have hS : ∀ e ∈ (N.S0R hK checks lg k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gFrR (D := D) K k))) := by
    rw [N.S0R_of_prep hK hk]
    exact N.fixes_S0fR hK k hinF
  have hE' : (D.gate k).locOp t * colCurry (gFrR (D := D) K k) ≠ 0 := by
    rw [mul_colCurry]
    exact colCurry_ne_zero hE
  have hR := mem_detRecords_of_ne_zero (D.gate k) _ _ t (fun e he => hS e he _) hE'
  have htr0 := htr t (N.sgnBit_eq_zero_of_detOKR hK checks lg k _ hdet hR)
  have h1 : (fun j => renc C L (blockFrame ((gadgets D).track k 0 t) j)) =
      fun _ => renc C L 0 := by
    funext j
    rw [htr0]
    exact congrArg _ (blockFrame_zero (B := D.B) j)
  rw [h1]
  set t' := t ∘ (N.isoG k).e
  have hT := fixes_runM_ref (N.refR hK k) (N.NGR hK k) (N.enum_NGR hK k) (N.NGR_inr hK k)
    (N.prepLR hK k) (N.valid_prepLR hK k) (N.len k) (Frag.posOfLoc (N.nf k) t')
    (N.posRec_nf_eq_zero k t') (N.S0mR hK checks lg k) (colCurry (gIn0R C L k))
    (fun e he => N.fixes_S0mR hK checks lg hc k hin e he _)
  rw [N.prod_toOps_prepLR hK k] at hT
  have hnz := N.vec_gIn0R_mul_zero hK hL k (LaneRef.laneT fun _ =>
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
      ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)
  obtain ⟨χ, hχ⟩ := exists_eq_junkMat_of_cert (factorCert_of_checkCert (N.nG k) (N.NGR hK k)
    (N.enum_NGR hK k) (fun _ => rfl) (N.gOps k) (N.valid_g k) Function.Embedding.inr
    (N.gAncN k) (N.mem_gAncN k) (N.exists_of_mem_gAncN k) (N.S0R hK checks lg k)
    (N.prepTmR hK checks lg k) _ _ t' (fun e he => hS e he _) hT 0
    (by
      rw [hnz, LaneRef.laneT_zero_zero]
      refine mul_ne_zero (pow_ne_zero _ encNorm_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => ?_)
      rw [mul_placeAt_freshProj_zero]
      exact locMat_zero_zero_ne_zero k (by cases k <;> first | exact absurd hk id | exact id))
    _ hck)
  refine ⟨χ, LaneRef.colCurry_injective ?_⟩
  rw [← mul_colCurry, (N.isoG k).locOp_eq t, hχ, LaneRef.colCurry_junkMat, LaneRef.colCurry_mul,
    prepMat_submatrix k hk]

omit hL in
/-- **The factorization of a measurement**, on `K` logical qubits: its output is the block in
`|0…0⟩` with every lane in the eigenstate of the measured operator, with the outcome of the lane
`a` read from the record by the decoders of `a`, up to a junk state on the whole fragment. -/
theorem meas_certR (hC : C.IsSelfDual) (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (decZ decX : Fin K → (D.B → F2) → F2)
    (hdec : ∀ a k, k.IsMeas → ∀ u ∈ C.C_X.dual,
      (D.withDec (decZ a) (decX a)).dec k u = dotL (L a) u)
    (k : Kind) (hk : k.IsMeas) (hok : N.kindOKR hK checks lg dZero dPlus k = true)
    (t : (D.gate k).Loc → F2) (hE : (D.gate k).locOp t * gIn0R C L k ≠ 0) :
    ∃ χ, (D.gate k).locOp t * gIn0R C L k = junkMat (Function.Embedding.refl _) χ
      (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr
        (fun _ => LaneRef.measEncR D.B k ((rgadgets D decZ decX).lread k 0 t)) *
        k.laneMat ((rgadgets D decZ decX).lread k 0 t)) := by
  have hp := Kind.not_isPrep_of_isMeas hk
  have hin := N.kindOKR_in hK hok
  rw [N.HInR_of_not_prep hK hp, N.S0R_of_not_prep hK hp] at hin
  have hS : ∀ e ∈ (N.S0R hK checks lg k).map (decP (N.NGR hK k)), ∀ τ,
      e.Fixes τ (Tableau.vec (colCurry (gIn0R C L k))) := by
    rw [N.S0R_of_not_prep hK hp]
    exact N.fixes_S0mR hK checks lg hc k hin
  obtain ⟨hdet, hck, hnoTr⟩ := N.kindOKR_meas hK hok hk
  have hE' : (D.gate k).locOp t * colCurry (gIn0R C L k) ≠ 0 := by
    rw [mul_colCurry]
    exact colCurry_ne_zero hE
  have hR := mem_detRecords_of_ne_zero (D.gate k) _ _ t (fun e he => hS e he _) hE'
  have hch := N.checks_strR hK checks lg k hk hdet hR
  obtain ⟨hmem, hlg⟩ := mem_dual_of_rchecks hC hLd hLL checks lg hc _ hch
  set t' := t ∘ (N.isoG k).e
  have hrd : ∀ a, (rgadgets D decZ decX).lread k 0 t a =
      sgnBit (readPos (lg a)) (Frag.posOfLoc (N.nf k) t') := by
    intro a
    change (D.withDec (decZ a) (decX a)).dec k (D.str k t + D.part k (blockFrame 0 _)) = _
    rw [blockFrame_zero, map_zero, add_zero, hdec a k hk _ hmem, ← hlg a, ← (N.isoG k).posRec_eq,
      readPos, sgnBit, List.map_map]
    congr 1
    exact List.map_congr_left fun b _ => str_eq_posRec D k hk t b
  generalize (rgadgets D decZ decX).lread k 0 t = m at hrd ⊢
  set p0 : Fin k.arity := ⟨0, k.arity_pos⟩
  set W := colCurry (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc))
    Sum.inr (fun _ => LaneRef.measEncR D.B k m) * k.laneMat m) with hWdef
  have hW : ∀ u, Tableau.vec W u = if (fun q => u (Sum.inl q)) = 0 then
      ∏ a, star (measPsi k (m a) (u (Sum.inr (p0, a)))) else 0 := fun u =>
    mOutR_apply k hk m _ _
  have hι : ∀ a : Fin K, (N.NGR hK k).ι (.inr (p0, a)) = N.gBase k + a.val := fun a => by
    change N.gBase k + (0 * K + a.val) = _
    rw [zero_mul, zero_add]
  have hfix : ∀ g ∈ (N.measTmR hK lg k).map (decP (N.NGR hK k)),
      g.Fixes (Frag.posOfLoc (N.nf k) t') (Tableau.vec W) := by
    intro g hg
    simp only [measTmR, List.map_append, List.mem_append, List.map_map, List.mem_map,
      Function.comp_apply] at hg
    rcases hg with ⟨q, -, rfl⟩ | ⟨a, -, rfl⟩
    · refine fixes_zM (N.NGR hK k) (by rw [Num.dq_ι]) [] _ _ fun u hu => ?_
      rw [hW u] at hu
      rw [Num.dq_ι, sgnBit_nil]
      by_cases h : (fun q => u (Sum.inl q)) = 0
      · exact congrFun h q
      · exact absurd (ite_eq_right h) hu
    · cases k <;> try exact absurd hk id
      · change (decP _ ⟨0, 2 ^ (N.gBase .measZ + a.val), 0, readPos (lg a)⟩).Fixes _ _
        rw [← hι a]
        refine fixes_zM (N.NGR hK _) (by rw [Num.dq_ι]) _ _ _ fun u hu => ?_
        rw [hW u] at hu
        rw [Num.dq_ι, ← hrd a]
        by_cases h : (fun q => u (Sum.inl q)) = 0
        · rw [ite_eq_left h] at hu
          have h1 := Finset.prod_ne_zero_iff.1 hu a (mem_univ a)
          by_contra h'
          exact h1 (by simp [measPsi, h'])
        · exact absurd (ite_eq_right h) hu
      · change (decP _ ⟨2 ^ (N.gBase .measX + a.val), 0, 0, readPos (lg a)⟩).Fixes _ _
        rw [← hι a]
        refine fixes_xM (N.NGR hK _) (by rw [Num.dq_ι]) _ _ _ fun u => ?_
        rw [Num.dq_ι, ← hrd a, hW, hW]
        have hl : (fun q => (u + Pi.single (Sum.inr (p0, a)) 1 :
            (Fin Kind.measX.arity × D.B ⊕ D.GAnc) ⊕ Fin Kind.measX.arity × Fin K → F2)
              (Sum.inl q)) =
            fun q => u (Sum.inl q) := by
          funext q
          simp
        have hr : (fun b => (u + Pi.single (Sum.inr (p0, a)) 1 :
            (Fin Kind.measX.arity × D.B ⊕ D.GAnc) ⊕ Fin Kind.measX.arity × Fin K → F2)
              (Sum.inr (p0, b))) =
            (fun b => u (Sum.inr (p0, b))) + Pi.single a 1 := by
          funext b
          simp [Pi.single_apply]
        rw [hl]
        split_ifs
        · have h2 := prod_measPsi_X_flip m (fun b => u (Sum.inr (p0, b))) a
          rw [← hr] at h2
          exact h2
        · rw [mul_zero]
  obtain ⟨cm, hcm, hck'⟩ : ∃ cm, Tableau.vec W (decV (N.NGR hK k) cm) ≠ 0 ∧
      checkCert (N.gposR K k) (N.gQN k) (N.runGR hK checks lg k) (N.measTmR hK lg k) cm
        (searchW (N.gposR K k) (N.gQN k) (N.runGR hK checks lg k) (N.measTmR hK lg k)) = true := by
    cases k <;> try exact absurd hk id
    · set qs := ((List.finRange K).filter (fun a => m a = 1)).map
        (fun a => (Sum.inr (p0, a) : (Fin Kind.measZ.arity × D.B ⊕ D.GAnc) ⊕
          Fin Kind.measZ.arity × Fin K))
      have hnd : qs.Nodup := ((List.nodup_finRange K).filter _).map (by
        intro a b h
        simpa using h)
      refine ⟨maskQ (N.NGR hK _) qs, ?_, ?_⟩
      · rw [hW, ite_eq_left (funext fun q => by rw [decV_maskQ_apply _ _ hnd]; simp [qs])]
        refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
        rw [decV_maskQ_apply _ _ hnd]
        rcases F2.eq_zero_or_eq_one (m a) with h | h <;> simp [qs, h, measPsi]
      · rw [checkCert_of_tr_eq_nil _ _ _ _ _ _ (List.isEmpty_iff.1 (hnoTr rfl))]
        exact hck
    · refine ⟨0, ?_, hck⟩
      rw [decV_zero, hW]
      simp [measPsi, c2_ne_zero]
      rfl
  obtain ⟨χ, hχ⟩ := exists_eq_junkMat_of_cert (factorCert_of_checkCert (N.nG k) (N.NGR hK k)
    (N.enum_NGR hK k) (fun _ => rfl) (N.gOps k) (N.valid_g k) (Function.Embedding.refl _)
    (N.gQN k) (fun j => List.mem_map.2 ⟨j, N.mem_gQs k j, rfl⟩)
    (fun n hn => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hn
      exact ⟨q, rfl⟩)
    (N.S0R hK checks lg k) (N.measTmR hK lg k) _ W t' (fun e he => hS e he _) hfix cm hcm _ hck')
  refine ⟨χ, LaneRef.colCurry_inj ?_⟩
  rw [← mul_colCurry, (N.isoG k).locOp_eq t, hχ, LaneRef.colCurry_junk]

/-- **The factorization of error correction**, on `K` logical qubits: its output is its input,
up to a junk state on the ancillas, at a record where the listed parities determine the tracked
frame. -/
theorem ec_certR {dEC : List (List ℕ)} (hok : N.ecOKR hK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) → D.ecTrack 0 t =
      0)
    (t : D.ec.Loc → F2) (hE : D.ec.locOp t * eIn0R C L ≠ 0) :
    ∃ χ, D.ec.locOp t * eIn0R C L = junkMat Function.Embedding.inr χ
      (regEncLoc (fun (_ : Unit) (b : D.B) => (.inl b : D.B ⊕ D.EAnc)) Sum.inr
        (fun _ => renc C L (D.ecTrack 0 t))) := by
  obtain ⟨hin, hdet, hck⟩ := N.ecOKR_parts hK hok
  have hS := N.fixes_ecS0mR hK checks lg hc hin
  have hE' : D.ec.locOp t * colCurry (eIn0R C L) ≠ 0 := by
    rw [mul_colCurry]
    exact colCurry_ne_zero hE
  have hR := mem_detRecords_of_ne_zero D.ec _ _ t (fun e he => hS e he _) hE'
  rw [hecT t (N.sgnBit_eq_zero_of_ecDetOKR hK checks lg dEC hdet hR)]
  obtain ⟨χ, hχ⟩ := exists_eq_junkMat_of_cert (factorCert_of_checkCert N.nE (N.NER hK)
    (N.enum_NER hK) (fun _ => rfl) N.eOps N.valid_e Function.Embedding.inr N.eAncN
    (fun j => List.mem_map.2 ⟨j, N.mem_es j, rfl⟩)
    (fun n hn => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
      exact ⟨j, rfl⟩)
    (N.ecS0mR hK checks lg) (N.ecS0mR hK checks lg) _ _ (t ∘ N.isoE.e) (fun e he => hS e he _)
    (fun e he => hS e he _) 0 (N.vec_eIn0R_zero hK hL) _ hck)
  refine ⟨χ, LaneRef.colCurry_inj ?_⟩
  rw [← mul_colCurry, N.isoE.locOp_eq t, hχ, LaneRef.colCurry_junk]

omit hL

/-! ### The certificate of the fault-free register fragments -/

/-- **The certificate of the fault-free fragments of the register gadgets of a CSS code** at
frame `0`, from the finite checks of a wide numbering (Gottesman, Section 13.1, on the
`K_{r_l}` logical qubits of a block of `Q_{r_l}`, Yamasaki–Koashi, arXiv:2207.08826v3): the
encoder is the register encoder `CSS.renc C L`, the initial tableaus are the masks of the
numbering on the reference lanes, and every factorization is read from a finite check
(`Reflect.factorCert_of_checkCert`).

**Scope restriction (Yamasaki–Koashi, register gadgets of CSS codes):** self-dual CSS codes,
gadgets acting on all logical qubits of a block, logical vectors orthonormal for the dot
product; documented in `docs/paper-gaps/yk22_registers.tex`. -/
noncomputable def tableauCert0R (hC : C.IsSelfDual) (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (decZ decX : Fin K → (D.B → F2) → F2)
    (hdec : ∀ a k, k.IsMeas → ∀ u ∈ C.C_X.dual,
      (D.withDec (decZ a) (decX a)).dec k u = dotL (L a) u)
    (hok : ∀ k, N.kindOKR hK checks lg dZero dPlus k = true)
    (htr : ∀ k, k.IsPrep → ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    {dEC : List (List ℕ)} (hecok : N.ecOKR hK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) →
      D.ecTrack 0 t = 0) :
    (rgadgets D decZ decX).RTableauCert0 where
  enc := renc C L
  enc_isometry := renc_isometry (lword_mem_X hLd hLL)
  enc_frame := renc_frame
  measEnc k m := LaneRef.measEncR D.B k m
  measEnc_zero _ _ _ _ h := LaneRef.measEncR_ne_zero D.B h
  measEnc_proj := LaneRef.measEncR_proj D.B
  gate_cert k hp hm t _ := by
    obtain ⟨χ, hχ⟩ := N.gate_certR hK hc (lword_mem_X hLd hLL) k hp hm (hok k) t
    refine ⟨χ, hχ.trans ?_⟩
    have h2 : (gadgets D).track k 0 t = 0 := CSS.gate_track D k hm hp t
    have h1 : (fun _ : Fin k.arity => renc C L 0) =
        fun j => renc C L (blockFrame ((gadgets D).track k 0 t) j) := by
      funext j
      rw [h2]
      exact congrArg _ (blockFrame_zero (B := D.B) j).symm
    exact congrArg (fun ω => junkMat Function.Embedding.inr χ
      (regEncLoc (fun j (b : D.B) => (.inl (j, b) : Fin k.arity × D.B ⊕ D.GAnc)) Sum.inr ω *
        k.laneMat 0)) h1
  prep_cert k hk t hE := N.prep_certR hK hc (lword_mem_X hLd hLL) k hk (hok k) (htr k hk) t hE
  meas_cert k hk t hE := N.meas_certR hK hc hC hLd hLL decZ decX hdec k hk (hok k) t hE
  ec_cert t hE := N.ec_certR hK hc (lword_mem_X hLd hLL) hecok hecT t hE
  S₀ k := (N.S0R hK checks lg k).map (decP (N.NGR hK k))
  ecS₀ := (N.ecS0mR hK checks lg).map (decP (N.NER hK))
  S₀_fixes k hk := by
    have hin := N.kindOKR_in hK (hok k)
    rw [N.HInR_of_not_prep hK hk, N.S0R_of_not_prep hK hk] at hin
    rw [N.S0R_of_not_prep hK hk]
    exact N.fixes_S0mR hK checks lg hc k hin
  S₀_fixes_prep k hk := by
    have hin := N.kindOKR_in hK (hok k)
    rw [N.HInR_of_prep hK hk, N.S0R_of_prep hK hk] at hin
    rw [N.S0R_of_prep hK hk]
    exact N.fixes_S0fR hK k hin
  ecS₀_fixes := N.fixes_ecS0mR hK checks lg hc (N.ecOKR_parts hK hecok).1

/-- **The listed parities of a gate fragment vanish on the detector-consistent records of the
certificate** `CSS.WNumbering.tableauCert0R`. -/
theorem tableauCert0R_R (hC : C.IsSelfDual) (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (decZ decX : Fin K → (D.B → F2) → F2)
    (hdec : ∀ a k, k.IsMeas → ∀ u ∈ C.C_X.dual,
      (D.withDec (decZ a) (decX a)).dec k u = dotL (L a) u)
    (hok : ∀ k, N.kindOKR hK checks lg dZero dPlus k = true)
    (htr : ∀ k, k.IsPrep → ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    {dEC : List (List ℕ)} (hecok : N.ecOKR hK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) →
      D.ecTrack 0 t = 0) (k : Kind) (ds : List (List ℕ))
    (h : N.detOKR hK checks lg k ds = true) :
    ∀ t ∈ (N.tableauCert0R hK hc hC hLd hLL decZ decX hdec hok htr hecok hecT).R k,
      ∀ d ∈ ds, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0 :=
  fun _ ht => N.sgnBit_eq_zero_of_detOKR hK checks lg k ds h ht

/-- **The listed parities of error correction vanish on the detector-consistent records of the
certificate** `CSS.WNumbering.tableauCert0R`. -/
theorem tableauCert0R_Rec (hC : C.IsSelfDual) (hLd : ∀ a, L a ∈ C.C_X.dual)
    (hLL : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0) (decZ decX : Fin K → (D.B → F2) → F2)
    (hdec : ∀ a k, k.IsMeas → ∀ u ∈ C.C_X.dual,
      (D.withDec (decZ a) (decX a)).dec k u = dotL (L a) u)
    (hok : ∀ k, N.kindOKR hK checks lg dZero dPlus k = true)
    (htr : ∀ k, k.IsPrep → ∀ t : (D.gate k).Loc → F2,
      (∀ d ∈ dPrep dZero dPlus k, sgnBit d (Frag.posOfLoc (D.gate k) t) = 0) →
        (gadgets D).track k 0 t = 0)
    {dEC : List (List ℕ)} (hecok : N.ecOKR hK checks lg dEC = true)
    (hecT : ∀ t : D.ec.Loc → F2, (∀ d ∈ dEC, sgnBit d (Frag.posOfLoc D.ec t) = 0) →
      D.ecTrack 0 t = 0) (ds : List (List ℕ)) (h : N.ecDetOKR hK checks lg ds = true) :
    ∀ t ∈ (N.tableauCert0R hK hc hC hLd hLL decZ decX hdec hok htr hecok hecT).Rec,
      ∀ d ∈ ds, sgnBit d (Frag.posOfLoc D.ec t) = 0 :=
  fun _ ht => N.sgnBit_eq_zero_of_ecDetOKR hK checks lg ds h ht

end WNumbering

end CSS

end FTQCLean.Tower
