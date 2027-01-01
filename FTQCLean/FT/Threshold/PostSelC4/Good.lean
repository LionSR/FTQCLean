/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Frame

/-!
# Good locations carry no reduced fault

For faults `Φ` of `FT(C)` that pass every predicted check, the reduced faults of `C`
(`PostSelC4.Compile.redF`) vanish at every good location. Along the circuit, a good location `x`
whose inputs from good locations carry no parity passes the checks of its extended rectangle with
the faults of its counted region (`PostSelC4.Compile.extAcc_of_accF`); since these are at most two
and not malignant, the rectangle is correct (`PostSelC4.Compile.extOK_of_good`). So the parity
leaving `x` towards a good location, or through a clean error detection, vanishes
(`PostSelC4.Compile.pOut_eq_false_of_good`), and the effect of the gadget of `x` on each such
output, and on the outcome of a measurement, is undone by the frames entering `x`
(`PostSelC4.Compile.good_out`, `PostSelC4.Compile.good_meas`).

## Main statements

* `PostSelC4.Compile.redF_eq_zero_of_notMem_badSet`: the reduced faults vanish at good locations.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§6.2, 11.1 (a good exRec is correct); D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definitions
14.2–14.4, 14.7.
-/

open Finset CSSTower

namespace PostSelC4.Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-! ### Without faults the effects vanish -/

theorem lin_lrun_zero (qs as : List ℕ) (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) :
    lin qs as (lrun os n p 0 0 0) = false :=
  (congrArg _ (lrun_zero os n p)).trans (lin_zero qs as)

theorem edTau_zero (p : AGP.Pic) : edTau p 0 = false := lin_lrun_zero _ _ _ _ _

theorem edPar_zero (p : AGP.Pic) : edPar p 0 = false := lin_lrun_zero _ _ _ _ _

theorem edSig_zero (p : AGP.Pic) : edSig p 0 = false := lin_lrun_zero _ _ _ _ _

theorem gadLam_zero (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) :
    gadLam os n p b 0 = false := lin_lrun_zero _ _ _ _ _

theorem gadMu_zero (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) :
    gadMu os n p b 0 = false := lin_lrun_zero _ _ _ _ _

theorem measLam_zero (b : Bool) (p : AGP.Pic) : measLam b p 0 = false := lin_lrun_zero _ _ _ _ _

theorem measMu_zero (b : Bool) (p : AGP.Pic) : measMu b p 0 = false := lin_lrun_zero _ _ _ _ _

theorem picF_zero (p : AGP.Pic) : picF p 0 = 0 := by
  cases p <;> rfl

theorem pullF_eq_zero {L' : Type} {n : ℕ} {lab : Fin n → L'} {F : L' → PF}
    (h : ∀ a, F (lab a) = 0) : pullF lab F = 0 := by
  funext a
  unfold pullF
  split_ifs
  · exact h _
  · rfl

/-- The faults of a list of locations with one faulty location. -/
theorem pullF_eq_sgl {L' : Type} {n : ℕ} {lab : Fin n → L'} {F : L' → PF} (a₀ : Fin n)
    (h : ∀ a, a ≠ a₀ → F (lab a) = 0) : pullF lab F = sgl a₀.val (F (lab a₀)) := by
  funext a
  unfold pullF sgl
  by_cases ha : a = a₀.val
  · subst ha
    simp
  · simp only [ha, ↓reduceIte]
    split_ifs with hn
    · exact h _ fun e => ha (congrArg Fin.val e)
    · rfl

theorem edF_eq_zero {p : AGP.Pic} {Φ : Site P → Fault} {k : EdLnk P}
    (h : ∀ e, Φ (DagExRec.Site.ec k e) = 0) : edF p Φ k = 0 :=
  pullF_eq_zero fun e => (congrArg (picF p) (h e)).trans (picF_zero p)

theorem gadF_eq_zero {p : AGP.Pic} {Φ : Site P → Fault} {x : L}
    (h : ∀ g, Φ (gadS P x g) = 0) : gadF p Φ x = 0 :=
  pullF_eq_zero fun g => (congrArg (picF p) (h g)).trans (picF_zero p)

theorem edF_eq_sgl {p : AGP.Pic} {Φ : Site P → Fault} {k : EdLnk P} (e₀ : Fin 28)
    (h : ∀ e, e ≠ e₀ → Φ (DagExRec.Site.ec k e) = 0) :
    edF p Φ k = sgl e₀.val (picF p (Φ (DagExRec.Site.ec k e₀))) :=
  pullF_eq_sgl e₀ fun e he => (congrArg (picF p) (h e he)).trans (picF_zero p)

theorem gadF_eq_sgl {p : AGP.Pic} {Φ : Site P → Fault} {x : L}
    (g₀ : Fin (gadLen (P.lookup x))) (h : ∀ g, g ≠ g₀ → Φ (gadS P x g) = 0) :
    gadF p Φ x = sgl g₀.val (picF p (Φ (gadS P x g₀))) :=
  pullF_eq_sgl g₀ fun g hg => (congrArg (picF p) (h g hg)).trans (picF_zero p)

theorem undoOut_zero (b : Bool) (op : CSSTower.Op Q) : undoOut b op 0 = 0 := by
  funext q
  cases op <;> cases b <;> simp [undoOut]

theorem pullF_congr {L' : Type} {n : ℕ} {lab : Fin n → L'} {F F' : L' → PF}
    (h : ∀ a, F (lab a) = F' (lab a)) : pullF lab F = pullF lab F' := by
  funext a
  unfold pullF
  split_ifs
  · exact h _
  · rfl

theorem edF_congr {p : AGP.Pic} {G G' : Site P → Fault} {k : EdLnk P}
    (h : ∀ e, G (DagExRec.Site.ec k e) = G' (DagExRec.Site.ec k e)) : edF p G k = edF p G' k :=
  pullF_congr fun e => congrArg (picF p) (h e)

theorem gadF_congr {p : AGP.Pic} {G G' : Site P → Fault} {x : L}
    (h : ∀ g, G (gadS P x g) = G' (gadS P x g)) : gadF p G x = gadF p G' x :=
  pullF_congr fun g => congrArg (picF p) (h g)

theorem pIn_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L}
    (h : ∀ k : EdLnk P, k.cons = v → ∀ e, G (DagExRec.Site.ec k e) = G' (DagExRec.Site.ec k e)) :
    pIn p G v = pIn p G' v := by
  funext q
  unfold pIn
  split_ifs with hk
  · rw [edF_congr (h _ hk.choose_spec.1)]
  · rfl

theorem tauIn_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L}
    (h : ∀ k : EdLnk P, k.cons = v → ∀ e, G (DagExRec.Site.ec k e) = G' (DagExRec.Site.ec k e)) :
    tauIn p G v = tauIn p G' v := by
  funext q
  unfold tauIn
  split_ifs with hk
  · rw [edF_congr (h _ hk.choose_spec.1)]
  · rfl

theorem sigIn_congr {p : AGP.Pic} {G G' : Site P → Fault} {v : L}
    (h : ∀ k : EdLnk P, k.cons = v → ∀ e, G (DagExRec.Site.ec k e) = G' (DagExRec.Site.ec k e)) :
    sigIn p G v = sigIn p G' v := by
  funext q
  unfold sigIn
  split_ifs with hk
  · rw [edF_congr (h _ hk.choose_spec.1)]
  · rfl

theorem tauIn_eq (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (k : EdLnk P) : tauIn p Φ k.cons k.val.2 = edTau p (edF p Φ k) := by
  have h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
  rw [tauIn, dite_eq_left h, EdLnk.eq_of_cons_eq hP h.choose_spec.2 h.choose_spec.1]

theorem sigIn_eq (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (k : EdLnk P) : sigIn p Φ k.cons k.val.2 = edSig p (edF p Φ k) := by
  have h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
  rw [sigIn, dite_eq_left h, EdLnk.eq_of_cons_eq hP h.choose_spec.2 h.choose_spec.1]

/-! ### The checks in terms of the input frames -/

section Checks

variable (β : L → Bool)

/-- The effect of the faults of the gadget of `x` on the outcome it records. -/
def recQ (p : AGP.Pic) (Φ : Site P → Fault) (x : L) : Bool :=
  match P.lookup x with
  | some (.meas _) => if p.basis (β x) then false else measLam (β x) p (gadF p Φ x)
  | _ => false

/-- **The parity predicted after a location**: the parities entering it, propagated, plus the
effect of the faults of its gadget. -/
theorem pOut_eq {p : AGP.Pic} {Φ : Site P → Fault} {x : L} {op : CSSTower.Op Q}
    (hop : P.lookup x = some op) (hm : ∀ q', op ≠ .meas q') {q : Q} (hq : q ∈ op.supp) :
    pOut β p Φ x q = undoOut (p.basis (β x)) op (pIn p Φ x) q + muQ β p Φ x q := by
  cases op with
  | prep q' => simp [pOut, muQ, hop, undoOut]
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb : β x <;> cases p <;>
      simp [pOut, muQ, hop, undoOut, cq, blkIdx, hac, Ne.symm hac, AGP.Pic.basis, hb,
        Bool.zero_eq_false]
  | meas q' => exact absurd rfl (hm q')
  | wait q' =>
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    simp [pOut, muQ, hop, undoOut]

/-- **The simulated fault of a location** flips its outputs by `outQ` and its outcome by
`recQ`. -/
theorem simFP_eq {p : AGP.Pic} {Φ : Site P → Fault} {x : L} {op : CSSTower.Op Q}
    (hop : P.lookup x = some op) :
    simFP β p Φ x = outFlip op (outQ β p Φ x) + ((0, 0), recQ β p Φ x) := by
  cases op with
  | prep q => simp [simFP, outQ, lamQ, recQ, hop, outFlip, Bool.zero_eq_false]
  | cnot a c hac =>
    simp [simFP, outQ, lamQ, recQ, hop, outFlip, blkIdx, Ne.symm hac, Bool.zero_eq_false]
  | meas q => simp [simFP, outQ, recQ, hop, outFlip, Bool.zero_eq_false]
  | wait q => simp [simFP, outQ, lamQ, recQ, hop, outFlip, Bool.zero_eq_false]

/-- Without faults in the gadget of `v` and in the error detections entering it, the parities
predicted after `v` vanish. -/
theorem pOut_eq_false_of_clean {p : AGP.Pic} {Φ : Site P → Fault} {v : L}
    (hg : ∀ g, Φ (gadS P v g) = 0)
    (hin : ∀ k : EdLnk P, k.cons = v → ∀ e, Φ (DagExRec.Site.ec k e) = 0) (q : Q) :
    pOut β p Φ v q = false := by
  have h1 : ∀ q', pIn p Φ v q' = false := fun q' => by
    unfold pIn
    split_ifs with hk
    · exact (congrArg (edPar p) (edF_eq_zero (hin _ hk.choose_spec.1))).trans (edPar_zero p)
    · rfl
  have h2 : gadF p Φ v = 0 := gadF_eq_zero hg
  unfold pOut
  split <;> simp [h1, h2, gadMu_zero]

end Checks

/-! ### Good locations -/

section Region

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (β : L → Bool)

open Classical in
/-- **The counted region of `x`**: its extended rectangle, truncated at the links whose consumer
is bad, as Procedure 14.1 decides. -/
abbrev InCnt (Φ : Site P → Fault) (x : L) (s : Site P) : Prop :=
  (edWiring P hP).inExRec x ((edWiring P hP).cutBy (fun x _ => IsBadRect β x) (faultSupp Φ) x)
    s = true

open Classical in
/-- **The rule of Procedure 14.1**: a location is bad exactly when the faults of its counted region
satisfy the criterion. -/
theorem mem_badSet_iff {Φ : Site P → Fault} {x : L} :
    x ∈ badSet hP β Φ ↔ IsBadRect β x ((edWiring P hP).faultsIn (faultSupp Φ) x
      ((edWiring P hP).cutBy (fun x _ => IsBadRect β x) (faultSupp Φ) x)) :=
  (edWiring P hP).mem_badBy_iff

omit [Fintype Q] [Fintype L] in
theorem ec_ne_gadS (k : EdLnk P) (e : Fin 28) (x : L) (g : Fin (gadLen (P.lookup x))) :
    (DagExRec.Site.ec k e : Site P) ≠ gadS P x g :=
  DagExRec.Site.ec_ne_gad (Lg := fun j => Fin (gadLen (P.lookup j))) k e x g

theorem inCnt_gad (Φ : Site P → Fault) (x : L) (g : Fin (gadLen (P.lookup x))) :
    InCnt hP β Φ x (gadS P x g) :=
  ((edWiring P hP).inExRec_gad (Le := Fin 28) (Lg := fun j => Fin (gadLen (P.lookup j))) _ _ x
    g).mpr rfl

theorem inCnt_in (Φ : Site P → Fault) {x : L} {k : EdLnk P} (hk : k.cons = x) (e : Fin 28) :
    InCnt hP β Φ x (DagExRec.Site.ec k e) :=
  ((edWiring P hP).inExRec_ec _ _ k e).mpr (Or.inl hk)

open Classical in
theorem inCnt_out {Φ : Site P → Fault} {x : L} {k : EdLnk P} (hk : k.val.1 = x)
    (hc : k.cons ∉ badSet hP β Φ) (e : Fin 28) : InCnt hP β Φ x (DagExRec.Site.ec k e) :=
  ((edWiring P hP).inExRec_ec _ _ k e).mpr (Or.inr ⟨hk, Bool.eq_false_iff.mpr fun h =>
    hc ((edWiring P hP).cutBy_eq_true_iff.mp h).2⟩)

omit [Fintype Q] [Fintype L] in
include hP in
/-- A link with an error detection leaves a location that is not a measurement, on one of its
qubits. -/
theorem exists_lookup_of_edAt (hH : SimHyp P) {x : L} {q : Q} (hed : edAt P (x, q) = true) :
    ∃ op, P.lookup x = some op ∧ (∀ q', op ≠ .meas q') ∧ q ∈ op.supp := by
  obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs (isLink_of_edAt hed).1
  obtain ⟨⟨j, op⟩, hmem', he⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [Op.supp_toBit] at hq
  refine ⟨op, AGP.Compile.lookup_eq_of_mem hP hmem', ?_, hq⟩
  rintro q' rfl
  simp only [Op.supp, List.mem_singleton] at hq
  subst hq
  exact absurd hed (by rw [hH.1 j q hmem']; decide)

open Classical in
/-- **The modes of the inputs of `x`**: an input is in mode `A` when it comes from a good
location. -/
noncomputable def modeA (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  decide (∃ k : EdLnk P, k.cons = x ∧ k.val.2 = q ∧ k.val.1 ∉ badSet hP β Φ)

open Classical in
/-- **The kept outputs of `x`**: those with an error detection whose consumer is good or which
has no fault. -/
noncomputable def keptAt (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  decide (∃ h : edAt P (x, q) = true, EdLnk.cons (⟨(x, q), h⟩ : EdLnk P) ∉ badSet hP β Φ ∨
    ∀ e, Φ (DagExRec.Site.ec (⟨(x, q), h⟩ : EdLnk P) e) = 0)

theorem keptAt_eq_true_iff {Φ : Site P → Fault} {x : L} {q : Q} :
    keptAt hP β Φ x q = true ↔ ∃ h : edAt P (x, q) = true,
      EdLnk.cons (⟨(x, q), h⟩ : EdLnk P) ∉ badSet hP β Φ ∨
        ∀ e, Φ (DagExRec.Site.ec (⟨(x, q), h⟩ : EdLnk P) e) = 0 := by
  rw [keptAt, decide_eq_true_iff]

/-- The output of a link towards a good location is kept. -/
theorem keptAt_of_cons {Φ : Site P → Fault} (k : EdLnk P) (hc : k.cons ∉ badSet hP β Φ) :
    keptAt hP β Φ k.val.1 k.val.2 = true :=
  (keptAt_eq_true_iff hP β).mpr ⟨k.property, Or.inl hc⟩

/-- **The frame entering `x`** is the effect of the error detections entering it in mode `A`. -/
theorem tIn_eq_and (p : AGP.Pic) (Φ : Site P → Fault) (x : L) :
    tIn hP β p Φ x = fun q => modeA hP β Φ x q && tauIn p Φ x q := by
  funext q
  by_cases hk : ∃ k : EdLnk P, k.cons = x ∧ k.val.2 = q
  · obtain ⟨k, rfl, rfl⟩ := hk
    rw [tIn_eq, tauIn_eq hP]
    by_cases hb : k.val.1 ∈ badSet hP β Φ
    · have hm : modeA hP β Φ k.cons k.val.2 = false := by
        rw [modeA, decide_eq_false_iff_not]
        rintro ⟨k', hc, hq, hb'⟩
        rw [EdLnk.eq_of_cons_eq hP hq hc] at hb'
        exact hb' hb
      simp [hb, hm, Bool.zero_eq_false]
    · have hm : modeA hP β Φ k.cons k.val.2 = true := by
        rw [modeA, decide_eq_true_iff]
        exact ⟨k, rfl, rfl, hb⟩
      simp [hb, hm]
  · have hm : modeA hP β Φ x q = false := by
      rw [modeA, decide_eq_false_iff_not]
      rintro ⟨k, hc, hq, -⟩
      exact hk ⟨k, hc, hq⟩
    simp [tIn, hk, hm, Bool.zero_eq_false]

omit [Fintype Q] [Fintype L] in
theorem laAt_congr {p : AGP.Pic} {G G' : Site P → Fault} {x : L}
    (h : gadF p G x = gadF p G' x) : laAt β p G x = laAt β p G' x := by
  funext q
  unfold laAt lamQ
  rw [h]

omit [Fintype Q] [Fintype L] in
theorem muAt_congr {p : AGP.Pic} {G G' : Site P → Fault} {x : L}
    (h : gadF p G x = gadF p G' x) : muAt β p G x = muAt β p G' x := by
  funext q
  unfold muAt muQ
  rw [h]

omit [Fintype Q] [Fintype L] in
theorem muAt_eq_muQ {x : L} {op : CSSTower.Op Q} (hop : P.lookup x = some op)
    (hm : ∀ q', op ≠ .meas q') {p : AGP.Pic} {Φ : Site P → Fault} {q : Q} :
    muAt β p Φ x q = muQ β p Φ x q := by
  cases op with
  | meas q' => exact absurd rfl (hm q')
  | _ => simp [muAt, hop]

omit [Fintype Q] [Fintype L] in
theorem laAt_eq_lamQ {x : L} {op : CSSTower.Op Q} (hop : P.lookup x = some op)
    (hm : ∀ q', op ≠ .meas q') {p : AGP.Pic} {Φ : Site P → Fault} {q : Q} :
    laAt β p Φ x q = lamQ β p Φ x q := by
  cases op with
  | meas q' => exact absurd rfl (hm q')
  | _ => simp [laAt, hop]

omit [Fintype Q] [Fintype L] in
/-- Without faults an extended rectangle does not fail. -/
theorem extFailAt_zero (p : AGP.Pic) (m kept : Q → Bool) (x : L) :
    extFailAt β p m kept (0 : Site P → Fault) x = false := by
  have he : ∀ k : EdLnk P, edF p (0 : Site P → Fault) k = 0 := fun k => edF_eq_zero fun _ => rfl
  have hg : gadF p (0 : Site P → Fault) x = 0 := gadF_eq_zero fun _ => rfl
  unfold extFailAt
  cases hop : P.lookup x with
  | none => rfl
  | some op =>
    have h1 : tauIn p (0 : Site P → Fault) x = 0 := funext fun q => by
      unfold tauIn
      split_ifs <;> simp [he, edTau_zero, Bool.zero_eq_false]
    have h2 : pIn p (0 : Site P → Fault) x = 0 := funext fun q => by
      unfold pIn
      split_ifs <;> simp [he, edPar_zero, Bool.zero_eq_false]
    have h3 : sigIn p (0 : Site P → Fault) x = 0 := funext fun q => by
      unfold sigIn
      split_ifs <;> simp [he, edSig_zero, Bool.zero_eq_false]
    have h4 : laAt β p (0 : Site P → Fault) x = 0 := funext fun q => by
      cases op <;> simp [laAt, lamQ, hop, hg, gadLam_zero, measLam_zero, Bool.zero_eq_false]
    have h5 : muAt β p (0 : Site P → Fault) x = 0 := funext fun q => by
      cases op <;> simp [muAt, muQ, hop, hg, gadMu_zero, measMu_zero, Bool.zero_eq_false]
    have h6 : sigOut p (0 : Site P → Fault) x = 0 := funext fun q => by
      unfold sigOut
      split_ifs <;> simp [he, edSig_zero, Bool.zero_eq_false]
    simp only
    rw [h1, h2, h3, h4, h5, h6, extFail_zero]

/-- **The checks of the extended rectangle of `x` pass** for faults that pass every predicted
check, when the parities entering `x` from good locations vanish. -/
theorem extAcc_of_accF {Φ : Site P → Fault} (hA : AccF P β Φ) {x : L} {op : CSSTower.Op Q}
    (hop : P.lookup x = some op) (p : AGP.Pic)
    (hin : ∀ k : EdLnk P, k.cons = x → k.val.1 ∉ badSet hP β Φ →
      pOut β p Φ k.val.1 k.val.2 = false) :
    extAcc (p.basis (β x)) (!p.basis (β x)) op (modeA hP β Φ x) (keptAt hP β Φ x) (pIn p Φ x)
      (sigIn p Φ x) (muAt β p Φ x) (sigOut p Φ x) = true := by
  have hchk : ∀ k : EdLnk P, chkEd β p Φ k = false := fun k => by
    cases p
    exacts [(hA.1 k).1, (hA.1 k).2]
  have hlead : ∀ q, (!modeA hP β Φ x q || !sigIn p Φ x q) = true := fun q => by
    cases hm : modeA hP β Φ x q
    · rfl
    · rw [modeA, decide_eq_true_iff] at hm
      obtain ⟨k, rfl, rfl, hb⟩ := hm
      have h := hchk k
      rw [chkEd, hin k rfl hb] at h
      rw [sigIn_eq hP]
      simpa [Bool.zero_eq_false] using h
  by_cases hmeas : ∃ q, op = .meas q
  · obtain ⟨q, rfl⟩ := hmeas
    rw [extAcc_meas, hlead, Bool.true_and]
    cases hb : p.basis (β x)
    · have h := hA.2 x
      obtain rfl := eq_mPic hb
      simp only [chkMeas, hop] at h
      simp [muAt, hop, h]
    · rfl
  · push Not at hmeas
    rw [extAcc_of_ne_meas hmeas, List.all_eq_true.mpr fun q _ => hlead q, Bool.true_and]
    refine List.all_eq_true.mpr fun q hq => ?_
    cases hk : keptAt hP β Φ x q
    · rfl
    · obtain ⟨hed, -⟩ := (keptAt_eq_true_iff hP β).mp hk
      have h := hchk ⟨(x, q), hed⟩
      rw [chkEd, pOut_eq β hop hmeas hq] at h
      have hmu := muAt_eq_muQ β hop hmeas (p := p) (Φ := Φ) (q := q)
      have hso : sigOut p Φ x q = edSig p (edF p Φ ⟨(x, q), hed⟩) := by
        simp [sigOut, hed]
      rw [hmu, hso]
      revert h
      generalize undoOut (p.basis (β x)) op (pIn p Φ x) q = u
      generalize muQ β p Φ x q = v
      generalize edSig p (edF p Φ ⟨(x, q), hed⟩) = w
      revert u v w
      decide

/-- **A good extended rectangle is correct**: the checks of the extended rectangle of a good
location pass with the faults of its counted region, which are not malignant. -/
theorem extOK_of_good {Φ : Site P → Fault} (hA : AccF P β Φ) {x : L} (hx : x ∉ badSet hP β Φ)
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) (p : AGP.Pic)
    (hin : ∀ k : EdLnk P, k.cons = x → k.val.1 ∉ badSet hP β Φ →
      pOut β p Φ k.val.1 k.val.2 = false) :
    extOK (p.basis (β x)) (!p.basis (β x)) op (modeA hP β Φ x) (keptAt hP β Φ x) (tauIn p Φ x)
      (pIn p Φ x) (laAt β p Φ x) (muAt β p Φ x) = true := by
  classical
  by_contra hne
  rw [Bool.not_eq_true] at hne
  set Ψ : Site P → Fault := fun s => if InCnt hP β Φ x s then Φ s else 0 with hΨdef
  have hΨ : ∀ s, InCnt hP β Φ x s → Ψ s = Φ s := fun s h => by
    simp only [hΨdef]
    split_ifs
    rfl
  have hin' : ∀ k : EdLnk P, k.cons = x → ∀ e,
      Ψ (DagExRec.Site.ec k e) = Φ (DagExRec.Site.ec k e) :=
    fun k hk e => hΨ _ (inCnt_in hP β Φ hk e)
  have hg : gadF p Ψ x = gadF p Φ x := gadF_congr fun g => hΨ _ (inCnt_gad hP β Φ x g)
  have hso : ∀ q, keptAt hP β Φ x q = true → sigOut p Ψ x q = sigOut p Φ x q := fun q hk => by
    obtain ⟨hed, hc | hcl⟩ := (keptAt_eq_true_iff hP β).mp hk
    · simp only [sigOut, hed, ↓reduceDIte]
      rw [edF_congr fun e => hΨ _ (inCnt_out hP β rfl hc e)]
    · simp only [sigOut, hed, ↓reduceDIte]
      rw [edF_congr fun e => show Ψ _ = Φ _ by simp [hΨdef, hcl e]]
  refine hx ((mem_badSet_iff hP β).mpr (Or.inr ⟨p, modeA hP β Φ x, keptAt hP β Φ x, Ψ,
    fun s hs => ?_, ?_⟩))
  · by_cases h : InCnt hP β Φ x s
    · rw [hΨ s h] at hs
      exact mem_filter.mpr ⟨mem_faultSupp.mpr hs, h⟩
    · refine absurd ?_ hs
      simp only [hΨdef]
      split_ifs
      rfl
  · unfold extFailAt
    rw [hop]
    simp only
    rw [tauIn_congr hin', pIn_congr hin', sigIn_congr hin', laAt_congr β hg, muAt_congr β hg,
      extFail, extAcc_congr hso, extAcc_of_accF hP β hA hop p hin, hne]
    rfl

/-- **The parity leaving a good location** on a kept output vanishes, in every picture. -/
theorem pOut_eq_false_of_good (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ)
    (p : AGP.Pic) {x : L} (hx : x ∉ badSet hP β Φ) {q : Q} (hq : keptAt hP β Φ x q = true) :
    pOut β p Φ x q = false := by
  suffices h : ∀ n, ∀ x, BitTower.lpos P x = n → x ∉ badSet hP β Φ → ∀ q,
      keptAt hP β Φ x q = true → pOut β p Φ x q = false from h _ x rfl hx q hq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx q hq
  obtain ⟨hed, -⟩ := (keptAt_eq_true_iff hP β).mp hq
  obtain ⟨op, hop, hm, hqs⟩ := exists_lookup_of_edAt hP hH hed
  have hok := extOK_of_good hP β hA hx hop p fun k hk hkb =>
    ih _ (hn ▸ hk ▸ EdLnk.lpos_lt hP k) _ rfl hkb _ (keptAt_of_cons hP β k (hk ▸ hx))
  rw [extOK_of_ne_meas hm] at hok
  have h := List.all_eq_true.mp hok q hqs
  rw [hq, muAt_eq_muQ β hop hm] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [pOut_eq β hop hm hqs, add_comm]
  exact h.2

/-- **The outputs of a good location**: the effect of its gadget on the logical bit of a kept
output is undone by the frame entering it. -/
theorem good_out (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ) {x : L}
    (hx : x ∉ badSet hP β Φ) {op : CSSTower.Op Q} (hop : P.lookup x = some op)
    (hm : ∀ q', op ≠ .meas q') (p : AGP.Pic) {q : Q} (hq : q ∈ op.supp)
    (hk : keptAt hP β Φ x q = true) :
    lamQ β p Φ x q + undoOut (p.basis (β x)) op (tIn hP β p Φ x) q = 0 := by
  have hok := extOK_of_good hP β hA hx hop p fun k hk' hkb =>
    pOut_eq_false_of_good hP β hH hA p hkb (keptAt_of_cons hP β k (hk' ▸ hx))
  rw [extOK_of_ne_meas hm] at hok
  have h := List.all_eq_true.mp hok q hq
  rw [hk, laAt_eq_lamQ β hop hm] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [tIn_eq_and hP β]
  exact h.1

/-- **The residual effect at a good location vanishes** on an output whose error detection has no
fault. -/
theorem resQ_eq_zero_of_clean (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ) {x : L}
    (hx : x ∉ badSet hP β Φ) {q : Q} (hed : edAt P (x, q) = true)
    (hcl : ∀ e, Φ (DagExRec.Site.ec (⟨(x, q), hed⟩ : EdLnk P) e) = 0) (p : AGP.Pic) :
    resQ hP β p Φ x q = 0 := by
  obtain ⟨op, hop, hm, hq⟩ := exists_lookup_of_edAt hP hH hed
  have hout : outQ β p Φ x q = lamQ β p Φ x q := by
    cases op with
    | meas q' => exact absurd rfl (hm q')
    | _ => simp [outQ, outF, hop, hed, edF_eq_zero hcl, edTau_zero]
  have hres : resQ hP β p Φ x q = outQ β p Φ x q +
      undoOut (p.basis (β x)) op (tIn hP β p Φ x) q := by
    simp [resQ, propAt, hop]
  rw [hres, hout]
  exact good_out hP β hH hA hx hop hm p hq ((keptAt_eq_true_iff hP β).mpr ⟨hed, Or.inr hcl⟩)

/-- **The outcome of a good measurement**: the effect of its gadget on the outcome is undone by the
frame entering it. -/
theorem good_meas (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ) {x : L}
    (hx : x ∉ badSet hP β Φ) {q : Q} (hop : P.lookup x = some (.meas q)) (p : AGP.Pic)
    (hb : p.basis (β x) = false) :
    measLam (β x) p (gadF p Φ x) + tIn hP β p Φ x q = 0 := by
  have hok := extOK_of_good hP β hA hx hop p fun k hk' hkb =>
    pOut_eq_false_of_good hP β hH hA p hkb (keptAt_of_cons hP β k (hk' ▸ hx))
  rw [extOK_meas, hb] at hok
  simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hok
  rw [tIn_eq_and hP β]
  simpa [laAt, hop, Bool.zero_eq_false] using hok

/-- The frame entering a location that is not a preparation is the frame of the error detections
entering it. -/
theorem undo_inFlip_phi (hH : SimHyp P) {Φ : Site P → Fault} {x : L} (hx : x ∉ badSet hP β Φ)
    {op : CSSTower.Op Q} (hop : P.lookup x = some op) (p : AGP.Pic) (b : Bool) :
    undo b op (inFlip P (phi hP β p Φ) x) = undo b op (tIn hP β p Φ x) := by
  cases hpr : op.isPrep
  · refine undo_congr b fun q hq => ?_
    obtain ⟨k, hkc, hkq⟩ := hH.2 x op (mem_of_lookup_eq_some hop) hpr q hq
    subst hkc hkq
    rw [inFlip_eq_of_nextUse hP (isLink_of_edAt k.property).1 k.nextUse_eq, tIn_eq]
    unfold phi
    simp [hx, k.property]
  · cases op with
    | prep q => rfl
    | _ => simp [Op.isPrep] at hpr

/-- **The reduced faults vanish at good locations.** -/
theorem redF_eq_zero_of_notMem_badSet (hH : SimHyp P) {Φ : Site P → Fault} (hA : AccF P β Φ)
    {x : L} (hx : x ∉ badSet hP β Φ) : redF hP β Φ x = 0 := by
  rw [redF_eq_zero_iff]
  intro p
  cases hop : P.lookup x with
  | none => simp [simFP, cob, hop]
  | some op =>
    have hmem := mem_of_lookup_eq_some hop
    have hO : ∀ q ∈ op.supp, outQ β p Φ x q + undoOut (p.basis (β x)) op (tIn hP β p Φ x) q +
        phi hP β p Φ (x, q) = 0 := by
      intro q hq
      have hres : resQ hP β p Φ x q = outQ β p Φ x q +
          undoOut (p.basis (β x)) op (tIn hP β p Φ x) q := by
        simp [resQ, propAt, hop]
      by_cases hed : edAt P (x, q) = true
      · by_cases hc : EdLnk.cons (⟨(x, q), hed⟩ : EdLnk P) ∈ badSet hP β Φ
        · simp only [phi, hx, ↓reduceIte, hed, hc, ↓reduceDIte, hres]
          exact BooleanRing.add_self _
        · have hm : ∀ q', op ≠ .meas q' := by
            rintro q' rfl
            simp only [Op.supp, List.mem_singleton] at hq
            subst hq
            exact absurd hed (by rw [hH.1 x q hmem]; decide)
          have hout : outQ β p Φ x q = lamQ β p Φ x q + edTau p (edF p Φ ⟨(x, q), hed⟩) := by
            cases op with
            | meas q' => exact absurd rfl (hm q')
            | _ => simp [outQ, outF, hop, hed]
          have hB := good_out hP β hH hA hx hop hm p hq (keptAt_of_cons hP β ⟨(x, q), hed⟩ hc)
          simp only [phi, hx, ↓reduceIte, hed, hc, ↓reduceDIte, hout]
          grind
      · simp only [phi, hx, ↓reduceIte, hed, hres]
        exact BooleanRing.add_self _
    have hR : recQ β p Φ x + undoRec (p.basis (β x)) op (tIn hP β p Φ x) = 0 := by
      cases op with
      | meas q =>
        cases hb : p.basis (β x)
        · have := good_meas hP β hH hA hx hop p hb
          simpa [recQ, undoRec, hop, hb] using this
        · simp [recQ, undoRec, hop, hb, Bool.zero_eq_false]
      | _ => simp [recQ, undoRec, hop, Bool.zero_eq_false]
    rw [simFP_eq β hop]
    simp only [cob, hop]
    rw [undo_inFlip_phi hP β hH hx hop, undo_eq]
    have h1 : outFlip op (outQ β p Φ x) + ((0, 0), recQ β p Φ x) +
        (outFlip op (undoOut (p.basis (β x)) op (tIn hP β p Φ x)) +
          ((0, 0), undoRec (p.basis (β x)) op (tIn hP β p Φ x)) +
          outFlip op fun q => phi hP β p Φ (x, q)) =
        outFlip op (outQ β p Φ x + undoOut (p.basis (β x)) op (tIn hP β p Φ x) +
          fun q => phi hP β p Φ (x, q)) +
          ((0, 0), recQ β p Φ x + undoRec (p.basis (β x)) op (tIn hP β p Φ x)) := by
      rw [outFlip_add, outFlip_add, show (((0 : Bool), (0 : Bool)),
        recQ β p Φ x + undoRec (p.basis (β x)) op (tIn hP β p Φ x)) = ((0, 0), recQ β p Φ x) +
          ((0, 0), undoRec (p.basis (β x)) op (tIn hP β p Φ x)) by simp]
      abel
    rw [h1, hR, outFlip_congr (ψ := outQ β p Φ x + undoOut (p.basis (β x)) op (tIn hP β p Φ x) +
      fun q => phi hP β p Φ (x, q)) (ψ' := 0) fun q hq => hO q hq]
    cases op <;> rfl

end Region

end PostSelC4.Compile
