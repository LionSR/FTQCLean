/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.Sites
import FTQCLean.FT.Tower.Clifford.PhaseIdeal

/-!
# The trackers of a circuit that ends with a given circuit

Let the program `P'` be a prefix followed by the program `P`, moved along maps of labels and
qubits (`QHam.IsTail`). If the record of `FT(P')` vanishes on the gadgets of the prefix, the
decoder of `FT(P')` (Section 14.2 of the book: the tracked Pauli frames and the decoded record)
restricted to the qubits and locations of `P` is the decoder of `FT(P)`, and the frames of the
other qubits are `0`.

## Main definitions

* `QHam.IsTail.TSim`: two trackers agree along the embedding, and the frames of the qubits
  outside the image are `0`.

## Main statements

* `QHam.IsTail.trackS_tail`: the trackers of `FT(P')` and of `FT(P)`.
* `QHam.IsTail.decRecS_tail`: the decoded records.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.2 and Lemma 15.7.
-/

open Finset

namespace QHam

open CSSTower HTower STower

namespace IsTail

variable {L Q L' Q' : Type} [DecidableEq L] [DecidableEq Q] [DecidableEq L'] [DecidableEq Q']
  {eL : L → L'} {e : Q → Q'} {Pre : List (L' × Op Q')} {P : List (L × Op Q)}
  {P' : List (L' × Op Q')}

/-- **Two trackers agree along the embedding**: the frames and the decoded records are those of
the images, and the frames of the qubits outside the image are `0`. -/
structure TSim (_ : IsTail eL e Pre P P') (t' : TrSt Q' L') (t : TrSt Q L) : Prop where
  est : ∀ q, t'.est (e q) = t.est q
  off : ∀ q', q' ∉ Set.range e → t'.est q' = 0
  reg : ∀ l, t'.reg (eL l) = t.reg l

omit [DecidableEq L] [DecidableEq Q] [DecidableEq L'] [DecidableEq Q'] in
/-- The trackers without frames and records agree. -/
theorem tsim_zero (H : IsTail eL e Pre P P') : H.TSim ⟨0, 0⟩ ⟨0, 0⟩ :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

omit [DecidableEq L] [DecidableEq L'] in
/-- An update of the frame of a qubit of `P` keeps the agreement. -/
theorem TSim.update {H : IsTail eL e Pre P P'} {t' : TrSt Q' L'} {t : TrSt Q L} (h : H.TSim t' t)
    (q : Q) {v v' : W7} (hv : v' = v) :
    H.TSim ⟨Function.update t'.est (e q) v', t'.reg⟩ ⟨Function.update t.est q v, t.reg⟩ := by
  subst hv
  refine ⟨fun q₁ => ?_, fun q₁ hq₁ => ?_, h.reg⟩
  · simp only [Function.update_apply, H.inj.eq_iff, h.est]
  · have hne : q₁ ≠ e q := fun hq => hq₁ ⟨q, hq.symm⟩
    simp only [Function.update_apply, hne, ite_false, h.off q₁ hq₁]

variable (H : IsTail eL e Pre P P')

/-- The gadget of a location. -/
theorem TSim.trGad {t' : TrSt Q' L'} {t : TrSt Q L} (h : H.TSim t' t) (b : Bool) (l : L)
    (r : Site P' → Bool) (op : Op Q) :
    H.TSim (trGad P' b (eL l) r t' (op.map e H.inj))
      (CSSTower.trGad P b l (fun s => r (H.eSite s)) t op) := by
  cases op with
  | prep q => cases b <;> exact h.update q rfl
  | cnot a c hac =>
    cases b
    · exact h.update c (congrArg₂ (· + ·) (h.est c) (h.est a))
    · exact h.update a (congrArg₂ (· + ·) (h.est a) (h.est c))
  | meas q =>
    cases b
    · refine ⟨h.est, h.off, fun l₁ => ?_⟩
      change Function.update t'.reg (eL l) _ (eL l₁) = Function.update t.reg l _ l₁
      simp only [Function.update_apply, H.injL.eq_iff, h.reg, h.est]
      rfl
    · exact h
  | wait q => exact h

/-- The half of an EC gadget. -/
theorem TSim.trHalf {t' : TrSt Q' L'} {t : TrSt Q L} (h : H.TSim t' t) (b : Bool) (k : Lnk P)
    (c : Bool) (r : Site P' → Bool) :
    H.TSim (trHalf P' b (H.eLnk k) c r t')
      (CSSTower.trHalf P b k c (fun s => r (H.eSite s)) t) := by
  cases b
  · refine h.update k.val.2 ?_
    change t'.est (e k.val.2) + corr (syn (_ + t'.est (e k.val.2))) = _
    rw [h.est]
    rfl
  · refine h.update k.val.2 ?_
    change t'.est (e k.val.2) + _ = _
    rw [h.est]
    rfl

/-- The EC gadgets after a location. -/
theorem TSim.trEcs {t' : TrSt Q' L'} {t : TrSt Q L} (h : H.TSim t' t) (o : Bool) (l : L)
    (r : Site P' → Bool) (qs : List Q) :
    H.TSim (trEcs P' o (eL l) r t' (qs.map e))
      (CSSTower.trEcs P o l (fun s => r (H.eSite s)) t qs) := by
  induction qs generalizing t' t with
  | nil => exact h
  | cons q qs ih =>
    refine ih ?_
    beta_reduce
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk, dite_eq_left ((H.isLink_iff l q).mpr hk)]
      exact (h.trHalf H o ⟨(l, q), hk⟩ false r).trHalf H (o + 1) ⟨(l, q), hk⟩ true r
    · rw [dite_eq_right hk, dite_eq_right fun h' => hk ((H.isLink_iff l q).mp h')]
      exact h

/-- The block of a location. -/
theorem TSim.trStep {t' : TrSt Q' L'} {t : TrSt Q L} (h : H.TSim t' t) (β : L' → Bool)
    (o : Bool) (r : Site P' → Bool) (x : L × Op Q) :
    H.TSim (trStep P' β o r t' (mapL eL e H.inj x))
      (CSSTower.trStep P (fun l => β (eL l)) o (fun s => r (H.eSite s)) t x) := by
  have h1 := (h.trGad H (β (eL x.1)) x.1 r x.2).trEcs H o x.1 r x.2.supp
  rw [← CSSTower.Op.supp_map _ H.inj x.2] at h1
  exact h1

/-- The block of a location in both pictures. -/
theorem tsim_trStepS (had ph β : L' → Bool) (o : Bool) (r : Site P' → Bool)
    {t' : TrSt Q' L' × TrSt Q' L'} {t : TrSt Q L × TrSt Q L} (h1 : H.TSim t'.1 t.1)
    (h2 : H.TSim t'.2 t.2) (x : L × Op Q) :
    H.TSim (trStepS P' had ph β o r r t' (mapL eL e H.inj x)).1
        (trStepS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
          (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) t x).1 ∧
      H.TSim (trStepS P' had ph β o r r t' (mapL eL e H.inj x)).2
        (trStepS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
          (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) t x).2 := by
  obtain ⟨l, op⟩ := x
  have hS : ∀ op, H.TSim (CSSTower.trStep P' β o r t'.1 (mapL eL e H.inj (l, op)))
        (CSSTower.trStep P (fun l => β (eL l)) o (fun s => r (H.eSite s)) t.1 (l, op)) ∧
      H.TSim (CSSTower.trStep P' (fun l => !β l) (!o) r t'.2 (mapL eL e H.inj (l, op)))
        (CSSTower.trStep P (fun l => !β (eL l)) (!o) (fun s => r (H.eSite s)) t.2 (l, op)) :=
    fun op => ⟨h1.trStep H β o r (l, op), h2.trStep H (fun l => !β l) (!o) r (l, op)⟩
  cases op with
  | wait q =>
    by_cases hp : ph (eL l) = true
    · simp only [trStepS, mapL, Op.map, hp, ite_true]
      exact ⟨h1.trEcs H o l r [q],
        (h2.update q (congrArg₂ (· + ·) (h2.est q) (h1.est q))).trEcs H (!o) l r [q]⟩
    by_cases hh : had (eL l) = true
    · simp only [trStepS, trStepH, mapL, Op.map, hp, hh, ite_true, Bool.false_eq_true, ite_false]
      exact ⟨(h1.update q (h2.est q)).trEcs H o l r [q],
        (h2.update q (h1.est q)).trEcs H (!o) l r [q]⟩
    · simp only [trStepS, trStepH, mapL, Op.map, hp, hh, Bool.false_eq_true, ite_false]
      exact hS (.wait q)
  | prep q => exact hS (.prep q)
  | cnot a b hab => exact hS (.cnot a b hab)
  | meas q => exact hS (.meas q)

/-- The trackers along the locations of `P`. -/
theorem tsim_trackS (had ph β : L' → Bool) (o : Bool) (r : Site P' → Bool) :
    ∀ (xs : List (L × Op Q)) {t' : TrSt Q' L' × TrSt Q' L'} {t : TrSt Q L × TrSt Q L},
      H.TSim t'.1 t.1 → H.TSim t'.2 t.2 →
      H.TSim (trackS P' had ph β o r r (mapP eL e H.inj xs) t').1
          (trackS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
            (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) xs t).1 ∧
        H.TSim (trackS P' had ph β o r r (mapP eL e H.inj xs) t').2
          (trackS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
            (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) xs t).2
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, _, _, h1, h2 =>
    have h := H.tsim_trStepS had ph β o r h1 h2 x
    tsim_trackS had ph β o r xs h.1 h.2

end IsTail

/-! ### The trackers through a prefix with the record `0` -/

section Prefix

variable {L Q : Type} [DecidableEq L] [DecidableEq Q] {P : List (L × Op Q)}

/-- The record vanishes on the gadget of the location `l` and on the EC gadgets after it. -/
def RecZeroAt (P : List (L × Op Q)) (r : Site P → Bool) (l : L) : Prop :=
  (∀ g, r (gs P l g) = false) ∧ ∀ (k : Lnk P), k.val.1 = l → ∀ h g, r (es P k h g) = false

/-- A tracker without frames and records. -/
abbrev TZero (t : TrSt Q L) : Prop := t = ⟨0, 0⟩

omit [DecidableEq L] in
/-- An update of a frame by `0`. -/
theorem tzero_update (q : Q) {v : W7} (hv : v = 0) :
    TZero (⟨Function.update (0 : Q → W7) q v, 0⟩ : TrSt Q L) := by
  subst hv
  exact congrArg (fun f => (⟨f, 0⟩ : TrSt Q L)) (Function.update_eq_self (β := fun _ => W7) q 0)

/-- The estimate of `P0` from the record `0` is `0`. -/
theorem p0est_eq_zero {ρ : Fin 2 → W7} (h : ∀ j i, ρ j i = false) : p0est ρ = 0 :=
  p0est_of_exact' (by
    rw [show ρ 0 = 0 from funext fun i => h 0 i]
    decide)

/-- The correction of the syndrome of the word `0`. -/
theorem corr_zero_add : (0 : W7) + corr (syn (0 + 0)) = 0 := by decide

/-- The gadget of a location that is no measurement keeps the empty tracker. -/
theorem trGad_zero {r : Site P → Bool} {l : L} (hr : RecZeroAt P r l) (b : Bool) {op : Op Q}
    (hop : ∀ q, op ≠ .meas q) {t : TrSt Q L} (ht : TZero t) : TZero (trGad P b l r t op) := by
  subst ht
  cases op with
  | prep q =>
    cases b
    · exact tzero_update q (p0est_eq_zero fun j i => hr.1 _)
    · exact tzero_update q rfl
  | cnot a c hac =>
    cases b
    · exact tzero_update c (add_zero _)
    · exact tzero_update a (add_zero _)
  | meas q => exact absurd rfl (hop q)
  | wait q => rfl

/-- The EC gadgets after a location with the record `0` keep the empty tracker. -/
theorem trEcs_zero {r : Site P → Bool} {l : L} (hr : RecZeroAt P r l) (o : Bool) (qs : List Q)
    {t : TrSt Q L} (ht : TZero t) : TZero (trEcs P o l r t qs) := by
  have hH : ∀ (b : Bool) (k : Lnk P) (c : Bool), k.val.1 = l → ∀ {t : TrSt Q L}, TZero t →
      TZero (trHalf P b k c r t) := by
    intro b k c hk t ht
    subst ht
    cases b
    · refine tzero_update k.val.2 ?_
      have h1 : hRec (es P k c) r = 0 := funext fun i => hr.2 k hk c _
      rw [h1]
      exact corr_zero_add
    · refine tzero_update k.val.2 ?_
      exact (congrArg (0 + ·) (p0est_eq_zero (ρ := pRec (es P k c) r)
        fun j i => hr.2 k hk c _)).trans (add_zero 0)
  induction qs generalizing t with
  | nil => exact ht
  | cons q qs ih =>
    refine ih ?_
    beta_reduce
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk]
      exact hH _ _ _ rfl (hH _ _ _ rfl ht)
    · rw [dite_eq_right hk]
      exact ht

/-- **The trackers through locations with the record `0` that are no measurements stay empty.** -/
theorem trackS_zero (had ph β : L → Bool) (o : Bool) {r : Site P → Bool} :
    ∀ (xs : List (L × Op Q)), (∀ x ∈ xs, RecZeroAt P r x.1 ∧ ∀ q, x.2 ≠ .meas q) →
      trackS P had ph β o r r xs (⟨0, 0⟩, ⟨0, 0⟩) = (⟨0, 0⟩, ⟨0, 0⟩) := by
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro h
    obtain ⟨hr, hop⟩ := h x List.mem_cons_self
    have hS : ∀ (β : L → Bool) (o : Bool),
        trStep P β o r (⟨0, 0⟩ : TrSt Q L) x = ⟨0, 0⟩ := fun β o =>
      trEcs_zero hr o x.2.supp (trGad_zero hr (β x.1) hop rfl)
    have h1 : trStepS P had ph β o r r (⟨0, 0⟩, ⟨0, 0⟩) x = (⟨0, 0⟩, ⟨0, 0⟩) := by
      obtain ⟨l, op⟩ := x
      cases op with
      | wait q =>
        simp only [trStepS, trStepH]
        have hu : TZero (⟨Function.update (0 : Q → W7) q 0, 0⟩ : TrSt Q L) :=
          tzero_update q rfl
        split_ifs
        · exact Prod.ext (trEcs_zero hr o [q] rfl) (trEcs_zero hr (!o) [q] hu)
        · exact Prod.ext (trEcs_zero hr o [q] hu) (trEcs_zero hr (!o) [q] hu)
        · exact Prod.ext (hS β o) (hS (fun l => !β l) (!o))
      | prep q => exact Prod.ext (hS β o) (hS (fun l => !β l) (!o))
      | cnot a b hab => exact Prod.ext (hS β o) (hS (fun l => !β l) (!o))
      | meas q => exact Prod.ext (hS β o) (hS (fun l => !β l) (!o))
    refine Eq.trans ?_ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact congrArg (trackS P had ph β o r r xs) h1

end Prefix

/-! ### The decoder of the simulation -/

namespace IsTail

variable {L Q L' Q' : Type} [DecidableEq L] [DecidableEq Q] [DecidableEq L'] [DecidableEq Q']
  {eL : L → L'} {e : Q → Q'} {Pre : List (L' × Op Q')} {P : List (L × Op Q)}
  {P' : List (L' × Op Q')} (H : IsTail eL e Pre P P')

/-- **The trackers of `FT(P')`** on a record that vanishes on the prefix are those of `FT(P)`. -/
theorem trackS_tail (had ph β : L' → Bool) (o : Bool) {r : Site P' → Bool}
    (hr : ∀ x ∈ Pre, RecZeroAt P' r x.1 ∧ ∀ q, x.2 ≠ .meas q) :
    H.TSim (trackS P' had ph β o r r P' (⟨0, 0⟩, ⟨0, 0⟩)).1
        (trackS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
          (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) P (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
      H.TSim (trackS P' had ph β o r r P' (⟨0, 0⟩, ⟨0, 0⟩)).2
        (trackS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
          (fun s => r (H.eSite s)) (fun s => r (H.eSite s)) P (⟨0, 0⟩, ⟨0, 0⟩)).2 := by
  have h1 : trackS P' had ph β o r r P' (⟨0, 0⟩, ⟨0, 0⟩) =
      trackS P' had ph β o r r (mapP eL e H.inj P) (⟨0, 0⟩, ⟨0, 0⟩) := by
    have h2 : trackS P' had ph β o r r P' (⟨0, 0⟩, ⟨0, 0⟩) =
        trackS P' had ph β o r r (Pre ++ mapP eL e H.inj P) (⟨0, 0⟩, ⟨0, 0⟩) :=
      congrArg (fun xs => trackS P' had ph β o r r xs (⟨0, 0⟩, ⟨0, 0⟩)) H.eq
    refine h2.trans ((List.foldl_append ..).trans ?_)
    exact congrArg (trackS P' had ph β o r r (mapP eL e H.inj P)) (trackS_zero had ph β o Pre hr)
  rw [h1]
  exact H.tsim_trackS had ph β o r P H.tsim_zero H.tsim_zero

/-- **The decoded record of `FT(P')`** on a record that vanishes on the prefix is, at the
locations of `P`, that of `FT(P)`. -/
theorem decRecS_tail (had ph β : L' → Bool) (o : Bool) {r : Site P' → Bool}
    (hr : ∀ x ∈ Pre, RecZeroAt P' r x.1 ∧ ∀ q, x.2 ≠ .meas q) (l : L) :
    decRecS P' had ph β o r (eL l) =
      decRecS P (fun l => had (eL l)) (fun l => ph (eL l)) (fun l => β (eL l)) o
        (fun s => r (H.eSite s)) l := by
  obtain ⟨h1, h2⟩ := H.trackS_tail had ph β o hr
  unfold decRecS
  rw [h1.reg, h2.reg]

end IsTail

end QHam
