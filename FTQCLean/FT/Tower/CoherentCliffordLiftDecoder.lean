/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordStabilizer

/-!
# The lifting step of Lemma 15.7: the decoder on codeword-shaped record flips

`FTQCLean.FT.Tower.CoherentCliffordStabilizer` proves Theorem 15.5 as a statistical distance for
every Clifford circuit from one classical hypothesis, the lifting step `QCoh.LiftStab`: a
spacetime stabilizer of `D` avoiding `Ψ` lifts to one of `FT(D')` avoiding two good fault paths,
whose record flip the decoder `STower.decRecS` turns, **for every record**, into the record flip
of the stabilizer of `D`. This file settles the decoder half of the lifting step: the decoder is
equivariant under every record flip of *codeword shape*, so that the lifting step reduces to a
statement about Pauli frames only (`QCoh.LiftCw`).

## Codeword-shaped record flips

A record flip `δ` of `FT(C)` has codeword shape over a flip `τ` of the records of `C`
(`QCoh.CwFlip`) if

* on the comparisons of every verified ancilla `P0` (of a gadget or of a half of an EC gadget)
  it flips words of the simplex code (the stabilizer: codewords of parity `0`);
* on the transversal measurement of every half of an EC gadget it flips a Hamming codeword
  (syndrome `0`);
* on the transversal measurement of the gadget of every location `l` it flips a Hamming codeword
  of parity `τ l`.

These are the record flips of the encoded spacetime stabilizers: an encoded Pauli operator is a
product of Hamming codewords on the data blocks, it flips the transversal measurements by such
codewords, and the stabilizers of a verified ancilla flip its comparisons by simplex codewords.

## Main statements

* `QCoh.p0est_add`, `QCoh.trEcs_add`: the estimate of a verified ancilla and the trackers of the
  EC gadgets are invariant under codeword-shaped flips (decoding is affine along codewords,
  `CSSTower.dec_add_of_syn`, and the coset leader is constant on cosets of the simplex code,
  `CSSTower.ldr_add_of_exact`).
* `QCoh.trackS_add` (**the decoder on a shifted record**): along a program with distinct labels,
  the tracked frames of the shifted record are those of the record, and the decoded record is
  shifted by `τ` at the processed measurements, in the picture of their basis.
* `QCoh.decRecS_add` (**equivariance of the decoder**): `decRecS (r + δ) = decRecS r + τ` for
  every record `r`, for every codeword-shaped `δ` over a `τ` supported on the measurements.
* `QCoh.liftStab_of_liftCw` (**the reduction**): the lifting step `QCoh.LiftStab` follows from
  `QCoh.LiftCw`, the existence of lifted spacetime stabilizers with codeword-shaped record flips
  over the record flip of the stabilizer of `D`, a statement about Pauli frames on the ideal
  Steane gadgets only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, the \*-decoder argument around eq. (15.67)), Section 12.3 (Steane error
correction), Section 14.5.2 (the verified ancillas).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

/-! ### Decoding along codewords -/

section Words

/-- **Correcting by the syndrome is invariant along codewords.** -/
theorem corr_syn_add {d : W7} (hd : syn d = 0) (h e : W7) :
    corr (syn (h + d + e)) = corr (syn (h + e)) := by
  rw [syn_add, syn_add, syn_add, hd, add_zero]

/-- **Decoding is affine along codewords**, the logical shift being the parity. -/
theorem dec_add_add {d : W7} (hd : syn d = 0) (h e : W7) :
    dec (h + d + e) = dec (h + e) + par d := by
  rw [show h + d + e = d + (h + e) by abel, dec_add_of_syn hd, add_comm]

theorem w7_add_self (v : W7) : v + v = 0 := by
  funext i
  change v i + v i = false
  cases v i <;> rfl

/-- **The estimate of a verified ancilla is invariant under simplex flips of its comparisons.** -/
theorem p0est_add {ρ δ : Fin 2 → W7} (h0 : Exact (δ 0) 0) (h1 : Exact (δ 1) 0) :
    p0est (ρ + δ) = p0est ρ := by
  unfold p0est
  have e : (ρ + δ) 0 + (ρ + δ) 1 = (δ 0 + δ 1) + (ρ 0 + ρ 1) := by
    simp only [Pi.add_apply]
    abel
  have hs : Exact (δ 0 + δ 1) 0 := by simpa using h0.add h1
  have hiff : Exact ((δ 0 + δ 1) + (ρ 0 + ρ 1)) 0 ↔ Exact (ρ 0 + ρ 1) 0 := by
    constructor
    · intro h
      have := hs.add h
      rwa [← add_assoc, w7_add_self, zero_add, add_zero] at this
    · intro h
      simpa using hs.add h
  rw [e]
  by_cases hρ : Exact (ρ 0 + ρ 1) 0
  · simp only [hiff.mpr hρ, hρ, ↓reduceIte, Pi.add_apply]
    rw [add_comm (ρ 0), ldr_add_of_exact h0]
  · have hρ' : ¬Exact ((δ 0 + δ 1) + (ρ 0 + ρ 1)) 0 := fun h => hρ (hiff.mp h)
    simp only [hρ', hρ, ↓reduceIte]

end Words

/-! ### Codeword-shaped record flips -/

section Shape

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **A codeword-shaped record flip** `δ` of `FT(C)` over the flip `τ` of the records of `C`:
simplex codewords on the comparisons of every verified ancilla, Hamming codewords on the
transversal measurements of the EC gadgets, and on the transversal measurement of the gadget of
every location `l` a Hamming codeword of parity `τ l`. -/
structure CwFlip (δ : Site P → Bool) (τ : L → Bool) : Prop where
  /-- The comparisons of the ancillas of the EC gadgets flip simplex codewords. -/
  ec_cmp : ∀ (k : Lnk P) (h : Bool) (j : Fin 2), Exact (pRec (es P k h) δ j) 0
  /-- The transversal measurements of the EC gadgets flip Hamming codewords. -/
  ec_syn : ∀ (k : Lnk P) (h : Bool), syn (hRec (es P k h) δ) = 0
  /-- The comparisons of the ancillas of the gadgets flip simplex codewords. -/
  gad_cmp : ∀ (l : L) (j : Fin 2), Exact (pRec (gs P l) δ j) 0
  /-- The transversal measurements of the gadgets flip Hamming codewords. -/
  gad_syn : ∀ l : L, syn (hRec (gs P l) δ) = 0
  /-- The transversal measurement of the gadget of `l` flips a codeword of parity `τ l`. -/
  gad_par : ∀ l : L, par (hRec (gs P l) δ) = τ l

variable {P}

theorem pRec_add {L' : Type} (lab : HLoc → L') (r δ : L' → Bool) :
    pRec lab (r + δ) = pRec lab r + pRec lab δ := rfl

theorem hRec_add {L' : Type} (lab : HLoc → L') (r δ : L' → Bool) :
    hRec lab (r + δ) = hRec lab r + hRec lab δ := rfl

variable {δ : Site P → Bool} {τ : L → Bool}

theorem CwFlip.p0est_es (hδ : CwFlip P δ τ) (k : Lnk P) (h : Bool) (r : Site P → Bool) :
    p0est (pRec (es P k h) (r + δ)) = p0est (pRec (es P k h) r) := by
  rw [pRec_add]
  exact p0est_add (hδ.ec_cmp k h 0) (hδ.ec_cmp k h 1)

theorem CwFlip.p0est_gs (hδ : CwFlip P δ τ) (l : L) (r : Site P → Bool) :
    p0est (pRec (gs P l) (r + δ)) = p0est (pRec (gs P l) r) := by
  rw [pRec_add]
  exact p0est_add (hδ.gad_cmp l 0) (hδ.gad_cmp l 1)

/-- **A half of an EC gadget is blind to codeword-shaped flips.** -/
theorem CwFlip.trHalf_add (hδ : CwFlip P δ τ) (t : Bool) (k : Lnk P) (h : Bool)
    (r : Site P → Bool) (tr : TrSt Q L) : trHalf P t k h (r + δ) tr = trHalf P t k h r tr := by
  unfold trHalf
  split_ifs
  · rw [hδ.p0est_es]
  · rw [hRec_add, corr_syn_add (hδ.ec_syn k h)]

theorem CwFlip.trEC_add (hδ : CwFlip P δ τ) (o : Bool) (k : Lnk P) (r : Site P → Bool)
    (tr : TrSt Q L) : trEC P o k (r + δ) tr = trEC P o k r tr := by
  unfold trEC
  rw [hδ.trHalf_add, hδ.trHalf_add]

/-- **The trackers of the EC gadgets are blind to codeword-shaped flips.** -/
theorem CwFlip.trEcs_add (hδ : CwFlip P δ τ) (o : Bool) (l : L) (r : Site P → Bool)
    (qs : List Q) (tr : TrSt Q L) : trEcs P o l (r + δ) tr qs = trEcs P o l r tr qs := by
  dsimp only [trEcs]
  refine List.foldl_ext _ _ _ fun tr' q _ => ?_
  split_ifs
  · exact hδ.trEC_add o _ r tr'
  · rfl

end Shape

/-! ### The tracker on a shifted record -/

section Rel

variable {Q L : Type} [DecidableEq L]

/-- The relation between the tracker states of the record and of the shifted record: the same
frames, and the decoded records differ by `σ` on the labels of `done`. -/
def TrRel (σ : L → Bool) (done : List L) (t t' : TrSt Q L) : Prop :=
  t'.est = t.est ∧ ∀ l, t'.reg l = t.reg l + if l ∈ done then σ l else false

theorem TrRel.mono_est {σ : L → Bool} {done : List L} {t t' : TrSt Q L} (h : TrRel σ done t t')
    (f : (Q → W7) → (Q → W7)) : TrRel σ done ⟨f t.est, t.reg⟩ ⟨f t'.est, t'.reg⟩ :=
  ⟨by simp only [h.1], h.2⟩

/-- Moving a label without a record change into `done`. -/
theorem TrRel.cons_of_zero {σ : L → Bool} {done : List L} {t t' : TrSt Q L}
    (h : TrRel σ done t t') {l : L} (hl : σ l = false) : TrRel σ (l :: done) t t' := by
  refine ⟨h.1, fun l' => ?_⟩
  rw [h.2 l']
  by_cases e : l' = l
  · subst e
    simp [hl]
  · simp [e]

/-- Recording a decoded outcome shifted by `σ l` at a label `l` not yet in `done`. -/
theorem TrRel.update {σ : L → Bool} {done : List L} {t t' : TrSt Q L} (h : TrRel σ done t t')
    {l : L} (hl : l ∉ done) (v : Bool) :
    TrRel σ (l :: done) ⟨t.est, Function.update t.reg l v⟩
      ⟨t'.est, Function.update t'.reg l (v + σ l)⟩ := by
  refine ⟨h.1, fun l' => ?_⟩
  by_cases e : l' = l
  · subst e
    simp
  · simp only [Function.update_of_ne e, h.2 l', List.mem_cons, e, false_or]

end Rel

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trEcs_reg (o : Bool) (l : L) (r : Site P → Bool) :
    ∀ (qs : List Q) (tr : TrSt Q L), (trEcs P o l r tr qs).reg = tr.reg
  | [], _ => rfl
  | q :: qs, tr => by
    unfold trEcs
    simp only [List.foldl_cons]
    refine (trEcs_reg o l r qs _).trans ?_
    split_ifs
    · simp only [trEC, trHalf]
      split_ifs <;> rfl
    · rfl

/-- The EC trackers do not change the decoded record, and depend on the frames only. -/
theorem trEcs_congr (o : Bool) (l : L) (r : Site P → Bool) :
    ∀ (qs : List Q) (tr tr' : TrSt Q L), tr'.est = tr.est →
      (trEcs P o l r tr' qs).est = (trEcs P o l r tr qs).est
  | [], _, _, h => h
  | q :: qs, tr, tr', h => by
    unfold trEcs
    simp only [List.foldl_cons]
    refine trEcs_congr o l r qs _ _ ?_
    split_ifs with hk
    · unfold trEC trHalf
      simp only [h]
      split_ifs <;> rfl
    · exact h

theorem TrRel.trEcs {σ : L → Bool} {done : List L} {t t' : TrSt Q L} (h : TrRel σ done t t')
    {δ : Site P → Bool} {τ : L → Bool} (hδ : CwFlip P δ τ) (o : Bool) (l : L)
    (r : Site P → Bool) (qs : List Q) :
    TrRel σ done (trEcs P o l r t qs) (trEcs P o l (r + δ) t' qs) := by
  rw [hδ.trEcs_add]
  refine ⟨trEcs_congr o l r qs t t' h.1, fun l' => ?_⟩
  rw [trEcs_reg, trEcs_reg]
  exact h.2 l'

variable {δ : Site P → Bool} {τ : L → Bool}

/-- The flip of the decoded record in a picture of basis `β`: at the measurements of basis
`false` in that picture. -/
def picFlip (β τ : L → Bool) (l : L) : Bool :=
  if β l then false else τ l

/-- **The tracker of a picture through the gadget of a location**, on the shifted record. -/
theorem TrRel.trGad (hδ : CwFlip P δ τ) (β : L → Bool) {done : List L} {t t' : TrSt Q L}
    (h : TrRel (picFlip β τ) done t t') (x : L × Op Q) (hx : x.1 ∉ done)
    (hτ : isMeas x.2 = false → τ x.1 = false) (r : Site P → Bool) :
    TrRel (picFlip β τ) (x.1 :: done) (CSSTower.trGad P (β x.1) x.1 r t x.2)
      (CSSTower.trGad P (β x.1) x.1 (r + δ) t' x.2) := by
  obtain ⟨l, op⟩ := x
  simp only at hx hτ ⊢
  have hz : isMeas op = false → picFlip β τ l = false := fun hm => by
    simp [picFlip, hτ hm]
  cases op with
  | prep q =>
    refine TrRel.cons_of_zero ?_ (hz rfl)
    simp only [CSSTower.trGad]
    split_ifs
    · exact h.mono_est fun e => Function.update e q 0
    · rw [hδ.p0est_gs]
      exact h.mono_est fun e => Function.update e q (p0est (pRec (gs P l) r))
  | cnot a c hac =>
    refine TrRel.cons_of_zero ?_ (hz rfl)
    simp only [CSSTower.trGad]
    split_ifs
    · exact h.mono_est fun e => Function.update e a (e a + e c)
    · exact h.mono_est fun e => Function.update e c (e c + e a)
  | wait q =>
    exact TrRel.cons_of_zero h (hz rfl)
  | meas q =>
    simp only [CSSTower.trGad]
    split_ifs with hb
    · exact TrRel.cons_of_zero h (by simp [picFlip, hb])
    · have e : dec (hRec (gs P l) (r + δ) + p0est (pRec (gs P l) (r + δ)) + t'.est q) =
          dec (hRec (gs P l) r + p0est (pRec (gs P l) r) + t.est q) + picFlip β τ l := by
        rw [hδ.p0est_gs, hRec_add, h.1, show hRec (gs P l) r + hRec (gs P l) δ +
          p0est (pRec (gs P l) r) + t.est q = hRec (gs P l) r + hRec (gs P l) δ +
          (p0est (pRec (gs P l) r) + t.est q) by abel, dec_add_add (hδ.gad_syn l),
          hδ.gad_par l, ← add_assoc]
        simp [picFlip, hb]
      rw [e]
      exact h.update hx _

/-- **The tracker of a picture through the block of a location**, on the shifted record. -/
theorem TrRel.trStep (hδ : CwFlip P δ τ) (β : L → Bool) (o : Bool) {done : List L}
    {t t' : TrSt Q L} (h : TrRel (picFlip β τ) done t t') (x : L × Op Q) (hx : x.1 ∉ done)
    (hτ : isMeas x.2 = false → τ x.1 = false) (r : Site P → Bool) :
    TrRel (picFlip β τ) (x.1 :: done) (CSSTower.trStep P β o r t x)
      (CSSTower.trStep P β o (r + δ) t' x) :=
  (h.trGad hδ β x hx hτ r).trEcs hδ o x.1 r x.2.supp

omit [DecidableEq Q] [DecidableEq L] in
theorem picFlip_not (β τ : L → Bool) (l : L) :
    picFlip (fun l => !β l) τ l = if β l then τ l else false := by
  cases h : β l <;> simp [picFlip, h]

/-- The relation of the two pictures. -/
def TrRel2 (β τ : L → Bool) (done : List L) (t t' : TrSt Q L × TrSt Q L) : Prop :=
  TrRel (picFlip β τ) done t.1 t'.1 ∧ TrRel (picFlip (fun l => !β l) τ) done t.2 t'.2

/-- **The decoder of `FT(C)` through the block of a location**, on the shifted record: the
trackers of the two pictures, the exchange of the frames at a Hadamard gate, the addition of
the `X` frame to the `Z` frame at a phase gate. -/
theorem TrRel2.trStepS (hδ : CwFlip P δ τ) (had ph β : L → Bool) (o : Bool) {done : List L}
    {t t' : TrSt Q L × TrSt Q L} (h : TrRel2 β τ done t t') (x : L × Op Q) (hx : x.1 ∉ done)
    (hτ : isMeas x.2 = false → τ x.1 = false) (rX rZ : Site P → Bool) :
    TrRel2 β τ (x.1 :: done) (STower.trStepS P had ph β o rX rZ t x)
      (STower.trStepS P had ph β o (rX + δ) (rZ + δ) t' x) := by
  obtain ⟨l, op⟩ := x
  have hst : TrRel2 β τ (l :: done) (trStepH P had β o rX rZ t (l, op))
      (trStepH P had β o (rX + δ) (rZ + δ) t' (l, op)) := by
    cases op with
    | wait q =>
      simp only [trStepH]
      split_ifs with hh
      · have z1 : picFlip β τ l = false := by simp [picFlip, hτ rfl]
        have z2 : picFlip (fun l => !β l) τ l = false := by simp [picFlip, hτ rfl]
        refine ⟨?_, ?_⟩
        · refine (TrRel.cons_of_zero ?_ z1).trEcs hδ o l rX [q]
          refine ⟨?_, h.1.2⟩
          simp only [h.1.1, h.2.1]
        · refine (TrRel.cons_of_zero ?_ z2).trEcs hδ (!o) l rZ [q]
          refine ⟨?_, h.2.2⟩
          simp only [h.1.1, h.2.1]
      · exact ⟨h.1.trStep hδ β o (l, .wait q) hx hτ rX,
          h.2.trStep hδ (fun l => !β l) (!o) (l, .wait q) hx hτ rZ⟩
    | prep q =>
      exact ⟨h.1.trStep hδ β o (l, .prep q) hx hτ rX,
        h.2.trStep hδ (fun l => !β l) (!o) (l, .prep q) hx hτ rZ⟩
    | cnot a c hac =>
      exact ⟨h.1.trStep hδ β o (l, .cnot a c hac) hx hτ rX,
        h.2.trStep hδ (fun l => !β l) (!o) (l, .cnot a c hac) hx hτ rZ⟩
    | meas q =>
      exact ⟨h.1.trStep hδ β o (l, .meas q) hx hτ rX,
        h.2.trStep hδ (fun l => !β l) (!o) (l, .meas q) hx hτ rZ⟩
  cases op with
  | wait q =>
    by_cases hp : ph l = true
    · have z1 : picFlip β τ l = false := by simp [picFlip, hτ rfl]
      have z2 : picFlip (fun l => !β l) τ l = false := by simp [picFlip, hτ rfl]
      simp only [STower.trStepS, hp, ↓reduceIte]
      refine ⟨(TrRel.cons_of_zero h.1 z1).trEcs hδ o l rX [q], ?_⟩
      refine (TrRel.cons_of_zero ?_ z2).trEcs hδ (!o) l rZ [q]
      refine ⟨?_, h.2.2⟩
      simp only [h.1.1, h.2.1]
    · rw [trStepS_of_not _ _ _ _ _ _ _ _ _ (Or.inl (by simpa using hp)),
        trStepS_of_not _ _ _ _ _ _ _ _ _ (Or.inl (by simpa using hp))]
      exact hst
  | prep q => exact hst
  | cnot a c hac => exact hst
  | meas q => exact hst

/-- **The decoder on a shifted record**: along a program with distinct labels, codeword-shaped
flips leave the tracked frames unchanged and shift the decoded record by `τ` at the processed
labels, in the picture of their basis. -/
theorem trackS_rel (hδ : CwFlip P δ τ) (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) :
    ∀ (xs : List (L × Op Q)) (done : List L) (t t' : TrSt Q L × TrSt Q L),
      (xs.map Prod.fst).Nodup → (∀ x ∈ xs, x.1 ∉ done) →
      (∀ x ∈ xs, isMeas x.2 = false → τ x.1 = false) → TrRel2 β τ done t t' →
      TrRel2 β τ ((xs.map Prod.fst).reverse ++ done) (trackS P had ph β o rX rZ xs t)
        (trackS P had ph β o (rX + δ) (rZ + δ) xs t')
  | [], done, t, t', _, _, _, h => by simpa [trackS] using h
  | x :: xs, done, t, t', hnd, hd, hτ, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have h1 := h.trStepS hδ had ph β o x (hd x List.mem_cons_self)
      (hτ x List.mem_cons_self) rX rZ
    have h2 := trackS_rel hδ had ph β o rX rZ xs (x.1 :: done) _ _ hnd.2
      (fun y hy => by
        rw [List.mem_cons, not_or]
        exact ⟨fun e => hnd.1 (e ▸ List.mem_map_of_mem hy),
          hd y (List.mem_cons_of_mem _ hy)⟩)
      (fun y hy => hτ y (List.mem_cons_of_mem _ hy)) h1
    simp only [trackS, List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at h2 ⊢
    exact h2

/-- **Equivariance of the decoder** (`STower.decRecS`) under codeword-shaped record flips: if the
flip `τ` of the records of `C` vanishes off the measurements of the program, then
`decRecS (r + δ) = decRecS r + τ` for every record `r`. -/
theorem decRecS_add (hP : (P.map Prod.fst).Nodup) (hδ : CwFlip P δ τ) (had ph β : L → Bool)
    (o : Bool) (hτ : ∀ x ∈ P, isMeas x.2 = false → τ x.1 = false)
    (hτ' : ∀ l, l ∉ P.map Prod.fst → τ l = false) (r : Site P → Bool) :
    decRecS P had ph β o (r + δ) = decRecS P had ph β o r + τ := by
  have h0 : TrRel2 (Q := Q) β τ [] (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) :=
    ⟨⟨rfl, fun _ => by simp only [List.not_mem_nil, ↓reduceIte]; rfl⟩,
      ⟨rfl, fun _ => by simp only [List.not_mem_nil, ↓reduceIte]; rfl⟩⟩
  have h := trackS_rel hδ had ph β o r r P [] _ _ hP (fun _ _ => List.not_mem_nil) hτ h0
  funext l
  have hX := h.1.2 l
  have hZ := h.2.2 l
  simp only [List.append_nil, List.mem_reverse] at hX hZ
  simp only [Pi.add_apply, decRecS]
  by_cases hl : l ∈ P.map Prod.fst
  · simp only [hl, ↓reduceIte] at hX hZ
    split_ifs with hb
    · rw [hZ, picFlip_not]
      simp [hb]
    · rw [hX]
      simp [picFlip, hb]
  · simp only [hl, ↓reduceIte] at hX hZ
    rw [hτ' l hl]
    split_ifs <;> simp [hX, hZ]

end Track

/-! ### The reduction of the lifting step to Pauli frames -/

section Reduction

variable {Out : Type}

theorem foldl_qupd_apply_of_notMeas {L Q : Type} [DecidableEq L] (f : L → Bool) (l : L) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (∀ x ∈ P, x.1 = l → isMeas x.2 = false) →
      P.foldl (fun r x => qupd x.1 x.2 (f x.1) r) r l = r l
  | [], _, _ => rfl
  | x :: P, r, h => by
    simp only [List.foldl_cons]
    rw [foldl_qupd_apply_of_notMeas f l P _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    obtain ⟨l', op⟩ := x
    cases op with
    | meas q =>
      have hne : l ≠ l' := fun e => by
        have := h (l', .meas q) List.mem_cons_self e.symm
        simp [isMeas] at this
      simp [qupd, Function.update_of_ne hne]
    | _ => rfl

/-- **The record of a program vanishes off its measurements.** -/
theorem regRec_apply_of_notMeas {L Q : Type} [DecidableEq L] (P : List (L × Op Q))
    (s : L → Bool) (l : L) (h : ∀ x ∈ P, x.1 = l → isMeas x.2 = false) : regRec P s l = false :=
  foldl_qupd_apply_of_notMeas s l P 0 h

theorem mem_fixP_meas {Q L : Type} [DecidableEq Q] :
    ∀ (T : Finset Q) (P : List (L × Op Q)) {x : L × Op Q}, x ∈ fixP T P →
      ∃ y ∈ P, y.1 = x.1 ∧ isMeas y.2 = isMeas x.2
  | _, [], _, h => absurd h List.not_mem_nil
  | T, y :: P, x, h => by
    obtain ⟨l, op⟩ := y
    cases op with
    | prep q =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨z, hz, h1, h2⟩ := mem_fixP_meas _ P h
        exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    | cnot a c hac =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨z, hz, h1, h2⟩ := mem_fixP_meas _ P h
        exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    | meas q =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨z, hz, h1, h2⟩ := mem_fixP_meas _ P h
        exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    | wait q =>
      simp only [fixP] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨z, hz, h1, h2⟩ := mem_fixP_meas _ P h
          exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨z, hz, h1, h2⟩ := mem_fixP_meas _ P h
          exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩

/-- **The lifting step with codeword-shaped record flips**: every spacetime stabilizer of `D`
avoiding `Ψ` lifts, for any two fault paths of `FT(D')` whose bad locations lie in `Ψ`, to a
spacetime stabilizer of `FT(D')` avoiding both paths whose record flip has codeword shape over
the record flip of the stabilizer of `D` (`QCoh.CwFlip`). A statement about Pauli frames on the
ideal Steane gadgets only. -/
def LiftCw (D : STower.Circuit Out) : Prop :=
  ∀ (Ψ : Finset D.L) (V : PFrame D.L D.Q), Stab D Ψ V →
    ∀ Φ Φ' : Finset (sft D.fixC).L,
      badX D.fixC.nodup Φ ∪ badX D.fixC.nodup Φ' ⊆ Ψ →
        ∃ V', Stab (sft D.fixC) (Φ ∪ Φ') V' ∧
          CwFlip D.fixC.prog (regRec (sft D.fixC).prog V'.flip) (regRec D.prog V.flip)

/-- **The lifting step from its frame part**: the decoder half of `QCoh.LiftStab` holds for every
codeword-shaped record flip (`QCoh.decRecS_add`). -/
theorem liftStab_of_liftCw (D : STower.Circuit Out) (h : LiftCw D) : LiftStab D := by
  intro Ψ V hV Φ Φ' hΨ
  obtain ⟨V', hV', hcw⟩ := h Ψ V hV Φ Φ' hΨ
  refine ⟨V', hV', fun r => decRecS_add D.fixC.nodup hcw _ _ _ false (fun x hx hm => ?_)
    (fun l hl => absurd (D.fixC.complete l) hl) r⟩
  obtain ⟨y, hy, h1, h2⟩ := mem_fixP_meas ∅ D.prog hx
  refine regRec_apply_of_notMeas _ _ _ fun z hz hzl => ?_
  rw [List.inj_on_of_nodup_map D.nodup hz hy (hzl.trans h1.symm)]
  exact h2.trans hm

end Reduction

end QCoh
