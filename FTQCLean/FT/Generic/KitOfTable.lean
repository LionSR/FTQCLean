/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitMeasDecode
import FTQCLean.FT.Generic.KitMeasProgram
import FTQCLean.FT.Generic.KitMeasSlices
import FTQCLean.FT.Generic.KitSteaneBridge
import FTQCLean.FT.Generic.KitSteaneInj
import FTQCLean.FT.Generic.KitUnivTower

/-!
# The gadget table given by lists of locations (Definition 10.5)

The threshold theorems of the library take a gadget table `Kit`: a code and, for the error
correction and for every shape of location, a program with a classical memory. The gadgets of a
stabilizer code are given by lists of locations `MLoc` on qubits. This file reads such lists as a
gadget table over the qubit alphabet, for the locations of any alphabet `A'`: qubits, if a block has
one logical qubit, or registers of qubits. If the lists satisfy the GPP, the GCP, the ECRP and the
ECCP, the table is fault tolerant.

The scratch memory of a block holds the record of the outcomes of a gadget.

## Main definitions

* `Kit.ofTable`: the gadget table of the lists `sh σ` of the shapes and `ecP` of the error
  correction.

## Main statements

* `Kit.ofTable_isFTF`: it is fault tolerant, the gadgets of the fragile shapes being correct
  without faults only (Gottesman, Sections 13.3, 13.5).

* `Kit.ofTable_fragLocal`: the magic state is prepared at most once in a gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.5, 10.10, 10.11, 10.13–10.18; Section 15.3.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip MemEC SteaneKit KitCode BlockCode EnvSlice

namespace KitMeas

/-! ### The memory of a block -/

/-- The record of `N` outcomes. -/
def rdN (N : ℕ) (m : Fin N → F2) (i : ℕ) : F2 := if h : i < N then m ⟨i, h⟩ else 0

/-- The first `N` outcomes. -/
def wrN (N : ℕ) (x : ℕ → F2) (i : Fin N) : F2 := x i

/-- The memory of one block holds a record. -/
theorem stores_block (N : ℕ) : Stores (rdN N) (wrN N) N := by
  refine ⟨fun x hx => ?_, fun m i hi => dite_eq_right (not_lt.2 hi)⟩
  funext i
  rw [rdN]
  split_ifs with h
  · rfl
  · exact (hx i (not_lt.1 h)).symm

/-- The memory of the blocks of a location holds a record, stored in every block and read from
the first one. -/
theorem stores_blocks {n : ℕ} (h : 0 < n) (N : ℕ) :
    Stores (fun m : Fin n → Fin N → F2 => rdN N (m ⟨0, h⟩)) (fun x _ => wrN N x) N :=
  ⟨(stores_block N).1, fun _ => (stores_block N).2 _⟩

/-- The length of a list of at least two locations. -/
theorem length_eq_sub_add {α : Type} {P : List α} (h : 2 ≤ P.length) :
    P.length = P.length - 2 + 2 := (Nat.sub_add_cancel h).symm

/-- A location other than the preparation of a magic state is not an injection. -/
theorem isInj_getL {u : Prop} {V Bc : Type} {P : List (MLoc V Bc)} {n : ℕ} (hP : Fits u P)
    (hn : P.length = n + 2) (i : Fin (n + 2)) (h : ∀ a, getL P hn i ≠ .prepT a) :
    isInj (shOf (opOf i (getL P hn i)) (injOK_getL hP hn i)) = false :=
  isInj_shOf _ _ fun q hq => by
    cases hk : getL P hn i with
    | prepT a => exact h a hk
    | _ =>
      rw [hk] at hq
      cases hq

end KitMeas

namespace Kit

open KitMeas

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {V Rq : Type}
  [Fintype V] [DecidableEq V] [Fintype Rq] [DecidableEq Rq] {t : ℕ} {u : Prop} {Rd : Type}
  (rdL : F2 → Rd) (Cq : BlockCode (V → F2) Lb' Rq) (rdW : (V → Rd) → A'.Rd)
  (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) (L : ℕ)
  {ecP : List (MLoc V Empty)} (hec : Fits u ecP) (h2e : 2 ≤ ecP.length)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (h2 : ∀ σ, 2 ≤ (sh σ).length) (hL : ∀ σ, (sh σ).length ≤ L) (par : ∀ σ, A'.P σ → Fin 2 → F2)
  (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ) (amax : ℕ)
  (har : ∀ σ, A'.ar σ ≤ amax)

/-- **The program of the gadget of a shape** for a parameter. -/
noncomputable def ofTableProg (σ : A'.Sh) (p : A'.P σ) :
    Prog (alph u rdL) (Fin (A'.ar σ) × V) (Fin (A'.ar σ) → Fin L → F2) ((sh σ).length - 2) :=
  mprog rdL (hsh σ) (length_eq_sub_add (h2 σ)) (fun m => rdN L (m ⟨0, h0 σ⟩))
    (fun x _ => wrN L x) (par σ p)

/-- **The gadget table given by lists of locations** (Gottesman, Definition 10.5), over the qubit
alphabet with the readable part `rdL` of a basis state, for the locations of the alphabet `A'`:
`rdW` reads the readable part of the logical basis state off a readout of the block, `sh σ` is the
gadget of the shape `σ`, `par σ p` its parameters as two bits, `lab σ` its outcome read off the
record, and `ecP` is the error correction. The scratch memory of a block holds the record of the
outcomes. -/
noncomputable def ofTable : Kit A' (alph u rdL) V (Fin L → F2) Rq where
  code := Cq
  rdW := rdW
  rdW_dec := hrd
  s0 := 0
  ne := ecP.length - 2
  ec := mprog rdL hec (length_eq_sub_add h2e) (rdN L) (wrN L) 0
  ec_self s s' o i := mprog_sel_congr hec (length_eq_sub_add h2e) s s' o i
  ng σ := (sh σ).length - 2
  gsh σ i := shOf (opOf i (getL (sh σ) (length_eq_sub_add (h2 σ)) i)) (injOK_getL (hsh σ) _ i)
  gpos σ i := posOf (opOf i (getL (sh σ) (length_eq_sub_add (h2 σ)) i))
    (injOK_getL (hsh σ) _ i) (cxNe_getL (hsh σ) _ i)
  gsel σ i p := (ofTableProg rdL L hsh h2 par h0 σ p).sel i
  gupd σ i p := (ofTableProg rdL L hsh h2 par h0 σ p).upd i
  fin σ m := A'.vis σ (lab σ (rdN L (m ⟨0, h0 σ⟩)))
  gad_self σ _ s s' o i := mprog_sel_congr (hsh σ) (length_eq_sub_add (h2 σ)) s s' o i
  fin_indep σ p₀ _ s s' o := congrArg (fun m : Fin (A'.ar σ) → Fin L → F2 =>
    A'.vis σ (lab σ (rdN L (m ⟨0, h0 σ⟩))))
      (mprog_runTo_congr (rdL := rdL) (Mm := Fin (A'.ar σ) → Fin L → F2)
        (rd := fun m => rdN L (m ⟨0, h0 σ⟩)) (wr := fun x _ => wrN L x) (θ := par σ p₀) (hsh σ)
        (length_eq_sub_add (h2 σ)) s s' o _ le_rfl (Nat.succ_ne_zero _))
  glen := L
  ng_le σ := (length_eq_sub_add (h2 σ)).symm.trans_le (hL σ)
  amax := amax
  ar_le := har

/-! ### Fault tolerance -/

variable {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
  (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
  (hm : ∀ r r' x, r ≤ r' → pass r x → pass r' x)

include hf hm in
/-- **The error correction of the table is fault tolerant** (Gottesman, Definitions 10.17,
10.18), if the list `ecP` satisfies the ECRP and the ECCP. -/
theorem ofTable_ecFT [Inhabited Lb'] (heL : ecP.length ≤ L)
    (he : ∀ s ≤ t, ∀ (r' : ℕ → F2) (M : Matrix (V → F2) (V → F2) ℂ), MRun 0 0 ecP s 0 r' M → ∀ ρ,
      M * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
        ∀ r, r + s ≤ t → pass r ρ → M * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).ECFT t := by
  intro R _ _ F r hloc e₀ s p
  refine Cq.isECb_envExt e₀ fun e e' => ?_
  have h := esl_pOp_mem (hP := hec) (hn := length_eq_sub_add h2e) (θ := 0)
    ((length_eq_sub_add h2e).symm.trans_le heL) (stores_block L) r hloc s p e e'
  generalize rdN L _ = r' at h
  have hle : ∀ (𝓛 : Set (Matrix Lb' Lb' ℂ)) (ρ : Rq), (∀ s' ≤ #F, ∀ M,
      MRun 0 0 ecP s' 0 r' M → M * enc1 Cq ρ ∈ outs1 Cq pass s' 𝓛) →
      esl e e' (r.pOp (List.finRange (ecP.length - 2 + 2)) s p) * enc1 Cq ρ ∈
        outs1 Cq pass #F 𝓛 := by
    intro 𝓛 ρ h'
    refine (Submodule.span_le.2 ?_ : runSpan 0 0 ecP #F 0 r' ≤
      (outs1 Cq pass #F 𝓛).comap (mulRightLinearMap _ ℂ (enc1 Cq ρ))) h
    rintro M ⟨s', hs', hM⟩
    refine (Submodule.span_mono ?_ : outs1 Cq pass s' 𝓛 ≤ outs1 Cq pass #F 𝓛) (h' s' hs' M hM)
    rintro _ ⟨ρ', hρ', L, hL, rfl⟩
    exact ⟨ρ', hm _ _ _ hs' hρ', L, hL, rfl⟩
  refine isECb_of_outs1 Cq hf (fun hs ρ => ?_) fun m ρ hmt hρ => ?_
  · exact hle _ ρ fun s' hs' M hM => (he s' (hs'.trans hs) r' M hM ρ).1
  · exact hle _ ρ fun s' hs' M hM => (he s' (by omega) r' M hM ρ).2 m (by omega) hρ

variable {fr : A'.Sh → Bool}
  (hg : ∀ (σ : A'.Sh) (p : A'.P σ) (r : Fin (A'.ar σ) → ℕ) (s : ℕ), (fr σ = true → s = 0) →
    ∑ b, r b + s ≤ t → ∀ ρ : Fin (A'.ar σ) → Rq, (∀ b, pass (r b) (ρ b)) → ∀ (r' : ℕ → F2)
      (M : Matrix (Fin (A'.ar σ) × V → F2) (Fin (A'.ar σ) × V → F2) ℂ),
        MRun (par σ p) 0 (sh σ) s 0 r' M → M * encCol Cq ρ ∈
          outs Cq pass (fun _ => ∑ b, r b + s) {A'.gate σ p (lab σ r')})

omit [∀ r x, Decidable (pass r x)] in
include hm hg in
/-- **The slices of the Kraus operators of a gadget satisfy the GPP and the GCP** (Gottesman,
Definitions 10.10, 10.11) for the operator of the outcome of the gadget. -/
theorem ofTable_slices (σ : A'.Sh) (p : A'.P σ) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((sh σ).length - 2 + 2))}
    (r : ((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadC σ p).ViewRealization
      R F)
    (hloc : ∀ i m k, RegLocal (r.op i
      (((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadC σ p).gate i m) k)
      (((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadAt σ p).blk i))
    (s : Fin (A'.ar σ) → Fin L → F2) (ρ : Fin (A'.ar σ) → ℕ) (hT : fr σ = true → #F = 0)
    (hρ : ∑ c, ρ c + #F ≤ t) (e e' : R)
    (pth : r.PIdx (List.finRange ((sh σ).length - 2 + 2))) (ρ₁ : Fin (A'.ar σ) → Rq)
    (hρ₁ : ∀ b, pass (ρ b) (ρ₁ b))
    (N : Matrix (Fin (A'.ar σ) × V → F2) (Fin (A'.ar σ) × V → F2) ℂ)
    (hN : N = esl e e' (r.pOp (List.finRange ((sh σ).length - 2 + 2)) s pth)) :
    N * encCol Cq ρ₁ ∈
      outs Cq pass (fun _ => ∑ c, ρ c + #F) {A'.gate σ p (lab σ (rdN L
        (((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadC σ p).runMem
          (List.finRange ((sh σ).length - 2 + 2)) s
          (r.pOut (List.finRange ((sh σ).length - 2 + 2)) s pth) ⟨0, h0 σ⟩)))} := by
  subst hN
  have h := esl_pOp_mem (hP := hsh σ) (hn := length_eq_sub_add (h2 σ)) (θ := par σ p)
    ((length_eq_sub_add (h2 σ)).symm.trans_le (hL σ)) (stores_blocks (h0 σ) L) r hloc s pth e e'
  refine (Submodule.span_le.2 ?_ : runSpan (par σ p) 0 (sh σ) #F 0 _ ≤
    (outs Cq pass (fun _ => ∑ c, ρ c + #F) _).comap (mulRightLinearMap _ ℂ (encCol Cq ρ₁))) h
  rintro M ⟨s', hs', hM⟩
  exact outs_mono Cq (fun _ x => hm _ _ x (Nat.add_le_add_left hs' _)) le_rfl
    (hg σ p ρ s' (fun h => Nat.le_zero.1 (hs'.trans (hT h).le)) (by omega) ρ₁ hρ₁ _ M hM)

include hf hm hg in
/-- **The gadgets of the table are fault tolerant**, except those of the fragile shapes (Gottesman,
Definitions 10.10, 10.11). -/
theorem ofTable_gadFT (σ : A'.Sh) (hσ : fr σ = false) (p : A'.P σ) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).GadFTAt t σ p := by
  apply (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadFTAt_of_slices σ p
  intro R _ _ F r hloc s ρ hρ
  refine ⟨fun o => lab σ (rdN L
    (((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadC σ p).runMem
      (List.finRange ((sh σ).length - 2 + 2)) s o ⟨0, h0 σ⟩)), fun _ => rfl, fun e e' pth => ?_⟩
  exact exists_kronecker_of_outs Cq hf (r := ρ) (m := ∑ c, ρ c + #F)
    fun ρ₁ hρ₁ => ofTable_slices rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har hm hg σ p r
      hloc s ρ (fun h => absurd h (by rw [hσ]; exact Bool.false_ne_true)) hρ e e' pth ρ₁ hρ₁ _ rfl

include hf hm hg in
/-- **The gadgets are correct without faults** (Gottesman, Section 13.3). -/
theorem ofTable_gadFT0 (σ : A'.Sh) (p : A'.P σ) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).GadFT0 t σ p := by
  apply (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadFT0_of_isGaMB σ p
  intro R _ _ r hloc s
  refine ⟨fun o => lab σ (rdN L
    (((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).gadC σ p).runMem
      (List.finRange ((sh σ).length - 2 + 2)) s o ⟨0, h0 σ⟩)), fun _ => rfl, fun e e' pth => ?_⟩
  have h := fun (ρ : Fin (A'.ar σ) → ℕ) (hρ : ∑ c, ρ c + 0 ≤ t) =>
    exists_kronecker_of_outs Cq hf (r := ρ) (m := ∑ c, ρ c + 0)
      fun ρ₁ hρ₁ => ofTable_slices rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har hm hg σ p
        r hloc s ρ (fun _ => rfl) hρ e e' pth ρ₁ hρ₁ _ rfl
  refine ⟨Matrix.isSupportedOn_univ _, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨Y, hY, hG⟩ := h ρ hρ
    rw [Matrix.mul_assoc]
    exact (congrArg _ hG).trans ((one_kronecker_mul_of_eq hY _).trans hG.symm)
  · obtain ⟨Y, -, hG⟩ := h ρ hρ
    exact ⟨Y, hG⟩

include hf hm hg in
/-- **The gadget table given by lists of locations is fault tolerant** (Gottesman,
Definition 10.5), the gadgets of the fragile shapes being correct without faults, if the list `ecP`
satisfies the ECRP and the ECCP and the lists `sh σ` satisfy the GPP and the GCP. -/
theorem ofTable_isFTF [Inhabited Lb'] (heL : ecP.length ≤ L)
    (he : ∀ s ≤ t, ∀ (r' : ℕ → F2) (M : Matrix (V → F2) (V → F2) ℂ), MRun 0 0 ecP s 0 r' M → ∀ ρ,
      M * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
        ∀ r, r + s ≤ t → pass r ρ → M * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).IsFTF t fr :=
  ⟨ofTable_ecFT rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har hf hm heL he,
    ofTable_gadFT rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har hf hm hg,
    fun σ _ => ofTable_gadFT0 rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har hf hm hg σ⟩


/-! ### The magic states in the gadgets -/

/-- **The magic state is prepared at most once in a gadget**, and only in the gadgets of the
fragile shapes (Gottesman, Sections 13.3, 13.5). -/
theorem ofTable_fragLocal (he : ∀ a, .prepT a ∉ ecP) (hs : ∀ σ, fr σ = false → ∀ a, .prepT a ∉ sh σ)
    (h1 : ∀ σ {i j : ℕ} {a b : Fin (A'.ar σ) × V}, (sh σ)[i]? = some (.prepT a) →
      (sh σ)[j]? = some (.prepT b) → i = j) :
    (ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par lab h0 amax har).FragLocal fr isInj where
  ec i := isInj_getL hec _ i fun a h => he a (h ▸ getL_mem _ i)
  gad σ hσ i := isInj_getL (hsh σ) _ i fun a h => hs σ hσ a (h ▸ getL_mem _ i)
  one σ := by
    refine card_le_one.2 fun i hi j hj => Fin.ext ?_
    have key : ∀ i ∈ univ.filter (fun i => isInj ((ofTable rdL Cq rdW hrd L hec h2e hsh h2 hL par
        lab h0 amax har).gsh σ i) = true), ∃ a, (sh σ)[i.val]? = some (.prepT a) := fun i hi => by
      by_contra h
      push Not at h
      have h1 := isInj_getL (hsh σ) (length_eq_sub_add (h2 σ)) i fun a ha => h a (by
        rw [← ha]
        exact List.getElem?_eq_getElem _)
      exact absurd ((mem_filter.1 hi).2.symm.trans h1) (by simp)
    obtain ⟨a, ha⟩ := key i hi
    obtain ⟨b, hb⟩ := key j hj
    exact h1 σ ha hb

end Kit

end HilbertMB
