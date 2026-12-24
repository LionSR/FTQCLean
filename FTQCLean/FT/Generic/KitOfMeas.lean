/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitMeasDecode
import FTQCLean.FT.Generic.KitMeasShapes
import FTQCLean.FT.Generic.KitMeasSlices
import FTQCLean.FT.Generic.KitSteaneBridge
import FTQCLean.FT.Generic.KitUnivTower

/-!
# The gadget table of a kit with measurements (Definition 10.5, Section 15.3.1)

The threshold theorems of the library take a gadget table `Kit`: a code and, for the error
correction and for every shape of location, a program with a classical memory. The kits `MeasKit`
are given by lists of locations. This file reads a kit of the second form as a gadget table over
the qubit alphabet of the Steane kit, and its GPP, GCP, ECRP and ECCP as the fault tolerance of
the table. All threshold theorems for gadget tables then hold for it.

The scratch memory of a block holds the record of the outcomes of a gadget. The final readout of
a circuit is a readout of the qubits, so it shows only the part `rdL` of the logical basis state
that a readout of the block shows: all of it for a CSS code whose logical `Z` is a product of `Z`
operators, nothing for a general stabilizer code. The measurements of the alphabet are
fault-tolerant gadgets, their outcomes are in the classical memory.

## Main definitions

* `Kit.ofMeas`: the gadget table of a kit with measurements.

## Main statements

* `Kit.ofMeas_isFTF`: it is fault tolerant, the gadget of the magic state being correct without
  faults only (Gottesman, Sections 13.3, 13.5).
* `Kit.ofMeas_isFT`: without the magic state it is fault tolerant.
* `Kit.ofMeas_fragLocal`: the magic state is prepared at most once in a gadget.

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
theorem stores_blocks {u : Prop} (σ : SSh u) (N : ℕ) :
    Stores (fun m : Fin σ.ar → Fin N → F2 => rdN N (m ⟨0, ar_pos σ⟩)) (fun x _ => wrN N x) N :=
  ⟨(stores_block N).1, fun _ => (stores_block N).2 _⟩

/-- The error correction is a program over the alphabet. -/
theorem fits_ecP {t : ℕ} (K : MeasKit t) (u : Prop) : Fits u K.ecP := fun m hm =>
  ⟨K.ecP_ok m hm, fun a ha => absurd (ha ▸ hm) (K.ecP_prepT a)⟩

/-- The length of a list of at least two locations. -/
theorem length_eq_sub_add {α : Type} {P : List α} (h : 2 ≤ P.length) :
    P.length = P.length - 2 + 2 := (Nat.sub_add_cancel h).symm

end KitMeas

namespace Kit

open KitMeas

variable {t : ℕ} (K : MeasKit t) (u : Prop) {Rd : Type} (rdL : F2 → Rd)
  (rdW : (K.A → Rd) → Rd) (hrd : ∀ l s σ, K.code.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = rdL l)
  (h2 : ∀ {B Bc : Type} (k : MLoc B Bc), k.Ok → (∀ b, k ≠ .idle b) → 2 ≤ (K.prog k).length)
  (h2e : 2 ≤ K.ecP.length)

/-- **The program of the gadget of a shape** for a parameter. -/
noncomputable def ofMeasProg (σ : SSh u) (p : σ.P) :
    Prog (alph u rdL) (Fin σ.ar × K.A) (Fin σ.ar → Fin (2 * K.L) → F2) ((shP K σ).length - 2) :=
  mprog rdL (shP_fits K σ) (length_eq_sub_add (two_le_length_shP K h2 σ))
    (fun m => rdN (2 * K.L) (m ⟨0, ar_pos σ⟩)) (fun x _ => wrN (2 * K.L) x) (par σ p)

/-- **The gadget table of a kit with measurements** (Gottesman, Definition 10.5), over the qubit
alphabet with the readable part `rdL` of a basis state: `rdW` reads that part of the logical basis
state off a readout of the block. The gadget of a shape is the program of the kit for one or two
logical locations; the scratch memory of a block holds the record of its outcomes. -/
noncomputable def ofMeas : Kit (alph u rdL) K.A (Fin (2 * K.L) → F2) K.Rq where
  code := K.code
  rdW := rdW
  rdW_dec := hrd
  s0 := 0
  ne := K.ecP.length - 2
  ec := mprog rdL (fits_ecP K u) (length_eq_sub_add h2e) (rdN (2 * K.L)) (wrN (2 * K.L)) 0
  ec_self s s' o i := mprog_sel_congr (fits_ecP K u) (length_eq_sub_add h2e) s s' o i
  ng σ := (shP K σ).length - 2
  gsh σ i := shOf (opOf i (getL (shP K σ) (length_eq_sub_add (two_le_length_shP K h2 σ)) i))
    (injOK_getL (shP_fits K σ) _ i)
  gpos σ i := posOf (opOf i (getL (shP K σ) (length_eq_sub_add (two_le_length_shP K h2 σ)) i))
    (injOK_getL (shP_fits K σ) _ i) (cxNe_getL (shP_fits K σ) _ i)
  gsel σ i p := (ofMeasProg K u rdL h2 σ p).sel i
  gupd σ i p := (ofMeasProg K u rdL h2 σ p).upd i
  fin σ m := SSh.vis σ (lab K σ (rdN (2 * K.L) (m ⟨0, ar_pos σ⟩)))
  gad_self σ _ s s' o i :=
    mprog_sel_congr (shP_fits K σ) (length_eq_sub_add (two_le_length_shP K h2 σ)) s s' o i
  fin_indep σ p₀ _ s s' o := congrArg (fun m : Fin σ.ar → Fin (2 * K.L) → F2 =>
    SSh.vis σ (lab K σ (rdN (2 * K.L) (m ⟨0, ar_pos σ⟩))))
      (mprog_runTo_congr (rdL := rdL) (Mm := Fin σ.ar → Fin (2 * K.L) → F2)
        (rd := fun m => rdN (2 * K.L) (m ⟨0, ar_pos σ⟩))
        (wr := fun x _ => wrN (2 * K.L) x) (θ := par σ p₀) (shP_fits K σ)
        (length_eq_sub_add (two_le_length_shP K h2 σ)) s s' o _ le_rfl (Nat.succ_ne_zero _))
  glen := 2 * K.L
  ng_le σ := (length_eq_sub_add (two_le_length_shP K h2 σ)).symm.trans_le (length_shP_le K σ)
  amax := 2
  ar_le := ar_le_two

/-! ### Fault tolerance -/

/-- **The error correction of the table is fault tolerant** (Gottesman, Definitions 10.17,
10.18). -/
theorem ofMeas_ecFT : (ofMeas K u rdL rdW hrd h2 h2e).ECFT t := by
  intro R _ _ F r hloc e₀ s p
  refine K.code.isECb_envExt e₀ fun e e' => ?_
  have h := esl_pOp_mem (hP := fits_ecP K u) (hn := length_eq_sub_add h2e) (θ := 0)
    ((length_eq_sub_add h2e).symm.trans_le (K.ecP_length.trans (by omega)))
    (stores_block (2 * K.L)) r hloc s p e e'
  generalize rdN (2 * K.L) _ = r' at h
  have hle : ∀ (𝓛 : Set (Matrix F2 F2 ℂ)) (ρ : K.Rq), (∀ s' ≤ #F, ∀ M,
      MRun 0 0 K.ecP s' 0 r' M → M * enc1 K.code ρ ∈ outs1 K.code K.pass s' 𝓛) →
      esl e e' (r.pOp (List.finRange (K.ecP.length - 2 + 2)) s p) * enc1 K.code ρ ∈
        outs1 K.code K.pass #F 𝓛 := by
    intro 𝓛 ρ h'
    refine (Submodule.span_le.2 ?_ : runSpan 0 0 K.ecP #F 0 r' ≤
      (outs1 K.code K.pass #F 𝓛).comap (mulRightLinearMap _ ℂ (enc1 K.code ρ))) h
    rintro M ⟨s', hs', hM⟩
    refine (Submodule.span_mono ?_ : outs1 K.code K.pass s' 𝓛 ≤ outs1 K.code K.pass #F 𝓛)
      (h' s' hs' M hM)
    rintro _ ⟨ρ', hρ', L, hL, rfl⟩
    exact ⟨ρ', K.pass_mono _ _ _ hs' hρ', L, hL, rfl⟩
  refine isECb_of_outs1 K.code K.filt_eq (fun hs ρ => ?_) fun m ρ hm hρ => ?_
  · exact hle _ ρ fun s' hs' M hM => (K.ec_sim 0 s' (hs'.trans hs) r' M hM ρ).1
  · exact hle _ ρ fun s' hs' M hM =>
      (K.ec_sim 0 s' (by omega) r' M hM ρ).2 m (by omega) hρ

/-- **The slices of the Kraus operators of a gadget satisfy the GPP and the GCP** (Gottesman,
Definitions 10.10, 10.11) for the operator of the outcome of the gadget. -/
theorem ofMeas_slices (σ : SSh u) (p : σ.P) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((shP K σ).length - 2 + 2))}
    (r : ((ofMeas K u rdL rdW hrd h2 h2e).gadC σ p).ViewRealization R F)
    (hloc : ∀ i m k, RegLocal (r.op i (((ofMeas K u rdL rdW hrd h2 h2e).gadC σ p).gate i m) k)
      (((ofMeas K u rdL rdW hrd h2 h2e).gadAt σ p).blk i))
    (s : Fin σ.ar → Fin (2 * K.L) → F2) (ρ : Fin σ.ar → ℕ) (hT : isInj σ = true → #F = 0)
    (hρ : ∑ c, ρ c + #F ≤ t) (e e' : R)
    (pth : r.PIdx (List.finRange ((shP K σ).length - 2 + 2))) (ρ₁ : Fin σ.ar → K.Rq)
    (hρ₁ : ∀ b, K.pass (ρ b) (ρ₁ b)) (N : Matrix (Fin σ.ar × K.A → F2) (Fin σ.ar × K.A → F2) ℂ)
    (hN : N = esl e e' (r.pOp (List.finRange ((shP K σ).length - 2 + 2)) s pth)) :
    N * encCol K.code ρ₁ ∈
      outs K.code K.pass (fun _ => ∑ c, ρ c + #F) {SSh.gate σ p (lab K σ (rdN (2 * K.L)
        (((ofMeas K u rdL rdW hrd h2 h2e).gadC σ p).runMem
          (List.finRange ((shP K σ).length - 2 + 2)) s
          (r.pOut (List.finRange ((shP K σ).length - 2 + 2)) s pth) ⟨0, ar_pos σ⟩)))} := by
  subst hN
  have h := esl_pOp_mem (hP := shP_fits K σ)
    (hn := length_eq_sub_add (two_le_length_shP K h2 σ)) (θ := par σ p)
    ((length_eq_sub_add (two_le_length_shP K h2 σ)).symm.trans_le (length_shP_le K σ))
    (stores_blocks σ (2 * K.L)) r hloc s pth e e'
  refine (Submodule.span_le.2 ?_ : runSpan (par σ p) 0 (shP K σ) #F 0 _ ≤
    (outs K.code K.pass (fun _ => ∑ c, ρ c + #F) _).comap
      (mulRightLinearMap _ ℂ (encCol K.code ρ₁))) h
  rintro M ⟨s', hs', hM⟩
  exact outs_mono K.code (fun _ x => K.pass_mono _ _ x (Nat.add_le_add_left hs' _)) le_rfl
    (shP_sim K σ p ρ s' (fun h => Nat.le_zero.1 (hs'.trans (hT h).le)) (by omega) ρ₁ hρ₁ _ M hM)

/-- **The gadgets of the table are fault tolerant**, except that of the magic state (Gottesman,
Definitions 10.10, 10.11). -/
theorem ofMeas_gadFT (σ : SSh u) (hσ : isInj σ = false) (p : σ.P) :
    (ofMeas K u rdL rdW hrd h2 h2e).GadFTAt t σ p := by
  apply (ofMeas K u rdL rdW hrd h2 h2e).gadFTAt_of_slices σ p
  intro R _ _ F r hloc s ρ hρ
  refine ⟨fun o => lab K σ (rdN (2 * K.L) (((ofMeas K u rdL rdW hrd h2 h2e).gadC σ p).runMem
    (List.finRange ((shP K σ).length - 2 + 2)) s o ⟨0, ar_pos σ⟩)), fun _ => rfl,
    fun e e' pth => ?_⟩
  exact exists_kronecker_of_outs K.code K.filt_eq (r := ρ) (m := ∑ c, ρ c + #F)
    fun ρ₁ hρ₁ => ofMeas_slices K u rdL rdW hrd h2 h2e σ p r hloc s ρ
      (fun h => absurd h (by rw [hσ]; exact Bool.false_ne_true)) hρ e e' pth ρ₁ hρ₁ _ rfl

/-- **The gadget of the magic state is correct without faults** (Gottesman, Section 13.3). -/
theorem ofMeas_gadFT0 (σ : SSh u) (p : σ.P) :
    (ofMeas K u rdL rdW hrd h2 h2e).GadFT0 t σ p := by
  apply (ofMeas K u rdL rdW hrd h2 h2e).gadFT0_of_isGaMB σ p
  intro R _ _ r hloc s
  refine ⟨fun o => lab K σ (rdN (2 * K.L) (((ofMeas K u rdL rdW hrd h2 h2e).gadC σ p).runMem
    (List.finRange ((shP K σ).length - 2 + 2)) s o ⟨0, ar_pos σ⟩)), fun _ => rfl,
    fun e e' pth => ?_⟩
  have h := fun (ρ : Fin σ.ar → ℕ) (hρ : ∑ c, ρ c + 0 ≤ t) =>
    exists_kronecker_of_outs K.code K.filt_eq (r := ρ) (m := ∑ c, ρ c + 0)
      fun ρ₁ hρ₁ => ofMeas_slices K u rdL rdW hrd h2 h2e σ p r hloc s ρ (fun _ => rfl) hρ e e'
        pth ρ₁ hρ₁ _ rfl
  refine ⟨Matrix.isSupportedOn_univ _, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨Y, hY, hG⟩ := h ρ hρ
    rw [Matrix.mul_assoc]
    exact (congrArg _ hG).trans ((one_kronecker_mul_of_eq hY _).trans hG.symm)
  · obtain ⟨Y, -, hG⟩ := h ρ hρ
    exact ⟨Y, hG⟩

/-- **The gadget table of a kit with measurements is fault tolerant** (Gottesman,
Definition 10.5), the gadget of the magic state being correct without faults. -/
theorem ofMeas_isFTF : (ofMeas K u rdL rdW hrd h2 h2e).IsFTF t isInj :=
  ⟨ofMeas_ecFT K u rdL rdW hrd h2 h2e, ofMeas_gadFT K u rdL rdW hrd h2 h2e,
    fun σ _ => ofMeas_gadFT0 K u rdL rdW hrd h2 h2e σ⟩

/-- **Without the magic state the gadget table is fault tolerant** (Gottesman,
Definition 10.5). -/
theorem ofMeas_isFT (hu : ¬u) : (ofMeas K u rdL rdW hrd h2 h2e).IsFT t :=
  ⟨ofMeas_ecFT K u rdL rdW hrd h2 h2e, fun σ => ofMeas_gadFT K u rdL rdW hrd h2 h2e σ (by
    cases σ with
    | inj h => exact absurd h hu
    | _ => rfl)⟩

/-! ### The magic states in the gadgets -/

/-- A location other than the preparation of a magic state is not an injection. -/
theorem isInj_getL {V Bc : Type} {P : List (MLoc V Bc)} {n : ℕ} (hP : Fits u P)
    (hn : P.length = n + 2) (i : Fin (n + 2)) (h : ∀ a, getL P hn i ≠ .prepT a) :
    isInj (shOf (opOf i (getL P hn i)) (injOK_getL hP hn i)) = false :=
  isInj_shOf _ _ fun q hq => by
    cases hk : getL P hn i with
    | prepT a => exact h a hk
    | _ =>
      rw [hk] at hq
      cases hq

/-- **The magic state is prepared at most once in a gadget**, and only in its own gadget
(Gottesman, Sections 13.3, 13.5). -/
theorem ofMeas_fragLocal : (ofMeas K u rdL rdW hrd h2 h2e).FragLocal isInj where
  ec i := isInj_getL u (fits_ecP K u) _ i fun a h => K.ecP_prepT a (h ▸ getL_mem _ i)
  gad σ hσ i := isInj_getL u (shP_fits K σ) _ i fun a h =>
    prepT_notMem_shP K σ hσ a (h ▸ getL_mem _ i)
  one σ := by
    refine card_le_one.2 fun i hi j hj => Fin.ext ?_
    have key : ∀ i ∈ univ.filter (fun i => isInj ((ofMeas K u rdL rdW hrd h2 h2e).gsh σ i) = true),
        ∃ a, (shP K σ)[i.val]? = some (.prepT a) := fun i hi => by
      by_contra h
      push Not at h
      have h1 := isInj_getL u (shP_fits K σ)
        (length_eq_sub_add (two_le_length_shP K h2 σ)) i fun a ha => h a (by
          rw [← ha]
          exact List.getElem?_eq_getElem _)
      exact absurd ((mem_filter.1 hi).2.symm.trans h1) (by simp)
    obtain ⟨a, ha⟩ := key i hi
    obtain ⟨b, hb⟩ := key j hj
    exact shP_unique K σ ha hb

end Kit

end HilbertMB
