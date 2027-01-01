/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.OneLevel
import FTQCLean.FT.Hamiltonian.Coherent.General157Family

/-!
# Lemma 15.7 for a general protocol: the decoder of one level

Gottesman, Section 15.8.3, Lemma 15.7. For a circuit `C` over the alphabet of a kit of gadgets, the
decoder of one level acts on the amplitude vectors of the compiled circuit, which are functions of
the record of the outcomes and of the configuration of the register: it applies the \*-decoder to
every block, writes the decoded record beside the record, and keeps the record and the syndromes
as junk. It is an isometry, it respects the readouts, and it maps the fault runs of the compiled
circuit on `F'` to fault runs of `C` on the set of bad locations of `F'`.

## Main definitions

* `Kit.decR`: the decoded record.
* `Kit.runDec`: the decoder.

## Main statements

* `Kit.runDec_mem_slices`: the decoder maps the fault runs on one fault path to fault runs of `C` on
  its bad locations, also for fragile gadgets that have no fault at a good location.
* `Kit.isSpanDecoder_runDec`: **Lemma 15.7 for one level of any fault-tolerant protocol**, for all
  fault paths with one decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63); Definitions 10.5, 10.6; Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- **The decoded record**: for every location of `C` an outcome with the decoded visible part. -/
noncomputable def decR (o' : (K.compile C).Rec) : C.Rec := fun j =>
  A'.rep _ (dvisC ((K.compile C).visR o') j)

variable {K C}

theorem visR_decR (o' : (K.compile C).Rec) :
    C.visR (K.decR C o') = dvisC ((K.compile C).visR o') :=
  funext fun _ => A'.vis_rep _ _

variable (K C)

/-- **The decoder of one level**: the \*-decoder of all blocks at every record, with the decoded
record written beside it; the junk is the record and the syndromes. -/
noncomputable def runDec : ((K.compile C).Rec × (B × W → Lb) → ℂ) →ₗ[ℂ]
    ((C.Rec × (B → Lb')) × ((K.compile C).Rec × (B → Rb)) → ℂ) where
  toFun ξ q := if q.1.1 = K.decR C q.2.1 then
    (gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ (q.2.1, σ)) (q.1.2, q.2.2) else 0
  map_add' ξ ξ' := by
    funext q
    change (if q.1.1 = K.decR C q.2.1 then _ else (0 : ℂ)) =
      (if q.1.1 = K.decR C q.2.1 then _ else (0 : ℂ)) + if q.1.1 = K.decR C q.2.1 then _ else 0
    split_ifs
    · exact congrFun (mulVec_add _ (fun σ => ξ (q.2.1, σ)) fun σ => ξ' (q.2.1, σ)) _
    · rw [add_zero]
  map_smul' c ξ := by
    funext q
    change (if q.1.1 = K.decR C q.2.1 then _ else (0 : ℂ)) =
      c * if q.1.1 = K.decR C q.2.1 then _ else 0
    split_ifs
    · exact congrFun (mulVec_smul _ c fun σ => ξ (q.2.1, σ)) _
    · rw [mul_zero]

variable {K C}

theorem runDec_apply (ξ : (K.compile C).Rec × (B × W → Lb) → ℂ) (o : C.Rec) (l : B → Lb')
    (o' : (K.compile C).Rec) (s : B → Rb) : K.runDec C ξ ((o, l), (o', s)) =
      if o = K.decR C o' then
        (gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ (o', σ)) (l, s) else 0 := rfl

/-- **The decoder preserves the inner product.** -/
theorem sum_star_runDec (ξ ξ' : (K.compile C).Rec × (B × W → Lb) → ℂ) :
    ∑ q, star (K.runDec C ξ q) * K.runDec C ξ' q = ∑ p, star (ξ p) * ξ' p := by
  have key : ∀ o' : (K.compile C).Rec,
      ∑ x : (B → Lb') × (B → Rb),
        star ((gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ (o', σ)) x) *
          (gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ' (o', σ)) x =
        ∑ σ, star (ξ (o', σ)) * ξ' (o', σ) := by
    intro o'
    change star (gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ (o', σ)) ⬝ᵥ
      (gd K.code (Equiv.refl (B × W)) *ᵥ fun σ => ξ' (o', σ)) =
        star (fun σ => ξ (o', σ)) ⬝ᵥ fun σ => ξ' (o', σ)
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, gd_isometry, vecMul_one]
  have h1 : ∀ o : C.Rec, (∑ l : B → Lb', ∑ o' : (K.compile C).Rec, ∑ s : B → Rb,
      star (K.runDec C ξ ((o, l), (o', s))) * K.runDec C ξ' ((o, l), (o', s))) =
      ∑ o' : (K.compile C).Rec, ∑ l : B → Lb', ∑ s : B → Rb,
        star (K.runDec C ξ ((o, l), (o', s))) * K.runDec C ξ' ((o, l), (o', s)) :=
    fun o => sum_comm
  simp only [Fintype.sum_prod_type]
  rw [sum_congr rfl fun o _ => h1 o, sum_comm]
  refine sum_congr rfl fun o' _ => ?_
  rw [sum_eq_single (K.decR C o') (fun o _ ho => ?_) fun h => absurd (mem_univ _) h, ← key o',
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun l _ => sum_congr rfl fun s _ => ?_
    rw [runDec_apply, runDec_apply, ite_eq_left rfl, ite_eq_left rfl]
  · refine sum_eq_zero fun l _ => sum_eq_zero fun s _ => ?_
    rw [runDec_apply, ite_eq_right ho, star_zero, zero_mul]

variable [DecidableEq Out] [Inhabited Lb] {t : ℕ}

omit [DecidableEq Out] [Inhabited Lb] in
/-- **The decoder is an isometry that respects the readouts.** -/
theorem isRecDecoder_runDec : IsRecDecoder (K.compile C).readR C.readR (K.runDec C) := by
  refine ⟨sum_star_runDec, ?_⟩
  rintro ⟨o₁, σ⟩ ⟨⟨o, l⟩, ⟨o', s⟩⟩ h
  rw [runDec_apply] at h
  have ho : o = K.decR C o' := by
    by_contra hne
    exact h (ite_eq_right hne)
  rw [ite_eq_left ho] at h
  have ho' : o' = o₁ := by
    by_contra hne
    refine h ?_
    have h0 : (fun σ' => (Pi.single (o₁, σ) 1 : (K.compile C).Rec × (B × W → Lb) → ℂ) (o', σ')) =
        0 := funext fun σ' => Pi.single_eq_of_ne (fun e => hne (congrArg Prod.fst e)) _
    rw [h0, mulVec_zero]
    rfl
  subst ho'
  have h0 : (fun σ' => (Pi.single (o', σ) 1 : (K.compile C).Rec × (B × W → Lb) → ℂ) (o', σ')) =
      Pi.single σ 1 := by
    funext σ'
    by_cases hσ : σ' = σ
    · rw [hσ, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne fun e => hσ (congrArg Prod.snd e)]
  rw [h0, mulVec_single_one] at h
  have hm := memL_compile_fst (K := K) (C := C) ((K.compile C).visR o')
  have hr := K.read_eq_of_gd_ne_zero C
    (C.prog.data.memL (dvisC ((K.compile C).visR o')) (List.finRange (n + 2)) C.m0) h
  change C.read (C.prog.data.memL (C.visR o) (List.finRange (n + 2)) C.m0) (A'.rdL ∘ l) =
    C.read ((K.compile C).prog.data.memL ((K.compile C).visR o')
      (List.finRange (K.nc C + 2)) (K.compile C).m0).1 fun b => K.rdW fun w => A.rdL (σ (b, w))
  rw [hm, hr, ho, visR_decR]

/-- **Lemma 15.7 for one level and one fault path** (Gottesman, Section 15.8.3): the decoder
`runDec` maps the fault runs of the compiled circuit on `F'` to fault runs of `C` on the set of the
bad locations of `F'` (Procedure 14.1). The EC gadget is fault tolerant for a code correcting `t`
errors, and the gadget of every good location is fault tolerant, or it is correct without faults
and has none. -/
theorem runDec_mem_slices (hec : K.ECFT t) {F' : Finset (Fin (K.nc C + 2))}
    (hK : ∀ j p, j ∉ Bd K C t F' → K.GadFTAt t (C.prog.sh j) p ∨
      #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p)
    {ξ : (K.compile C).Rec × (B × W → Lb) → ℂ} (hξ : ξ ∈ (K.compile C).runSpan F') :
    K.runDec C ξ ∈ slices ((K.compile C).Rec × (B → Rb)) (C.runSpan (Bd K C t F')) := by
  rintro ⟨o', s⟩ o
  by_cases ho : o = K.decR C o'
  · have h := slice_mem_runV (covers_bd K C t F') hec hK (hξ o') s
    rw [← visR_decR, ← ho] at h
    exact (congrArg (· ∈ _) (funext fun l => ite_eq_left ho)).mpr h
  · exact (congrArg (· ∈ _) (funext fun l => ite_eq_right ho)).mpr (Submodule.zero_mem _)

/-- **Lemma 15.7 for one level of any fault-tolerant protocol** (Gottesman, Section 15.8.3): for a
kit of gadgets that is fault tolerant for a code correcting `t` errors (Definition 10.5), the
decoder `runDec` is an isometry that respects the readouts and maps the fault runs of the compiled
circuit on the fault path `F'` to fault runs of `C` on the set of the bad locations of `F'`
(Procedure 14.1), for all fault paths at once. -/
theorem isSpanDecoder_runDec (hK : K.IsFT t) :
    IsSpanDecoder (K.compile C).runSpan C.runSpan (fun F' => (K.level C).bad t F')
      (K.compile C).readR C.readR ((K.compile C).Rec × (B → Rb)) (K.runDec C) where
  isRec := isRecDecoder_runDec
  mem _ _ hξ := runDec_mem_slices hK.ec (fun _ p _ => Or.inl (hK.gad _ p)) hξ

end Kit

end HilbertMB
