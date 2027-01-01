/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Cut
import FTQCLean.FT.Generic.Kit.Decoded
/-!
# A fault-tolerant kit compiles circuits into levels with fault-tolerant gadgets

The fault-tolerance properties of the gadgets of a kit alone give the properties of the gadgets
inside every realization of the compiled circuit, in the form `HilbertMB.SegLevel.IsFTF` asks. A
kit whose alphabet has a shape that cannot be made fault tolerant (the injection of a magic state,
Section 13.5) is fault tolerant *with fragile shapes*: the gadgets of the fragile shapes are only
required to be correct without faults, and their locations are the fragile locations of the
compiled level.

## Main definitions

* `Kit.GadFT0`: the gadget of a shape is correct without faults.
* `Kit.IsFTF`: the kit is fault tolerant with fragile shapes.

## Main statements

* `Kit.GadIdeal.chanIdeal`: a gadget alone acting as an ideal instrument acts as an ideal location
  where it is placed.
* `Kit.level_ec`, `Kit.level_gad`: the EC gadgets and the gadgets of the compiled circuit.
* `Kit.level_isFTF`: a kit with fragile shapes compiles a circuit into a level with fragile
  locations.
* `Kit.level_isFT`: **a fault-tolerant kit compiles every circuit into a level with
  fault-tolerant gadgets**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Sections 13.5, 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-- **A gadget alone that acts as an ideal instrument acts as an ideal location where it is
placed** (Gottesman, Definitions 10.10–10.15): let the coordinates of the blocks of a circuit be
cut, by `e`, into those of a gadget (logical register `L`, syndromes and environment `S'`) and
the rest, so that an operator `U ⊗ N` of the gadget, tensored with the identity on the rest, is
`lL U ⊗ lS N`, an operator on the blocks of the location `j` whose instrument is that of the
gadget. A family `G` whose operators are those of the gadget tensored with the identity, with the
same branches and visible outcomes, acts as an ideal location on the filters of the gadget
tensored with the identity. -/
theorem GadIdeal.chanIdeal {n : ℕ} {B M Out Lb Lk S L S' R' Ov I X I₁ X₁ : Type} [Fintype B]
    [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype S] [DecidableEq S] [Fintype L]
    [DecidableEq L] [Fintype S'] [DecidableEq S'] [Finite R'] [DecidableEq R']
    [Fintype I] [DecidableEq X] [Fintype I₁] [DecidableEq X₁]
    {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk} {j : Fin (n + 2)}
    {d : M} {g : C.O j → Matrix L L ℂ} {vis : C.O j → Ov} {fi fo : Matrix S' S' ℂ}
    {G' : I → Matrix (L × S') (L × S') ℂ} {gbr' : I → X} {lab' : X → Ov}
    (h : GadIdeal g vis fi fo G' gbr' lab') (hfi : fi.IsHermitian)
    (e : (B → Lb) × (B → S) ≃ (L × S') × R') {lL : Matrix L L ℂ → Matrix (B → Lb) (B → Lb) ℂ}
    {lS : Matrix S' S' ℂ → Matrix (B → S) (B → S) ℂ}
    (hk : ∀ U N, klift e (U ⊗ₖ N) = lL U ⊗ₖ lS N)
    (hloc : ∀ U N, IsBlockLocal (lL U ⊗ₖ lS N) (Λ.blk j))
    (hS : ∀ {J : Type} (s : Finset J) (N : J → Matrix S' S' ℂ), ∑ k ∈ s, (N k)ᴴ * N k = 1 →
      ∑ k ∈ s, (lS (N k))ᴴ * lS (N k) = 1)
    (hg : ∀ a, C.gate j d a = lL (g a)) {Fi Fo : Matrix (B → S) (B → S) ℂ}
    (hFi : (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi = klift e ((1 : Matrix L L ℂ) ⊗ₖ fi))
    (hFo : (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo = klift e ((1 : Matrix L L ℂ) ⊗ₖ fo))
    {G : I₁ → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I₁ → X₁}
    {lab : X₁ → C.O j} (f : I₁ ≃ I) (ψ : X₁ ≃ X) (hG : ∀ q, G q = klift e (G' (f q)))
    (hbr : ∀ q, gbr' (f q) = ψ (gbr q))
    (hlab : ∀ a x d₂, vis a = lab' (ψ x) → C.upd j d₂ a = C.upd j d₂ (lab x)) :
    ChanIdeal C Λ j d Fi Fo G gbr lab := by
  cases nonempty_fintype R'
  obtain ⟨hfilt, Ik, hIk, hIk', Kk, outc, kbr, ⟨Ak, hAk, hAs⟩, hKf, hKnone, hKvis, hKsum⟩ := h
  have hAk' : ∀ k, Kk k = g (outc k) ⊗ₖ Ak k := hAk
  have hP : ((1 : Matrix L L ℂ) ⊗ₖ fi).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hfi.eq]
  refine ⟨fun q => ?_, Ik, hIk, hIk', fun k => klift e (Kk k), outc,
    fun k => (kbr k).map ψ.symm, ⟨fun k => lS (Ak k), fun k => ?_, fun a => hS _ _ (hAs a)⟩,
    fun k => ?_, fun k => ?_, fun k hk0 => ?_, fun k x hk0 d₂ _ => ?_, fun x σ h1 h2 => ?_⟩
  · rw [hG, hFi, hFo, ← klift_mul, ← klift_mul, hfilt]
  · change klift e (Kk k) = C.gate j d (outc k) ⊗ₖ lS (Ak k)
    rw [hAk', hk, hg]
  · change IsBlockLocal (klift e (Kk k)) (Λ.blk j)
    rw [hAk', hk]
    exact hloc _ _
  · rw [hFi, hFo, ← klift_mul, ← klift_mul, hKf k]
  · rw [hFi, ← klift_mul, hKnone k (Option.map_eq_none_iff.1 hk0), klift_zero]
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk0
    exact hlab _ _ _ (by rw [hKvis k a ha, Equiv.apply_symm_apply])
  · have hL : (univ.filter fun k => (kbr k).map ψ.symm = some x) =
        univ.filter fun k => kbr k = some (ψ x) := by
      refine Finset.filter_congr fun k _ => ?_
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [ha, Equiv.apply_symm_apply]
      · exact fun h => ⟨ψ x, h, ψ.symm_apply_apply x⟩
    have hR : ∑ i with gbr i = x, G i * σ * (G i)ᴴ =
        ∑ i with gbr' i = ψ x, klift e (G' i) * σ * (klift e (G' i))ᴴ := by
      refine Finset.sum_equiv f (fun i => ?_) fun i _ => by rw [hG]
      simp only [mem_filter, mem_univ, true_and, hbr, ψ.apply_eq_iff_eq]
    rw [hFi] at h1
    simp only [hL]
    rw [hR, sum_klift_conj, sum_klift_conj,
      sum_conj_kron_one hP _ _ (hKsum (ψ x)) (klift_mul_eq h1) (h2.submatrix _)]

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)

variable [Inhabited Lb]

open scoped Classical in
/-- **The gadget of the shape `σ` for the parameter `p` is correct without faults**
(`Kit.GadFTAt` for realizations without faulty location): on the inputs passing the filters
`ρ c` of its blocks, `∑ c, ρ c ≤ t`, its Kraus operators act as the instrument of the shape
with outputs passing the `(∑ c, ρ c)`-filters. -/
def GadFT0 (t : ℕ) (σ : A'.Sh) (p : A'.P σ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R]
    (r : (K.gadC σ p).ViewRealization R (∅ : Finset (Fin (K.ng σ + 2)))),
    (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
    ∀ (s : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ), ∑ c, ρ c ≤ t →
      GadIdeal (A'.gate σ p) (A'.vis σ)
        (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
        (K.code.gFilt univ (fun _ => ∑ c, ρ c) ⊗ₖ (1 : Matrix R R ℂ))
        (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))
        (fun pth => r.pOut (List.finRange (K.ng σ + 2)) s pth)
        (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o))

/-- A fault-tolerant gadget is correct without faults. -/
theorem gadFT0_of_gadFTAt {t : ℕ} {σ : A'.Sh} {p : A'.P σ} (h : K.GadFTAt t σ p) :
    K.GadFT0 t σ p := fun r hr s ρ hρ => by
  simpa using h r hr s ρ (by simpa using hρ)

/-- **The kit is fault tolerant with the fragile shapes `fr`** (Gottesman, Definition 10.5
and Section 13.5): its EC gadget and the gadgets of the other shapes are fault tolerant, and
the gadgets of the fragile shapes are correct without faults. -/
structure IsFTF (t : ℕ) (fr : A'.Sh → Bool) : Prop where
  ec : K.ECFT t
  gad : ∀ σ, fr σ = false → ∀ p, K.GadFTAt t σ p
  gad0 : ∀ σ, fr σ = true → ∀ p, K.GadFT0 t σ p

/-- A fault-tolerant kit is fault tolerant with any fragile shapes. -/
theorem IsFT.isFTF {t : ℕ} (h : K.IsFT t) (fr : A'.Sh → Bool) : K.IsFTF t fr :=
  ⟨h.ec, fun σ _ p => h.gad σ p, fun σ _ p => K.gadFT0_of_gadFTAt (h.gad σ p)⟩

/-- A kit that is fault tolerant with no fragile shape is fault tolerant. -/
theorem IsFTF.isFT {t : ℕ} {fr : A'.Sh → Bool} (h : K.IsFTF t fr) (hfr : ∀ σ, fr σ = false) :
    K.IsFT t := ⟨h.ec, fun σ => h.gad σ (hfr σ)⟩

open scoped Classical in
/-- **The gadget of a shape acts as its instrument inside a realization with `s` faulty
locations** when the gadget is fault tolerant, or when it is correct without faults and
`s = 0`. -/
theorem gadIdeal_of_or {t s : ℕ} {σ : A'.Sh} {p : A'.P σ}
    (hK : K.GadFTAt t σ p ∨ s = 0 ∧ K.GadFT0 t σ p) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (K.ng σ + 2))} (r : (K.gadC σ p).ViewRealization R F) (hF : s = #F)
    (hr : ∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i))
    (sc : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ) (hρ : ∑ c, ρ c + #F ≤ t) :
    GadIdeal (A'.gate σ p) (A'.vis σ)
      (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
      (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ))
      (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) sc pth))
      (fun pth => r.pOut (List.finRange (K.ng σ + 2)) sc pth)
      (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) sc o)) := by
  rcases hK with h | ⟨h0, h⟩
  · exact h r hr sc ρ hρ
  · obtain rfl : F = ∅ := card_eq_zero.1 (hF.symm.trans h0)
    simpa using h r hr sc ρ (by simpa using hρ)

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

/-- The EC gadgets of the level compiled from a fault-tolerant kit satisfy the ECRP and ECCP
inside every realization. -/
theorem level_ec {t : ℕ} (hK : K.ECFT t) (e₀ : W → Eb) (k : Layout.ULink C.blk)
    (m : M × (B → Sc)) (p : r.toViewRealization.PIdx (ecList (K.ce C) k)) :
    (nFaults F' (ecList (K.ce C) k) ≤ t →
      ((1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
          ((K.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList (K.ce C) k)))) *
        dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList (K.ce C) k) ≤ t →
      ∃ X : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) *
          ((1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
            ((K.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ X := by
  obtain ⟨F, rs, φ, hF, hloc, hop⟩ := K.exists_alone_ec C r k m
  have hec := hK rs hloc e₀ (m.2 k.val.2) (φ p)
  rw [hF] at hec
  have hd : dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      (BlockCode.place1 k.val.2 ((K.code.envExt (W → Eb) e₀).D *
        rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (φ p) *
        (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm := by
    rw [hop, dconj_place_single K.code _ e₀ _ k.val.2 fun _ => rfl]
  rw [hd, show C.layout.lblk k = k.val.2 from rfl]
  refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
  · rw [one_kronecker_place1, place1_submatrix_mul, hec.ecrp hs]
  · obtain ⟨X, hX⟩ := hec.eccp r₀ hr₀
    refine ⟨BlockCode.place1 k.val.2 X, ?_⟩
    rw [one_kronecker_place1, place1_submatrix_mul, hX, one_kronecker_place1]

open scoped Classical in
/-- **The gadget of a location of the level compiled from a kit acts as an ideal location on
filtered inputs inside every realization**, when the gadget of its shape is fault tolerant, or
correct without faults and none of its locations is faulty. -/
theorem level_gad {t : ℕ} (j : Fin (n + 2)) (e₀ : W → Eb) (m : M × (B → Sc))
    (hK : K.GadFTAt t (C.prog.sh j) (C.prog.sel j m.1) ∨
      nFaults F' (gadList (K.ce C) j) = 0 ∧ K.GadFT0 t (C.prog.sh j) (C.prog.sel j m.1))
    (ρ : B → ℕ) (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  obtain ⟨F, rs, φ, ψ, hF, hloc, hop, hout, hfin⟩ := K.exists_alone_gad C r j m
  have hsum : ∑ b ∈ C.layout.blk j, ρ b = ∑ c, ρ (C.prog.pos j c) := Finset.sum_map _ _ _
  have h := K.gadIdeal_of_or hK rs hF.symm hloc (fun c => m.2 (C.prog.pos j c))
    (fun c => ρ (C.prog.pos j c)) (by rw [hF, ← hsum]; exact hρ)
  refine h.chanIdeal (C := C.cm) (Λ := C.layout) (d := m.1) ?_ (dE (C.prog.pos j))
    (lL := lift (C.prog.pos j))
    (lS := fun N => lift (C.prog.pos j) (N.submatrix (regS _ W Rb Eb) (regS _ W Rb Eb)))
    (dlift_kronecker _)
    (fun U N => isBlockLocal_kronecker (isSupportedOn_lift _ _) (isSupportedOn_lift _ _))
    (fun s N hN => by rw [sum_lift_conjTranspose_mul, hN, submatrix_one_equiv, lift_one])
    (fun _ => rfl) (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) ρ).symm ?_ φ ψ
    (fun q => by rw [hop q, dconj_place_gad]) hout fun a x d₂ ha => ?_
  · rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one,
      (K.code.gFilt_isHermitian _ _).eq]
  · rw [← hF, hsum]
    exact (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) _).symm
  · change C.prog.upd j d₂ (A'.vis _ a) = C.prog.upd j d₂ (A'.vis _ (K.dlab C j x))
    rw [ha, hfin]

variable [DecidableEq Out]

/-- **A kit fault tolerant with fragile shapes compiles every circuit into a level with
fragile locations** (Gottesman, Definitions 10.5, 10.6, Section 13.5): all the locations of
the gadget of a location of fragile shape are fragile. -/
theorem level_isFTF {t : ℕ} {fr : A'.Sh → Bool} (hK : K.IsFTF t fr) :
    (K.level C).IsFTF t fun j => if fr (C.prog.sh j) = true then univ else ∅ where
  ec r e₀ k := K.level_ec C r hK.ec e₀ k
  gad r e₀ j m ρ hfrag hρ := by
    refine K.level_gad C r j e₀ m ?_ ρ hρ
    by_cases hj : fr (C.prog.sh j) = true
    · refine Or.inr ⟨card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hl => ?_), hK.gad0 _ hj _⟩
      obtain ⟨a, ha⟩ := of_decide_eq_true (List.mem_filter.1 hl).2
      exact hfrag a (by rw [ite_eq_left hj]; exact mem_univ a) x hx ha
    · exact Or.inl (hK.gad _ (by simpa using hj) _)

/-- **A fault-tolerant kit compiles every circuit into a level with fault-tolerant gadgets**
(Gottesman, Definitions 10.5, 10.6): the gadget properties of Definitions 10.10–10.18 for the
gadgets alone give them inside every realization of the compiled circuit. -/
theorem level_isFT {t : ℕ} (hK : K.IsFT t) : (K.level C).IsFT t := by
  simpa [SegLevel.IsFT] using K.level_isFTF C (IsFT.isFTF K hK fun _ => false)

end Kit

end HilbertMB
