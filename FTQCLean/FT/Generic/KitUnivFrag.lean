/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitEmbed
import FTQCLean.FT.ExRec.HilbertMemoryFragileLevel
import FTQCLean.FT.Generic.CompileProtocol

/-!
# Kits with fragile shapes: the level of a universal gate set by injection

A kit whose alphabet has a shape that cannot be made fault tolerant (the injection of a magic
state) is fault tolerant *with fragile shapes*: the gadgets of the fragile shapes are only
required to be correct without faults. The circuit compiled from such a kit is a level with
fragile gadget locations (`SegLevel.IsFTF`), and one level maps the rates of the ordinary and
of the fragile locations by `fragStep` (Gottesman, Section 13.5, Theorem 14.6 with two kinds of
locations).

## Main definitions

* `Kit.GadFT0`: the gadget of a shape is correct without faults.
* `Kit.IsFTF`: the kit is fault tolerant with fragile shapes.

## Main statements

* `Kit.level_isFTF`: the circuit compiled from such a kit is a level with fragile locations.
* `Kit.profileReduces_of_cmLevelF`: the locations of the compiled circuit map the two rates by
  `fragStep`, for every pair of noisy circuits related by a level with fragile locations.
* `Kit.profileReducesF`: one level maps the two rates by `fragStep`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 13.3, 13.5, Theorem 14.6, Section 14.7.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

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

open scoped Classical in
/-- **The gadget of a location of the level compiled from a kit acts as an ideal location on
filtered inputs inside every realization**, when the gadget of its shape is fault tolerant, or
correct without faults and none of its locations is faulty. -/
private theorem level_gad_of {t : ℕ} (j : Fin (n + 2)) (e₀ : W → Eb) (m : M × (B → Sc))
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
  have hρ' : ∑ c, ρ (C.prog.pos j c) + #F ≤ t := by
    rw [hF, ← hsum]
    exact hρ
  have hG0 := K.gadIdeal_of_or hK rs hF.symm hloc (fun c => m.2 (C.prog.pos j c))
    (fun c => ρ (C.prog.pos j c)) hρ'
  obtain ⟨hfilt, Ik, hIk, hIk', Kk, outc, kbr, ⟨Ak, hAk, hAs⟩, hKf, hKnone, hKvis, hKsum⟩ := hG0
  have hG : ∀ q, dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (gadList (K.ce C) j) m q) =
      dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
        (fun c => m.2 (C.prog.pos j c)) (φ q))) := fun q => by
    rw [hop q, dconj_place_gad]
  have hFi : (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
          (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))) :=
    (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) ρ).symm
  have hFo : (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        (fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j)) =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun _ => ∑ c, ρ (C.prog.pos j c) + #F) ⊗ₖ
          (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))) := by
    rw [← hF, hsum]
    exact (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) _).symm
  have hP : ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
      (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
        (1 : Matrix (Fin (A'.ar (C.prog.sh j)) × W → Eb) _ ℂ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, (K.code.gFilt_isHermitian _ _).eq]
  refine ⟨fun q => ?_, Ik, hIk, hIk', fun k => dlift (C.prog.pos j) (Kk k), outc,
    fun k => (kbr k).map ψ.symm, ⟨fun k => lift (C.prog.pos j)
      ((Ak k).submatrix (regS _ W Rb Eb) (regS _ W Rb Eb)), fun k => ?_, fun o => ?_⟩,
    fun k => ?_, fun k => ?_, fun k hk => ?_, fun k x' hk d₂ _ => ?_, fun x' σ' h1 h2 => ?_⟩
  · dsimp only
    rw [hG, hFi, hFo, ← klift_mul, ← klift_mul, hfilt]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    rfl
  · dsimp only
    rw [sum_lift_conjTranspose_mul]
    erw [hAs o]
    rw [submatrix_one_equiv, lift_one]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    exact isBlockLocal_kronecker (isSupportedOn_lift _ _) (isSupportedOn_lift _ _)
  · rw [hFi, hFo, ← klift_mul, ← klift_mul, hKf k]
  · rw [hFi, ← klift_mul, hKnone k (Option.map_eq_none_iff.1 hk), klift_zero]
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hv : A'.vis (C.prog.sh j) (outc k) = A'.vis (C.prog.sh j) (K.dlab C j (ψ.symm a)) := by
      rw [hKvis k a ha, ← hfin, Equiv.apply_symm_apply]
    change C.prog.upd j d₂ (A'.vis _ (outc k)) =
      C.prog.upd j d₂ (A'.vis _ (K.dlab C j (ψ.symm a)))
    rw [hv]
  · have hL : (univ.filter fun k => (kbr k).map ψ.symm = some x') =
        univ.filter fun k => kbr k = some (ψ x') := by
      refine Finset.filter_congr fun k _ => ?_
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [ha, Equiv.apply_symm_apply]
      · exact fun h => ⟨ψ x', h, ψ.symm_apply_apply x'⟩
    have hR : ∑ i ∈ univ.filter fun i => r.toViewRealization.pOut (gadList (K.ce C) j) m i = x',
        dconj K.code (Equiv.refl (B × W)) e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m i) *
          σ' * (dconj K.code (Equiv.refl (B × W)) e₀
            (r.toViewRealization.pOp (gadList (K.ce C) j) m i))ᴴ =
        ∑ i ∈ univ.filter fun i =>
            rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) i =
              ψ x',
          dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)) * σ' *
          (dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)))ᴴ := by
      refine Finset.sum_equiv φ (fun i => ?_) fun i _ => by rw [hG]
      simp only [mem_filter, mem_univ, true_and, hout, ψ.apply_eq_iff_eq]
    rw [hFi] at h1
    simp only [hL]
    rw [hR, sum_klift_conj, sum_klift_conj,
      sum_conj_kron_one hP _ _ (hKsum (ψ x')) (klift_mul_eq h1) (h2.submatrix _)]

open scoped Classical in
/-- The gadget of a location of the level compiled from a kit acts as an ideal location on
filtered inputs inside every realization, when the gadgets of its shape are fault tolerant. -/
theorem level_gad_at {t : ℕ} (j : Fin (n + 2)) (hK : ∀ p, K.GadFTAt t (C.prog.sh j) p)
    (e₀ : W → Eb) (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) :=
  K.level_gad_of C r j e₀ m (Or.inl (hK _)) ρ hρ

open scoped Classical in
/-- The gadget of a location of a fragile shape acts as an ideal location on filtered inputs
inside every realization none of whose faulty locations is in the gadget. -/
theorem level_gad0 {t : ℕ} (j : Fin (n + 2)) (hK : ∀ p, K.GadFT0 t (C.prog.sh j) p)
    (hF : ∀ a : Fin K.glen, ∀ x ∈ F',
      K.ce C x ≠ DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a)
    (e₀ : W → Eb) (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  refine K.level_gad_of C r j e₀ m (Or.inr ⟨card_eq_zero.2 ?_, hK _⟩) ρ hρ
  refine filter_eq_empty_iff.2 fun x hx hl => ?_
  obtain ⟨a, ha⟩ := of_decide_eq_true (List.mem_filter.1 hl).2
  exact hF a x hx ha

variable [DecidableEq Out]

/-- **A kit fault tolerant with fragile shapes compiles every circuit into a level with
fragile locations** (Gottesman, Definitions 10.5, 10.6, Section 13.5): all the locations of
the gadget of a location of fragile shape are fragile. -/
theorem level_isFTF {t : ℕ} {fr : A'.Sh → Bool} (hK : K.IsFTF t fr) :
    (K.level C).IsFTF t fun j => if fr (C.prog.sh j) = true then univ else ∅ where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ hfrag hρ := by
    by_cases hj : fr (C.prog.sh j) = true
    · refine K.level_gad0 C r j (hK.gad0 _ hj) (fun a x hx => hfrag a ?_ x hx) e₀ m ρ hρ
      rw [ite_eq_left hj]
      exact mem_univ a
    · exact K.level_gad_at C r j (hK.gad _ (by simpa using hj)) e₀ m ρ hρ

omit [Inhabited Lb] [DecidableEq Out] in
/-- **The locations of a kit with fragile shapes map the two rates by `fragStep`** (Gottesman,
Theorem 14.6 with two kinds of locations, Section 14.7.6): let `H` be a level with fragile
locations between any two noisy circuits, whose locations are those of the circuit compiled from
the kit. If every exRec has at most `m` of them, the EC gadget and the gadgets of the ordinary
shapes are made of ordinary shapes, the gadget of a fragile shape has at most one location of
fragile shape, and all the locations of the gadgets of the fragile shapes are fragile, noise of
rates `r false` on the ordinary and `r true` on the fragile locations of the compiled circuit is
simulated by noise of rates `fragStep C glen t r` on the circuit, `C` the number of sets of `t + 1`
locations among `m`. -/
theorem profileReduces_of_cmLevelF [Fintype Out] {t m : ℕ} {fr' : A'.Sh → Bool}
    {fr : A.Sh → Bool} {𝒩' : NoisyCircuit.{0, 0, 1} (Fin (K.nc C + 2)) Out}
    {𝒩 : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk]
    {Wr : DagExRec.Wiring (Fin (n + 2)) Lk}
    (H : CMLevelF 𝒩' 𝒩 Wr t (Fin (K.ne + 2)) (Fin K.glen))
    (hfr : ∀ j, H.frag j = if fr' (C.prog.sh j) = true then univ else ∅)
    (hsite : ∀ x j a, H.e x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a ↔
      K.ce C x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a)
    (hm : ∀ j, #(H.exRecPre j) ≤ m)
    (hec : ∀ i, fr (K.ec.sh i) = false) (hg : ∀ σ, fr' σ = false → ∀ i, fr (K.gsh σ i) = false)
    (h1 : ∀ σ, #{i | fr (K.gsh σ i) = true} ≤ 1) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I 𝒩' 𝒩 (fun x => fr ((K.compile C).prog.sh x)) (fun j => fr' (C.prog.sh j)) r
      (fragStep (m.choose (t + 1)) K.glen t r) := by
  have hmem : ∀ j x, x ∈ H.fragPre j ↔
      ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a := fun j x => by
    simp [CMLevelF.fragPre]
  have hgad : ∀ x j' i, K.locE C x = Sum.inl ⟨j', i⟩ →
      H.e x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j'
        (Fin.castLE (K.ng_le (C.prog.sh j')) i) := fun x j' i hx => by
    refine (hsite _ _ _).2 ?_
    change K.csite C (K.locE C x) = _
    rw [hx]
    rfl
  have hfp : ∀ j x, x ∈ H.fragPre j → ∃ i, K.locE C x = Sum.inl ⟨j, i⟩ := fun j x hx => by
    obtain ⟨a, -, ha⟩ := (hmem j x).1 hx
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩
    · rw [hgad x j' i hl] at ha
      obtain rfl := (Sigma.mk.inj_iff.1 (Sum.inr_injective ha)).1
      exact ⟨i, rfl⟩
    · exact absurd (show K.ce C x = DagExRec.Site.ec k i by
        change K.csite C (K.locE C x) = _
        rw [hl]
        rfl).symm (fun h => DagExRec.Site.ec_ne_gad _ _ _ _ (h.trans ((hsite _ _ _).1 ha)))
  refine H.profileReduces hm _ _ (fun j hj => ?_) (fun j x hx hx' => ?_)
    (fun j => ?_) (fun j => ?_) I hr
  · rw [hfr, ite_eq_right (by simp [hj])]
  · change fr (K.csh C (K.locE C x)) = false
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩
    · change fr (K.gsh (C.prog.sh j') i) = false
      have h := (mem_filter.1 hx).2
      rw [hgad x j' i hl, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad] at h
      subst h
      cases hf : fr' (C.prog.sh j')
      · exact hg _ hf i
      · refine absurd ((hmem j' x).2 ⟨_, ?_, hgad x j' i hl⟩) hx'
        rw [hfr, ite_eq_left hf]
        exact mem_univ _
    · exact hec i
  · refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hxf, hxk⟩ := mem_filter.1 hx
    obtain ⟨hyf, hyk⟩ := mem_filter.1 hy
    obtain ⟨i, hi⟩ := hfp j x hxf
    obtain ⟨i', hi'⟩ := hfp j y hyf
    have hk : ∀ z i, K.locE C z = Sum.inl ⟨j, i⟩ → fr ((K.compile C).prog.sh z) = true →
        i ∈ ({i | fr (K.gsh (C.prog.sh j) i) = true} : Finset _) := fun z i hz h => by
      change fr (K.csh C (K.locE C z)) = true at h
      rw [hz] at h
      exact mem_filter.2 ⟨mem_univ _, h⟩
    obtain rfl := card_le_one.1 (h1 _) i (hk x i hi hxk) i' (hk y i' hi' hyk)
    exact (K.locE C).injective (hi.trans hi'.symm)
  · calc #((H.fragPre j).filter fun x => fr ((K.compile C).prog.sh x) = false)
        ≤ #(H.fragPre j) := card_filter_le _ _
      _ ≤ #((univ : Finset (Fin K.glen)).image
          (DagExRec.Site.gad (Lk := Lk) (Le := Fin (K.ne + 2))
            (Lg := fun _ => Fin K.glen) j)) :=
        card_le_card_of_injOn H.e (fun x hx => by
          obtain ⟨a, -, ha⟩ := (hmem j x).1 hx
          exact mem_image.2 ⟨a, mem_univ _, ha.symm⟩) H.e.injective.injOn
      _ ≤ #(univ : Finset (Fin K.glen)) := card_image_le
      _ = K.glen := by rw [card_univ, Fintype.card_fin]

omit [Inhabited Lb] [DecidableEq Out] in
/-- **The exRecs of the level compiled from a kit** have at most `2 * amax * (ne + 2) + glen`
locations. -/
theorem card_exRec_layout_le (j : Fin (n + 2)) :
    #(C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false) ≤
      2 * K.amax * (K.ne + 2) + K.glen := by
  have hm : ∀ j, #(C.layout.blk j) ≤ K.amax := fun j => by
    change #(univ.map (C.prog.pos j)) ≤ _
    rw [card_map, card_univ, Fintype.card_fin]
    exact K.ar_le _
  have h := C.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2)) (Lg := Fin K.glen) hm j
    fun _ => false
  rwa [Fintype.card_fin, Fintype.card_fin] at h

/-- **One level of a kit with fragile shapes maps the two rates by `fragStep`** (Gottesman,
Theorem 14.6 with two kinds of locations, Section 14.7.6): if the EC gadget and the gadgets of
the ordinary shapes are made of ordinary shapes and the gadget of a fragile shape has at most
one location of fragile shape, block-local CP noise of rates `r false` on the ordinary and
`r true` on the fragile locations of the compiled circuit is simulated by noise of rates
`fragStep C glen t r` on the circuit, `C` the number of sets of `t + 1` locations among
`2 * amax * (ne + 2) + glen`. -/
theorem profileReducesF [Nonempty B] [Nonempty W] [Fintype Sc] [DecidableEq Sc] [Fintype M]
    [DecidableEq M] [Fintype Out] {t : ℕ} {fr' : A'.Sh → Bool} {fr : A.Sh → Bool}
    (hK : K.IsFTF t fr')
    (hec : ∀ i, fr (K.ec.sh i) = false) (hg : ∀ σ, fr' σ = false → ∀ i, fr (K.gsh σ i) = false)
    (h1 : ∀ σ, #{i | fr (K.gsh σ i) = true} ≤ 1) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I ((K.compile C).cm.noisyViewAny (K.compile C).blk)
      (C.cm.noisyViewAny C.layout.blk) (fun x => fr ((K.compile C).prog.sh x))
      (fun j => fr' (C.prog.sh j)) r
      (fragStep ((2 * K.amax * (K.ne + 2) + K.glen).choose (t + 1)) K.glen t r) := by
  refine K.profileReduces_of_cmLevelF C ((K.level C).cmLevelF (K.level_isFTF C hK))
    (fun _ => rfl) (fun _ _ _ => Iff.rfl) (fun j => (CMLevelF.card_exRecPre_le _ j).trans ?_)
    hec hg h1 I hr
  exact K.card_exRec_layout_le C j

end Kit

end HilbertMB
