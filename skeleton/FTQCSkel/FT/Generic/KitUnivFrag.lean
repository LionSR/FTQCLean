/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitEmbed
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
* `Kit.profileReducesF`: one level maps the two rates by `fragStep`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 13.3, 13.5, Theorem 14.6, Section 14.7.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb)
  [Inhabited Lb]

open scoped Classical in
/-- **The gadget of the shape `σ` for the parameter `p` is correct without faults**
(`Kit.GadFTAt` for realizations without faulty location): on the inputs passing the filters
`ρ c` of its blocks, `∑ c, ρ c ≤ t`, its Kraus operators act as the instrument of the shape
with outputs passing the `(∑ c, ρ c)`-filters. -/
def GadFT0 (t : ℕ) (σ : A.Sh) (p : A.P σ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R]
    (r : (K.gadC σ p).ViewRealization R (∅ : Finset (Fin (K.ng σ + 2)))),
    (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
    ∀ (s : Fin (A.ar σ) → Sc) (ρ : Fin (A.ar σ) → ℕ), ∑ c, ρ c ≤ t →
      GadIdeal (A.gate σ p) (A.vis σ)
        (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
        (K.code.gFilt univ (fun _ => ∑ c, ρ c) ⊗ₖ (1 : Matrix R R ℂ))
        (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))
        (fun pth => r.pOut (List.finRange (K.ng σ + 2)) s pth)
        (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o))

/-- A fault-tolerant gadget is correct without faults. -/
theorem gadFT0_of_gadFTAt {t : ℕ} {σ : A.Sh} {p : A.P σ} (h : K.GadFTAt t σ p) :
    K.GadFT0 t σ p := fun r hr s ρ hρ => by
  simpa using h r hr s ρ (by simpa using hρ)

/-- **The kit is fault tolerant with the fragile shapes `fr`** (Gottesman, Definition 10.5
and Section 13.5): its EC gadget and the gadgets of the other shapes are fault tolerant, and
the gadgets of the fragile shapes are correct without faults. -/
structure IsFTF (t : ℕ) (fr : A.Sh → Bool) : Prop where
  ec : K.ECFT t
  gad : ∀ σ, fr σ = false → ∀ p, K.GadFTAt t σ p
  gad0 : ∀ σ, fr σ = true → ∀ p, K.GadFT0 t σ p

/-- A fault-tolerant kit is fault tolerant with any fragile shapes. -/
theorem IsFT.isFTF {t : ℕ} (h : K.IsFT t) (fr : A.Sh → Bool) : K.IsFTF t fr :=
  ⟨h.ec, fun σ _ p => h.gad σ p, fun σ _ p => K.gadFT0_of_gadFTAt (h.gad σ p)⟩

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

open scoped Classical in
-- SKEL unit=g14.ks_frag size=M route=the proof of level_gad (unit g14.tk_embed) uses GadFTAt
--   only for the shape and the parameters of the location j: exists_alone_gad for j, then
--   GadFTAt for C.prog.sh j; state its core for one location and derive level_gad and this
--   statement from it (if g14.tk_embed is merged first, generalize its proof in place)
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
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  sorry

open scoped Classical in
-- SKEL unit=g14.ks_frag size=M route=no location of the gadget of j is faulty, so
--   nFaults F' (gadList (K.ce C) j) = 0 (every member of gadList is sent by K.ce C to a site
--   gad j a) and the realization alone given by exists_alone_gad has #F = nFaults = 0, hence
--   F = ∅ (Finset.card_eq_zero; transport the realization along the equality); then as
--   level_gad_at with GadFT0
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
  sorry

variable [DecidableEq Out]

/-- **A kit fault tolerant with fragile shapes compiles every circuit into a level with
fragile locations** (Gottesman, Definitions 10.5, 10.6, Section 13.5): all the locations of
the gadget of a location of fragile shape are fragile. -/
theorem level_isFTF {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr) :
    (K.level C).IsFTF t fun j => if fr (C.prog.sh j) = true then univ else ∅ where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ hfrag hρ := by
    by_cases hj : fr (C.prog.sh j) = true
    · refine K.level_gad0 C r j (hK.gad0 _ hj) (fun a x hx => hfrag a ?_ x hx) e₀ m ρ hρ
      rw [ite_eq_left hj]
      exact mem_univ a
    · exact K.level_gad_at C r j (hK.gad _ (by simpa using hj)) e₀ m ρ hρ

-- SKEL unit=g14.ks_frag size=L route=CMLevelF.profileReduces for
--   (K.level C).cmLevelF (K.level_isFTF C hK), A = 2 * amax * (ne + 2) + glen (the bound on the
--   exRecs is the one in the proof of Kit.toleratesRate), N = glen, kind' the fragility of the
--   shape of a location of the compiled circuit and kind that of a location of C: hfrag from
--   the definition of the fragile sets; hord since the locations of the EC gadgets and of the
--   gadgets of ordinary shapes have ordinary shapes (hec, hg; csh of a site is ec.sh or gsh);
--   hone from h1 (the fragile locations of j are the locations of its gadget, K.ce injective);
--   hN since a gadget has at most glen locations
/-- **One level of a kit with fragile shapes maps the two rates by `fragStep`** (Gottesman,
Theorem 14.6 with two kinds of locations, Section 14.7.6): if the EC gadget and the gadgets of
the ordinary shapes are made of ordinary shapes and the gadget of a fragile shape has at most
one location of fragile shape, block-local CP noise of rates `r false` on the ordinary and
`r true` on the fragile locations of the compiled circuit is simulated by noise of rates
`fragStep C glen t r` on the circuit, `C` the number of sets of `t + 1` locations among
`2 * amax * (ne + 2) + glen`. -/
theorem profileReducesF [Nonempty B] [Nonempty W] [Fintype Sc] [DecidableEq Sc] [Fintype M]
    [DecidableEq M] [Fintype Out] {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hec : ∀ i, fr (K.ec.sh i) = false) (hg : ∀ σ, fr σ = false → ∀ i, fr (K.gsh σ i) = false)
    (h1 : ∀ σ, #{i | fr (K.gsh σ i) = true} ≤ 1) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I ((K.compile C).cm.noisyViewAny (K.compile C).blk)
      (C.cm.noisyViewAny C.layout.blk) (fun x => fr ((K.compile C).prog.sh x))
      (fun j => fr (C.prog.sh j)) r
      (fragStep ((2 * K.amax * (K.ne + 2) + K.glen).choose (t + 1)) K.glen t r) := by
  sorry

end Kit

end HilbertMB
