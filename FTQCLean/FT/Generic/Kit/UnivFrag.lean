/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Embed
import FTQCLean.FT.ExRec.Hilbert.Memory.FragileLevel
import FTQCLean.FT.Generic.Compiled.CompileProtocol

/-!
# Kits with fragile shapes: the level of a universal gate set by injection

The circuit compiled from a kit that is fault tolerant with fragile shapes (`Kit.IsFTF`) is a level
with fragile gadget locations (`Kit.level_isFTF`), and one level maps the rates of the ordinary
and of the fragile locations by `fragStep` (Gottesman, Section 13.5, Theorem 14.6 with two kinds
of locations).

## Main statements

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

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

variable [DecidableEq Out]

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
    simp [FragLevel.fragPre]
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
      have h := FragLevel.mem_exRecPre_iff.1 hx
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
    (fun _ => rfl) (fun _ _ _ => Iff.rfl) (fun j => (FragLevel.card_exRecPre_le _ j).trans ?_)
    hec hg h1 I hr
  exact K.card_exRec_layout_le C j

end Kit

end HilbertMB
