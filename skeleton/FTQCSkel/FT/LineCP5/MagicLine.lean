/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicCompact

/-!
# One level of the `[[25, 1, 5]]` tower on a single line with injected magic states

Gottesman, Section 15.2.2 (p. 284) with Section 13.4. The level of the universal tower with
magic states injected by noisy encoders (`BS5Inj.JLevel.next`) is put on a single line: the
compact injected circuit (`BS5Line.injCc`) is placed block by block (`BS5Line.e26`) and every
`CNOT`, of the encoders as well as of the gadgets, is routed by SWAP gates along the line
(`CSSLine.lineConv`). A fault of a SWAP location of an encoder is charged to its encoder, a
fault of a SWAP location of a gadget to its cell, as in `BS5Line.attOK`.

## Main definitions

* `BS5Line.okJ`: two locations of the injected circuit lie in the same encoder or cell.
* `BS5Line.lineRJ`: one level on the line with injection; `BS5Line.badJ`: its bad locations;
  `BS5Line.regJ`, `BS5Line.wlJ`: its register (the input sites) and their first locations.
* `BS5Inj.JLevel.lnext`: the next level of the tower with injection, on the line.

## Main statements

* `BS5Line.attOKJ`: every walk of the conversion can be charged within its encoder or cell.
* `BS5Line.bornLawI_conv`: the conversion along safe walks, in the Born rule, on every input.
* `BS5Line.bornLawI_lineJ` (**Lemma 14.5 and Theorem 14.6 for the line level with noisy
  encoders**).
* `BS5Line.injOK_lineRJ`, `BS5Inj.JGood.lnext`: injection and the invariants propagate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix BS5Tower BS5Inj CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (bornLawI)

set_option synthInstance.maxSize 1024

namespace BS5Line

/-! ### The conversion in the Born rule -/

section Conv

variable {Out : Type} [DecidableEq Out]

open CSSInput CSSTower in
/-- **The conversion along safe walks, in the Born rule, on every input**: for Pauli faults `F`
of the converted circuit confined to `Φ` there are Pauli faults `G` of `D` confined to the
parents of `Φ` such that the converted circuit has, on every input, the Born law of `D`. -/
theorem bornLawI_conv (D : Circuit Out) {path : D.Q → D.Q → List D.Q} {ok : D.L → D.L → Prop}
    (hpath : PathOK path D.prog) (hatt : AttOK path D.prog ok) {Φ : Finset (conv D path).L}
    {F : (conv D path).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : D.L → Fault, (∀ l, l ∉ Φ.biUnion (fun y => parents D.prog ok y.val) → G l = 0) ∧
      ∀ ρ, bornLawI (conv D path) ρ F = bornLawI D ρ G := by
  obtain ⟨G, hG, hsim⟩ := conv_simE D hpath hatt hF
  refine ⟨G, hG, fun ρ => funext fun out => ?_⟩
  refine (bornLawI_eq_wtr _ _ _ _).trans (Eq.trans ?_ (bornLawI_eq_wtr D ρ G out).symm)
  congr 1
  have hpt : ∀ x z : D.Q → Bool,
      wtr (conv D path) F (fun r => if (conv D path).readout r = out then 1 else 0)
        (ppoB x z) = wtr D G (fun r => if D.readout r = out then 1 else 0) (ppoB x z) := by
    intro x z
    refine (wtr_ppoB (conv D path) F _ x z).trans (Eq.trans ?_ (wtr_ppoB D G _ x z).symm)
    refine (lawOf_eq_avg (fun ω => (conv D path).readout (grecord (conv D path) x z F ω))
      out).symm.trans (Eq.trans ?_ (lawOf_eq_avg (fun τ => D.readout (grecord D x z G τ)) out))
    refine congrArg Complex.ofReal ?_
    have e : (fun ω => (conv D path).readout (grecord (conv D path) x z F ω)) =
        fun ω => D.readout (grecord D x z G (tapeHom D path ω + 0)) :=
      funext fun ω => by rw [add_zero]; exact hsim x z ω
    rw [e]
    exact congrFun (lawOf_comp_add (tapeHom D path) (tapeHom_surjective D path) 0
      fun τ => D.readout (grecord D x z G τ)) out
  have hρ := sum_ppCoef_smul ρ
  refine (congrArg (wtr (conv D path) F _) hρ.symm).trans
    (Eq.trans ?_ (congrArg (wtr D G (fun r => if D.readout r = out then 1 else 0)) hρ))
  refine (wtr_finsum _ _ _ _ _).trans (Eq.trans ?_ (wtr_finsum _ _ _ _ _).symm)
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (wtr_sum _ _ _ _ _ _).trans (Eq.trans ?_ (wtr_sum _ _ _ _ _ _).symm)
  exact Finset.sum_congr rfl fun z _ => congrArg (ppCoef ρ x z * ·) (hpt x z)

end Conv

/-! ### The line level with injection -/

section Level

variable {Out : Type} {N : ℕ}

/-- Two locations of the injected circuit lie **in the same encoder or in the same cell**: both
in the encoder of one register qubit, or both sites of one cell of `FT(C)`. -/
def okJ (C : Circuit Out) (R : Finset C.Q) (x y : IL C R) : Prop :=
  Sum.elim (fun a => Sum.elim (fun b => a.1 = b.1) (fun _ => False) y)
    (fun s => Sum.elim (fun _ => False) (fun s' => SameCell s s') y) x

/-- **One level on the line with injection**: the compact injected circuit placed on the line
by `e26 e` and converted by SWAP gates, as a reducible definition. -/
noncomputable abbrev lineRJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) :
    Circuit Out where
  Q := C.Q × Fin 26
  L := Lab (injCc C R) (LineBitTower.linePath (e26 e))
  prog := (lineConv (injCc C R) (e26 e)).prog
  nodup := (lineConv (injCc C R) (e26 e)).nodup
  complete := (lineConv (injCc C R) (e26 e)).complete
  basis := (lineConv (injCc C R) (e26 e)).basis
  readout := (lineConv (injCc C R) (e26 e)).readout

/-- The parents of the faults of the line circuit with injection. -/
noncomputable abbrev lparJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N)
    (Φ : Finset (lineRJ C R e).L) : Finset (IL C R) :=
  Φ.biUnion fun y => parents (injCc C R).prog (okJ C R) y.val

/-- **The bad locations of a fault path of the line level with injection** (Definition 15.1):
the locations of `C` whose extended rectangle has three faulty parents, and the first wait of
every register qubit whose encoder has a faulty location. -/
noncomputable def badJ (C : Circuit Out) (R : Finset C.Q) (wl : C.Q → C.L) (e : C.Q ≃ Fin N)
    (Φ : Finset (lineRJ C R e).L) : Finset C.L :=
  badS C.nodup (phiS C R wl (lparJ C R e Φ))

/-- **The register of the line level**: the input sites of the blocks of the register. -/
noncomputable def regJ (C : Circuit Out) (R : Finset C.Q) : Finset (C.Q × Fin 26) :=
  R.image fun r => (r, inS)

/-- **The first locations of the line level**: on the input site of the block of a register
qubit, the input wait of its encoder (an arbitrary location on the other sites). -/
noncomputable def wlJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (wl : C.Q → C.L)
    (b : C.Q × Fin 26) : (lineRJ C R e).L :=
  main (injCc C R) (LineBitTower.linePath (e26 e))
    (if h : b.1 ∈ R then .inl (⟨b.1, h⟩, .inl (0, 0)) else .inr (gs C.prog (wl b.1) (0, 0)))

theorem wlJ_inS (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (wl : C.Q → C.L) {r : C.Q}
    (hr : r ∈ R) : wlJ C R e wl (r, inS) =
      main (injCc C R) (LineBitTower.linePath (e26 e)) (.inl (⟨r, hr⟩, .inl (0, 0))) := by
  simp [wlJ, hr]

/-- **Every `CNOT` of the line level with injection acts on neighbours of the line.** -/
theorem lineNN_lineRJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) :
    LineNN (e26 e) (lineRJ C R e).prog :=
  isNN_lineConv (injCc C R) (e26 e)

-- SKEL unit=g15.lm5_line size=M route=gadgets: attOK under the encoder prefix; encoders: AdjB
/-- **Every walk of the line level with injection can be charged within its encoder or cell**:
the walk of a `CNOT` of an encoder passes data sites of its block, last used by the same
encoder; the walks of the gadgets are charged as in `BS5Line.attOK`. -/
theorem attOKJ (C : Circuit Out) (R : Finset C.Q) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) :
    AttOK (LineBitTower.linePath (e26 e)) (injCc C R).prog (okJ C R) := by
  sorry

/-- **Lemma 14.5 and Theorem 14.6 for the line level with noisy encoders, on every input, in
the Born rule**: for Pauli faults `F` of the line circuit with injection confined to `Φ` there
are Pauli faults `G` of `C` confined to the bad locations `badJ Φ` such that, for every input
`ρ`, the line circuit on the physical input `liftMc ρ` (the raw states at the input sites, `|0⟩`
elsewhere) has the Born law of `C` on `ρ`. -/
theorem bornLawI_lineJ [DecidableEq Out] (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {Φ : Finset (lineRJ C R e).L} {F : (lineRJ C R e).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badJ C R wl e Φ → G l = 0) ∧
      ∀ ρ, bornLawI (lineRJ C R e) (liftMc ρ) F = bornLawI C ρ G := by
  obtain ⟨G1, hG1, hconv⟩ := bornLawI_conv (injCc C R) (pathOK_linePath (e26 e) _)
    (attOKJ C R e hNN) (Φ := Φ) hF
  obtain ⟨G, hG, hinj⟩ := bornLawI_injCc C R hok (Φ := lparJ C R e Φ) (F := G1) hG1
  exact ⟨G, hG, fun ρ => (hconv (liftMc ρ)).trans (hinj ρ)⟩

/-- **The line level with noisy encoders on a circuit with new bases and readout**, its bad
locations stated for the circuit itself (they do not depend on the bases). -/
theorem bornLawI_lineJ_reb {O : Type} [DecidableEq O] (C : Circuit Out) (R : Finset C.Q)
    {wl : C.Q → C.L} (hok : InjOK C R wl) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (b : C.L → Bool) (ro : (C.L → Bool) → O) {Φ : Finset (lineRJ C R e).L}
    {F : (lineRJ C R e).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badJ C R wl e Φ → G l = 0) ∧
      ∀ ρ, bornLawI (lineRJ (reb C b ro) R e) (liftMc ρ) F = bornLawI (reb C b ro) ρ G :=
  bornLawI_lineJ (reb C b ro) R ⟨hok.wait, hok.fresh⟩ e hNN hF

-- SKEL unit=g15.lm5_line size=L route=firstPrep_lineConv, firstPrep_rawProg, as firstPrep_step
/-- **Injection propagates on the line**: in the line circuit with injection, the first
location on the input site of every register block is the input wait of its encoder, and every
other site is prepared at its first location: the data sites of a register block by its
encoder, the blocks of the fresh qubits by their transversal preparations, every ancilla site
by the first check of its block; the SWAP gates of a walk cross only sites prepared earlier. -/
theorem injOK_lineRJ (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L} (hok : InjOK C R wl)
    (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) :
    InjOK (lineRJ C R e) (regJ C R) (wlJ C R e wl) := by
  sorry

end Level

end BS5Line

/-! ### The next level of the tower with injection, on the line -/

namespace BS5Inj

open BS5Line

section Levels

variable {Out : Type} {A : UCirc Out} {N : ℕ}

/-- **The next level on the line**: the line conversion of the compact injected circuit of the
level (the noisy encoders of the register, owned by the first location of their register
qubit, then the compact `FT` of the level), the bases chosen on the logical record, the decoder
of `FT` composed with that of the level, the input placed at the input sites. Its register is
the set of input sites of the register blocks, their first locations the encoder input
waits. -/
noncomputable def JLevel.lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) : JLevel A where
  lv :=
    { B := lineRJ (X.lv.slice 0) X.R e
      basK := fun κ => (lineRJ (X.lv.slice κ) X.R e).basis
      roK := fun κ => (lineRJ (X.lv.slice κ) X.R e).readout
      own := fun y => X.lv.own
        (Sum.elim (fun x => X.wl x.1.val) (fun s => owner X.lv.B.prog s) y.val.1)
      inp := liftMc X.lv.inp }
  R := regJ (X.lv.slice 0) X.R
  wl := wlJ (X.lv.slice 0) X.R e X.wl

/-- **The slices of the next level on the line are the line circuits of the slices.** -/
theorem JLevel.slice_lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) (κ : A.C.L → Bool) :
    (X.lnext e).lv.slice κ = lineRJ (X.lv.slice κ) X.R e := rfl

theorem JLevel.inp_lnext (X : JLevel A) (e : X.lv.B.Q ≃ Fin N) :
    (X.lnext e).lv.inp = liftMc X.lv.inp := rfl

/-- **The invariants pass to the next level on the line.** -/
theorem JGood.lnext {X : JLevel A} (hg : JGood X) (e : X.lv.B.Q ≃ Fin N)
    (hNN : LineNN e X.lv.B.prog) : JGood (X.lnext e) where
  ug :=
    { bas := fun κ κ' y h => by
        obtain ⟨⟨a | s, o⟩, hy⟩ := y
        · change bas (injBasis (X.lv.slice κ) X.R) false (.inl a, o) =
            bas (injBasis (X.lv.slice κ') X.R) false (.inl a, o)
          unfold bas
          split_ifs <;> rfl
        · change bas (injBasis (X.lv.slice κ) X.R) false (.inr s, o) =
            bas (injBasis (X.lv.slice κ') X.R) false (.inr s, o)
          unfold bas
          split_ifs
          · rfl
          · exact hg.ug.ft_bas κ κ' s h
      sorted := by
        let f : IL (X.lv.slice 0) X.R → ℕ := fun l => A.rk (X.lv.own
          (Sum.elim (fun x => X.wl x.1.val) (fun s => owner X.lv.B.prog s) l))
        have hs : (injProg (X.lv.slice 0) X.R).Pairwise fun x y => f x.1 ≤ f y.1 := by
          refine hg.sorted_next.imp fun {x y} hxy => ?_
          obtain ⟨a | a, _⟩ := x <;> obtain ⟨b | b, _⟩ := y <;> exact hxy
        have hs' : (injCc (X.lv.slice 0) X.R).prog.Pairwise fun x y => f x.1 ≤ f y.1 :=
          List.Pairwise.map _ (fun _ _ h => h) hs
        exact List.Pairwise.pmap (pairwise_rawProg _ _ f hs') _ fun _ _ _ _ h => h
      ro := fun κ κ' ρ ρ' i hκ hρ =>
        hg.ug.ft_ro κ κ' _ _ i hκ fun t ht => hρ (main (injCc (X.lv.slice 0) X.R) _ (.inr t)) ht
      inp := isDensity_liftMc hg.ug.inp }
  ok := injOK_lineRJ (X.lv.slice 0) X.R (hg.ok_slice 0) e hNN
  minr r hr l := by
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    rw [show (X.lnext e).wl (r0, inS) = _ from wlJ_inS (X.lv.slice 0) X.R e X.wl hr0]
    exact hg.minr r0 hr0 _

end Levels

end BS5Inj
