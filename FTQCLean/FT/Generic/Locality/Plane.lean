/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Architecture
import FTQCLean.FT.Generic.Scheduling.Schedule
import FTQCLean.FT.Generic.Kit.UnivTower

/-!
# Concatenation on a square grid (Section 15.2.2)

A concatenated protocol with gates between neighbouring sites of a square grid is self-similar: a
level replaces every site by a rectangle of `X × Y` sites that holds a block, and the gadget of a
gate between two neighbouring blocks runs in the two neighbouring rectangles. The gadget depends on
the direction from one block to the other. So the locations carry a label, the direction from their
first system to their second one: the alphabet `Alphabet.tag A D` has the shapes of `A` with a label
of `D`.

For an alphabet whose shapes `σ` have given relative positions `bs σ` of their systems, a circuit is
placed (`KSpec.Placed`) if its systems are at different sites and the systems of every location have
the relative positions of its shape. A kit is placed (`Kit.Placed`) if this holds for its gadgets in
the rectangles of their blocks. The circuit compiled from a placed circuit by a placed kit is
placed, so every level of a tower is placed.

## Main definitions

* `Kit.Alphabet.tag`, `Kit.tag`, `Kit.KSpec.untag`: labels of locations.
* `Kit.dirPos`, `Kit.dirBs`: the relative positions of two neighbours.
* `Kit.KSpec.Placed`, `Kit.Placed`: placed circuits and kits.
* `Kit.KSpec.OnGrid`: the systems of a circuit are on different sites of the square grid and every
  location acts on neighbours.
* `Kit.KSpec.OnTwoLines`: the same with the first two rows of the grid.

## Main statements

* `Kit.KSpec.Placed.ftSpec`, `Kit.KSpec.Placed.towerF`: **every level of the tower of a placed kit
  is placed**.
* `Kit.KSpec.Placed.onGrid`: its locations act on neighbours.
* `Kit.IsFTF.tag`, `Kit.FragLocal.tag`, `Kit.InTimeSteps.tag`: labels do not change the properties
  of a kit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.2; Definition 10.6.
-/

open Finset

namespace HilbertMB

open HilbertStrip

namespace Kit

/-! ### Labels -/

section Tag

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **An alphabet with labels**: a shape is a shape of `A` with a label. -/
@[reducible] def Alphabet.tag (A : Alphabet Lb) (D : Type) : Alphabet Lb where
  Sh := A.Sh × D
  ar σ := A.ar σ.1
  O σ := A.O σ.1
  P σ := A.P σ.1
  gate σ := A.gate σ.1
  gate_proj σ := A.gate_proj σ.1
  gate_inj σ := A.gate_inj σ.1
  Ov σ := A.Ov σ.1
  vis σ := A.vis σ.1
  rep σ := A.rep σ.1
  vis_rep σ := A.vis_rep σ.1
  Rd := A.Rd
  rdL := A.rdL

variable {A : Alphabet Lb} {D : Type}

/-- A program without its labels. -/
def Prog.untag {V Mm : Type} {n : ℕ} (P : Prog (A.tag D) V Mm n) : Prog A V Mm n where
  sh i := (P.sh i).1
  pos := P.pos
  sel := P.sel
  upd := P.upd

/-- **A circuit without its labels.** -/
def KSpec.untag {Out : Type} (s : KSpec (A.tag D) Out) : KSpec A Out where
  n := s.n
  B := s.B
  M := s.M
  circ :=
    { prog := s.circ.prog.untag
      input := s.circ.input
      input_norm := s.circ.input_norm
      m0 := s.circ.m0
      read := s.circ.read }

/-- Labels do not change the time steps. -/
theorem KSpec.InTimeSteps.untag {Out : Type} {s : KSpec (A.tag D) Out} (h : s.InTimeSteps) :
    s.untag.InTimeSteps := h

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- **A kit with labels at the locations of its gadgets.** -/
def tag (K : Kit A' A W Sc Rb) (te : Fin (K.ne + 2) → D) (tg : ∀ σ, Fin (K.ng σ + 2) → D) :
    Kit A' (A.tag D) W Sc Rb where
  code := K.code
  rdW := K.rdW
  rdW_dec := K.rdW_dec
  s0 := K.s0
  ne := K.ne
  ec :=
    { sh := fun i => (K.ec.sh i, te i)
      pos := K.ec.pos
      sel := K.ec.sel
      upd := K.ec.upd }
  ec_self := K.ec_self
  ng := K.ng
  gsh σ i := (K.gsh σ i, tg σ i)
  gpos := K.gpos
  gsel := K.gsel
  gupd := K.gupd
  fin := K.fin
  gad_self := K.gad_self
  fin_indep := K.fin_indep
  glen := K.glen
  ng_le := K.ng_le
  amax := K.amax
  ar_le := K.ar_le

variable {K : Kit A' A W Sc Rb} {te : Fin (K.ne + 2) → D} {tg : ∀ σ, Fin (K.ng σ + 2) → D}

/-- **Labels do not change the fault tolerance.** -/
theorem IsFTF.tag [Inhabited Lb] {t : ℕ} {fr : A'.Sh → Bool} (h : K.IsFTF t fr) :
    (K.tag te tg).IsFTF t fr :=
  ⟨h.ec, h.gad, h.gad0⟩

/-- Labels do not change the fragile locations. -/
theorem FragLocal.tag {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} (h : K.FragLocal fr' fr) :
    (K.tag te tg).FragLocal fr' fun σ => fr σ.1 := ⟨h.ec, h.gad, h.one⟩

/-- Labels do not change the time steps of the gadgets. -/
theorem InTimeSteps.tag {C : Type} [DecidableEq C] {f : W → C} (h : K.InTimeSteps f) :
    (K.tag te tg).InTimeSteps f := h

end Tag

/-! ### Placed circuits and kits -/

section Placed

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {Out : Type}

/-- **The relative positions of two neighbours**: the second one is to the right of the first one,
to its left, above it or below it. The positions are in the rectangle of the two. -/
def dirPos : Fin 4 → ℕ → ℕ × ℕ
  | 0, c => (c, 0)
  | 1, c => (1 - c, 0)
  | 2, c => (0, c)
  | 3, c => (0, 1 - c)

/-- The relative positions of the systems of a location labelled by a direction. -/
def dirBs (A : Alphabet Lb) (σ : (A.tag (Fin 4)).Sh) (c : Fin ((A.tag (Fin 4)).ar σ)) : ℕ × ℕ :=
  dirPos σ.2 c.val

/-- **A placed circuit** (Gottesman, Section 15.2.2): `site` gives the systems different sites of
the grid, and the systems of a location have the relative positions `bs` of its shape. -/
def KSpec.Placed (bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ) (s : KSpec A Out) (site : s.B → ℕ × ℕ) : Prop :=
  Function.Injective site ∧
    ∀ i, ∃ o, ∀ c, site (s.circ.prog.pos i c) = o + bs (s.circ.prog.sh i) c

/-- **A circuit with gates between neighbours on a square grid** (Gottesman, Section 15.2.2): the
systems are at different sites, and any two systems of a location are neighbours. -/
def KSpec.OnGrid (s : KSpec A Out) : Prop :=
  ∃ site : s.B → ℕ × ℕ, Function.Injective site ∧
    ∀ i c c', c ≠ c' → Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))

/-- **A circuit on two parallel lines with gates between neighbours** (Gottesman, Section 15.2.2,
Figure 15.3): the systems are at different sites of the first two rows of the square grid, and any
two systems of a location are neighbours. -/
def KSpec.OnTwoLines (s : KSpec A Out) : Prop :=
  ∃ site : s.B → ℕ × ℕ, Function.Injective site ∧ (∀ b, (site b).2 < 2) ∧
    ∀ i c c', c ≠ c' → Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))

/-- **The locations of a placed circuit with directions as labels act on neighbours.** -/
theorem KSpec.Placed.onGrid {s : KSpec (A.tag (Fin 4)) Out} {site : s.B → ℕ × ℕ}
    (h : s.Placed (dirBs A) site) (har : ∀ σ, A.ar σ ≤ 2) : s.untag.OnGrid := by
  refine ⟨site, h.1, fun i c c' hc => ?_⟩
  obtain ⟨o, ho⟩ := h.2 i
  have h1 : c.val < 2 := c.isLt.trans_le (har _)
  have h2 : c'.val < 2 := c'.isLt.trans_le (har _)
  have h3 : c.val ≠ c'.val := fun e => hc (Fin.ext e)
  change Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))
  rw [ho c, ho c']
  change Geometry.GridAdj (o + dirPos (s.circ.prog.sh i).2 c.val)
    (o + dirPos (s.circ.prog.sh i).2 c'.val)
  generalize (s.circ.prog.sh i).2 = d
  generalize c.val = a at h1 h3
  generalize c'.val = b at h2 h3
  obtain ⟨x, y⟩ := o
  fin_cases d <;> simp only [dirPos, Geometry.GridAdj, Prod.mk_add_mk, true_and] <;> omega

variable {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- The site `w` of the rectangle at the position `b`. -/
def blockSite (X Y : ℕ) (b w : ℕ × ℕ) : ℕ × ℕ := (X * b.1 + w.1, Y * b.2 + w.2)

/-- The sites of the rectangles at translated positions. -/
theorem blockSite_add (X Y : ℕ) (o b w : ℕ × ℕ) :
    blockSite X Y (o + b) w = (X * o.1, Y * o.2) + blockSite X Y b w :=
  Prod.ext (by simp only [blockSite, Prod.fst_add]; ring)
    (by simp only [blockSite, Prod.snd_add]; ring)

/-- The rectangles are disjoint. -/
theorem blockSite_inj {X Y : ℕ} {b b' w w' : ℕ × ℕ} (hw : w.1 < X ∧ w.2 < Y)
    (hw' : w'.1 < X ∧ w'.2 < Y) (h : blockSite X Y b w = blockSite X Y b' w') :
    b = b' ∧ w = w' := by
  have key : ∀ {X x y u v : ℕ}, u < X → v < X → X * x + u = X * y + v → x = y ∧ u = v := by
    intro X x y u v hu hv h
    have hX : 0 < X := (Nat.zero_le _).trans_lt hu
    have h1 := congrArg (· / X) h
    have h2 := congrArg (· % X) h
    simp only [Nat.mul_add_div hX, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := key hw.1 hw'.1 (congrArg Prod.fst h)
  obtain ⟨h3, h4⟩ := key hw.2 hw'.2 (congrArg Prod.snd h)
  exact ⟨Prod.ext h1 h3, Prod.ext h2 h4⟩

/-- **A placed kit** (Gottesman, Section 15.2.2, Figure 15.2): a block fills a rectangle of
`X × Y` sites by `loc`, and the systems of every location of the error correction and of the gadgets
have the relative positions of its shape, the blocks of a gadget being at the relative positions of
the shape of the gadget. -/
structure Placed (K : Kit A' A W Sc Rb) (bs' : ∀ σ, Fin (A'.ar σ) → ℕ × ℕ)
    (bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ) (X Y : ℕ) (loc : W → ℕ × ℕ) : Prop where
  /-- The systems of a block are at different sites. -/
  inj : Function.Injective loc
  /-- A block is in its rectangle. -/
  lt : ∀ w, (loc w).1 < X ∧ (loc w).2 < Y
  /-- The error correction is placed. -/
  ec : ∀ i, ∃ o, ∀ a, loc (K.ec.pos i a) = o + bs (K.ec.sh i) a
  /-- The gadgets are placed. -/
  gad : ∀ σ i, ∃ o, ∀ a, blockSite X Y (bs' σ (K.gpos σ i a).1) (loc (K.gpos σ i a).2) =
    o + bs (K.gsh σ i) a

variable {K : Kit A' A W Sc Rb} {bs' : ∀ σ, Fin (A'.ar σ) → ℕ × ℕ}
  {bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ} {X Y : ℕ} {loc : W → ℕ × ℕ}

/-- **The circuit compiled from a placed circuit by a placed kit is placed** (Gottesman,
Section 15.2.2). -/
theorem KSpec.Placed.ftSpec [Nonempty W] [Fintype Sc] [DecidableEq Sc]
    (hK : K.Placed bs' bs X Y loc) {s : KSpec A' Out} {site : s.B → ℕ × ℕ} (h : s.Placed bs' site) :
    (K.ftSpec s).Placed bs fun x => blockSite X Y (site x.1) (loc x.2) := by
  refine ⟨fun x x' hx => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := blockSite_inj (hK.lt _) (hK.lt _) hx
    exact Prod.ext (h.1 h1) (hK.inj h2)
  · change ∃ o, ∀ c, blockSite X Y (site (K.cpos s.circ (K.locE s.circ i) c).1)
      (loc (K.cpos s.circ (K.locE s.circ i) c).2) = o + bs (K.csh s.circ (K.locE s.circ i)) c
    rcases K.locE s.circ i with ⟨j, i⟩ | ⟨k, i⟩
    · obtain ⟨o, ho⟩ := h.2 j
      obtain ⟨o', ho'⟩ := hK.gad (s.circ.prog.sh j) i
      refine ⟨(X * o.1, Y * o.2) + o', fun c => ?_⟩
      exact (congrArg (fun q => blockSite X Y q (loc (K.gpos _ i c).2)) (ho _)).trans
        ((blockSite_add X Y _ _ _).trans
          ((congrArg ((X * o.1, Y * o.2) + ·) (ho' c)).trans (add_assoc _ _ _).symm))
    · obtain ⟨o', ho'⟩ := hK.ec i
      refine ⟨blockSite X Y (site k.val.2) o', fun c => ?_⟩
      exact (congrArg (blockSite X Y (site k.val.2)) (ho' c)).trans
        (Prod.ext (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm)

/-- **Every level of the tower of a placed kit is placed** (Gottesman, Section 15.2.2: the
concatenated protocol is self-similar). -/
theorem KSpec.Placed.towerF [Nonempty W] [Fintype Sc] [DecidableEq Sc] {K : Kit A A W Sc Rb}
    (hK : K.Placed bs bs X Y loc) {s : KSpec A Out} {site : s.B → ℕ × ℕ} (h : s.Placed bs site) :
    ∀ l, ∃ site, (K.towerF s l).Placed bs site
  | 0 => ⟨site, h⟩
  | l + 1 => by
    obtain ⟨site, h'⟩ := KSpec.Placed.towerF hK h l
    exact ⟨_, h'.ftSpec hK⟩

/-- **A kit is placed once its locations get the directions of their systems as labels**, if the two
systems of every location are neighbours. -/
theorem exists_tag_placed (K : Kit A' A W Sc Rb) (hinj : Function.Injective loc)
    (hlt : ∀ w, (loc w).1 < X ∧ (loc w).2 < Y)
    (hec : ∀ i, ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ a, loc (K.ec.pos i a) = o + dirPos d a.val)
    (hg : ∀ σ i, ∃ (d : Fin 4) (o : ℕ × ℕ), ∀ a, blockSite X Y (bs' σ (K.gpos σ i a).1)
      (loc (K.gpos σ i a).2) = o + dirPos d a.val) :
    ∃ (te : Fin (K.ne + 2) → Fin 4) (tg : ∀ σ, Fin (K.ng σ + 2) → Fin 4),
      (K.tag te tg).Placed bs' (dirBs A) X Y loc := by
  choose te h1 using hec
  choose tg h2 using hg
  exact ⟨te, tg, hinj, hlt, h1, h2⟩

end Placed

end Kit

end HilbertMB
