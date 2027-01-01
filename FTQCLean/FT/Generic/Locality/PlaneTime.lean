/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.Plane

/-!
# Concatenation on a square grid whose sites are used again (Section 15.2.2)

A circuit with gates between neighbours needs ancillas for every gate between distant qubits. They
stand between the qubits, and they are used again for the next gate, so the number of sites does not
grow with the length of the circuit. A system of such a circuit is a qubit from its preparation to
its last location, and **a site holds one system in use at a time**. This file proves that the
simulation by a placed kit keeps this property: at every level of the concatenation a site of the
square grid holds one system in use at a time, the locations act on neighbours, and the circuit runs
in time steps with a wait location on every idle system.

## Main definitions

* `Kit.Prog.InUse`: a system in use at a time step.
* `Kit.KSpec.PlacedInTime`: a placed circuit whose sites hold one system in use at a time.
* `Kit.KSpec.OnGridInTime`: a circuit on the square grid in time steps, with gates between
  neighbours, one system in use at every site at a time and wait locations on the idle systems.

## Main statements

* `Kit.KSpec.PlacedInTime.ftSpec`, `Kit.KSpec.PlacedInTime.towerF`: **every level of the tower of a
  placed kit in time steps is placed in time**.
* `Kit.KSpec.PlacedInTime.onGridInTime`: its locations act on neighbours.
* `Kit.KSpec.Placed.placedInTime`: a circuit whose systems are at different sites.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2, Proposition 15.3, Figure 15.2; Definitions 10.1, 10.6.
-/

open Finset

namespace HilbertMB

open HilbertStrip

namespace Kit

section Defs

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V Mm Out : Type} {n : ℕ}

/-- **A system in use at a time step** (Gottesman, Definition 10.1): the step is not before its
first location and not after its last one. -/
def Prog.InUse (P : Prog A V Mm n) (τ : Fin (n + 2) → ℕ) (x : V) (q : ℕ) : Prop :=
  ∃ i j, x ∈ P.blk i ∧ x ∈ P.blk j ∧ τ i ≤ q ∧ q ≤ τ j

/-- **A placed circuit whose sites are used again** (Gottesman, Section 15.2.2): it runs in time
steps with a wait location on every idle system, two systems in use at the same time are at
different sites `site`, and the systems of a location have the relative positions `bs` of its
shape. -/
def KSpec.PlacedInTime (bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ) (s : KSpec A Out) (site : s.B → ℕ × ℕ) :
    Prop :=
  (∃ τ : Fin (s.n + 2) → ℕ, s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
    ∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
  ∀ i, ∃ o, ∀ c, site (s.circ.prog.pos i c) = o + bs (s.circ.prog.sh i) c

/-- **A circuit in time steps on a square grid with gates between neighbours** (Gottesman,
Definition 10.1, Section 15.2.2): every system has a site, a site holds one system in use at a time,
any two systems of a location are neighbours, and between its first and its last location every
system has a location, possibly a wait location, in every time step. -/
def KSpec.OnGridInTime (s : KSpec A Out) : Prop :=
  ∃ (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ), s.circ.prog.IsSched id τ ∧
    s.circ.prog.IsFull τ ∧
    (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
    ∀ i c c', c ≠ c' → Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))

theorem KSpec.OnGridInTime.inTimeSteps {s : KSpec A Out} (h : s.OnGridInTime) : s.InTimeSteps := by
  obtain ⟨_, τ, h1, h2, -⟩ := h
  exact ⟨τ, h1, h2⟩

/-- A circuit whose systems are at different sites. -/
theorem KSpec.Placed.placedInTime {bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ} {s : KSpec A Out}
    {site : s.B → ℕ × ℕ} (h : s.Placed bs site) (hs : s.InTimeSteps) : s.PlacedInTime bs site := by
  obtain ⟨τ, h1, h2⟩ := hs
  exact ⟨⟨τ, h1, h2, fun _ _ _ _ _ e => h.1 e⟩, h.2⟩

/-- **Any two systems of a location with a direction as its label are neighbours.** -/
theorem gridAdj_dirPos (o : ℕ × ℕ) (d : Fin 4) {a b : ℕ} (ha : a < 2) (hb : b < 2) (hab : a ≠ b) :
    Geometry.GridAdj (o + dirPos d a) (o + dirPos d b) := by
  obtain ⟨x, y⟩ := o
  fin_cases d <;> simp only [dirPos, Geometry.GridAdj, Prod.mk_add_mk, true_and] <;> omega

/-- **The locations of a placed circuit with directions as labels act on neighbours.** -/
theorem KSpec.PlacedInTime.onGridInTime {s : KSpec (A.tag (Fin 4)) Out} {site : s.B → ℕ × ℕ}
    (h : s.PlacedInTime (dirBs A) site) (har : ∀ σ, A.ar σ ≤ 2) : s.untag.OnGridInTime := by
  obtain ⟨⟨τ, h1, h2, h3⟩, h4⟩ := h
  refine ⟨site, τ, h1, h2, h3, fun i c c' hc => ?_⟩
  obtain ⟨o, ho⟩ := h4 i
  change Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))
  rw [ho c, ho c']
  exact gridAdj_dirPos o _ (c.isLt.trans_le (har _)) (c'.isLt.trans_le (har _))
    fun e => hc (Fin.ext e)

end Defs

/-! ### The levels of the concatenation -/

section Levels

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {Out : Type} {W Sc Rb : Type} [Fintype W] [DecidableEq W]
  [Fintype Rb] [DecidableEq Rb] {K : Kit A' A W Sc Rb} {bs' : ∀ σ, Fin (A'.ar σ) → ℕ × ℕ}
  {bs : ∀ σ, Fin (A.ar σ) → ℕ × ℕ} {X Y : ℕ} {loc : W → ℕ × ℕ}

/-- **The simulation of a circuit whose sites hold one system in use at a time by a placed kit has
this property** (Gottesman, Section 15.2.2): the sites of a rectangle hold the systems of one block
at a time. -/
theorem KSpec.PlacedInTime.ftSpec [Nonempty W] [Fintype Sc] [DecidableEq Sc]
    (hK : K.Placed bs' bs X Y loc) (hT : K.InTimeSteps id) {s : KSpec A' Out} {site : s.B → ℕ × ℕ}
    (h : s.PlacedInTime bs' site) :
    (K.ftSpec s).PlacedInTime bs fun x => blockSite X Y (site x.1) (loc x.2) := by
  obtain ⟨⟨τ, h1, h2, h3⟩, h4⟩ := h
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨τ', T, h1', h2', -, hT⟩ := hT.compile h1 h2
    refine ⟨τ', h1', h2', fun x y q hx hy hxy => ?_⟩
    have key : ∀ x, (K.compile s.circ).prog.InUse τ' x q → s.circ.prog.InUse τ x.1 (q / T) := by
      rintro x ⟨i, j, hi, hj, hi', hj'⟩
      exact ⟨_, _, fst_mem_of_mem_cpos hi, fst_mem_of_mem_cpos hj,
        (hT i).symm.trans_le (Nat.div_le_div_right hi'), (Nat.div_le_div_right hj').trans_eq (hT j)⟩
    obtain ⟨e1, e2⟩ := blockSite_inj (hK.lt _) (hK.lt _) hxy
    exact Prod.ext (h3 _ _ _ (key _ hx) (key _ hy) e1) (hK.inj e2)
  · change ∃ o, ∀ c, blockSite X Y (site (K.cpos s.circ (K.locE s.circ i) c).1)
      (loc (K.cpos s.circ (K.locE s.circ i) c).2) = o + bs (K.csh s.circ (K.locE s.circ i)) c
    rcases K.locE s.circ i with ⟨j, i⟩ | ⟨k, i⟩
    · obtain ⟨o, ho⟩ := h4 j
      obtain ⟨o', ho'⟩ := hK.gad (s.circ.prog.sh j) i
      refine ⟨(X * o.1, Y * o.2) + o', fun c => ?_⟩
      exact (congrArg (fun q => blockSite X Y q (loc (K.gpos _ i c).2)) (ho _)).trans
        ((blockSite_add X Y _ _ _).trans
          ((congrArg ((X * o.1, Y * o.2) + ·) (ho' c)).trans (add_assoc _ _ _).symm))
    · obtain ⟨o', ho'⟩ := hK.ec i
      refine ⟨blockSite X Y (site k.val.2) o', fun c => ?_⟩
      exact (congrArg (blockSite X Y (site k.val.2)) (ho' c)).trans
        (Prod.ext (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm)

/-- **At every level of the concatenation the sites of the grid hold one system in use at a time**
(Gottesman, Section 15.2.2: the concatenated protocol is self-similar). -/
theorem KSpec.PlacedInTime.towerF [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
    {K : Kit A A W Sc Rb} (hK : K.Placed bs bs X Y loc) (hT : K.InTimeSteps id) {s : KSpec A Out}
    {site : s.B → ℕ × ℕ} (h : s.PlacedInTime bs site) :
    ∀ l, ∃ site, (K.towerF s l).PlacedInTime bs site
  | 0 => ⟨site, h⟩
  | l + 1 => by
    obtain ⟨site, h'⟩ := KSpec.PlacedInTime.towerF hK hT h l
    exact ⟨_, h'.ftSpec hK hT⟩

end Levels

end Kit

end HilbertMB
