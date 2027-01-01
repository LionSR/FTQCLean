/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.PauliDecoding
import QICLean.Circuit.Core.Parallel

/-!
# Four parallel CNOT layers for toric syndrome extraction

The horizontal HGP label is the right endpoint: conventional `H(x,y)` is
`.inl (x+1,y)`; `V(x,y)` is `.inr (x,y)`. The face with lower-left corner `(x,y)`
has HGP label `(x+1,y)`. Stars control their data; faces are targets.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace Toric.Extraction

inductive Direction | east | north | south | west
  deriving DecidableEq, Repr

open Direction

abbrev Anc (L : ℕ) := Site L ⊕ Site L
abbrev Wire (L : ℕ) := Anc L ⊕ Edge L
abbrev Bits (L : ℕ) := Wire L → F2

private def right (L : ℕ) := Equiv.prodCongr (finRotate L) (Equiv.refl (Fin L))
private def up (L : ℕ) := Equiv.prodCongr (Equiv.refl (Fin L)) (finRotate L)

variable {L : ℕ}

private theorem left_pair (i j : Fin L) : (right L).symm (i,j) =
    ((finRotate L).symm i, j) := rfl

private theorem up_pair (i j : Fin L) : up L (i,j) = (i, finRotate L j) := rfl

/-- Each layer is a perfect matching from check ancillas to labelled data edges. -/
def partner : Direction → Anc L ≃ Edge L
  | east => Equiv.sumCongr (right L) (Equiv.refl _)
  | north => (Equiv.sumCongr (Equiv.refl _) (up L)).trans (Equiv.sumComm _ _)
  | south => (Equiv.sumCongr (up L).symm (Equiv.refl _)).trans (Equiv.sumComm _ _)
  | west => Equiv.sumCongr (Equiv.refl _) (right L).symm

/-- Physical clock order of the four disjoint matchings. -/
def Direction.tick : Direction → ℕ
  | east => 0 | north => 1 | south => 2 | west => 3

/-- On every shared edge the star acts first exactly on the west side of the face.
Thus the two shared interactions of the same star and face always have equal precedence,
including on the size-two torus with parallel labelled edges. -/
theorem shared_precedence (hL : 2 ≤ L) (v u : Site L) (ds df : Direction)
    (h : partner ds (.inl v) = partner df (.inr u)) :
    ds.tick < df.tick ↔ finRotate L v.1 = u.1 := by
  have hn (i : Fin L) : finRotate L i ≠ i := by
    have := i.neZero
    simp [finRotate_apply, show L ≠ 1 by omega]
  have hx := congrArg (Sum.elim (Prod.fst : Site L → _) Prod.fst) h
  cases ds <;> cases df <;> first
    | exact False.elim (Sum.inl_ne_inr h)
    | exact False.elim (Sum.inr_ne_inl h)
    | first
      | change finRotate L v.1 = u.1 at hx
        simp [Direction.tick, hx]
      | change v.1 = (finRotate L).symm u.1 at hx
        have he := (finRotate L).eq_symm_apply.mp hx
        simp [Direction.tick, he]
      | change v.1 = u.1 at hx
        rw [hx]
        exact iff_of_false (by decide) (hn _)

/-- Sites of one actual ancilla–data interaction. -/
def cell (d : Direction) (a : Anc L) : Finset (Wire L) := {.inl a, .inr (partner d a)}

/-- Every gate of one matching can run simultaneously. -/
theorem disjoint_cells (d : Direction) {a b : Anc L} (hne : a ≠ b) :
    Disjoint (cell d a) (cell d b) := by
  rw [Finset.disjoint_left]
  rintro (v | q) ha hb <;> simp_all [cell]

def geometry (L : ℕ) : Geometry (Wire L) where
  Cell := Direction × Anc L
  cell p := cell p.1 p.2
  cost _ := 1

private def ancBit (a : Anc L) (c q : F2) : F2 := a.elim (fun _ => c) (fun _ => c + q)
private def dataBit (a : Anc L) (c q : F2) : F2 := a.elim (fun _ => q + c) (fun _ => q)

/-- Basis-label action of a disjoint CNOT matching. -/
def step (d : Direction) (x : Bits L) : Bits L :=
  Sum.elim (fun a => ancBit a (x (.inl a)) (x (.inr (partner d a))))
    (fun q => let a := (partner d).symm q
              dataBit a (x (.inl a)) (x (.inr q)))

/-- Addition to the data from all star controls, in the physical edge order. -/
def starShift (s : Site L → F2) : Edge L → F2 :=
  dualChain (faceBoundary (s ∘ Prod.swap))

theorem starShift_eq_checks (hL : 2 ≤ L) (s : Site L → F2) :
    starShift s = s ᵥ* hgpHX (ringRepCheck L hL) (ringRepCheck L hL) :=
  (vecMul_xChecks_eq_dualFaceBoundary hL s).symm

/-- Domain coordinates for the star ancillas, face ancillas and data, respectively. -/
def pack (s f : Site L → F2) (x : Edge L → F2) : Bits L := Sum.elim (Sum.elim s f) x

private theorem step_east (s f : Site L → F2) (x : Edge L → F2) :
    step east (pack s f x) = pack s (fun u => f u + x (.inr u))
      (Sum.elim (fun q => x (.inl q) + s ((right L).symm q)) (fun q => x (.inr q))) := by
  funext w
  rcases w with (v | v) | (q | q) <;> rfl

private theorem step_north (s f : Site L → F2) (x : Edge L → F2) :
    step north (pack s f x) = pack s (fun u => f u + x (.inl (up L u)))
      (Sum.elim (fun q => x (.inl q)) (fun q => x (.inr q) + s q)) := by
  funext w
  rcases w with (v | v) | (q | q) <;> rfl

private theorem step_south (s f : Site L → F2) (x : Edge L → F2) :
    step south (pack s f x) = pack s (fun u => f u + x (.inl u))
      (Sum.elim (fun q => x (.inl q)) (fun q => x (.inr q) + s (up L q))) := by
  funext w
  rcases w with (v | v) | (q | q) <;> rfl

private theorem step_west (s f : Site L → F2) (x : Edge L → F2) :
    step west (pack s f x) = pack s (fun u => f u + x (.inr ((right L).symm u)))
      (Sum.elim (fun q => x (.inl q) + s q) (fun q => x (.inr q))) := by
  funext w
  rcases w with (v | v) | (q | q) <;> rfl

/-- Every face receives the input data parity. Earlier star controls cancel at that face.
This identity holds on arbitrary coherent basis labels of all three registers. -/
theorem four_steps (s f : Site L → F2) (x : Edge L → F2) :
    step west (step south (step north (step east (pack s f x)))) =
      pack s (f + plaquetteBoundary x) (x + starShift s) := by
  rw [step_east, step_north, step_south, step_west]
  funext w
  rcases w with (⟨i,j⟩ | ⟨i,j⟩) | (⟨i,j⟩ | ⟨i,j⟩) <;>
    dsimp [pack, starShift, dualChain, hgpSwapEquiv, faceBoundary, plaquetteBoundary, boundary] <;>
    simp only [up_pair, left_pair] <;> abel_nf
  simp only [show ∀ t : F2, (2 : ℤ) • t = 0 by decide, zero_add]

abbrev System (L : ℕ) : Wire L → Type := fun _ => F2

private def ancSite (d : Direction) (a : Anc L) : {w // w ∈ cell d a} :=
  ⟨.inl a, by simp [cell]⟩

private def edgeSite (d : Direction) (a : Anc L) : {w // w ∈ cell d a} :=
  ⟨.inr (partner d a), by simp [cell]⟩

/-- Two-site CNOT Kraus operator in the cell's own coordinates. At a star, the ancilla
is the control; at a face it is the target. -/
def cnot (d : Direction) (a : Anc L) :
    KrausGate (cell d a) (System L) (System L) :=
  KrausFamily.single fun y x =>
    let c := ancSite d a
    let q := edgeSite d a
    if y c = ancBit a (x c) (x q) ∧ y q = dataBit a (x c) (x q) then 1 else 0

private def active (L : ℕ) (d : Direction) : Finset (Direction × Anc L) := {d} ×ˢ univ

/-- A genuine parallel QICLean layer, with one two-qubit operator per check ancilla. -/
def layer (L : ℕ) (d : Direction) : Layer (geometry L) KrausGate (System L) (System L) where
  cells := active L d
  pairwiseDisjoint := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj hne
    have hi : i = d := mem_singleton.mp (mem_product.mp hi).1
    have hj : j = d := mem_singleton.mp (mem_product.mp hj).1
    subst i; subst j
    exact disjoint_cells d fun h => hne (Prod.ext rfl h)
  gate b := cnot b.val.1 b.val.2
  onsite _ := KrausFamily.single 1

private theorem covered (d : Direction) (w : Wire L) :
    w ∈ (layer L d).cells.biUnion (geometry L).cell := by
  cases w with
  | inl a =>
    exact mem_biUnion.mpr ⟨(d,a), mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩,
      by simp [geometry, cell]⟩
  | inr q =>
    exact mem_biUnion.mpr ⟨(d,(partner d).symm q),
      mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩,
      by simp [geometry, cell]⟩

private theorem agrees (d : Direction) (x y : Bits L) :
    (∀ a, y (.inl a) = ancBit a (x (.inl a)) (x (.inr (partner d a))) ∧
      y (.inr (partner d a)) = dataBit a (x (.inl a)) (x (.inr (partner d a)))) ↔
    y = step d x := by
  constructor
  · intro h
    funext w
    cases w with
    | inl a => exact (h a).1
    | inr q => simpa [step] using (h ((partner d).symm q)).2
  · rintro rfl a
    simp [step]

/-- Every Kraus matrix of the layer is exactly the permutation matrix for its CNOTs. -/
theorem layer_kraus (d : Direction) (p : (layer L d).Index) (y x : Bits L) :
    (layer L d).kraus KrausGate.ev p y x = if y = step d x then 1 else 0 := by
  rw [Layer.kraus_apply]
  have free : IsEmpty (layer L d).Free := ⟨fun v => v.property (covered d v.val)⟩
  rw [Fintype.prod_empty (ι := (layer L d).Free), mul_one]
  by_cases h : y = step d x
  · rw [ite_eq_left h]
    apply Fintype.prod_eq_one
    rintro ⟨⟨j,a⟩,hj⟩
    have hd : j = d := (mem_singleton.mp (mem_product.mp hj).1)
    subst j
    exact ite_eq_left ((agrees d x y).mpr h a)
  · rw [ite_eq_right h]
    have bad := (agrees d x y).not.mpr h
    push Not at bad
    obtain ⟨a, ha⟩ := bad
    let b : (layer L d).cells := ⟨(d,a), mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩⟩
    apply Finset.prod_eq_zero (mem_univ b)
    change (if _ ∧ _ then (1 : ℂ) else 0) = 0
    apply ite_eq_right
    exact fun H => ha H.1 H.2

/-- Four interaction layers in extraction order. Preparation and readout are separate. -/
def interactions (L : ℕ) : Circuit (geometry L) KrausGate (System L) (System L) :=
  .step (layer L east) fun _ => .step (layer L north) fun _ =>
    .step (layer L south) fun _ => .ofLayer (layer L west)

private theorem mul_step (d : Direction) (p : (layer L d).Index)
    (M : Matrix (Bits L) (Bits L) ℂ) (y x : Bits L) :
    (M * (layer L d).kraus KrausGate.ev p) y x = M y (step d x) := by
  simp [Matrix.mul_apply, layer_kraus, mul_ite]

/-- Exact interaction amplitude on any input and output basis configurations. -/
theorem interactions_kraus (p : (interactions L).Index) (s f : Site L → F2)
    (x : Edge L → F2) (y : Bits L) :
    (interactions L).kraus KrausGate.ev p y (pack s f x) =
      if y = pack s (f + plaquetteBoundary x) (x + starShift s) then 1 else 0 := by
  obtain ⟨pe, pn, ps, pw⟩ := p
  change (((((1 : Matrix (Bits L) (Bits L) ℂ) * (layer L west).kraus KrausGate.ev pw.1) *
    (layer L south).kraus KrausGate.ev ps) * (layer L north).kraus KrausGate.ev pn) *
    (layer L east).kraus KrausGate.ev pe) y (pack s f x) = _
  rw [Matrix.one_mul, mul_step, mul_step, mul_step, layer_kraus, four_steps]

end Toric.Extraction
