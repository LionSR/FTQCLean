/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.FieldGates
import FTQCLean.FT.AharonovBenOr.Network.Induction.RegisterPrograms

/-!
# Primitive programs on addressed registers

Addressed gates, arithmetic schedules, reversible lookup tables, and work registers that are
allocated and returned.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p

/-!
## Primitive programs on the polynomial alphabet

Input and output layouts expose the actual field elements on
each port. The order of the controlled sum and the sign of the
Fourier transform are fixed by their action on basis vectors.
-/

section

abbrev cell (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) (ZMod q) :=
  Layout.atom (fieldPorts q)

abbrev vacuum (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) Unit :=
  Layout.nil (fieldPorts q)

abbrev registers (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    Layout (fieldPorts q) (I → ZMod q) := Layout.word (fieldPorts q) I

abbrev twoCells (q : ℕ) [Fact q.Prime] : Layout (fieldPorts q) (ZMod q × ZMod q) :=
  ⟨two, twoBasis (fieldPorts q)⟩

abbrev threeCells (q : ℕ) [Fact q.Prime] :
    Layout (fieldPorts q) ((ZMod q × ZMod q) × ZMod q) := ⟨three, tripleBasis q⟩

local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p

def single (g : FieldGate p false) : Program G₁ C₁ C₁ :=
  Program.vertex (G := G₁) (Sum.inl ⟨_, g⟩) (cell p).unpack (cell p).unpack

def double (g : FieldGate p true) : Program G₁ (twoCells p) (twoCells p) :=
  Program.vertex (G := G₁) (Sum.inl ⟨_, g⟩) (twoCells p).unpack (twoCells p).unpack

def multiply (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (threeCells q) (threeCells q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.toffoli)
    (threeCells q).unpack (threeCells q).unpack

def fourier (a : κˣ) : Program G₁ C₁ C₁ :=
  Program.vertex (G := G₁) (Sum.inr (Extra.fourier a)) (cell p).unpack (cell p).unpack

def blank (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (vacuum q) (cell q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.blank)
    (vacuum q).unpack (cell q).unpack

def drop (q : ℕ) [Fact q.Prime] :
    Program (polynomialAlphabet q) (cell q) (vacuum q) :=
  Program.vertex (G := polynomialAlphabet q) (Sum.inr Extra.discard)
    (cell q).unpack (vacuum q).unpack

theorem single_matrix (g : FieldGate p false) :
    (single g).Exact (g.matrix.submatrix (cell p).unpack.symm (cell p).unpack.symm) :=
  Program.vertex_exact (G := G₁) (Sum.inl ⟨_, g⟩) _ _ _ rfl

theorem double_matrix (g : FieldGate p true) :
    (double g).Exact (g.matrix.submatrix (twoCells p).unpack.symm (twoCells p).unpack.symm) :=
  Program.vertex_exact (G := G₁) (Sum.inl ⟨_, g⟩) _ _ _ rfl

theorem idle_matrix : (single (.idle : FieldGate p false)).Exact 1 := by
  intro T h
  rw [single_matrix _ T h]
  exact Matrix.submatrix_one_equiv (cell p).unpack.symm

theorem shift_matrix (a : κ) :
    (single (.shift a)).Exact (forwardMatrix (Equiv.addRight a)) :=
  fun T h => (single_matrix _ T h).trans (Program.exposed_perm (cell p).unpack _)

theorem sum_matrix : (double (.plus : FieldGate p true)).Exact
    (forwardMatrix (controlledAdd (id : κ → κ))) :=
  fun T h => (double_matrix _ T h).trans (Program.exposed_perm (twoCells p).unpack _)

theorem multiply_matrix :
    (multiply p).Exact (forwardMatrix (controlledAdd (fun x : κ × κ => x.1 * x.2))) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr Extra.toffoli)
    (threeCells p).unpack (threeCells p).unpack (forwardMatrix (productShift p)) rfl
  exact (he T h).trans (Program.exposed_perm (threeCells p).unpack _)

theorem fourier_matrix (a : κˣ) : (fourier a).Exact (weightedFourier p a) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr (Extra.fourier a))
    (cell p).unpack (cell p).unpack (rotation a) rfl
  rw [he _ h]
  rfl

theorem blank_matrix :
    (blank p).Exact (Matrix.of fun (i : κ) (_ : Unit) => if i = 0 then 1 else 0) := by
  intro T h
  have he := Program.vertex_exact (G := G₁) (Sum.inr Extra.blank)
    (vacuum p).unpack (cell p).unpack (loadWord (A := one) (Q := Σp) (fun _ => (0 : κ))) rfl
  rw [he _ h]
  ext x y
  change (if (fun _ : Unit => x) = (fun _ => (0 : κ)) then (1 : ℂ) else 0) = _
  simp [funext_iff]

theorem drop_matrix {T : Matrix Unit κ ℂ} (h : (drop p).act 0 T) :
    ∃ y, T = Matrix.of (fun _ j => if y = j then 1 else 0) := by
  obtain ⟨i, rfl⟩ := Program.vertex_act (G := G₁) (Sum.inr Extra.discard)
    (cell p).unpack (vacuum p).unpack h
  let y : Unit → κ := i
  refine ⟨y (), ?_⟩
  ext x j
  change (if y = (fun _ => j) then (1 : ℂ) else 0) = _
  have he : y = (fun _ => j) ↔ y () = j :=
    ⟨fun hv => congrFun hv (), fun hv => funext fun _ => hv⟩
  simp only [he, Matrix.of_apply]

end

section

local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## A complete tick on a register

Every letter of a nonempty register receives a separate occurrence,
including the waits used to align clean reversible computations. An
allocation uses independent blank vertices and a discard uses one
trace per letter.
-/

section

class Occupied (L : Layout Σp X) : Prop where
  site : Nonempty L.ports

instance : Occupied (cell p) := ⟨⟨()⟩⟩

instance : Occupied (twoCells p) := ⟨⟨none⟩⟩

instance : Occupied (threeCells p) := ⟨⟨Sum.inr ()⟩⟩

instance [Fintype I] [DecidableEq I] [Nonempty I] : Occupied (registers p I) :=
  ⟨inferInstanceAs (Nonempty I)⟩

instance {L : Layout Σp X} {M : Layout Σp Y} [Occupied L] : Occupied (L.pair M) where
  site := (Occupied.site (L := L)).map Sum.inl

instance [Fintype I] [DecidableEq I] [Nonempty I] {L : Layout Σp X}
    [Occupied L] : Occupied (L.many I) where
  site := (Occupied.site (L := L)).map (fun x => (x, Classical.arbitrary I))

def flatten (L : Layout Σp X) : Wiring L ((cell p).many L.ports) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := L.unpack.symm
  law _ _ := rfl

def nilView (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (vacuum p) ((vacuum p).many I) := Wiring.noWires _ _

def origin (L : Layout Σp X) : X := L.unpack fun _ => (0 : κ)

def freshState [DecidableEq X] (x : X) : Matrix X Unit ℂ :=
  Matrix.of fun i _ => if i = x then 1 else 0

def report [DecidableEq X] (x : X) : Matrix Unit X ℂ :=
  Matrix.of fun _ j => if x = j then 1 else 0

variable (L : Layout (fieldPorts p) X) [Occupied L]

def broadcast {M : Layout Σp Y} {N : Layout Σp Z} (u : Program G₁ M N) :
    Program.Batch (fun _ : L.ports => u) u.time :=
  letI := Occupied.site (L := L)
  Program.Batch.assemble _ (fun _ => rfl)

def hold : Program G₁ L L :=
  (broadcast L (single .idle)).program.route (flatten L) (flatten L)

def load : Program G₁ ∅ₚ L :=
  (broadcast L (blank p)).program.route (nilView p L.ports) (flatten L)

def unload : Program G₁ L ∅ₚ :=
  (broadcast L (drop p)).program.route (flatten L) (nilView p L.ports)

theorem hold_time : (hold L).time = 1 := (broadcast L (single .idle)).time

theorem load_time : (load L).time = 1 := (broadcast L (blank p)).time

theorem unload_time : (unload L).time = 1 := (broadcast L (drop p)).time

theorem hold_exact [DecidableEq X] : (hold L).Exact 1 := by
  intro T h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast L (single .idle)).exact_all (fun _ => idle_matrix) _ ha,
    Matrix.piKron_one, Matrix.submatrix_one_equiv]

end

/-!
## Blank columns, discarded rows and charged delays

The proof keeps all discarded basis indices. A clean uncomputation
therefore contributes its zero column on every nonzero transcript.
-/

section

theorem delta_product [Fintype I] [DecidableEq X] (x y : I → X) :
    (∏ i, if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable (L : Layout (fieldPorts p) X) [Occupied L] [DecidableEq X]

theorem load_exact : (load L).Exact (freshState (origin L)) := by
  intro T h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast L (blank p)).exact_all (fun _ => blank_matrix) _ ha]
  ext x y
  change (∏ i, if (flatten L).basis x i = 0 then (1 : ℂ) else 0) = _
  have he : (flatten L).basis x = (fun _ => (0 : κ)) ↔ x = origin L :=
    L.unpack.symm_apply_eq
  rw [delta_product ((flatten L).basis x) (fun _ => 0)]
  simp only [he, freshState, Matrix.of_apply]

theorem unload_row {T : Matrix Unit X ℂ} (h : (unload L).act 0 T) :
    ∃ x, T = report x := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, hb, rfl⟩ := (broadcast L (drop p)).quiet ha
  choose y hy using fun i => drop_matrix (hb i)
  refine ⟨L.unpack y, ?_⟩
  ext x j
  rw [Matrix.submatrix_apply, Matrix.piKron_apply]
  simp only [hy, Matrix.of_apply, delta_product, report]
  change (if y = (flatten L).basis j then (1 : ℂ) else 0) =
    if L.unpack y = j then 1 else 0
  have he : y = (flatten L).basis j ↔ L.unpack y = j := L.unpack.eq_symm_apply
  simp only [he]

def extraWait {M : Layout Σp X} [Occupied M] {N : Layout Σp Y}
    (u : Program G₁ N M) : ℕ → Program G₁ N M
  | 0 => u
  | n+1 => (extraWait u n).seq (hold M)

variable {L} {M : Layout (fieldPorts p) Y} (u : Program (polynomialAlphabet p) M L)

omit [DecidableEq X] in
theorem wait_time (n : ℕ) : (extraWait u n).time = u.time + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extraWait, Program.seq_time, ih, hold_time, Nat.add_assoc]

omit [DecidableEq X] in
theorem wait_exact {T : Matrix X Y ℂ} (h : u.Exact T) (n : ℕ) :
    (extraWait u n).Exact T := by
  let := Fintype.ofEquiv _ L.unpack
  let := L.unpack.symm.decidableEq
  induction n with
  | zero => exact h
  | succ n ih =>
    have hs := ih.seq (hold_exact L)
    rw [Matrix.one_mul] at hs
    exact hs

omit [DecidableEq X] in
theorem wait_line {T : Matrix X Y ℂ} (h : u.Line T) (n : ℕ) :
    (extraWait u n).Line T := by
  let := Fintype.ofEquiv _ L.unpack
  let := L.unpack.symm.decidableEq
  induction n with
  | zero => exact h
  | succ n ih =>
    have hs := ih.seq (hold_exact L).line
    rw [Matrix.one_mul] at hs
    exact hs

end

/-!
## Isolating addressed primitive gates

A selected one-, two- or three-port gate runs concurrently with
independent idle occurrences on the entire complement.
-/

section

variable [Fintype I] [DecidableEq I] {L : Layout (fieldPorts p) X}

abbrev Unused (e : L.ports ↪ I) := {i : I // i ∉ Set.range e}

local instance decRange (e : L.ports ↪ I) : DecidablePred (· ∈ Set.range e) :=
  fun i => inferInstanceAs (Decidable (∃ x, e x = i))

def joinPorts (e : L.ports ↪ I) : L.ports ⊕ Unused e ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

omit [DecidableEq I] in
theorem unused (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    Nonempty (Unused e) := by
  by_contra hn
  apply h.not_ge
  apply Fintype.card_le_of_surjective e
  intro i
  exact by_contra fun hi => hn ⟨⟨i, hi⟩⟩

def focus (e : L.ports ↪ I) : Wiring (Wₚ I) (L.pair (Wₚ (Unused e))) where
  ports := joinPorts e
  basis := (Equiv.arrowCongr (joinPorts e).symm (Equiv.refl κ)).trans
    (L.pair (Wₚ (Unused e))).unpack
  law x i := (congrFun ((L.pair (Wₚ (Unused e))).unpack.symm_apply_apply
    (fun j => x (joinPorts e j))) i).symm

theorem focus_basis (e : L.ports ↪ I) (x : I → κ) :
    (focus e).basis x = (L.unpack fun i => x (e i), fun i => x i.val) := rfl

def addressed (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    Program G₁ (Wₚ I) (Wₚ I) :=
  letI := unused e h
  (u.par (hold (Wₚ (Unused e))) (hu.trans (hold_time _).symm)).route (focus e) (focus e)

theorem fwd [DecidableEq X] (u : Equiv.Perm X) (x y : X) :
    forwardMatrix u x y = if x = u y then 1 else 0 := by
  simp only [forward_entry, u.symm_apply_eq]

theorem addressed_exact [DecidableEq X] (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I)
    (a : Equiv.Perm X) (b : Equiv.Perm (I → κ)) (ha : u.Exact (forwardMatrix a))
    (hb : ∀ x, (focus e).basis (b x) =
      (a ((focus e).basis x).1, ((focus e).basis x).2)) :
    (addressed u hu e h).Exact (forwardMatrix b) := by
  have := unused e h
  intro T ht
  obtain ⟨A, he, rfl⟩ := Program.route_act ht
  rw [ha.par (hold_exact _) _ _ he]
  ext x y
  have iffxy := (show (focus e).basis x = (focus e).basis (b y) ↔ x = b y from
    (focus e).basis.injective.eq_iff)
  rw [hb, Prod.ext_iff] at iffxy
  simp [Matrix.kroneckerMap_apply, fwd, Matrix.one_apply, ← iffxy, ite_and]
  split_ifs <;> rfl

end

/-!
## Matrix algebra of reversible tables

An arbitrary basis map has one unit entry in each column.
When it is a permutation it implements the forward reversible operator.
-/

def columnsOf [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem post_map [Fintype Y] [DecidableEq Y] (T : Matrix Z Y ℂ) (f : X → Y) (z : Z) (x : X) :
    (T * columnsOf f) z x = T z (f x) := by
  simp [Matrix.mul_apply, columnsOf]

theorem pre_map [Fintype X] [DecidableEq X] (f : Equiv.Perm X) (T : Matrix X Y ℂ)
    (x : X) (y : Y) :
    (forwardMatrix f * T) x y = T (f.symm x) y := by
  simp [Matrix.mul_apply, forward_entry]

theorem forward_columns [DecidableEq X] (f : Equiv.Perm X) :
    forwardMatrix f = columnsOf f := by
  ext x y
  exact fwd f x y

theorem post_perm [Fintype Y] [DecidableEq Y] (T : Matrix Z Y ℂ) (f : Equiv.Perm Y)
    (z : Z) (x : Y) : (T * forwardMatrix f) z x = T z (f x) := by
  rw [forward_columns, post_map]

theorem perm_seq [Fintype X] [DecidableEq X] (f g : Equiv.Perm X) :
    forwardMatrix g * forwardMatrix f = forwardMatrix (f.trans g) := by
  ext x y
  rw [post_perm, fwd, fwd]
  rfl

theorem perm_id [DecidableEq X] : forwardMatrix (Equiv.refl X) = 1 := by
  ext x y
  rw [fwd, Matrix.one_apply]
  rfl

theorem perm_view [DecidableEq X] [DecidableEq Y] (w : X ≃ Y)
    (a : Equiv.Perm X) (b : Equiv.Perm Y) (h : ∀ x, b (w x) = w (a x)) :
    (forwardMatrix b).submatrix w w = forwardMatrix a := by
  ext x y
  rw [Matrix.submatrix_apply, fwd, fwd, h]
  simp only [w.injective.eq_iff]

theorem routed_perm {L : Layout Σp X} {M : Layout Σp Y} [DecidableEq X] [DecidableEq Y]
    (w : Wiring L M) {u : Program G₁ M M} (a : Equiv.Perm X) {b : Equiv.Perm Y}
    (hu : u.Line (forwardMatrix b)) (h : ∀ x, b (w.basis x) = w.basis (a x)) :
    (u.route w w).Line (forwardMatrix a) := by
  have hp := hu.route w w
  rwa [perm_view w.basis a b h] at hp

/-!
## Allocate and return private workspace

The output map is resolved by the actual record on discarded wires.
If the workspace is restored, only the all-zero record contributes.
-/

section

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M]

def allocate : Program G₁ L (L.pair M) :=
  ((hold L).par (load M) ((hold_time L).trans (load_time M).symm)).route
    (Wiring.addRight L) (Wiring.refl _)

def release : Program G₁ (L.pair M) L :=
  ((hold L).par (unload M) ((hold_time L).trans (unload_time M).symm)).route
    (Wiring.refl _) (Wiring.addRight L)

theorem allocate_time : (allocate L M).time = 1 := by
  rw [allocate, Program.route_time, Program.par_time, hold_time]

theorem release_time : (release L M).time = 1 := by
  rw [release, Program.route_time, Program.par_time, hold_time]

variable [DecidableEq X] [DecidableEq Y]

def selectRow (X : Type) [DecidableEq X] (y : Y) : Matrix X (X × Y) ℂ :=
  Matrix.of fun x z => if x = z.1 ∧ y = z.2 then 1 else 0

theorem allocate_matrix :
    (allocate L M).Exact (columnsOf fun x => (x, origin M)) := by
  intro T ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [(hold_exact L).par (load_exact M) _ _ ha]
  ext z x
  change ((1 : Matrix X X ℂ) z.1 x) * freshState (origin M) z.2 () = _
  simp [Matrix.one_apply, freshState, columnsOf, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem release_matrix {T : Matrix X (X × Y) ℂ} (h : (release L M).act 0 T) :
    ∃ y, T = selectRow X y := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, C, hb, hc, rfl⟩ := Program.par_clean ha
  obtain ⟨y, rfl⟩ := unload_row _ hc
  rw [hold_exact _ _ hb]
  refine ⟨y, ?_⟩
  ext x z
  change ((1 : Matrix X X ℂ) x z.1) * report y () z.2 = _
  simp [Matrix.one_apply, report, selectRow, ite_and]
  split_ifs <;> rfl

variable {L M}

def scratch (U : Program G₁ (L.pair M) (L.pair M)) : Program G₁ L L :=
  ((allocate L M).seq U).seq (release L M)

omit [DecidableEq X] [DecidableEq Y] in
theorem scratch_time (U : Program G₁ (L.pair M) (L.pair M)) :
    (scratch U).time = U.time + 2 := by
  rw [scratch, Program.seq_time, Program.seq_time, allocate_time, release_time]
  omega

theorem scratch_perm
    {U : Program G₁ (L.pair M) (L.pair M)} {u : Equiv.Perm (X × Y)}
    (h : U.Line (forwardMatrix u)) (a : Equiv.Perm X)
    (ha : ∀ x, u (x, origin M) = (a x, origin M)) :
    (scratch U).Line (forwardMatrix a) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  intro T ht
  obtain ⟨A, B, he, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨w, rfl⟩ := ((allocate_matrix L M).line.seq h) A he
  obtain ⟨y, rfl⟩ := release_matrix L M hb
  rw [Matrix.mul_smul, ← Matrix.mul_assoc]
  refine ⟨w * if y = origin M then 1 else 0, ?_⟩
  ext z x
  simp only [Matrix.smul_apply, post_map, post_perm, ha, selectRow, Matrix.of_apply,
    smul_eq_mul, fwd]
  split_ifs <;> simp_all

end

/-!
## A paid tick for each addressed feedback operation

Only the target of the addressed gate changes in the clean branch.
The remaining ports are controlled or explicitly delayed.
-/

section

def pin (i : I) : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩

def pinTwo (i j : I) (h : i ≠ j) : Option Unit ↪ I where
  toFun := doublet i j
  inj' a b := by cases a <;> cases b <;> simp [doublet, h, h.symm]

def pinThree (i j k : I) (h : i ≠ j) (u : i ≠ k) (v : j ≠ k) :
    (Option Unit ⊕ Unit) ↪ I where
  toFun := Sum.elim (doublet i j) fun _ => k
  inj' := by
    rintro ((_ | _) | _) ((_ | _) | _) <;>
      intro he <;> first | rfl | exact (h he).elim | exact (u he).elim | exact (v he).elim |
        exact (h.symm he).elim | exact (u.symm he).elim | exact (v.symm he).elim

variable [Fintype I] [DecidableEq I] {L : Layout (fieldPorts p) X}

theorem untouched (e : L.ports ↪ I) (g : FeedbackGate I p) (ht : g.target ∈ Set.range e)
    (x : I → κ) : ((focus e).basis (g.perm x)).2 = ((focus e).basis x).2 := by
  funext i
  have hi : i.val ≠ g.target := fun h => i.property (h.symm ▸ ht)
  change g.perm x i.val = x i.val
  simp [hi]

def tick (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) : Program G₁ (Wₚ I) (Wₚ I) :=
  match g with
  | .shift t a => addressed (single (.shift a)) rfl (pin t) (by
      exact lt_of_lt_of_le (show Fintype.card Unit < 4 by decide) h)
  | .sum c t d => addressed (double .plus) rfl (pinTwo c t d) (by
      exact lt_of_lt_of_le (show Fintype.card (Option Unit) < 4 by decide) h)
  | .multiplyAdd l r t u v w =>
    addressed (multiply p) rfl (pinThree l r t u v w) (by
      exact lt_of_lt_of_le (show Fintype.card (Option Unit ⊕ Unit) < 4 by decide) h)

theorem addressed_time (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    (addressed u hu e h).time = 1 := by
  unfold addressed
  rw [Program.route_time, Program.par_time, hu]

theorem tick_time (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) :
    (tick h g).time = 1 := by
  cases g <;> simp only [tick, addressed, Program.route_time, Program.par_time] <;> rfl

theorem tick_exact (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) :
    (tick h g).Exact (forwardMatrix g.perm) := by
  cases g with
  | shift t a =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card Unit < 4 by decide) h) _ _ (shift_matrix _)
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨(), rfl⟩
    change Function.update x t (x t + a) t = x t + a
    rw [Function.update_self]
  | sum c t d =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card (Option Unit) < 4 by decide) h) _ _ sum_matrix
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨some (), rfl⟩
    let y := Function.update x t (x t + x c)
    change (y c, y t) = (x c, x t + x c)
    simp [y, d]
  | multiplyAdd l r t u v w =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card (Option Unit ⊕ Unit) < 4 by decide) h) _ _ multiply_matrix
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨Sum.inr (), rfl⟩
    let y := Function.update x t (x t + x l * x r)
    change ((y l, y r), y t) = ((x l, x r), x t + x l * x r)
    simp [y, v, w]

end

section

open FeedbackGate FeedbackCircuit

/-!
## Timed sequential evaluation of an arithmetic schedule

A final delay is included even if the gate list is empty.
-/

section

variable [Fintype I] [DecidableEq I]

def linearize (L : Layout Σp X) (e : I ≃ L.ports) : Wiring L (Wₚ I) where
  ports := e
  basis := L.unpack.symm.trans (Equiv.arrowCongr e.symm (Equiv.refl κ))
  law _ _ := rfl

def listProgram [Nonempty I] (h : 4 ≤ Fintype.card I) :
    List (FeedbackGate I p) → Program G₁ (Wₚ I) (Wₚ I)
  | [] => hold _
  | g :: gs => (tick h g).seq (listProgram h gs)

theorem list_time [Nonempty I] (h : 4 ≤ Fintype.card I) (gs : List (FeedbackGate I p)) :
    (listProgram h gs).time = gs.length + 1 := by
  induction gs with
  | nil => exact hold_time _
  | cons g gs ih =>
    rw [listProgram, Program.seq_time, tick_time, ih, List.length_cons]
    omega

theorem list_exact [Nonempty I] (h : 4 ≤ Fintype.card I) (gs : List (FeedbackGate I p)) :
    (listProgram h gs).Exact (forwardMatrix (schedulePerm gs)) := by
  induction gs with
  | nil =>
    rw [listProgram, schedulePerm, perm_id]
    exact hold_exact _
  | cons g gs ih =>
    have hs := (tick_exact h g).seq ih
    rw [perm_seq] at hs
    exact hs

abbrev Aux (n : ℕ) := Fin (n + 1) ⊕ Fin 2

abbrev tableLayout (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  ((registers q I).pair (registers q I)).pair (registers q (Aux n))

def packTable (q : ℕ) [Fact q.Prime] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Wiring (tableLayout q I n) (registers q (Site I n)) :=
  linearize _ (Site.address.trans (Equiv.sumAssoc I I (Aux n)).symm)

theorem table_zero (n : ℕ) (x y : I → κ) :
    (packTable p I n).basis ((x, y), origin (Wₚ (Aux n))) = clean x y := by
  funext i
  cases i <;> rfl

instance {n : ℕ} : Nonempty (Site I n) := ⟨.factor⟩

omit [DecidableEq I] in
theorem table_room [Nonempty I] (n : ℕ) : 4 ≤ Fintype.card (Site I n) := by
  rw [Site.card]
  have := Fintype.card_pos (α := I)
  omega

end

/-!
## Physical lookup and uncomputation

For an arbitrary field-valued table the compiler allocates all prefix
products, performs the addressed schedule and releases the zeroed
workspace. The resulting Kraus maps are scalar multiples of a single
permutation on the data and its control.
-/

section

def translate [AddGroup Y] (f : X → Y) : Equiv.Perm (Y × X) where
  toFun x := (x.1 + f x.2, x.2)
  invFun x := (x.1 - f x.2, x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl

theorem scratch_view {L : Layout Σp X} {M : Layout Σp Y} {N : Layout Σp Z}
    [Occupied L] [Occupied M] [DecidableEq X] [DecidableEq Z]
    (w : Wiring (L.pair M) N) {u : Program G₁ N N} (a : Equiv.Perm X) {b : Equiv.Perm Z}
    (hu : u.Line (forwardMatrix b))
    (h : ∀ x, b (w.basis (x, origin M)) = w.basis (a x, origin M)) :
    (scratch (u.route w w)).Line (forwardMatrix a) := by
  let := M.unpack.symm.decidableEq
  let c := w.basis.trans (b.trans w.basis.symm)
  apply scratch_perm (routed_perm w c hu _) a
  · intro x
    change w.basis.symm (b (w.basis (x, origin M))) = _
    rw [h, Equiv.symm_apply_apply]
  · intro x
    exact (w.basis.apply_symm_apply _).symm

variable [Fintype I] [DecidableEq I] [Nonempty I]

local notation "R" => registers p I

def table (f : (I → κ) → (I → κ)) : Program G₁ ((registers p I).pair R) ((registers p I).pair R) :=
  let w := packTable p I (factorCount I p)
  scratch (L := (registers p I).pair (registers p I))
    (M := Wₚ (Aux (factorCount I p)))
    ((listProgram (table_room _) (tableSchedule f)).route w w)

theorem table_line (f : (I → κ) → (I → κ)) :
    (table f).Line (forwardMatrix (translate f)) := by
  apply scratch_view (L := (registers p I).pair (registers p I))
    (M := Wₚ (Aux (factorCount I p))) (packTable p I _) _ (list_exact _ _).line
  rintro ⟨x, y⟩
  let n := factorCount I p
  change schedulePerm (tableSchedule f) ((packTable p I n).basis
    ((x, y), origin (Wₚ (Aux n)))) = (packTable p I n).basis
      ((x + f y, y), origin (Wₚ (Aux n)))
  rw [table_zero, tableSchedule_apply, table_zero]

theorem table_time (f : (I → κ) → (I → κ)) :
    (table f).time = (tableSchedule f).length + 3 := by
  unfold table
  rw [scratch_time, Program.route_time, list_time]

end

end

/-!
## A physical compiler for private reversible control

Two evaluations suffice for any permutation. The first computes the
new word. The second subtracts the inverse at this word to erase the
original, so the final trace reveals no information.
-/

section

theorem cross_perm {L : Layout Σp X} {M : Layout Σp Y}
    [DecidableEq X] [DecidableEq Y]
    (i o : Wiring L M) {u : Program G₁ M M} (a : Equiv.Perm X) {b : Equiv.Perm Y}
    (hu : u.Line (forwardMatrix b)) (h : ∀ x, b (i.basis x) = o.basis (a x)) :
    (u.route i o).Line (forwardMatrix a) := by
  have he : (forwardMatrix b).submatrix o.basis i.basis = forwardMatrix a := by
    ext x y
    rw [Matrix.submatrix_apply, fwd, fwd, h]
    simp only [o.basis.injective.eq_iff]
  rw [← he]
  exact hu.route i o

variable [Fintype I] [DecidableEq I] [Nonempty I]

def reversibleWord (e : Equiv.Perm (I → κ)) : Program G₁ (Wₚ I) (Wₚ I) :=
  let swap := Wiring.flip (Wₚ I) (Wₚ I)
  scratch (((table e).route swap (Wiring.refl _)).seq
    ((table (fun x => -e.symm x)).route swap swap))

theorem reversible_word (e : Equiv.Perm (I → κ)) :
    (reversibleWord e).Line (forwardMatrix e) := by
  let swap := Wiring.flip (Wₚ I) (Wₚ I)
  let a := (Equiv.prodComm _ _).trans (translate e)
  let b := controlledAdd (fun x => -e.symm x)
  have hp := cross_perm swap (Wiring.refl _) a (table_line e) (fun _ => rfl)
  have hq := routed_perm swap b (table_line fun x => -e.symm x) (fun _ => rfl)
  have hs := hp.seq hq
  rw [perm_seq] at hs
  apply scratch_perm hs
  intro x
  change ((0 : I → κ) + e x, x + -e.symm (0 + e x)) = (e x, 0)
  simp

def reversible (L : Layout Σp X) [Occupied L] (e : Equiv.Perm X) :
    Program G₁ L L :=
  letI := Occupied.site (L := L)
  let w := linearize L (Equiv.refl _)
  (reversibleWord (w.basis.symm.trans (e.trans w.basis))).route w w

theorem reversible_line (L : Layout Σp X) [Occupied L] [DecidableEq X]
    (e : Equiv.Perm X) : (reversible L e).Line (forwardMatrix e) := by
  have := Occupied.site (L := L)
  let w := linearize L (Equiv.refl _)
  apply routed_perm w _ (reversible_word (w.basis.symm.trans (e.trans w.basis)))
  intro x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine
