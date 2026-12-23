/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSpread

/-!
# Programs on typed registers

Register layouts, timed programs on them, parallel batches, and the operators of runs with at most
one fault.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

/-!
## Typed register interfaces for flat physical programs

Each layout presents a register as the full computational basis on
a finite set of physical wires. The program carries an ordinary net
over the original alphabet and a proof of synchronization.
-/

structure Layout (Q : Ports) (X : Type) where
  ports : Ports
  unpack : Wire ports Q ≃ X

namespace Layout

def word (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] : Layout Q (I → Q) :=
  ⟨Ports.of I, Equiv.refl _⟩

def atom (Q : Ports) : Layout Q Q := ⟨one, oneBasis Q⟩

def nil (Q : Ports) : Layout Q Unit where
  ports := start
  unpack := ⟨fun _ => (), fun _ x => Empty.elim x,
    fun _ => funext fun i => Empty.elim i, fun _ => rfl⟩

def pair (L : Layout Q X) (R : Layout Q Y) : Layout Q (X × Y) :=
  ⟨side L.ports R.ports, (split _ _ _).trans (L.unpack.prodCongr R.unpack)⟩

def many (I : Type) [Fintype I] [DecidableEq I] (L : Layout Q X) : Layout Q (I → X) :=
  ⟨grid L.ports (Ports.of I),
    (columns _ _ _).trans (Equiv.piCongrRight fun _ : I => L.unpack)⟩

end Layout

structure Program (G : Alphabet Q) {X Y : Type} (L : Layout Q X) (R : Layout Q Y) where
  net : Script G L.ports R.ports
  timed : net.Timed

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

def act (P : Program G L M) (a : ℕ) (T : Matrix Y X ℂ) : Prop :=
  ∃ t, Branch P.net a t ∧ T = t.submatrix M.unpack.symm L.unpack.symm

def time (P : Program G L M) : ℕ := P.net.ticks

def size (P : Program G L M) : ℕ := P.net.events.length

def space (P : Program G L M) : ℕ := P.net.space

def Exact (P : Program G L M) (V : Matrix Y X ℂ) : Prop :=
  ∀ T, P.act 0 T → T = V

def Line (P : Program G L M) (V : Matrix Y X ℂ) : Prop :=
  ∀ T, P.act 0 T → ∃ z : ℂ, T = z • V

theorem Exact.line {P : Program G L M} {V : Matrix Y X ℂ} (h : P.Exact V) :
    P.Line V := fun T ht => ⟨1, (h T ht).trans (one_smul _ _).symm⟩

def seq (P : Program G L M) (R : Program G M N) : Program G L N :=
  ⟨P.net.thenDo R.net, P.timed, R.timed⟩

theorem seq_time (P : Program G L M) (R : Program G M N) :
    (P.seq R).time = P.time + R.time := rfl

def par (P : Program G L M) (R : Program G U V) (h : P.time = R.time) :
    Program G (L.pair U) (M.pair V) :=
  ⟨P.net.both R.net, P.timed, R.timed, h⟩

theorem par_time (P : Program G L M) (R : Program G U V) (h : P.time = R.time) :
    (P.par R h).time = P.time :=
  show max P.time R.time = P.time by rw [h, max_self]

theorem seq_act [Fintype Y] {P : Program G L M} {R : Program G M N}
    {k : ℕ} {F : Matrix Z X ℂ} (h : (P.seq R).act k F) :
    ∃ a b A B, a + b = k ∧ P.act a A ∧ R.act b B ∧ F = B * A := by
  obtain ⟨t, ht, rfl⟩ := h
  change Branch (P.net.thenDo R.net) _ _ at ht
  rw [Branch] at ht
  obtain ⟨_, _, _, _, rfl, ha, hb, rfl⟩ := ht
  refine ⟨_, _, _, _, rfl, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ?_⟩
  rw [Matrix.submatrix_mul_equiv]

theorem par_act {P : Program G L M} {R : Program G U V}
    {e : P.time = R.time} {k : ℕ} {F : Matrix (Y × W) (X × T) ℂ}
    (h : (P.par R e).act k F) :
    ∃ a b A B, a + b = k ∧ P.act a A ∧ R.act b B ∧ F = A ⊗ₖ B := by
  obtain ⟨t, ht, rfl⟩ := h
  change ∃ a b A B, a + b = k ∧ Branch P.net a A ∧ Branch R.net b B ∧
    t = beside A B at ht
  obtain ⟨_, _, _, _, rfl, ha, hb, rfl⟩ := ht
  refine ⟨_, _, _, _, rfl, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ?_⟩
  rfl

end Program

/-!
## Clean and single-fault branch rules for register programs

Clean programs may have multiple proportional Kraus operators, as
when zero work wires are discarded at the end. Their common scalar
does not have to be fixed in advance.
-/

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

theorem seq_clean [Fintype Y] {P : Program G L M} {R : Program G M N}
    {F : Matrix Z X ℂ} (h : (P.seq R).act 0 F) :
    ∃ A B, P.act 0 A ∧ R.act 0 B ∧ F = B * A := by
  obtain ⟨a, b, A, B, e, ha, hb, rfl⟩ := seq_act h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  exact ⟨_, _, ha, hb, rfl⟩

theorem par_clean {P : Program G L M} {R : Program G U V}
    {e : P.time = R.time} {F : Matrix (Y × W) (X × T) ℂ}
    (h : (P.par R e).act 0 F) :
    ∃ A B, P.act 0 A ∧ R.act 0 B ∧ F = A ⊗ₖ B := by
  obtain ⟨a, b, A, B, hc, ha, hb, rfl⟩ := par_act h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hc
  exact ⟨_, _, ha, hb, rfl⟩

theorem Exact.seq [Fintype Y] {P : Program G L M} {R : Program G M N}
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ} (ha : P.Exact A) (hb : R.Exact B) :
    (P.seq R).Exact (B * A) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := seq_clean h
  rw [ha _ ea, hb _ eb]

theorem Line.seq [Fintype Y] {P : Program G L M} {R : Program G M N}
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ} (ha : P.Line A) (hb : R.Line B) :
    (P.seq R).Line (B * A) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := seq_clean h
  obtain ⟨z, rfl⟩ := ha _ ea
  obtain ⟨w, rfl⟩ := hb _ eb
  exact ⟨w * z, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem Exact.par {P : Program G L M} {R : Program G U V}
    {A : Matrix Y X ℂ} {B : Matrix W T ℂ} (ha : P.Exact A) (hb : R.Exact B)
    (e : P.time = R.time) : (P.par R e).Exact (A ⊗ₖ B) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := par_clean h
  rw [ha _ ea, hb _ eb]

theorem Line.par {P : Program G L M} {R : Program G U V}
    {A : Matrix Y X ℂ} {B : Matrix W T ℂ} (ha : P.Line A) (hb : R.Line B)
    (e : P.time = R.time) : (P.par R e).Line (A ⊗ₖ B) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := par_clean h
  obtain ⟨z, rfl⟩ := ha _ ea
  obtain ⟨w, rfl⟩ := hb _ eb
  exact ⟨z * w, by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]⟩

theorem Line.left_fault [Fintype Y] {P : Program G L M} {R : Program G M N}
    {B : Matrix Z Y ℂ} (hb : R.Line B) {F : Matrix Z X ℂ}
    (h : (P.seq R).act 1 F) :
    (∃ A w, P.act 1 A ∧ F = (w : ℂ) • (B * A)) ∨
    (∃ A C, P.act 0 A ∧ R.act 1 C ∧ F = C * A) := by
  obtain ⟨a, b, A, C, e, ha, hc, rfl⟩ := seq_act h
  by_cases h0 : b = 0
  · subst b
    obtain ⟨w, rfl⟩ := hb C hc
    have h' : a = 1 := by omega
    exact Or.inl ⟨A, w, h' ▸ ha, Matrix.smul_mul _ _ _⟩
  have h' : a = 0 := by omega
  have h'' : b = 1 := by omega
  subst a b
  exact Or.inr ⟨_, _, ha, hc, rfl⟩

end Program

/-!
## Reading one physical symbol in register coordinates

The matrix convention follows the declared basis isomorphisms.
The inverse permutation occurs only in the pullback of amplitudes.
-/

section

open ReversibleArithmetic

namespace Program

def vertex (g : G.Symbol)
    (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y) :
    Program G ⟨_, x⟩ ⟨_, y⟩ :=
  ⟨.gate () g, trivial⟩

theorem vertex_act (g : G.Symbol) (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y)
    {F : Matrix Y X ℂ} (h : (vertex g x y).act 0 F) :
    ∃ i, F = ((G.gate g).op i).submatrix y.symm x.symm := by
  obtain ⟨a, ha, rfl⟩ := h
  change (0 = (0 : ℕ) ∧ ∃ i, a = (G.gate g).op i) ∨ 0 = (1 : ℕ) at ha
  rcases ha with ⟨_, i, rfl⟩ | he
  · exact ⟨i, rfl⟩
  cases he

theorem vertex_exact (g : G.Symbol)
    (x : Wire (G.input g) Q ≃ X) (y : Wire (G.output g) Q ≃ Y)
    (A : Act Q (G.output g) (G.input g)) (h : G.gate g = KrausFamily.single A) :
    (vertex g x y).Exact (A.submatrix y.symm x.symm) := by
  intro F hF
  have hh := vertex_act _ _ _ hF
  rw [h] at hh
  obtain ⟨i, rfl⟩ := hh
  rfl

theorem exposed_perm [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (a : Equiv.Perm Y) :
    (forwardMatrix (e.trans (a.trans e.symm))).submatrix e.symm e.symm =
      forwardMatrix a := by
  ext x y
  simp only [Matrix.submatrix_apply, forward_entry]
  apply ite_congr
  · apply propext
    change e.symm (a.symm (e (e.symm x))) = e.symm y ↔ a.symm x = y
    rw [e.apply_symm_apply, e.symm.injective.eq_iff]
  · exact fun _ => rfl
  exact fun _ => rfl

end Program

end

/-!
## Permutations of register layouts

Only a bijection of individual physical wires is free. The induced
basis equivalence must agree on every letter.
-/

section

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

structure Wiring (L : Layout Q X) (M : Layout Q Y) where
  ports : M.ports ≃ L.ports
  basis : X ≃ Y
  law : ∀ x i, L.unpack.symm x (ports i) = M.unpack.symm (basis x) i

namespace Wiring

def refl (L : Layout Q X) : Wiring L L := ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl⟩

def symm (u : Wiring L M) : Wiring M L where
  ports := u.ports.symm
  basis := u.basis.symm
  law y i := by
    have h := u.law (u.basis.symm y) (u.ports.symm i)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply, eq_comm] at h

def trans (u : Wiring L M) (v : Wiring M N) : Wiring L N where
  ports := v.ports.trans u.ports
  basis := u.basis.trans v.basis
  law x i := (u.law x (v.ports i)).trans (v.law (u.basis x) i)

def pair (u : Wiring L M) (v : Wiring U V) : Wiring (L.pair U) (M.pair V) where
  ports := u.ports.sumCongr v.ports
  basis := u.basis.prodCongr v.basis
  law x i := by
    cases i with
    | inl i => exact u.law x.1 i
    | inr i => exact v.law x.2 i

def many [Fintype I] [DecidableEq I] (u : Wiring L M) :
    Wiring (L.many I) (M.many I) where
  ports := u.ports.prodCongr (Equiv.refl I)
  basis := Equiv.piCongrRight fun _ => u.basis
  law x i := u.law (x i.2) i.1

theorem move_eq (u : Wiring L M) (x : X) :
    move Q u.ports.symm (L.unpack.symm x) = M.unpack.symm (u.basis x) :=
  funext (u.law x)

end Wiring

namespace Program

def route (P : Program G L M) (i : Wiring U L) (o : Wiring V M) : Program G U V :=
  ⟨P.net.wires i.ports.symm o.ports.symm, P.timed⟩

theorem route_time (P : Program G L M) (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).time = P.time := rfl

theorem route_act {P : Program G L M} {i : Wiring U L} {o : Wiring V M}
    {n : ℕ} {F : Matrix W T ℂ} (h : (P.route i o).act n F) :
    ∃ A, P.act n A ∧ F = A.submatrix o.basis i.basis := by
  obtain ⟨t, ht, rfl⟩ := h
  change Branch (P.net.wires _ _) _ _ at ht
  rw [Branch] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
  ext x y
  simp only [rename, Matrix.submatrix_apply, Wiring.move_eq]

theorem Exact.route {P : Program G L M} {A : Matrix Y X ℂ} (h : P.Exact A)
    (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).Exact (A.submatrix o.basis i.basis) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := route_act hF
  rw [h _ hb]

theorem Line.route {P : Program G L M} {A : Matrix Y X ℂ} (h : P.Line A)
    (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).Line (A.submatrix o.basis i.basis) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := route_act hF
  obtain ⟨z, rfl⟩ := h _ hb
  exact ⟨z, rfl⟩

end Program

end

/-!
## Register identities used by the physical compiler

These changes of presentation implement coordinate permutations
without synthesizing an additional gate. Empty bundles carry exactly
one computational basis value.
-/

namespace Wiring

def flip (L : Layout Q X) (M : Layout Q Y) : Wiring (L.pair M) (M.pair L) where
  ports := Equiv.sumComm _ _
  basis := Equiv.prodComm _ _
  law _ i := by cases i <;> rfl

def assoc (L : Layout Q X) (M : Layout Q Y) (N : Layout Q Z) :
    Wiring ((L.pair M).pair N) (L.pair (M.pair N)) where
  ports := (Equiv.sumAssoc _ _ _).symm
  basis := Equiv.prodAssoc _ _ _
  law x i := by rcases i with _ | _ | _ <;> rfl

def addRight (L : Layout Q X) : Wiring L (L.pair (Layout.nil Q)) where
  ports := ⟨Sum.elim id Empty.elim, Sum.inl,
    (by rintro (x | x) <;> first | rfl | cases x), fun _ => rfl⟩
  basis := ⟨fun x => (x, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  law x i := by rcases i with i | i <;> first | rfl | cases i

def addLeft (L : Layout Q X) : Wiring L ((Layout.nil Q).pair L) :=
  (addRight L).trans (flip L _)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def flatten (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.word Q I) ((Layout.atom Q).many I) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := Equiv.refl _
  law _ _ := rfl

def merge (Q : Ports) (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Wiring (Layout.word Q (I ⊕ J)) ((Layout.word Q I).pair (Layout.word Q J)) where
  ports := Equiv.refl _
  basis := split (Ports.of I) (Ports.of J) Q
  law x i := by cases i <;> rfl

def only (L : Layout Q X) : Wiring (L.many Unit) L where
  ports := (loneColumn L.ports).symm
  basis := Equiv.funUnique _ _
  law _ _ := rfl

def reindex (e : I ≃ J) (L : Layout Q X) : Wiring (L.many I) (L.many J) where
  ports := (Equiv.refl L.ports).prodCongr e.symm
  basis := ⟨fun x j => x (e.symm j), fun y i => y (e i),
    fun x => funext fun i => congrArg x (e.symm_apply_apply i),
    fun y => funext fun j => congrArg y (e.apply_symm_apply j)⟩
  law _ _ := rfl

def append (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (L : Layout Q X) : Wiring (L.many (I ⊕ J)) ((L.many I).pair (L.many J)) where
  ports := (across L.ports (Ports.of I) (Ports.of J)).symm
  basis := ⟨fun x => (fun i => x (.inl i), fun j => x (.inr j)),
    fun x => Sum.elim x.1 x.2, fun _ => by funext i; cases i <;> rfl, fun _ => rfl⟩
  law _ i := by cases i <;> rfl

def separate (L : Layout Q X) (M : Layout Q Y) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring ((L.pair M).many I) ((L.many I).pair (M.many I)) where
  ports := (splitGrid L.ports M.ports (Ports.of I)).symm
  basis := ⟨fun x => (fun i => (x i).1, fun i => (x i).2),
    fun x i => (x.1 i, x.2 i), fun _ => rfl, fun _ => rfl⟩
  law _ i := by cases i <;> rfl

def noWires (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.nil Q) ((Layout.nil Q).many I) where
  ports := ⟨fun x => Empty.elim x.1, fun i => Empty.elim i,
    fun x => Empty.elim x.1, fun x => Empty.elim x⟩
  basis := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  law _ i := Empty.elim i.1

end Wiring

namespace Program

/-!
## Parallel programs with one global occurrence count

At every branch of a synchronized array of subcircuits, the
resulting matrix is a tensor and the sum of actual branch costs is
the actual cost. No assumption on the fault law enters this proof.
-/

section

variable {L : Layout Q X} {M : Layout Q Y}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {t : ℕ}

structure Batch (P : I → Program G L M) (t : ℕ) where
  program : Program G (L.many I) (M.many I)
  time : program.time = t
  factors : ∀ {n F}, program.act n F →
    ∃ (k : I → ℕ) (A : I → Matrix Y X ℂ),
      (∑ i, k i) = n ∧ (∀ i, (P i).act (k i) (A i)) ∧ F = Matrix.piKron A

namespace Batch

def single (P : Unit → Program G L M) (ht : ∀ i, (P i).time = t) : Batch P t where
  program := (P ()).route (Wiring.only L) (Wiring.only M)
  time := ht ()
  factors h := by
    obtain ⟨A, ha, rfl⟩ := route_act h
    refine ⟨fun _ => _, fun _ => A, ?_, fun _ => ha, ?_⟩
    · rw [Fintype.sum_unique]
    ext x y
    rw [Matrix.piKron_apply, Fintype.prod_unique]
    rfl

def pair (P : I ⊕ J → Program G L M)
    (u : Batch (fun i => P (.inl i)) t) (v : Batch (fun j => P (.inr j)) t) : Batch P t where
  program := (u.program.par v.program (u.time.trans v.time.symm)).route
    (Wiring.append I J L) (Wiring.append I J M)
  time := (par_time _ _ _).trans u.time
  factors h := by
    obtain ⟨_, hP, rfl⟩ := route_act h
    obtain ⟨a, b, _, _, rfl, ha, hb, rfl⟩ := par_act hP
    obtain ⟨k, A, rfl, hk, rfl⟩ := u.factors ha
    obtain ⟨l, B, rfl, hl, rfl⟩ := v.factors hb
    refine ⟨Sum.elim k l, Sum.elim A B, ?_, ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      rfl
    · rintro (i | j)
      · exact hk i
      exact hl j
    ext x y
    rw [Matrix.piKron_apply, Fintype.prod_sum_type]
    rfl

def changeOrder (P : I → Program G L M) (e : I ≃ J)
    (u : Batch (fun j => P (e.symm j)) t) : Batch P t where
  program := u.program.route (Wiring.reindex e L) (Wiring.reindex e M)
  time := u.time
  factors h := by
    obtain ⟨_, ha, rfl⟩ := route_act h
    obtain ⟨k, A, rfl, hk, rfl⟩ := u.factors ha
    refine ⟨k ∘ e, A ∘ e, Equiv.sum_comp e k, ?_, ?_⟩
    · intro i
      have hv := hk (e i)
      rwa [Equiv.symm_apply_apply] at hv
    ext x y
    rw [Matrix.submatrix_apply, Matrix.piKron_apply, Matrix.piKron_apply,
      ← Equiv.prod_comp e]
    refine prod_congr rfl fun i _ => ?_
    change A (e i) (x (e.symm (e i))) (y (e.symm (e i))) = _
    rw [Equiv.symm_apply_apply]
    rfl

def stripes : ∀ (n : ℕ) (P : stripe n → Program G L M),
    (∀ i, (P i).time = t) → Batch P t
  | 0, P, h => single P h
  | n + 1, P, h =>
    pair (I := stripe n) (J := Unit) P
      (stripes n (fun i => P (.inl i)) (fun i => h (.inl i)))
      (single (fun i => P (.inr i)) (fun i => h (.inr i)))

def assemble [Nonempty I] (P : I → Program G L M) (ht : ∀ i, (P i).time = t) : Batch P t :=
  letI : Nonempty (Ports.of I).Carrier := inferInstanceAs (Nonempty I)
  let e : I ≃ stripe (Fintype.card (Ports.of I) - 1) := stripeOrder (Ports.of I)
  changeOrder P e (stripes _ _ (fun i => ht (e.symm i)))

end Batch

end

/-!
## Spread of a parallel group of private computations

A complete failed subcircuit is charged to one row. Unaffected
rows have their exact clean branch matrices, up to the scalars
associated with internal measurements.
-/

section

variable {L : Layout Q X} {M : Layout Q Y} [Fintype I] [DecidableEq I]
    {P : I → Program G L M} {t n : ℕ} {A : I → Matrix Y X ℂ}
    {F : Matrix (I → Y) (I → X) ℂ}

omit [DecidableEq I] in
theorem count_failed (k : I → ℕ) : (univ.filter fun i => k i ≠ 0).card ≤ ∑ i, k i := by
  calc
    _ = ∑ _i ∈ univ.filter (fun i => k i ≠ 0), 1 := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => k i ≠ 0), k i :=
      Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq I] in
theorem tensor_scale (z : I → ℂ) (A : I → Matrix Y X ℂ) :
    Matrix.piKron (fun i => z i • A i) = (∏ i, z i) • Matrix.piKron A := by
  ext x y
  simp only [Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

namespace Batch

theorem quiet (u : Batch P t) (h : u.program.act 0 F) :
    ∃ B, (∀ i, (P i).act 0 (B i)) ∧ F = Matrix.piKron B := by
  obtain ⟨k, B, hk, hb, rfl⟩ := u.factors h
  have he : ∀ i, k i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      hk.le)
  exact ⟨B, fun i => he i ▸ hb i, rfl⟩

theorem exact_all (u : Batch P t) (h : ∀ i, (P i).Exact (A i)) :
    u.program.Exact (Matrix.piKron A) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := u.quiet hF
  rw [show B = A from funext fun i => h i _ (hb i)]

theorem spread (u : Batch P t) (h : ∀ i, (P i).Line (A i)) (hf : u.program.act n F) :
    ∃ (s : Finset I) (B : I → Matrix Y X ℂ) (z : ℂ),
      s.card ≤ n ∧ (∀ i ∉ s, B i = A i) ∧ F = z • Matrix.piKron B := by
  obtain ⟨k, R, hk, hr, rfl⟩ := u.factors hf
  let s := univ.filter fun i => k i ≠ 0
  let B (i : I) := if i ∈ s then R i else A i
  have hv : ∀ i, ∃ z : ℂ, R i = z • B i := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, by rw [show B i = R i from ite_eq_left hi, one_smul]⟩
    have he : k i = 0 := by simpa [s] using hi
    rw [show B i = A i from ite_eq_right hi]
    exact h i _ (he ▸ hr i)
  choose z hz using hv
  refine ⟨s, B, ∏ i, z i, (count_failed k).trans hk.le, fun i hi => ite_eq_right hi, ?_⟩
  exact (congrArg Matrix.piKron (funext hz)).trans (tensor_scale z B)

theorem line_all (u : Batch P t) (h : ∀ i, (P i).Line (A i)) :
    u.program.Line (Matrix.piKron A) := by
  intro F hf
  obtain ⟨s, B, z, hs, he, rfl⟩ := u.spread h hf
  have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  rw [show B = A from funext fun i => he i (by simp [hz])]
  exact ⟨_, rfl⟩

end Batch

end

end Program

/-!
## Changing between a timed layout and a bank of code blocks

The wire cut is an equivalence throughout, including the logical
coordinates. Both arbitrary errors within a column and gates acting
across all coordinates can use this change of coordinates.
-/

section

variable [Fintype I] [DecidableEq I] {L : Layout Q X} {M : Layout Q Y}

local notation "Γi" => Ports.of I
local notation "Ωb" => words Γi Q

namespace Layout

def byColumn (I : Type) [Fintype I] [DecidableEq I] (L : Layout Q X) :
    Wire L.ports (words (Ports.of I) Q) ≃ (I → X) :=
  (collect L.ports (Ports.of I) Q).symm.trans (L.many I).unpack

def encoded (L : Layout Q X) (E : Mat Ωb Q) : Matrix (I → X) X ℂ :=
  (cleanBank E L.ports).submatrix (L.byColumn I).symm L.unpack.symm

def readGate (M : Layout Q Y) (L : Layout Q X) (V : Act Q M.ports L.ports) :
    Matrix Y X ℂ := V.submatrix M.unpack.symm L.unpack.symm

def readStage (I : Type) [Fintype I] [DecidableEq I] (M : Layout Q Y) (L : Layout Q X)
    (F : Act Q (grid M.ports (Ports.of I)) (grid L.ports (Ports.of I))) :
    Matrix (I → Y) (I → X) ℂ :=
  F.submatrix (M.many I).unpack.symm (L.many I).unpack.symm

theorem readStage_eq (F : Act Q (grid M.ports Γi) (grid L.ports Γi)) :
    readStage I M L F =
      (blocks F).submatrix (M.byColumn I).symm (L.byColumn I).symm := rfl

theorem readStage_mul [Fintype X] (F : Act Q (grid M.ports Γi) (grid L.ports Γi))
    (T : InputCols Q Γi L.ports) :
    readStage I M L F * T.submatrix (L.byColumn I).symm L.unpack.symm =
      (blocks F * T).submatrix (M.byColumn I).symm L.unpack.symm := by
  rw [readStage_eq, Matrix.submatrix_mul_equiv]

theorem encoded_mul [Fintype Y] (E : Mat Ωb Q) (V : Act Q M.ports L.ports) :
    M.encoded E * readGate M L V =
      (cleanBank E M.ports * V).submatrix (M.byColumn I).symm L.unpack.symm := by
  rw [encoded, readGate, Matrix.submatrix_mul_equiv]

theorem read_weave (D : Γi → Act Q L.ports L.ports) :
    readStage I L L (weave D) = Matrix.piKron (fun i => readGate L L (D i)) := rfl

theorem read_one [DecidableEq X] :
    readGate L L 1 = 1 := Matrix.submatrix_one_equiv _

end Layout

end

end

end FTQCLean.AharonovBenOr.LevelReduction
