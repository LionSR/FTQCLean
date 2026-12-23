/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Reflections
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Overhead
import QICLean.Analysis.Real.ComplexSqrt
import Mathlib.Tactic.DeriveFintype

/-!
# Universality of the CSS gate set

Density of the CSS gates on three qubits, their implementation in three ticks on five qubits, and
Theorem 11.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

/-!
## The Toffoli exchange connects the three-bit basis

In a subgroup containing a flip of the last bit and a wire
rotation, conjugating the Toffoli exchange suffices to reach every
basis vector from the all-ones vector.
-/

section

abbrev Pair := Bool × Bool

abbrev Cube := Pair × Bool

def top : Cube := ((true, true), true)

def below : Cube := ((true, true), false)

def origin : Cube := ((false, false), false)

def unit : Cube := ((false, false), true)

def flip : Equiv.Perm Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

def last : Equiv.Perm Cube := Equiv.prodCongr (Equiv.refl Pair) flip

def cycle : Equiv.Perm Cube where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toffoli : Equiv.Perm Cube := Equiv.swap top below

theorem toffoli_action (x y z : Bool) :
    toffoli ((x, y), z) = ((x, y), z ^^ (x && y)) := by
  cases x <;> cases y <;> cases z <;> decide

variable {K : Subgroup U₃}

attribute [local irreducible] permutation

theorem permutations (hc : permutation cycle ∈ K) (hx : permutation last ∈ K)
    (ht : permutation toffoli ∈ K) : AllPerm K := by
  have step {v : Cube} (h : PolynomialDensity.Connected K top v) :
      PolynomialDensity.Connected K top (cycle v) := h.move (e := cycle) hc
  have change (x y z : Bool) (h : PolynomialDensity.Connected K top ((x, y), true)) :
      PolynomialDensity.Connected K top ((x, y), z) := by
    cases z
    · exact (show PolynomialDensity.Connected K top below from ht).trans (h.move (e := last) hx)
    exact h
  apply PolynomialDensity.Connected.all top
  rintro ⟨⟨x, y⟩, z⟩
  have h₁ := step (change true true x (PolynomialDensity.Connected.refl K top))
  have h₂ := step (change true x y h₁)
  exact change x y z h₂

end

section

local notation "s₂" => Complex.invSqrtTwo

/-!
## Three single-qubit Hadamards on the cube
-/

def hadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i && j then -s₂ else s₂

theorem hadamard_star : hadamardᴴ = hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard]

theorem hadamard_square : hadamard * hadamard = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
      Complex.invSqrtTwo_mul_self]

def had : U₁ :=
  ⟨hadamard, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamard_star]
    exact hadamard_square⟩

def walsh : U₃ :=
  ⟨(hadamard ⊗ₖ hadamard) ⊗ₖ hadamard,
    Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary had.property had.property)
      had.property⟩

theorem walsh_star : walsh⁻¹ = walsh := by
  apply Subtype.ext
  rw [coe_inv']
  change ((hadamard ⊗ₖ hadamard) ⊗ₖ hadamard)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hadamard_star]
  rfl

theorem walsh_entries (x y : Cube) : walsh.val x y =
    hadamard x.1.1 y.1.1 * hadamard x.1.2 y.1.2 * hadamard x.2 y.2 := rfl

/-!
## The two Walsh entries and the physical phase gate

The product of the two exchanges has rational trace minus
three halves on the moving plane.
-/

theorem walsh_mixes : Mixes walsh := by
  refine ⟨origin, origin, unit, by decide, ?_, ?_⟩ <;>
    simp [walsh_entries, hadamard, origin, unit, Complex.invSqrtTwo_ne_zero]

theorem walsh_trace :
    (↑(2 : ℕ) : ℂ) * (gap origin unit (walsh.val *ᵥ direction origin unit) *
      gap origin unit (walsh.valᴴ *ᵥ direction origin unit) - 2) = ((-3 : ℤ) : ℂ) := by
  rw [← coe_inv', walsh_star, gap_mul]
  have h : s₂ * s₂ = (2 : ℂ)⁻¹ := Complex.invSqrtTwo_mul_self
  have hgap : walsh.val origin origin - walsh.val origin unit -
      (walsh.val unit origin - walsh.val unit unit) = -s₂ := by
    simp [walsh_entries, hadamard, origin, unit, h]
    ring
  rw [hgap, neg_mul_neg, h]
  norm_num

def phase : U₁ := axis true Complex.I Complex.norm_I

def phase3 : U₃ := ⟨(1 : Matrix Pair Pair ℂ) ⊗ₖ phase.val,
  Matrix.kronecker_mem_unitary (1 : U₂).property phase.property⟩

theorem phase3_diagonal :
    phase3.val = diagonal (fun x : Cube => mark true Complex.I x.2) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  change (1 : Matrix Pair Pair ℂ) i r * (diagonal (mark true Complex.I)) j s = _
  simp only [Matrix.one_apply, diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end

/-!
## An inverse-closed three-qubit presentation of the CSS gates

All gates used below are drawn from section 5.2, with physical
waiting, permutation of wires and at most three elementary ticks.
The three-qubit density statement implies Theorem 11 on five
qubits by arbitrary placement.
-/

inductive Seed where
  | rotate
  | flip
  | toffoli
  | hadamards
  | phase
  deriving Fintype, DecidableEq

def matrix : Seed → U₃
  | .rotate => permutation cycle
  | .flip => permutation last
  | .toffoli => permutation toffoli
  | .hadamards => walsh
  | .phase => phase3

def letters : Set U₃ :=
  Set.range matrix ∪ Set.range (fun x => (matrix x)⁻¹)

theorem finite : letters.Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem inverse : ∀ g ∈ letters, g⁻¹ ∈ letters := by
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact .inr ⟨x, rfl⟩
  exact .inl ⟨x, (inv_inv _).symm⟩

theorem universal : Universal letters := by
  refine ⟨inverse, ?_⟩
  let K := Subgroup.closure (letters ∪ ScalarSet Cube)
  have hg : AllPhases K := fun _ h => Subgroup.subset_closure (.inr h)
  have hs (x : Seed) : matrix x ∈ K := Subgroup.subset_closure (.inl (.inl ⟨_, rfl⟩))
  have hp : AllPerm K := permutations (hs .rotate) (hs .flip) (hs .toffoli)
  have hr := relative_phases hp (D := phase3) (hs .phase) phase3_diagonal
    (a := top) (b := below) (by decide) rfl rfl
  exact hr.dense (by decide) hp hg (F := walsh) (hs .hadamards) walsh_mixes
    (a := origin) (b := unit) (by decide) walsh_trace (by decide)

section

open LevelReduction

/-!
## The three-port presentation and its placement on five qubits

The labels of an elementary wire are Boolean. Relabeling through
the layout preserves the generated projective group.
-/

abbrev bit : Ports := Ports.of Bool

abbrev cell : Layout bit Bool := Layout.atom bit

abbrev duo : Layout bit Pair := cell.pair cell

abbrev triple : Layout bit Cube := duo.pair cell

def presentation : Target.SetUp bit where
  blank := false
  arity := triple.ports
  letters := relabel triple.unpack '' letters

theorem presentation_valid : presentation.Valid := by
  refine ⟨inferInstanceAs (Nontrivial Bool), ?_, universal.relabeling triple.unpack⟩
  exact inferInstanceAs (Nontrivial ((Unit ⊕ Unit) ⊕ Unit))

theorem presentation_finite : presentation.letters.Finite :=
  finite.image _

def five : Set (Matrix.unitaryGroup (Fin 5 → Bool) ℂ) :=
  placements (Fin 5) (Fin 2) presentation.letters

theorem five_universal : Universal five := by
  let := presentation_valid.fan_in
  let e : Fin 5 ≃ presentation.arity ⊕ Fin 2 := Fintype.equivOfCardEq (by decide)
  exact presentation_valid.universal.extension e

theorem five_finite : five.Finite := by
  let I := Fin 5 ≃ presentation.arity ⊕ Fin 2
  let : Fintype presentation.letters := presentation_finite.fintype
  let f (p : I × presentation.letters) := located (cut bit p.1) p.2.val
  apply (Set.finite_range f).subset
  rintro _ ⟨e, u, hu, rfl⟩
  exact ⟨(e, ⟨u, hu⟩), rfl⟩

/-!
## The nine operations of section 5.2 and the charged one-site idle

The two width-changing operations are distinct locations. The
controlled phase on a pair has sign minus one at 11, while the
one-wire phase sends the amplitude at 1 to i times itself.
-/

inductive Unary
  | wait
  | bitFlip
  | phase
  | hadamard
  deriving Fintype, DecidableEq

inductive Binary
  | cnot
  | swap
  | controlledPhase
  deriving Fintype, DecidableEq

def cnot : Equiv.Perm Pair where
  toFun x := (x.1, x.1 ^^ x.2)
  invFun x := (x.1, x.1 ^^ x.2)
  left_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
  right_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl

def unary : Unary → U₁
  | .wait => 1
  | .bitFlip => permutation flip
  | .phase => phase
  | .hadamard => had

def binary : Binary → U₂
  | .cnot => permutation cnot
  | .swap => permutation (Equiv.prodComm Bool Bool)
  | .controlledPhase => axis (true, true) (-1) (by simp)

inductive Gate
  | single (g : Unary)
  | pair (g : Binary)
  | toffoli
  | blank
  | discard
  deriving Fintype, DecidableEq

namespace Gate

def input : Gate → Ports
  | .single _ => cell.ports
  | .pair _ => duo.ports
  | .toffoli => triple.ports
  | .blank => start
  | .discard => one

def output : Gate → Ports
  | .single _ => cell.ports
  | .pair _ => duo.ports
  | .toffoli => triple.ports
  | .blank => one
  | .discard => start

def step {X : Type} [Fintype X] [DecidableEq X] (L : Layout bit X)
    (u : Matrix.unitaryGroup X ℂ) : Device bit L.ports L.ports :=
  KrausFamily.single (relabel L.unpack u).val

theorem step_tp {X : Type} [Fintype X] [DecidableEq X] (L : Layout bit X)
    (u : Matrix.unitaryGroup X ℂ) : (step L u).IsTP := by
  rw [step, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact conjTranspose_mul_self' (relabel L.unpack u).property

def action : (g : Gate) → Device bit g.input g.output
  | .single g => step cell (unary g)
  | .pair g => step duo (binary g)
  | .toffoli => step triple (permutation CSSGates.toffoli)
  | .blank => KrausFamily.single (loadWord (A := one) (Q := bit) (fun _ => false))
  | .discard => traceWord bit one

theorem tp : ∀ g : Gate, g.action.IsTP
  | .single g => step_tp cell (unary g)
  | .pair g => step_tp duo (binary g)
  | .toffoli => step_tp triple (permutation CSSGates.toffoli)
  | .blank => loadWord_tp (A := one) (Q := bit) (fun _ => false)
  | .discard => traceWord_tp bit one

end Gate

def alphabet : Alphabet bit :=
  ⟨Gate, Gate.input, Gate.output, Gate.action, Gate.tp⟩

theorem bounded : alphabet.Bounded 3 := by
  intro g
  change Gate at g
  cases g <;> simp only [alphabet, Gate.input, Gate.output] <;> decide

/-!
## Native vertices at the actual wire labels

The matrix for each gate in the chosen Boolean layout is obtained
by applying the inverse indexing change to the installed operation.
-/

section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem expose (L : Layout bit X) (u : Matrix.unitaryGroup X ℂ) :
    (relabel L.unpack u).val.submatrix L.unpack.symm L.unpack.symm = u.val := by
  rw [relabel_apply, Matrix.submatrix_submatrix]
  simp

def single (g : Unary) : Program alphabet cell cell :=
  Program.vertex (G := alphabet) (Gate.single g) cell.unpack cell.unpack

def double (g : Binary) : Program alphabet duo duo :=
  Program.vertex (G := alphabet) (Gate.pair g) duo.unpack duo.unpack

def product : Program alphabet triple triple :=
  Program.vertex (G := alphabet) Gate.toffoli triple.unpack triple.unpack

theorem single_exact (g : Unary) : (single g).Exact (unary g).val := by
  have h := Program.vertex_exact (G := alphabet) (Gate.single g) cell.unpack cell.unpack
    (relabel cell.unpack (unary g)).val rfl
  exact fun _ ht => (h _ ht).trans (expose cell (unary g))

theorem double_exact (g : Binary) : (double g).Exact (binary g).val := by
  have h := Program.vertex_exact (G := alphabet) (Gate.pair g) duo.unpack duo.unpack
    (relabel duo.unpack (binary g)).val rfl
  exact fun _ ht => (h _ ht).trans (expose duo (binary g))

theorem product_exact : product.Exact (permutation toffoli).val := by
  have h := Program.vertex_exact (G := alphabet) Gate.toffoli triple.unpack triple.unpack
    (relabel triple.unpack (permutation toffoli)).val rfl
  exact fun _ ht => (h _ ht).trans (expose triple (permutation toffoli))

def idle := single .wait

def idle2 := idle.par idle rfl

def idle3 := idle2.par idle rfl

theorem idle_exact : idle.Exact 1 := single_exact .wait

theorem idle2_exact : idle2.Exact 1 := by
  have h := idle_exact.par idle_exact rfl
  rw [Matrix.one_kronecker_one] at h
  exact h

theorem idle3_exact : idle3.Exact 1 := by
  have h := idle2_exact.par idle_exact rfl
  rw [Matrix.one_kronecker_one] at h
  exact h

end

/-!
## Physical wire rotation using two neighboring swaps

The cycle and its inverse use opposite orders of the two SWAP
operations. Every inactive endpoint waits during each operation.
-/

section

open ReversibleArithmetic

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem parallel_perm (p : Equiv.Perm X) (q : Equiv.Perm Y) :
    (permutation p).val ⊗ₖ (permutation q).val =
      (permutation (Equiv.prodCongr p q)).val := by
  ext ⟨x, y⟩ ⟨i, j⟩
  change forwardMatrix p x i * forwardMatrix q y j =
    forwardMatrix (Equiv.prodCongr p q) (x, y) (i, j)
  rw [forward_entry, forward_entry, forward_entry]
  change _ = if (p.symm x, q.symm y) = (i, j) then 1 else 0
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem transport_perm (e : X ≃ Y) (q : Equiv.Perm Y) :
    (permutation q).val.submatrix e e =
      (permutation (e.trans (q.trans e.symm))).val := by
  ext x i
  change forwardMatrix q (e x) (e i) = forwardMatrix (e.trans (q.trans e.symm)) x i
  rw [forward_entry, forward_entry]
  apply ite_congr
  · apply propext
    exact (e.symm_apply_eq).symm
  · exact fun _ => rfl
  exact fun _ => rfl

def leftSwap := (double .swap).par idle rfl

def rightSwap := (idle.par (double .swap) rfl).route
  (Wiring.assoc cell cell cell) (Wiring.assoc cell cell cell)

def pLeft : Equiv.Perm Cube := Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)

def pRight : Equiv.Perm Cube :=
  let e := Equiv.prodAssoc Bool Bool Bool
  e.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans e.symm)

theorem identity_perm :
    (permutation (Equiv.refl X)).val = 1 :=
  congrArg Subtype.val (permutation_one (N := X))

theorem leftSwap_exact : leftSwap.Exact (permutation pLeft).val := by
  have h := (double_exact .swap).par idle_exact rfl
  rw [← identity_perm (X := Bool)] at h
  exact fun _ ht => (h _ ht).trans
    (parallel_perm (Equiv.prodComm Bool Bool) (Equiv.refl Bool))

theorem rightSwap_exact : rightSwap.Exact (permutation pRight).val := by
  have h := idle_exact.par (double_exact .swap) rfl
  rw [← identity_perm (X := Bool)] at h
  have h' := h.route (Wiring.assoc cell cell cell) (Wiring.assoc cell cell cell)
  intro T ht
  rw [h' _ ht]
  change ((permutation (Equiv.refl Bool)).val ⊗ₖ
    (permutation (Equiv.prodComm Bool Bool)).val).submatrix _ _ = _
  rw [parallel_perm]
  exact transport_perm (Equiv.prodAssoc Bool Bool Bool)
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm Bool Bool))

theorem cycle_exact : (leftSwap.seq rightSwap).Exact (permutation cycle).val := by
  rw [show cycle = pRight * pLeft by rfl, permutation_mul]
  exact leftSwap_exact.seq rightSwap_exact

theorem uncycle_exact :
    (rightSwap.seq leftSwap).Exact ((permutation cycle)⁻¹ : U₃).val := by
  rw [← permutation_inv, show cycle⁻¹ = pLeft * pRight by rfl, permutation_mul]
  exact rightSwap_exact.seq leftSwap_exact

end

/-!
## Implementing the other three-site transformations

The inverse phase uses three ordinary phases on the same qubit.
The other two wires pay for waits at each of those ticks.
-/

def invertBit := idle2.par (single .bitFlip) rfl

def applyPhase := idle2.par (single .phase) rfl

def allHadamards :=
  ((single .hadamard).par (single .hadamard) rfl).par (single .hadamard) rfl

theorem invertBit_exact : invertBit.Exact (permutation last).val := by
  have h := idle2_exact.par (single_exact .bitFlip) rfl
  rw [← identity_perm (X := Pair)] at h
  exact fun _ ht => (h _ ht).trans (parallel_perm (Equiv.refl Pair) flip)

theorem applyPhase_exact : applyPhase.Exact phase3.val :=
  idle2_exact.par (single_exact .phase) rfl

theorem allHadamards_exact : allHadamards.Exact walsh.val :=
  ((single_exact .hadamard).par (single_exact .hadamard) rfl).par (single_exact .hadamard) rfl

theorem three_phases :
    ((phase3⁻¹ : U₃).val) = phase3.val * (phase3.val * phase3.val) := by
  rw [coe_inv', phase3_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hx : x.2 = true
  · simp [mark, hx, Complex.I_mul_I]
  simp [mark, hx]

theorem inversePhase_exact :
    ((applyPhase.seq applyPhase).seq applyPhase).Exact (phase3⁻¹ : U₃).val := by
  rw [three_phases]
  exact (applyPhase_exact.seq applyPhase_exact).seq applyPhase_exact

theorem last_inverse : (permutation last)⁻¹ = permutation last := by
  rw [← permutation_inv]
  rfl

theorem toffoli_inverse : (permutation toffoli)⁻¹ = permutation toffoli :=
  exchange_inv top below

/-!
## A three-tick implementation of every presentation letter

All operations are accounted for, including the idle slots used
to synchronize branches. Each execution occupies three wires and
has at most nine physical locations.
-/

abbrev Layer := Program alphabet triple triple

def pad (P : Layer) := (P.seq idle3).seq idle3

theorem pad_exact {P : Layer} {u : U₃} (h : P.Exact u.val) : (pad P).Exact u.val := by
  have he := (h.seq idle3_exact).seq idle3_exact
  rwa [Matrix.one_mul, Matrix.one_mul] at he

def execution : Seed → Bool → Layer
  | .rotate, false => (leftSwap.seq rightSwap).seq idle3
  | .rotate, true => (rightSwap.seq leftSwap).seq idle3
  | .flip, _ => pad invertBit
  | .toffoli, _ => pad product
  | .hadamards, _ => pad allHadamards
  | .phase, false => pad applyPhase
  | .phase, true => (applyPhase.seq applyPhase).seq applyPhase

theorem cost (g : Seed) (b : Bool) :
    (execution g b).time = 3 ∧ (execution g b).size ≤ 9 ∧ (execution g b).space = 3 := by
  cases g <;> cases b <;> decide

theorem execute : ∀ g, (execution g false).Exact (matrix g).val
  | .rotate => by
    have h := cycle_exact.seq idle3_exact
    rwa [Matrix.one_mul] at h
  | .flip => pad_exact invertBit_exact
  | .toffoli => pad_exact product_exact
  | .hadamards => pad_exact allHadamards_exact
  | .phase => pad_exact applyPhase_exact

theorem execute_inverse : ∀ g, (execution g true).Exact ((matrix g)⁻¹ : U₃).val
  | .rotate => by
    have h := uncycle_exact.seq idle3_exact
    rwa [Matrix.one_mul] at h
  | .flip => by rw [matrix, last_inverse]; exact pad_exact invertBit_exact
  | .toffoli => by rw [matrix, toffoli_inverse]; exact pad_exact product_exact
  | .hadamards => by rw [matrix, walsh_star]; exact pad_exact allHadamards_exact
  | .phase => inversePhase_exact

theorem assembled (u : U₃) (hu : u ∈ letters) :
    ∃ P : Layer, P.Exact u.val ∧ P.time = 3 ∧ P.size ≤ 9 ∧ P.space = 3 := by
  rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨_, execute x, cost x false⟩
  exact ⟨_, execute_inverse x, cost x true⟩

/-!
## Installing a three-site presentation letter as a timed script

The equality is on channels at the actual boundary ports. Thus
the physical interpreter may subsequently insert noise at the
internal locations.
-/

def unpack : Wiring (Script.bus bit triple.ports) triple where
  ports := Equiv.refl _
  basis := triple.unpack
  law x i := congrFun (triple.unpack.symm_apply_apply x).symm i

theorem realize (u : presentation.letters) :
    alphabet.Realizes (KrausFamily.single u.val.val) 3 9 := by
  obtain ⟨g, ⟨w, hw, rfl⟩⟩ := u
  obtain ⟨P, hp, ht, hs, hn⟩ := assembled w hw
  let Q := P.route unpack unpack
  refine ⟨Q.net, Q.timed, ht, hs, ?_, ?_⟩
  · exact hn.trans (by decide)
  have hv : Q.Exact (relabel triple.unpack w).val := by
    rw [relabel_apply]
    exact hp.route unpack unpack
  let : Nonempty bit.Carrier := ⟨false⟩
  exact hv.line.unitary_channel (u := relabel triple.unpack w)

/-!
## Native waits and laboratory operations

This subalphabet has no unitary letters. Its only operations are
a single paid idle, a blank and a partial trace.
-/

def laboratory : Target.SetUp bit := ⟨false, one, ∅⟩

theorem idle_action :
    Gate.action (.single .wait) = KrausFamily.single (1 : Act bit one one) := by
  change KrausFamily.single (relabel cell.unpack (1 : U₁)).val = _
  rw [map_one]
  rfl

theorem idle_as (Q A : Ports) :
    (KrausFamily.single (1 : Act Q A A)).map = LinearMap.id := by
  apply LinearMap.ext
  intro M
  simp [KrausFamily.map_single]

theorem idle_map : idle.net.ideal.map = LinearMap.id := by
  change (Gate.action (.single .wait)).map = _
  rw [idle_action]
  exact idle_as bit one

theorem contains_lab : alphabet.Contains (Target.alphabet laboratory) := by
  intro g
  change Target.Instruction laboratory at g
  cases g with
  | apply u => exact (show False from u.property).elim
  | wait =>
    have hw : alphabet.Has (Gate.action (.single .wait)) :=
      Alphabet.contains_self alphabet (Gate.single .wait)
    rw [idle_action] at hw
    exact hw
  | fresh => exact Alphabet.contains_self alphabet Gate.blank
  | discard => exact Alphabet.contains_self alphabet Gate.discard

theorem pulses : alphabet.Pulses := by
  intro A h
  let B := Script.bus bit A
  let : Nonempty B.ports.Carrier := h
  let : Nonempty bit.Carrier := ⟨false⟩
  have hp := Script.pulse_of_line (Target.hold laboratory B) (Target.hold_time laboratory B)
    (Target.hold_exact laboratory B).line
  exact ⟨_, contains_lab.pulse hp⟩

/-!
## A synthesis compiler for the elementary CSS hardware

The universal letters, blank, discard and one-wire idle all
use three ticks in the replacement. Padding occurs only while
the relevant qubit is live.
-/

def rest : Script alphabet one one := idle.net

theorem rest_timed : rest.Timed := idle.timed

theorem rest_map : rest.ideal.map = LinearMap.id := idle_map

def blank : Script alphabet start one := Net.gate (G := alphabet) () Gate.blank

def discard : Script alphabet one start := Net.gate (G := alphabet) () Gate.discard

theorem replaces : alphabet.Replaces (Target.alphabet presentation) 3 9 := by
  intro g
  change Target.Instruction presentation at g
  cases g with
  | apply u => exact realize u
  | wait =>
    change alphabet.Realizes (KrausFamily.single (1 : Act bit one one)) 3 9
    refine ⟨(rest.thenDo rest).thenDo rest,
      ⟨⟨rest_timed, rest_timed⟩, rest_timed⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    exact (idle_as bit one).symm
  | fresh =>
    change alphabet.Realizes blank.ideal 3 9
    refine ⟨(blank.thenDo rest).thenDo rest,
      ⟨⟨trivial, rest_timed⟩, rest_timed⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl
  | discard =>
    change alphabet.Realizes discard.ideal 3 9
    refine ⟨(rest.thenDo rest).thenDo discard,
      ⟨⟨rest_timed, rest_timed⟩, trivial⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl

theorem complete : Script.Complete alphabet :=
  replaces.complete (by decide) (by decide) pulses
    (Target.complete presentation presentation_valid)

/-!
## Theorem 11 on five qubits with native operations

Place a three-qubit letter on any ordered triple and wait on
the remaining two qubits, then expand the entire instruction
before choosing a fault record.
-/

section

abbrev fivePorts := Ports.of (Fin 5)

abbrev twoPorts := Ports.of (Fin 2)

abbrev frame := Script.bus bit fivePorts

local instance fiveSpare : Nonempty twoPorts.Carrier := ⟨(0 : Fin 2)⟩

theorem five_script {g : Matrix.unitaryGroup (Fin 5 → Bool) ℂ} (hg : g ∈ five) :
    ∃ v : Script alphabet fivePorts fivePorts, v.Timed ∧ v.ticks = 3 ∧
      v.space + v.events.length ≤ 10 * Target.bill presentation twoPorts ∧
      v.ideal.map = (KrausFamily.single g.val).map := by
  let : Nonempty (Script.bus bit twoPorts).ports.Carrier := fiveSpare
  let : Nonempty bit.Carrier := ⟨false⟩
  obtain ⟨e, u, hu, rfl⟩ := hg
  let U : presentation.letters := ⟨u, hu⟩
  let P := Target.send presentation frame twoPorts e U
  let w := located (cut bit e) U.val
  have h : P.Exact w.val := by
    have h := Target.send_matrix presentation frame twoPorts e U
    rw [relabel_apply] at h
    exact h
  have ht : P.time = 1 := by
    exact Program.par_time (Target.unitary presentation U)
      (Target.hold presentation (Script.bus bit twoPorts))
      (Target.hold_time presentation (Script.bus bit twoPorts)).symm
  have he : P.charge = Target.bill presentation twoPorts :=
    Target.send_charge presentation frame twoPorts e U
  obtain ⟨v, hv, tv, ev, sv, mv⟩ := replaces.script P.net P.timed
  have hh : P.net.ticks = 1 := ht
  have bound : v.space + v.events.length ≤ 10 * Target.bill presentation twoPorts := by
    rw [sv, ← he, Program.charge, Program.space, Program.size]
    omega
  have time := tv.trans (congrArg (fun x : ℕ => 3 * x) hh)
  exact ⟨v, hv, time, bound, mv.trans (h.line.unitary_channel (u := w))⟩

/-- Section 6.4 on five qubits. The dense finite presentation is
implemented by the physical alphabet of page 1248 and explicit
one-wire waits. Each implemented operation has the same channel
as the given letter, so arbitrary scalar phases are irrelevant. -/
theorem theorem11 :
    five.Finite ∧ Universal five ∧ ∃ k : ℕ, ∀ g ∈ five,
      ∃ v : Script alphabet fivePorts fivePorts, v.Timed ∧ v.ticks = 3 ∧
        v.space + v.events.length ≤ k ∧ v.ideal.map = (KrausFamily.single g.val).map :=
  ⟨five_finite, five_universal, _, fun _ h => five_script h⟩

end

/-!
## The commutation step on page 1262

The displayed definitions immediately after (6.19) give inverse
elements in every group. This rules out that noncommutation step.
The matrix proof of Theorem 11 does not appeal to it.
-/

theorem printed_inverse {G : Type*} [Group G] (X₁ X₂ : G) :
    X₂ * X₁⁻¹ = (X₁ * X₂⁻¹)⁻¹ := by
  rw [_root_.mul_inv_rev, inv_inv]

theorem printed_commute {G : Type*} [Group G] (X₁ X₂ : G) :
    Commute (X₁ * X₂⁻¹) (X₂ * X₁⁻¹) := by
  rw [printed_inverse X₁ X₂]
  exact (Commute.refl _).inv_right

theorem phase_not_axis :
    phase3 ≠ axis top Complex.I Complex.norm_I := by
  intro he
  have h := congrArg (fun w : U₃ => w.val unit unit) he
  change phase3.val unit unit = diagonal (mark top Complex.I) unit unit at h
  rw [phase3_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
  have hi : Complex.I ≠ 1 := by
    intro h₀
    simpa using congrArg Complex.im h₀
  apply hi
  simpa [mark, top, unit] using h

end

end

end FTQCLean.AharonovBenOr.CSSGates
