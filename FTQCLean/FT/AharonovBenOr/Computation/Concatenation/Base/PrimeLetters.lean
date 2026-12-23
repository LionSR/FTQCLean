/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Complete
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Work
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Subalphabet
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Workspace
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Channel
import FTQCLean.FT.AharonovBenOr.Computation.Code.Facilities

/-!
# A universal set of letters which contains the gates of the polynomial library

Definition 20 asks for a finite universal set of unitaries of one common arity. The gates of the
polynomial library act on one, two or three sites. Each of them is placed here on the first sites of
a register of five, with the identity on the others, and these matrices are added to the universal
set of Section 9 on five sites. The resulting set is closed under inverses, and it is exactly
interchangeable with the gates of the library: in three ticks, every letter is a circuit over the
gates of the library, and every gate of the library is a circuit over the letters with preparation
of blanks, waiting and discarding.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A : Ports} {X Y : Type}

/-- View a register through the words on its ports. -/
def Wiring.expose (L : Layout Q X) : Wiring L (Script.bus Q L.ports) :=
  ⟨Equiv.refl _, L.unpack.symm, fun _ _ => rfl⟩

/-- Split the sites of a register in two parts. -/
def Wiring.divide {n : Ports} {C : Ports} (e : n ≃ A ⊕ C) :
    Wiring (Script.bus Q n) ((Script.bus Q A).pair (Script.bus Q C)) :=
  ⟨e.symm, PolynomialDensity.cut Q e, fun x i => by cases i <;> rfl⟩

namespace Target

variable (T : SetUp Q) (u : T.letters) {L : Layout Q X} {M : Layout Q Y}
  [Nonempty L.ports] [Nonempty M.ports] (w : Wiring (Script.bus Q T.arity) (L.pair M))

/-- Apply a letter to a register and blank sites, and discard the blank sites. -/
def borrow : Program (alphabet T) L L :=
  ((allocate T L M).seq ((unitary T u).route w.symm w.symm)).seq (release T L M)

theorem borrow_time : (borrow T u w).time = 3 := by
  have ha : (allocate T L M).time = 1 := by
    rw [allocate, Program.route_time, Program.par_time, hold_time]
  have hr : (release T L M).time = 1 := by
    rw [release, Program.route_time, Program.par_time, hold_time]
  rw [borrow, Program.seq_time, Program.seq_time, ha, hr]
  rfl

/-- If a letter is `V` on the register and the identity on the remaining sites, then the circuit
which borrows the remaining sites is `V`. -/
theorem borrow_line [DecidableEq Y] {V : Matrix X X ℂ}
    (h : u.val.val = (V ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix w.basis w.basis) :
    (borrow T u w).Line V := by
  classical
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  intro R hR
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean hR
  have hu := (allocate_matrix T L M).seq ((unitary_matrix T u).route w.symm w.symm)
  rw [hu A ha, h]
  obtain ⟨y, rfl⟩ := release_matrix T L M hb
  refine ⟨if y = origin T M then 1 else 0, ?_⟩
  ext a b
  rw [← Matrix.mul_assoc, PolynomialMachine.post_map]
  change ∑ z : X × Y, PolynomialMachine.selectRow X y a z *
    (V ⊗ₖ (1 : Matrix Y Y ℂ)) (w.basis (w.basis.symm z)) (w.basis (w.basis.symm (b, _))) = _
  rw [sum_eq_single (a, y)]
  · simp only [Equiv.apply_symm_apply, PolynomialMachine.selectRow, Matrix.of_apply, and_self,
      ite_true, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨c, d⟩ _ hc
    have : ¬ (a = c ∧ y = d) := fun hh => hc (by rw [hh.1, hh.2])
    simp only [PolynomialMachine.selectRow, Matrix.of_apply, this, ite_false, zero_mul]
  exact fun hh => (hh (mem_univ _)).elim

end Target

namespace ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary.PolynomialFrame PrimeGates ReversibleArithmetic
open PolynomialDensity (permutation located factor factor_entry Universal ScalarSet cut)
open PolynomialMachine (registers cell threeCells)

variable {p : ℕ} [Fact p.Prime]

local notation "κ" => ZMod p
local notation "G₁" => polynomialAlphabet p

/-! ### The gates on one and two sites -/

/-- The unitary gates of the library on one or two sites. -/
abbrev Core (p : ℕ) := Sigma (FieldGate p) ⊕ (ZMod p)ˣ

namespace Core

/-- Whether the gate acts on two sites. -/
def wide : Core p → Bool
  | .inl g => g.1
  | .inr _ => false

/-- The sites of the gate. -/
def ports (c : Core p) : Ports := width c.wide

/-- The gate as a symbol of the library. -/
def symbol : Core p → (G₁).Symbol
  | .inl g => .inl g
  | .inr a => .inr (.fourier a)

/-- The matrix of a gate. -/
def unit : (c : Core p) → Matrix.unitaryGroup (Wire c.ports (fieldPorts p)) ℂ
  | .inl g => ⟨g.2.matrix, Matrix.mem_unitaryGroup_iff'.mpr g.2.gram⟩
  | .inr a => ⟨rotation a, by
      have h := rotation_tp a
      rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at h
      exact Matrix.mem_unitaryGroup_iff'.mpr h⟩

/-- The sites of a register of five beside those of the gate. -/
def spare : Bool → Ports
  | false => .of (Fin 4)
  | true => .of (Fin 3)

theorem spare_card (b : Bool) : Fintype.card five = Fintype.card (width b ⊕ spare b) := by
  cases b <;> rfl

instance (b : Bool) : Nonempty (width b) := by
  cases b
  · exact ⟨()⟩
  exact ⟨none⟩

instance (b : Bool) : Nonempty (spare b) := by
  cases b
  · exact ⟨(0 : Fin 4)⟩
  exact ⟨(0 : Fin 3)⟩

/-- A fixed place for a gate in a register of five sites. -/
def place (b : Bool) : five ≃ width b ⊕ spare b := Fintype.equivOfCardEq (spare_card b)

/-- The gate on five sites, with the identity on the sites it does not touch. -/
def pad (c : Core p) : Matrix.unitaryGroup (Wire five (fieldPorts p)) ℂ :=
  located (cut (fieldPorts p) (place c.wide)) c.unit

theorem pad_matrix (c : Core p) : c.pad.val =
    (c.unit.val ⊗ₖ (1 : Act (fieldPorts p) (spare c.wide) (spare c.wide))).submatrix
      (Wiring.divide (Q := fieldPorts p) (place c.wide)).basis
      (Wiring.divide (Q := fieldPorts p) (place c.wide)).basis := rfl

theorem unit_mul {b : Bool} {g g' : FieldGate p b} (h : g'.matrix * g.matrix = 1) :
    pad (.inl ⟨b, g'⟩) = (pad (.inl ⟨b, g⟩))⁻¹ := by
  let u : Matrix.unitaryGroup (Wire (width b) (fieldPorts p)) ℂ := unit (.inl ⟨b, g⟩)
  let v : Matrix.unitaryGroup (Wire (width b) (fieldPorts p)) ℂ := unit (.inl ⟨b, g'⟩)
  have hv : v = u⁻¹ := eq_inv_of_mul_eq_one_left (Subtype.ext h)
  change located (cut (fieldPorts p) (place b)) v = (located (cut (fieldPorts p) (place b)) u)⁻¹
  rw [hv, map_inv]

theorem perm_mul {A : Ports} (e e' : Equiv.Perm (Wire A (fieldPorts p)))
    (he : ∀ x, e' (e x) = x) :
    (forwardMatrix e' * forwardMatrix e : Act (fieldPorts p) A A) = 1 := by
  rw [PolynomialMachine.perm_seq, show e.trans e' = Equiv.refl _ from Equiv.ext he,
    PolynomialMachine.perm_id]

theorem phase_mul {A : Ports} (f f' : Wire A (fieldPorts p) → ZMod p)
    (he : ∀ x, f' x + f x = 0) :
    (Matrix.diagonal (fun x => QuditPauli.phaseChar p (f' x)) *
      Matrix.diagonal (fun x => QuditPauli.phaseChar p (f x)) : Act (fieldPorts p) A A) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [← AddChar.map_add_eq_mul, he, AddChar.map_zero_eq_one, Matrix.diagonal_one]

theorem gate_inverse {b : Bool} (g : FieldGate p b) :
    ∃ g' : FieldGate p b, g'.matrix * g.matrix = 1 := by
  cases g with
  | idle => exact ⟨.idle, Matrix.one_mul _⟩
  | shift a =>
    exact ⟨.shift (-a), perm_mul _ _ fun x => funext fun _ =>
      add_neg_cancel_right (show ZMod p from x ()) a⟩
  | scale a =>
    exact ⟨.scale a⁻¹, perm_mul _ _ fun x => funext fun _ =>
      a.inv_mul_cancel_left (show ZMod p from x ())⟩
  | plus => exact ⟨.minus, perm_mul _ _ (FieldGate.adder p).symm_apply_apply⟩
  | minus => exact ⟨.plus, perm_mul _ _ (FieldGate.adder p).apply_symm_apply⟩
  | reflect =>
    exact ⟨.reflect, perm_mul _ _ (FieldGate.onTwo (FieldGate.reflected p)).symm_apply_apply⟩
  | swap =>
    exact ⟨.swap, perm_mul _ _
      (FieldGate.onTwo (Equiv.prodComm (ZMod p) (ZMod p))).symm_apply_apply⟩
  | phase a =>
    exact ⟨.phase (-a), phase_mul _ _ fun x => by rw [neg_mul, neg_add_cancel]⟩
  | coupled a =>
    exact ⟨.coupled (-a), phase_mul _ _ fun x => by rw [neg_mul, neg_add_cancel]⟩

/-- The padded gates are closed under inverses. -/
theorem pad_inverse (c : Core p) : ∃ d : Core p, d.pad = c.pad⁻¹ := by
  rcases c with ⟨_, g⟩ | a
  · obtain ⟨g', h⟩ := gate_inverse g
    exact ⟨_, unit_mul h⟩
  let u (a : (ZMod p)ˣ) : Matrix.unitaryGroup (Wire (width false) (fieldPorts p)) ℂ :=
    unit (.inr a)
  have h : u (-a) = (u a)⁻¹ := by
    apply Subtype.ext
    change rotation (-a) = (rotation a)ᴴ
    exact congrArg (fun M : Mat (fieldPorts p) (fieldPorts p) =>
      M.submatrix (oneBasis (fieldPorts p)) (oneBasis (fieldPorts p))) (weighted_adjoint a).symm
  refine ⟨.inr (-a), ?_⟩
  change located (cut (fieldPorts p) (place false)) (u (-a)) =
    (located (cut (fieldPorts p) (place false)) (u a))⁻¹
  rw [h, map_inv]

instance : Finite (Core p) := by
  let f : (Fin 5 ⊕ ZMod p ⊕ (ZMod p)ˣ ⊕ ZMod p ⊕ ZMod p) ⊕ (ZMod p)ˣ → Core p
    | .inl (.inl 0) => .inl ⟨_, .idle⟩
    | .inl (.inl 1) => .inl ⟨_, .plus⟩
    | .inl (.inl 2) => .inl ⟨_, .minus⟩
    | .inl (.inl 3) => .inl ⟨_, .reflect⟩
    | .inl (.inl 4) => .inl ⟨_, .swap⟩
    | .inl (.inr (.inl a)) => .inl ⟨_, .shift a⟩
    | .inl (.inr (.inr (.inl a))) => .inl ⟨_, .scale a⟩
    | .inl (.inr (.inr (.inr (.inl a)))) => .inl ⟨_, .phase a⟩
    | .inl (.inr (.inr (.inr (.inr a)))) => .inl ⟨_, .coupled a⟩
    | .inr a => .inr a
  refine Finite.of_surjective f ?_
  rintro (⟨_, g⟩ | a)
  · cases g with
    | idle => exact ⟨.inl (.inl 0), rfl⟩
    | plus => exact ⟨.inl (.inl 1), rfl⟩
    | minus => exact ⟨.inl (.inl 2), rfl⟩
    | reflect => exact ⟨.inl (.inl 3), rfl⟩
    | swap => exact ⟨.inl (.inl 4), rfl⟩
    | shift a => exact ⟨.inl (.inr (.inl a)), rfl⟩
    | scale a => exact ⟨.inl (.inr (.inr (.inl a))), rfl⟩
    | phase a => exact ⟨.inl (.inr (.inr (.inr (.inl a)))), rfl⟩
    | coupled a => exact ⟨.inl (.inr (.inr (.inr (.inr a)))), rfl⟩
  exact ⟨.inr a, rfl⟩

end Core

/-! ### The letters -/

/-- The universal letters of Section 9 on five sites together with the padded gates. -/
def letters (p : ℕ) [Fact p.Prime] : Set (Matrix.unitaryGroup (Wire five (fieldPorts p)) ℂ) :=
  symmetric p ∪ Set.range Core.pad

/-- The target hardware: letters of arity five, blanks in the state `0`. -/
def primeSetUp (p : ℕ) [Fact p.Prime] : SetUp (fieldPorts p) where
  blank := (0 : ZMod p)
  arity := five
  letters := letters p

theorem letters_finite : (primeSetUp p).letters.Finite :=
  symmetric_finite.union (Set.finite_range _)

/-- The letters are closed under inverses and generate a projectively dense group. -/
theorem primeSetUp_valid (hp : 3 < p) : (primeSetUp p).Valid := by
  have h := valid hp
  refine ⟨h.alphabet_size, h.fan_in, ?_, ?_⟩
  · rintro _ (hg | ⟨c, rfl⟩)
    · exact .inl (h.universal.inverse _ hg)
    obtain ⟨d, hd⟩ := c.pad_inverse
    exact .inr ⟨d, hd⟩
  exact h.universal.projective.mono (Subgroup.closure_mono
    (Set.union_subset_union_left _ Set.subset_union_left))

/-- Every letter is a gate of the target alphabet. -/
theorem primeSetUp_letters : Letters (alphabet (primeSetUp p)) (primeSetUp p) :=
  fun u => Alphabet.contains_self (alphabet (primeSetUp p)) (.apply u)

end ComputationCode.PolynomialBase

end

end FTQCLean.AharonovBenOr.LevelReduction
