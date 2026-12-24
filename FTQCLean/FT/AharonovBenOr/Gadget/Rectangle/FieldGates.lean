/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.SUMThreshold

/-!
# Rectangles for the field gates of the polynomial code

The gates of Lemma 1 and of Sections 4.2 and 4.4, their protected procedures, and a library for the
polynomial alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p

section

local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

/-!
## The finite field gates of Lemma 1

These are one- or two-letter devices, with logical and physical
symbols distinguished by the arguments to the two phase gates.
Nonzero multipliers carry their inverse. The extra identity symbol
is a one-letter physical wait.
-/

section

open ReversibleArithmetic

def width : Bool → Ports
  | false => one
  | true => two

inductive FieldGate (p : ℕ) : Bool → Type
  | idle : FieldGate p false
  | shift (a : ZMod p) : FieldGate p false
  | scale (a : (ZMod p)ˣ) : FieldGate p false
  | plus : FieldGate p true
  | minus : FieldGate p true
  | reflect : FieldGate p true
  | swap : FieldGate p true
  | phase (a : ZMod p) : FieldGate p false
  | coupled (a : ZMod p) : FieldGate p true

namespace FieldGate

variable {b : Bool}

def onOne (e : Equiv.Perm Q) : Equiv.Perm (LevelReduction.Wire one Σp) :=
  (oneBasis Σp).trans (e.trans (oneBasis Σp).symm)

def onTwo (e : Equiv.Perm Log) : Equiv.Perm (LevelReduction.Wire two Σp) :=
  (twoBasis Σp).trans (e.trans (twoBasis Σp).symm)

def adder (p : ℕ) [Fact p.Prime] := onTwo (controlledAdd (id : ZMod p → ZMod p))

def letter (a : Σp) : Q := a

/-- The map printed as item 3 of §4.2. The group inverse of SUM
is instead the subtraction, given separately by `minus`. -/
def reflected (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun x := (x.1, x.1 - x.2)
  invFun x := (x.1, x.1 - x.2)
  left_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv _ := Prod.ext rfl (sub_sub_cancel _ _)

def linear (a : Q) (x : LevelReduction.Wire one Σp) : ℂ :=
  QuditPauli.phaseChar p (a * letter (x ()))

def quadratic (a : Q) (x : LevelReduction.Wire two Σp) : ℂ :=
  QuditPauli.phaseChar p (a * (letter (x none) * letter (x (some ()))))

def matrix : {b : Bool} → FieldGate p b → Act Σp (width b) (width b)
  | _, .idle => 1
  | _, .shift a => forwardMatrix (onOne (Equiv.addRight a))
  | _, .scale a => forwardMatrix (onOne a.mulLeft)
  | _, .plus => forwardMatrix (adder p)
  | _, .minus => forwardMatrix (adder p).symm
  | _, .reflect => forwardMatrix (onTwo (reflected p))
  | _, .swap => forwardMatrix (onTwo (Equiv.prodComm _ _))
  | _, .phase a => Matrix.diagonal (linear a)
  | _, .coupled a => Matrix.diagonal (quadratic a)

def weighted (t : Q) : {b : Bool} → FieldGate p b → FieldGate p b
  | _, .phase a => .phase (a * t)
  | _, .coupled a => .coupled (a * t)
  | _, g => g

theorem plus_matrix : matrix (.plus : FieldGate p true) = sumOnWires p := by
  change forwardMatrix (adder p) = sumOnWires p
  ext x y
  rw [forward_entry]
  change _ = if (letter (x none), letter (x (some ())) - letter (x none)) =
    (letter (y none), letter (y (some ()))) then 1 else 0
  apply ite_congr
  · exact propext ((twoBasis Σp).injective.eq_iff.symm)
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem phase_norm (x : Q) : star (QuditPauli.phaseChar p x) * QuditPauli.phaseChar p x = 1 := by
  rw [GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem gram (g : FieldGate p b) : g.matrixᴴ * g.matrix = 1 := by
  cases g
  · simp [matrix]
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact phase_gram (fun _ => phase_norm _)
  exact phase_gram (fun _ => phase_norm _)

theorem tp (g : FieldGate p b) : (KrausFamily.single g.matrix).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, g.gram]

/-- Additional symbols are kept visible and require their own recipes. -/
def extend (G : Alphabet Σp) : Alphabet Σp where
  Symbol := (Sigma (FieldGate p)) ⊕ G.Symbol
  input := Sum.elim (fun g => width g.1) G.input
  output := Sum.elim (fun g => width g.1) G.output
  gate
    | .inl ⟨_, g⟩ => KrausFamily.single g.matrix
    | .inr g => G.gate g
  complete
    | .inl ⟨_, g⟩ => g.tp
    | .inr g => G.complete g

def port (G : Alphabet Σp) (g : FieldGate p b) : Primitive (extend G) g.matrix :=
  Primitive.symbol (G := extend G) (Sum.inl ⟨b, g⟩) g.matrix rfl

end FieldGate

end

/-!
## Encoders by cosets

Let `K` be a linear code. The column `a` of `cosetEncoder K` is the uniform superposition over the
coset `a + K` of the constant word `a`. The affine gates and the exchange are the same gates in
every column. If the form `∑ i, w i * x i * y i` has the value `a * b` on the words of `a + K` and
`b + K`, then the phase gates are phase gates in every column, with angles multiplied by the weights
`w i`.
-/

section

open FieldGate ReversibleArithmetic

variable (K : LinearCode (ZMod p) I)

/-- The encoder of a letter by a coset. -/
def cosetEncoder : Matrix (I → Q) Q ℂ := Matrix.of fun x a =>
  syndromeTarget K.toAddSubgroup (x - fun _ => a)

local notation "E" => cosetEncoder K

omit [Fintype I] [DecidableEq I] in
theorem coset_shift (a c : Q) (x : I → Q) : E (fun i => x i + -c) a = E x (a + c) := by
  change syndromeTarget _ ((fun i => x i + -c) - fun _ => a) =
    syndromeTarget _ (x - fun _ => a + c)
  congr 1
  funext i
  change x i + -c - a = x i - (a + c)
  abel

omit [Fintype I] [DecidableEq I] in
theorem coset_scale (a : Q) (c : Qˣ) (x : I → Q) :
    E (fun i => (↑c⁻¹ : Q) * x i) a = E x (↑c * a) := by
  classical
  have hw : (fun i => (↑c⁻¹ : Q) * x i) - (fun _ => a) =
      (↑c⁻¹ : Q) • (x - fun _ => ↑c * a) := by
    funext i
    change _ - a = (↑c⁻¹ : Q) * (x i - ↑c * a)
    rw [mul_sub, c.inv_mul_cancel_left]
  have he : (↑c⁻¹ : Q) • (x - fun _ => ↑c * a) ∈ K ↔ (x - fun _ => ↑c * a) ∈ K := by
    refine ⟨fun h => ?_, fun h => K.smul_mem _ h⟩
    have ht := K.smul_mem (c : Q) h
    rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at ht
  change syndromeTarget K.toAddSubgroup ((fun i => (↑c⁻¹ : Q) * x i) - fun _ => a) =
    syndromeTarget K.toAddSubgroup (x - fun _ => ↑c * a)
  rw [hw]
  exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)

omit [Fintype I] [DecidableEq I] in
theorem coset_sum (a b : Q) (x y : I → Q) : E x a * E (y - x) b = E x a * E y (b + a) := by
  classical
  by_cases hx : x - (fun _ => a) ∈ K
  · have hw : (y - x) - (fun _ => b) = (y - fun _ => b + a) - (x - fun _ => a) := by
      funext i
      change y i - x i - b = y i - (b + a) - (x i - a)
      abel
    have hm : (y - fun _ => b + a) - (x - fun _ => a) ∈ K.toAddSubgroup ↔
        (y - fun _ => b + a) ∈ K.toAddSubgroup :=
      K.sub_mem_iff_left hx
    refine congrArg (E x a * ·) ?_
    change syndromeTarget K.toAddSubgroup _ = syndromeTarget K.toAddSubgroup _
    rw [hw]
    exact ite_congr (propext hm) (fun _ => rfl) (fun _ => rfl)
  · rw [show E x a = 0 from ite_eq_right hx, zero_mul, zero_mul]

omit [Fintype I] [DecidableEq I] in
theorem coset_of_nonzero {x : I → Q} {a : Q} (h : E x a ≠ 0) : (x - fun _ => a) ∈ K :=
  of_not_not fun hn => h (ite_eq_right hn)

/-- A map from letters to words, as a map between the words of the alphabet. -/
abbrev blockEncoder (T : Matrix (I → Q) Q ℂ) : Mat (words Γi Σp) Σp := T

theorem unary_fibers {T : Matrix (I → Q) Q ℂ} (e : Equiv.Perm Q)
    (h : ∀ (x : I → Q) (a : Q), T (fun i => e.symm (x i)) a = T x (e a)) :
    Encodes (blockEncoder T) (fun _ => forwardMatrix (onOne e)) (forwardMatrix (onOne e)) := by
  apply encodes_forward
  intro x y
  change (∏ a : Unit, T (byColumn (S := Γi) (fun _ => (onOne e).symm) x a) (y a)) =
      ∏ a : Unit, T (x a) (onOne e y a)
  rw [Fintype.prod_unique, Fintype.prod_unique]
  exact h _ _

theorem binary_fibers {T : Matrix (I → Q) Q ℂ} (e : Equiv.Perm Log)
    (h : ∀ (x y : I → Q) (a b : Q),
      T (fun i => (e.symm (x i, y i)).1) a * T (fun i => (e.symm (x i, y i)).2) b =
        T x (e (a, b)).1 * T y (e (a, b)).2) :
    Encodes (blockEncoder T) (fun _ => forwardMatrix (onTwo e)) (forwardMatrix (onTwo e)) := by
  apply encodes_forward
  intro x y
  change (∏ a : Option Unit, T (byColumn (S := Γi) (fun _ => (onTwo e).symm) x a) (y a)) =
      ∏ a : Option Unit, T (x a) (onTwo e y a)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_unique, Fintype.prod_unique]
  exact h _ _ _ _

omit [DecidableEq I] in
/-- The linear form is the value of the bilinear one at the constant word `1`. -/
theorem coset_linear {w : I → Q}
    (h : ∀ x y a b, E x a ≠ 0 → E y b ≠ 0 → ∑ i, w i * (x i * y i) = a * b) {x : I → Q} {a : Q}
    (hx : E x a ≠ 0) : ∑ i, w i * x i = a := by
  have h₁ : E (fun _ => 1) 1 ≠ 0 := by
    have h₀ : syndromeTarget K.toAddSubgroup 0 ≠ 0 := by
      rw [syndromeTarget, ite_eq_left (zero_mem _)]
      intro h₂
      have h₃ := syndromeAmplitude_star_mul K.toAddSubgroup
      rw [h₂, mul_zero, eq_comm, inv_eq_zero] at h₃
      exact (Nat.cast_ne_zero.mpr (Nat.card_pos (α := K.toAddSubgroup)).ne') h₃
    have h₄ : ((fun _ : I => (1 : Q)) - fun _ => 1) = 0 := sub_self _
    change syndromeTarget K.toAddSubgroup ((fun _ : I => (1 : Q)) - fun _ => 1) ≠ 0
    rwa [h₄]
  have h₂ := h x (fun _ => 1) a 1 hx h₁
  simpa only [mul_one] using h₂

private theorem encoded_id {D S A : Ports} (c : Mat (words S D) D) :
    Encodes c (fun _ => (1 : Act D A A)) 1 := by
  refine ⟨fun _ => by simp, ?_⟩
  rw [weave_one, LevelReduction.blocks, Matrix.submatrix_one_equiv,
    Matrix.one_mul, Matrix.mul_one]

/-- The gates of a field on the blocks of a coset encoder: apply the gate, with its angle multiplied
by the weight, in every column. -/
theorem encodes_gate {w : I → Q}
    (h : ∀ x y a b, E x a ≠ 0 → E y b ≠ 0 → ∑ i, w i * (x i * y i) = a * b) {b : Bool} :
    ∀ g : FieldGate p b, Encodes (blockEncoder E) (fun i => (weighted (w i) g).matrix) g.matrix
  | .idle => encoded_id (D := Σp) (S := Γi) (A := one) (blockEncoder E)
  | .shift c => unary_fibers (Equiv.addRight c) fun x a => coset_shift K a c x
  | .scale c => unary_fibers c.mulLeft fun x a => coset_scale K a c x
  | .plus => binary_fibers (controlledAdd id) fun x y a b => coset_sum K a b x y
  | .minus => by
    refine binary_fibers (controlledAdd id).symm fun x y a b => ?_
    have ht := coset_sum K a (b - a) x (y + x)
    rw [add_sub_cancel_right, sub_add_cancel] at ht
    exact ht.symm
  | .reflect => by
    refine binary_fibers (reflected p) fun x y a b => ?_
    have he : E (x - y) b = E (y - x) (-b) := by
      have h := coset_scale K b (-1) (y - x)
      simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul,
        ← Pi.neg_def, neg_sub] using h
    change E x a * E (x - y) b = E x a * E y (a - b)
    rw [he, sub_eq_add_neg a b, add_comm a]
    exact coset_sum K a (-b) x y
  | .swap => binary_fibers (Equiv.prodComm _ _) fun x y a b => mul_comm (E y a) (E x b)
  | .phase c => by
    refine encodes_diagonal _ _ _ (fun _ _ => phase_norm _) fun x y hx => ?_
    have h₁ := coset_linear K h (hx ())
    change ∏ i, QuditPauli.phaseChar p (c * w i * letter (x () i)) =
      QuditPauli.phaseChar p (c * letter (y ()))
    rw [← AddChar.map_sum_eq_prod]
    refine congrArg _ ((Finset.sum_congr rfl fun i _ => mul_assoc _ _ _).trans ?_)
    rw [← Finset.mul_sum]
    exact congrArg (c * ·) h₁
  | .coupled c => by
    refine encodes_diagonal _ _ _ (fun _ _ => phase_norm _) fun x y hx => ?_
    have h₁ := h _ _ _ _ (hx none) (hx (some ()))
    change ∏ i, QuditPauli.phaseChar p (c * w i * (letter (x none i) * letter (x (some ()) i))) =
      QuditPauli.phaseChar p (c * (letter (y none) * letter (y (some ()))))
    rw [← AddChar.map_sum_eq_prod]
    refine congrArg _ ((Finset.sum_congr rfl fun i _ => mul_assoc _ _ _).trans ?_)
    rw [← Finset.mul_sum]
    exact congrArg (c * ·) h₁

end

/-!
## The polynomial code

Its words are the values of polynomials, and the weights are the interpolation coefficients.
-/

section

omit [DecidableEq I] in
theorem shift_fiber (a c : Q) (x : W) :
    f.encodeWord (fun i => x i + -c) a = f.encodeWord x (a + c) :=
  coset_shift (zeroLabelCode f.points f.nz f.degree) a c x

omit [DecidableEq I] in
theorem scale_fiber (a : Q) (c : Qˣ) (x : W) :
    f.encodeWord (fun i => (↑c⁻¹ : Q) * x i) a = f.encodeWord x (↑c * a) :=
  coset_scale (zeroLabelCode f.points f.nz f.degree) a c x

/-- The encoder as a map between words of the alphabet. -/
abbrev encoder : Mat (words (positionsOf I) (fieldPorts p)) (fieldPorts p) :=
  blockEncoder f.encodeWord

omit [DecidableEq I] in
theorem fiber_of_nonzero {x : W} {a : Q} (h : f.encodeWord x a ≠ 0) :
    ∃ g : PolyFiber Q f.degree a, ∀ i, g.poly.eval (f.points i) = x i := by
  apply (mem_polynomialLabelFiber_iff f.points f.nz _ _ _).mp
  exact of_not_not fun hn => h (ite_eq_right hn)

theorem quadratic_fiber {x y : W} {a b : Q}
    (h : f.encodeWord x a ≠ 0) (k : f.encodeWord y b ≠ 0) :
    ∑ i, (f.weights i : Q) * (x i * y i) = a * b := by
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero h
  obtain ⟨r, hr⟩ := f.fiber_of_nonzero k
  have hd := poly_mul_in_range (I := I) g.natDegree_le r.natDegree_le
    (by rw [f.length]; omega)
  have hh := polynomialFourierWeights_pairing p f.points f.inj f.nz _ _ hd
  simp only [hg, hr, PolyFiber.eval_zero] at hh
  exact hh

end

section

open FieldGate

/-!
## Charged field procedures for the recursive compiler

Each logical field gate uses two banks of physical recoveries and one
tick of one- or two-letter gates. The construction creates the last
tick itself, with one address per physical column. It takes no
equivalence or spread assumption about that tick.
-/

section

variable {b : Bool}

def angles (g : FieldGate p b) (i : I) := weighted (f.weights i) g

theorem lemma_one (g : FieldGate p b) :
    Encodes f.encoder (fun i => (f.angles g i).matrix) g.matrix :=
  encodes_gate (zeroLabelCode f.points f.nz f.degree)
    (fun _ _ _ _ hx hy => f.quadratic_fiber hx hy) g

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
variable (G : Alphabet (fieldPorts p)) {m : ℕ}

local instance rnlanesInst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

def lane (j : Γi ↪ Fin m) (g : FieldGate p b) :
    Stage (extend G) m Γi (width b) (width b) :=
  lay j _ fun i => port G (f.angles g i)

theorem lane_spec (j : Γi ↪ Fin m) (g : FieldGate p b) :
    Transverse j (fun i => (f.angles g i).matrix) (f.lane G j g) :=
  lay_spec j _ _

/-- Each width may use different relabellings of the recovery bank. -/
structure FieldBanks (m : ℕ) where
  first : ∀ b, Stage (extend G) m Γi (width b) (width b)
  second : ∀ b, Stage (extend G) m Γi (width b) (width b)
  slot : Bool → Γi ↪ Fin m
  front : ∀ b, f.RoutedRepair hp (first b)
  back : ∀ b, f.RoutedRepair hp (second b)

variable {f G hp} (B : f.FieldBanks hp G m)

def FieldBanks.protect (g : FieldGate p b) : Stage (extend G) m Γi (width b) (width b) :=
  (B.first b).thenDo ((B.second b).thenDo (f.lane G (B.slot b) g))

theorem FieldBanks.assemble (g : FieldGate p b) :
    f.Assembly hp hk (KrausFamily.single g.matrix) (B.protect g) :=
  .transverse (B.front b) (B.back b) (f.lane_spec G (B.slot b) g) (f.lemma_one g)

theorem FieldBanks.duration (g : FieldGate p b) :
    (B.protect g).ticks = (B.first b).ticks + ((B.second b).ticks + 1) := by
  rw [protect, Net.ticks, Net.ticks, (f.lane_spec G (B.slot b) g).ticks]

theorem FieldBanks.volume (g : FieldGate p b) :
    (B.protect g).events.length =
      (B.first b).events.length + ((B.second b).events.length + Fintype.card I) := by
  have hs := f.lane_spec G (B.slot b) g
  have he : (f.lane G (B.slot b) g).events.toFinset = univ.map (B.slot b) := by
    ext a
    rw [List.mem_toFinset, hs.used, Finset.mem_map]
    simp only [mem_univ, true_and]
  rw [protect, Net.events, Net.events, List.length_append, List.length_append,
    ← List.toFinset_card_of_nodup hs.once, he, Finset.card_map, Finset.card_univ]
  rfl

end

/-!
## One recovery circuit suffices for the field banks

Four disjoint copies are available for a two-letter gate, with a
separate set of addresses for the physical gate tick. A one-letter
gate leaves two copies unused and never samples those locations.
-/

section

variable {n m : ℕ}

abbrev Packing (I : Type) (n m : ℕ) := ((Bool × Bool × Fin n) ⊕ I) ↪ Fin m

def packing (h : 4 * n + Fintype.card I ≤ m) : Packing I n m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega))

def repairSlot (e : Packing I n m) (pass row : Bool) : Fin n ↪ Fin m :=
  ⟨fun j => e (.inl (pass, row, j)), fun _ _ h =>
    congrArg Prod.snd (congrArg Prod.snd (Sum.inl.inj (e.injective h)))⟩

def gateSlot (e : Packing I n m) : Γi ↪ Fin m :=
  ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩

def asTwo : two ≃ side one one where
  toFun
    | none => .inl ()
    | some _ => .inr ()
  invFun
    | .inl _ => none
    | .inr _ => some ()
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

variable [Nonempty I] (hp : 0 < f.degree) (G : Alphabet (fieldPorts p))

structure RecoveryCircuit (n : ℕ) where
  net : Stage (extend G) n Γi one one
  wired : f.RoutedRepair hp net
  once : net.events.Nodup
  timed : net.Timed

namespace RecoveryCircuit

variable {f hp G} (u : f.RecoveryCircuit hp G n) (e : Packing I n m)

def copyBank (pass : Bool) : ∀ b, Stage (extend G) m Γi (width b) (width b)
  | false => u.net.index (repairSlot e pass false)
  | true => moveStage asTwo (pairStages (u.net.index (repairSlot e pass false))
      (u.net.index (repairSlot e pass true)))

theorem copy_wired (pass b : Bool) : f.RoutedRepair hp (u.copyBank e pass b) := by
  cases b
  · exact .index _ u.wired
  exact .move asTwo (.pair (.index _ u.wired) (.index _ u.wired))

def banks : f.FieldBanks hp G m where
  first := u.copyBank e false
  second := u.copyBank e true
  slot _ := gateSlot e
  front := u.copy_wired e false
  back := u.copy_wired e true

theorem copy_mem (pass b : Bool) {x : Fin m} (h : x ∈ (u.copyBank e pass b).events) :
    ∃ row i, e (.inl (pass, row, i)) = x := by
  cases b
  · change x ∈ (u.net.index (repairSlot e pass false)).events at h
    rw [Net.events_index] at h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact ⟨false, i, hi⟩
  simp only [copyBank, moveStage, pairStages, Net.events, Net.events_index,
    List.mem_append, List.mem_map] at h
  rcases h with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
  · exact ⟨false, i, hi⟩
  exact ⟨true, i, hi⟩

theorem copy_once (pass b : Bool) : (u.copyBank e pass b).events.Nodup := by
  cases b
  · change (u.net.index (repairSlot e pass false)).events.Nodup
    rw [Net.events_index]
    exact u.once.map (repairSlot e pass false).injective
  simp only [copyBank, moveStage, pairStages, Net.events, Net.events_index]
  refine List.nodup_append.mpr ⟨u.once.map (repairSlot e pass false).injective,
    u.once.map (repairSlot e pass true).injective, ?_⟩
  intro x h y k hxy
  subst y
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, _, hj⟩ := List.mem_map.mp k
  have ht : Sum.inl (pass, true, j) = (Sum.inl (pass, false, i) : _ ⊕ I) := e.injective hj
  cases ht

theorem copy_cost (pass b : Bool) :
    (u.copyBank e pass b).Timed ∧
    (u.copyBank e pass b).ticks = u.net.ticks ∧
    (u.copyBank e pass b).space = Fintype.card (width b) * u.net.space ∧
    (u.copyBank e pass b).events.length =
      Fintype.card (width b) * u.net.events.length := by
  have h1 : Fintype.card (width false) = 1 := Fintype.card_unit
  have h2 : Fintype.card (width true) = 2 := by
    change Fintype.card (Option Unit) = 2
    rw [Fintype.card_option, Fintype.card_unit]
  cases b
  · let v := u.net.index (repairSlot e pass false)
    rw [h1, one_mul, one_mul]
    change v.Timed ∧ v.ticks = _ ∧ v.space = _ ∧ v.events.length = _
    exact ⟨(Net.timed_index _ _).mpr u.timed, Net.ticks_index _ _,
      Net.space_index _ _, by rw [show v.events = _ from Net.events_index _ _, List.length_map]⟩
  simp only [copyBank, moveStage, pairStages, Net.Timed, Net.ticks,
    Net.space, Net.events, Net.events_index, Net.timed_index, Net.ticks_index,
    Net.space_index, List.length_append, List.length_map, h2, u.timed,
    two_mul, max_self, and_self]

end RecoveryCircuit

end

/-!
## Exact times and resource bounds for all field symbols

Each level expansion reuses an address space across distinct parents.
Within a recipe only the actual locations count. Neither unused
addresses nor an unused row of a one-letter gate enter its volume.
-/

namespace RecoveryCircuit

variable [Nonempty I] {f} {hp : 0 < f.degree} {G : Alphabet (fieldPorts p)}
    {n m : ℕ} {b : Bool} (u : f.RecoveryCircuit hp G n) (e : Packing I n m)

theorem tick_once {C : Ports} {v : Stage (extend G) m Γi (width b) C}
    (hs : Tick (gateSlot e) v) :
    ((u.copyBank e false b).thenDo ((u.copyBank e true b).thenDo v)).events.Nodup := by
  have cut (pass : Bool) : List.Disjoint (u.copyBank e pass b).events
      v.events := by
    intro x hx hy
    obtain ⟨r, i, hi⟩ := u.copy_mem e pass b hx
    obtain ⟨j, hj⟩ := (hs.used _).mp hy
    exact Sum.inl_ne_inr (e.injective (hi.trans hj.symm))
  refine List.nodup_append'.mpr ⟨u.copy_once e false b,
    List.nodup_append'.mpr ⟨u.copy_once e true b, hs.once, cut true⟩, ?_⟩
  intro x hx hy
  rcases List.mem_append.mp hy with hr | hr
  · obtain ⟨r, i, hi⟩ := u.copy_mem e false b hx
    obtain ⟨s, j, hj⟩ := u.copy_mem e true b hr
    cases e.injective (hi.trans hj.symm)
  exact cut false hx hr

theorem field_once (g : FieldGate p b) : ((u.banks e).protect g).events.Nodup :=
  u.tick_once e (f.lane_spec G (gateSlot e) g).toTick

theorem field_timed (g : FieldGate p b) : ((u.banks e).protect g).Timed :=
  ⟨(u.copy_cost e false b).1, (u.copy_cost e true b).1, (f.lane_spec G (gateSlot e) g).timed⟩

theorem field_ticks (g : FieldGate p b) :
    ((u.banks e).protect g).ticks = u.net.ticks + (u.net.ticks + 1) := by
  rw [FieldBanks.duration]
  exact congrArg₂ Nat.add (u.copy_cost e false b).2.1
    (congrArg (· + 1) (u.copy_cost e true b).2.1)

theorem field_space (g : FieldGate p b) :
    ((u.banks e).protect g).space =
      Fintype.card (width b) * max u.net.space (Fintype.card I) := by
  change max (u.copyBank e false b).space (max (u.copyBank e true b).space
    (f.lane G (gateSlot e) g).space) = _
  rw [(u.copy_cost e false b).2.2.1, (u.copy_cost e true b).2.2.1,
    (f.lane_spec G (gateSlot e) g).space, max_self, ← max_assoc,
    max_self, mul_max_of_nonneg _ _ (Nat.zero_le _),
    Nat.mul_comm (Fintype.card (positionsOf I).Carrier)]
  rfl

theorem field_volume (g : FieldGate p b) :
    ((u.banks e).protect g).events.length =
      2 * Fintype.card (width b) * u.net.events.length + Fintype.card I := by
  rw [FieldBanks.volume]
  change (u.copyBank e false b).events.length +
    ((u.copyBank e true b).events.length + Fintype.card I) = _
  rw [(u.copy_cost e false b).2.2.2, (u.copy_cost e true b).2.2.2, mul_assoc, two_mul,
    add_assoc]

end RecoveryCircuit

end

/-!
## Why the controlled phase of §4.4 cannot close §4.6 as printed

At m = 3d+1 there are two degree-2d words of nonzero logical
labels with disjoint physical support. A product of arbitrary
diagonal two-letter matrices satisfies a multiplicative rectangle
identity on these words and zero. A logical controlled phase violates
it, even allowing an arbitrary nonzero common scalar.

This test concerns the last gate after degree increase in the
published teleportation argument. It does not concern the low-degree
case of Lemma 1, and does not exclude other teleportation circuits.
-/

section

open Polynomial

omit [DecidableEq I] in
theorem label_supported (g : Polynomial Q) (n : ℕ) (h : g.natDegree ≤ n) :
    polynomialLabelKet f.points f.nz n (g.eval 0) (fun i => g.eval (f.points i)) ≠ 0 := by
  have hm : (fun i => g.eval (f.points i)) - (fun _ : I => g.eval 0) ∈
      zeroLabelCode f.points f.nz n := by
    apply (mem_polynomialLabelFiber_iff _ _ _ _ _).mpr
    exact ⟨⟨⟨g, Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le h).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n))⟩, rfl⟩, fun _ => rfl⟩
  unfold polynomialLabelKet syndromeTarget
  have ht : (fun i => g.eval (f.points i)) - (fun _ : I => g.eval 0) ∈
      (zeroLabelCode f.points f.nz n).toAddSubgroup := hm
  rw [ite_eq_left ht]
  exact polynomialSampleScale_ne_zero f.points f.nz n

omit [DecidableEq I] in
theorem disjoint_high_words (hp : 0 < f.degree) :
    ∃ (x y : W) (a b : Q), a ≠ 0 ∧ b ≠ 0 ∧
      polynomialLabelKet f.points f.nz (2 * f.degree) a x ≠ 0 ∧
      polynomialLabelKet f.points f.nz (2 * f.degree) b y ≠ 0 ∧
      ∀ i, x i = 0 ∨ y i = 0 := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (n := 2 * f.degree) (by rw [card_univ, f.length]; omega)
  have ht : sᶜ.card ≤ 2 * f.degree := by
    rw [card_compl, f.length, hs]
    omega
  have left := locator_exact_zero_word f.points f.inj s (fun i _ => f.nz i)
  have right := locator_exact_zero_word f.points f.inj sᶜ (fun i _ => f.nz i)
  refine ⟨_, _, _, _, left.1, right.1, f.label_supported (locator f.points s) _
    (by rw [natDegree_locator, hs]), f.label_supported (locator f.points sᶜ) _
    (by rw [natDegree_locator]; exact ht), ?_⟩
  intro i
  by_cases hi : i ∈ s
  · exact Or.inl ((left.2 i).mpr hi)
  exact Or.inr ((right.2 i).mpr (mem_compl.mpr hi))

def HighPhase (c : Q) (D : I → Q → Q → ℂ) (r : ℂ) : Prop :=
  ∀ (x y : W) (a b : Q),
    polynomialLabelKet f.points f.nz (2 * f.degree) a x ≠ 0 →
    polynomialLabelKet f.points f.nz (2 * f.degree) b y ≠ 0 →
    (∏ i, D i (x i) (y i)) = r * QuditPauli.phaseChar p (c * (a * b))

omit [DecidableEq I] in
theorem high_phase_impossible (hp : 0 < f.degree) {c : Q} (hc : c ≠ 0)
    (D : I → Q → Q → ℂ) {r : ℂ} (hr : r ≠ 0) : ¬ f.HighPhase c D r := by
  obtain ⟨x, y, a, b, ha, hb, hx, hy, hxy⟩ := f.disjoint_high_words hp
  have hz : polynomialLabelKet f.points f.nz (2 * f.degree) 0 (0 : W) ≠ 0 := by
    simpa only [eval_zero, Pi.zero_def] using f.label_supported 0 (2 * f.degree) (by simp)
  intro h
  have he : (∏ i, D i (x i) (y i)) * (∏ i, D i ((0 : W) i) ((0 : W) i)) =
      (∏ i, D i (x i) ((0 : W) i)) * (∏ i, D i ((0 : W) i) (y i)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases hxy i with hi | hi
    · simp only [hi, Pi.zero_apply, mul_comm]
    simp only [hi, Pi.zero_apply]
  rw [h x y a b hx hy, h 0 0 0 0 hz hz, h x 0 a 0 hx hz, h 0 y 0 b hz hy] at he
  simp only [zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one] at he
  have hphase := mul_left_cancel₀ hr ((mul_right_cancel₀ hr he).trans (mul_one r).symm)
  rw [← (QuditPauli.phaseChar p).map_zero_eq_one] at hphase
  exact (mul_ne_zero hc (mul_ne_zero ha hb)) (QuditPauli.phaseChar_injective p hphase)

end

end

/-!
## The remaining polynomial gate devices of §4.2

The three-letter variant is used. Each Fourier order is nonzero.
Loading a blank and removing a wire are physical vertices. The
field part includes an explicit wait and both subtraction conventions.
-/

section

local notation "Dq" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Dq ℂ
local notation "Rows" => Matrix Dq W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open ReversibleArithmetic

abbrev three : Ports := side two one

def tripleBasis (p : ℕ) [Fact p.Prime] :
    LevelReduction.Wire three (fieldPorts p) ≃ ((ZMod p × ZMod p) × ZMod p) :=
  (LevelReduction.split two one (fieldPorts p)).trans
    ((twoBasis (fieldPorts p)).prodCongr (oneBasis (fieldPorts p)))

def productShift (p : ℕ) [Fact p.Prime] : Equiv.Perm (LevelReduction.Wire three (fieldPorts p)) :=
  (tripleBasis p).trans ((controlledAdd (fun x : ZMod p × ZMod p => x.1 * x.2)).trans
    (tripleBasis p).symm)

def rotation (a : Dqˣ) : Act Σp one one :=
  (show Mat Σp Σp from weightedFourier p a).submatrix (oneBasis Σp) (oneBasis Σp)

theorem rotation_tp (a : Dqˣ) : (KrausFamily.single (rotation a)).IsTP := by
  have h : (show Mat Σp Σp from weightedFourier p a)ᴴ *
      (show Mat Σp Σp from weightedFourier p a) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p a)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, rotation,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    h, Matrix.submatrix_one_equiv]

theorem product_tp (p : ℕ) [Fact p.Prime] :
    (KrausFamily.single (forwardMatrix (productShift p))).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, forward_gram]

inductive Extra (p : ℕ)
  | fourier (a : (ZMod p)ˣ)
  | toffoli
  | blank
  | discard

namespace Extra

def input : Extra p → Ports
  | .fourier _ => one
  | .toffoli => three
  | .blank => LevelReduction.start
  | .discard => one

def output : Extra p → Ports
  | .fourier _ => one
  | .toffoli => three
  | .blank => one
  | .discard => LevelReduction.start

def operation : (g : Extra p) → Device Σp g.input g.output
  | .fourier a => KrausFamily.single (rotation a)
  | .toffoli => KrausFamily.single (forwardMatrix (productShift p))
  | .blank => KrausFamily.single (loadWord (A := one) (Q := Σp) (fun _ => (0 : Dq)))
  | .discard => traceWord Σp one

theorem tp : ∀ g : Extra p, g.operation.IsTP
  | .fourier a => rotation_tp a
  | .toffoli => product_tp p
  | .blank => loadWord_tp (A := one) (Q := Σp) (fun _ => (0 : Dq))
  | .discard => traceWord_tp Σp one

def alphabet (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) :=
  ⟨Extra p, input, output, operation, tp⟩

end Extra

abbrev polynomialAlphabet (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) :=
  FieldGate.extend (Extra.alphabet p)

end

section

local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

/-!
## Protected qudit disposal over the physical alphabet

The entire block is traced out by one simultaneous line. The two
leading passes align its duration with the field gates.
-/

namespace RecoveryCircuit

local instance rndisInst1 : IsEmpty LevelReduction.start.Carrier := ⟨fun e => Empty.elim e⟩

variable [Nonempty I] {f} {hp : 0 < f.degree} {n m : ℕ}
    (u : f.RecoveryCircuit hp (Extra.alphabet p) n) (e : Packing I n m)

local instance rndisInst2 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

def discardLine (p : ℕ) [Fact p.Prime] :
    Stage (polynomialAlphabet p) m Γi (width false) LevelReduction.start :=
  lineOf (G := polynomialAlphabet p) (Sum.inr Extra.discard) (gateSlot e)

theorem discard_tick (p : ℕ) [Fact p.Prime] : Tick (gateSlot e) (discardLine e p) :=
  line_tick (G := polynomialAlphabet p) (Sum.inr Extra.discard) (gateSlot e)

def disposal : Stage (polynomialAlphabet p) m Γi one LevelReduction.start :=
  (u.copyBank e false false).thenDo ((u.copyBank e true false).thenDo (discardLine e p))

theorem discard_assembly (hk : 0 < f.budget) :
    f.Assembly hp hk (traceWord Σp one) (u.disposal e) :=
  .discard (u.copy_wired e false false) (u.copy_wired e true false) (discardLine e p)

theorem discard_once : (u.disposal e).events.Nodup := u.tick_once e (discard_tick e p)

theorem discard_timed : (u.disposal e).Timed :=
  ⟨(u.copy_cost e false false).1, (u.copy_cost e true false).1, (discard_tick e p).timed⟩

theorem discard_ticks : (u.disposal e).ticks = u.net.ticks + (u.net.ticks + 1) :=
  congrArg₂ Nat.add (u.copy_cost e false false).2.1
    (congrArg₂ Nat.add (u.copy_cost e true false).2.1 (discard_tick e p).ticks)

theorem discard_space : (u.disposal e).space = max u.net.space (Fintype.card I) := by
  have h1 : Fintype.card (width false) = 1 := Fintype.card_unit
  have h0 : Fintype.card LevelReduction.start = 0 := Fintype.card_empty
  change max (u.copyBank e false false).space
    (max (u.copyBank e true false).space (discardLine e p).space) = _
  rw [(u.copy_cost e false false).2.2.1, (u.copy_cost e true false).2.2.1,
    (discard_tick e p).space, h1, h0, max_eq_left (by decide : (0 : ℕ) ≤ 1), one_mul,
    mul_one, ← max_assoc, max_self]
  rfl

end RecoveryCircuit

/-!
## A recursive recipe book for the polynomial alphabet

Eight of the eleven numbered entries in §4.2 (including disposal)
are built here from one timed recovery. The remaining obligations
are flat recipes for blank preparation, Fourier and Toffoli. The
two label conventions for item 3 and an extra wait are both covered.
All recipes are circuits over this same finite set of devices.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {n m : ℕ}

structure Part (m w z : ℕ) {A B : Ports} (V : Device Σp A B) where
  net : Stage (polynomialAlphabet p) m Γi A B
  assembled : f.Assembly hp hk V net
  once : net.events.Nodup
  timed : net.Timed
  ticks : net.ticks = w
  space : net.space ≤ max (Fintype.card A) (Fintype.card B) * z

/-- Exactly the outstanding symbols in the three-qudit variant. -/
structure Remaining (m w z : ℕ) where
  blank : f.Part hp hk m w z (Extra.blank (p := p)).operation
  fourier : ∀ a, f.Part hp hk m w z (Extra.fourier (p := p) a).operation
  toffoli : f.Part hp hk m w z (Extra.toffoli (p := p)).operation

namespace RecoveryCircuit

variable {f hp} (u : f.RecoveryCircuit hp (Extra.alphabet p) n)
    (e : Packing I n m)

def spanTime := u.net.ticks + (u.net.ticks + 1)

def spanSpace (extra : ℕ) := max (max u.net.space (Fintype.card I)) extra

def fieldPart (extra : ℕ) {b : Bool} (g : FieldGate p b) :
    f.Part hp hk m u.spanTime (u.spanSpace extra) (KrausFamily.single g.matrix) where
  net := (u.banks e).protect g
  assembled := (u.banks e).assemble hk g
  once := u.field_once e g
  timed := u.field_timed e g
  ticks := u.field_ticks e g
  space := by
    rw [field_space, max_self]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)

def discardPart (extra : ℕ) :
    f.Part hp hk m u.spanTime (u.spanSpace extra) (Extra.discard (p := p)).operation where
  net := u.disposal e
  assembled := u.discard_assembly e hk
  once := u.discard_once e
  timed := u.discard_timed e
  ticks := u.discard_ticks e
  space := by
    change (u.disposal e).space ≤
      max (Fintype.card Unit) (Fintype.card Empty) * u.spanSpace extra
    rw [u.discard_space, Fintype.card_unit, Fintype.card_empty,
      max_eq_left (by decide : (0 : ℕ) ≤ 1), one_mul]
    exact le_max_left _ _

variable {hk} {extra : ℕ} (d : f.Remaining hp hk m u.spanTime (u.spanSpace extra))

def piece : (g : (polynomialAlphabet p).Symbol) →
    f.Part hp hk m u.spanTime (u.spanSpace extra) ((polynomialAlphabet p).gate g)
  | .inl ⟨_, g⟩ => u.fieldPart hk e extra g
  | .inr .blank => d.blank
  | .inr (.fourier a) => d.fourier a
  | .inr .toffoli => d.toffoli
  | .inr .discard => u.discardPart hk e extra

def library : Book (polynomialAlphabet p) Γi m where
  recipe g := (u.piece e d g).net

theorem schedule : (u.library e d).Schedule u.spanTime (u.spanSpace extra) where
  once g := (u.piece e d g).once
  timed g := (u.piece e d g).timed
  ticks g := (u.piece e d g).ticks
  space g := (u.piece e d g).space

theorem rule : (u.library e d).LocalRule f.nativeBoundary 1 :=
  f.assembly_rule hp hk _ (u.schedule e d) (fun g => (u.piece e d g).assembled)

end RecoveryCircuit

end

/-!
## Recursive consequences for a completed polynomial library

The quantified one-level arguments are exactly one recovery and
the three outstanding gate recipes. A sparse path conclusion holds
for arbitrary open circuits. For a closed pure source circuit the
stochastic conclusion uses direct physical reports.
-/

section

open PhysicalClock

namespace RecoveryCircuit

variable [Nonempty I] {f} {hp : 0 < f.degree} {hk : 0 < f.budget} {n m z : ℕ}
    (u : f.RecoveryCircuit hp (Extra.alphabet p) n)
    (e : Packing I n m) (d : f.Remaining hp hk m u.spanTime (u.spanSpace z))
    {J O : Type} {A B : Ports}

theorem sparse {r : ℕ} (v : Net (polynomialAlphabet p) J A B)
    (a : J → Labels m r) (w : LevelReduction.Hardware (polynomialAlphabet p) (sites m r J))
    (ha : ∀ j, Labels.Sparse 1 (a j))
    (i : ((u.library e d).decoded (f.polynomialCoding hp hk) r v a w).Index) :
    ((u.library e d).decoded (f.polynomialCoding hp hk) r v a w).op i ∈
      v.path (fun _ => false) :=
  Book.LocalRule.sparse_path (c := f.polynomialCoding hp hk) (u.rule e d) r v a w ha i

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem threshold (v : Net (polynomialAlphabet p) J LevelReduction.start B)
    (hv : v.Simple) (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let P := u.library e d
    let r := depth 1 v.events.length ε
    0 < cap m 1 ∧ P.Overhead u.spanTime (u.spanSpace z) 1 ε r v ∧
    Fintype.card (P.Occurrence r v) = (P.compile r v).events.length ∧
    P.Accurate (f.polynomialCoding hp hk) r v read (cap m 1) ε := by
  have htime : 1 ≤ u.spanTime := by unfold spanTime; omega
  have hsize : 1 ≤ u.spanSpace z :=
    (show 1 ≤ Fintype.card I from Fintype.card_pos).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hslots : 1 ≤ m :=
    Nat.zero_lt_of_lt (e (.inr (Classical.arbitrary I))).isLt
  exact ⟨cap_pos _ _, Book.LocalRule.physical_threshold (c := f.polynomialCoding hp hk)
    (u.rule e d) (u.schedule e d) htime hsize hslots (by decide) v hv hn ht read hε⟩

/-- A family of classical inputs of uniform size uses the same level
and rate cap. The source devices that load those inputs have locations. -/
theorem uniform {X : Type}
    (v : X → Net (polynomialAlphabet p) J LevelReduction.start B)
    (hv : ∀ x, (v x).Simple) (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let P := u.library e d
    let r := depth 1 (Fintype.card J) ε
    ∀ x, P.Overhead u.spanTime (u.spanSpace z) 1 ε r (v x) ∧
      P.Accurate (f.polynomialCoding hp hk) r (v x) read (cap m 1) ε := by
  intro P r x
  have h := u.threshold e d (v x) (hv x) (hn x) (ht x) read hε
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.2.1, h.2.2.2⟩

end RecoveryCircuit

end

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
