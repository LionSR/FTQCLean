/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Rectangles

/-!
# The timed gate library of the polynomial code

Banks for one, two and three logical inputs, initialization, field gates and the Toffoli gate with a
common clock.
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
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## Computing a linear phase on a scratch digit

A permutation moves a marked state to a nonzero digit, a native
phase acts and the inverse permutation clears the scratch. Only
the restrictions to the initial scratch slice enter the proof.
-/

section

variable [DecidableEq X] [DecidableEq Y]

theorem conjugate_diagonal [Fintype X] [Fintype Y] (e : Equiv.Perm (X × Y)) (g : Y → ℂ) :
    forwardMatrix e.symm *
        ((1 : Matrix X X ℂ) ⊗ₖ diagonal g * forwardMatrix e) =
      diagonal fun i => g (e i).2 := by
  ext x y
  rw [pre_map, Equiv.symm_symm, post_perm, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · simp [h]
  have hn : ¬ ((e x).1 = (e y).1 ∧ (e x).2 = (e y).2) :=
    fun he => h (e.injective (Prod.ext he.1 he.2))
  split_ifs <;> simp_all

variable {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  [Occupied L] [Occupied M]

theorem scratch_diagonal {U : Program G₁ (L.pair M) (L.pair M)}
    {g : X × Y → ℂ} (h : U.Line (diagonal g)) :
    (scratch U).Line (diagonal fun x => g (x, origin M)) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  intro T ht
  obtain ⟨A, B, he, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨w, rfl⟩ := ((allocate_matrix L M).line.seq h) A he
  obtain ⟨y, rfl⟩ := release_matrix L M hb
  rw [Matrix.mul_smul, ← Matrix.mul_assoc]
  refine ⟨w * if y = origin M then 1 else 0, ?_⟩
  ext z x
  rw [Matrix.smul_apply, post_map, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [selectRow, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp_all

def digitPhase (b : κ) : κ → ℂ := fun t => QuditPauli.phaseChar p (b * t)

theorem native_phase (b : κ) : (single (.phase b)).Exact (diagonal (digitPhase b)) := by
  intro T ht
  rw [single_matrix _ _ ht]
  ext x y
  change (if (cell p).unpack.symm x = (cell p).unpack.symm y
      then digitPhase b x else 0) = _
  rw [Matrix.diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]

variable (L)

def selectPhase (e : Equiv.Perm (X × κ)) (b : κ) : Program G₁ L L :=
  let V := L.pair (cell p)
  scratch (((reversible V e).seq
    ((hold L).par (single (.phase b)) (hold_time L))).seq (reversible V e.symm))

theorem select_phase_line (e : Equiv.Perm (X × κ)) (b : κ) :
    (selectPhase L e b).Line
      (diagonal fun x => digitPhase b (e (x, 0)).2) := by
  let := Fintype.ofEquiv _ L.unpack
  have hp := ((hold_exact L).par (native_phase b) (hold_time L)).line
  have hr := ((reversible_line (L.pair (cell p)) e).seq hp).seq
    (reversible_line _ e.symm)
  rw [conjugate_diagonal] at hr
  exact scratch_diagonal hr

end

/-!
## Pairs of encoded blocks with distinct logical inputs

The pairing interleaves the physical letters but leaves two logical
indices. The support bound is a union, including when the incoming
joint error acts on both sides in the same column.
-/

section

variable {K : Type}

def paired (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    Matrix (I → X × Y) (J × K) ℂ :=
  zipped (U.submatrix id Prod.fst) (V.submatrix id Prod.snd)

def together {X' Y' : Type} (C : Matrix (I → X') (I → X) ℂ) (D : Matrix (I → Y') (I → Y) ℂ) :
    Matrix (I → X' × Y') (I → X × Y) ℂ :=
  Matrix.of fun x y => C (fun i => (x i).1) (fun i => (y i).1) *
    D (fun i => (x i).2) (fun i => (y i).2)

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem paired_mul {X' Y' : Type} (C : Matrix (I → X') (I → X) ℂ)
    (D : Matrix (I → Y') (I → Y) ℂ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    together C D * paired U V = paired (C * U) (D * V) := by
  ext x j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type]
  change _ = (C * U) (fun i => (x i).1) j.1 * (D * V) (fun i => (x i).2) j.2
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact mul_mul_mul_comm _ _ _ _ |>.trans (mul_comm _ _)

theorem paired_error (E : I → Matrix X X ℂ) (F : I → Matrix Y Y ℂ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ) :
    Matrix.piKron (fun i => E i ⊗ₖ F i) * paired U V =
      paired (Matrix.piKron E * U) (Matrix.piKron F * V) :=
  (zip_apply E F (U.submatrix id Prod.fst) (V.submatrix id Prod.snd)).symm

variable [DecidableEq X] [DecidableEq Y]
  {s t : Finset I} {U A : Matrix (I → X) J ℂ} {V B : Matrix (I → Y) K ℂ}

theorem paired_window (ha : A ∈ Window s U) (hb : B ∈ Window t V) :
    paired A B ∈ Window (s ∪ t) (paired U V) :=
  zip_window (pull_window ha Prod.fst) (pull_window hb Prod.snd)

theorem paired_induction {T : Matrix (I → X × Y) (J × K) ℂ}
    (h : T ∈ Window s (paired U V))
    (W : Submodule ℂ (Matrix (I → X × Y) (J × K) ℂ))
    (hp : ∀ A ∈ Window s U, ∀ B ∈ Window s V, paired A B ∈ W) : T ∈ W := by
  refine (show Window s (paired U V) ≤ W from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hd, rfl⟩
  obtain ⟨c, E, F, he, hm⟩ := split_columns D s hd
  rw [hm, Matrix.sum_mul]
  refine W.sum_mem fun z _ => ?_
  rw [Matrix.smul_mul, paired_error]
  exact W.smul_mem _ (hp _ (Submodule.subset_span ⟨E z, fun i hi => (he z i hi).1, rfl⟩)
    _ (Submodule.subset_span ⟨F z, fun i hi => (he z i hi).2, rfl⟩))

end

/-!
## Synchronized programs on interleaved inputs

The input error can be a coherent sum of joint operators in the
bad columns. The spectator sites in particular execute one charged
memory gate per tick of the target operation.
-/

section

variable {K X' Y' : Type} [Fintype I] [DecidableEq I]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {L' : Layout (fieldPorts p) X'} {M' : Layout (fieldPorts p) Y'}
  {P : Program (polynomialAlphabet p) (L.many I) (L'.many I)}
  {R : Program (polynomialAlphabet p) (M.many I) (M'.many I)}

def inParallel (P : Program G₁ (L.many I) (L'.many I))
    (R : Program G₁ (M.many I) (M'.many I)) (ht : P.time = R.time) :
    Program G₁ ((L.pair M).many I) ((L'.pair M').many I) :=
  (P.par R ht).route (Wiring.separate L M I) (Wiring.separate L' M' I)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
  {U : Matrix (I → X) J ℂ} {A : Matrix (I → X') J ℂ}
  {V : Matrix (I → Y) K ℂ} {B : Matrix (I → Y') K ℂ} {k : ℕ}

theorem Moves.parallel (hp : Moves P k U A) (hr : Moves R k V B) (ht : P.time = R.time) :
    Moves (inParallel P R ht) k (paired U V) (paired A B) := by
  intro n Z hn h
  obtain ⟨F, hf, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.par_act hf
  obtain ⟨s, hs, hs'⟩ := hp (by omega) hc
  obtain ⟨t, ht', ht''⟩ := hr (by omega) hd
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht'), ?_⟩
  intro d T hn' hT
  let shift : Matrix (I → X × Y) (J × K) ℂ →ₗ[ℂ] Matrix (I → X' × Y') (J × K) ℂ :=
    { toFun := fun F => together C D * F
      map_add' := fun F G => Matrix.mul_add _ F G
      map_smul' := fun z F => Matrix.mul_smul _ _ _ }
  let W := (Window (s ∪ t ∪ d) (paired A B)).comap shift
  refine paired_induction hT W ?_
  intro E he F hf
  change together C D * paired E F ∈ Window (s ∪ t ∪ d) (paired A B)
  rw [paired_mul, show s ∪ t ∪ d = s ∪ d ∪ (t ∪ d) by ext; simp]
  exact paired_window (hs' _ (t := d) (by omega) he) (ht'' _ (t := d) (by omega) hf)

variable [Occupied M] [Nonempty I]

def spectators (L : Layout Σp X) [Occupied L] (R : Program G₁ (M.many I) (M.many I)) :
    Program G₁ ((L.pair M).many I) ((L.pair M).many I) :=
  inParallel (delay L I R.time) (R.seq (delay M I 0)) (by
    rw [delay_time, Program.seq_time, delay_time])

theorem Moves.spectators {R : Program G₁ (M.many I) (M.many I)} {B : Matrix (I → Y) K ℂ}
    (L : Layout Σp X) [Occupied L] (U : Matrix (I → X) J ℂ) (hr : Moves R k V B) :
    Moves (PolynomialMachine.spectators L R) k (paired U V) (paired U B) :=
  Moves.parallel (delay_moves (L := L) R.time U) (Moves.seq hr (delay_moves (L := M) 0 B))
    (by rw [delay_time, Program.seq_time, delay_time])

end

/-- Three registers encoded in three blocks. -/
theorem three_encoded [Fintype I] [DecidableEq I]
    (E : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)) :
    (threeCells p).encoded (I := I) E = paired (paired (I := I) (X := κ) (Y := κ) E E) E := by
  ext x a
  let X := ((threeCells p).byColumn I).symm x
  let A := (threeCells p).unpack.symm a
  change (∏ j : Option Unit ⊕ Unit, E (X j) (A j)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_unique, Fintype.prod_unique]
  rfl

/-!
## Synchronizing a protected operation with charged waits

After the body, add a positive number of ticks on every live
output site. The incoming and outgoing column budgets survive the
extra waits. A slot number is subsequently assigned to every wait.
-/

section

variable [Fintype I] [DecidableEq I] [Nonempty I]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} [Occupied M]
  {P : Program (polynomialAlphabet p) (L.many I) (M.many I)}

def padded (P : Program G₁ (L.many I) (M.many I)) (w : ℕ) :=
  P.seq (delay M I (w - P.time))

theorem padded_time {w : ℕ} (hw : P.time ≤ w) : (padded P w).time = w + 1 := by
  rw [padded, Program.seq_time, delay_time]
  omega

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Moves.pad {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {k : ℕ}
    (h : Moves P k U V) (w : ℕ) : Moves (padded P w) k U V :=
  Moves.seq h (delay_moves _ _)

variable {c : Coding (fieldPorts p) (Ports.of I)} {t w : ℕ}

def protectedPart (b : BankPlan G₁ c L.ports t) (hc : SiteCode c 1)
    (U : Space Σp M.ports L.ports) {V : Act Σp M.ports L.ports} (hv : V ∈ U)
    (P : Program G₁ (L.many I) (M.many I)) (hw : P.time ≤ w)
    (h : Moves P 1 (L.encoded c.encode) (M.encoded c.encode * Layout.readGate M L V)) :
    TimedPart G₁ c U (t + (t + (w + 1))) :=
  b.guard hc U (padded P w).net (padded P w).timed (padded_time hw)
    fun he => Moves.carries hc le_rfl hv (Moves.pad h w) he

end

/-!
## Fresh sources in a banked layout

There is only one empty word. The incoming matrix on this
boundary can therefore contribute only an overall scalar.
-/

section

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {M : Layout (fieldPorts p) X} {k : ℕ}
    {P : Program (polynomialAlphabet p) (vacuum p) (M.many I)}

def liftSource (P : Program G₁ ∅ₚ (M.many I)) : Program G₁ ((vacuum p).many I) (M.many I) :=
  P.route (nilView p I).symm (Wiring.refl _)

omit [Fintype X] [DecidableEq X] in
theorem lift_time : (liftSource P).time = P.time := rfl

theorem Source.moves {V : Matrix (I → X) Unit ℂ} (hp : Source P V k)
    (U : Matrix (I → Unit) Unit ℂ) : Moves (liftSource P) k U V := by
  intro n A hn ha
  obtain ⟨B, hb, rfl⟩ := Program.route_act ha
  obtain ⟨s, hs, hm⟩ := hp hn hb
  refine ⟨s, hs, ?_⟩
  intro t T _ _
  have eq : B.submatrix (Wiring.refl (M.many I)).basis (nilView p I).symm.basis * T =
      T (fun _ => ()) () • B := by
    ext x i
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [eq]
  exact Submodule.smul_mem _ _ (window_mono subset_union_left _ hm)

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## Verified initialization at an empty physical boundary

This prepares the computational zero label, including its coherent
sum over all degree-d zero-constant polynomials. A single marked
operation is allowed anywhere in the factory or the output waits.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

def blankVector (p : ℕ) [Fact p.Prime] : Act (fieldPorts p) one LevelReduction.start :=
  loadWord (fun _ => (0 : ZMod p))

theorem zero_allowed (q : ℕ) [Fact q.Prime] :
    blankVector q ∈ alphabetSpace (polynomialAlphabet q) (Sum.inr Extra.blank) := by
  change blankVector q ∈ Submodule.span ℂ (Set.range (KrausFamily.single (blankVector q)).op)
  exact Submodule.subset_span ⟨(), rfl⟩

theorem zero_read : Layout.readGate (cell p) (vacuum p) (blankVector p) =
    freshState (0 : κ) := by
  ext x i
  change (if (fun _ : one => x) = (fun _ => (0 : κ)) then (1 : ℂ) else 0) =
    if x = 0 then 1 else 0
  have he : (fun _ : one => x) = (fun _ => (0 : κ)) ↔ x = 0 :=
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  simp only [he]

omit [Nonempty I] [DecidableEq I] in
theorem zero_encoded : f.encodeWord * freshState (0 : κ) = uniformColumn ZeroC := by
  ext x i
  rw [Matrix.mul_apply]
  simp only [freshState, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte]
  change syndromeTarget (ZeroC).toAddSubgroup (x - 0) = syndromeTarget _ x
  rw [sub_zero]

def blankBody : LevelReduction.Program G₁ ((vacuum p).many I) Letters :=
  liftSource (verified ZeroC)

theorem blank_carries {P : LevelReduction.Program G₁ ∅ₚ Letters}
    (h : Source P (uniformColumn ZeroC) 1)
    {u : Stage G₁ m Γi LevelReduction.start one} (he : u.forget = (liftSource P).net) :
    Carries (f.polynomialCoding hp hk) u (alphabetSpace G₁ (Sum.inr Extra.blank)) := by
  refine Moves.carries (L := vacuum p) (M := cell p) (f.polynomial_site_code hp hk)
    hk (zero_allowed p) (P := liftSource P) ?_ he
  change Moves _ _ _ ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) *
    Layout.readGate (cell p) (vacuum p) (blankVector p))
  rw [cell_encoded, zero_read, zero_encoded]
  exact h.moves _

def blankStage : Stage G₁ f.blankBody.size Γi LevelReduction.start one :=
  Script.place f.blankBody.net le_rfl

theorem blank_stage : f.blankStage.events.Nodup ∧ f.blankStage.Timed ∧
    f.blankStage.ticks = f.blankBody.time ∧ f.blankStage.space = f.blankBody.space ∧
    Procedure (f.polynomialCoding hp hk) (alphabetSpace G₁ (Sum.inr Extra.blank)) f.blankStage := by
  let P := f.blankBody
  have hd := Script.place_once P.net le_rfl
  have hi := f.blank_carries hp hk (verified_source ZeroC) (Script.place_forget P.net le_rfl)
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _, .of_fresh hd ⟨fun x => Empty.elim x⟩ (hi.spread hd)⟩

end

/-!
## Finiteness and use of the polynomial gate alphabet

The finite enumeration supplies maxima for timing, child count and
workspace. Every symbol has at least one live input or output.
-/

def gateOf (p : ℕ) [Fact p.Prime] (x : Fin 13 × ZMod p × (ZMod p)ˣ) :
    (polynomialAlphabet p).Symbol :=
  match x.1.val with
  | 0 => Sum.inl ⟨_, FieldGate.idle⟩
  | 1 => Sum.inl ⟨_, FieldGate.shift x.2.1⟩
  | 2 => Sum.inl ⟨_, FieldGate.scale x.2.2⟩
  | 3 => Sum.inl ⟨_, FieldGate.plus⟩
  | 4 => Sum.inl ⟨_, FieldGate.minus⟩
  | 5 => Sum.inl ⟨_, FieldGate.reflect⟩
  | 6 => Sum.inl ⟨_, FieldGate.swap⟩
  | 7 => Sum.inl ⟨_, FieldGate.phase x.2.1⟩
  | 8 => Sum.inl ⟨_, FieldGate.coupled x.2.1⟩
  | 9 => Sum.inr (Extra.fourier x.2.2)
  | 10 => Sum.inr Extra.toffoli
  | 11 => Sum.inr Extra.blank
  | _ => Sum.inr Extra.discard

theorem gateOf_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (gateOf p) := by
  rintro (⟨b, g⟩ | g)
  · cases g with
    | idle => exact ⟨(0, 0, 1), rfl⟩
    | shift a => exact ⟨(1, a, 1), rfl⟩
    | scale a => exact ⟨(2, 0, a), rfl⟩
    | plus => exact ⟨(3, 0, 1), rfl⟩
    | minus => exact ⟨(4, 0, 1), rfl⟩
    | reflect => exact ⟨(5, 0, 1), rfl⟩
    | swap => exact ⟨(6, 0, 1), rfl⟩
    | phase a => exact ⟨(7, a, 1), rfl⟩
    | coupled a => exact ⟨(8, a, 1), rfl⟩
  cases g with
  | fourier a => exact ⟨(9, 0, a), rfl⟩
  | toffoli => exact ⟨(10, 0, 1), rfl⟩
  | blank => exact ⟨(11, 0, 1), rfl⟩
  | discard => exact ⟨(12, 0, 1), rfl⟩

instance polynomialSymbols : Fintype (polynomialAlphabet p).Symbol := by
  classical
  exact Fintype.ofSurjective (gateOf p) (gateOf_surjective p)

theorem polynomial_used (g : (polynomialAlphabet p).Symbol) :
    1 ≤ max (Fintype.card ((polynomialAlphabet p).input g))
      (Fintype.card ((polynomialAlphabet p).output g)) := by
  rcases g with ⟨b, g⟩ | g
  · change 1 ≤ max (Fintype.card (width b)) (Fintype.card (width b))
    cases b <;> decide
  cases g with
  | fourier => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_left _ _)
  | toffoli => exact (show 1 ≤ Fintype.card three by decide).trans (le_max_left _ _)
  | blank => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_right _ _)
  | discard => exact (show 1 ≤ Fintype.card Unit by decide).trans (le_max_left _ _)

/-!
## The middle multiplication in the published Toffoli recipe

The two control words have degree d. Their coordinatewise product
has degree at most 2d, so addition to the raised target carries
whole normalized fibres to whole normalized fibres.
-/

theorem product_word {x y : Wd} {a b : κ}
    (hx : f.encodeWord x a ≠ 0) (hy : f.encodeWord y b ≠ 0) :
    x * y ∈ High ∧ f.evalWord (x * y) = a * b := by
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero hx
  obtain ⟨r, hr⟩ := f.fiber_of_nonzero hy
  have hd := poly_mul_in_range (I := I) g.natDegree_le r.natDegree_le
    (by rw [f.length]; omega)
  constructor
  · refine mem_reedSolomon.mpr ⟨g.poly * r.poly, ?_, ?_⟩
    · have hdeg := Polynomial.degree_le_of_natDegree_le
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add g.natDegree_le r.natDegree_le))
      exact hdeg.trans_lt (by exact_mod_cast (show f.degree + f.degree < 2 * f.degree + 1 by omega))
    intro i
    rw [Polynomial.eval_mul, hg, hr]
    rfl
  simpa only [evalWord, Pi.mul_apply, hg, hr, PolyFiber.eval_zero] using
    sum_zeroWeight_eval_mul f.points f.inj _ _ hd

omit [DecidableEq I] in
theorem product_amplitude {x y : Wd} {a b : κ}
    (hx : f.encodeWord x a ≠ 0) (hy : f.encodeWord y b ≠ 0) (z : Wd) (c : κ) :
    f.highEncoding (z - x * y) c = f.highEncoding z (c + a * b) := by
  classical
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  obtain ⟨hm, he⟩ := f.product_word hx hy
  rw [highEncoding, Matrix.of_apply, Matrix.of_apply, f.label_entry hd, f.label_entry hd,
    f.eval_sub, he]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  refine propext (and_congr ?_ sub_eq_iff_eq_add)
  exact ⟨fun h => by simpa using (High).add_mem h hm, fun h => (High).sub_mem h hm⟩

def controls := paired f.encodeWord f.encodeWord

def raised := paired f.controls f.highEncoding

def tripleCode := paired f.controls f.encodeWord

def tripleAdd (p : ℕ) :
    Equiv.Perm ((ZMod p × ZMod p) × ZMod p) := controlledAdd (fun x => x.1 * x.2)

theorem raised_product :
    Matrix.piKron (fun _ : I => forwardMatrix (tripleAdd p)) * f.raised =
      f.raised * forwardMatrix (tripleAdd p) := by
  ext u j
  rw [perm_pull, post_perm]
  let x := fun i => (u i).1.1
  let y := fun i => (u i).1.2
  let z := fun i => (u i).2
  rcases j with ⟨⟨a, b⟩, c⟩
  change f.encodeWord x a * f.encodeWord y b * f.highEncoding (z - x * y) c =
    f.encodeWord x a * f.encodeWord y b * f.highEncoding z (c + a * b)
  by_cases hx : f.encodeWord x a = 0
  · rw [hx, zero_mul, zero_mul, zero_mul]
  by_cases hy : f.encodeWord y b = 0
  · rw [hy, mul_zero, zero_mul, zero_mul]
  rw [f.product_amplitude hx hy]

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

/-!
## Concrete banks for one, two and three simultaneous inputs

Every copy of the physical recovery runs at the same duration.
There are two passes on each live input. The restriction on the
budget is met by the thirteen-site example.
-/

theorem single_site (hb : f.budget = 1) : SiteCode Pc 1 := by
  rw [← hb]
  exact f.polynomial_site_code hp hk

def singleBank : BankPlan G₁ Pc one f.physicalRepair.time where
  net := f.physicalRepair.net
  timed := f.physicalRepair.timed
  ticks := rfl
  repairs := fun e h => .single
    (f.installed_repair hp hk (Script.name_forget f.physicalRepair.net e) h)

def doubleBank : BankPlan G₁ Pc two f.physicalRepair.time :=
  ((f.singleBank hp hk).join (f.singleBank hp hk)).route asTwo

def tripleBank : BankPlan G₁ Pc three f.physicalRepair.time :=
  (f.doubleBank hp hk).join (f.singleBank hp hk)

def fieldBank : (b : Bool) → BankPlan G₁ Pc (width b) f.physicalRepair.time
  | false => f.singleBank hp hk
  | true => f.doubleBank hp hk

def guardTime (w : ℕ) := f.physicalRepair.time + (f.physicalRepair.time + (w + 1))

theorem guardTime_pos (w : ℕ) : 1 ≤ f.guardTime w := by
  unfold guardTime
  omega

/-!
## Numbered recipes for the three single-word symbols

Initialization has an empty input and fills all the recovery time
with explicit memory locations. Fourier and discard start with two
passes. Discard still traces out every letter.
-/

section

variable {w : ℕ}

def factoryTime := (verified (zeroLabelCode f.points f.nz f.degree)).time

def loadedPart (hw : f.factoryTime ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.blank)) (f.guardTime w) := by
  let C := zeroLabelCode f.points f.nz f.degree
  let P := verified C
  let n := f.guardTime w - P.time - 1
  have hn : P.time + (n + 1) = f.guardTime w := by
    change P.time ≤ w at hw
    unfold n guardTime
    omega
  let D := P.seq (delay (cell p) I n)
  have hd : (liftSource D).time = f.guardTime w := by
    unfold D
    rw [lift_time, LevelReduction.Program.seq_time, delay_time]
    exact hn
  refine TimedPart.fresh ⟨fun x => Empty.elim x⟩ _ (liftSource D).net
    (liftSource D).timed hd ?_
  intro m u he
  exact f.blank_carries hp hk (Source.pad _ (verified_source C) n) he

def rotationPart (hb : f.budget = 1) (a : κˣ) (hw : (f.physicalFourier a).time ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr (Extra.fourier a))) (f.guardTime w) := by
  have hv : rotation a ∈ alphabetSpace G₁ (Sum.inr (Extra.fourier a)) :=
    Submodule.subset_span (s := Set.range (KrausFamily.single (rotation a)).op) ⟨(), rfl⟩
  refine protectedPart (L := cell p) (M := cell p) (f.singleBank hp hk)
    (f.single_site hp hk hb) _ hv _ hw ?_
  change Moves _ _ ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) * _)
  rw [cell_encoded]
  exact f.physical_fourier_moves (f.degree_two hk) a

def discardBody (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p w : ℕ)
    [Fact p.Prime] :
    LevelReduction.Program (polynomialAlphabet p) ((cell p).many I) ((vacuum p).many I) :=
  (delay (cell p) I (w - 1)).seq
    (LevelReduction.Program.Batch.assemble (t := 1) (fun _ : I => drop p)
      (fun _ => rfl)).program

theorem discard_time (hw : 1 ≤ w) : (discardBody I p w).time = w + 1 := by
  rw [discardBody, LevelReduction.Program.seq_time, delay_time, LevelReduction.Program.Batch.time]
  omega

def releasePart (hb : f.budget = 1) (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.discard)) (f.guardTime w) :=
  (f.singleBank hp hk).guard (f.single_site hp hk hb) _ (discardBody I p w).net
    (discardBody I p w).timed (discard_time hw)
    fun _ _ _ _ _ _ _ _ => traceWord_sent _ _

end

/-!
## Protected field gates with the common clock

The clean equations come from the interpolation proof of Lemma 1.
Every gate is realized by one paid gate per coordinate after two
recovery passes, followed by paid output waits.
-/

section

def fieldLayout (p : ℕ) [Fact p.Prime] (b : Bool) :
    Layout (fieldPorts p) (LevelReduction.Wire (width b) (fieldPorts p)) :=
  ⟨width b, Equiv.refl _⟩

variable {b : Bool}

instance : Occupied (fieldLayout p b) := by
  cases b
  · exact ⟨⟨()⟩⟩
  exact ⟨⟨none⟩⟩

def fieldStep (g : FieldGate p b) :
    LevelReduction.Program G₁ (fieldLayout p b) (fieldLayout p b) :=
  LevelReduction.Program.vertex (G := G₁) (Sum.inl ⟨b, g⟩) (Equiv.refl _) (Equiv.refl _)

theorem field_exact (g : FieldGate p b) :
    (fieldStep g).Exact (Layout.readGate (fieldLayout p b) (fieldLayout p b) g.matrix) :=
  LevelReduction.Program.vertex_exact (G := G₁) (Sum.inl ⟨b, g⟩) _ _ g.matrix rfl

def fieldLayer (g : FieldGate p b) :
    LevelReduction.Program.Batch (fun i => fieldStep (f.angles g i)) 1 :=
  LevelReduction.Program.Batch.assemble _ fun _ => rfl

theorem field_allowed (g : FieldGate p b) :
    g.matrix ∈ alphabetSpace G₁ (Sum.inl ⟨b, g⟩) :=
  Submodule.subset_span (s := Set.range (KrausFamily.single g.matrix).op) ⟨(), rfl⟩

def fieldTimed (hb : f.budget = 1) (g : FieldGate p b) {w : ℕ} (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inl ⟨b, g⟩)) (f.guardTime w) :=
  protectedPart (L := fieldLayout p b) (M := fieldLayout p b) (f.fieldBank hp hk b)
    (f.single_site hp hk hb) _ (field_allowed g) (f.fieldLayer g).program
    ((f.fieldLayer g).time.le.trans hw)
    (Encodes.moves (H := fieldLayout p b) (f.lemma_one g)
      (f.fieldLayer g) (fun _ => (field_exact _).line))

end

/-!
## The timed physical Toffoli operation

Both degree changes are connected programs with explicit waits on
the two control words. The sole operation between them is one
transversal layer of primitive generalized Toffoli gates.
-/

section

local notation "Triple" => Layout.many I (threeCells p)

omit [Nonempty I] in
theorem triple_encoded :
    (threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) = f.tripleCode :=
  three_encoded _

theorem triple_gate :
    Layout.readGate (threeCells p) (threeCells p) (forwardMatrix (productShift p)) =
      forwardMatrix (tripleAdd p) :=
  LevelReduction.Program.exposed_perm (threeCells p).unpack _

def multiplyLayer (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I]
    [Nonempty I] :=
  LevelReduction.Program.Batch.assemble (t := 1) (fun _ : I => multiply p) (fun _ => rfl)

def physicalToffoli : LevelReduction.Program G₁ Triple Triple :=
  ((spectators (twoCells p) f.physicalRaise).seq (multiplyLayer p I).program).seq
    (spectators (twoCells p) f.physicalLower)

theorem multiply_moves :
    Moves (multiplyLayer p I).program 1 f.raised (f.raised * forwardMatrix (tripleAdd p)) := by
  rw [← f.raised_product]
  exact batch_moves _ (fun _ => forward_gram _) (fun _ => multiply_matrix.line) _

theorem toffoli_moves (hd : 2 ≤ f.degree) :
    Moves f.physicalToffoli 1 f.tripleCode (f.tripleCode * forwardMatrix (tripleAdd p)) := by
  have h₁ : Moves (spectators (twoCells p) f.physicalRaise) 1 f.tripleCode f.raised :=
    Moves.spectators (twoCells p) f.controls (f.physical_raise_moves hd)
  have h₂ : Moves (spectators (twoCells p) f.physicalLower) 1 f.raised f.tripleCode :=
    Moves.spectators (twoCells p) f.controls (f.physical_lower_moves hd)
  intro n A hn ha
  exact Moves.seq (Moves.seq h₁ f.multiply_moves) (Moves.pre h₂ _) hn ha

def productPart (hb : f.budget = 1) {w : ℕ} (hw : f.physicalToffoli.time ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.toffoli)) (f.guardTime w) := by
  have hv : forwardMatrix (productShift p) ∈ alphabetSpace G₁ (Sum.inr Extra.toffoli) :=
    Submodule.subset_span
      (s := Set.range (KrausFamily.single (forwardMatrix (productShift p))).op) ⟨(), rfl⟩
  refine protectedPart (L := threeCells p) (M := threeCells p) (f.tripleBank hp hk)
    (f.single_site hp hk hb) _ hv _ hw ?_
  change Moves _ _ ((threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) *
      Layout.readGate (threeCells p) (threeCells p) (forwardMatrix (productShift p)))
  rw [triple_encoded, triple_gate]
  exact f.toffoli_moves (f.degree_two hk)

end

/-!
## The complete timed library for the polynomial alphabet

The constants are maxima of actual constructed circuits. All
symbols, including idle, preparation, discard, Fourier and the
three-site gate, now have numbered implementations over the same
alphabet. There is no table of missing recipes in this result.
-/

section

def commonBodyTime := max (max 1 f.factoryTime)
  (max f.physicalToffoli.time (univ.sup fun a => (f.physicalFourier a).time))

theorem field_fits : 1 ≤ f.commonBodyTime :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem factory_fits : f.factoryTime ≤ f.commonBodyTime :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem product_fits : f.physicalToffoli.time ≤ f.commonBodyTime :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem rotation_fits (a : κˣ) : (f.physicalFourier a).time ≤ f.commonBodyTime :=
  (Finset.le_sup (f := fun c => (f.physicalFourier c).time) (mem_univ a)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

def machineTime := f.guardTime f.commonBodyTime

theorem machineTime_pos : 1 ≤ f.machineTime := f.guardTime_pos _

def machinePart : (g : (polynomialAlphabet p).Symbol) →
    TimedPart G₁ Pc (alphabetSpace G₁ g) f.machineTime
  | .inl ⟨_, g⟩ => f.fieldTimed hp hk hb g f.field_fits
  | .inr .blank => f.loadedPart hp hk f.factory_fits
  | .inr .discard => f.releasePart hp hk hb f.field_fits
  | .inr (.fourier a) => f.rotationPart hp hk hb a (f.rotation_fits a)
  | .inr .toffoli => f.productPart hp hk hb f.product_fits

def physicalLibrary : ScriptBook G₁ Γi f.machineTime :=
  TimedPart.collect (f.machinePart hp hk hb)

local notation "D" => physicalLibrary f hp hk hb

theorem library_schedule : (D).book.Schedule f.machineTime (D).capacity :=
  (D).schedule polynomial_used

theorem library_procedures : Procedures (D).book Pc :=
  TimedPart.procedures (f.machinePart hp hk hb)

theorem library_rule : (D).book.LocalRule f.nativeBoundary 1 :=
  (f.library_procedures hp hk hb).local_rule (f.library_schedule hp hk hb)

end

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
