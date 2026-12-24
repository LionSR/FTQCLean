/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.Compiler
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.RepeatedInput
import FTQCLean.FT.AharonovBenOr.Gates.Fourier
import FTQCLean.FT.GateDensity.RegisterExtension

/-!
# Universal synthesis on the polynomial machine

Synthesis of arbitrary channels on the polynomial machine over the field of 17 elements.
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

section

open GateDensity

/-!
## Native realization of the universal generators

The two directions of every generator have concrete programs,
including all waits, scratch allocation and final discards.
-/

section

variable {L : Layout (fieldPorts p) X} [Occupied L] [DecidableEq X]

def axisProgram (L : Layout Σp X) [Occupied L] (i : X) (b : κ) : Program G₁ L L :=
  selectPhase L (Equiv.swap (i, 0) (i, 1)) b

theorem axis_line (i : X) (b : κ) :
    (axisProgram L i b).Line (diagonal (mark i (QuditPauli.phaseChar p b))) := by
  unfold axisProgram
  convert select_phase_line L (Equiv.swap (i, 0) (i, 1)) b using 2
  funext x
  by_cases h : x = i
  · simp [digitPhase, mark, h]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
  simp [digitPhase, mark, h, AddChar.map_zero_eq_one]

theorem phase_star (i : X) (b : κ) :
    (diagonal (mark i (QuditPauli.phaseChar p b)))ᴴ =
      diagonal (mark i (QuditPauli.phaseChar p (-b))) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases hx : x = i <;> simp [mark, hx, GenPauli.star_addChar]

theorem forward_star (e : Equiv.Perm X) : (forwardMatrix e)ᴴ = forwardMatrix e.symm := by
  ext x y
  rw [Matrix.conjTranspose_apply, fwd, fwd]
  simp [Equiv.eq_symm_apply, eq_comm]

theorem field_fourier_time (a : κˣ) : (fourier a).time = 1 := rfl

theorem weighted_star (a : κˣ) : (weightedFourier p a)ᴴ = weightedFourier p (-a) := by
  ext x y
  rw [weightedFourier_adjoint_apply, weightedFourier_apply, Units.val_neg, neg_mul, mul_neg]

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] (L : Layout (fieldPorts 17) X) [Occupied L]

local notation "Wide" => L.pair (cell 17)

theorem generator_line (v : UQ) (hv : v ∈ gates X) :
    ∃ P : Program G₁₇ Wide Wide, P.Line (v : MQ) := by
  rcases hv with (⟨e | i | t, rfl⟩ | ⟨e | i | t, rfl⟩)
  · exact ⟨_, reversible_line Wide e⟩
  · exact ⟨_, axis_line i (1 : Q₁)⟩
  · exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) 1) (hold_time L)).line⟩
  · change ∃ P : Program G₁₇ Wide Wide, P.Line (forwardMatrix e)ᴴ
    rw [forward_star]
    exact ⟨_, reversible_line Wide e.symm⟩
  · change ∃ P : Program G₁₇ Wide Wide,
      P.Line (diagonal (mark i (QuditPauli.phaseChar 17 1)))ᴴ
    rw [phase_star]
    exact ⟨_, axis_line i (-1 : Q₁)⟩
  change ∃ P : Program G₁₇ Wide Wide,
    P.Line ((1 : Matrix X X ℂ) ⊗ₖ weightedFourier 17 1)ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, weighted_star]
  have ht := (hold_time L).trans (field_fourier_time (p := 17) (-1)).symm
  exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) (-1)) ht).line⟩

end

/-!
## Synthesis from the installed polynomial machinery

The required gate set is derived from the actual local alphabet,
including fresh preparations and trace. The extra digit is still
an exposed port at this stage.
-/

section

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

local notation "Wide" => L.pair (cell 17)

theorem extended_synthesis [Nontrivial X] : Program.Synthesis G₁₇ Wide := by
  have h : Program.Available G₁₇ Wide (insert 1 (gates X)) := by
    rintro v (rfl | hv)
    · exact ⟨hold Wide, (hold_exact Wide).line⟩
    exact generator_line L v hv
  exact h.synthesis gates_finite gates_universal

end

end

/-!
## The exact workspace release channel

The trace-preserving condition fixes the multiplicity of each
basis bra. This proof uses the implemented readout and therefore
also verifies the channel on off-diagonal inputs.
-/

section

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem sum_labels [Fintype I] (v : I → Y)
    (h : ∀ y, ∑ i, (if y = v i then (1 : ℂ) else 0) = 1) (f : Y → ℂ) :
    ∑ i, f (v i) = ∑ y, f y := by
  calc
    _ = ∑ i, ∑ y, (if y = v i then (1 : ℂ) else 0) * f y := by simp
    _ = ∑ y, (∑ i, (if y = v i then (1 : ℂ) else 0)) * f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [h, one_mul]

theorem trace_family (x : X) (K : KrausFamily (X × Y) X) (hk : K.IsTP)
    (h : ∀ i, ∃ y, K.op i = selectRow X y) :
    K.map = (KrausFamily.traceRight X Y).map := by
  choose v hv using h
  have he (i : K.Index) :
      K.op i = (basisInclusion (Function.Embedding.sectL X (v i)))ᴴ := by
    rw [hv]
    ext j ⟨k, l⟩
    simp [selectRow, Matrix.basisInclusion, Matrix.one_apply, eq_comm]
  have hc (y : Y) : ∑ i, (if y = v i then (1 : ℂ) else 0) = 1 := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect] at hk
    have hh := congrArg (fun A => A (x, y) (x, y)) hk
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    by_cases hy : y = v i <;>
      simp [hv, selectRow, Matrix.mul_apply, hy, eq_comm]
  apply LinearMap.ext
  intro A
  rw [KrausFamily.map_traceRight, KrausFamily.map_apply]
  ext i j
  simp only [Matrix.sum_apply, he, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply,
    Matrix.partialTraceRight_apply]
  exact sum_labels v hc fun y => A (i, y) (j, y)

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M]

theorem trace_channel :
    (release L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (release L M).channel_tp fun i =>
    release_matrix L M ((release L M).channel_act i)

omit [Fintype Y] in
theorem allocate_channel :
    (allocate L M).channel.map =
      (KrausFamily.embed (Function.Embedding.sectL X (origin M))).map := by
  let := Fintype.ofEquiv _ M.unpack
  let : Nonempty X := ⟨origin L⟩
  let e := Function.Embedding.sectL X (origin M)
  have hh : (allocate L M).Exact (basisInclusion e) := by
    intro A ha
    rw [allocate_matrix _ _ _ ha]
    ext x y
    rw [columnsOf, Matrix.of_apply, Matrix.basisInclusion, Matrix.submatrix_apply,
      Matrix.one_apply]
    rfl
  exact hh.line.channel (basisInclusion_isIsometry _)

end

/-!
## Fresh work even for a gate with no incoming register

For an empty data bus, route just the new work register. No
fictitious wait or nonempty input is needed.
-/

section

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y) [Occupied M]

theorem unique_empty [IsEmpty L.ports] (x : X) : origin L = x := by
  apply L.unpack.symm.injective
  exact funext fun i => isEmptyElim i

def vacant [IsEmpty L.ports] : Wiring L ∅ₚ where
  ports := ⟨fun x => Empty.elim x, fun i => isEmptyElim i, fun x => Empty.elim x,
    fun i => isEmptyElim i⟩
  basis := ⟨fun _ => (), fun _ => origin L, unique_empty L, fun _ => rfl⟩
  law _ i := Empty.elim i

def skipVacant [IsEmpty L.ports] : Wiring (L.pair M) M :=
  ((vacant L).pair (Wiring.refl M)).trans (Wiring.addLeft M).symm

def reserve : Program G₁ L (L.pair M) := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    allocate L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (load M).route (vacant L) (skipVacant L M)

def returnWork : Program G₁ (L.pair M) L := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    release L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (unload M).route (skipVacant L M) (vacant L)

variable [DecidableEq X] [DecidableEq Y]

theorem reserve_exact :
    (reserve L M).Exact (columnsOf fun x => (x, origin M)) := by
  rw [reserve]
  split
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact allocate_matrix L M
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  intro A ha
  rw [(load_exact M).route _ _ _ ha]
  ext ⟨x, y⟩ z
  change (if y = origin M then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [columnsOf, hx]

theorem return_row {A : Matrix X (X × Y) ℂ} (ha : (returnWork L M).act 0 A) :
    ∃ y, A = selectRow X y := by
  rw [returnWork] at ha
  split at ha
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact release_matrix L M ha
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  obtain ⟨T, ht, rfl⟩ := Program.route_act ha
  obtain ⟨y, rfl⟩ := unload_row M ht
  refine ⟨y, ?_⟩
  ext x ⟨z, u⟩
  change (if y = u then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [selectRow, hx]

theorem return_channel [Fintype X] [Fintype Y] :
    (returnWork L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (returnWork L M).channel_tp fun i =>
    return_row L M ((returnWork L M).channel_act i)

end

section

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17

/-!
## Universal approximation on the requested data register

The extra field digit is internal. Both its preparation and its
release are charged to the implementing program.
-/

section

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

include L in
omit [Fintype X] [DecidableEq X] in
theorem two_words : Nontrivial X := by
  obtain ⟨i⟩ := Occupied.site (L := L)
  refine ⟨L.unpack (fun _ => (0 : Q₁)), L.unpack (fun _ => (1 : Q₁)), fun h => ?_⟩
  exact (zero_ne_one : (0 : Q₁) ≠ 1) (congrFun (L.unpack.injective h) i)

theorem synthesize : Program.Synthesis G₁₇ L := by
  let := two_words L
  exact (extended_synthesis L).shrink (allocate L (cell 17)) (release L (cell 17))
    (basisInclusion_isIsometry (Function.Embedding.sectL X (origin (cell 17))))
    (allocate_channel L (cell 17)) (trace_channel L (cell 17)) (0 : Q₁)

theorem compile_unitary :
    ∃ w d : ℕ, 0 < w ∧ ∀ U : Matrix.unitaryGroup X ℂ,
      Program.Achieves G₁₇ L L w d (KrausFamily.single (U : Matrix X X ℂ)).map :=
  synthesize L

end

section

local notation "F₁" => fieldPorts 17

variable (L : Layout (fieldPorts 17) X) (M : Layout (fieldPorts 17) Y)

/-!
## Routing a prescribed physical dilation workspace

A single active allocation tick installs an arbitrary input and
blanks the output and work registers. The initial register can be
empty.
-/

section

abbrev rightOccupied (E : Layout F₁ Z) [Occupied E] : Occupied (L.pair E) :=
  ⟨(Occupied.site (L := E)).map Sum.inr⟩

variable (E : Layout (fieldPorts 17) Z) [Occupied E]

def interchange : Wiring (M.pair (L.pair E)) (L.pair (M.pair E)) :=
  (Wiring.assoc M L E).symm.trans
    (((Wiring.flip M L).pair (Wiring.refl E)).trans (Wiring.assoc L M E))

def enter : Program G₁₇ L (M.pair (L.pair E)) :=
  letI := rightOccupied M E
  (reserve L (M.pair E)).route (Wiring.refl L) (interchange L M E)

def inset : X ↪ Y × (X × Z) :=
  (Function.Embedding.sectL X (origin (M.pair E))).trans
    (interchange L M E).basis.symm.toEmbedding

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem enter_exact : (enter L M E).Exact (basisInclusion (inset L M E)) := by
  let := rightOccupied M E
  intro A ha
  unfold enter at ha
  rw [(reserve_exact L (M.pair E)).route _ _ _ ha]
  ext x y
  rw [Matrix.submatrix_apply, columnsOf, Matrix.of_apply, basisInclusion,
    Matrix.submatrix_apply, Matrix.one_apply]
  change (if (interchange L M E).basis x = (y, origin (M.pair E)) then (1 : ℂ) else 0) =
    if x = (interchange L M E).basis.symm (y, origin (M.pair E)) then 1 else 0
  simp only [Equiv.eq_symm_apply]

include L in
omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem environment_code (I : Type) :
    Nonempty (I ↪ X × (Option I → Q₁)) := by
  classical
  refine ⟨⟨fun i => (origin L, fun j => if j = some i then 1 else 0), ?_⟩⟩
  intro x y h
  have he := congrFun (Prod.mk.inj h).2 (some x)
  by_contra hn
  simp [hn] at he

end

/-!
## A polylogarithmic source compiler for any finite channel

The constants depend only on the two data layouts. There is no
gate-set assumption on the source channel, and no bound on the
number of Kraus operators in its presentation.
-/

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem compile_channel :
    ∃ w d : ℕ, 0 < w ∧ ∀ T : KrausFamily X Y, T.IsTP →
      Program.Achieves G₁₇ L M w d T.map := by
  let E := registers 17 (Option (Y × X))
  let hx : Nonempty X := ⟨origin L⟩
  let hm := rightOccupied L E
  let hn := rightOccupied M (L.pair E)
  let P := enter L M E
  let R := returnWork M (L.pair E)
  obtain ⟨w, d, hw, hh⟩ := (synthesize (M.pair (L.pair E))).dilate P R
  refine ⟨w, d, hw, fun K hk => ?_⟩
  obtain ⟨T, ht, he, ⟨i⟩⟩ := Program.bounded_environment K hk
  obtain ⟨j⟩ := environment_code L (Y × X)
  have ha : (basisInclusion (inset L M E))ᴴ * basisInclusion (inset L M E) = 1 :=
    basisInclusion_isIsometry _
  obtain ⟨U, hu⟩ := Program.realizes_environment P R ha
    ((enter_exact L M E).line.channel ha)
    (return_channel M (L.pair E)) T ht (i.trans j)
  rw [← he, ← hu]
  exact hh U

end

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

/-!
## Clocked replacement by actual field gates

A one-step hold is installed on every external wire during padding.
The work and duration estimates hold across the entire source alphabet.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem machine_complete : Script.Complete G₁ := by
  refine Script.complete_of_programs ?_ ?_
  · intro A ha
    let L := Script.bus Q₁ A
    let : Occupied L := ⟨ha⟩
    let : Nonempty (fieldPorts 17).Carrier := ⟨(0 : ZMod 17)⟩
    exact ⟨_, Script.pulse_of_line (hold L) (hold_time L) (hold_exact L).line⟩
  intro A B
  exact compile_channel (Script.bus Q₁ A) (Script.bus Q₁ B)

theorem machine_library {F : Alphabet (fieldPorts 17)} (h : F.Bounded b) :
    ∃ w d, 0 < w ∧ Script.Library F G₁ w d :=
  machine_complete.library h

end

end FTQCLean.AharonovBenOr.LevelReduction

/-!
## Universal source circuits on the field-17 machine

The size and space constants depend only on the source arity bound.
The two positive thresholds are independent of that bound. The same
translation handles every input, reported observable and noise realization.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

local instance cp13Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem universal_source (b : ℕ) :
    0 < sourceRate ∧ 0 < sourceLimit ∧
    ∃ w d : ℕ, 0 < w ∧
      ∀ (K : Alphabet (fieldPorts 17)), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
        Entrance.Simulation sourceBook sourceLoader sourceDecoder u v w d
          frame.machineTime synchronized.capacity r sourceRate sourceLimit ε := by
  obtain ⟨w, d, hw, h⟩ := machine_complete.libraries b
  refine ⟨sourceRate_pos, sourceLimit_pos, w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε hp
  have he : 0 < min ε 1 := lt_min hp zero_lt_one
  obtain ⟨I, v, hv⟩ := Entrance.translate (h K hk) u ht he
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 by positivity)
  exact ⟨I, v, _, Entrance.simulation sourceBook sourceLoader sourceDecoder hp hv
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
