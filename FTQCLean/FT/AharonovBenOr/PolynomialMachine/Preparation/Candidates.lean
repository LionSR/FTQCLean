/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Fourier

/-!
# Candidate blocks and their preparation checks

Preparation of a uniform linear-code state, columnwise checks, and the errors of an accepted
candidate after one fault.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## Clean preparation of a finite linear code by reversible projection

Decompose the uniform ambient word into independent code and
complement words. Their deterministic reversible separation allows
the complement to be traced without observing the code word.
-/

section

local notation "Wd" => (I → ZMod p)

def projectCode (C : LinearCode κ I) : Wd →ₗ[κ] Wd :=
  C.projection (Classical.choose C.exists_isCompl) (Classical.choose_spec C.exists_isCompl)

theorem project_mem (C : LinearCode κ I) (x : Wd) : projectCode C x ∈ C :=
  Submodule.projection_apply_mem _ _

theorem project_fix (C : LinearCode κ I) {x : Wd} (hx : x ∈ C) : projectCode C x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem project_project (C : LinearCode κ I) (x : Wd) :
    projectCode C (projectCode C x) = projectCode C x := project_fix _ (project_mem _ _)

def separateCode (C : LinearCode κ I) (x : Wd × Wd) : Wd × Wd :=
  (projectCode C x.1 + (x.2 - projectCode C x.2),
    projectCode C x.2 + (x.1 - projectCode C x.1))

theorem separate_twice (C : LinearCode κ I) : Function.Involutive (separateCode C) := by
  rintro ⟨x, y⟩
  simp only [separateCode, map_add, map_sub, project_project, sub_self, add_zero]
  apply Prod.ext <;> dsimp <;> abel

def projectSwap (C : LinearCode κ I) : Equiv.Perm (Wd × Wd) :=
  ⟨separateCode C, separateCode C, separate_twice C, separate_twice C⟩

theorem project_zero (C : LinearCode κ I) (x y : Wd) :
    ((projectSwap C).symm (x, y)).2 = 0 ↔ x ∈ C ∧ projectCode C y = 0 := by
  change projectCode C y + (x - projectCode C x) = 0 ↔ _
  constructor
  · intro h
    have hp := congrArg (projectCode C) h
    simp only [map_add, map_sub, project_project, sub_self, add_zero, map_zero] at hp
    rw [hp, zero_add, sub_eq_zero] at h
    exact ⟨h.symm ▸ project_mem C x, hp⟩
  rintro ⟨hx, hy⟩
  rw [hy, project_fix C hx, sub_self, add_zero]

variable [Fintype I] [DecidableEq I]

def ambient (I : Type) [Fintype I] (q : ℕ) : Matrix (I → ZMod q) Unit ℂ :=
  Matrix.of fun _ _ => ((Real.sqrt q : ℝ) : ℂ)⁻¹ ^ Fintype.card I

theorem selection_mul {B : Matrix (X × Y) J ℂ}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (y : Y) (x : X) (j : J) : (selectRow X y * B) x j = B (x, y) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [selectRow, ite_and]

end

section

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

/-!
## Unverified preparation with explicit blanks and discard

Every clean branch is proportional to a uniform classical code state.
A marked preparation may initially corrupt its entire block. The
factory validation must handle such a vector separately.
-/

section

theorem insert_apply [Fintype X] [DecidableEq X] [DecidableEq Y]
    (U : Matrix X J ℂ) (y : Y) (z : X × Y) (j : J) :
    (columnsOf (fun x : X => (x, y)) * U) z j = if z.2 = y then U z.1 j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : z.2 = y <;> simp [columnsOf, Prod.ext_iff, h]

theorem split_record (C : LinearCode κ I) (y : Wd) :
    ∃ c : ℂ, selectRow Wd y * (forwardMatrix (projectSwap C) *
      (columnsOf (fun x : Wd => (x, (0 : Wd))) * ambient I p)) = c • uniformColumn C := by
  classical
  let u := ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I
  refine ⟨if projectCode C y = 0 then u / syndromeAmplitude C.toAddSubgroup else 0, ?_⟩
  ext x j
  rw [selection_mul, pre_map, insert_apply, Matrix.smul_apply,
    uniformColumn, Matrix.of_apply, syndromeTarget, smul_eq_mul]
  simp only [project_zero]
  change (if x ∈ C ∧ projectCode C y = 0 then u else 0) = _
  by_cases h : x ∈ C
  · rw [ite_eq_left (show x ∈ C.toAddSubgroup from h)]
    by_cases hy : projectCode C y = 0
    · rw [ite_eq_left ⟨h, hy⟩, ite_eq_left hy, div_mul_cancel₀ _ (amp_nonzero _)]
    rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, zero_mul]
  rw [ite_eq_right (show x ∉ C.toAddSubgroup from h), ite_eq_right (fun hv => h hv.1), mul_zero]

variable [Nonempty I]

def flatWord (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :=
  (load ((cell p).many I)).seq (spin (fun _ : I => (1 : (ZMod p)ˣ)))

theorem spin_exact (w : I → κˣ) : (spin w).Exact (weightedFourierCircuit p w).op := by
  rw [← fourier_tensor]
  exact (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).exact_all
    (fun i => fourier_matrix _)

theorem flat_exact : (flatWord I p).Exact (ambient I p) := by
  intro T ht
  rw [((load_exact _).seq (spin_exact _)) T ht]
  ext x y
  change ((weightedFourierCircuit p (fun _ : I => 1)).op *
    columnsOf (fun _ : Unit => (0 : Wd))) x y = _
  rw [post_map, weightedFourierCircuit_op]
  simp [ambient]

def seed (C : LinearCode κ I) : Program G₁ ∅ₚ Letters :=
  let L := (cell p).many I
  (((flatWord I p).seq (allocate L L)).seq
    (reversible (L.pair L) (projectSwap C))).seq (release L L)

theorem seed_clean (C : LinearCode κ I) : (seed C).Line (uniformColumn C) := by
  intro T ht
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨y, rfl⟩ := release_matrix _ _ hb
  obtain ⟨z, rfl⟩ := (flat_exact.line.seq (allocate_matrix _ _).line |>.seq
    (reversible_line _ (projectSwap C))) _ ha
  obtain ⟨c, hc⟩ := split_record C y
  refine ⟨z * c, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul, ← hc]
  rfl

end

/-!
## Preparing separate blocks in lockstep

Parallel preparation gives a Kronecker product even on an arbitrary
charged path. The proof uses no probabilistic independence.
-/

section

variable {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}

def pairSource (P : Program G₁ ∅ₚ (L.many I)) (Q : Program G₁ ∅ₚ (M.many I))
    (h : P.time = Q.time) : Program G₁ ∅ₚ ((L.pair M).many I) :=
  (P.par Q h).route (Wiring.addRight _) (Wiring.separate L M I)

theorem pair_time (P : Program G₁ ∅ₚ (L.many I)) (Q : Program G₁ ∅ₚ (M.many I))
    (h : P.time = Q.time) : (pairSource P Q h).time = P.time := by
  rw [pairSource, Program.route_time, Program.par_time]

theorem pair_act {P : Program G₁ ∅ₚ (L.many I)} {Q : Program G₁ ∅ₚ (M.many I)}
    {e : P.time = Q.time} {n A} (h : (pairSource P Q e).act n A) :
    ∃ a b B D, a + b = n ∧ P.act a B ∧ Q.act b D ∧ A = zipped B D := by
  obtain ⟨F, hf, rfl⟩ := Program.route_act h
  obtain ⟨a, b, B, D, rfl, hb, hd, rfl⟩ := Program.par_act hf
  exact ⟨_, _, _, _, rfl, hb, hd, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem zip_smul (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) (a b : ℂ) :
    zipped (a • A) (b • B) = (a * b) • zipped A B := by
  ext x j
  simp [zipped]
  ring

theorem pair_line {P : Program G₁ ∅ₚ (L.many I)} {Q : Program G₁ ∅ₚ (M.many I)}
    (e : P.time = Q.time) {U V} (hp : P.Line U) (hq : Q.Line V) :
    (pairSource P Q e).Line (zipped U V) := by
  intro A ha
  obtain ⟨a, b, B, D, hab, hb, hd, rfl⟩ := pair_act ha
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨r, rfl⟩ := hp B hb
  obtain ⟨s, rfl⟩ := hq D hd
  exact ⟨_, zip_smul _ _ _ _⟩

abbrev duo (q : ℕ) [Fact q.Prime] := (cell q).pair (cell q)

abbrev triple (q : ℕ) [Fact q.Prime] := (duo q).pair (cell q)

abbrev five (q : ℕ) [Fact q.Prime] := (duo q).pair (triple q)

variable [Nonempty I] (C : LinearCode (ZMod p) I)

def twinSeed : Program G₁ ∅ₚ ((duo p).many I) := pairSource (seed C) (seed C) rfl

def threeSeed : Program G₁ ∅ₚ ((triple p).many I) :=
  pairSource (twinSeed C) (seed C) (pair_time (seed C) (seed C) rfl)

def fiveSeed : Program G₁ ∅ₚ ((five p).many I) :=
  pairSource (twinSeed C) (threeSeed C) (by
    unfold threeSeed
    exact (pair_time _ _ _).symm)

def idealLot :=
  let A := uniformColumn C
  zipped (zipped A A) (zipped (zipped A A) A)

theorem five_clean : (fiveSeed C).Line (idealLot C) := by
  have hs : (twinSeed C).Line (zipped (uniformColumn C) (uniformColumn C)) :=
    pair_line _ (seed_clean C) (seed_clean C)
  exact pair_line _ hs (pair_line _ hs (seed_clean C))

end

/-!
## The one-fault preparation alternatives

A faulty preparation is completely unconstrained on its word.
Only the other four words inherit their clean amplitude equations.
-/

abbrev SeedColumn (I : Type) (p : ℕ) := Matrix (I → ZMod p) Unit ℂ

structure Lot (I : Type) (p : ℕ) where
  data : SeedColumn I p
  spare : SeedColumn I p
  tap : SeedColumn I p
  guard : SeedColumn I p
  control : SeedColumn I p

def Lot.state (a : Lot I p) :=
  zipped (zipped a.data a.spare) (zipped (zipped a.tap a.guard) a.control)

def perfect (C : LinearCode κ I) : Lot I p :=
  let U := uniformColumn C
  ⟨U, U, U, U, U⟩

def CleanSeed (C : LinearCode κ I) (A : SeedColumn I p) : Prop :=
  ∃ c : ℂ, A = c • uniformColumn C

def MainOk (C : LinearCode κ I) (a : Lot I p) : Prop :=
  CleanSeed C a.data ∧ CleanSeed C a.tap

def CheckOk (C : LinearCode κ I) (a : Lot I p) : Prop :=
  CleanSeed C a.control ∧ CleanSeed C a.guard

def AtMostOne (C : LinearCode κ I) (a : Lot I p) : Prop :=
  (MainOk C a ∧ CheckOk C a) ∨ (CleanSeed C a.spare ∧
    ((CheckOk C a ∧ (CleanSeed C a.data ∨ CleanSeed C a.tap)) ∨
    (MainOk C a ∧ (CleanSeed C a.control ∨ CleanSeed C a.guard))))

omit [DecidableEq I] [Fintype I] in
theorem clean_uniform (C : LinearCode κ I) : CleanSeed C (uniformColumn C) :=
  ⟨1, (one_smul _ _).symm⟩

omit [DecidableEq I] [Fintype I] in
theorem CleanSeed.mem {C : LinearCode κ I} {A : SeedColumn I p} (h : CleanSeed C A)
    {x : Wd} (hx : A x () ≠ 0) : x ∈ C := by
  obtain ⟨c, rfl⟩ := h
  by_contra hn
  apply hx
  rw [Matrix.smul_apply, uniformColumn, Matrix.of_apply, syndromeTarget,
    ite_eq_right (show x ∉ C.toAddSubgroup from hn), smul_zero]

omit [DecidableEq I] [Fintype I] in
theorem CleanSeed.shift {C : LinearCode κ I} {A : SeedColumn I p} (h : CleanSeed C A)
    (x : Wd) {d : Wd} (hd : d ∈ C) : A (x + d) () = A x () := by
  classical
  obtain ⟨c, rfl⟩ := h
  have he : x + d ∈ C ↔ x ∈ C :=
    ⟨fun hm => by simpa using C.sub_mem hm hd, fun hm => C.add_mem hm hd⟩
  exact congrArg (fun a : ℂ => c • a)
    (ite_congr (propext he) (fun _ => rfl) (fun _ => rfl))

theorem five_alternatives [Nonempty I] (C : LinearCode κ I) {n A}
    (h : (fiveSeed C).act n A) (hn : n ≤ 1) :
    ∃ a, A = Lot.state a ∧ AtMostOne C a := by
  obtain ⟨u, v, B, H, huv, hb, hh, rfl⟩ := pair_act h
  obtain ⟨d, m, D, F, hdm, hd, hm, rfl⟩ := pair_act hb
  obtain ⟨w, b, G, R, hwb, hg, hr, rfl⟩ := pair_act hh
  obtain ⟨a, e, T, E, hae, ht, he, rfl⟩ := pair_act hg
  have ok {k W} (hw : (seed C).act k W) (hk : k = 0) : CleanSeed C W :=
    seed_clean C W (hk ▸ hw)
  refine ⟨⟨D, F, T, E, R⟩, rfl, ?_⟩
  by_cases hf : m = 0
  · right
    refine ⟨ok hm hf, ?_⟩
    by_cases hj : b + e = 0
    · refine Or.inl ⟨⟨ok hr (by omega), ok he (by omega)⟩, ?_⟩
      by_cases hd' : d = 0
      · exact .inl (ok hd hd')
      exact .inr (ok ht (by omega))
    refine Or.inr ⟨⟨ok hd (by omega), ok ht (by omega)⟩, ?_⟩
    by_cases hb' : b = 0
    · exact .inl (ok hr hb')
    exact .inr (ok he (by omega))
  exact Or.inl ⟨⟨ok hd (by omega), ok ht (by omega)⟩, ok hr (by omega), ok he (by omega)⟩

/-!
## Columnwise preparation checks

The data D and reserve F use two fields. In the other three fields,
A checks D, E checks B and B then controls D. One compiled column
performs these additions. A final Fourier gate on B is accompanied
by four waits. The physical implementation may use any local number
of scratch wires, all charged in the same column.
-/

section

abbrev TripleField (p : ℕ) := (ZMod p × ZMod p) × ZMod p

abbrev FiveField (p : ℕ) := (ZMod p × ZMod p) × TripleField p

def comparePerm (p : ℕ) : Equiv.Perm (FiveField p) where
  toFun
    | ((d, f), (a, e), b) => ((d + b, f), (a + d, e + b), b)
  invFun
    | ((x, f), (v, w), b) => ((x - b, f), (v - (x - b), w - b), b)
  left_inv := by rintro ⟨⟨d, f⟩, ⟨a, e⟩, b⟩; simp
  right_inv := by rintro ⟨⟨x, f⟩, ⟨v, w⟩, b⟩; simp

def lastFourier (p : ℕ) [Fact p.Prime] : Program (polynomialAlphabet p) (five p) (five p) :=
  let u := hold (duo p)
  u.par (u.par (fourier 1) (hold_time _)) (Program.par_time _ _ _).symm

def checkTurn (p : ℕ) [Fact p.Prime] : Matrix (FiveField p) (FiveField p) ℂ :=
  let U := (1 : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ)
  U ⊗ₖ (U ⊗ₖ weightedFourier p 1)

theorem check_exact : (lastFourier p).Exact (checkTurn p) :=
  (hold_exact _).par ((hold_exact _).par (fourier_matrix _) (hold_time _))
    (Program.par_time _ _ (hold_time _)).symm

theorem check_gram : (checkTurn p)ᴴ * checkTurn p = 1 := by
  have h := one_mem (Matrix.unitaryGroup (κ × κ) ℂ)
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.kronecker_mem_unitary h
    (Matrix.kronecker_mem_unitary h (weightedFourier_unitary p 1)))

def examined (U : Matrix (I → FiveField p) J ℂ) :=
  Matrix.piKronecker (fun _ : I => checkTurn p) * couple (comparePerm p) U

variable [Nonempty I]

def testColumns (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ)
    [Fact p.Prime] :=
  (applyAll (five p) I (comparePerm p)).seq
    (Program.Batch.assemble (t := (lastFourier p).time)
      (fun _ : I => lastFourier p) (fun _ => rfl)).program

theorem test_moves (U : Matrix (I → FiveField p) J ℂ) (k : ℕ) :
    Moves (testColumns I p) k U (examined U) :=
  Moves.seq (apply_moves _ _ _) (batch_moves _ (F := fun _ => checkTurn p)
    (fun _ => check_gram) (fun _ => check_exact.line) _)

end

section

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

/-!
## Retaining every Fourier record of the five-word check

The final coordinate transforms contract to a single sum over the
control word. All four other words stay explicit.
-/

def staged (x v : Pairs) (b : Wd) : Words := fun i => (x i, v i, b i)

def stageOrder : (Pairs × Pairs × Wd) ≃ Words :=
  ⟨fun z => staged z.1 z.2.1 z.2.2, fun t =>
    (fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2),
    fun _ => rfl, fun _ => rfl⟩

def phase (z b : Wd) : ℂ := χ (b ⬝ᵥ z)

def phaseKernel (z b : Wd) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I * phase z b

omit [DecidableEq I] in
theorem phase_kernel (z b : Wd) :
    (∏ i, weightedFourier p 1 (z i) (b i)) = phaseKernel z b := by
  simp only [weightedFourier_apply, Units.val_one, one_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← AddChar.map_sum_eq_prod, phaseKernel, phase]
  rw [show (∑ i, z i * b i) = b ⬝ᵥ z from dotProduct_comm _ _]

omit [DecidableEq I] in
theorem fifth_entry (x v x' v' : Pairs) (z b : Wd) :
    (Matrix.piKronecker fun _ : I => checkTurn p) (staged x v z) (staged x' v' b) =
      (if x = x' then (1 : ℂ) else 0) *
        ((if v = v' then (1 : ℂ) else 0) * phaseKernel z b) := by
  simp only [Matrix.piKronecker_apply, checkTurn, staged, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Finset.prod_mul_distrib, delta_product, phase_kernel]

theorem fifth_sum (U : Matrix Words J ℂ) (x v : Pairs) (z : Wd) (j : J) :
    (Matrix.piKronecker (fun _ : I => checkTurn p) * U) (staged x v z) j =
      ∑ b, phaseKernel z b * U (staged x v b) j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp stageOrder, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single x ?_ (by simp)).trans ?_
  · intro x' _ hx
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro v' _
    apply Finset.sum_eq_zero
    intro b _
    change Matrix.piKronecker _ _ (staged x' v' b) * _ = _
    rw [fifth_entry, ite_eq_right (Ne.symm hx), zero_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single v ?_ (by simp)).trans ?_
  · intro v' _ hv
    apply Finset.sum_eq_zero
    intro b _
    change Matrix.piKronecker _ _ (staged x v' b) * _ = _
    rw [fifth_entry, ite_eq_right (Ne.symm hv), zero_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change Matrix.piKronecker _ _ (staged x v b) * U (staged x v b) j = _
  rw [fifth_entry, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]

/-!
## Exact candidate amplitudes

Conditioning on a raw triple leaves the reserve independent of the
data. The coherent sum still includes every value of the probe word.
-/

def viewData (r : Records) : Wd := fun i => (r i).1.1

def viewGuard (r : Records) : Wd := fun i => (r i).1.2

def viewPhase (r : Records) : Wd := fun i => (r i).2

def compareTerm (a : Lot I p) (r : Records) (x b : Wd) : ℂ :=
  phaseKernel (viewPhase r) b * (a.data (x - b) () *
    ((a.tap (viewData r - (x - b)) () * a.guard (viewGuard r - b) ()) * a.control b ()))

def candidate (a : Lot I p) (r : Records) : SeedColumn I p :=
  Matrix.of fun x _ => ∑ b, compareTerm a r x b

theorem examined_rows (a : Lot I p) (r : Records) :
    rows (examined a.state) r = zipped (candidate a r) a.spare := by
  ext u j
  let x : Wd := fun i => (u i).1
  let y : Wd := fun i => (u i).2
  let v : Pairs := fun i => (r i).1
  change (Matrix.piKronecker (fun _ : I => checkTurn p) * couple (comparePerm p) a.state)
    (staged u v (viewPhase r)) () =
      (∑ b, compareTerm a r x b) * a.spare y ()
  rw [fifth_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [couple, perm_pull]
  change phaseKernel (viewPhase r) b * ((a.data (x - b) () * a.spare y ()) *
    ((a.tap (viewData r - (x - b)) () * a.guard (viewGuard r - b) ()) * a.control b ())) = _
  unfold compareTerm
  ring

theorem term_present {a : Lot I p} {r : Records} {x : Wd} (hx : candidate a r x () ≠ 0) :
    ∃ b, a.data (x - b) () ≠ 0 ∧ a.tap (viewData r - (x - b)) () ≠ 0 ∧
      a.guard (viewGuard r - b) () ≠ 0 ∧ a.control b () ≠ 0 := by
  by_contra hn
  apply hx
  change (∑ b, compareTerm a r x b) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  unfold compareTerm
  by_contra h
  have he := right_ne_zero_of_mul h
  have hk := right_ne_zero_of_mul he
  have hu := left_ne_zero_of_mul hk
  exact hn ⟨b, left_ne_zero_of_mul he, left_ne_zero_of_mul hu,
    right_ne_zero_of_mul hu, right_ne_zero_of_mul hk⟩

/-!
## Translation laws on the checked candidate

With clean data and tap the amplitude is invariant under code
translations. With clean control and guard it is an eigenvector,
with eigenvalue determined by the observed phase word.
-/

section

omit [DecidableEq I] in
theorem phase_add (z b d : Wd) : phase z (b + d) = phase z b * phase z d := by
  rw [phase, add_dotProduct, AddChar.map_add_eq_mul]
  rfl

omit [DecidableEq I] in
theorem kernel_add (z b d : Wd) :
    phaseKernel z (b + d) = phase z d * phaseKernel z b := by
  rw [phaseKernel, phase_add, phaseKernel]
  ring

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem MainOk.invariant (h : MainOk C a) (r : Records) (x : Wd) {d : Wd} (hd : d ∈ C) :
    candidate a r (x + d) () = candidate a r x () := by
  change (∑ b, compareTerm a r (x + d) b) = ∑ b, compareTerm a r x b
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold compareTerm
  rw [show x + d - b = x - b + d by abel, h.1.shift _ hd,
    show viewData r - (x - b + d) = viewData r - (x - b) + -d by abel,
    h.2.shift _ (C.neg_mem hd)]

theorem CheckOk.eigen (h : CheckOk C a) (r : Records) (x : Wd) {d : Wd} (hd : d ∈ C) :
    candidate a r (x + d) () = phase (viewPhase r) d * candidate a r x () := by
  change (∑ b, compareTerm a r (x + d) b) =
    phase (viewPhase r) d * ∑ b, compareTerm a r x b
  rw [← Equiv.sum_comp (Equiv.addRight d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change compareTerm a r (x + d) (b + d) = _
  unfold compareTerm
  rw [add_sub_add_right_eq_sub, kernel_add, h.1.shift _ hd,
    show viewGuard r - (b + d) = viewGuard r - b + -d by abel,
    h.2.shift _ (C.neg_mem hd), mul_assoc]

theorem clean_views (hm : MainOk C a) (hc : CheckOk C a) {x : Wd}
    (hx : candidate a r x () ≠ 0) :
    viewData r ∈ C ∧ viewGuard r ∈ C ∧ viewPhase r ∈ C.dual := by
  obtain ⟨b, hd, ha, he, hb⟩ := term_present hx
  refine ⟨?_, ?_, LinearCode.mem_dual.mpr ?_⟩
  · simpa using C.add_mem (hm.2.mem ha) (hm.1.mem hd)
  · simpa using C.add_mem (hc.2.mem he) (hc.1.mem hb)
  intro d h
  have hh := (hc.eigen r x h).symm.trans (hm.invariant r x h)
  have hp : phase (viewPhase r) d = 1 :=
    mul_right_cancel₀ hx (hh.trans (one_mul _).symm)
  rw [phase, ← (QuditPauli.phaseChar p).map_zero_eq_one] at hp
  exact ZMod.injective_stdAddChar hp

end

/-!
## From a phase eigenvector on one coset to a physical error

A word in one coset and a character on the code determine the
candidate up to a common scalar. The representatives of both
classes may be changed on the same exceptional set.
-/

section

def kick (e z : κ) : Matrix κ κ ℂ :=
  Matrix.of fun x y => (if x - e = y then 1 else 0) * χ (y * z)

theorem kick_zero : kick (0 : κ) 0 = 1 := by
  ext x y
  simp [kick, Matrix.one_apply]

omit [DecidableEq I] in
theorem kick_entry (e z x y : Wd) :
    (Matrix.piKronecker fun i => kick (e i) (z i)) x y =
      (if x - e = y then 1 else 0) * phase z y := by
  simp only [Matrix.piKronecker_apply, kick, Matrix.of_apply, Finset.prod_mul_distrib,
    ← AddChar.map_sum_eq_prod]
  exact congrArg (fun w : ℂ => w * phase z y) (delta_product (x - e) y)

theorem kick_apply (e z x : Wd) (T : Matrix Wd J ℂ) (j : J) :
    (Matrix.piKronecker (fun i => kick (e i) (z i)) * T) x j =
      phase z (x - e) * T (x - e) j := by
  simp only [Matrix.mul_apply, kick_entry]
  simp

def Near (C : LinearCode κ I) (s : Finset I) (v : Wd) : Prop :=
  ∃ y ∈ C, Agrees s v y

def SupportCoset (C : LinearCode κ I) (v : Wd) (A : SeedColumn I p) : Prop :=
  ∀ x, A x () ≠ 0 → x - v ∈ C

def Eigen (C : LinearCode κ I) (z : Wd) (A : SeedColumn I p) : Prop :=
  ∀ x d, d ∈ C → A (x + d) () = phase z d * A x ()

variable {C : LinearCode (ZMod p) I} {s : Finset I} {v z : I → ZMod p}
  {A : SeedColumn I p}

omit [Fintype I] [DecidableEq I] in
theorem near_zero : Near C s 0 := ⟨0, C.zero_mem, fun _ _ => rfl⟩

theorem eigen_window (h : SupportCoset C v A) (g : Eigen C z A)
    (hv : Near C s v) (hz : Near C.dual s z) :
    A ∈ Window s (uniformColumn C) := by
  obtain ⟨v₀, hv₀, hv⟩ := hv
  obtain ⟨z₀, hz₀, hz⟩ := hz
  let e := v - v₀
  let w := z - z₀
  let R (i : I) := kick (e i) (w i)
  have hs : ∀ i ∉ s, R i = 1 := by
    intro i hi
    simp only [R, e, w, Pi.sub_apply, hv i hi, hz i hi, sub_self, kick_zero]
  have hm : A = (A e () / syndromeAmplitude C.toAddSubgroup) •
      (Matrix.piKronecker R * uniformColumn C) := by
    ext x j
    rw [Matrix.smul_apply, kick_apply, uniformColumn, Matrix.of_apply, syndromeTarget]
    by_cases hx : x - e ∈ C
    · have he : phase w (x - e) = phase z (x - e) := by
        rw [phase, phase, show w = z - z₀ from rfl, dotProduct_sub,
          LinearCode.mem_dual.mp hz₀ _ hx, sub_zero]
      have ht := g e (x - e) hx
      rw [add_sub_cancel] at ht
      rw [ite_eq_left (show x - e ∈ C.toAddSubgroup from hx), he, smul_eq_mul,
        ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (amp_nonzero _), mul_comm]
      exact ht
    rw [ite_eq_right (show x - e ∉ C.toAddSubgroup from hx), mul_zero, smul_zero]
    by_contra hn
    exact hx (by rw [show x - e = x - v + v₀ by unfold e; abel]; exact C.add_mem (h x hn) hv₀)
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs, rfl⟩)

end

/-!
## Bounding candidate errors after any one corrupted preparation

The same exceptional set must explain both the computational records
and the phase record. Passing separate tests with unrelated sets would
not give this support bound.
-/

section

def Accepted (C : LinearCode κ I) (r : Records) : Prop :=
  ∃ s : Finset I, s.card ≤ 1 ∧ Near C s (viewData r) ∧ Near C s (viewGuard r) ∧
    Near C.dual s (viewPhase r)

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem MainOk.eigen (h : MainOk C a) (r : Records) : Eigen C 0 (candidate a r) := by
  intro x d hd
  rw [h.invariant r x hd]
  simp [phase]

theorem data_control (hd : CleanSeed C a.data) (hb : CleanSeed C a.control) (r : Records) :
    SupportCoset C 0 (candidate a r) := by
  intro x hx
  obtain ⟨b, h₁, _, _, h₂⟩ := term_present hx
  simpa using C.add_mem (hd.mem h₁) (hb.mem h₂)

theorem data_guard (hd : CleanSeed C a.data) (he : CleanSeed C a.guard) (r : Records) :
    SupportCoset C (viewGuard r) (candidate a r) := by
  intro x hx
  obtain ⟨b, h₁, _, h₂, _⟩ := term_present hx
  simpa using C.sub_mem (hd.mem h₁) (he.mem h₂)

theorem tap_control (ha : CleanSeed C a.tap) (hb : CleanSeed C a.control) (r : Records) :
    SupportCoset C (viewData r) (candidate a r) := by
  intro x hx
  obtain ⟨b, _, h₁, _, h₂⟩ := term_present hx
  rw [show x - viewData r = b - (viewData r - (x - b)) by abel]
  exact C.sub_mem (hb.mem h₂) (ha.mem h₁)

theorem perfect_candidate (h : MainOk C a) (g : CheckOk C a) (r : Records) :
    CleanSeed C (candidate a r) :=
  empty_window (eigen_window (data_control h.1 g.1 r) (h.eigen r) near_zero near_zero)

theorem accepted_candidate (h : AtMostOne C a) (ha : Accepted C r) :
    ∃ s : Finset I, s.card ≤ 1 ∧ candidate a r ∈ Window s (uniformColumn C) := by
  obtain ⟨s, hs, hv, hw, hz⟩ := ha
  refine ⟨s, hs, ?_⟩
  rcases h with ⟨hm, hc⟩ | ⟨_, ⟨hc, hd | ht⟩ | ⟨hm, hb | he⟩⟩
  · exact eigen_window (data_control hm.1 hc.1 r) (hm.eigen r) near_zero near_zero
  · exact eigen_window (data_control hd hc.1 r) (fun x _ h => hc.eigen r x h) near_zero hz
  · exact eigen_window (tap_control ht hc.1 r) (fun x _ h => hc.eigen r x h) hv hz
  · exact eigen_window (data_control hm.1 hb r) (hm.eigen r) near_zero near_zero
  exact eigen_window (data_guard hm.1 he r) (hm.eigen r) hw near_zero

end

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine
