/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianCut
import FTQCLean.FT.Generic.CoherentNoise.Close
import FTQCLean.FT.Generic.CoherentNoise.Records
import FTQCLean.FT.NearestNeighbor.Line.DiamondKraus
import FTQCLean.FT.Noise.Models.Purification

/-!
# Independent noise on a circuit over any alphabet: the purified fault-path operators

Gottesman, Section 15.8.2, considers independent noise that is not stochastic: every location `L`
of the circuit performs a quantum operation `𝒪_L` close to the ideal one (eq. (15.31)), such as a
gate that rotates by a wrong angle. The operations are purified with separate environments
(eq. (15.33)) and the final state is expanded over the fault paths (eqs. (15.34)-(15.37)); the
amplitude of the faults at `r` given locations is at most `(c ε) ^ r` (eq. (15.38)).

This file does this for every circuit over a gate alphabet (`HilbertMB.Kit.ACircuit`), whose
locations may measure and whose classical computer chooses the later locations from the outcomes.
The noise is a trace-preserving `KrausFamily` for every location and every value of the classical
memory before it, into the systems of the location and its recorded outcome. The computer has a
classical cell for the outcome of every location, initially blank, and the environments are the
register of Kraus labels `QCoh.Bath`.

## Main definitions

* `Kit.ACircuit.Chans`: the channels of the locations.
* `Kit.ACircuit.purOp`: the purified operator of a location with given Kraus operators.
* `QHam.cutT`: the product of the operators of the locations in the order of time, with an operator
  inserted.
* `Kit.ACircuit.pathOp`: **the operators of the fault paths** of the noisy circuit.
* `Kit.ACircuit.inputI`: the initial states of the computer and the bath.

## Main statements

* `Kit.ACircuit.isLocallyBounded_pathOp`: the operators of the fault paths sum to the purified noisy
  circuit (eq. (15.34)), and **eq. (15.38)**: for channels within the amplitude `q` of the ideal
  locations the fault paths with faults at `r` given locations have an amplitude of at most `q ^ r`.
* `Kit.ACircuit.prod_pathOp_mem_tensSp`, `Kit.ACircuit.cutT_pathOp_mem_tensSp`: the fault path `Φ`
  performs the ideal circuit outside `Φ`, also with an operator between two locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.38).
-/

open Finset Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

namespace QHam

open QCoh CoherentTower

/-! ### Operators at a cell -/

namespace Cell

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (c : Cell X Y R)

/-- The adjoint of a controlled operator. -/
theorem op_conjTranspose (N : R → Matrix Y Y ℂ) : (c.op N)ᴴ = c.op fun r => (N r)ᴴ := by
  ext x x'
  rw [conjTranspose_apply, op_apply, op_apply]
  by_cases h : c.set x (c.get x') = x'
  · have h' : c.set x' (c.get x) = x := by rw [← h, c.set_set, c.set_get]
    have hc : c.ctl x' = c.ctl x := by rw [← h, c.ctl_set]
    rw [ite_eq_left h, ite_eq_left h', hc, conjTranspose_apply]
  · have h' : c.set x' (c.get x) ≠ x := fun e => h (by rw [← e, c.set_set, c.set_get])
    rw [ite_eq_right h, ite_eq_right h', star_zero]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- A controlled operator of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_op {N : R → Matrix Y Y ℂ} (hN : ∀ r, (N r).PosSemidef) :
    (c.op N).PosSemidef := by
  choose B hB using fun r =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hN r).nonneg
  have h : c.op N = (c.op B)ᴴ * c.op B := by
    rw [op_conjTranspose, ← map_mul]
    exact congrArg c.op (funext hB)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The action of a controlled operator on a family of vectors. -/
theorem sum_op_smul {H : Type*} [AddCommMonoid H] [Module ℂ H] (N : R → Matrix Y Y ℂ) (f : X → H)
    (x : X) : ∑ x', c.op N x x' • f x' = ∑ y, N (c.ctl x) (c.get x) y • f (c.set x y) := by
  simp only [op_apply, ite_smul, zero_smul]
  rw [← sum_filter]
  refine sum_nbij' c.get (c.set x) (fun _ _ => mem_univ _) (fun y _ => ?_) (fun x' hx' => ?_)
    (fun y _ => c.get_set x y) fun x' hx' => ?_
  · rw [mem_filter, c.get_set]
    exact ⟨mem_univ _, rfl⟩
  · exact (mem_filter.1 hx').2
  · rw [(mem_filter.1 hx').2]

end Cell

/-! ### Sums over the labels of the environment -/

section Labels

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {J : Type} [Fintype J] {S : J → H →ₗᵢ[ℂ] H}

/-- The value of a sum of operators with the label written into the environment. -/
theorem sum_matB_apply (N : J → Matrix X X ℂ) (Ψ : StateSp X H) (x : X) :
    (∑ j, matB (N j) (S j).toContinuousLinearMap) Ψ x = ∑ j, S j (∑ y, N j x y • Ψ y) := by
  rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [matB_apply, map_sum]
  exact sum_congr rfl fun y _ => (map_smul (S j) _ _).symm

/-- **The norm of a purified location**: if `q ^ 2 - ∑_j N_jᴴ N_j` is positive semidefinite, the
operator that applies `N_j` and writes the label `j` into the environment has norm at most `q`. -/
theorem norm_sum_matB_le (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    {N : J → Matrix X X ℂ} {q : ℝ} (hq : 0 ≤ q)
    (hN : (((q ^ 2 : ℝ) : ℂ) • 1 - ∑ j, (N j)ᴴ * N j).PosSemidef) :
    ‖∑ j, matB (N j) (S j).toContinuousLinearMap‖ ≤ q := by
  refine ContinuousLinearMap.opNorm_le_bound _ hq fun Ψ => ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [sum_matB_apply, norm_sq_sum_isometry S horth]
  rw [sum_comm]
  exact sum_norm_sq_sum_smul_le hN _

omit [Fintype X] [DecidableEq X] in
/-- The inner product of two sums of images under isometries with pairwise orthogonal ranges. -/
theorem inner_sum_isometry (horth : ∀ j j', j ≠ j' → ∀ u u', ⟪S j u, S j' u'⟫_ℂ = 0)
    (v w : J → H) : ⟪∑ j, S j (v j), ∑ j, S j (w j)⟫_ℂ = ∑ j, ⟪v j, w j⟫_ℂ := by
  classical
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum, sum_eq_single j (fun j' _ hj' => horth j j' (Ne.symm hj') _ _)
    (fun h => absurd (mem_univ j) h), LinearIsometry.inner_map_map]

end Labels

/-! ### Writing an outcome into a blank cell -/

section Write

variable {O Y : Type} [Fintype O] [DecidableEq O] [Fintype Y] [DecidableEq Y]

/-- **The operator of a location on its cell and its systems**: from the cell in the state `b` it
applies the operator `N o` and writes the outcome `o` into the cell, coherently; it vanishes on the
other states of the cell. -/
def writeOp (b : O) (N : O → Matrix Y Y ℂ) : Matrix (O × Y) (O × Y) ℂ :=
  Matrix.of fun p p' => if p'.1 = b then N p.1 p.2 p'.2 else 0

/-- If `c - ∑_{j, o} N_{j o}ᴴ N_{j o}` is positive semidefinite, so is the difference of `c` and the
Gram matrices of the operators with the outcome written into the cell. -/
theorem posSemidef_writeOp {J : Type} [Fintype J] {N : J → O → Matrix Y Y ℂ} {c : ℝ} (hc : 0 ≤ c)
    (b : O) (h : ((c : ℂ) • 1 - ∑ j, ∑ o, (N j o)ᴴ * N j o).PosSemidef) :
    ((c : ℂ) • 1 - ∑ j, (writeOp b (N j))ᴴ * writeOp b (N j)).PosSemidef := by
  let R : Matrix Y (O × Y) ℂ := Matrix.of fun y p => if p.1 = b ∧ y = p.2 then 1 else 0
  have hR : ∀ (E : Matrix Y Y ℂ) (p p' : O × Y), (Rᴴ * E * R) p p' =
      if p.1 = b ∧ p'.1 = b then E p.2 p'.2 else 0 := by
    intro E p p'
    simp only [Matrix.mul_apply, conjTranspose_apply, R, of_apply]
    by_cases h1 : p.1 = b <;> by_cases h2 : p'.1 = b <;> simp [h1, h2]
  have h1 : (c : ℂ) • 1 - ∑ j, (writeOp b (N j))ᴴ * writeOp b (N j) =
      Rᴴ * ((c : ℂ) • 1 - ∑ j, ∑ o, (N j o)ᴴ * N j o) * R +
        diagonal fun p => if p.1 = b then 0 else (c : ℂ) := by
    ext p p'
    have h2 : (∑ j, (writeOp b (N j))ᴴ * writeOp b (N j)) p p' =
        if p.1 = b ∧ p'.1 = b then (∑ j, ∑ o, (N j o)ᴴ * N j o) p.2 p'.2 else 0 := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, writeOp, of_apply]
      by_cases h1 : p.1 = b <;> by_cases h2 : p'.1 = b <;>
        simp [h1, h2, Fintype.sum_prod_type]
    rw [Matrix.sub_apply, h2, Matrix.add_apply, hR, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, diagonal_apply]
    by_cases h1 : p.1 = b <;> by_cases h2 : p'.1 = b
    · simp [h1, h2, Matrix.one_apply, Prod.ext_iff]
    · have h3 : p ≠ p' := fun e => h2 (e ▸ h1)
      simp [h1, h2, h3]
    · have h3 : p ≠ p' := fun e => h1 (e ▸ h2)
      simp [h1, h2, h3]
    · simp [h1, h2, Matrix.one_apply]
  rw [h1]
  refine (h.conjTranspose_mul_mul_same R).add (PosSemidef.diagonal fun p => ?_)
  change (0 : ℂ) ≤ if p.1 = b then 0 else (c : ℂ)
  split_ifs
  · exact le_rfl
  · exact_mod_cast hc

omit [Fintype O] [Fintype Y] [DecidableEq Y] in
theorem writeOp_add (b : O) (N N' : O → Matrix Y Y ℂ) :
    writeOp b (fun o => N o + N' o) = writeOp b N + writeOp b N' := by
  ext p p'
  simp only [writeOp, of_apply, Matrix.add_apply]
  split_ifs <;> simp

end Write

/-! ### The product in the order of time -/

section Evol

variable (N : ℕ) (𝒜 : Type*)

/-- **The product of the operators of the locations `0, …, N - 1` in the order of time**, later ones
to the left (Gottesman, eq. (15.34)), as a multilinear function. -/
noncomputable def evolT [Ring 𝒜] [Algebra ℂ 𝒜] :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => 𝒜) 𝒜 :=
  (MultilinearMap.mkPiAlgebraFin ℂ N 𝒜).domDomCongr Fin.revPerm

variable {N 𝒜}

theorem evolT_apply [Ring 𝒜] [Algebra ℂ 𝒜] (y : Fin N → 𝒜) :
    evolT N 𝒜 y = ((List.finRange N).map y).reverse.prod := by
  rw [evolT, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply,
    ← List.ofFn_eq_map]
  exact congrArg List.prod (ofFn_rev y)

/-- The product is contractive in each factor. -/
theorem norm_evolT_le [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [NormOneClass 𝒜] (y : Fin N → 𝒜) :
    ‖evolT N 𝒜 y‖ ≤ ∏ i, ‖y i‖ := by
  rw [evolT, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp Fin.revPerm fun i => ‖y i‖

/-! ### An operator between two factors -/

/-- **The product in the order of time with an operator inserted** before the factor `k`, as a
linear map of the operator. -/
noncomputable def cutT [Ring 𝒜] [Algebra ℂ 𝒜] (k : ℕ) (y : Fin N → 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mulLeftRight ℂ ((((List.finRange N).drop k).map y).reverse.prod,
    (((List.finRange N).take k).map y).reverse.prod)

theorem cutT_apply [Ring 𝒜] [Algebra ℂ 𝒜] (k : ℕ) (y : Fin N → 𝒜) (V : 𝒜) :
    cutT k y V = (((List.finRange N).drop k).map y).reverse.prod * V *
      (((List.finRange N).take k).map y).reverse.prod :=
  LinearMap.mulLeftRight_apply _ _ _

theorem cutT_one [Ring 𝒜] [Algebra ℂ 𝒜] (k : ℕ) (y : Fin N → 𝒜) :
    cutT k y 1 = ((List.finRange N).map y).reverse.prod := by
  rw [cutT_apply, mul_one, ← List.prod_append, ← List.reverse_append, ← List.map_append,
    List.take_append_drop]

/-- The inserted operator as a part of the factor `k`, or as a last factor. -/
theorem cutT_eq_evolT [Ring 𝒜] [Algebra ℂ 𝒜] (k : ℕ) (y : Fin N → 𝒜) (V : 𝒜) :
    cutT k y V = (if N ≤ k then V else 1) *
      evolT N 𝒜 fun i => y i * if i.val = k then V else 1 := by
  have h1 : ((List.finRange N).take k).map (fun i => y i * if i.val = k then V else 1) =
      ((List.finRange N).take k).map y := List.map_congr_left fun i hi => by
    rw [ite_eq_right (Nat.ne_of_lt (HilbertMB.Kit.mem_take_finRange.1 hi)), mul_one]
  rw [evolT_apply, cutT_apply]
  rcases lt_or_ge k N with hk | hk
  · have h2 : (List.finRange N).drop k = ⟨k, hk⟩ :: (List.finRange N).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk), List.getElem_finRange]
      rfl
    have h3 : ((List.finRange N).drop (k + 1)).map (fun i => y i * if i.val = k then V else 1) =
        ((List.finRange N).drop (k + 1)).map y := List.map_congr_left fun i hi => by
      have h4 := HilbertMB.Kit.mem_drop_finRange.1 hi
      rw [ite_eq_right (by omega), mul_one]
    have h5 : (List.finRange N).map (fun i => y i * if i.val = k then V else 1) =
        ((List.finRange N).take k).map y ++
          (y ⟨k, hk⟩ * V) :: ((List.finRange N).drop (k + 1)).map y := by
      conv_lhs => rw [← List.take_append_drop k (List.finRange N)]
      rw [List.map_append, h1, h2, List.map_cons, h3, ite_eq_left rfl]
    rw [h5, h2, ite_eq_right (not_le.2 hk), one_mul, List.map_cons, List.reverse_append,
      List.reverse_cons, List.reverse_cons, List.prod_append, List.prod_append, List.prod_append,
      List.prod_singleton, List.prod_singleton]
    simp only [mul_assoc]
  · rw [List.take_of_length_le (List.length_finRange.trans_le hk)] at h1 ⊢
    rw [h1, List.drop_eq_nil_of_le (List.length_finRange.trans_le hk), ite_eq_left hk]
    simp

/-- **The fault paths with an operator inserted**: for operators `G i + D i` of norm at most `1` and
an inserted operator of norm at most `1`, the products with `D i` at the places of `Φ` and `G i` at
the others sum to the whole product and are locally bounded with the rates `‖D i‖`. -/
theorem isLocallyBounded_cutT [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [NormOneClass 𝒜] (k : ℕ) {V : 𝒜}
    (hV : ‖V‖ ≤ 1) (G D : Fin N → 𝒜) (h : ∀ i, ‖G i + D i‖ ≤ 1) :
    ∑ Φ : Finset (Fin N), cutT k (Φ.piecewise D G) V = cutT k (fun i => G i + D i) V ∧
      IsLocallyBounded (fun Φ : Finset (Fin N) => cutT k (Φ.piecewise D G) V)
        fun i => ‖D i‖ := by
  let M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => 𝒜) 𝒜 :=
    (LinearMap.mulLeft ℂ (if N ≤ k then V else 1)).compMultilinearMap
      ((evolT N 𝒜).compLinearMap fun i => LinearMap.mulRight ℂ (if i.val = k then V else 1))
  have hM : ∀ y, cutT k y V = M y := fun y => cutT_eq_evolT k y V
  simp only [hM]
  have h1 : ∀ (p : Prop) [Decidable p], ‖if p then V else (1 : 𝒜)‖ ≤ 1 := fun p _ => by
    split_ifs
    exacts [hV, norm_one.le]
  refine NonMarkovianModel.isLocallyBounded_split M (fun y => ?_) G D h
  suffices h2 : ‖evolT N 𝒜 fun i => y i * if i.val = k then V else 1‖ ≤ ∏ i, ‖y i‖ from
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans h2)
  refine (norm_evolT_le _).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h1 _))

end Evol

end QHam

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel DiamondKraus

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

namespace ACircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- The configurations of the systems of a location. -/
abbrev LocY (i : Fin (n + 2)) : Type := Fin (A.ar (C.prog.sh i)) → Lb

/-- **Independent noise on a circuit** (Gottesman, Section 15.8.2, before eq. (15.31)): a channel
for every location and every value of the classical memory before it, into the systems of the
location and its recorded outcome. -/
abbrev Chans : Type 1 :=
  ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (C.LocY i × A.O (C.prog.sh i))

variable {C}

/-- The labels of the Kraus operators of all locations. -/
abbrev Chans.Lab (T : C.Chans) : Type := Σ i, Σ m, (T i m).Index

variable [Fintype M] [DecidableEq M]

open scoped Classical in
/-- **The purified operator of a location** (Gottesman, eq. (15.33)): the operator `X m a o` of the
label `a` and the outcome `o`, chosen by the memory `m` that the classical computer reads from the
outcomes of the earlier locations, is applied to the systems of the location, the outcome is written
into the cell of the location and the label into the environment. -/
noncomputable def purOp (T : C.Chans) (b : C.Rec) (i : Fin (n + 2))
    (X : ∀ m, (T i m).Index → A.O (C.prog.sh i) → Matrix (C.LocY i) (C.LocY i) ℂ) :
    CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  ∑ e : Σ m, (T i m).Index, matB ((C.locCell Fin.val b i).op fun r =>
    if C.runMem r i = e.1 then writeOp (b i) (X e.1 e.2) else 0)
      (bathS ⟨i, e⟩).toContinuousLinearMap

variable (T : C.Chans) (b : C.Rec) (i : Fin (n + 2))

theorem purOp_add
    (X X' : ∀ m, (T i m).Index → A.O (C.prog.sh i) → Matrix (C.LocY i) (C.LocY i) ℂ) :
    purOp T b i (fun m a o => X m a o + X' m a o) = purOp T b i X + purOp T b i X' := by
  simp only [purOp, ← sum_add_distrib, ← matB_add_left, ← map_add]
  refine sum_congr rfl fun e _ => ?_
  congr 2
  funext r
  rw [Pi.add_apply]
  split_ifs
  · exact writeOp_add _ _ _
  · exact (add_zero _).symm

omit [Fintype M] in
open scoped Classical in
/-- The labels of one location give orthogonal states of the environment. -/
theorem bathS_lab_orth (e e' : Σ m, (T i m).Index) (he : e ≠ e') (u u' : Bath T.Lab) :
    ⟪bathS (⟨i, e⟩ : T.Lab) u, bathS (⟨i, e'⟩ : T.Lab) u'⟫_ℂ = 0 :=
  bathS_orth _ _ (fun h => he (eq_of_heq (Sigma.mk.inj h).2)) u u'

omit [Fintype M] [DecidableEq M] in
/-- The memory before a location does not depend on the cells of the later ones. -/
theorem runMem_earlier (o : C.Rec) : C.runMem (C.earlier Fin.val b i o) i = C.runMem o i :=
  C.runMem_congr fun _ hj => ite_eq_left hj

/-- **The norm of a purified location.** -/
theorem norm_purOp_le
    {X : ∀ m, (T i m).Index → A.O (C.prog.sh i) → Matrix (C.LocY i) (C.LocY i) ℂ} {q : ℝ}
    (hq : 0 ≤ q)
    (hX : ∀ m, (((q ^ 2 : ℝ) : ℂ) • 1 - ∑ a, ∑ o, (X m a o)ᴴ * X m a o).PosSemidef) :
    ‖purOp T b i X‖ ≤ q := by
  classical
  refine norm_sum_matB_le (S := fun e : Σ m, (T i m).Index => bathS (⟨i, e⟩ : T.Lab))
    (bathS_lab_orth T i) hq ?_
  have h := (C.locCell Fin.val b i).posSemidef_op (N := fun r => ((q ^ 2 : ℝ) : ℂ) • 1 -
    ∑ a, (writeOp (b i) (X (C.runMem r i) a))ᴴ * writeOp (b i) (X (C.runMem r i) a))
    fun r => posSemidef_writeOp (sq_nonneg q) (b i) (hX (C.runMem r i))
  refine (congrArg PosSemidef ?_).mpr h
  simp only [Cell.op_conjTranspose, ← map_mul, ← map_sum]
  rw [← map_one (C.locCell Fin.val b i).op, ← map_smul, ← map_sub]
  refine congrArg _ (funext fun r => ?_)
  rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply]
  refine congrArg _ ?_
  rw [Fintype.sum_sigma, sum_eq_single (C.runMem r i) (fun m _ hm => sum_eq_zero fun a _ => ?_)
    (by simp)]
  · refine sum_congr rfl fun a _ => ?_
    rw [Pi.mul_apply, ite_eq_left rfl]
  · rw [Pi.mul_apply, ite_eq_right (Ne.symm hm), Matrix.mul_zero]

variable {T b i}

omit [Fintype M] [DecidableEq M] in
/-- The states before the last locations `l` vanish at the records with a cell of `l` that is not
blank. -/
theorem eq_zero_of_mem_ampR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    {l : List (Fin (n + 2))} {Ψ : StateSp (C.Rec × (B → Lb)) H} (hΨ : Ψ ∈ tensSp H (C.ampR b R l))
    {o : C.Rec} {k : Fin (n + 2)} (hk : k ∈ l) (hb : o k ≠ b k) (q : B → Lb) : Ψ (o, q) = 0 := by
  refine Submodule.span_induction (p := fun Ψ _ => Ψ (o, q) = 0) ?_ rfl
    (fun Ψ Ψ' _ _ h h' => by rw [PiLp.add_apply, h, h', add_zero])
    (fun c Ψ _ h => by rw [PiLp.smul_apply, h, smul_zero]) hΨ
  rintro _ ⟨ξ, hξ, h, rfl⟩
  rw [tensV_apply, (hξ o).1 ⟨k, hk, hb⟩ q, zero_smul]

/-- **One location of a fault run**, for any subspaces of reached vectors: if the operators are such
as the location may perform, the purified operator maps the states before the location to those
after it. -/
theorem purOp_mem_tensSp
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)} {F : Prop}
    {pre l : List (Fin (n + 2))} (hl : pre ++ i :: l = List.finRange (n + 2))
    (hR : ∀ v v', (∀ k ∈ pre, v k = v' k) → R v pre = R v' pre)
    (hstep : ∀ v, ∀ L ∈ locSp (C.prog.sh i) F (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
      ∀ x ∈ R v pre, lift (C.prog.pos i) L *ᵥ x ∈ R v (pre ++ [i]))
    {X : ∀ m, (T i m).Index → A.O (C.prog.sh i) → Matrix (C.LocY i) (C.LocY i) ℂ}
    (hX : ∀ m a o, X m a o ∈ locSp (C.prog.sh i) F (C.prog.sel i m) (A.vis _ o))
    {Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab)}
    (hΨ : Ψ ∈ tensSp (Bath T.Lab) (C.ampR b R (i :: l))) :
    purOp T b i X Ψ ∈ tensSp (Bath T.Lab) (C.ampR b R l) := by
  classical
  rw [purOp, _root_.sum_apply]
  refine Submodule.sum_mem _ ?_
  rintro ⟨m, a⟩ -
  refine Submodule.span_induction (p := fun Ψ _ => matB _ _ Ψ ∈ tensSp _ (C.ampR b R l))
    ?_ ?_ ?_ ?_ hΨ
  · rintro _ ⟨ξ, hξ, h, rfl⟩
    rw [matB_tensV]
    refine tensV_mem_tensSp (op_mulVec_mem_ampR hl hR hstep (fun o => ?_) hξ) _
    change (Matrix.of fun x y => (if C.runMem (C.earlier Fin.val b i o) i = m then
      writeOp (b i) (X m a) else 0) (o i, x) (b i, y)) ∈
        locSp (C.prog.sh i) F (C.prog.sel i (C.runMem o i)) (A.vis _ (o i))
    rw [runMem_earlier]
    by_cases hm : C.runMem o i = m
    · subst hm
      refine (congrArg (· ∈ _) ?_).mpr (hX _ a (o i))
      ext x y
      rw [of_apply, ite_eq_left rfl]
      exact ite_eq_left rfl
    · refine (congrArg (· ∈ _) ?_).mpr (Submodule.zero_mem _)
      ext x y
      rw [of_apply, ite_eq_right hm]
      rfl
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ h1 h2
    rw [map_add]
    exact Submodule.add_mem _ h1 h2
  · intro c _ _ h1
    rw [map_smul]
    exact Submodule.smul_mem _ c h1

omit [Fintype M] [DecidableEq M] in
/-- **The locations of a list**: if the operator of every location maps the states before it to
those after it, the product over the list `l` maps the states before `l` to those after `l`. -/
theorem prod_mem_tensSp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    {y : Fin (n + 2) → CoherentTower.Op (C.Rec × (B → Lb)) H}
    (hy : ∀ i pre l, pre ++ i :: l = List.finRange (n + 2) → ∀ Ψ ∈ tensSp H (C.ampR b R (i :: l)),
      y i Ψ ∈ tensSp H (C.ampR b R l)) (post : List (Fin (n + 2))) :
    ∀ l pre : List (Fin (n + 2)), pre ++ (l ++ post) = List.finRange (n + 2) →
      ∀ Ψ ∈ tensSp H (C.ampR b R (l ++ post)),
        ((l.map y).reverse.prod) Ψ ∈ tensSp H (C.ampR b R post)
  | [], _, _, _, hΨ => hΨ
  | i :: l, pre, hl, Ψ, hΨ => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact prod_mem_tensSp hy post l (pre ++ [i]) (by rw [List.append_assoc]; exact hl) _
      (hy i pre (l ++ post) hl Ψ hΨ)

/-! ### The initial state -/

section Input

variable (C) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The states `ψ ⊗ h` of the systems and the bath, for a normalized `ψ`, as an isometry. -/
noncomputable def tensI {Y : Type} [Fintype Y] {ψ : Y → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    H →ₗᵢ[ℂ] StateSp Y H where
  toFun := tensV ψ
  map_add' h h' := by
    ext p
    simp [tensV_apply]
  map_smul' c h := (smul_tensV c ψ h).symm
  norm_map' h := by
    have h2 : ∑ q, ‖ψ q‖ ^ 2 = 1 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at hψ
      exact_mod_cast hψ
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, tensV_apply, norm_smul, mul_pow, ← sum_mul, h2,
      one_mul]

/-- **The initial states of the computer and the bath**: the cells in the state `b`, the systems in
the input state of the circuit and the bath in any state, as an isometry. -/
noncomputable def inputI (b : C.Rec) : H →ₗᵢ[ℂ] StateSp (C.Rec × (B → Lb)) H :=
  (HamNoise.blankI b H).comp (tensI H C.input_norm)

variable {H}

omit [Fintype M] [DecidableEq M] in
/-- The initial amplitudes are those of the fault runs before all locations. -/
theorem inputI_mem_tensSp (b : C.Rec) (Φ : Finset (Fin (n + 2))) (h : H) :
    C.inputI H b h ∈ tensSp H (C.ampS b Φ (List.finRange (n + 2))) := by
  have h1 : C.inputI H b h = tensV (HamNoise.kitInput C b) h := by
    ext p
    change (if p.1 = b then tensV C.input h p.2 else 0) = _
    rw [tensV_apply, tensV_apply, HamNoise.kitInput, ite_smul, zero_smul]
  rw [h1]
  refine tensV_mem_tensSp (fun o => ⟨?_, fun pre hp => ?_⟩) h
  · rintro ⟨k, -, hk⟩ q
    exact ite_eq_right fun e => hk (congrFun e k)
  · obtain rfl : pre = [] := by simpa using hp
    by_cases ho : o = b
    · refine ⟨1, Submodule.one_le.1 le_rfl, ?_⟩
      rw [onInput_apply, one_mulVec]
      funext q
      exact (ite_eq_left ho).symm
    · refine (show (fun q => HamNoise.kitInput C b (o, q)) = 0 from
        funext fun q => ite_eq_right ho) ▸ Submodule.zero_mem _

end Input

/-! ### The operators of the fault paths -/

variable (T b)

/-- The ideal part of a location: the operators of the ideal instrument with the amplitudes `c`. -/
noncomputable def idealPart (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ) (i : Fin (n + 2)) :
    CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  purOp T b i fun m a o => c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o

/-- The faulty part of a location: the difference of the noisy and the ideal operators. -/
noncomputable def faultPart (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ) (i : Fin (n + 2)) :
    CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  purOp T b i fun m a o =>
    outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o

/-- The purified noisy location `V_L` of eq. (15.33). -/
noncomputable def noisyOp (i : Fin (n + 2)) :
    CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  purOp T b i fun m a o => outcomeOp (T i m) a o

theorem idealPart_add_faultPart (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ)
    (i : Fin (n + 2)) : idealPart T b c i + faultPart T b c i = noisyOp T b i := by
  rw [idealPart, faultPart, ← purOp_add]
  simp only [add_sub_cancel, noisyOp]

/-- **The operators of the fault path `Φ`** (Gottesman, eq. (15.37)): the faulty parts at the
locations of `Φ` and the ideal parts at the others. -/
noncomputable def pathOp (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ)
    (Φ : Finset (Fin (n + 2))) : Fin (n + 2) → CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  Φ.piecewise (faultPart T b c) (idealPart T b c)

/-- **The purified noisy circuit** (Gottesman, eq. (15.34)). -/
noncomputable def chanV : CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab) :=
  ((List.finRange (n + 2)).map (noisyOp T b)).reverse.prod

variable {T}

/-- **The fault paths, with an operator `V` inserted before the location `k`**: their operators sum
to the purified noisy circuit with `V`, and for `‖V‖ ≤ 1` the operators of all fault paths with
faults at the locations of `S` sum to an operator of norm at most `q ^ |S|` (Gottesman,
eqs. (15.34)-(15.38)). -/
theorem isLocallyBounded_pathOp [Nonempty (C.Rec × (B → Lb))] (hT : ∀ i m, (T i m).IsTP)
    {c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ} {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ i m, (((q ^ 2 : ℝ) : ℂ) • 1 - ∑ a, ∑ o,
      (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)ᴴ *
        (outcomeOp (T i m) a o - c i m a o • A.gate (C.prog.sh i) (C.prog.sel i m) o)).PosSemidef)
    (k : ℕ) {V : CoherentTower.Op (C.Rec × (B → Lb)) (Bath T.Lab)} (hV : ‖V‖ ≤ 1) :
    ∑ Φ, cutT k (pathOp T b c Φ) V = cutT k (noisyOp T b) V ∧
      IsLocallyBounded (fun Φ => cutT k (pathOp T b c Φ) V) fun _ => q := by
  have h := isLocallyBounded_cutT k hV (idealPart T b c) (faultPart T b c) fun i => by
    rw [idealPart_add_faultPart]
    refine norm_purOp_le T b i zero_le_one fun m => ?_
    rw [sum_outcomeOp_conj (hT i m), one_pow, Complex.ofReal_one, one_smul, sub_self]
    exact PosSemidef.zero
  refine ⟨h.1.trans ?_, fun S => (h.2 S).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => norm_purOp_le T b i hq (hc i))⟩
  simp only [idealPart_add_faultPart]

variable (T)

/-- **One location of a fault path**, for any subspaces of reached vectors. -/
theorem pathOp_mem_tensSp (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ)
    (Φ : Finset (Fin (n + 2)))
    {R : (∀ j, A.Ov (C.prog.sh j)) → List (Fin (n + 2)) → Submodule ℂ ((B → Lb) → ℂ)}
    (hR : ∀ pre v v', (∀ k ∈ pre, v k = v' k) → R v pre = R v' pre)
    (hstep : ∀ pre i v, ∀ L ∈ locSp (C.prog.sh i) (i ∈ Φ)
      (C.prog.sel i (C.prog.data.memL v pre C.m0)) (v i),
        ∀ x ∈ R v pre, lift (C.prog.pos i) L *ᵥ x ∈ R v (pre ++ [i]))
    (i : Fin (n + 2)) (pre l : List (Fin (n + 2))) (hl : pre ++ i :: l = List.finRange (n + 2))
    (Ψ : StateSp (C.Rec × (B → Lb)) (Bath T.Lab))
    (hΨ : Ψ ∈ tensSp (Bath T.Lab) (C.ampR b R (i :: l))) :
    pathOp T b c Φ i Ψ ∈ tensSp (Bath T.Lab) (C.ampR b R l) := by
  rw [pathOp]
  by_cases hi : i ∈ Φ
  · rw [piecewise_eq_of_mem _ _ _ hi]
    exact purOp_mem_tensSp hl (hR pre) (hstep pre i)
      (fun m a o => by rw [locSp_of_fault hi]; exact Submodule.mem_top) hΨ
  · rw [piecewise_eq_of_notMem _ _ _ hi]
    exact purOp_mem_tensSp hl (hR pre) (hstep pre i)
      (fun m a o => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨o, rfl, rfl⟩))) hΨ

/-- **The form of the fault paths** (Gottesman, eq. (15.37)): from the input state the fault path
`Φ` gives a state with the amplitudes of the fault runs on `Φ`. -/
theorem prod_pathOp_mem_tensSp (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ)
    (Φ : Finset (Fin (n + 2))) (h : Bath T.Lab) :
    ((List.finRange (n + 2)).map (pathOp T b c Φ)).reverse.prod (C.inputI _ b h) ∈
      tensSp (Bath T.Lab) (C.runSpan Φ) := by
  refine tensSp_mono (ampS_nil_le_runSpan b Φ) (prod_mem_tensSp
    (pathOp_mem_tensSp T b c Φ (ops_input_congr Φ) (lift_mulVec_mem_ops_input Φ)) []
    (List.finRange (n + 2)) [] (List.append_nil _) _ ?_)
  rw [List.append_nil]
  exact C.inputI_mem_tensSp b Φ h

/-- **The form of the fault paths with an operator inserted** (Gottesman, eq. (15.37)): from any
state of the systems and the bath with blank cells the fault path `Φ` with the operator `U` before
the location `k` gives a state with the amplitudes of the fault runs on `Φ` with `U`. -/
theorem cutT_pathOp_mem_tensSp (c : ∀ i m, (T i m).Index → A.O (C.prog.sh i) → ℂ)
    (Φ : Finset (Fin (n + 2))) {k : ℕ} (hk : k ≤ n + 2) (U : Matrix (B → Lb) (B → Lb) ℂ)
    (Ψ : StateSp (B → Lb) (Bath T.Lab)) :
    cutT k (pathOp T b c Φ) (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1)
        (HamNoise.blankI b _ Ψ) ∈ tensSp (Bath T.Lab) (C.cutSpan U k Φ) := by
  have hl := List.take_append_drop k (List.finRange (n + 2))
  have h1 := prod_mem_tensSp (R := C.reachV Φ) (pathOp_mem_tensSp T b c Φ
    (fun _ _ _ h => reachV_congr h) (fun _ _ => lift_mulVec_mem_reachV))
    ((List.finRange (n + 2)).drop k) ((List.finRange (n + 2)).take k) [] hl _
    (hl.symm ▸ HamNoise.blankI_mem_tensSp b Ψ Φ)
  have h2 := matB_one_kronecker_mem_tensSp (R' := C.cutReachV U k Φ) (U := U) (fun v pre hp x hx =>
    mulVec_mem_cutReachV (by
      have h3 : pre = (List.finRange (n + 2)).take k := List.append_cancel_right (hp.trans hl.symm)
      rw [h3, List.length_take, List.length_finRange, min_eq_left hk]) v hx) h1
  have h3 := prod_mem_tensSp (R := C.cutReachV U k Φ) (pathOp_mem_tensSp T b c Φ
    (fun _ _ _ h => cutReachV_congr h) (fun _ _ => lift_mulVec_mem_cutReachV)) []
    ((List.finRange (n + 2)).drop k) ((List.finRange (n + 2)).take k)
    (by rw [List.append_nil]; exact hl) _ (by rw [List.append_nil]; exact h2)
  rw [cutT_apply]
  exact tensSp_mono (fun ξ hξ o => cutReachV_le_cutV hk _
    ((hξ o).2 (List.finRange (n + 2)) (List.append_nil _))) h3

end ACircuit

end Kit

end HilbertMB
