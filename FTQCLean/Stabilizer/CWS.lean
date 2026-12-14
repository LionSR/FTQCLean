/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GraphState
import FTQCLean.Stabilizer.Hilbert.Detection
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Codeword Stabilized (CWS) Quantum Codes and the `((5, 6, 2))` Nonadditive Code

A *Codeword Stabilized (CWS)* quantum code on the qubits `ι` is specified by a simple graph
`G : SimpleGraph ι` — defining a graph state `|G⟩` — together with a classical (possibly
nonlinear) binary code `C : Finset (ι → F2)`. Its code space is spanned by the orthonormal
vectors `|w⟩_G = Z^w |G⟩` for `w ∈ C`, giving dimension `K = C.card` even when `K` is not a
power of two.

Every Pauli error `E = i^k X^x Z^z` acts on the CWS basis up to a global unit phase `φ(G, E)` as
`E |w⟩_G = φ(G, E) (-1)^{x · w} |w + clErr G E⟩_G`, where `clErr G E = z + A_G x` is the
induced classical binary error determined by the adjacency matrix `A_G` of `G`. Consequently,
`E` is detectable by the CWS code if and only if no two distinct codewords differ by
`clErr G E`, and whenever `clErr G E = 0` the inner product `x · w` is constant over `C`
(Cross–Smith–Smolin–Zeng 2009, Theorem 3). When `C` is an `F2`-linear subspace, the CWS code
is a stabilizer code.

As the flagship application, we formalize the landmark `((5, 6, 2))` nonadditive quantum code of
Rains–Hardin–Shor–Sloane (1997) in CWS form on the 5-cycle `C₅` with the 6-word nonlinear code
consisting of `00000` and the five cyclic shifts of `01101`. We prove that it has exact
dimension `6` and exact quantum distance `2`, and we prove that no stabilizer code on an odd
number `n ≥ 3` of qubits with distance at least `2` can have stabilizer rank at most `2`. On
five qubits this forces every distance-2 stabilizer code to have dimension at most `4`, so the
`((5, 6, 2))` CWS code strictly beats every 5-qubit stabilizer code of distance at least `2`.

Sources:
* A. Cross, G. Smith, J. A. Smolin, and B. Zeng, *Codeword Stabilized Quantum Codes*, IEEE
  Trans. Inf. Theory 55 (2009), 433–438, `arXiv:0708.1021` (Theorem 3, Section IV).
* E. M. Rains, R. H. Hardin, P. W. Shor, and N. J. A. Sloane, *A Nonadditive Quantum Code*,
  Phys. Rev. Lett. 79 (1997), 953–954, `quant-ph/9703002`.
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Section 9.5 (Codeword Stabilized Codes).

## Main definitions

* `CWS.adjMatrix G`: the binary adjacency matrix `A_G : Matrix ι ι F2` of a simple graph `G`.
* `CWS.cwsVec G w`: the CWS basis state `Z^w |G⟩`.
* `CWS.cwsCode G C`: the CWS quantum code spanned by `{cwsVec G w | w ∈ C}`.
* `CWS.clErr G E`: the induced classical binary error `E.z + A_G *ᵥ E.x`.
* `CWS.singleErrorSet G`, `CWS.errorGraph G`: the single-qubit CWS error patterns and the
  associated CWS error graph on `ι → F2`.
* `Code562.cycle5`, `Code562.codewords`, `Code562.code`: the 5-cycle graph, the 6-word nonlinear
  binary code, and the resulting `((5, 6, 2))` CWS quantum code.

## Main statements

* `CWS.star_cwsVec_dotProduct`: the CWS basis vectors `|w⟩_G` are orthonormal.
* `CWS.finrank_cwsCode`: `Module.finrank ℂ (cwsCode G C) = C.card`.
* `CWS.toMatrix_mulVec_cwsVec`: the CWS Pauli-action formula
  `E |w⟩_G = cwsPhase G E • (-1)^(E.x ⬝ᵥ w) • |w + clErr G E⟩_G`.
* `CWS.toMatrix_mem_detectable_cwsCode_iff`, `CWS.cwsCode_detects_pauli_iff`: the CWS
  error-detection characterization (Cross–Smith–Smolin–Zeng, Theorem 3).
* `CWS.cwsCode_distGE_iff`, `CWS.cwsCode_distGE_two_iff_errorGraph`: CWS distance
  characterization and reduction of distance-2 CWS codes to independent sets of `errorGraph G`.
* `CWS.isStabilizerCode_cwsCode`: additive CWS codes (linear `C`) are stabilizer codes.
* `StabCode.three_le_rank_of_distGE_two_of_odd`: no stabilizer code on an odd number `n ≥ 3` of
  qubits with distance at least `2` has rank at most `2`.
* `Code562.finrank_code`, `Code562.distGE_two`, `Code562.distance_eq_two`: certification of the
  `((5, 6, 2))` nonadditive quantum code.
* `Code562.strictly_beats_all_stabilizer_codes`: every 5-qubit stabilizer code of distance at
  least `2` has dimension strictly less than `6` (in fact at most `4`).
-/

open Matrix Module

/-! ### Part 1: General Codeword Stabilized (CWS) Quantum Codes -/

namespace CWS

section GraphDefs

variable {ι : Type*}

/-- The binary adjacency matrix `A_G : Matrix ι ι F2` of a simple graph `G`. -/
def adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] : Matrix ι ι F2 :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

@[simp] theorem adjMatrix_apply (G : SimpleGraph ι) [DecidableRel G.Adj] (i j : ι) :
    adjMatrix G i j = if G.Adj i j then 1 else 0 := rfl

/-- The adjacency indicator vector of the neighborhood of vertex `i` in `G`. -/
def neighborVec (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) : ι → F2 :=
  fun j => if G.Adj i j then 1 else 0

@[simp] theorem neighborVec_apply (G : SimpleGraph ι) [DecidableRel G.Adj] (i j : ι) :
    neighborVec G i j = if G.Adj i j then 1 else 0 := rfl

@[simp] theorem col_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    (adjMatrix G).col i = neighborVec G i := by
  funext j
  simp [Matrix.col_apply, G.adj_comm]

end GraphDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem adjMatrix_mulVec_single (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    adjMatrix G *ᵥ Pi.single i (1 : F2) = neighborVec G i := by
  simp

/-- The graph state `|G⟩` is fixed by every graph state stabilizer generator `K_v`. -/
theorem toMatrix_graphGen_mulVec_graphState (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) :
    Pauli.toMatrix (Pauli.graphGen G v) *ᵥ StabCode.graphState G = StabCode.graphState G :=
  (StabCode.isBasis_graphGen_ofGraph G).isGeneratedBy.mem_codeSpace_iff.1
    (StabCode.graphState_mem_codeSpace G) v

/-- The product `∏_{v : x v ≠ 0} K_v` of graph state generators indexed by a binary vector
`x`. -/
def graphProd (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → F2) : Pauli ι :=
  (Finset.univ.filter fun v => x v ≠ 0).noncommProd (Pauli.graphGen G)
    (Pauli.setPairwise_commute (Pauli.commute_graphGen G) _)

/-- Every product of graph state generators belongs to the graph state stabilizer `ofGraph G`. -/
theorem graphProd_mem_ofGraph (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → F2) :
    graphProd G x ∈ StabCode.ofGraph G := by
  classical
  have hmem : ∀ s : Finset ι,
      s.noncommProd (Pauli.graphGen G)
        (Pauli.setPairwise_commute (Pauli.commute_graphGen G) _) ∈ StabCode.ofGraph G := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      exact one_mem _
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      exact mul_mem ((StabCode.isBasis_graphGen_ofGraph G).isGeneratedBy.mem a) ih
  exact hmem _

@[simp] theorem graphProd_x (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → F2) :
    (graphProd G x).x = x := by
  have hsymp := Pauli.toSymp_noncommProd (Finset.univ.filter fun v => x v ≠ 0)
    (Pauli.graphGen G) (Pauli.setPairwise_commute (Pauli.commute_graphGen G) _)
  funext u
  have hx := congrFun (congrArg Symp.x hsymp) u
  simp only [GenPauli.x_toSymp, map_sum, Finset.sum_apply, Pauli.graphGen_x,
    Pi.single_apply] at hx
  rw [graphProd, hx]
  by_cases hu : x u = 0
  · have hnot : u ∉ Finset.univ.filter (fun v => x v ≠ 0) := by simp [hu]
    rw [Finset.sum_eq_zero, hu]
    intro v hv
    have hvu : u ≠ v := fun h => hnot (h ▸ hv)
    simp [hvu]
  · have hmem : u ∈ Finset.univ.filter (fun v => x v ≠ 0) := by simp [hu]
    rw [Finset.sum_eq_single u]
    · simp [F2.eq_one_of_ne_zero hu]
    · intro v _ hvu
      simp [Ne.symm hvu]
    · intro h
      exact absurd hmem h

@[simp] theorem graphProd_z (G : SimpleGraph ι) [DecidableRel G.Adj] (x : ι → F2) :
    (graphProd G x).z = adjMatrix G *ᵥ x := by
  have hsymp := Pauli.toSymp_noncommProd (Finset.univ.filter fun v => x v ≠ 0)
    (Pauli.graphGen G) (Pauli.setPairwise_commute (Pauli.commute_graphGen G) _)
  funext u
  have hz := congrFun (congrArg Symp.z hsymp) u
  simp only [GenPauli.z_toSymp, map_sum, Finset.sum_apply, Pauli.graphGen_z] at hz
  rw [graphProd, hz, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases F2.eq_zero_or_eq_one (x v) with hv | hv
  · simp [hv]
  · simp [hv, G.adj_comm]

/-- The graph state `|G⟩` is fixed by every product `graphProd G x` of its generators. -/
theorem toMatrix_graphProd_mulVec_graphState (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : ι → F2) :
    Pauli.toMatrix (graphProd G x) *ᵥ StabCode.graphState G = StabCode.graphState G :=
  StabCode.graphState_mem_codeSpace G (graphProd G x) (graphProd_mem_ofGraph G x)

/-! ### CWS basis vectors and code space -/

/-- The CWS basis vector `|w⟩_G = Z^w |G⟩` associated with graph `G` and classical word `w`. -/
noncomputable def cwsVec (G : SimpleGraph ι) [DecidableRel G.Adj] (w : ι → F2) :
    (ι → F2) → ℂ :=
  Pauli.toMatrix (Pauli.ofZ w) *ᵥ StabCode.graphState G

/-- The CWS basis vectors `|w⟩_G` form an orthonormal family in `(ι → F2) → ℂ`. -/
theorem star_cwsVec_dotProduct (G : SimpleGraph ι) [DecidableRel G.Adj] (w₁ w₂ : ι → F2) :
    star (cwsVec G w₁) ⬝ᵥ cwsVec G w₂ = if w₁ = w₂ then 1 else 0 := by
  have hprod : (Pauli.ofZ w₁ : Pauli ι)⁻¹ * Pauli.ofZ w₂ = Pauli.ofZ (w₁ + w₂) := by
    rw [GenPauli.ofZ_inv, ← GenPauli.ofZ_add]
    congr 1
    funext i
    simp
  have hinner : star (cwsVec G w₁) ⬝ᵥ cwsVec G w₂ =
      star (StabCode.graphState G) ⬝ᵥ
        (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ StabCode.graphState G) := by
    rw [cwsVec, cwsVec, Matrix.star_mulVec_dotProduct_mulVec, Pauli.conjTranspose_toMatrix,
      ← map_mul, hprod]
  rw [hinner]
  by_cases h : w₁ = w₂
  · subst h
    simp [F2.vec_add_self, StabCode.star_graphState_dotProduct_self]
  · simp only [h, ↓reduceIte]
    have hne : ∃ v : ι, w₁ v ≠ w₂ v := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨v, hv⟩ := hne
    have hv1 : w₁ v + w₂ v = 1 := by
      rcases F2.eq_zero_or_eq_one (w₁ v) with h1 | h1 <;>
        rcases F2.eq_zero_or_eq_one (w₂ v) with h2 | h2 <;>
        simp_all
    have hanti : Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) * Pauli.toMatrix (Pauli.graphGen G v) =
        -(Pauli.toMatrix (Pauli.graphGen G v) * Pauli.toMatrix (Pauli.ofZ (w₁ + w₂))) := by
      rw [Pauli.toMatrix_mul_eq_neg_iff, Symp.form_eq_add]
      simp [GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct_comm, hv1]
    have hKv_fix := toMatrix_graphGen_mulVec_graphState G v
    have hKv_herm : (Pauli.toMatrix (Pauli.graphGen G v))ᴴ =
        Pauli.toMatrix (Pauli.graphGen G v) :=
      (Pauli.isHermitian_toMatrix_iff.2 (Pauli.isHermitian_graphGen G v)).eq
    have hKv_sq : Pauli.toMatrix (Pauli.graphGen G v) * Pauli.toMatrix (Pauli.graphGen G v) = 1 :=
      Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_graphGen G v)
    have hneg : star (StabCode.graphState G) ⬝ᵥ
        (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ StabCode.graphState G) =
        -(star (StabCode.graphState G) ⬝ᵥ
          (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ StabCode.graphState G)) := by
      calc star (StabCode.graphState G) ⬝ᵥ
            (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ StabCode.graphState G)
          = star (Pauli.toMatrix (Pauli.graphGen G v) *ᵥ StabCode.graphState G) ⬝ᵥ
              (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ
                (Pauli.toMatrix (Pauli.graphGen G v) *ᵥ StabCode.graphState G)) := by
            rw [hKv_fix]
        _ = star (StabCode.graphState G) ⬝ᵥ
              ((Pauli.toMatrix (Pauli.graphGen G v) *
                (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *
                  Pauli.toMatrix (Pauli.graphGen G v))) *ᵥ StabCode.graphState G) := by
            rw [Matrix.mulVec_mulVec, Matrix.star_mulVec_dotProduct_mulVec, hKv_herm]
        _ = star (StabCode.graphState G) ⬝ᵥ
              ((-(Pauli.toMatrix (Pauli.graphGen G v) *
                (Pauli.toMatrix (Pauli.graphGen G v) *
                  Pauli.toMatrix (Pauli.ofZ (w₁ + w₂))))) *ᵥ StabCode.graphState G) := by
            rw [hanti, Matrix.mul_neg]
        _ = -(star (StabCode.graphState G) ⬝ᵥ
              (Pauli.toMatrix (Pauli.ofZ (w₁ + w₂)) *ᵥ StabCode.graphState G)) := by
            rw [← Matrix.mul_assoc, hKv_sq, Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg]
    exact CharZero.eq_neg_self_iff.1 hneg

/-- The full family of CWS basis vectors `|w⟩_G` is linearly independent over `ℂ`. -/
theorem linearIndependent_cwsVec (G : SimpleGraph ι) [DecidableRel G.Adj] :
    LinearIndependent ℂ (cwsVec G) := by
  refine Fintype.linearIndependent_iff.2 fun c hc w₀ => ?_
  have h := congrArg (fun ψ => star (cwsVec G w₀) ⬝ᵥ ψ) hc
  simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    star_cwsVec_dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h
  exact h

/-- The Codeword Stabilized (CWS) quantum code associated with a simple graph `G` and a
classical binary code `C : Finset (ι → F2)`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/cws> -/
noncomputable def cwsCode (G : SimpleGraph ι) [DecidableRel G.Adj] (C : Finset (ι → F2)) :
    QCode (ι → F2) :=
  Submodule.span ℂ (cwsVec G '' (C : Set (ι → F2)))

/-- Each codeword `w ∈ C` yields a basis state `cwsVec G w` in `cwsCode G C`. -/
theorem cwsVec_mem_cwsCode {G : SimpleGraph ι} [DecidableRel G.Adj] {C : Finset (ι → F2)}
    {w : ι → F2} (hw : w ∈ C) : cwsVec G w ∈ cwsCode G C :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- The Hilbert-space dimension of a CWS quantum code equals the number of classical codewords
`|C|`. -/
theorem finrank_cwsCode (G : SimpleGraph ι) [DecidableRel G.Adj] (C : Finset (ι → F2)) :
    Module.finrank ℂ (cwsCode G C) = C.card := by
  have hli : LinearIndependent ℂ (fun w : C => cwsVec G w.val) :=
    (linearIndependent_cwsVec G).comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun w : C => cwsVec G w.val) = cwsVec G '' (C : Set (ι → F2)) := by
    ext ψ
    simp
  rw [cwsCode, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-! ### CWS error mapping and Pauli action -/

/-- The classical binary error `clErr G E = E.z + A_G *ᵥ E.x` induced by a Pauli operator `E`
on the graph `G` (Cross–Smith–Smolin–Zeng 2009). -/
def clErr (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) : ι → F2 :=
  E.z + adjMatrix G *ᵥ E.x

omit [DecidableEq ι] in
theorem clErr_ofZ (G : SimpleGraph ι) [DecidableRel G.Adj] (z : ι → F2) :
    clErr G (Pauli.ofZ z) = z := by
  simp [clErr]

theorem clErr_Z (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    clErr G (Pauli.Z i) = Pi.single i 1 := by
  simp [clErr]

theorem clErr_X (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    clErr G (Pauli.X i) = neighborVec G i := by
  simp [clErr]

theorem clErr_Y (G : SimpleGraph ι) [DecidableRel G.Adj] (i : ι) :
    clErr G (Pauli.Y i) = Pi.single i 1 + neighborVec G i := by
  simp [clErr]

/-- The `ZMod 4` phase exponent of the global CWS phase `cwsPhase G E`. -/
def cwsPhaseExp (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) : ZMod 4 :=
  E.phase - (graphProd G E.x).phase + F2.toPhase ((E.z + adjMatrix G *ᵥ E.x) ⬝ᵥ E.x)

/-- The `w`-independent unit complex phase picked up when `E` acts on a CWS basis state
`|w⟩_G`. -/
noncomputable def cwsPhase (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) : ℂ :=
  Complex.I ^ (cwsPhaseExp G E).val

theorem norm_cwsPhase (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) :
    ‖cwsPhase G E‖ = 1 := by
  rw [cwsPhase, norm_pow, Complex.norm_I, one_pow]

theorem cwsPhase_ne_zero (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) :
    cwsPhase G E ≠ 0 := by
  intro h
  have h1 := norm_cwsPhase G E
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Pauli group factorization behind the CWS error-mapping theorem: moving `E` past `Z^w`
yields `Z^{w + clErr G E}` times the graph-state stabilizer element `graphProd G E.x`, with
word-dependent sign `(-1)^{E.x · w}`. -/
theorem mul_ofZ_eq (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Pauli ι) (w : ι → F2) :
    E * Pauli.ofZ w =
      Pauli.scalar (cwsPhaseExp G E) * Pauli.scalar (F2.toPhase (E.x ⬝ᵥ w)) *
        Pauli.ofZ (w + clErr G E) * graphProd G E.x := by
  ext1
  · simp
  · simp only [GenPauli.mul_z, GenPauli.ofZ_z, GenPauli.scalar_z, zero_add, graphProd_z, clErr]
    calc E.z + w = w + E.z + (adjMatrix G *ᵥ E.x + adjMatrix G *ᵥ E.x) := by
          rw [F2.vec_add_self, add_zero, add_comm]
      _ = w + (E.z + adjMatrix G *ᵥ E.x) + adjMatrix G *ᵥ E.x := by abel
  · simp only [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.scalar_phase, GenPauli.ofZ_x,
      GenPauli.scalar_z, GenPauli.scalar_x, dotProduct_zero, F2.toPhase_zero, add_zero, zero_add,
      GenPauli.mul_z, GenPauli.ofZ_z, graphProd_x, clErr, cwsPhaseExp]
    have hdot : (w + (E.z + adjMatrix G *ᵥ E.x)) ⬝ᵥ E.x =
        E.x ⬝ᵥ w + (E.z + adjMatrix G *ᵥ E.x) ⬝ᵥ E.x := by
      rw [add_dotProduct, dotProduct_comm w E.x]
    rw [hdot, map_add]
    set a : ZMod 4 := F2.toPhase (E.x ⬝ᵥ w)
    set b : ZMod 4 := F2.toPhase ((E.z + adjMatrix G *ᵥ E.x) ⬝ᵥ E.x)
    have ha : a + a = 0 := F2.toPhase_add_self _
    have hb : b + b = 0 := F2.toPhase_add_self _
    calc E.phase = E.phase + 0 + 0 := by abel
      _ = E.phase + (a + a) + (b + b) := by rw [ha, hb]
      _ = E.phase - (graphProd G E.x).phase + b + a + (graphProd G E.x).phase + (a + b) := by
          abel

/-- **CWS Pauli-Action Formula** (Cross–Smith–Smolin–Zeng 2009): every Pauli operator `E` maps
each CWS basis state `|w⟩_G` to `|w + clErr G E⟩_G` multiplied by the `w`-independent unit phase
`cwsPhase G E` and the codeword-dependent sign `(-1)^{E.x · w}`. -/
theorem toMatrix_mulVec_cwsVec (G : SimpleGraph ι) [DecidableRel G.Adj]
    (E : Pauli ι) (w : ι → F2) :
    Pauli.toMatrix E *ᵥ cwsVec G w =
      cwsPhase G E • ((-1 : ℂ) ^ (E.x ⬝ᵥ w).val) • cwsVec G (w + clErr G E) := by
  have hsign : Complex.I ^ (F2.toPhase (E.x ⬝ᵥ w)).val = (-1 : ℂ) ^ (E.x ⬝ᵥ w).val := by
    rw [← Pauli.phaseChar_apply, Pauli.phaseChar_toPhase]
  calc Pauli.toMatrix E *ᵥ cwsVec G w
      = Pauli.toMatrix (E * Pauli.ofZ w) *ᵥ StabCode.graphState G := by
        rw [cwsVec, Matrix.mulVec_mulVec, ← map_mul]
    _ = Pauli.toMatrix (Pauli.scalar (cwsPhaseExp G E) * Pauli.scalar (F2.toPhase (E.x ⬝ᵥ w)) *
          Pauli.ofZ (w + clErr G E) * graphProd G E.x) *ᵥ StabCode.graphState G := by
        rw [mul_ofZ_eq G E w]
    _ = Pauli.toMatrix (Pauli.scalar (cwsPhaseExp G E)) *ᵥ
          (Pauli.toMatrix (Pauli.scalar (F2.toPhase (E.x ⬝ᵥ w))) *ᵥ
            (Pauli.toMatrix (Pauli.ofZ (w + clErr G E)) *ᵥ
              (Pauli.toMatrix (graphProd G E.x) *ᵥ StabCode.graphState G))) := by
        simp only [map_mul, ← Matrix.mulVec_mulVec]
    _ = cwsPhase G E • ((-1 : ℂ) ^ (E.x ⬝ᵥ w).val) • cwsVec G (w + clErr G E) := by
        rw [toMatrix_graphProd_mulVec_graphState, Pauli.toMatrix_scalar, Pauli.toMatrix_scalar,
          Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hsign]
        rfl

/-- Existential form of the CWS Pauli-action formula with a `w`-independent unit phase `φ`. -/
theorem exists_unit_phase_toMatrix_mulVec_cwsVec (G : SimpleGraph ι) [DecidableRel G.Adj]
    (E : Pauli ι) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ w : ι → F2,
      Pauli.toMatrix E *ᵥ cwsVec G w =
        φ • ((-1 : ℂ) ^ (E.x ⬝ᵥ w).val) • cwsVec G (w + clErr G E) :=
  ⟨cwsPhase G E, norm_cwsPhase G E, toMatrix_mulVec_cwsVec G E⟩

/-- Matrix element of a Pauli operator `E` between two CWS basis vectors `|w₁⟩_G` and
`|w₂⟩_G`. -/
theorem star_cwsVec_dotProduct_toMatrix_mulVec_cwsVec (G : SimpleGraph ι) [DecidableRel G.Adj]
    (E : Pauli ι) (w₁ w₂ : ι → F2) :
    star (cwsVec G w₁) ⬝ᵥ (Pauli.toMatrix E *ᵥ cwsVec G w₂) =
      if w₁ + w₂ = clErr G E then cwsPhase G E * (-1 : ℂ) ^ (E.x ⬝ᵥ w₂).val else 0 := by
  have heq : w₁ = w₂ + clErr G E ↔ w₁ + w₂ = clErr G E := by
    constructor <;> intro h
    · rw [h]
      calc w₂ + clErr G E + w₂ = (w₂ + w₂) + clErr G E := by abel
        _ = clErr G E := by rw [F2.vec_add_self, zero_add]
    · rw [← h]
      calc w₁ = w₁ + (w₂ + w₂) := by rw [F2.vec_add_self, add_zero]
        _ = w₂ + (w₁ + w₂) := by abel
  rw [toMatrix_mulVec_cwsVec, dotProduct_smul, dotProduct_smul, star_cwsVec_dotProduct,
    smul_eq_mul, smul_eq_mul]
  simp only [heq]
  split_ifs <;> ring

/-! ### CWS error detection and distance theorems -/

private theorem mem_detectable_cwsCode_iff_basis (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    M ∈ QCode.detectable (cwsCode G C) ↔
      ∃ c : ℂ, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
        star (cwsVec G w₁) ⬝ᵥ (M *ᵥ cwsVec G w₂) = if w₁ = w₂ then c else 0 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    rw [hc _ (cwsVec_mem_cwsCode hw₁) _ (cwsVec_mem_cwsCode hw₂), star_cwsVec_dotProduct]
    split_ifs <;> simp
  · rintro ⟨c, hc⟩
    refine ⟨c, fun ψ hψ φ hφ => ?_⟩
    induction hψ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w₁, hw₁, rfl⟩ := h
      induction hφ using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨w₂, hw₂, rfl⟩ := h'
        rw [hc w₁ hw₁ w₂ hw₂, star_cwsVec_dotProduct]
        split_ifs <;> simp
      | zero => simp
      | add φ₁ φ₂ _ _ ih₁ ih₂ =>
        rw [Matrix.mulVec_add, dotProduct_add, dotProduct_add, mul_add, ih₁, ih₂]
      | smul a φ₁ _ ih =>
        rw [Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ih]
        ring
    | zero => simp
    | add ψ₁ ψ₂ _ _ ih₁ ih₂ =>
      rw [star_add, add_dotProduct, add_dotProduct, mul_add, ih₁, ih₂]
    | smul a ψ₁ _ ih =>
      rw [star_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ih]
      ring

private theorem neg_one_pow_val_inj {a b : F2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase] at h
  exact F2.toPhase_injective (Pauli.phaseChar_injective h)

/-- **Fundamental CWS Error-Detection Theorem** (Cross–Smith–Smolin–Zeng 2009, Theorem 3):
a Pauli operator `E` is detectable by `cwsCode G C` if and only if
1. no two distinct codewords `w₁, w₂ ∈ C` differ by `clErr G E`, and
2. if `clErr G E = 0`, then `E.x ⬝ᵥ w` is constant over all `w ∈ C`. -/
theorem toMatrix_mem_detectable_cwsCode_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (E : Pauli ι) :
    Pauli.toMatrix E ∈ QCode.detectable (cwsCode G C) ↔
      (∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → w₁ + w₂ ≠ clErr G E) ∧
      (clErr G E = 0 → ∀ w₁ ∈ C, ∀ w₂ ∈ C, E.x ⬝ᵥ w₁ = E.x ⬝ᵥ w₂) := by
  rw [mem_detectable_cwsCode_iff_basis]
  simp_rw [star_cwsVec_dotProduct_toMatrix_mulVec_cwsVec]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun w₁ hw₁ w₂ hw₂ hne heq => ?_, fun h0 w₁ hw₁ w₂ hw₂ => ?_⟩
    · have h := hc w₁ hw₁ w₂ hw₂
      simp only [heq, hne, ↓reduceIte] at h
      have hsign : (-1 : ℂ) ^ (E.x ⬝ᵥ w₂).val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_ne_zero (cwsPhase_ne_zero G E) hsign h
    · have h1 := hc w₁ hw₁ w₁ hw₁
      have h2 := hc w₂ hw₂ w₂ hw₂
      simp only [F2.vec_add_self, h0, ↓reduceIte] at h1 h2
      have heq := h1.trans h2.symm
      exact neg_one_pow_val_inj (mul_left_cancel₀ (cwsPhase_ne_zero G E) heq)
  · rintro ⟨hdiff, hconst⟩
    rcases C.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact ⟨0, fun w₁ hw₁ => absurd hw₁ (Finset.notMem_empty w₁)⟩
    · by_cases h0 : clErr G E = 0
      · refine ⟨cwsPhase G E * (-1 : ℂ) ^ (E.x ⬝ᵥ w₀).val, ?_⟩
        intro w₁ hw₁ w₂ hw₂
        by_cases heq : w₁ = w₂
        · subst heq
          simp only [F2.vec_add_self, h0, ↓reduceIte, hconst h0 w₁ hw₁ w₀ hw₀]
        · have hne0 : w₁ + w₂ ≠ clErr G E := hdiff w₁ hw₁ w₂ hw₂ heq
          simp only [hne0, heq, ↓reduceIte]
      · refine ⟨0, fun w₁ hw₁ w₂ hw₂ => ?_⟩
        by_cases heq : w₁ = w₂
        · subst heq
          simp only [F2.vec_add_self, Ne.symm h0, ↓reduceIte]
        · simp only [hdiff w₁ hw₁ w₂ hw₂ heq, heq, ↓reduceIte]

/-- Singleton-set form of the CWS Error-Detection Theorem
(Cross–Smith–Smolin–Zeng, Theorem 3). -/
theorem cwsCode_detects_pauli_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (E : Pauli ι) :
    QCode.Detects (cwsCode G C) {Pauli.toMatrix E} ↔
      (∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → w₁ + w₂ ≠ clErr G E) ∧
      (clErr G E = 0 → ∀ w₁ ∈ C, ∀ w₂ ∈ C, E.x ⬝ᵥ w₁ = E.x ⬝ᵥ w₂) := by
  rw [QCode.Detects, Set.singleton_subset_iff]
  exact toMatrix_mem_detectable_cwsCode_iff G C E

/-- Set-of-Paulis form of the CWS Error-Detection Theorem
(Cross–Smith–Smolin–Zeng, Theorem 3). -/
theorem cwsCode_detects_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (𝓔 : Set (Pauli ι)) :
    QCode.Detects (cwsCode G C) (Pauli.toMatrix '' 𝓔) ↔
      ∀ E ∈ 𝓔,
        (∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → w₁ + w₂ ≠ clErr G E) ∧
        (clErr G E = 0 → ∀ w₁ ∈ C, ∀ w₂ ∈ C, E.x ⬝ᵥ w₁ = E.x ⬝ᵥ w₂) := by
  rw [QCode.detects_iff, Set.forall_mem_image]
  exact forall₂_congr fun E _ => toMatrix_mem_detectable_cwsCode_iff G C E

/-- **CWS Distance Theorem**: `cwsCode G C` has quantum distance at least `d` if and only if
every Pauli operator `E` of weight `1 ≤ E.weight < d` satisfies the two CWS detection
conditions. -/
theorem cwsCode_distGE_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (d : ℕ) :
    QCode.DistGE (X := fun _ : ι => F2) (cwsCode G C) d ↔
      ∀ E : Pauli ι, 1 ≤ E.weight → E.weight < d →
        (∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → w₁ + w₂ ≠ clErr G E) ∧
        (clErr G E = 0 → ∀ w₁ ∈ C, ∀ w₂ ∈ C, E.x ⬝ᵥ w₁ = E.x ⬝ᵥ w₂) := by
  rw [QCode.distGE_iff_pauli]
  constructor
  · intro h E _ hlt
    exact (toMatrix_mem_detectable_cwsCode_iff G C E).1 (h E hlt)
  · intro h E hlt
    rw [toMatrix_mem_detectable_cwsCode_iff]
    by_cases hw : E.weight = 0
    · have hE := GenPauli.weight_eq_zero.1 hw
      have hx : E.x = 0 := by rw [hE]; rfl
      have hz : E.z = 0 := by rw [hE]; rfl
      have hcl : clErr G E = 0 := by simp [clErr, hx, hz]
      refine ⟨fun w₁ _ w₂ _ hne heq => hne ?_, fun _ w₁ _ w₂ _ => by simp [hx]⟩
      rw [hcl] at heq
      calc w₁ = w₁ + (w₂ + w₂) := by rw [F2.vec_add_self, add_zero]
        _ = (w₁ + w₂) + w₂ := by abel
        _ = w₂ := by rw [heq, zero_add]
    · exact h E (Nat.pos_of_ne_zero hw) hlt

/-! ### Weight-1 errors and the CWS error graph for distance 2 -/

/-- The set of classical binary errors induced by single-qubit Pauli operators on `G`:
`e_i` (from `Z_i`), `N_G(i)` (from `X_i`), and `e_i + N_G(i)` (from `Y_i`). -/
def singleErrorSet (G : SimpleGraph ι) [DecidableRel G.Adj] : Set (ι → F2) :=
  {e | ∃ i : ι,
    e = Pi.single i 1 ∨ e = neighborVec G i ∨ e = Pi.single i 1 + neighborVec G i}

/-- Every weight-1 Pauli operator maps under `clErr G` into `singleErrorSet G`. -/
theorem clErr_mem_singleErrorSet_of_weight_eq_one (G : SimpleGraph ι) [DecidableRel G.Adj]
    {E : Pauli ι} (hw : E.weight = 1) : clErr G E ∈ singleErrorSet G := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (E.weight_eq_card_support ▸ hw)
  have hsupp : ∀ j : ι, j ≠ i → E.x j = 0 ∧ E.z j = 0 := by
    intro j hj
    have hnot : j ∉ E.support := by rw [hi]; simpa using hj
    rw [GenPauli.mem_support, not_or, not_not, not_not] at hnot
    exact hnot
  have hx_eq : E.x = Pi.single i (E.x i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, (hsupp j hj).1]
  have hz_eq : E.z = Pi.single i (E.z i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, (hsupp j hj).2]
  have hmem : i ∈ E.support := by rw [hi]; exact Finset.mem_singleton_self i
  rw [GenPauli.mem_support] at hmem
  refine ⟨i, ?_⟩
  rcases F2.eq_zero_or_eq_one (E.x i) with hxi | hxi <;>
    rcases F2.eq_zero_or_eq_one (E.z i) with hzi | hzi
  · exact absurd hmem (by simp [hxi, hzi])
  · left
    simp [clErr, hx_eq, hz_eq, hxi, hzi]
  · right; left
    simp [clErr, hx_eq, hz_eq, hxi, hzi]
  · right; right
    simp [clErr, hx_eq, hz_eq, hxi, hzi]

/-- Every element of `singleErrorSet G` arises as `clErr G E` for some weight-1 Pauli `E`. -/
theorem exists_weight_one_clErr_eq_of_mem_singleErrorSet (G : SimpleGraph ι) [DecidableRel G.Adj]
    {e : ι → F2} (he : e ∈ singleErrorSet G) :
    ∃ E : Pauli ι, E.weight = 1 ∧ clErr G E = e := by
  rcases he with ⟨i, rfl | rfl | rfl⟩
  · exact ⟨Pauli.Z i, GenPauli.weight_Z i, clErr_Z G i⟩
  · exact ⟨Pauli.X i, GenPauli.weight_X i, clErr_X G i⟩
  · refine ⟨Pauli.Y i, ?_, clErr_Y G i⟩
    have hsupp : (Pauli.Y i).support = {i} := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [GenPauli.weight_eq_card_support, hsupp, Finset.card_singleton]

omit [Fintype ι] in
/-- On a graph without isolated vertices, every single-qubit CWS error pattern is nonzero. -/
theorem zero_notMem_singleErrorSet_of_no_isolated (G : SimpleGraph ι) [DecidableRel G.Adj]
    (hG : ∀ i : ι, ∃ j : ι, G.Adj i j) : (0 : ι → F2) ∉ singleErrorSet G := by
  rintro ⟨i, h1 | h2 | h3⟩
  · have h := congrFun h1 i
    simp at h
  · obtain ⟨j, hj⟩ := hG i
    have h := congrFun h2 j
    simp [hj] at h
  · have h := congrFun h3 i
    simp at h

/-- The CWS error graph `Γ_G` on binary words `ι → F2`: two distinct words are adjacent when
their sum is a single-qubit CWS error pattern. -/
def errorGraph (G : SimpleGraph ι) [DecidableRel G.Adj] : SimpleGraph (ι → F2) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ w₁ + w₂ ∈ singleErrorSet G
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- On a graph without isolated vertices, `cwsCode G C` has distance at least `2` if and only if
no two distinct codewords differ by an element of `singleErrorSet G`. -/
theorem cwsCode_distGE_two_iff_of_no_isolated (G : SimpleGraph ι) [DecidableRel G.Adj]
    (hG : ∀ i : ι, ∃ j : ι, G.Adj i j) (C : Finset (ι → F2)) :
    QCode.DistGE (X := fun _ : ι => F2) (cwsCode G C) 2 ↔
      ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ → w₁ + w₂ ∉ singleErrorSet G := by
  rw [cwsCode_distGE_iff]
  have hzero := zero_notMem_singleErrorSet_of_no_isolated G hG
  constructor
  · intro h w₁ hw₁ w₂ hw₂ hne hmem
    obtain ⟨E, hEw, hcl⟩ := exists_weight_one_clErr_eq_of_mem_singleErrorSet G hmem
    exact (h E (by omega) (by omega)).1 w₁ hw₁ w₂ hw₂ hne hcl.symm
  · intro h E h1 h2
    have hEw : E.weight = 1 := by omega
    have hcl_mem := clErr_mem_singleErrorSet_of_weight_eq_one G hEw
    have hcl_ne : clErr G E ≠ 0 := fun h0 => hzero (h0 ▸ hcl_mem)
    exact ⟨fun w₁ hw₁ w₂ hw₂ hne heq => h w₁ hw₁ w₂ hw₂ hne (heq ▸ hcl_mem),
      fun h0 => absurd h0 hcl_ne⟩

/-- On a graph without isolated vertices, `cwsCode G C` has distance at least `2` if and only if
`C` is an independent set in the CWS error graph `errorGraph G`. -/
theorem cwsCode_distGE_two_iff_errorGraph (G : SimpleGraph ι) [DecidableRel G.Adj]
    (hG : ∀ i : ι, ∃ j : ι, G.Adj i j) (C : Finset (ι → F2)) :
    QCode.DistGE (X := fun _ : ι => F2) (cwsCode G C) 2 ↔
      (C : Set (ι → F2)).Pairwise fun w₁ w₂ => ¬ (errorGraph G).Adj w₁ w₂ := by
  rw [cwsCode_distGE_two_iff_of_no_isolated G hG C]
  constructor
  · intro h w₁ hw₁ w₂ hw₂ hne hadj
    exact h w₁ hw₁ w₂ hw₂ hne hadj.2
  · intro h w₁ hw₁ w₂ hw₂ hne hmem
    exact h hw₁ hw₂ hne ⟨hne, hmem⟩

/-! ### Additive CWS codes are stabilizer codes -/

/-- When the classical binary code `C` is an `F2`-linear subspace (`0 ∈ C` and closed under `+`),
the CWS code `cwsCode G C` is the code space of a genuine stabilizer code `S : StabCode ι`. -/
theorem exists_stabCode_codeSpace_eq_cwsCode (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (h0 : (0 : ι → F2) ∈ C)
    (hadd : ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ + w₂ ∈ C) :
    ∃ S : StabCode ι, S.codeSpace = cwsCode G C := by
  classical
  let W : Submodule F2 (ι → F2) :=
    { carrier := (C : Set (ι → F2))
      zero_mem' := h0
      add_mem' := fun {a b} ha hb => hadd a ha b hb
      smul_mem' := fun c {x} hx => by
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simpa using h0
        · simpa using hx }
  let B : LinearMap.BilinForm F2 (ι → F2) :=
    LinearMap.mk₂ F2 (fun x y => x ⬝ᵥ y)
      (fun _ _ _ => add_dotProduct _ _ _)
      (fun _ _ _ => smul_dotProduct _ _ _)
      (fun _ _ _ => dotProduct_add _ _ _)
      (fun _ _ _ => dotProduct_smul _ _ _)
  have hB : B.Nondegenerate := by
    have hl : ∀ x : ι → F2, (∀ y, x ⬝ᵥ y = 0) → x = 0 := fun x hx => funext fun i => by
      simpa [dotProduct_single] using hx (Pi.single i 1)
    exact ⟨hl, fun y hy => hl y fun x => by rw [dotProduct_comm]; exact hy x⟩
  let H : Subgroup (Pauli ι) :=
    { carrier := {P | P ∈ StabCode.ofGraph G ∧ ∀ w ∈ C, P.x ⬝ᵥ w = 0}
      one_mem' := ⟨one_mem _, fun _ _ => by simp⟩
      mul_mem' := fun {P Q} hP hQ =>
        ⟨mul_mem hP.1 hQ.1, fun w hw => by
          simp [GenPauli.mul_x, add_dotProduct, hP.2 w hw, hQ.2 w hw]⟩
      inv_mem' := fun {P} hP =>
        ⟨inv_mem hP.1, fun w hw => by rw [Pauli.inv_x]; exact hP.2 w hw⟩ }
  let S : StabCode ι := ⟨H, fun h => (StabCode.ofGraph G).neg_one_notMem h.1⟩
  have hle_graph : S ≤ StabCode.ofGraph G := fun _ hP => hP.1
  let f : S.hat →ₗ[F2] B.orthogonal W :=
    { toFun := fun v =>
        ⟨Symp.x v.val, fun w hw => by
          obtain ⟨P, hP, hPv⟩ := StabCode.mem_hat.1 v.property
          change w ⬝ᵥ Symp.x v.val = 0
          rw [← hPv, GenPauli.x_toSymp, dotProduct_comm]
          exact hP.2 w hw⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hEq
    have hx : Symp.x (v₁.val - v₂.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hEq
    have hmem : v₁.val - v₂.val ∈ (StabCode.ofGraph G).hat :=
      StabCode.hat_mono hle_graph (sub_mem v₁.property v₂.property)
    rw [(StabCode.isBasis_graphGen_ofGraph G).isGeneratedBy.hat_eq,
      Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c = 0 := funext fun j => by
      have hj := congrFun (congrArg Symp.x hc) j
      rw [hx] at hj
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        GenPauli.x_toSymp, Pauli.graphGen_x, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
      exact hj
    have hv0 : v₁.val - v₂.val = 0 := by rw [← hc, hc0]; simp
    exact Subtype.ext (sub_eq_zero.1 hv0)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hP_mem : graphProd G x ∈ S := by
      refine ⟨graphProd_mem_ofGraph G x, fun w hw => ?_⟩
      rw [graphProd_x, dotProduct_comm]
      exact hx w hw
    refine ⟨⟨(graphProd G x).toSymp, StabCode.toSymp_mem_hat hP_mem⟩, Subtype.ext ?_⟩
    simp [f]
  have hrank : S.rank = Module.finrank F2 (B.orthogonal W) :=
    (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq
  have hdim_sum := LinearMap.BilinForm.finrank_add_finrank_orthogonal_of_nondegenerate hB W
  rw [Module.finrank_fintype_fun_eq_card] at hdim_sum
  have hnum : S.numLogical = Module.finrank F2 W := by
    have h1 := S.rank_add_numLogical
    omega
  have hcard : C.card = 2 ^ Module.finrank F2 W := by
    have hWcard : Fintype.card W = C.card := by
      rw [← Fintype.card_coe C]
      exact Fintype.card_congr (Equiv.refl _)
    rw [← hWcard, Module.card_eq_pow_finrank (K := F2), ZMod.card]
  have hle_code : cwsCode G C ≤ S.codeSpace := by
    rw [cwsCode, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩ P hP
    have hcomm : Commute P (Pauli.ofZ w) := by
      rw [Pauli.commute_iff, Symp.form_eq_add]
      simp [GenPauli.x_toSymp, GenPauli.z_toSymp, hP.2 w hw]
    calc Pauli.toMatrix P *ᵥ cwsVec G w
        = Pauli.toMatrix (P * Pauli.ofZ w) *ᵥ StabCode.graphState G := by
          rw [cwsVec, Matrix.mulVec_mulVec, ← map_mul]
      _ = Pauli.toMatrix (Pauli.ofZ w * P) *ᵥ StabCode.graphState G := by rw [hcomm.eq]
      _ = Pauli.toMatrix (Pauli.ofZ w) *ᵥ
            (Pauli.toMatrix P *ᵥ StabCode.graphState G) := by
          rw [map_mul, Matrix.mulVec_mulVec]
      _ = cwsVec G w := by rw [StabCode.graphState_mem_codeSpace G P hP.1]; rfl
  have hfinrank : Module.finrank ℂ (cwsCode G C) = Module.finrank ℂ S.codeSpace := by
    rw [finrank_cwsCode, S.finrank_codeSpace, hnum, hcard]
  exact ⟨S, (Submodule.eq_of_le_of_finrank_eq hle_code hfinrank).symm⟩

/-- Additive CWS codes (where `C` is a binary linear subspace) are stabilizer codes. -/
theorem isStabilizerCode_cwsCode (G : SimpleGraph ι) [DecidableRel G.Adj]
    (C : Finset (ι → F2)) (h0 : (0 : ι → F2) ∈ C)
    (hadd : ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ + w₂ ∈ C) :
    QCode.IsStabilizerCode (cwsCode G C) :=
  exists_stabCode_codeSpace_eq_cwsCode G C h0 hadd

end CWS

/-! ### Impossibility of `[[n, n - 2, 2]]` stabilizer codes for odd `n ≥ 3` -/

namespace StabCode

section OddRankBound

variable {ι : Type*} [Fintype ι]

private theorem no_weight_one_in_hat_of_rank_le_two {V : Submodule F2 (Symp ι F2)}
    (hcard : 3 ≤ Fintype.card ι) (hdim : Module.finrank F2 V ≤ 2)
    (hdist : ∀ v ∈ Symp.dual V, Symp.weight v < 2 → v ∈ V)
    {e : Symp ι F2} (he : e ∈ V) (hw : Symp.weight e = 1) : False := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hw
  have he_ne : e ≠ 0 := fun h0 => by simp [h0] at hw
  have he_off : ∀ j : ι, j ≠ i → Symp.x e j = 0 ∧ Symp.z e j = 0 := by
    intro j hj
    have hnot : j ∉ Symp.support e := by rw [hi]; simpa using hj
    exact Symp.notMem_support.1 hnot
  have hdim_span_e : Module.finrank F2 (Submodule.span F2 ({e} : Set (Symp ι F2))) = 1 :=
    finrank_span_singleton he_ne
  have hle_e : Submodule.span F2 ({e} : Set (Symp ι F2)) ≤ V :=
    Submodule.span_singleton_le_iff_mem e V |>.2 he
  have hcard_erase : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj_mem, k, hk_mem, hjk⟩ := Finset.one_lt_card.1 hcard_erase
  have hji : j ≠ i := (Finset.mem_erase.1 hj_mem).1
  have hki : k ≠ i := (Finset.mem_erase.1 hk_mem).1
  have hnot_vanish : ∀ (h : Symp ι F2), V = Submodule.span F2 ({e, h} : Set (Symp ι F2)) →
      ∀ l : ι, l ≠ i → Symp.x h l = 0 → Symp.z h l = 0 → False := by
    intro h hV l hli hxl hzl
    let v : Symp ι F2 := Symp.mk (Pi.single l 1) 0
    have hv_dual : v ∈ Symp.dual V := by
      rw [hV, Symp.mem_dual]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [Symp.form_eq_add]
          simp [v, (he_off l hli).2]
        · rw [Symp.form_eq_add]
          simp [v, hzl]
      | zero => simp
      | add x y _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
      | smul c x _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
    have hv_wt : Symp.weight v < 2 := by
      have hsupp : Symp.support v = {l} := by
        ext m; by_cases hm : m = l <;> simp [v, hm]
      rw [Symp.weight, hsupp, Finset.card_singleton]
      omega
    have hv_mem : v ∈ Submodule.span F2 ({e, h} : Set (Symp ι F2)) := by
      rw [← hV]
      exact hdist v hv_dual hv_wt
    have hall0 : ∀ u ∈ Submodule.span F2 ({e, h} : Set (Symp ι F2)), Symp.x u l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact (he_off l hli).1
        · exact hxl
      | zero => simp
      | add x y _ _ ih1 ih2 => rw [map_add, Pi.add_apply, ih1, ih2, add_zero]
      | smul c x _ ih => rw [map_smul, Pi.smul_apply, ih, smul_zero]
    have hv0 := hall0 v hv_mem
    simp [v] at hv0
  by_cases h1 : Module.finrank F2 V = 1
  · have hVeq : V = Submodule.span F2 ({e, 0} : Set (Symp ι F2)) := by
      have h1' : Submodule.span F2 ({e} : Set (Symp ι F2)) = V :=
        Submodule.eq_of_le_of_finrank_eq hle_e (by omega)
      rw [← h1']
      refine le_antisymm (Submodule.span_mono (by simp)) ?_
      rw [Submodule.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact Submodule.subset_span (Set.mem_singleton e)
      · rw [hx]; exact zero_mem _
    exact hnot_vanish 0 hVeq j hji rfl rfl
  · have h2 : Module.finrank F2 V = 2 := by
      have hge := Submodule.finrank_mono hle_e
      omega
    have hne_sub : Submodule.span F2 ({e} : Set (Symp ι F2)) ≠ V := by
      intro heq
      rw [heq] at hdim_span_e
      omega
    have hlt : Submodule.span F2 ({e} : Set (Symp ι F2)) < V := lt_of_le_of_ne hle_e hne_sub
    obtain ⟨h, hhV, hh_not⟩ := exists_mem_notMem_of_lt hlt
    have hVeq : V = Submodule.span F2 ({e, h} : Set (Symp ι F2)) := by
      have hle_eh : Submodule.span F2 ({e, h} : Set (Symp ι F2)) ≤ V := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl) <;> assumption
      have hlt_eh : Submodule.span F2 ({e} : Set (Symp ι F2)) <
          Submodule.span F2 ({e, h} : Set (Symp ι F2)) :=
        lt_of_le_of_ne (Submodule.span_mono (by simp)) fun heq =>
          hh_not (heq.symm ▸ Submodule.subset_span (by simp))
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt_eh
      have hdim_le := Submodule.finrank_mono hle_eh
      exact (Submodule.eq_of_le_of_finrank_eq hle_eh (by omega)).symm
    by_cases hhj : Symp.x h j = 0 ∧ Symp.z h j = 0
    · exact hnot_vanish h hVeq j hji hhj.1 hhj.2
    · let v : Symp ι F2 := Symp.mk (Pi.single j (Symp.x h j)) (Pi.single j (Symp.z h j))
      have hv_dual : v ∈ Symp.dual V := by
        rw [hVeq, Symp.mem_dual]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          · rw [Symp.form_eq_add]
            simp [v, (he_off j hji).1, (he_off j hji).2]
          · rw [Symp.form_eq_add]
            simp [v, F2.add_self]
        | zero => simp
        | add x y _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
        | smul c x _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
      have hv_wt : Symp.weight v < 2 := by
        have hsub : Symp.support v ⊆ {j} := by
          intro m hm
          rw [Finset.mem_singleton]
          by_contra hmj
          rw [Symp.mem_support] at hm
          simp [v, hmj] at hm
        exact (Finset.card_le_card hsub).trans_lt (by simp)
      have hv_mem : v ∈ Submodule.span F2 ({e, h} : Set (Symp ι F2)) := by
        rw [← hVeq]
        exact hdist v hv_dual hv_wt
      rw [Submodule.mem_span_pair] at hv_mem
      obtain ⟨a, b, hab⟩ := hv_mem
      have hb1 : b = 1 := by
        rcases F2.eq_zero_or_eq_one b with rfl | rfl
        · exfalso
          apply hhj
          have hxj := congrFun (congrArg Symp.x hab) j
          have hzj := congrFun (congrArg Symp.z hab) j
          simp only [map_smul, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul,
            (he_off j hji).1, (he_off j hji).2, mul_zero, v, Symp.x_mk, Symp.z_mk,
            Pi.single_eq_same] at hxj hzj
          exact ⟨hxj.symm, hzj.symm⟩
        · rfl
      rw [hb1, one_smul] at hab
      have hhk_x : Symp.x h k = 0 := by
        have hx := congrFun (congrArg Symp.x hab) k
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (he_off k hki).1, mul_zero, zero_add, v, Symp.x_mk,
          Pi.single_eq_of_ne hjk.symm] at hx
        exact hx
      have hhk_z : Symp.z h k = 0 := by
        have hz := congrFun (congrArg Symp.z hab) k
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (he_off k hki).2, mul_zero, zero_add, v, Symp.z_mk,
          Pi.single_eq_of_ne hjk.symm] at hz
        exact hz
      exact hnot_vanish h hVeq k hki hhk_x hhk_z

private theorem exists_orth_pair_f2 (a₁ b₁ a₂ b₂ : F2) (h : a₁ * b₂ + a₂ * b₁ = 0) :
    ∃ p q : F2,
      (p ≠ 0 ∨ q ≠ 0) ∧ a₁ * q + p * b₁ = 0 ∧ a₂ * q + p * b₂ = 0 := by
  revert a₁ b₁ a₂ b₂ h
  decide

/-- No stabilizer code on an odd number `n ≥ 3` of qubits with distance at least `2` can have
stabilizer rank `≤ 2`. Equivalently, no `[[n, n - 2, 2]]` (or higher-rate) stabilizer code
exists for odd `n ≥ 3`. -/
theorem three_le_rank_of_distGE_two_of_odd
    (hodd : Odd (Fintype.card ι)) (hcard : 3 ≤ Fintype.card ι)
    (S : StabCode ι) (hd : S.DistGE 2) : 3 ≤ S.rank := by
  classical
  by_contra hlt
  have hdim : Module.finrank F2 S.hat ≤ 2 := by
    rw [rank] at hlt
    omega
  have hdist : ∀ v ∈ Symp.dual S.hat, Symp.weight v < 2 → v ∈ S.hat :=
    distGE_iff_symp.1 hd
  have hno1 : ∀ v ∈ S.hat, Symp.weight v ≠ 1 := fun v hv hw =>
    no_weight_one_in_hat_of_rank_le_two hcard hdim hdist hv hw
  have hnonempty : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hcase0 : Module.finrank F2 S.hat ≠ 0 := by
    intro h0
    have hbot : S.hat = ⊥ := Submodule.finrank_eq_zero.1 h0
    obtain ⟨i⟩ := hnonempty
    let v : Symp ι F2 := Symp.mk (Pi.single i 1) 0
    have hv_dual : v ∈ Symp.dual S.hat := by
      rw [hbot, Symp.mem_dual]
      intro u hu
      rw [(Submodule.mem_bot F2).1 hu, map_zero, LinearMap.zero_apply]
    have hv_wt : Symp.weight v = 1 := by
      have hsupp : Symp.support v = {i} := by
        ext j; by_cases hj : j = i <;> simp [v, hj]
      rw [Symp.weight, hsupp, Finset.card_singleton]
    exact hno1 v (hdist v hv_dual (by omega)) hv_wt
  have hcase1 : Module.finrank F2 S.hat ≠ 1 := by
    intro h1
    let b := Module.finBasisOfFinrankEq F2 S.hat h1
    let g : Symp ι F2 := (b 0).val
    have hVeq : S.hat = Submodule.span F2 ({g} : Set (Symp ι F2)) := by
      have h1' : Submodule.span F2 ({g} : Set (Symp ι F2)) ≤ S.hat :=
        Submodule.span_singleton_le_iff_mem g S.hat |>.2 (b 0).property
      have hne : g ≠ 0 := fun h0 => b.ne_zero 0 (Subtype.ext h0)
      exact (Submodule.eq_of_le_of_finrank_eq h1'
        (by rw [finrank_span_singleton hne, h1])).symm
    obtain ⟨i⟩ := hnonempty
    obtain ⟨p, q, hpq, h1', _⟩ := exists_orth_pair_f2 (Symp.x g i) (Symp.z g i) 0 0 (by simp)
    let v : Symp ι F2 := Symp.mk (Pi.single i p) (Pi.single i q)
    have hv_dual : v ∈ Symp.dual S.hat := by
      rw [hVeq, Symp.mem_dual]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl
        rw [Symp.form_eq_add]
        simpa [v] using h1'
      | zero => simp
      | add x y _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
      | smul c x _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
    have hv_wt : Symp.weight v = 1 := by
      have hsupp : Symp.support v = {i} := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [v, hpq]
        · simp [v, hj]
      rw [Symp.weight, hsupp, Finset.card_singleton]
    exact hno1 v (hdist v hv_dual (by omega)) hv_wt
  have h2 : Module.finrank F2 S.hat = 2 := by omega
  let b := Module.finBasisOfFinrankEq F2 S.hat h2
  let g₁ : Symp ι F2 := (b 0).val
  let g₂ : Symp ι F2 := (b 1).val
  have hVeq : S.hat = Submodule.span F2 ({g₁, g₂} : Set (Symp ι F2)) := by
    refine le_antisymm ?_ ?_
    · intro u hu
      have hrep : (b.repr ⟨u, hu⟩ 0) • g₁ + (b.repr ⟨u, hu⟩ 1) • g₂ = u := by
        have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
        rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at h
        exact h
      exact Submodule.mem_span_pair.2 ⟨b.repr ⟨u, hu⟩ 0, b.repr ⟨u, hu⟩ 1, hrep⟩
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact (b 0).property
      · exact (b 1).property
  have hloc : ∀ i : ι, Symp.x g₁ i * Symp.z g₂ i + Symp.x g₂ i * Symp.z g₁ i = 1 := by
    intro i
    by_contra hne1
    have h0 : Symp.x g₁ i * Symp.z g₂ i + Symp.x g₂ i * Symp.z g₁ i = 0 :=
      (F2.eq_zero_or_eq_one _).resolve_right hne1
    obtain ⟨p, q, hpq, h1', h2'⟩ :=
      exists_orth_pair_f2 (Symp.x g₁ i) (Symp.z g₁ i) (Symp.x g₂ i) (Symp.z g₂ i) h0
    let v : Symp ι F2 := Symp.mk (Pi.single i p) (Pi.single i q)
    have hv_dual : v ∈ Symp.dual S.hat := by
      rw [hVeq, Symp.mem_dual]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [Symp.form_eq_add]; simpa [v] using h1'
        · rw [Symp.form_eq_add]; simpa [v] using h2'
      | zero => simp
      | add x y _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, ih1, ih2, add_zero]
      | smul c x _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]
    have hv_wt : Symp.weight v = 1 := by
      have hsupp : Symp.support v = {i} := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [v, hpq]
        · simp [v, hj]
      rw [Symp.weight, hsupp, Finset.card_singleton]
    exact hno1 v (hdist v hv_dual (by omega)) hv_wt
  have hform0 : Symp.form g₁ g₂ = 0 :=
    Symp.isIsotropic_iff.1 S.isIsotropic_hat g₁ (b 0).property g₂ (b 1).property
  rw [Symp.form_eq_add, dotProduct, dotProduct, ← Finset.sum_add_distrib] at hform0
  have hsum : (∑ i : ι, (Symp.x g₁ i * Symp.z g₂ i + Symp.x g₂ i * Symp.z g₁ i)) =
      (Fintype.card ι : F2) := by
    calc ∑ i : ι, (Symp.x g₁ i * Symp.z g₂ i + Symp.x g₂ i * Symp.z g₁ i)
        = ∑ _i : ι, (1 : F2) := Finset.sum_congr rfl fun i _ => hloc i
      _ = (Fintype.card ι : F2) := by simp
  rw [hsum] at hform0
  obtain ⟨m, hm⟩ := hodd
  rw [hm] at hform0
  push_cast at hform0
  have h2zero : (2 : F2) = 0 := by decide
  rw [h2zero, zero_mul, zero_add] at hform0
  exact one_ne_zero hform0

end OddRankBound

end StabCode

/-! ### Part 2: Certified `((5, 6, 2))` Rains–Hardin–Shor–Sloane Nonadditive Code -/

namespace Code562

/-- The 5-cycle graph `C₅` on `Fin 5`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> fin_cases i <;> simp at h⟩

instance : DecidableRel cycle5.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

/-- Every vertex of `C₅` has a neighbor (in fact degree `2`). -/
theorem cycle5_no_isolated (i : Fin 5) : ∃ j : Fin 5, cycle5.Adj i j := by
  revert i
  decide

/-- The 6 classical binary codewords of the `((5, 6, 2))` CWS code on `C₅`:
`00000` together with the five cyclic shifts of `01101`. -/
def word : Fin 6 → (Fin 5 → F2)
  | 0 => ![0, 0, 0, 0, 0]
  | 1 => ![0, 1, 1, 0, 1]
  | 2 => ![1, 0, 1, 1, 0]
  | 3 => ![0, 1, 0, 1, 1]
  | 4 => ![1, 0, 1, 0, 1]
  | 5 => ![1, 1, 0, 1, 0]

theorem word_injective : Function.Injective word := by
  decide

/-- The 6-element nonlinear classical binary code `C ⊂ F2⁵` for the `((5, 6, 2))` CWS code. -/
def codewords : Finset (Fin 5 → F2) :=
  Finset.univ.image word

/-- `codewords` has exact cardinality `6`. -/
theorem card_codewords : codewords.card = 6 := by
  rw [codewords, Finset.card_image_of_injective _ word_injective, Finset.card_fin]

/-- The `((5, 6, 2))` Rains–Hardin–Shor–Sloane nonadditive quantum code in CWS form on `C₅`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_5_6_2> -/
noncomputable def code : QCode (Fin 5 → F2) :=
  CWS.cwsCode cycle5 codewords

/-- The `((5, 6, 2))` code has Hilbert-space dimension `6`. -/
theorem finrank_code : Module.finrank ℂ code = 6 := by
  rw [code, CWS.finrank_cwsCode, card_codewords]

private theorem word_pair_not_singleError :
    ∀ a b : Fin 6, a ≠ b →
      ¬ ∃ i : Fin 5,
        word a + word b = Pi.single i 1 ∨
        word a + word b = CWS.neighborVec cycle5 i ∨
        word a + word b = Pi.single i 1 + CWS.neighborVec cycle5 i := by
  decide

/-- The `((5, 6, 2))` code has quantum distance at least `2`: it detects every single-qubit
error. -/
theorem distGE_two : QCode.DistGE (X := fun _ : Fin 5 => F2) code 2 := by
  rw [code, CWS.cwsCode_distGE_two_iff_of_no_isolated cycle5 cycle5_no_isolated codewords]
  intro w₁ hw₁ w₂ hw₂ hne
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hw₁
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hw₂
  exact word_pair_not_singleError a b fun hab => hne (congrArg word hab)

/-- The `((5, 6, 2))` code has parameters `((5, 6, 2))`. -/
theorem hasParams : QCode.HasParams (X := fun _ : Fin 5 => F2) code 6 2 :=
  ⟨finrank_code, distGE_two⟩

/-- The `((5, 6, 2))` code has exact quantum distance `2`: `Z₀ Z₁` is an undetectable weight-2
Pauli operator (since `word 1 + word 4 = 11000 = clErr cycle5 (Z₀ Z₁)`). -/
theorem distance_eq_two : QCode.distance (X := fun _ : Fin 5 => F2) code = 2 := by
  refine le_antisymm ?_ (QCode.le_distance_iff.2 distGE_two)
  let E : Pauli (Fin 5) := Pauli.Z 0 * Pauli.Z 1
  have hE_not_det : Pauli.toMatrix E ∉ QCode.detectable code := by
    rw [code, CWS.toMatrix_mem_detectable_cwsCode_iff]
    intro h
    have hdiff : word 1 + word 4 = CWS.clErr cycle5 E := by
      funext i
      fin_cases i <;> decide
    have hw1 : word 1 ∈ codewords := Finset.mem_image_of_mem word (Finset.mem_univ 1)
    have hw4 : word 4 ∈ codewords := Finset.mem_image_of_mem word (Finset.mem_univ 4)
    have hne : word 1 ≠ word 4 := fun heq => by
      have := word_injective heq
      contradiction
    exact h.1 (word 1) hw1 (word 4) hw4 hne hdiff
  have hE_wt : E.weight = 2 := by
    have hsupp : E.support = {0, 1} := by
      ext i
      fin_cases i <;> decide
    rw [GenPauli.weight_eq_card_support, hsupp]
    decide
  have hle := iInf_le
    (fun M : {M : Matrix (Fin 5 → F2) (Fin 5 → F2) ℂ // M ∉ QCode.detectable code} =>
      (M.val.opWeight : ℕ∞))
    ⟨Pauli.toMatrix E, hE_not_det⟩
  simpa [QCode.distance, Pauli.opWeight_toMatrix, hE_wt] using hle

/-- The `((5, 6, 2))` code is genuinely nonadditive: its dimension `6` is not a power of `2`,
so it is not the code space of any stabilizer code. -/
theorem not_isStabilizerCode : ¬ QCode.IsStabilizerCode code := by
  rintro ⟨S, hS⟩
  have hdim : 2 ^ S.numLogical = 6 := by
    rw [← S.finrank_codeSpace, hS, finrank_code]
  have hle : S.numLogical ≤ 5 := by
    have := S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  interval_cases S.numLogical <;> norm_num at hdim

/-- Every 5-qubit stabilizer code of distance at least `2` has Hilbert-space dimension at most
`4` (since `[[5, 3, 2]]` is impossible by `StabCode.three_le_rank_of_distGE_two_of_odd`). -/
theorem stabCode_finrank_le_four (S : StabCode (Fin 5)) (hd : S.DistGE 2) :
    Module.finrank ℂ S.codeSpace ≤ 4 := by
  have hrank : 3 ≤ S.rank :=
    StabCode.three_le_rank_of_distGE_two_of_odd (by decide) (by simp) S hd
  have hnum : S.numLogical ≤ 2 := by
    have hsum := S.rank_add_numLogical
    rw [Fintype.card_fin] at hsum
    omega
  rw [S.finrank_codeSpace]
  calc 2 ^ S.numLogical ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hnum
    _ = 4 := by norm_num

/-- No 5-qubit stabilizer code of distance at least `2` can achieve dimension `≥ 6`. -/
theorem not_stabilizer_dim (S : StabCode (Fin 5)) (hd : S.DistGE 2) :
    ¬ 6 ≤ Module.finrank ℂ S.codeSpace := by
  have hle := stabCode_finrank_le_four S hd
  omega

/-- **Separation of Nonadditive and Stabilizer Codes**: the `((5, 6, 2))`
Rains–Hardin–Shor–Sloane CWS code has strictly larger dimension than every 5-qubit stabilizer
code of distance at least `2` (`4 < 6`). -/
theorem strictly_beats_all_stabilizer_codes (S : StabCode (Fin 5)) (hd : S.DistGE 2) :
    Module.finrank ℂ S.codeSpace < Module.finrank ℂ code := by
  rw [finrank_code]
  exact lt_of_le_of_lt (stabCode_finrank_le_four S hd) (by decide)

end Code562
