/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.FT.Transversal
import FTQCLean.Stabilizer.HGP
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Algorithmic Fault Tolerance (AFT): transversal CSS fault propagation, spacetime thresholds,
surface-code instantiation, and heralded-erasure extension

This file formalizes the core mathematical architecture of **Algorithmic Fault Tolerance (AFT)**
(Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing*, `arXiv:2406.17653v2`,
SI Definition 5, Lemmas 8–9, Theorem 10, and Theorem 11), together with a concrete certified
instantiation on the unrotated surface code family (`surfaceCode m` from `HGP.lean`) and the
heralded-erasure AFT extension.

The file is organized into four parts:

1. **Multi-block transversal CSS layers and light-cone bounds (`TransversalCSSLayer`)**:
   a parallel transversal CSS layer across `B` identical code blocks (`Fin B × ι`) applies `I`,
   transversal `H`, or disjoint pairwise transversal `CNOT`s across blocks. We construct its
   exact Pauli-group automorphism `TransversalCSSLayer.toPauliAut : PauliAut (Fin B × ι)`, prove
   stabilizer preservation for arbitrary multi-block CSS codes (and self-dual CSS codes with `H`),
   prove **zero intra-block error spreading** (`spatialSupport (L.toPauliAut P) = spatialSupport P`
   for every layer and every composition of layers), and prove the **spacetime light-cone /
   fanout bound** across `r_trans` consecutive transversal layers: any single-block fault at
   coordinate `i` spreads to at most `2 ^ r_trans` blocks (always at the same coordinate `i`),
   with `fanout ≤ 2` for a single transversal CNOT layer (`r_trans = 1`).
2. **AFT spacetime decoding model and Zhou et al. SI Theorem 10 (`AFTModel`)**:
   packaging a spacetime `DistProblem` with explicit named hypotheses (code distance `d > 0`,
   fault-spreading factor `t > 0` with `d ≤ t * |f|` for logical faults, adjacency degree bound
   `Δ ≥ 1`, and spacetime volume bound `V`), we derive the effective spacetime distance
   `d_eff = ⌈d / t⌉`, the half-faulty logical-cluster witness for any cluster-halving (in
   particular minimum-weight) decoder, the sharp Peierls threshold bound below
   `p₀ = (2 * e * Δ) ^ (-2)`, the **exact printed Zhou et al. SI Theorem 10 formula**
   `M * B * T * (4 * n - k) / (4 * e * c * r) * (p / p₀) ^ (d / (2 * t))` for
   `p < (121 / 144) * p₀` with `p₀ = (96 * e * c * r) ^ (-2)` and `Δ ≤ 48 * c * r` (where
   `12 / (48 * e * c * r) = 1 / (4 * e * c * r)` identically!), SI Theorem 11's `p₀ = (1536 * e)⁻²`
   specialization, and asymptotic exponential suppression `AFT.tendsto_zero`.
3. **Concrete certified instantiation on the unrotated surface code (`surfaceCode m`)**:
   using `surfaceCode m` from `HGP.lean` and `cssRepeatMeasCircuit` from `Dem.lean`, we construct
   both the repeated-measurement LDPC degree bound (`≤ 52`, independent of `m` and `T`) and the
   boundary-closed `T`-round phenomenological memory DEM `surfaceCodeAFTDem m T`, prove
   determinism of every detector, prove exact fault distance `faultMinWt = m + 1`, prove exact
   spacetime volume `≤ (T + 1) * (4 * n - 1)`, and construct non-vacuous `AFTModel` witnesses
   instantiating the sharp threshold, Zhou et al. SI Theorem 10/11, and asymptotic decay to `0`.
4. **Heralded-erasure AFT extension**:
   combining `AFTModel` with `ErasureDecoder.IsClusterHalving` / `IsMinWeight` (`Peierls.lean`),
   we prove joint erasure–Pauli AFT suppression below `e * Δ * (pE + 2 * √pP) < 1`, the pure
   heralded-erasure threshold `pE < (e * Δ)⁻¹` (strictly larger than the pure Pauli threshold
   `(2 * e * Δ)⁻²`), a Zhou-style `(11 / 12)` bound, asymptotic decay `AFT.tendsto_zero_erasure`,
   and the concrete surface-code heralded-erasure instantiation.

Sources:
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Definition 5, Lemmas 8–9, Theorem 10, Theorem 11;
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Theorem 3;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Chapter 10 and Section 12.1.

## Main definitions

* `AFT.BlockGate`, `AFT.TransversalCSSLayer`, `AFT.TransversalCSSLayer.toPauliAut`,
  `AFT.toPauliAutList`: multi-block parallel transversal CSS layers and their Pauli automorphisms.
* `AFT.spatialSupport`, `AFT.blockSupport`, `AFT.blockSupportAt`: spatial and blockwise supports
  of multi-block Pauli operators.
* `CSSCode.multiBlock`: `B` independent copies of a CSS code on `Fin B × ι`.
* `AFT.AFTModel`, `AFT.AFTModel.effDist`, `AFT.AFTModel.threshold`, `AFT.zhouThreshold`:
  packaged AFT spacetime decoding model and threshold parameters.
* `AFT.surfaceCodeHX`, `AFT.surfaceCodeHZ`, `AFT.surfaceCodeXLog`, `AFT.surfaceCodeZLog`,
  `AFT.surfaceCodeMemoryCircuit`, `AFT.surfaceCodeMemoryDetectors`,
  `AFT.surfaceCodePhenomFaultModel`, `AFT.surfaceCodeAFTDem`, `AFT.surfaceCodeAFTModel`:
  concrete `T`-round phenomenological DEM and certified `AFTModel` on `surfaceCode m`.

## Main statements

* `AFT.TransversalCSSLayer.spatialSupport_toPauliAut`, `AFT.spatialSupport_toPauliAutList`:
  zero intra-block error spreading under transversal CSS layers.
* `AFT.weight_toPauliAutList_le`, `AFT.card_blockSupport_toPauliAutList_le`,
  `AFT.weight_toPauliAut_single_le_two`: spacetime light-cone and fanout bounds (`≤ 2 ^ r_trans`,
  `≤ 2` for a single transversal CNOT layer).
* `AFT.TransversalCSSLayer.mapAut_multiBlock_of_noHadamard`,
  `AFT.TransversalCSSLayer.mapAut_multiBlock_of_isSelfDual`: multi-block CSS stabilizer
  preservation.
* `AFT.AFTModel.exists_halfFaulty_cluster_of_fail`, `AFT.AFTModel.prob_logicalFail_le`:
  general sharp AFT decoding threshold theorem.
* `AFT.zhou_si_theorem_10`, `AFT.zhou_si_theorem_10_nat`, `AFT.zhou_si_theorem_11`:
  exact printed Zhou et al. SI Theorem 10 and Theorem 11 bounds.
* `AFT.tendsto_zero`, `AFT.tendsto_zero_of_poly_in_dist`: asymptotic exponential suppression.
* `AFT.degree_surfaceCodeAFTDem_le`, `AFT.faultMinWt_surfaceCodeAFTDem`,
  `AFT.surfaceCode_aft_threshold`, `AFT.surfaceCode_zhou_theorem_10`,
  `AFT.surfaceCode_aft_tendsto_zero`: certified surface-code AFT theorems.
* `AFT.AFTModel.prob_logicalFail_erasure_le`, `AFT.AFTModel.prob_logicalFail_pureErasure_le`,
  `AFT.tendsto_zero_erasure`, `AFT.surfaceCode_aft_erasure_threshold`,
  `AFT.surfaceCode_aft_erasure_tendsto_zero`: heralded-erasure AFT theorems.
-/

open Finset Matrix

/-! ### Part 1: Multi-block transversal CSS layers and spacetime light-cone bounds -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- `B` independent copies of a CSS code `C` on the multi-block register `Fin B × ι`. -/
def multiBlock (C : CSSCode ι) (B : ℕ) : CSSCode (Fin B × ι) where
  C_X :=
    { carrier := {x | ∀ b : Fin B, (fun i => x (b, i)) ∈ C.C_X}
      add_mem' := fun hx hy b => C.C_X.add_mem (hx b) (hy b)
      zero_mem' := fun _ => C.C_X.zero_mem
      smul_mem' := fun c _ hx b => C.C_X.smul_mem c (hx b) }
  C_Z :=
    { carrier := {z | ∀ b : Fin B, (fun i => z (b, i)) ∈ C.C_Z}
      add_mem' := fun hz hw b => C.C_Z.add_mem (hz b) (hw b)
      zero_mem' := fun _ => C.C_Z.zero_mem
      smul_mem' := fun c _ hz b => C.C_Z.smul_mem c (hz b) }
  orth := by
    intro x hx
    rw [LinearCode.mem_dual]
    intro z hz
    rw [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b _ => C.dotProduct_eq_zero' (hx b) (hz b)

@[simp] theorem mem_multiBlock_C_X {C : CSSCode ι} {B : ℕ} {x : Fin B × ι → F2} :
    x ∈ (C.multiBlock B).C_X ↔ ∀ b : Fin B, (fun i => x (b, i)) ∈ C.C_X :=
  Iff.rfl

@[simp] theorem mem_multiBlock_C_Z {C : CSSCode ι} {B : ℕ} {z : Fin B × ι → F2} :
    z ∈ (C.multiBlock B).C_Z ↔ ∀ b : Fin B, (fun i => z (b, i)) ∈ C.C_Z :=
  Iff.rfl

end CSSCode

namespace AFT

section TransversalLayers

/-- The gate role assigned to a single code block in a parallel transversal CSS layer across `B`
identical code blocks. -/
inductive BlockGate (B : ℕ) where
  /-- Identity gate on this block. -/
  | id : BlockGate B
  /-- Transversal Hadamard `H^⊗n` on this block. -/
  | hadamard : BlockGate B
  /-- Control block of a transversal `CNOT` targeting block `target`. -/
  | cnotCtrl (target : Fin B) : BlockGate B
  /-- Target block of a transversal `CNOT` controlled by block `ctrl`. -/
  | cnotTgt (ctrl : Fin B) : BlockGate B
  deriving DecidableEq

/-- A parallel transversal CSS layer across `B` identical code blocks (`Fin B × ι`): every block
independently undergoes `I`, transversal `H`, or participates in a unique disjoint pairwise
transversal `CNOT` coupling `(c, i)` to `(t, i)` at identical intra-block coordinates `i`. -/
structure TransversalCSSLayer (B : ℕ) where
  /-- The parallel gate role assigned to each block `b : Fin B`. -/
  gate : Fin B → BlockGate B
  /-- Every control block `c` with `gate c = cnotCtrl t` satisfies `c ≠ t` and
  `gate t = cnotTgt c`. -/
  ctrl_pair : ∀ c t, gate c = .cnotCtrl t → c ≠ t ∧ gate t = .cnotTgt c
  /-- Every target block `t` with `gate t = cnotTgt c` satisfies `c ≠ t` and
  `gate c = cnotCtrl t`. -/
  tgt_pair : ∀ t c, gate t = .cnotTgt c → c ≠ t ∧ gate c = .cnotCtrl t

namespace TransversalCSSLayer

/-- The identity transversal CSS layer on `B` blocks. -/
def id (B : ℕ) : TransversalCSSLayer B where
  gate := fun _ => .id
  ctrl_pair := fun _ _ h => by cases h
  tgt_pair := fun _ _ h => by cases h

/-- A parallel layer applying transversal Hadamard on the blocks in `S : Finset (Fin B)` and
identity on all other blocks. -/
def hadamardOn {B : ℕ} (S : Finset (Fin B)) : TransversalCSSLayer B where
  gate := fun b => if b ∈ S then .hadamard else .id
  ctrl_pair := fun c _ h => by
    by_cases hc : c ∈ S <;> simp [hc] at h
  tgt_pair := fun t _ h => by
    by_cases ht : t ∈ S <;> simp [ht] at h

/-- A 1-round transversal `CNOT` layer coupling a single control block `c` to a distinct target
block `t`, with identity on all other blocks. -/
def singleCNOT {B : ℕ} (c t : Fin B) (hct : c ≠ t) : TransversalCSSLayer B where
  gate := fun b => if b = c then .cnotCtrl t else if b = t then .cnotTgt c else .id
  ctrl_pair := fun c' t' h => by
    by_cases h1 : c' = c
    · subst h1
      simp only [↓reduceIte, BlockGate.cnotCtrl.injEq] at h
      subst h
      exact ⟨hct, by simp [hct.symm]⟩
    · by_cases h2 : c' = t
      · subst h2
        simp [hct.symm] at h
      · simp [h1, h2] at h
  tgt_pair := fun t' c' h => by
    by_cases h1 : t' = c
    · simp [h1] at h
    · by_cases h2 : t' = t
      · subst h2
        simp only [h1, ↓reduceIte, BlockGate.cnotTgt.injEq] at h
        subst h
        exact ⟨hct, by simp⟩
      · simp [h1, h2] at h

/-- The partner block of `b` in `L`: for a `CNOT` pair `(c, t)`, `partner c = t` and
`partner t = c`; for `id` or `hadamard`, `partner b = b`. -/
def partner {B : ℕ} (L : TransversalCSSLayer B) (b : Fin B) : Fin B :=
  match L.gate b with
  | .cnotCtrl t => t
  | .cnotTgt c => c
  | _ => b

/-- `L.partner` is an involution on `Fin B`. -/
@[simp] theorem partner_partner {B : ℕ} (L : TransversalCSSLayer B) (b : Fin B) :
    L.partner (L.partner b) = b := by
  unfold partner
  cases h : L.gate b with
  | id => simp [h]
  | hadamard => simp [h]
  | cnotCtrl t =>
    have ht := (L.ctrl_pair b t h).2
    simp [ht]
  | cnotTgt c =>
    have hc := (L.tgt_pair b c h).2
    simp [hc]

/-- `L.partner` as a self-inverse permutation of `Fin B`. -/
def partnerEquiv {B : ℕ} (L : TransversalCSSLayer B) : Fin B ≃ Fin B where
  toFun := L.partner
  invFun := L.partner
  left_inv := L.partner_partner
  right_inv := L.partner_partner

/-- The explicit action of a transversal CSS layer `L` on a multi-block Pauli operator `P` in
normal form `i^k X^x Z^z`. -/
def applyFun {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B)
    (P : Pauli (Fin B × ι)) : Pauli (Fin B × ι) where
  x p :=
    match L.gate p.1 with
    | .id => P.x (p.1, p.2)
    | .hadamard => P.z (p.1, p.2)
    | .cnotCtrl _ => P.x (p.1, p.2)
    | .cnotTgt c => P.x (p.1, p.2) + P.x (c, p.2)
  z p :=
    match L.gate p.1 with
    | .id => P.z (p.1, p.2)
    | .hadamard => P.x (p.1, p.2)
    | .cnotCtrl t => P.z (p.1, p.2) + P.z (t, p.2)
    | .cnotTgt _ => P.z (p.1, p.2)
  phase :=
    P.phase +
      ∑ b : Fin B,
        if L.gate b = .hadamard then F2.toPhase (∑ i : ι, P.x (b, i) * P.z (b, i)) else 0

theorem applyFun_invol {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B)
    (P : Pauli (Fin B × ι)) : L.applyFun (L.applyFun P) = P := by
  ext ⟨b, i⟩
  · simp only [applyFun]
    cases h : L.gate b with
    | id => rfl
    | hadamard => rfl
    | cnotCtrl t => rfl
    | cnotTgt c =>
      have hc := (L.tgt_pair b c h).2
      simp [hc, add_assoc, CharTwo.add_self_eq_zero]
  · simp only [applyFun]
    cases h : L.gate b with
    | id => rfl
    | hadamard => rfl
    | cnotCtrl t =>
      have ht := (L.ctrl_pair b t h).2
      simp [ht, add_assoc, CharTwo.add_self_eq_zero]
    | cnotTgt c => rfl
  · simp only [applyFun, add_assoc]
    have hsum :
        (∑ b : Fin B,
            if L.gate b = .hadamard then
              F2.toPhase (∑ i : ι, P.x (b, i) * P.z (b, i))
            else 0) +
          (∑ b : Fin B,
            if L.gate b = .hadamard then
              F2.toPhase (∑ i : ι,
                (match L.gate b with
                  | .id => P.x (b, i)
                  | .hadamard => P.z (b, i)
                  | .cnotCtrl _ => P.x (b, i)
                  | .cnotTgt c => P.x (b, i) + P.x (c, i)) *
                (match L.gate b with
                  | .id => P.z (b, i)
                  | .hadamard => P.x (b, i)
                  | .cnotCtrl t => P.z (b, i) + P.z (t, i)
                  | .cnotTgt _ => P.z (b, i)))
            else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb
      · simp only [hb, mul_comm (P.z (b, _)) (P.x (b, _))]
        generalize ∑ i : ι, P.x (b, i) * P.z (b, i) = a
        revert a
        decide
      · simp
    rw [hsum, add_zero]

theorem applyFun_scalar {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B)
    (k : ZMod 4) : L.applyFun (Pauli.scalar k : Pauli (Fin B × ι)) = Pauli.scalar k := by
  ext ⟨b, i⟩
  · cases h : L.gate b <;> simp [applyFun, h]
  · cases h : L.gate b <;> simp [applyFun, h]
  · simp [applyFun]

private lemma cross_cnot_sum_eq_zero {B : ℕ} {ι : Type*} (L : TransversalCSSLayer B)
    (P Q : Pauli (Fin B × ι)) (i : ι) :
    ∑ b : Fin B,
      (match L.gate b with
        | .cnotCtrl t => P.z (t, i) * Q.x (b, i)
        | .cnotTgt c => P.z (b, i) * Q.x (c, i)
        | _ => (0 : F2)) = 0 := by
  let f : Fin B → F2 := fun b =>
    match L.gate b with
    | .cnotCtrl t => P.z (t, i) * Q.x (b, i)
    | .cnotTgt c => P.z (b, i) * Q.x (c, i)
    | _ => 0
  let fCtrl : Fin B → F2 := fun b =>
    match L.gate b with
    | .cnotCtrl t => P.z (t, i) * Q.x (b, i)
    | _ => 0
  let fTgt : Fin B → F2 := fun b =>
    match L.gate b with
    | .cnotTgt c => P.z (b, i) * Q.x (c, i)
    | _ => 0
  have hsplit : ∀ b : Fin B, f b = fCtrl b + fTgt b := fun b => by
    cases h : L.gate b <;> simp [f, fCtrl, fTgt, h]
  have hmatch : ∀ b : Fin B, fTgt (L.partner b) = fCtrl b := fun b => by
    unfold fTgt fCtrl partner
    cases h : L.gate b with
    | id => simp [h]
    | hadamard => simp [h]
    | cnotCtrl t =>
      have ht := (L.ctrl_pair b t h).2
      simp [ht]
    | cnotTgt c =>
      have hc := (L.tgt_pair b c h).2
      simp [hc]
  have hsum_eq : ∑ b : Fin B, fTgt b = ∑ b : Fin B, fCtrl b := by
    calc ∑ b : Fin B, fTgt b
        = ∑ b : Fin B, fTgt (L.partnerEquiv b) :=
          (Fintype.sum_equiv L.partnerEquiv _ _ fun _ => rfl).symm
      _ = ∑ b : Fin B, fCtrl b := Finset.sum_congr rfl fun b _ => hmatch b
  change ∑ b : Fin B, f b = 0
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hsum_eq, F2.add_self]

theorem applyFun_mul {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B)
    (P Q : Pauli (Fin B × ι)) :
    L.applyFun (P * Q) = L.applyFun P * L.applyFun Q := by
  ext ⟨b, i⟩
  · cases h : L.gate b with
    | id | hadamard | cnotCtrl _ => simp [applyFun, h]
    | cnotTgt c => simp only [applyFun, GenPauli.mul_x, Pi.add_apply, h]; ring
  · cases h : L.gate b with
    | id | hadamard | cnotTgt _ => simp [applyFun, h]
    | cnotCtrl t => simp only [applyFun, GenPauli.mul_z, Pi.add_apply, h]; ring
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        (∑ b : Fin B,
          if L.gate b = .hadamard then
            F2.toPhase (∑ i : ι, (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i)))
          else 0) =
      (P.phase + ∑ b : Fin B,
          if L.gate b = .hadamard then F2.toPhase (∑ i : ι, P.x (b, i) * P.z (b, i)) else 0) +
        (Q.phase + ∑ b : Fin B,
          if L.gate b = .hadamard then F2.toPhase (∑ i : ι, Q.x (b, i) * Q.z (b, i)) else 0) +
        F2.toPhase ((L.applyFun P).z ⬝ᵥ (L.applyFun Q).x)
    have hphase_eq :
        F2.toPhase (P.z ⬝ᵥ Q.x) +
            (∑ b : Fin B,
              if L.gate b = .hadamard then
                F2.toPhase (∑ i : ι, (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i)))
              else 0) =
          (∑ b : Fin B,
              if L.gate b = .hadamard then F2.toPhase (∑ i : ι, P.x (b, i) * P.z (b, i)) else 0) +
            (∑ b : Fin B,
              if L.gate b = .hadamard then F2.toPhase (∑ i : ι, Q.x (b, i) * Q.z (b, i)) else 0) +
            F2.toPhase ((L.applyFun P).z ⬝ᵥ (L.applyFun Q).x) := by
      have hite : ∀ (g : Fin B → F2),
          (∑ b : Fin B, if L.gate b = .hadamard then F2.toPhase (g b) else 0) =
            F2.toPhase (∑ b : Fin B, if L.gate b = .hadamard then g b else 0) := by
        intro g
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      rw [hite, hite, hite, ← map_add, ← map_add, ← map_add]
      congr 1
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hite_sum : ∀ (f : Fin B → ι → F2),
          (∑ b : Fin B, if L.gate b = .hadamard then ∑ i : ι, f b i else 0) =
            ∑ b : Fin B, ∑ i : ι, if L.gate b = .hadamard then f b i else 0 := by
        intro f
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      simp only [Finset.sum_add_distrib, hite_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hsite : ∀ i : ι,
          ∑ b : Fin B,
              (P.z (b, i) * Q.x (b, i) +
                if L.gate b = .hadamard then
                  (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i))
                else 0) =
            ∑ b : Fin B,
              ((if L.gate b = .hadamard then P.x (b, i) * P.z (b, i) else 0) +
                (if L.gate b = .hadamard then Q.x (b, i) * Q.z (b, i) else 0) +
                (L.applyFun P).z (b, i) * (L.applyFun Q).x (b, i)) := by
        intro i
        have hdiff : ∀ b : Fin B,
            ((if L.gate b = .hadamard then P.x (b, i) * P.z (b, i) else 0) +
              (if L.gate b = .hadamard then Q.x (b, i) * Q.z (b, i) else 0) +
              (L.applyFun P).z (b, i) * (L.applyFun Q).x (b, i)) =
            (P.z (b, i) * Q.x (b, i) +
              if L.gate b = .hadamard then
                (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i))
              else 0) +
            (match L.gate b with
              | .cnotCtrl t => P.z (t, i) * Q.x (b, i)
              | .cnotTgt c => P.z (b, i) * Q.x (c, i)
              | _ => (0 : F2)) := by
          intro b
          cases h : L.gate b with
          | id => simp [applyFun, h]
          | hadamard =>
            simp only [applyFun, h, ↓reduceIte]
            generalize P.x (b, i) = px
            generalize P.z (b, i) = pz
            generalize Q.x (b, i) = qx
            generalize Q.z (b, i) = qz
            revert px pz qx qz
            decide
          | cnotCtrl t =>
            simp only [applyFun, h, reduceCtorEq, ↓reduceIte, zero_add, add_zero]
            ring
          | cnotTgt c =>
            simp only [applyFun, h, reduceCtorEq, ↓reduceIte, zero_add, add_zero]
            ring
        simp_rw [hdiff]
        conv_rhs => rw [Finset.sum_add_distrib, cross_cnot_sum_eq_zero L P Q i, add_zero]
      calc ∑ b : Fin B,
              ((∑ i : ι, P.z (b, i) * Q.x (b, i)) +
                ∑ i : ι,
                  if L.gate b = .hadamard then
                    (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i))
                  else 0)
          = ∑ b : Fin B, ∑ i : ι,
              (P.z (b, i) * Q.x (b, i) +
                if L.gate b = .hadamard then
                  (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i))
                else 0) :=
            Finset.sum_congr rfl fun b _ => (Finset.sum_add_distrib).symm
        _ = ∑ i : ι, ∑ b : Fin B,
              (P.z (b, i) * Q.x (b, i) +
                if L.gate b = .hadamard then
                  (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i))
                else 0) := Finset.sum_comm
        _ = ∑ i : ι, ∑ b : Fin B,
              ((if L.gate b = .hadamard then P.x (b, i) * P.z (b, i) else 0) +
                (if L.gate b = .hadamard then Q.x (b, i) * Q.z (b, i) else 0) +
                (L.applyFun P).z (b, i) * (L.applyFun Q).x (b, i)) :=
            Finset.sum_congr rfl fun i _ => hsite i
        _ = ∑ b : Fin B, ∑ i : ι,
              ((if L.gate b = .hadamard then P.x (b, i) * P.z (b, i) else 0) +
                (if L.gate b = .hadamard then Q.x (b, i) * Q.z (b, i) else 0) +
                (L.applyFun P).z (b, i) * (L.applyFun Q).x (b, i)) := Finset.sum_comm
        _ = ∑ b : Fin B,
              ((∑ i : ι, if L.gate b = .hadamard then P.x (b, i) * P.z (b, i) else 0) +
                (∑ i : ι, if L.gate b = .hadamard then Q.x (b, i) * Q.z (b, i) else 0) +
                ∑ i : ι, (L.applyFun P).z (b, i) * (L.applyFun Q).x (b, i)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    calc P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
            (∑ b : Fin B,
              if L.gate b = .hadamard then
                F2.toPhase (∑ i : ι, (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i)))
              else 0)
        = P.phase + Q.phase +
            (F2.toPhase (P.z ⬝ᵥ Q.x) +
              ∑ b : Fin B,
                if L.gate b = .hadamard then
                  F2.toPhase (∑ i : ι, (P.x (b, i) + Q.x (b, i)) * (P.z (b, i) + Q.z (b, i)))
                else 0) := by abel
      _ = P.phase + Q.phase +
            ((∑ b : Fin B,
                if L.gate b = .hadamard then
                  F2.toPhase (∑ i : ι, P.x (b, i) * P.z (b, i))
                else 0) +
              (∑ b : Fin B,
                if L.gate b = .hadamard then
                  F2.toPhase (∑ i : ι, Q.x (b, i) * Q.z (b, i))
                else 0) +
              F2.toPhase ((L.applyFun P).z ⬝ᵥ (L.applyFun Q).x)) := by rw [hphase_eq]
      _ = _ := by abel

/-- The phase-fixing Pauli-group automorphism `PauliAut (Fin B × ι)` induced by a parallel
transversal CSS layer `L`. -/
def toPauliAut {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B) :
    PauliAut (Fin B × ι) :=
  PauliAut.mk
    { toFun := L.applyFun
      invFun := L.applyFun
      left_inv := L.applyFun_invol
      right_inv := L.applyFun_invol
      map_mul' := L.applyFun_mul }
    L.applyFun_scalar

@[simp] theorem toPauliAut_apply {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B)
    (P : Pauli (Fin B × ι)) : L.toPauliAut P = L.applyFun P :=
  rfl

/-- Every parallel transversal CSS layer is an involution on the multi-block Pauli group. -/
theorem toPauliAut_mul_self {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B) :
    (L.toPauliAut : PauliAut (Fin B × ι)) * L.toPauliAut = 1 :=
  PauliAut.ext L.applyFun_invol

@[simp] theorem inv_toPauliAut {B : ℕ} {ι : Type*} [Fintype ι] (L : TransversalCSSLayer B) :
    (L.toPauliAut : PauliAut (Fin B × ι))⁻¹ = L.toPauliAut :=
  inv_eq_of_mul_eq_one_right L.toPauliAut_mul_self

/-- **Multi-block CSS stabilizer preservation (`I` + transversal `CNOT`)**: any transversal CSS
layer without Hadamards preserves the stabilizer `C.multiBlock B` of EVERY CSS code `C`. -/
theorem mapAut_multiBlock_of_noHadamard {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) (hnoH : ∀ b : Fin B, L.gate b ≠ .hadamard) (C : CSSCode ι) :
    (C.multiBlock B).toStabCode.mapAut L.toPauliAut = (C.multiBlock B).toStabCode := by
  have hdir : ∀ P : Pauli (Fin B × ι), P ∈ (C.multiBlock B).toStabCode →
      L.toPauliAut P ∈ (C.multiBlock B).toStabCode := by
    intro P hP
    rw [CSSCode.mem_toStabCode, CSSCode.mem_multiBlock_C_X, CSSCode.mem_multiBlock_C_Z] at hP ⊢
    refine ⟨fun b => ?_, fun b => ?_, ?_⟩
    · simp only [toPauliAut_apply, applyFun]
      cases hg : L.gate b with
      | id => exact hP.1 b
      | hadamard => exact (hnoH b hg).elim
      | cnotCtrl t => exact hP.1 b
      | cnotTgt c => exact C.C_X.add_mem (hP.1 b) (hP.1 c)
    · simp only [toPauliAut_apply, applyFun]
      cases hg : L.gate b with
      | id => exact hP.2.1 b
      | hadamard => exact (hnoH b hg).elim
      | cnotCtrl t => exact C.C_Z.add_mem (hP.2.1 b) (hP.2.1 t)
      | cnotTgt c => exact hP.2.1 b
    · simp only [toPauliAut_apply, applyFun, hP.2.2, zero_add]
      exact Finset.sum_eq_zero fun b _ => by simp [hnoH b]
  ext P
  rw [StabCode.mem_mapAut, inv_toPauliAut]
  exact ⟨fun h => by simpa [applyFun_invol] using hdir _ h, hdir P⟩

/-- **Multi-block self-dual CSS stabilizer preservation (`I`, transversal `H`, and transversal
`CNOT`)**: every transversal CSS layer preserves the stabilizer `C.multiBlock B` of any self-dual
CSS code `C`. -/
theorem mapAut_multiBlock_of_isSelfDual {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) {C : CSSCode ι} (hSD : C.IsSelfDual) :
    (C.multiBlock B).toStabCode.mapAut L.toPauliAut = (C.multiBlock B).toStabCode := by
  have hdir : ∀ P : Pauli (Fin B × ι), P ∈ (C.multiBlock B).toStabCode →
      L.toPauliAut P ∈ (C.multiBlock B).toStabCode := by
    intro P hP
    rw [CSSCode.mem_toStabCode, CSSCode.mem_multiBlock_C_X, CSSCode.mem_multiBlock_C_Z] at hP ⊢
    refine ⟨fun b => ?_, fun b => ?_, ?_⟩
    · simp only [toPauliAut_apply, applyFun]
      cases hg : L.gate b with
      | id => exact hP.1 b
      | hadamard => exact hSD.symm ▸ hP.2.1 b
      | cnotCtrl t => exact hP.1 b
      | cnotTgt c => exact C.C_X.add_mem (hP.1 b) (hP.1 c)
    · simp only [toPauliAut_apply, applyFun]
      cases hg : L.gate b with
      | id => exact hP.2.1 b
      | hadamard => exact hSD ▸ hP.1 b
      | cnotCtrl t => exact C.C_Z.add_mem (hP.2.1 b) (hP.2.1 t)
      | cnotTgt c => exact hP.2.1 b
    · simp only [toPauliAut_apply, applyFun, hP.2.2, zero_add]
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs
      · have hdot : (fun i => P.x (b, i)) ⬝ᵥ (fun i => P.z (b, i)) = 0 :=
          C.dotProduct_eq_zero (hP.1 b) (hP.2.1 b)
        simpa [dotProduct] using congrArg F2.toPhase hdot
      · rfl
  ext P
  rw [StabCode.mem_mapAut, inv_toPauliAut]
  exact ⟨fun h => by simpa [applyFun_invol] using hdir _ h, hdir P⟩

end TransversalCSSLayer

/-- The Pauli automorphism of a sequence `Ls` of consecutive transversal CSS layers, applied in
list order (head first, matching circuit execution). -/
def toPauliAutList {B : ℕ} {ι : Type*} [Fintype ι] :
    List (TransversalCSSLayer B) → PauliAut (Fin B × ι)
  | [] => 1
  | L :: Ls => toPauliAutList Ls * L.toPauliAut

@[simp] theorem toPauliAutList_nil {B : ℕ} {ι : Type*} [Fintype ι] :
    (toPauliAutList ([] : List (TransversalCSSLayer B)) : PauliAut (Fin B × ι)) = 1 :=
  rfl

@[simp] theorem toPauliAutList_cons {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) (Ls : List (TransversalCSSLayer B)) :
    (toPauliAutList (L :: Ls) : PauliAut (Fin B × ι)) = toPauliAutList Ls * L.toPauliAut :=
  rfl

/-- The intra-block spatial coordinate support of a multi-block Pauli operator
`P : Pauli (Fin B × ι)`: the set of coordinates `i : ι` on which `P` acts nontrivially in at
least one block. -/
def spatialSupport {B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Pauli (Fin B × ι)) : Finset ι :=
  P.support.image Prod.snd

/-- The set of blocks `b : Fin B` on which `P : Pauli (Fin B × ι)` acts nontrivially. -/
def blockSupport {B : ℕ} {ι : Type*} [Fintype ι] (P : Pauli (Fin B × ι)) : Finset (Fin B) :=
  P.support.image Prod.fst

/-- The set of blocks `b : Fin B` on which `P : Pauli (Fin B × ι)` acts nontrivially at
intra-block coordinate `i : ι`. -/
def blockSupportAt {B : ℕ} {ι : Type*} [Fintype ι] (P : Pauli (Fin B × ι)) (i : ι) :
    Finset (Fin B) :=
  Finset.univ.filter fun b : Fin B => P.x (b, i) ≠ 0 ∨ P.z (b, i) ≠ 0

@[simp] theorem mem_spatialSupport {B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Pauli (Fin B × ι)} {i : ι} :
    i ∈ spatialSupport P ↔ ∃ b : Fin B, (b, i) ∈ P.support := by
  simp only [spatialSupport, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨b, i', hmem, hi⟩ => ⟨b, hi ▸ hmem⟩, fun ⟨b, hmem⟩ => ⟨b, i, hmem, rfl⟩⟩

@[simp] theorem mem_blockSupport {B : ℕ} {ι : Type*} [Fintype ι]
    {P : Pauli (Fin B × ι)} {b : Fin B} :
    b ∈ blockSupport P ↔ ∃ i : ι, (b, i) ∈ P.support := by
  simp only [blockSupport, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨b', i, hmem, hb⟩ => ⟨i, hb ▸ hmem⟩, fun ⟨i, hmem⟩ => ⟨b, i, hmem, rfl⟩⟩

@[simp] theorem mem_blockSupportAt {B : ℕ} {ι : Type*} [Fintype ι]
    {P : Pauli (Fin B × ι)} {i : ι} {b : Fin B} :
    b ∈ blockSupportAt P i ↔ (b, i) ∈ P.support := by
  simp [blockSupportAt]

/-- Single-layer support propagation inclusion: every site `(b, i)` in the support of
`L.toPauliAut P` must come from either `(b, i)` or `(L.partner b, i)` in `P.support`. -/
theorem TransversalCSSLayer.mem_support_toPauliAut {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) {P : Pauli (Fin B × ι)} {b : Fin B} {i : ι}
    (h : (b, i) ∈ (L.toPauliAut P).support) :
    (b, i) ∈ P.support ∨ (L.partner b, i) ∈ P.support := by
  rw [GenPauli.mem_support] at h
  simp only [toPauliAut_apply, applyFun, GenPauli.mem_support, partner] at h ⊢
  cases hg : L.gate b with
  | id =>
    simp only [hg] at h ⊢
    exact Or.inl h
  | hadamard =>
    simp only [hg] at h ⊢
    exact Or.inl h.symm
  | cnotCtrl t =>
    simp only [hg] at h ⊢
    rcases h with hx | hz
    · exact Or.inl (Or.inl hx)
    · by_cases hzb : P.z (b, i) = 0
      · rw [hzb, zero_add] at hz
        exact Or.inr (Or.inr hz)
      · exact Or.inl (Or.inr hzb)
  | cnotTgt c =>
    simp only [hg] at h ⊢
    rcases h with hx | hz
    · by_cases hxb : P.x (b, i) = 0
      · rw [hxb, zero_add] at hx
        exact Or.inr (Or.inl hx)
      · exact Or.inl (Or.inl hxb)
    · exact Or.inl (Or.inr hz)

/-- **Zero intra-block error spreading (single layer)**: any transversal CSS layer preserves the
exact intra-block spatial coordinate support of every multi-block Pauli operator. -/
theorem TransversalCSSLayer.spatialSupport_toPauliAut {B : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : TransversalCSSLayer B) (P : Pauli (Fin B × ι)) :
    spatialSupport (L.toPauliAut P) = spatialSupport P := by
  have hsub : ∀ Q : Pauli (Fin B × ι), spatialSupport (L.toPauliAut Q) ⊆ spatialSupport Q := by
    intro Q i hi
    obtain ⟨b, hb⟩ := mem_spatialSupport.1 hi
    rw [mem_spatialSupport]
    rcases L.mem_support_toPauliAut hb with h1 | h2
    · exact ⟨b, h1⟩
    · exact ⟨L.partner b, h2⟩
  refine Finset.Subset.antisymm (hsub P) ?_
  have hback := hsub (L.toPauliAut P)
  rwa [← PauliAut.mul_apply, L.toPauliAut_mul_self, PauliAut.one_apply] at hback

/-- **Zero intra-block error spreading (any depth)**: any sequence of transversal CSS layers
preserves the exact intra-block spatial coordinate support of every multi-block Pauli operator. -/
theorem spatialSupport_toPauliAutList {B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ls : List (TransversalCSSLayer B)) (P : Pauli (Fin B × ι)) :
    spatialSupport (toPauliAutList Ls P) = spatialSupport P := by
  induction Ls generalizing P with
  | nil => simp
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, ih, L.spatialSupport_toPauliAut]

/-- **Coordinate-slice support preservation**: if `P` is supported within `Fin B × S`, then
`toPauliAutList Ls P` remains supported within `Fin B × S` for every sequence of transversal CSS
layers `Ls`. -/
theorem mem_supportedOn_spatial_toPauliAutList {B : ℕ} {ι : Type*} [Fintype ι]
    (Ls : List (TransversalCSSLayer B)) {S : Finset ι} {P : Pauli (Fin B × ι)}
    (hP : P ∈ GenPauli.supportedOn {p : Fin B × ι | p.2 ∈ S}) :
    toPauliAutList Ls P ∈ GenPauli.supportedOn {p : Fin B × ι | p.2 ∈ S} := by
  classical
  rw [GenPauli.mem_supportedOn_iff_support] at hP ⊢
  intro ⟨b, i⟩ hbi
  have hi : i ∈ spatialSupport (toPauliAutList Ls P) := mem_spatialSupport.2 ⟨b, hbi⟩
  rw [spatialSupport_toPauliAutList] at hi
  obtain ⟨b', hb'⟩ := mem_spatialSupport.1 hi
  have hiS : i ∈ S := hP (Finset.mem_coe.2 hb')
  exact hiS

/-- Single-layer support containment: `(L.toPauliAut P).support` is contained in the union of
`P.support` and its image under `L.partner` on the block coordinate. -/
theorem TransversalCSSLayer.support_toPauliAut_subset {B : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : TransversalCSSLayer B) (P : Pauli (Fin B × ι)) :
    (L.toPauliAut P).support ⊆ P.support ∪ P.support.image (fun p => (L.partner p.1, p.2)) := by
  intro ⟨b, i⟩ hbi
  rcases L.mem_support_toPauliAut hbi with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(L.partner b, i), h2, ?_⟩)
    simp

/-- Single-layer weight doubling bound: one transversal CSS layer at most doubles the Pauli
weight of any multi-block error. -/
theorem TransversalCSSLayer.weight_toPauliAut_le {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) (P : Pauli (Fin B × ι)) :
    (L.toPauliAut P).weight ≤ 2 * P.weight := by
  classical
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  calc (L.toPauliAut P).support.card
      ≤ (P.support ∪ P.support.image (fun p => (L.partner p.1, p.2))).card :=
        Finset.card_le_card (L.support_toPauliAut_subset P)
    _ ≤ P.support.card + (P.support.image (fun p => (L.partner p.1, p.2))).card :=
        Finset.card_union_le _ _
    _ ≤ P.support.card + P.support.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * P.support.card := by ring

/-- Single-layer block-support bound at coordinate `i`: at most twice as many blocks carry a fault
at coordinate `i` after one transversal CSS layer. -/
theorem TransversalCSSLayer.card_blockSupportAt_toPauliAut_le {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) (P : Pauli (Fin B × ι)) (i : ι) :
    (blockSupportAt (L.toPauliAut P) i).card ≤ 2 * (blockSupportAt P i).card := by
  have hsub : blockSupportAt (L.toPauliAut P) i ⊆
      blockSupportAt P i ∪ (blockSupportAt P i).image L.partner := by
    intro b hb
    rcases L.mem_support_toPauliAut (mem_blockSupportAt.1 hb) with h1 | h2
    · exact Finset.mem_union_left _ (mem_blockSupportAt.2 h1)
    · refine Finset.mem_union_right _
        (Finset.mem_image.2 ⟨L.partner b, mem_blockSupportAt.2 h2, L.partner_partner b⟩)
  calc (blockSupportAt (L.toPauliAut P) i).card
      ≤ (blockSupportAt P i ∪ (blockSupportAt P i).image L.partner).card :=
        Finset.card_le_card hsub
    _ ≤ (blockSupportAt P i).card + ((blockSupportAt P i).image L.partner).card :=
        Finset.card_union_le _ _
    _ ≤ (blockSupportAt P i).card + (blockSupportAt P i).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (blockSupportAt P i).card := by ring

/-- Single-layer global block-support bound: one transversal CSS layer at most doubles the number
of affected code blocks. -/
theorem TransversalCSSLayer.card_blockSupport_toPauliAut_le {B : ℕ} {ι : Type*} [Fintype ι]
    (L : TransversalCSSLayer B) (P : Pauli (Fin B × ι)) :
    (blockSupport (L.toPauliAut P)).card ≤ 2 * (blockSupport P).card := by
  have hsub :
      blockSupport (L.toPauliAut P) ⊆ blockSupport P ∪ (blockSupport P).image L.partner := by
    intro b hb
    obtain ⟨i, hi⟩ := mem_blockSupport.1 hb
    rcases L.mem_support_toPauliAut hi with h1 | h2
    · exact Finset.mem_union_left _ (mem_blockSupport.2 ⟨i, h1⟩)
    · refine Finset.mem_union_right _
        (Finset.mem_image.2 ⟨L.partner b, mem_blockSupport.2 ⟨i, h2⟩, L.partner_partner b⟩)
  calc (blockSupport (L.toPauliAut P)).card
      ≤ (blockSupport P ∪ (blockSupport P).image L.partner).card := Finset.card_le_card hsub
    _ ≤ (blockSupport P).card + ((blockSupport P).image L.partner).card := Finset.card_union_le _ _
    _ ≤ (blockSupport P).card + (blockSupport P).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (blockSupport P).card := by ring

/-- **Spacetime light-cone Pauli-weight bound**: across `r_trans = Ls.length` consecutive
transversal CSS layers, any error `P` spreads to weight at most `2 ^ Ls.length * P.weight`. -/
theorem weight_toPauliAutList_le {B : ℕ} {ι : Type*} [Fintype ι]
    (Ls : List (TransversalCSSLayer B)) (P : Pauli (Fin B × ι)) :
    (toPauliAutList Ls P).weight ≤ 2 ^ Ls.length * P.weight := by
  induction Ls generalizing P with
  | nil => simp
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, List.length_cons, pow_succ]
    calc (toPauliAutList Ls (L.toPauliAut P)).weight
        ≤ 2 ^ Ls.length * (L.toPauliAut P).weight := ih (L.toPauliAut P)
      _ ≤ 2 ^ Ls.length * (2 * P.weight) := Nat.mul_le_mul_left _ (L.weight_toPauliAut_le P)
      _ = 2 ^ Ls.length * 2 * P.weight := by ring

/-- **Spacetime light-cone block-spread bound at coordinate `i`**: across `Ls.length` consecutive
transversal CSS layers, faults at coordinate `i` spread to at most
`2 ^ Ls.length * #(blockSupportAt P i)` blocks. -/
theorem card_blockSupportAt_toPauliAutList_le {B : ℕ} {ι : Type*} [Fintype ι]
    (Ls : List (TransversalCSSLayer B)) (P : Pauli (Fin B × ι)) (i : ι) :
    (blockSupportAt (toPauliAutList Ls P) i).card ≤ 2 ^ Ls.length * (blockSupportAt P i).card := by
  induction Ls generalizing P with
  | nil => simp
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, List.length_cons, pow_succ]
    calc (blockSupportAt (toPauliAutList Ls (L.toPauliAut P)) i).card
        ≤ 2 ^ Ls.length * (blockSupportAt (L.toPauliAut P) i).card := ih (L.toPauliAut P)
      _ ≤ 2 ^ Ls.length * (2 * (blockSupportAt P i).card) :=
          Nat.mul_le_mul_left _ (L.card_blockSupportAt_toPauliAut_le P i)
      _ = 2 ^ Ls.length * 2 * (blockSupportAt P i).card := by ring

/-- **Spacetime light-cone global block-spread bound**: across `Ls.length` consecutive transversal
CSS layers, a fault affecting `k` blocks spreads to at most `2 ^ Ls.length * k` blocks. -/
theorem card_blockSupport_toPauliAutList_le {B : ℕ} {ι : Type*} [Fintype ι]
    (Ls : List (TransversalCSSLayer B)) (P : Pauli (Fin B × ι)) :
    (blockSupport (toPauliAutList Ls P)).card ≤ 2 ^ Ls.length * (blockSupport P).card := by
  induction Ls generalizing P with
  | nil => simp
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, List.length_cons, pow_succ]
    calc (blockSupport (toPauliAutList Ls (L.toPauliAut P))).card
        ≤ 2 ^ Ls.length * (blockSupport (L.toPauliAut P)).card := ih (L.toPauliAut P)
      _ ≤ 2 ^ Ls.length * (2 * (blockSupport P).card) :=
          Nat.mul_le_mul_left _ (L.card_blockSupport_toPauliAut_le P)
      _ = 2 ^ Ls.length * 2 * (blockSupport P).card := by ring

/-- **Single-block fault light-cone theorem**: a single-site fault `P` at `(b₀, i)` (`P.support ⊆
{(b₀, i)}`) propagating through `r_trans = Ls.length` consecutive transversal CSS layers stays
strictly confined to coordinate `i` (`spatialSupport ⊆ {i}`) and affects at most `2 ^ Ls.length`
blocks (and has Pauli weight at most `2 ^ Ls.length`). -/
theorem singleBlock_lightCone {B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ls : List (TransversalCSSLayer B)) {b₀ : Fin B} {i : ι} {P : Pauli (Fin B × ι)}
    (hP : P.support ⊆ {(b₀, i)}) :
    spatialSupport (toPauliAutList Ls P) ⊆ {i} ∧
      (blockSupport (toPauliAutList Ls P)).card ≤ 2 ^ Ls.length ∧
      (toPauliAutList Ls P).weight ≤ 2 ^ Ls.length := by
  have hwt : P.weight ≤ 1 := by
    rw [GenPauli.weight_eq_card_support]
    exact (Finset.card_le_card hP).trans (by simp)
  have hblk : (blockSupport P).card ≤ 1 := by
    have hsub : blockSupport P ⊆ {b₀} := by
      intro b hb
      obtain ⟨j, hj⟩ := mem_blockSupport.1 hb
      have hmem := Finset.mem_singleton.1 (hP hj)
      exact Finset.mem_singleton.2 (congrArg Prod.fst hmem)
    exact (Finset.card_le_card hsub).trans (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [spatialSupport_toPauliAutList]
    intro j hj
    obtain ⟨b, hb⟩ := mem_spatialSupport.1 hj
    have hmem := Finset.mem_singleton.1 (hP hb)
    exact Finset.mem_singleton.2 (congrArg Prod.snd hmem)
  · exact (card_blockSupport_toPauliAutList_le Ls P).trans
      (by simpa using Nat.mul_le_mul_left (2 ^ Ls.length) hblk)
  · exact (weight_toPauliAutList_le Ls P).trans
      (by simpa using Nat.mul_le_mul_left (2 ^ Ls.length) hwt)

/-- **1-round AFT fanout bound (`r_trans = 1`)**: under a single transversal CSS layer (such as a
single transversal `CNOT` layer between syndrome rounds), any single-site fault `(b₀, i)` spreads
to at most `2` blocks (`fanout ≤ 2`), always at the same coordinate `i`. -/
theorem weight_toPauliAut_single_le_two {B : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : TransversalCSSLayer B) {b₀ : Fin B} {i : ι} {P : Pauli (Fin B × ι)}
    (hP : P.support ⊆ {(b₀, i)}) :
    spatialSupport (L.toPauliAut P) ⊆ {i} ∧
      (blockSupport (L.toPauliAut P)).card ≤ 2 ∧
      (L.toPauliAut P).weight ≤ 2 := by
  simpa using singleBlock_lightCone [L] hP

end TransversalLayers

/-! ### Part 2: AFT spacetime decoding model, sharp threshold, and Zhou et al. SI Theorem 10 -/

section AFTThreshold

/-- Elementary real-power comparison: for `0 ≤ x ≤ 1` and `0 < a ≤ n / 2`,
`(√x) ^ n ≤ x ^ a`. -/
private theorem sqrt_pow_le_rpow_of_le {x a : ℝ} {n : ℕ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 < a) (han : a ≤ (n : ℝ) / 2) :
    (Real.sqrt x) ^ n ≤ x ^ a := by
  have hn0 : (0 : ℝ) < (n : ℝ) / 2 := lt_of_lt_of_le ha han
  have hpow_eq : (Real.sqrt x) ^ n = x ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    ring
  rw [hpow_eq]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow hn0.ne', Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 han

/-- Elementary integer-power comparison: for `0 ≤ x ≤ 1`, `(√x) ^ n ≤ x ^ (n / 2)`. -/
private theorem sqrt_pow_le_pow_div_two {x : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Real.sqrt x) ^ n ≤ x ^ (n / 2) := by
  calc (Real.sqrt x) ^ n
      ≤ (Real.sqrt x) ^ (2 * (n / 2)) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg x) (Real.sqrt_le_one.2 hx1) (by omega)
    _ = ((Real.sqrt x) ^ 2) ^ (n / 2) := pow_mul _ _ _
    _ = x ^ (n / 2) := by rw [Real.sq_sqrt hx0]

/-- Packaged **Algorithmic Fault Tolerance (AFT) spacetime decoding model**
(Zhou et al., `2406.17653v2`, SI Definition 5 and SI Theorem 10). All structural assumptions —
base code distance `d`, fault-spreading factor `t`, adjacency-graph degree bound `Δ`, and
spacetime fault volume bound `V` — are recorded as explicit named fields. -/
structure AFTModel (Con Obs ι : Type*) [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι] where
  /-- The underlying spacetime binary distance problem (e.g., correlated transversal DEM). -/
  problem : DistProblem Con Obs ι
  /-- Base logical code distance `d`. -/
  d : ℕ
  /-- Positivity of the base code distance (`0 < d`). -/
  hd_pos : 0 < d
  /-- Fault-spreading / distance-reduction factor `t` (`t = 1` for single-block memory; `t = 2`
  for transversal Clifford + magic-state blocks in SI Theorem 11). -/
  t : ℕ
  /-- Positivity of the fault-spreading factor (`0 < t`). -/
  ht_pos : 0 < t
  /-- Effective spacetime distance condition: every nontrivial logical operator `f` of `problem`
  satisfies `d ≤ t * hammingNorm f`. -/
  dist_spread : ∀ f : ι → F2, problem.IsLogical f → d ≤ t * hammingNorm f
  /-- Upper bound `Δ` on the maximum degree of the spacetime adjacency graph `problem.adjGraph`. -/
  Δ : ℕ
  /-- Positivity of the degree bound (`1 ≤ Δ`). -/
  hΔ_pos : 1 ≤ Δ
  /-- Every spacetime fault location has degree at most `Δ` in `problem.adjGraph`. -/
  degree_le : ∀ v : ι, (problem.adjGraph.neighborFinset v).card ≤ Δ
  /-- Upper bound `V` on the spacetime fault volume `Fintype.card ι`. -/
  V : ℕ
  /-- The number of spacetime fault locations is at most `V`. -/
  card_le : Fintype.card ι ≤ V

namespace AFTModel

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]

/-- Construct an `AFTModel` from a `(r_row, c_col)`-LDPC distance problem using the degree bound
`Δ ≥ (r_row - 1) * c_col`. -/
def ofLDPC (P : DistProblem Con Obs ι) {d t r_row c_col Δ V : ℕ}
    (hd_pos : 0 < d) (ht_pos : 0 < t)
    (hspread : ∀ f : ι → F2, P.IsLogical f → d ≤ t * hammingNorm f)
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r_row)
    (hcol : ∀ v, hammingNorm (P.H.col v) ≤ c_col)
    (hΔ_pos : 1 ≤ Δ) (hrc_le : (r_row - 1) * c_col ≤ Δ)
    (hV : Fintype.card ι ≤ V) : AFTModel Con Obs ι where
  problem := P
  d := d
  hd_pos := hd_pos
  t := t
  ht_pos := ht_pos
  dist_spread := hspread
  Δ := Δ
  hΔ_pos := hΔ_pos
  degree_le := fun v => (P.degree_adjGraph_le hrow hcol v).trans hrc_le
  V := V
  card_le := hV

/-- Effective spacetime distance `d_eff = ⌈d / t⌉ = (d + t - 1) / t` of an AFT model. -/
def effDist (M : AFTModel Con Obs ι) : ℕ :=
  (M.d + M.t - 1) / M.t

/-- The effective spacetime distance is at least `1`. -/
theorem effDist_pos (M : AFTModel Con Obs ι) : 1 ≤ M.effDist :=
  Nat.div_pos (by have := M.hd_pos; have := M.ht_pos; omega) M.ht_pos

/-- Floor division is bounded above by the effective ceiling distance: `d / t ≤ effDist`. -/
theorem div_le_effDist (M : AFTModel Con Obs ι) : M.d / M.t ≤ M.effDist :=
  Nat.div_le_div_right (by have := M.ht_pos; omega)

/-- `d ≤ t * effDist`. -/
theorem le_t_mul_effDist (M : AFTModel Con Obs ι) : M.d ≤ M.t * M.effDist := by
  have hlt := Nat.lt_mul_div_succ (M.d + M.t - 1) M.ht_pos
  rw [Nat.mul_add, Nat.mul_one] at hlt
  have := M.ht_pos
  unfold effDist
  omega

/-- Real-valued effective distance lower bound: `(d : ℝ) / (t : ℝ) ≤ effDist`. -/
theorem cast_div_le_effDist (M : AFTModel Con Obs ι) :
    (M.d : ℝ) / (M.t : ℝ) ≤ (M.effDist : ℝ) := by
  have ht : (0 : ℝ) < M.t := Nat.cast_pos.2 M.ht_pos
  rw [div_le_iff₀ ht, mul_comm]
  exact_mod_cast M.le_t_mul_effDist

/-- Real-valued half-distance inequality: `(d : ℝ) / (2 * t) ≤ effDist / 2`. -/
theorem cast_div_two_mul_le_effDist_div_two (M : AFTModel Con Obs ι) :
    (M.d : ℝ) / (2 * (M.t : ℝ)) ≤ (M.effDist : ℝ) / 2 := by
  have h := M.cast_div_le_effDist
  have hdiv : (M.d : ℝ) / (2 * (M.t : ℝ)) = ((M.d : ℝ) / (M.t : ℝ)) / 2 := by ring
  rw [hdiv]
  linarith

/-- The spacetime distance problem of `M` has distance at least `M.effDist`. -/
theorem distGE_effDist (M : AFTModel Con Obs ι) : M.problem.DistGE M.effDist := by
  intro f hf
  have hsp := M.dist_spread f hf
  unfold effDist
  have ht := M.ht_pos
  rw [Nat.div_le_iff_le_mul_add_pred ht]
  omega

/-- The Peierls threshold rate `p₀ = (2 * e * Δ) ^ (-2)` of an AFT model. -/
noncomputable def threshold (M : AFTModel Con Obs ι) : ℝ :=
  ((2 * Real.exp 1 * (M.Δ : ℝ)) ^ 2)⁻¹

theorem threshold_pos (M : AFTModel Con Obs ι) : 0 < M.threshold := by
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  unfold threshold
  positivity

/-- Exact identity `√(p / p₀) = 2 * e * Δ * √p` for `0 ≤ p`. -/
theorem sqrt_div_threshold (M : AFTModel Con Obs ι) {p : ℝ} (hp0 : 0 ≤ p) :
    Real.sqrt (p / M.threshold) = 2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p := by
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  have hc : 0 ≤ 2 * Real.exp 1 * (M.Δ : ℝ) := by positivity
  rw [threshold, div_inv_eq_mul, Real.sqrt_mul hp0, Real.sqrt_sq hc, mul_comm]

/-- Equivalence between `2 * e * Δ * √p < 1` and `p < M.threshold` for `0 ≤ p`. -/
theorem decay_lt_one_iff (M : AFTModel Con Obs ι) {p : ℝ} (hp0 : 0 ≤ p) :
    2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p < 1 ↔ p < M.threshold := by
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  have hc : 0 < 2 * Real.exp 1 * (M.Δ : ℝ) := by positivity
  constructor
  · intro hr
    have hsq : (2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg p)]
    rw [mul_pow, Real.sq_sqrt hp0, one_pow] at hsq
    unfold threshold
    rw [inv_eq_one_div, lt_div_iff₀ (pow_pos hc 2)]
    linarith
  · exact two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq M.hΔ_pos hp0

/-- **AFT Logical-Cluster Lower Bound** (Zhou et al., `2406.17653v2`, the cluster step of
the proof of SI Theorem 10, with SI Lemma 8 replaced by the hypothesis `M.dist_spread`):
if a cluster-halving decoder (in particular any minimum-weight decoder) fails logically on a fault
vector `f`, then `M.problem.adjGraph` contains a connected cluster `C` of size at least
`M.effDist` (hence `M.d ≤ M.t * C.card`) such that at least half of `C` lies in `supp f`. -/
theorem exists_halfFaulty_cluster_of_fail (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving) {f : ι → F2}
    (hfail : M.problem.L *ᵥ (f + dec.decode (M.problem.H *ᵥ f)) ≠ 0) :
    ∃ C : Finset ι,
      M.effDist ≤ C.card ∧ M.d ≤ M.t * C.card ∧
      M.problem.adjGraph.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ F2.support f).card := by
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail M.distGE_effDist hfail
  exact ⟨C, hdC, M.le_t_mul_effDist.trans (Nat.mul_le_mul_left M.t hdC), hconn, hhalf⟩

/-- **Sharp General AFT Threshold Theorem**: under local stochastic noise of uniform rate `p` with
`0 ≤ p < M.threshold = (2 * e * Δ)⁻²`, any cluster-halving decoder fails logically with probability
at most `(|ι| / (e * Δ)) * (2 * e * Δ * √p) ^ d_eff / (1 - 2 * e * Δ * √p)`. -/
theorem prob_logicalFail_le (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p) ^ M.effDist /
        (1 - 2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p) :=
  hdec.prob_logicalFail_le M.degree_le M.hΔ_pos M.distGE_effDist M.effDist_pos hw
    ((M.decay_lt_one_iff hp0).2 hp)

/-- **Sharp General AFT Threshold Theorem (normalized `p / p₀` form)**:
`Prob(fail) ≤ (|ι| / (e * Δ)) * (√(p / p₀)) ^ d_eff / (1 - √(p / p₀))`. -/
theorem prob_logicalFail_le_div_threshold (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.sqrt (p / M.threshold)) ^ M.effDist /
        (1 - Real.sqrt (p / M.threshold)) := by
  rw [M.sqrt_div_threshold hp0]
  exact M.prob_logicalFail_le hdec hw hp0 hp

/-- Minimum-weight decoder specialization of `AFTModel.prob_logicalFail_le`. -/
theorem prob_logicalFail_le_of_isMinWeight (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hmin : dec.IsMinWeight)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p) ^ M.effDist /
        (1 - 2 * Real.exp 1 * (M.Δ : ℝ) * Real.sqrt p) :=
  M.prob_logicalFail_le hmin.isClusterHalving hw hp0 hp

/-- Volume-bounded form of `AFTModel.prob_logicalFail_le` using `Fintype.card ι ≤ M.V`. -/
theorem prob_logicalFail_le_vol (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.sqrt (p / M.threshold)) ^ M.effDist /
        (1 - Real.sqrt (p / M.threshold)) := by
  have h1 := M.prob_logicalFail_le_div_threshold hdec hw hp0 hp
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  have hr1 : Real.sqrt (p / M.threshold) < 1 := by
    rw [M.sqrt_div_threshold hp0]
    exact (M.decay_lt_one_iff hp0).2 hp
  have hcard : (Fintype.card ι : ℝ) ≤ (M.V : ℝ) := by exact_mod_cast M.card_le
  have hfac : 0 ≤ (Real.sqrt (p / M.threshold)) ^ M.effDist / (1 - Real.sqrt (p / M.threshold)) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (sub_pos.2 hr1).le
  have hdiv : (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) :=
    div_le_div_of_nonneg_right hcard (by positivity)
  calc ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
          w Φ
      ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.sqrt (p / M.threshold)) ^ M.effDist / (1 - Real.sqrt (p / M.threshold))) := by
        simpa [mul_div_assoc] using h1
    _ ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.sqrt (p / M.threshold)) ^ M.effDist / (1 - Real.sqrt (p / M.threshold))) :=
        mul_le_mul_of_nonneg_right hdiv hfac
    _ = (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          (Real.sqrt (p / M.threshold)) ^ M.effDist / (1 - Real.sqrt (p / M.threshold)) := by
        rw [mul_div_assoc]

/-- **Geometric-tail regime `p < (121 / 144) * p₀`**: in this regime `√(p / p₀) < 11 / 12` and
`1 / (1 - √(p / p₀)) < 12`, yielding the prefactor `12 * V / (e * Δ)`. -/
theorem sqrt_div_threshold_lt_eleven_twelfths (M : AFTModel Con Obs ι) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * M.threshold) :
    Real.sqrt (p / M.threshold) < 11 / 12 ∧ (1 - Real.sqrt (p / M.threshold))⁻¹ < 12 := by
  have hp0_pos : 0 < M.threshold := M.threshold_pos
  have hdiv : p / M.threshold < (11 / 12 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hp0_pos]
    linarith
  have hsqrt : Real.sqrt (p / M.threshold) < 11 / 12 := by
    have h1 := Real.sqrt_lt_sqrt (div_nonneg hp0 hp0_pos.le) hdiv
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 12)] at h1
  have hsub : (1 / 12 : ℝ) < 1 - Real.sqrt (p / M.threshold) := by linarith
  have hinv : (1 - Real.sqrt (p / M.threshold))⁻¹ < 12 := by
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 12) hsub
    norm_num at h
    exact h
  exact ⟨hsqrt, hinv⟩

/-- **General `12 * V / (e * Δ)` bound in the `(121 / 144) * p₀` regime** (real exponent
`(p / p₀) ^ (d / (2 * t))`). -/
theorem prob_logicalFail_le_twelve (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 *
        (p / M.threshold) ^ ((M.d : ℝ) / (2 * (M.t : ℝ))) := by
  have hp_lt : p < M.threshold := by linarith [M.threshold_pos]
  have h1 := M.prob_logicalFail_le_vol hdec hw hp0 hp_lt
  have ⟨_, hinv⟩ := M.sqrt_div_threshold_lt_eleven_twelfths hp0 hp
  have hx0 : 0 ≤ p / M.threshold := div_nonneg hp0 M.threshold_pos.le
  have hx1 : p / M.threshold ≤ 1 := (div_le_one M.threshold_pos).2 hp_lt.le
  have ha : (0 : ℝ) < (M.d : ℝ) / (2 * (M.t : ℝ)) := by
    have hd : (0 : ℝ) < M.d := Nat.cast_pos.2 M.hd_pos
    have ht : (0 : ℝ) < M.t := Nat.cast_pos.2 M.ht_pos
    positivity
  have hpow : (Real.sqrt (p / M.threshold)) ^ M.effDist ≤
      (p / M.threshold) ^ ((M.d : ℝ) / (2 * (M.t : ℝ))) :=
    sqrt_pow_le_rpow_of_le hx0 hx1 ha M.cast_div_two_mul_le_effDist_div_two
  have hV_nonneg : 0 ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) := by positivity
  calc ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
          w Φ
      ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.sqrt (p / M.threshold)) ^ M.effDist * (1 - Real.sqrt (p / M.threshold))⁻¹) := by
        simpa [div_eq_mul_inv, mul_assoc] using h1
    _ ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((p / M.threshold) ^ ((M.d : ℝ) / (2 * (M.t : ℝ))) * 12) := by
        refine mul_le_mul_of_nonneg_left ?_ hV_nonneg
        exact mul_le_mul hpow hinv.le (by
          have : 0 < 1 - Real.sqrt (p / M.threshold) := by
            have := (M.sqrt_div_threshold_lt_eleven_twelfths hp0 hp).1
            linarith
          positivity) (Real.rpow_nonneg hx0 _)
    _ = (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 *
          (p / M.threshold) ^ ((M.d : ℝ) / (2 * (M.t : ℝ))) := by ring

/-- **General `12 * V / (e * Δ)` bound in the `(121 / 144) * p₀` regime** (integer floor exponent
`(p / p₀) ^ (d_eff / 2)`). -/
theorem prob_logicalFail_le_twelve_nat (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 *
        (p / M.threshold) ^ (M.effDist / 2) := by
  have hp_lt : p < M.threshold := by linarith [M.threshold_pos]
  have h1 := M.prob_logicalFail_le_vol hdec hw hp0 hp_lt
  have ⟨_, hinv⟩ := M.sqrt_div_threshold_lt_eleven_twelfths hp0 hp
  have hx0 : 0 ≤ p / M.threshold := div_nonneg hp0 M.threshold_pos.le
  have hx1 : p / M.threshold ≤ 1 := (div_le_one M.threshold_pos).2 hp_lt.le
  have hpow : (Real.sqrt (p / M.threshold)) ^ M.effDist ≤ (p / M.threshold) ^ (M.effDist / 2) :=
    sqrt_pow_le_pow_div_two hx0 hx1
  have hV_nonneg : 0 ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) := by positivity
  calc ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
          w Φ
      ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.sqrt (p / M.threshold)) ^ M.effDist * (1 - Real.sqrt (p / M.threshold))⁻¹) := by
        simpa [div_eq_mul_inv, mul_assoc] using h1
    _ ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * ((p / M.threshold) ^ (M.effDist / 2) * 12) := by
        refine mul_le_mul_of_nonneg_left ?_ hV_nonneg
        exact mul_le_mul hpow hinv.le (by
          have : 0 < 1 - Real.sqrt (p / M.threshold) := by
            have := (M.sqrt_div_threshold_lt_eleven_twelfths hp0 hp).1
            linarith
          positivity) (pow_nonneg hx0 _)
    _ = (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 * (p / M.threshold) ^ (M.effDist / 2) := by
        ring

end AFTModel

/-- The explicit threshold constant `p₀ = 1 / (96 * e * c * r)^2` from Zhou et al.
(`2406.17653v2`, SI Theorem 10, eq. `eq:p0`). -/
noncomputable def zhouThreshold (c r : ℕ) : ℝ :=
  ((96 * Real.exp 1 * (c : ℝ) * (r : ℝ)) ^ 2)⁻¹

theorem zhouThreshold_pos {c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) : 0 < zhouThreshold c r := by
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 (by omega)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  unfold zhouThreshold
  positivity

/-- For the surface-code LDPC parameters `c = 4, r = 4`, `zhouThreshold 4 4` equals Zhou et al.
SI Theorem 11's explicit threshold `p₀ = 1 / (1536 * e)^2`. -/
theorem zhouThreshold_four_four :
    zhouThreshold 4 4 = ((1536 * Real.exp 1) ^ 2)⁻¹ := by
  unfold zhouThreshold
  congr 2
  push_cast
  ring

/-- **The counting step of Zhou et al. (`2406.17653v2`) SI Theorem 10**, with its constants.
The paper derives the degree bound, the fault volume and the fact that a logical fault has at least
`d / t` faults from the transversal realization of a circuit, and bounds heralded and logical errors
over all `M` logical measurements with its decoding strategy. Here these three facts are hypotheses
(`hdeg`, `hvol`, `hspread`) on an abstract decoding problem, and the bound is for one logical
failure event of one cluster-halving decoder. For a spacetime decoding problem `P` on `ι` with
bounded adjacency-graph degree `≤ 48 * c * r`, spacetime fault volume
`|ι| ≤ M_sub * B * T * (4 * n - k)` (with `k ≤ 4 * n`), effective distance `d ≤ t * |f|` for every
logical fault `f`, any cluster-halving (in particular minimum-weight) decoder `dec`, and local
stochastic noise at uniform rate `0 ≤ p < (121 / 144) * p₀` where `p₀ = 1 / (96 * e * c * r)^2`, the
logical failure probability satisfies
`Prob(fail) ≤ M_sub * B * T * (4 * n - k) / (4 * e * c * r) * (p / p₀) ^ (d / (2 * t))`. -/
theorem zhou_si_theorem_10 {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    [DecidableEq ι] (P : DistProblem Con Obs ι)
    {M_sub B T n k c r d t : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hkn : k ≤ 4 * n)
    (hdeg : ∀ v : ι, (P.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    (hspread : ∀ f : ι → F2, P.IsLogical f → d ≤ t * hammingNorm f)
    (hvol : Fintype.card ι ≤ M_sub * B * T * (4 * n - k))
    {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      ((M_sub : ℝ) * (B : ℝ) * (T : ℝ) * (4 * (n : ℝ) - (k : ℝ))) /
        (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((d : ℝ) / (2 * (t : ℝ))) := by
  have hΔ_pos : 1 ≤ 48 * c * r := by
    calc 1 ≤ 48 * 1 := by decide
      _ ≤ 48 * (c * r) := Nat.mul_le_mul_left 48 (Nat.mul_le_mul hc hr)
      _ = 48 * c * r := by ring
  let M : AFTModel Con Obs ι :=
    { problem := P
      d := d
      hd_pos := hd
      t := t
      ht_pos := ht
      dist_spread := hspread
      Δ := 48 * c * r
      hΔ_pos := hΔ_pos
      degree_le := hdeg
      V := M_sub * B * T * (4 * n - k)
      card_le := hvol }
  have hp0_eq : M.threshold = zhouThreshold c r := by
    simp only [M, AFTModel.threshold, zhouThreshold]
    congr 2
    push_cast
    ring
  have hbound := M.prob_logicalFail_le_twelve hdec hw hp0 (hp0_eq.symm ▸ hp)
  have hcoef : (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 =
      ((M_sub : ℝ) * (B : ℝ) * (T : ℝ) * (4 * (n : ℝ) - (k : ℝ))) /
        (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) := by
    simp only [M]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    field_simp [hc_ne, hr_ne, he_ne]
    ring
  rw [hp0_eq, hcoef] at hbound
  exact hbound

/-- **Zhou et al. SI Theorem 10 (integer floor exponent `(p / p₀) ^ (d_eff / 2)` form)**:
counterpart of `zhou_si_theorem_10` using integer power `(((d + t - 1) / t) / 2)`. -/
theorem zhou_si_theorem_10_nat {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    [DecidableEq ι] (P : DistProblem Con Obs ι)
    {M_sub B T n k c r d t : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hkn : k ≤ 4 * n)
    (hdeg : ∀ v : ι, (P.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    (hspread : ∀ f : ι → F2, P.IsLogical f → d ≤ t * hammingNorm f)
    (hvol : Fintype.card ι ≤ M_sub * B * T * (4 * n - k))
    {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      ((M_sub : ℝ) * (B : ℝ) * (T : ℝ) * (4 * (n : ℝ) - (k : ℝ))) /
        (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ (((d + t - 1) / t) / 2) := by
  have hΔ_pos : 1 ≤ 48 * c * r := by
    calc 1 ≤ 48 * 1 := by decide
      _ ≤ 48 * (c * r) := Nat.mul_le_mul_left 48 (Nat.mul_le_mul hc hr)
      _ = 48 * c * r := by ring
  let M : AFTModel Con Obs ι :=
    { problem := P
      d := d
      hd_pos := hd
      t := t
      ht_pos := ht
      dist_spread := hspread
      Δ := 48 * c * r
      hΔ_pos := hΔ_pos
      degree_le := hdeg
      V := M_sub * B * T * (4 * n - k)
      card_le := hvol }
  have hp0_eq : M.threshold = zhouThreshold c r := by
    simp only [M, AFTModel.threshold, zhouThreshold]
    congr 2
    push_cast
    ring
  have hbound := M.prob_logicalFail_le_twelve_nat hdec hw hp0 (hp0_eq.symm ▸ hp)
  have hcoef : (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 =
      ((M_sub : ℝ) * (B : ℝ) * (T : ℝ) * (4 * (n : ℝ) - (k : ℝ))) /
        (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) := by
    simp only [M]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    field_simp [hc_ne, hr_ne, he_ne]
    ring
  rw [hp0_eq, hcoef] at hbound
  exact hbound

/-- **Zhou et al. (`2406.17653v2`) SI Theorem 11 (surface-code parameters `c = 4, r = 4, t = 2`)**,
in the form of `zhou_si_theorem_10` (the same hypotheses replace the circuit):
with `p₀ = 1 / (1536 * e)^2`, `Δ ≤ 768`, and distance-reduction factor `t = 2` (magic-state inputs),
for any `0 ≤ p < (121 / 144) * (1536 * e)⁻²` the logical failure probability decays with exponent
`d / 4`. -/
theorem zhou_si_theorem_11 {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    [DecidableEq ι] (P : DistProblem Con Obs ι)
    {M_sub B T n k d : ℕ} (hd : 0 < d) (hkn : k ≤ 4 * n)
    (hdeg : ∀ v : ι, (P.adjGraph.neighborFinset v).card ≤ 768)
    (hspread : ∀ f : ι → F2, P.IsLogical f → d ≤ 2 * hammingNorm f)
    (hvol : Fintype.card ι ≤ M_sub * B * T * (4 * n - k))
    {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * ((1536 * Real.exp 1) ^ 2)⁻¹) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      ((M_sub : ℝ) * (B : ℝ) * (T : ℝ) * (4 * (n : ℝ) - (k : ℝ))) / (64 * Real.exp 1) *
        (p / ((1536 * Real.exp 1) ^ 2)⁻¹) ^ ((d : ℝ) / 4) := by
  have h := zhou_si_theorem_10 P (c := 4) (r := 4) (t := 2) (by decide) (by decide) hd
    (by decide) hkn (by simpa using hdeg) hspread hvol hdec hw hp0
    (by rwa [zhouThreshold_four_four])
  rw [zhouThreshold_four_four] at h
  have hcoef : (4 : ℝ) * Real.exp 1 * (4 : ℕ) * (4 : ℕ) = 64 * Real.exp 1 := by push_cast; ring
  have hexp : (d : ℝ) / (2 * ((2 : ℕ) : ℝ)) = (d : ℝ) / 4 := by push_cast; ring
  rwa [hcoef, hexp] at h

/-! ### Asymptotic exponential suppression (`AFT.tendsto_zero`) -/

/-- General Peierls asymptotic suppression helper: if `0 ≤ V m ≤ A * (d_eff m) ^ a`,
`d_eff m → ∞`, and `0 ≤ r < 1`, then `V m / (e * Δ) * r ^ (d_eff m) / (1 - r) → 0`. -/
theorem tendsto_zero_of_poly_in_dist {Δ a : ℕ} {A r : ℝ}
    {V : ℕ → ℝ} {d_eff : ℕ → ℕ}
    (hΔ : 1 ≤ Δ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hV0 : ∀ m, 0 ≤ V m) (hV : ∀ m, V m ≤ A * (d_eff m : ℝ) ^ a)
    (hd : Filter.Tendsto d_eff Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m : ℕ => V m / (Real.exp 1 * (Δ : ℝ)) * r ^ d_eff m / (1 - r))
      Filter.atTop (nhds 0) := by
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hden : 0 < Real.exp 1 * (Δ : ℝ) := by positivity
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a * r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one a hr0 hr1
  have hcomp : Filter.Tendsto (fun m : ℕ => (d_eff m : ℝ) ^ a * r ^ d_eff m)
      Filter.atTop (nhds 0) := hbase.comp hd
  have htop : Filter.Tendsto
      (fun m : ℕ => (A / (Real.exp 1 * (Δ : ℝ) * (1 - r))) * ((d_eff m : ℝ) ^ a * r ^ d_eff m))
      Filter.atTop (nhds 0) := by
    simpa using hcomp.const_mul (A / (Real.exp 1 * (Δ : ℝ) * (1 - r)))
  refine squeeze_zero (fun m => ?_) (fun m => ?_) htop
  · exact div_nonneg (mul_nonneg (div_nonneg (hV0 m) hden.le) (pow_nonneg hr0 _)) h1r.le
  · have hmul : (A / (Real.exp 1 * (Δ : ℝ) * (1 - r))) * ((d_eff m : ℝ) ^ a * r ^ d_eff m) =
        (A * (d_eff m : ℝ) ^ a) / (Real.exp 1 * (Δ : ℝ)) * r ^ d_eff m / (1 - r) := by
      field_simp [hden.ne', h1r.ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hV m) hden.le) (pow_nonneg hr0 _))
      h1r.le

/-- **Asymptotic AFT Threshold Limit (`AFT.tendsto_zero`)**: for any code family with fixed bounded
degree `Δ ≥ 1`, linearly growing effective distance `m / t ≤ d_eff m` (`0 < t`), polynomial
spacetime volume `0 ≤ V m ≤ A * m ^ a`, and fixed physical fault rate `0 ≤ p < (2 * e * Δ)⁻²`,
the AFT logical failure bound tends to `0` as `m → ∞`. -/
theorem tendsto_zero {Δ t a : ℕ} {A p : ℝ}
    {V : ℕ → ℝ} {d_eff : ℕ → ℕ}
    (hΔ : 1 ≤ Δ) (ht : 0 < t) (hA : 0 ≤ A)
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹)
    (hV0 : ∀ m, 0 ≤ V m) (hV : ∀ m, V m ≤ A * (m : ℝ) ^ a)
    (hd : ∀ m, m / t ≤ d_eff m) :
    Filter.Tendsto
      (fun m : ℕ =>
        V m / (Real.exp 1 * (Δ : ℝ)) *
          (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d_eff m /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))
      Filter.atTop (nhds 0) := by
  set r : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ hp0 hp
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hden : 0 < Real.exp 1 * (Δ : ℝ) := by positivity
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hdiv_tendsto : Filter.Tendsto (fun m : ℕ => m / t) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * t, fun m hm => ?_⟩
    exact (Nat.le_div_iff_mul_le ht).2 hm
  have hbase : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ a * r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one a hr0 hr1
  have htop : Filter.Tendsto
      (fun m : ℕ =>
        (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r))) *
          (((m / t : ℕ) : ℝ) ^ a * r ^ (m / t)))
      Filter.atTop (nhds 0) := by
    simpa using (hbase.comp hdiv_tendsto).const_mul
      (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r)))
  refine squeeze_zero' ?_ ?_ htop
  · exact Filter.Eventually.of_forall fun m =>
      div_nonneg (mul_nonneg (div_nonneg (hV0 m) hden.le) (pow_nonneg hr0 _)) h1r.le
  · refine Filter.eventually_atTop.2 ⟨t, fun m hm => ?_⟩
    have hk1 : 1 ≤ m / t := Nat.div_pos hm ht
    have hmlt : m ≤ 2 * t * (m / t) := by
      have hlt := Nat.lt_mul_div_succ m ht
      have : m / t + 1 ≤ 2 * (m / t) := by omega
      calc m ≤ t * (m / t + 1) := hlt.le
        _ ≤ t * (2 * (m / t)) := Nat.mul_le_mul_left t this
        _ = 2 * t * (m / t) := by ring
    have hm_cast : (m : ℝ) ≤ (2 * (t : ℝ)) * ((m / t : ℕ) : ℝ) := by
      exact_mod_cast hmlt
    have hpow_m : (m : ℝ) ^ a ≤ (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_cast a
    have hVm : V m ≤ A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by
      calc V m ≤ A * (m : ℝ) ^ a := hV m
        _ ≤ A * ((2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left hpow_m hA
        _ = A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by ring
    have hpow_r : r ^ d_eff m ≤ r ^ (m / t) :=
      pow_le_pow_of_le_one hr0 hr1.le (hd m)
    have hrew :
        (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r))) *
            (((m / t : ℕ) : ℝ) ^ a * r ^ (m / t)) =
          (A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a) / (Real.exp 1 * (Δ : ℝ)) *
            r ^ (m / t) / (1 - r) := by
      field_simp [hden.ne', h1r.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ h1r.le
    exact mul_le_mul (div_le_div_of_nonneg_right hVm hden.le) hpow_r
      (pow_nonneg hr0 _) (div_nonneg (by positivity) hden.le)

end AFTThreshold

/-! ### Part 3: Concrete certified instantiation on the unrotated surface code (`surfaceCode m`) -/

section SurfaceCodeInstantiation

/-- Qubit index type of the unrotated surface code `surfaceCode m` of distance `m + 1`. -/
abbrev SurfaceQubit (m : ℕ) :=
  (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)

instance instDecidableEqSurfaceQubit (m : ℕ) : DecidableEq (SurfaceQubit m) :=
  inferInstance

/-- Number of `X`-checks of `surfaceCode m`: `m * (m + 1)`. -/
abbrev surfaceNumX (m : ℕ) : ℕ := m * (m + 1)

/-- Number of `Z`-checks of `surfaceCode m`: `(m + 1) * m`. -/
abbrev surfaceNumZ (m : ℕ) : ℕ := (m + 1) * m

/-- Total number of CSS check generators of `surfaceCode m`: `m * (m + 1) + (m + 1) * m`. -/
abbrev surfaceNumChecks (m : ℕ) : ℕ := surfaceNumX m + surfaceNumZ m

/-- Reindexed `X`-check matrix of `surfaceCode m` with row index `Fin (m * (m + 1))`. -/
def surfaceCodeHX (m : ℕ) : Matrix (Fin (surfaceNumX m)) (SurfaceQubit m) F2 :=
  (hgpHX (openRepCheck m) (openRepCheck m)).submatrix finProdFinEquiv.symm _root_.id

/-- Reindexed `Z`-check matrix of `surfaceCode m` with row index `Fin ((m + 1) * m)`. -/
def surfaceCodeHZ (m : ℕ) : Matrix (Fin (surfaceNumZ m)) (SurfaceQubit m) F2 :=
  (hgpHZ (openRepCheck m) (openRepCheck m)).submatrix finProdFinEquiv.symm _root_.id

/-- Exact check-count identity: `surfaceNumChecks m + 1 = Fintype.card (SurfaceQubit m)`. -/
theorem surfaceNumChecks_add_one (m : ℕ) :
    surfaceNumChecks m + 1 = Fintype.card (SurfaceQubit m) := by
  rw [card_qubits_surfaceCode]
  dsimp only [surfaceNumChecks, surfaceNumX, surfaceNumZ]
  ring

/-- CSS orthogonality for the reindexed surface-code check matrices. -/
theorem surfaceCodeHX_mul_surfaceCodeHZ_transpose (m : ℕ) :
    surfaceCodeHX m * (surfaceCodeHZ m)ᵀ = 0 := by
  ext i j
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck m) (openRepCheck m))
    (finProdFinEquiv.symm i)) (finProdFinEquiv.symm j)
  simpa [surfaceCodeHX, surfaceCodeHZ, Matrix.mul_apply, Matrix.transpose_apply] using h

theorem ofGenerator_surfaceCodeHX (m : ℕ) :
    LinearCode.ofGenerator (surfaceCodeHX m) = (surfaceCode m).C_X := by
  ext x
  simp only [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ finProdFinEquiv, ?_⟩
    funext q
    simp only [Matrix.vecMul, dotProduct, surfaceCodeHX, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by
      rw [Equiv.apply_symm_apply]).symm
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ finProdFinEquiv.symm, ?_⟩
    funext q
    simp only [Matrix.vecMul, dotProduct, surfaceCodeHX, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

theorem ofGenerator_surfaceCodeHZ (m : ℕ) :
    LinearCode.ofGenerator (surfaceCodeHZ m) = (surfaceCode m).C_Z := by
  ext z
  simp only [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ finProdFinEquiv, ?_⟩
    funext q
    simp only [Matrix.vecMul, dotProduct, surfaceCodeHZ, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by
      rw [Equiv.apply_symm_apply]).symm
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ finProdFinEquiv.symm, ?_⟩
    funext q
    simp only [Matrix.vecMul, dotProduct, surfaceCodeHZ, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

theorem surfaceCode_eq_ofCheck (m : ℕ) :
    surfaceCode m =
      CSSCode.ofCheck (surfaceCodeHX m) (surfaceCodeHZ m)
        (surfaceCodeHX_mul_surfaceCodeHZ_transpose m) := by
  ext x
  · rw [CSSCode.ofCheck_C_X, ofGenerator_surfaceCodeHX]
  · rw [CSSCode.ofCheck_C_Z, ofGenerator_surfaceCodeHZ]

/-- Every `X`-check of `surfaceCode m` has weight at most `4`. -/
theorem rowWeightLe_surfaceCodeHX (m : ℕ) : (surfaceCodeHX m).RowWeightLe 4 := fun i =>
  rowWeightLe_hgpHX_openRepCheck m (finProdFinEquiv.symm i)

/-- Every qubit participates in at most `2` `X`-checks of `surfaceCode m`. -/
theorem colWeightLe_surfaceCodeHX (m : ℕ) : (surfaceCodeHX m).ColWeightLe 2 := fun q => by
  have h : (surfaceCodeHX m).col q =
      ((hgpHX (openRepCheck m) (openRepCheck m)).col q) ∘ finProdFinEquiv.symm := rfl
  rw [h, hammingNorm_comp_equiv]
  exact colWeightLe_hgpHX_openRepCheck m q

/-- Every `Z`-check of `surfaceCode m` has weight at most `4`. -/
theorem rowWeightLe_surfaceCodeHZ (m : ℕ) : (surfaceCodeHZ m).RowWeightLe 4 := fun j =>
  rowWeightLe_hgpHZ_openRepCheck m (finProdFinEquiv.symm j)

/-- Every qubit participates in at most `2` `Z`-checks of `surfaceCode m`. -/
theorem colWeightLe_surfaceCodeHZ (m : ℕ) : (surfaceCodeHZ m).ColWeightLe 2 := fun q => by
  have h : (surfaceCodeHZ m).col q =
      ((hgpHZ (openRepCheck m) (openRepCheck m)).col q) ∘ finProdFinEquiv.symm := rfl
  rw [h, hammingNorm_comp_equiv]
  exact colWeightLe_hgpHZ_openRepCheck m q

/-- The concatenated CSS check family of `surfaceCode m`. -/
def surfaceCodeChecks (m : ℕ) : Fin (surfaceNumChecks m) → Pauli (SurfaceQubit m) :=
  cssCheckFamily (surfaceCodeHX m) (surfaceCodeHZ m)

/-- Every check generator of `surfaceCode m` lies in `(surfaceCode m).toStabCode`. -/
theorem surfaceCodeChecks_mem_toStabCode (m : ℕ) (k : Fin (surfaceNumChecks m)) :
    surfaceCodeChecks m k ∈ (surfaceCode m).toStabCode := by
  rw [surfaceCode_eq_ofCheck m]
  have hgen := cssCheckFamily_isGeneratedBy (surfaceCodeHX m) (surfaceCodeHZ m)
    (surfaceCodeHX_mul_surfaceCodeHZ_transpose m)
  change surfaceCodeChecks m k ∈
    (CSSCode.ofCheck (surfaceCodeHX m) (surfaceCodeHZ m)
      (surfaceCodeHX_mul_surfaceCodeHZ_transpose m)).toStabCode.toSubgroup
  rw [← hgen]
  exact Subgroup.subset_closure ⟨k, rfl⟩

/-- **Uniform check-weight bound**: every stabilizer check of `surfaceCode m` has Pauli weight at
most `4` (independent of `m`). -/
theorem weight_surfaceCodeChecks_le_four (m : ℕ) (k : Fin (surfaceNumChecks m)) :
    (surfaceCodeChecks m k).weight ≤ 4 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [surfaceCodeChecks, cssCheckFamily_castAdd, GenPauli.weight_eq_card_support]
    have hsupp : (Pauli.ofX ((surfaceCodeHX m).row i) : Pauli (SurfaceQubit m)).support =
        Finset.univ.filter fun q => (surfaceCodeHX m).row i q ≠ 0 := by
      ext q
      simp only [GenPauli.mem_support, GenPauli.ofX_x, GenPauli.ofX_z, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsupp]
    exact rowWeightLe_surfaceCodeHX m i
  · rw [surfaceCodeChecks, cssCheckFamily_natAdd, GenPauli.weight_eq_card_support]
    have hsupp : (Pauli.ofZ ((surfaceCodeHZ m).row j) : Pauli (SurfaceQubit m)).support =
        Finset.univ.filter fun q => (surfaceCodeHZ m).row j q ≠ 0 := by
      ext q
      simp only [GenPauli.mem_support, GenPauli.ofZ_x, GenPauli.ofZ_z, Pi.zero_apply, ne_eq,
        not_true_eq_false, false_or, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsupp]
    exact rowWeightLe_surfaceCodeHZ m j

/-- **Uniform qubit-degree bound**: every qubit of `surfaceCode m` participates in at most `4`
stabilizer checks (`≤ 2` `X`-checks and `≤ 2` `Z`-checks, independent of `m`). -/
theorem card_surfaceCodeChecks_support_le_four (m : ℕ) (q : SurfaceQubit m) :
    (Finset.univ.filter fun k : Fin (surfaceNumChecks m) =>
      q ∈ (surfaceCodeChecks m k).support).card ≤ 4 := by
  have hsum :
      (Finset.univ.filter fun k : Fin (surfaceNumChecks m) =>
        q ∈ (surfaceCodeChecks m k).support).card =
      hammingNorm ((surfaceCodeHX m).col q) + hammingNorm ((surfaceCodeHZ m).col q) := by
    simp only [Finset.card_filter, hammingNorm, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : surfaceCodeHX m i q = 0 <;> simp [surfaceCodeChecks, Matrix.col, Matrix.row, h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : surfaceCodeHZ m j q = 0 <;> simp [surfaceCodeChecks, Matrix.col, Matrix.row, h]
  rw [hsum]
  exact Nat.add_le_add (colWeightLe_surfaceCodeHX m q) (colWeightLe_surfaceCodeHZ m q)

/-- Direct LDPC adjacency-graph degree bound (`≤ 52`) for the unrotated surface code's
`cssRepeatMeasCircuit` + `diffDetectors` + `phenomFaultModel` DEM from `Dem.lean`. -/
theorem surfaceCode_phenomDem_degree_le {O : Type*} [Fintype O] (m T : ℕ)
    (obs : Matrix O (Fin (cssRepeatMeasCircuit (surfaceCodeHX m) (surfaceCodeHZ m) T).numMeas) F2)
    (μ : (phenomFaultModel (surfaceCodeChecks m) T).Mech) :
    ((dem (cssRepeatMeasCircuit (surfaceCodeHX m) (surfaceCodeHZ m) T)
        (diffDetectors (surfaceCodeChecks m) T obs)
        (phenomFaultModel (surfaceCodeChecks m) T)).adjGraph.neighborFinset μ).card ≤ 52 := by
  have h := (dem (cssRepeatMeasCircuit (surfaceCodeHX m) (surfaceCodeHZ m) T)
      (diffDetectors (surfaceCodeChecks m) T obs)
      (phenomFaultModel (surfaceCodeChecks m) T)).degree_adjGraph_le
    (hammingNorm_row_phenomDem_le (surfaceCodeChecks m) T obs
      (weight_surfaceCodeChecks_le_four m))
    (hammingNorm_col_phenomDem_le (surfaceCodeChecks m) T obs
      (card_surfaceCodeChecks_support_le_four m)) μ
  exact h.trans (by decide)

/-! #### Explicit logical operators of `surfaceCode m` -/

/-- Canonical weight-`(m + 1)` logical `X` operator of `surfaceCode m`, supported on the first row
`Sum.inl (0, j₂)`. -/
def surfaceCodeXLog (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.1 = 0 then 1 else 0) 0

/-- Canonical weight-`(m + 1)` logical `Z` operator of `surfaceCode m`, supported on the first
column `Sum.inl (j₁, 0)`. -/
def surfaceCodeZLog (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.2 = 0 then 1 else 0) 0

theorem surfaceCodeHZ_mulVec_xLog (m : ℕ) :
    surfaceCodeHZ m *ᵥ surfaceCodeXLog m = 0 := by
  funext k
  rcases hpair : finProdFinEquiv.symm k with ⟨j₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, surfaceCodeHZ, Matrix.submatrix_apply, id_eq, hpair,
    Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHZ_apply_inl,
    surfaceCodeXLog, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · by_cases h0 : j₁ = 0
    · subst h0
      have h1mem : (fun _ : Fin (m + 1) => (1 : F2)) ∈ LinearCode.ofCheck (openRepCheck m) := by
        rw [ofCheck_openRepCheck_eq_span]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hrep := congrFun (LinearCode.mem_ofCheck.1 h1mem) i₂
      simpa [Matrix.mulVec, dotProduct] using hrep
    · simp [h0]
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem surfaceCodeHX_mulVec_zLog (m : ℕ) :
    surfaceCodeHX m *ᵥ surfaceCodeZLog m = 0 := by
  funext k
  rcases hpair : finProdFinEquiv.symm k with ⟨i₁, j₂⟩
  simp only [Matrix.mulVec, dotProduct, surfaceCodeHX, Matrix.submatrix_apply, id_eq, hpair,
    Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHX_apply_inl,
    surfaceCodeZLog, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : Fin (m + 1))]
  · by_cases h0 : j₂ = 0
    · subst h0
      have h1mem : (fun _ : Fin (m + 1) => (1 : F2)) ∈ LinearCode.ofCheck (openRepCheck m) := by
        rw [ofCheck_openRepCheck_eq_span]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hrep := congrFun (LinearCode.mem_ofCheck.1 h1mem) i₁
      simpa [Matrix.mulVec, dotProduct] using hrep
    · simp [h0]
  · intro y _ hy
    exact Finset.sum_eq_zero fun x _ => by simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem surfaceCodeZLog_dotProduct_xLog (m : ℕ) :
    surfaceCodeZLog m ⬝ᵥ surfaceCodeXLog m = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceCodeZLog,
    surfaceCodeXLog, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hammingNorm_surfaceCodeXLog (m : ℕ) :
    hammingNorm (surfaceCodeXLog m) = m + 1 := by
  rw [hammingNorm, Finset.card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceCodeXLog, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem surfaceCodeXLog_mem_C_Z_dual (m : ℕ) :
    surfaceCodeXLog m ∈ (surfaceCode m).C_Z.dual := by
  rw [← ofGenerator_surfaceCodeHZ, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact surfaceCodeHZ_mulVec_xLog m

theorem surfaceCodeZLog_mem_C_X_dual (m : ℕ) :
    surfaceCodeZLog m ∈ (surfaceCode m).C_X.dual := by
  rw [← ofGenerator_surfaceCodeHX, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact surfaceCodeHX_mulVec_zLog m

/-- **Logical `X` detection by `surfaceCodeZLog m`**: any `X`-type operator commuting with all
`Z`-checks (`surfaceCodeHZ m *ᵥ x = 0`) and anticommuting with `surfaceCodeZLog m`
(`surfaceCodeZLog m ⬝ᵥ x ≠ 0`) is a nontrivial `X`-logical operator of `surfaceCode m`, hence has
Hamming weight at least `m + 1`. -/
theorem surfaceCode_xDistance_of_zLog_dotProduct_ne_zero (m : ℕ) {x : SurfaceQubit m → F2}
    (hZ : surfaceCodeHZ m *ᵥ x = 0) (hL : surfaceCodeZLog m ⬝ᵥ x ≠ 0) :
    m + 1 ≤ hammingNorm x := by
  have hx_dual : x ∈ (surfaceCode m).C_Z.dual := by
    rw [← ofGenerator_surfaceCodeHZ, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hZ
  have hx_not : x ∉ (surfaceCode m).C_X := by
    intro hxC
    apply hL
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 (surfaceCodeZLog_mem_C_X_dual m) x hxC
  have hdist : (surfaceCode m).XDistGE (m + 1) := by
    rw [← CSSCode.le_xDistance_iff, xDistance_surfaceCode]
  by_contra hlt
  exact hx_not (hdist x hx_dual (Nat.lt_of_not_ge hlt))

/-! #### Concrete `T`-round phenomenological memory DEM on `surfaceCode m` -/

/-- The list of Pauli operators measured in the `(T + 1)`-round phenomenological `Z`-memory
experiment on `surfaceCode m`: `T + 1` full rounds of all CSS checks followed by the final
logical `Z` measurement `Pauli.ofZ (surfaceCodeZLog m)`. -/
def surfaceCodeMemoryPaulis (m T : ℕ) : List (Pauli (SurfaceQubit m)) :=
  (List.ofFn fun k : Fin ((T + 1) * surfaceNumChecks m) =>
    surfaceCodeChecks m
      ⟨k.val % surfaceNumChecks m,
        Nat.mod_lt _ (Nat.pos_of_ne_zero fun hr => Fin.elim0 (by simpa [hr] using k))⟩) ++
    [Pauli.ofZ (surfaceCodeZLog m)]

/-- Concrete flat stabilizer circuit for `T` noisy rounds plus `1` final ideal readout round of
`surfaceCode m` syndrome extraction and logical `Z` measurement (equal to
`cssRepeatMeasCircuit (surfaceCodeHX m) (surfaceCodeHZ m) (T + 1) ++ [.mpp (Pauli.ofZ zLog)]`). -/
def surfaceCodeMemoryCircuit (m T : ℕ) : FlatCircuit (SurfaceQubit m) :=
  (surfaceCodeMemoryPaulis m T).map CircuitInstr.mpp

theorem surfaceCodeMemoryCircuit_eq_append (m T : ℕ) :
    surfaceCodeMemoryCircuit m T =
      cssRepeatMeasCircuit (surfaceCodeHX m) (surfaceCodeHZ m) (T + 1) ++
        [.mpp (Pauli.ofZ (surfaceCodeZLog m))] := by
  simp [surfaceCodeMemoryCircuit, cssRepeatMeasCircuit, repeatMeasCircuit,
    surfaceCodeMemoryPaulis, surfaceCodeChecks]

@[simp] theorem length_surfaceCodeMemoryCircuit (m T : ℕ) :
    (surfaceCodeMemoryCircuit m T).length = (T + 1) * surfaceNumChecks m + 1 := by
  simp [surfaceCodeMemoryCircuit, surfaceCodeMemoryPaulis]

@[simp] theorem numMeas_surfaceCodeMemoryCircuit (m T : ℕ) :
    (surfaceCodeMemoryCircuit m T).numMeas = (T + 1) * surfaceNumChecks m + 1 := by
  rw [surfaceCodeMemoryCircuit, FlatCircuit.numMeas_map_mpp]
  simp [surfaceCodeMemoryPaulis]

@[simp] theorem cliffordPrefix_surfaceCodeMemoryCircuit (m T k : ℕ) :
    (surfaceCodeMemoryCircuit m T).cliffordPrefix k = 1 := by
  unfold surfaceCodeMemoryCircuit
  exact FlatCircuit.cliffordPrefix_map_mpp _ k

@[simp] theorem cliffordBetween_surfaceCodeMemoryCircuit (m T k₁ k₂ : ℕ) :
    (surfaceCodeMemoryCircuit m T).cliffordBetween k₁ k₂ = 1 := by
  unfold surfaceCodeMemoryCircuit
  exact FlatCircuit.cliffordBetween_map_mpp _ k₁ k₂

/-- Measurement index of check generator `i` in round `t : Fin (T + 1)` of
`surfaceCodeMemoryCircuit m T`. -/
def memCheckFin (m T : ℕ) (t : Fin (T + 1)) (i : Fin (surfaceNumChecks m)) :
    Fin (surfaceCodeMemoryCircuit m T).numMeas :=
  ⟨t.val * surfaceNumChecks m + i.val, by
    rw [numMeas_surfaceCodeMemoryCircuit]
    have hlt : t.val * surfaceNumChecks m + i.val < (T + 1) * surfaceNumChecks m := by
      calc t.val * surfaceNumChecks m + i.val
          < t.val * surfaceNumChecks m + surfaceNumChecks m := Nat.add_lt_add_left i.isLt _
        _ = (t.val + 1) * surfaceNumChecks m := (Nat.succ_mul _ _).symm
        _ ≤ (T + 1) * surfaceNumChecks m := Nat.mul_le_mul_right _ t.isLt
    omega⟩

/-- Measurement index of the final logical `Z` measurement in `surfaceCodeMemoryCircuit m T`. -/
def memObsFin (m T : ℕ) : Fin (surfaceCodeMemoryCircuit m T).numMeas :=
  ⟨(T + 1) * surfaceNumChecks m, by rw [numMeas_surfaceCodeMemoryCircuit]; omega⟩

theorem memCheckFin_ne_memObsFin (m T : ℕ) (t : Fin (T + 1)) (i : Fin (surfaceNumChecks m)) :
    memCheckFin m T t i ≠ memObsFin m T := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [memCheckFin, memObsFin] at hv
  have hlt : t.val * surfaceNumChecks m + i.val < (T + 1) * surfaceNumChecks m := by
    calc t.val * surfaceNumChecks m + i.val
        < t.val * surfaceNumChecks m + surfaceNumChecks m := Nat.add_lt_add_left i.isLt _
      _ = (t.val + 1) * surfaceNumChecks m := (Nat.succ_mul _ _).symm
      _ ≤ (T + 1) * surfaceNumChecks m := Nat.mul_le_mul_right _ t.isLt
  omega

theorem memCheckFin_inj (m T : ℕ) {t₁ t₂ : Fin (T + 1)} {i₁ i₂ : Fin (surfaceNumChecks m)} :
    memCheckFin m T t₁ i₁ = memCheckFin m T t₂ i₂ ↔ t₁ = t₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    have hval : t₁.val * surfaceNumChecks m + i₁.val = t₂.val * surfaceNumChecks m + i₂.val :=
      congrArg Fin.val h
    have hr : 0 < surfaceNumChecks m := Nat.zero_lt_of_lt i₁.isLt
    have hdiv : t₁.val = t₂.val := by
      have h1 := congrArg (· / surfaceNumChecks m) hval
      rw [Nat.mul_comm t₁.val _, Nat.mul_comm t₂.val _, Nat.mul_add_div hr, Nat.mul_add_div hr,
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, add_zero, add_zero] at h1
      exact h1
    have hmod : i₁.val = i₂.val := by
      have h1 := congrArg (· % surfaceNumChecks m) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1
      exact h1
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem measStep_memCheckFin (m T : ℕ) (t : Fin (T + 1)) (i : Fin (surfaceNumChecks m)) :
    ((surfaceCodeMemoryCircuit m T).measStep (memCheckFin m T t i)).val =
      t.val * surfaceNumChecks m + i.val := by
  unfold surfaceCodeMemoryCircuit
  exact FlatCircuit.measStep_map_mpp _ _

@[simp] theorem measStep_memObsFin (m T : ℕ) :
    ((surfaceCodeMemoryCircuit m T).measStep (memObsFin m T)).val =
      (T + 1) * surfaceNumChecks m := by
  unfold surfaceCodeMemoryCircuit
  exact FlatCircuit.measStep_map_mpp _ _

@[simp] theorem measPauli_memCheckFin (m T : ℕ) (t : Fin (T + 1)) (i : Fin (surfaceNumChecks m)) :
    (surfaceCodeMemoryCircuit m T).measPauli (memCheckFin m T t i) = surfaceCodeChecks m i := by
  have hlt : t.val * surfaceNumChecks m + i.val < (T + 1) * surfaceNumChecks m := by
    calc t.val * surfaceNumChecks m + i.val
        < t.val * surfaceNumChecks m + surfaceNumChecks m := Nat.add_lt_add_left i.isLt _
      _ = (t.val + 1) * surfaceNumChecks m := (Nat.succ_mul _ _).symm
      _ ≤ (T + 1) * surfaceNumChecks m := Nat.mul_le_mul_right _ t.isLt
  have h := FlatCircuit.measPauli_map_mpp (surfaceCodeMemoryPaulis m T) (memCheckFin m T t i)
  refine h.trans ?_
  simp only [memCheckFin, surfaceCodeMemoryPaulis]
  rw [List.getElem_append_left (by simp [hlt])]
  simp only [List.getElem_ofFn]
  congr 1
  ext
  simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem measPauli_memObsFin (m T : ℕ) :
    (surfaceCodeMemoryCircuit m T).measPauli (memObsFin m T) = Pauli.ofZ (surfaceCodeZLog m) := by
  have h := FlatCircuit.measPauli_map_mpp (surfaceCodeMemoryPaulis m T) (memObsFin m T)
  refine h.trans ?_
  simp only [memObsFin, surfaceCodeMemoryPaulis]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Boundary-closed detector and logical-observable specification for `surfaceCodeMemoryCircuit`:
* round `0` detectors `d(0, i) = m_{0, i}` compare initial stabilizers to `+1`,
* round `t ≥ 1` difference detectors `d(t, i) = m_{t, i} + m_{t - 1, i}`,
* the single logical observable is the final `Z̄` measurement `memObsFin m T`. -/
def surfaceCodeMemoryDetectors (m T : ℕ) :
    DetectorData (surfaceCodeMemoryCircuit m T) (Fin (T + 1) × Fin (surfaceNumChecks m)) Unit where
  det := Matrix.of fun p idx =>
    if p.1 = 0 then
      if idx = memCheckFin m T p.1 p.2 then 1 else 0
    else
      (if idx = memCheckFin m T p.1 p.2 then 1 else 0) +
        (if idx = memCheckFin m T ⟨p.1.val - 1, by omega⟩ p.2 then 1 else 0)
  obs := Matrix.of fun _ idx => if idx = memObsFin m T then 1 else 0

@[simp] theorem surfaceCodeMemoryDetectors_det_mulVec (m T : ℕ)
    (v : Fin (surfaceCodeMemoryCircuit m T).numMeas → F2)
    (t : Fin (T + 1)) (i : Fin (surfaceNumChecks m)) :
    ((surfaceCodeMemoryDetectors m T).det *ᵥ v) (t, i) =
      if t = 0 then
        v (memCheckFin m T t i)
      else
        v (memCheckFin m T t i) + v (memCheckFin m T ⟨t.val - 1, by omega⟩ i) := by
  by_cases ht : t = 0
  · simp [surfaceCodeMemoryDetectors, Matrix.mulVec, dotProduct, ht]
  · simp [surfaceCodeMemoryDetectors, Matrix.mulVec, dotProduct, ht, add_mul,
      Finset.sum_add_distrib]

@[simp] theorem surfaceCodeMemoryDetectors_obs_mulVec (m T : ℕ)
    (v : Fin (surfaceCodeMemoryCircuit m T).numMeas → F2) :
    ((surfaceCodeMemoryDetectors m T).obs *ᵥ v) () = v (memObsFin m T) := by
  simp [surfaceCodeMemoryDetectors, Matrix.mulVec, dotProduct]

/-- **Detector determinism on `surfaceCode m`**: every detector of `surfaceCodeMemoryDetectors m T`
is deterministic for `(surfaceCode m).toStabCode`. -/
theorem surfaceCodeMemoryDetectors_isDeterministic (m T : ℕ) :
    (surfaceCodeMemoryDetectors m T).IsDeterministic (surfaceCode m).toStabCode := by
  rintro ⟨t, i⟩
  rw [DeterministicCheck]
  by_cases ht : t = 0
  · have hbp : (surfaceCodeMemoryCircuit m T).backPropSymp
        ((surfaceCodeMemoryDetectors m T).det.row (t, i)) = (surfaceCodeChecks m i).toSymp := by
      simp [FlatCircuit.backPropSymp, surfaceCodeMemoryDetectors, Matrix.row, ht]
    rw [hbp]
    exact StabCode.toSymp_mem_hat (surfaceCodeChecks_mem_toStabCode m i)
  · have hbp : (surfaceCodeMemoryCircuit m T).backPropSymp
        ((surfaceCodeMemoryDetectors m T).det.row (t, i)) = 0 := by
      simp [FlatCircuit.backPropSymp, surfaceCodeMemoryDetectors, Matrix.row, ht, add_smul,
        Finset.sum_add_distrib, F2.vec_add_self]
    rw [hbp]
    exact (surfaceCode m).toStabCode.hat.zero_mem

/-- The logical observable of `surfaceCodeMemoryDetectors m T` back-propagates into the normalizer
of `(surfaceCode m).toStabCode`. -/
theorem surfaceCodeMemoryDetectors_obsInNormalizer (m T : ℕ) :
    (surfaceCodeMemoryDetectors m T).ObsInNormalizer (surfaceCode m).toStabCode := by
  intro _
  have hbp : (surfaceCodeMemoryCircuit m T).backPropSymp
      ((surfaceCodeMemoryDetectors m T).obs.row ()) =
      (Pauli.ofZ (surfaceCodeZLog m) : Pauli (SurfaceQubit m)).toSymp := by
    simp [FlatCircuit.backPropSymp, surfaceCodeMemoryDetectors, Matrix.row]
  rw [hbp, ← StabCode.mem_normalizer_iff_toSymp, CSSCode.mem_normalizer_toStabCode]
  exact ⟨(surfaceCode m).C_Z.dual.zero_mem, surfaceCodeZLog_mem_C_X_dual m⟩

/-- The step index `u.val * surfaceNumChecks m` immediately preceding round `u` of
`surfaceCodeMemoryCircuit m T`. -/
def memRoundStep (m T : ℕ) (u : Fin (T + 1)) :
    Fin ((surfaceCodeMemoryCircuit m T).length + 1) :=
  ⟨u.val * surfaceNumChecks m, by
    rw [length_surfaceCodeMemoryCircuit]
    have hle : u.val * surfaceNumChecks m ≤ (T + 1) * surfaceNumChecks m :=
      Nat.mul_le_mul_right _ u.isLt.le
    omega⟩

/-- Mechanism index type of `surfaceCodePhenomFaultModel m T`. -/
abbrev SurfacePhenomMech (m T : ℕ) :=
  (Fin (T + 1) × SurfaceQubit m × SinglePauliType) ⊕ (Fin T × Fin (surfaceNumChecks m))

instance instDecidableEqSurfacePhenomMech (m T : ℕ) : DecidableEq (SurfacePhenomMech m T) :=
  inferInstance

/-- Phenomenological fault model on `surfaceCodeMemoryCircuit m T`:
* `.inl (u, q, τ)`: single-qubit data Pauli error `τ ∈ {X, Z, Y}` on qubit `q` before round
  `u : Fin (T + 1)`;
* `.inr (t, i)`: classical measurement readout error flipping check `i` in noisy round `t : Fin T`
  (round `T` is the ideal final readout). -/
def surfaceCodePhenomFaultModel (m T : ℕ) : FaultModel (surfaceCodeMemoryCircuit m T) where
  Mech := SurfacePhenomMech m T
  fintypeMech := inferInstance
  decEqMech := instDecidableEqSurfacePhenomMech m T
  step := Sum.elim (fun p => memRoundStep m T p.1) (fun _ => 0)
  pauli := Sum.elim (fun p => p.2.2.toPauli p.2.1) (fun _ => 1)
  roFlip := Sum.elim (fun _ => 0) (fun p => Pi.single (memCheckFin m T p.1.castSucc p.2) 1)

/-- The concrete `T`-round phenomenological Detector Error Model for `surfaceCode m`. -/
def surfaceCodeAFTDem (m T : ℕ) :
    DistProblem (Fin (T + 1) × Fin (surfaceNumChecks m)) Unit
      (surfaceCodePhenomFaultModel m T).Mech :=
  dem (surfaceCodeMemoryCircuit m T) (surfaceCodeMemoryDetectors m T)
    (surfaceCodePhenomFaultModel m T)

/-- A data Pauli fault mechanism in `surfaceCodePhenomFaultModel m T`. -/
def surfaceCodeDataMech (m T : ℕ) (u : Fin (T + 1)) (q : SurfaceQubit m) (τ : SinglePauliType) :
    (surfaceCodePhenomFaultModel m T).Mech :=
  Sum.inl (u, q, τ)

/-- A classical measurement readout fault mechanism in `surfaceCodePhenomFaultModel m T`. -/
def surfaceCodeRoMech (m T : ℕ) (t : Fin T) (j : Fin (surfaceNumChecks m)) :
    (surfaceCodePhenomFaultModel m T).Mech :=
  Sum.inr (t, j)

theorem surfaceCodeMech_eq (m T : ℕ) (μ : (surfaceCodePhenomFaultModel m T).Mech) :
    (∃ u q τ, μ = surfaceCodeDataMech m T u q τ) ∨ (∃ t j, μ = surfaceCodeRoMech m T t j) := by
  rcases μ with ⟨u, q, τ⟩ | ⟨t, j⟩
  · exact Or.inl ⟨u, q, τ, rfl⟩
  · exact Or.inr ⟨t, j, rfl⟩

private theorem sum_surfacePhenomMech {α : Type*} [AddCommMonoid α] (m T : ℕ)
    (g : (surfaceCodePhenomFaultModel m T).Mech → α) :
    ∑ μ : (surfaceCodePhenomFaultModel m T).Mech, g μ =
      (∑ u : Fin (T + 1), ∑ q : SurfaceQubit m, ∑ τ : SinglePauliType,
          g (surfaceCodeDataMech m T u q τ)) +
        ∑ t : Fin T, ∑ j : Fin (surfaceNumChecks m), g (surfaceCodeRoMech m T t j) := by
  let g' : SurfacePhenomMech m T → α := g
  change ∑ μ : SurfacePhenomMech m T, g' μ = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Exact spacetime fault volume of `surfaceCodePhenomFaultModel m T`:
at most `(T + 1) * (4 * n - 1)`, matching Zhou et al.'s `M * B * T * (4 * n - k)` with
`M = 1, B = 1, k = 1`! -/
theorem card_surfaceCodePhenomFaultModel_le (m T : ℕ) :
    Fintype.card (surfaceCodePhenomFaultModel m T).Mech ≤
      (T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) := by
  have hcard3 : Fintype.card SinglePauliType = 3 := by decide
  have hmech :
      Fintype.card (surfaceCodePhenomFaultModel m T).Mech =
        (T + 1) * (((m + 1) ^ 2 + m ^ 2) * 3) + T * surfaceNumChecks m := by
    change Fintype.card (SurfacePhenomMech m T) = _
    simp only [SurfacePhenomMech, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard3]
    ring
  have hr : surfaceNumChecks m = ((m + 1) ^ 2 + m ^ 2) - 1 := by
    have h := surfaceNumChecks_add_one m
    rw [card_qubits_surfaceCode] at h
    omega
  rw [hmech, hr]
  have hpos : 1 ≤ (m + 1) ^ 2 + m ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc (T + 1) * (((m + 1) ^ 2 + m ^ 2) * 3) + T * (((m + 1) ^ 2 + m ^ 2) - 1)
      ≤ (T + 1) * (((m + 1) ^ 2 + m ^ 2) * 3) + (T + 1) * (((m + 1) ^ 2 + m ^ 2) - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ T)) _
    _ = (T + 1) * (((m + 1) ^ 2 + m ^ 2) * 3 + (((m + 1) ^ 2 + m ^ 2) - 1)) := by
        rw [Nat.mul_add]
    _ = (T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) := by
        congr 1; omega

/-- Exact check-matrix entry of `surfaceCodeAFTDem m T` on a data Pauli fault mechanism. -/
theorem surfaceCodeAFTDem_H_data (m T : ℕ) (u v : Fin (T + 1)) (q : SurfaceQubit m)
    (τ : SinglePauliType) (i : Fin (surfaceNumChecks m)) :
    (surfaceCodeAFTDem m T).H (v, i) (surfaceCodeDataMech m T u q τ) =
      if v = u then Pauli.syndrome (surfaceCodeChecks m) (τ.toPauli q) i else 0 := by
  rw [surfaceCodeAFTDem, dem_H_apply]
  change ((surfaceCodeMemoryDetectors m T).det *ᵥ
      ((surfaceCodeMemoryCircuit m T).pauliFlipVec (memRoundStep m T u) (τ.toPauli q) + 0))
      (v, i) = _
  rw [add_zero, surfaceCodeMemoryDetectors_det_mulVec]
  have hiff : ∀ k : ℕ, u.val * surfaceNumChecks m ≤ k * surfaceNumChecks m + i.val ↔
      u.val ≤ k := by
    intro k
    constructor
    · intro h
      by_contra hlt
      have hk : k + 1 ≤ u.val := by omega
      have h1 : k * surfaceNumChecks m + i.val < (k + 1) * surfaceNumChecks m := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left i.isLt _
      have h2 : (k + 1) * surfaceNumChecks m ≤ u.val * surfaceNumChecks m :=
        Nat.mul_le_mul_right _ hk
      omega
    · intro h
      exact le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  by_cases hv0 : v = 0
  · subst hv0
    simp only [↓reduceIte, FlatCircuit.pauliFlipVec, memRoundStep, measStep_memCheckFin,
      cliffordBetween_surfaceCodeMemoryCircuit, PauliAut.one_apply, measPauli_memCheckFin,
      Fin.val_zero]
    rw [if_congr (hiff 0) rfl rfl]
    by_cases hvu : (0 : Fin (T + 1)) = u
    · subst hvu
      simp [Pauli.syndrome_apply, Symp.form_comm]
    · have hu0 : ¬ u.val ≤ 0 := by
        intro hle
        exact hvu (Fin.ext (Nat.eq_zero_of_le_zero hle).symm)
      simp [hvu, hu0]
  · have hv_ne0 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
    simp only [hv0, ↓reduceIte, FlatCircuit.pauliFlipVec, memRoundStep, measStep_memCheckFin,
      cliffordBetween_surfaceCodeMemoryCircuit, PauliAut.one_apply, measPauli_memCheckFin]
    rw [if_congr (hiff v.val) rfl rfl, if_congr (hiff (v.val - 1)) rfl rfl]
    by_cases hvu : v = u
    · subst hvu
      have h2 : ¬ v.val ≤ v.val - 1 := by omega
      simp [h2, Pauli.syndrome_apply, Symp.form_comm]
    · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      by_cases hlt : v.val < u.val
      · have h1 : ¬ u.val ≤ v.val := by omega
        have h2 : ¬ u.val ≤ v.val - 1 := by omega
        simp [hvu, h1, h2]
      · have h1 : u.val ≤ v.val := by omega
        have h2 : u.val ≤ v.val - 1 := by omega
        simp [hvu, h1, h2, F2.add_self]

/-- Exact check-matrix entry of `surfaceCodeAFTDem m T` on a classical readout fault mechanism. -/
theorem surfaceCodeAFTDem_H_ro (m T : ℕ) (t : Fin T) (j i : Fin (surfaceNumChecks m))
    (v : Fin (T + 1)) :
    (surfaceCodeAFTDem m T).H (v, i) (surfaceCodeRoMech m T t j) =
      if i = j then
        (if v.val = t.val then 1 else 0) + (if v.val = t.val + 1 then 1 else 0)
      else 0 := by
  rw [surfaceCodeAFTDem, dem_H_apply]
  change ((surfaceCodeMemoryDetectors m T).det *ᵥ
      ((surfaceCodeMemoryCircuit m T).pauliFlipVec 0 1 +
        Pi.single (memCheckFin m T t.castSucc j) 1)) (v, i) = _
  rw [FlatCircuit.pauliFlipVec_one, zero_add, surfaceCodeMemoryDetectors_det_mulVec]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [↓reduceIte, Pi.single_apply, memCheckFin_inj, Fin.val_zero]
    by_cases hij : i = j
    · subst hij
      have hv_eq : ((0 : Fin (T + 1)) = t.castSucc) ↔ (0 = t.val) := by
        simp [Fin.ext_iff]
      by_cases ht0 : (0 : ℕ) = t.val
      · simp [hv_eq, ← ht0]
      · simp [hv_eq, ht0]
    · simp [hij]
  · have hv_ne0 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
    simp only [hv0, ↓reduceIte, Pi.single_apply, memCheckFin_inj]
    by_cases hij : i = j
    · subst hij
      have h1 : (v = t.castSucc) ↔ (v.val = t.val) := by simp [Fin.ext_iff]
      have h2 : ((⟨v.val - 1, by omega⟩ : Fin (T + 1)) = t.castSucc) ↔ (v.val = t.val + 1) := by
        simp only [Fin.ext_iff, Fin.val_castSucc]
        omega
      simp [h1, h2]
    · simp [hij]

/-- Exact observable-matrix entry of `surfaceCodeAFTDem m T` on a data Pauli fault mechanism. -/
theorem surfaceCodeAFTDem_L_data (m T : ℕ) (u : Fin (T + 1)) (q : SurfaceQubit m)
    (τ : SinglePauliType) :
    (surfaceCodeAFTDem m T).L () (surfaceCodeDataMech m T u q τ) =
      if τ = .X ∨ τ = .Y then surfaceCodeZLog m q else 0 := by
  rw [surfaceCodeAFTDem, dem_L_apply]
  change ((surfaceCodeMemoryDetectors m T).obs *ᵥ
      ((surfaceCodeMemoryCircuit m T).pauliFlipVec (memRoundStep m T u) (τ.toPauli q) + 0)) () = _
  rw [add_zero, surfaceCodeMemoryDetectors_obs_mulVec]
  simp only [FlatCircuit.pauliFlipVec, memRoundStep, measStep_memObsFin,
    cliffordBetween_surfaceCodeMemoryCircuit, PauliAut.one_apply, measPauli_memObsFin]
  have hle : u.val * surfaceNumChecks m ≤ (T + 1) * surfaceNumChecks m :=
    Nat.mul_le_mul_right _ u.isLt.le
  rw [ite_eq_left hle]
  cases τ with
  | X => simp [SinglePauliType.toPauli, GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ]
  | Z => simp [SinglePauliType.toPauli, GenPauli.Z_def, GenPauli.toSymp_ofZ]
  | Y =>
    simp [SinglePauliType.toPauli, Symp.form_apply, GenPauli.toSymp]

/-- Exact observable-matrix entry of `surfaceCodeAFTDem m T` on a readout fault mechanism is `0`. -/
theorem surfaceCodeAFTDem_L_ro (m T : ℕ) (t : Fin T) (j : Fin (surfaceNumChecks m)) :
    (surfaceCodeAFTDem m T).L () (surfaceCodeRoMech m T t j) = 0 := by
  rw [surfaceCodeAFTDem, dem_L_apply]
  change ((surfaceCodeMemoryDetectors m T).obs *ᵥ
      ((surfaceCodeMemoryCircuit m T).pauliFlipVec 0 1 +
        Pi.single (memCheckFin m T t.castSucc j) 1)) () = 0
  rw [FlatCircuit.pauliFlipVec_one, zero_add, surfaceCodeMemoryDetectors_obs_mulVec,
    Pi.single_apply, ite_eq_right (memCheckFin_ne_memObsFin m T t.castSucc j).symm]

/-- **Uniform row-weight bound (`≤ 14`)**: every detector row of `surfaceCodeAFTDem m T` touches at
most `14` fault mechanisms (independent of `m` and `T`). -/
theorem rowWeightLe_surfaceCodeAFTDem (m T : ℕ) :
    (surfaceCodeAFTDem m T).H.RowWeightLe 14 := by
  rintro ⟨v, i⟩
  let SData : Finset (surfaceCodePhenomFaultModel m T).Mech :=
    ((surfaceCodeChecks m i).support ×ˢ (Finset.univ : Finset SinglePauliType)).image
      fun p => surfaceCodeDataMech m T v p.1 p.2
  let SRo : Finset (surfaceCodePhenomFaultModel m T).Mech :=
    (Finset.univ.filter fun t : Fin T => v.val = t.val ∨ v.val = t.val + 1).image
      fun t => surfaceCodeRoMech m T t i
  have hsub :
      (Finset.univ.filter fun μ : (surfaceCodePhenomFaultModel m T).Mech =>
        (surfaceCodeAFTDem m T).H.row (v, i) μ ≠ 0) ⊆ SData ∪ SRo := by
    intro μ hμ
    have hne : (surfaceCodeAFTDem m T).H (v, i) μ ≠ 0 := (Finset.mem_filter.1 hμ).2
    rcases surfaceCodeMech_eq m T μ with ⟨u, q, τ, rfl⟩ | ⟨t, j, rfl⟩
    · rw [surfaceCodeAFTDem_H_data] at hne
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hne
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(q, τ), ?_, rfl⟩)
        refine Finset.mem_product.2 ⟨?_, Finset.mem_univ τ⟩
        by_contra hnot
        exact hne (τ.form_toPauli_eq_zero_of_notMem_support hnot)
      · simp [hvu] at hne
    · rw [surfaceCodeAFTDem_H_ro] at hne
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hne
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, ?_, rfl⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ t, ?_⟩
        by_contra hnor
        push Not at hnor
        simp [hnor.1, hnor.2] at hne
      · simp [hij] at hne
  have hSData : SData.card ≤ 12 := by
    have hcard3 : Fintype.card SinglePauliType = 3 := by decide
    calc SData.card
        ≤ ((surfaceCodeChecks m i).support ×ˢ (Finset.univ : Finset SinglePauliType)).card :=
          Finset.card_image_le
      _ = (surfaceCodeChecks m i).weight * 3 := by
          rw [Finset.card_product, Finset.card_univ, GenPauli.weight_eq_card_support, hcard3]
      _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 (weight_surfaceCodeChecks_le_four m i)
  have hSRo : SRo.card ≤ 2 := by
    have hsub2 :
        (Finset.univ.filter fun t : Fin T => v.val = t.val ∨ v.val = t.val + 1) ⊆
        (Finset.univ.filter fun t : Fin T => v.val = t.val) ∪
          (Finset.univ.filter fun t : Fin T => v.val = t.val + 1) := by
      intro t ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases (Finset.mem_filter.1 ht).2 with h | h
      · exact Or.inl ⟨Finset.mem_univ t, h⟩
      · exact Or.inr ⟨Finset.mem_univ t, h⟩
    have hc1 : (Finset.univ.filter fun t : Fin T => v.val = t.val).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        Fin.ext (by have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega)
    have hc2 : (Finset.univ.filter fun t : Fin T => v.val = t.val + 1).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        Fin.ext (by have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega)
    exact Finset.card_image_le.trans
      ((Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega)))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Uniform column-weight bound (`≤ 4`)**: every fault mechanism of `surfaceCodeAFTDem m T`
triggers at most `4` detectors (independent of `m` and `T`). -/
theorem colWeightLe_surfaceCodeAFTDem (m T : ℕ) :
    (surfaceCodeAFTDem m T).H.ColWeightLe 4 := by
  intro μ
  rcases surfaceCodeMech_eq m T μ with ⟨u, q, τ, rfl⟩ | ⟨t, j, rfl⟩
  · have hsub :
        (Finset.univ.filter fun d : Fin (T + 1) × Fin (surfaceNumChecks m) =>
          (surfaceCodeAFTDem m T).H.col (surfaceCodeDataMech m T u q τ) d ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin (surfaceNumChecks m) =>
          q ∈ (surfaceCodeChecks m i).support).image fun i => (u, i) := by
      intro ⟨v, i⟩ hd
      have hne : (surfaceCodeAFTDem m T).H (v, i) (surfaceCodeDataMech m T u q τ) ≠ 0 :=
        (Finset.mem_filter.1 hd).2
      rw [surfaceCodeAFTDem_H_data] at hne
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hne
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, rfl⟩
        by_contra hnot
        exact hne (τ.form_toPauli_eq_zero_of_notMem_support hnot)
      · simp [hvu] at hne
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_surfaceCodeChecks_support_le_four m q))
  · let S : Finset (Fin (T + 1) × Fin (surfaceNumChecks m)) :=
      {(t.castSucc, j), (t.succ, j)}
    have hsub :
        (Finset.univ.filter fun d : Fin (T + 1) × Fin (surfaceNumChecks m) =>
          (surfaceCodeAFTDem m T).H.col (surfaceCodeRoMech m T t j) d ≠ 0) ⊆ S := by
      intro ⟨v, i⟩ hd
      have hne : (surfaceCodeAFTDem m T).H (v, i) (surfaceCodeRoMech m T t j) ≠ 0 :=
        (Finset.mem_filter.1 hd).2
      rw [surfaceCodeAFTDem_H_ro] at hne
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hne
        by_cases h1 : v.val = t.val
        · have hv : v = t.castSucc := Fin.ext h1
          subst hv
          simp [S]
        · by_cases h2 : v.val = t.val + 1
          · have hv : v = t.succ := Fin.ext h2
            subst hv
            simp [S]
          · simp [h1, h2] at hne
      · simp [hij] at hne
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by decide))

/-- **Dimension-independent spacetime adjacency degree bound (`≤ 52`)**: every fault mechanism in
`surfaceCodeAFTDem m T` has degree at most `52` in the DEM adjacency graph, completely independent
of both the surface-code distance `m + 1` and the circuit depth `T`! -/
theorem degree_surfaceCodeAFTDem_le (m T : ℕ) (μ : (surfaceCodePhenomFaultModel m T).Mech) :
    ((surfaceCodeAFTDem m T).adjGraph.neighborFinset μ).card ≤ 52 := by
  have h := (surfaceCodeAFTDem m T).degree_adjGraph_le (rowWeightLe_surfaceCodeAFTDem m T)
    (colWeightLe_surfaceCodeAFTDem m T) μ
  exact h.trans (by decide)

/-- **Exact fault-distance lower bound**: every logical fault of `surfaceCodeAFTDem m T` has
Hamming weight at least `m + 1` (by telescoping cancellation of readout faults across time slices
and reducing to `xDistance_surfaceCode m`). -/
theorem distGE_surfaceCodeAFTDem (m T : ℕ) :
    (surfaceCodeAFTDem m T).DistGE (m + 1) := by
  intro f ⟨hH, hL⟩
  let xTot : SurfaceQubit m → F2 := fun q =>
    ∑ u : Fin (T + 1),
      (f (surfaceCodeDataMech m T u q .X) + f (surfaceCodeDataMech m T u q .Y))
  have hZ : surfaceCodeHZ m *ᵥ xTot = 0 := by
    funext j
    have hsum_det :
        ∑ v : Fin (T + 1), ((surfaceCodeAFTDem m T).H *ᵥ f) (v, Fin.natAdd (surfaceNumX m) j) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hH, Pi.zero_apply]
    have htele :
        ∑ v : Fin (T + 1), ((surfaceCodeAFTDem m T).H *ᵥ f) (v, Fin.natAdd (surfaceNumX m) j) =
          (surfaceCodeHZ m *ᵥ xTot) j := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [sum_surfacePhenomMech m T, Finset.sum_add_distrib]
      have hro_zero :
          ∑ v : Fin (T + 1),
            ∑ t : Fin T, ∑ j' : Fin (surfaceNumChecks m),
              (surfaceCodeAFTDem m T).H (v, Fin.natAdd (surfaceNumX m) j)
                  (surfaceCodeRoMech m T t j') *
                f (surfaceCodeRoMech m T t j') = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp only [surfaceCodeAFTDem_H_ro]
        by_cases hjj : Fin.natAdd (surfaceNumX m) j = j'
        · simp only [hjj, ↓reduceIte, add_mul, Finset.sum_add_distrib]
          have h1 :
              ∑ v : Fin (T + 1),
                  (if v.val = t.val then (1 : F2) else 0) * f (surfaceCodeRoMech m T t j') =
                f (surfaceCodeRoMech m T t j') := by
            rw [Finset.sum_eq_single t.castSucc]
            · simp
            · intro v _ hv
              have : v.val ≠ t.val := fun h => hv (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 :
              ∑ v : Fin (T + 1),
                  (if v.val = t.val + 1 then (1 : F2) else 0) * f (surfaceCodeRoMech m T t j') =
                f (surfaceCodeRoMech m T t j') := by
            rw [Finset.sum_eq_single t.succ]
            · simp
            · intro v _ hv
              have : v.val ≠ t.val + 1 := fun h => hv (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, F2.add_self]
        · simp [hjj]
      rw [hro_zero, add_zero]
      have hdata :
          ∑ v : Fin (T + 1),
            ∑ u : Fin (T + 1), ∑ q : SurfaceQubit m, ∑ τ : SinglePauliType,
              (surfaceCodeAFTDem m T).H (v, Fin.natAdd (surfaceNumX m) j)
                  (surfaceCodeDataMech m T u q τ) *
                f (surfaceCodeDataMech m T u q τ) =
          ∑ q : SurfaceQubit m, surfaceCodeHZ m j q * xTot q := by
        rw [Finset.sum_comm]
        have hstep1 :
            ∀ u : Fin (T + 1),
              ∑ v : Fin (T + 1), ∑ q : SurfaceQubit m, ∑ τ : SinglePauliType,
                (surfaceCodeAFTDem m T).H (v, Fin.natAdd (surfaceNumX m) j)
                    (surfaceCodeDataMech m T u q τ) *
                  f (surfaceCodeDataMech m T u q τ) =
              ∑ q : SurfaceQubit m,
                surfaceCodeHZ m j q *
                  (f (surfaceCodeDataMech m T u q .X) + f (surfaceCodeDataMech m T u q .Y)) := by
          intro u
          rw [Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun q _ => ?_
            have hτ :
                ∀ τ : SinglePauliType,
                  (surfaceCodeAFTDem m T).H (u, Fin.natAdd (surfaceNumX m) j)
                    (surfaceCodeDataMech m T u q τ) =
                  if τ = .X ∨ τ = .Y then surfaceCodeHZ m j q else 0 := by
              intro τ
              rw [surfaceCodeAFTDem_H_data, ite_eq_left rfl]
              cases τ with
              | X =>
                simp [Pauli.syndrome_apply, surfaceCodeChecks, SinglePauliType.toPauli,
                  GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Matrix.row]
              | Z =>
                simp [Pauli.syndrome_apply, surfaceCodeChecks, SinglePauliType.toPauli,
                  GenPauli.Z_def, GenPauli.toSymp_ofZ]
              | Y =>
                simp [Pauli.syndrome_apply, surfaceCodeChecks, SinglePauliType.toPauli,
                  Symp.form_apply, GenPauli.toSymp, Matrix.row]
            simp_rw [hτ]
            change ∑ τ ∈ ({SinglePauliType.X, SinglePauliType.Z, SinglePauliType.Y} :
                Finset SinglePauliType), _ = _
            simp [mul_add]
          · intro v _ hv
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun τ _ => ?_
            rw [surfaceCodeAFTDem_H_data, ite_eq_right hv, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [xTot, Finset.mul_sum]
      exact hdata
    rw [← htele, hsum_det, Pi.zero_apply]
  have hobs : surfaceCodeZLog m ⬝ᵥ xTot ≠ 0 := by
    have hL0 : ((surfaceCodeAFTDem m T).L *ᵥ f) () ≠ 0 := by
      intro h0
      exact hL (funext fun u => by cases u; exact h0)
    have hLeq : ((surfaceCodeAFTDem m T).L *ᵥ f) () = surfaceCodeZLog m ⬝ᵥ xTot := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_surfacePhenomMech m T]
      simp only [surfaceCodeAFTDem_L_ro, zero_mul, Finset.sum_const_zero, add_zero,
        surfaceCodeAFTDem_L_data]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [xTot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change ∑ τ ∈ ({SinglePauliType.X, SinglePauliType.Z, SinglePauliType.Y} :
          Finset SinglePauliType), _ = _
      simp [mul_add]
    rwa [← hLeq]
  have hx_ge : m + 1 ≤ hammingNorm xTot :=
    surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hZ hobs
  have hwt_le : hammingNorm xTot ≤ hammingNorm f := by
    rw [← F2.card_support, ← F2.card_support]
    let g : (surfaceCodePhenomFaultModel m T).Mech → SurfaceQubit m :=
      Sum.elim (fun p => p.2.1) (fun _ => Sum.inl (0, 0))
    refine Finset.card_le_card_of_surjOn g fun q hq => ?_
    have hne : xTot q ≠ 0 := F2.mem_support.1 (Finset.mem_coe.1 hq)
    have hex_u : ∃ u : Fin (T + 1),
        f (surfaceCodeDataMech m T u q .X) + f (surfaceCodeDataMech m T u q .Y) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun u _ => h u)
    obtain ⟨u, hu⟩ := hex_u
    by_cases hX : f (surfaceCodeDataMech m T u q .X) ≠ 0
    · exact ⟨surfaceCodeDataMech m T u q .X, Finset.mem_coe.2 (F2.mem_support.2 hX), rfl⟩
    · have hX0 : f (surfaceCodeDataMech m T u q .X) = 0 := not_not.1 hX
      rw [hX0, zero_add] at hu
      exact ⟨surfaceCodeDataMech m T u q .Y, Finset.mem_coe.2 (F2.mem_support.2 hu), rfl⟩
  exact hx_ge.trans hwt_le

/-- **Exact fault distance of `surfaceCodeAFTDem m T`**: `faultMinWt = m + 1` (proving the
distance bound is tight and the logical sector is genuinely non-vacuous!). -/
theorem faultMinWt_surfaceCodeAFTDem (m T : ℕ) :
    faultMinWt (surfaceCodeMemoryCircuit m T) (surfaceCodeMemoryDetectors m T)
      (surfaceCodePhenomFaultModel m T) = (m + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · let f : (surfaceCodePhenomFaultModel m T).Mech → F2 :=
      Sum.elim (fun p => if p.1 = 0 ∧ p.2.2 = .X then surfaceCodeXLog m p.2.1 else 0) 0
    have hf_data : ∀ u q τ, f (surfaceCodeDataMech m T u q τ) =
        if u = 0 ∧ τ = .X then surfaceCodeXLog m q else 0 := fun _ _ _ => rfl
    have hf_ro : ∀ t j, f (surfaceCodeRoMech m T t j) = 0 := fun _ _ => rfl
    have hfH : (surfaceCodeAFTDem m T).H *ᵥ f = 0 := by
      funext ⟨v, i⟩
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_surfacePhenomMech m T]
      simp only [hf_data, hf_ro, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (0 : Fin (T + 1))]
      · have hq :
            ∑ q : SurfaceQubit m, ∑ τ : SinglePauliType,
                (surfaceCodeAFTDem m T).H (v, i) (surfaceCodeDataMech m T 0 q τ) *
                  (if (0 : Fin (T + 1)) = 0 ∧ τ = .X then surfaceCodeXLog m q else 0) =
              if v = 0 then
                ∑ q : SurfaceQubit m,
                  Pauli.syndrome (surfaceCodeChecks m) (Pauli.X q) i * surfaceCodeXLog m q
              else 0 := by
          by_cases hv : v = 0
          · subst hv
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single SinglePauliType.X]
            · simp [surfaceCodeAFTDem_H_data, SinglePauliType.toPauli]
            · intro τ _ hτ; simp [hτ]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun τ _ => ?_
            simp [surfaceCodeAFTDem_H_data, hv]
        rw [hq]
        split_ifs
        · refine Fin.addCases (fun iX => ?_) (fun iZ => ?_) i
          · refine Finset.sum_eq_zero fun q _ => ?_
            simp [Pauli.syndrome_apply, surfaceCodeChecks, GenPauli.X_def, GenPauli.toSymp_ofX]
          · have hsyn :
                ∑ q : SurfaceQubit m,
                    Pauli.syndrome (surfaceCodeChecks m) (Pauli.X q)
                      (Fin.natAdd (surfaceNumX m) iZ) * surfaceCodeXLog m q =
                  (surfaceCodeHZ m *ᵥ surfaceCodeXLog m) iZ := by
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp [Pauli.syndrome_apply, surfaceCodeChecks, GenPauli.X_def,
                GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Matrix.row]
            rw [hsyn, surfaceCodeHZ_mulVec_xLog, Pi.zero_apply, Pi.zero_apply]
        · rfl
      · intro u _ hu
        exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun τ _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfL : (surfaceCodeAFTDem m T).L *ᵥ f ≠ 0 := by
      intro h0
      have h1 := congrFun h0 ()
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
      rw [sum_surfacePhenomMech m T] at h1
      simp only [hf_data, hf_ro, mul_zero, Finset.sum_const_zero, add_zero] at h1
      rw [Finset.sum_eq_single (0 : Fin (T + 1))] at h1
      · have hq :
            ∑ q : SurfaceQubit m, ∑ τ : SinglePauliType,
                (surfaceCodeAFTDem m T).L () (surfaceCodeDataMech m T 0 q τ) *
                  (if (0 : Fin (T + 1)) = 0 ∧ τ = .X then surfaceCodeXLog m q else 0) =
              surfaceCodeZLog m ⬝ᵥ surfaceCodeXLog m := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single SinglePauliType.X]
          · simp [surfaceCodeAFTDem_L_data]
          · intro τ _ hτ; simp [hτ]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hq, surfaceCodeZLog_dotProduct_xLog] at h1
        exact one_ne_zero h1
      · intro u _ hu
        exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun τ _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfwt : hammingNorm f = m + 1 := by
      rw [← hammingNorm_surfaceCodeXLog m, hammingNorm, Finset.card_filter,
        hammingNorm, Finset.card_filter, sum_surfacePhenomMech m T]
      simp only [hf_data, hf_ro, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single (0 : Fin (T + 1))]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single SinglePauliType.X]
        · simp
        · intro τ _ hτ; simp [hτ]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun τ _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc faultMinWt (surfaceCodeMemoryCircuit m T) (surfaceCodeMemoryDetectors m T)
            (surfaceCodePhenomFaultModel m T)
        ≤ (hammingNorm f : ℕ∞) := faultMinWt_le_of_isLogical ⟨hfH, hfL⟩
      _ = (m + 1 : ℕ) := by rw [hfwt]
  · rw [le_faultMinWt_iff]
    exact distGE_surfaceCodeAFTDem m T

/-- Certified sharp `AFTModel` witness for the unrotated surface code `surfaceCode m` over `T`
noisy syndrome rounds (`Δ = 52`, `d = m + 1`, `t = 1`, `V = (T + 1) * (4 * n - 1)`). -/
def surfaceCodeAFTModel (m T : ℕ) :
    AFTModel (Fin (T + 1) × Fin (surfaceNumChecks m)) Unit
      (surfaceCodePhenomFaultModel m T).Mech where
  problem := surfaceCodeAFTDem m T
  d := m + 1
  hd_pos := Nat.succ_pos m
  t := 1
  ht_pos := by decide
  dist_spread := fun f hf => by simpa using distGE_surfaceCodeAFTDem m T f hf
  Δ := 52
  hΔ_pos := by decide
  degree_le := degree_surfaceCodeAFTDem_le m T
  V := (T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1)
  card_le := card_surfaceCodePhenomFaultModel_le m T

@[simp] theorem surfaceCodeAFTModel_effDist (m T : ℕ) :
    (surfaceCodeAFTModel m T).effDist = m + 1 := by
  simp [surfaceCodeAFTModel, AFTModel.effDist]

@[simp] theorem surfaceCodeAFTModel_threshold (m T : ℕ) :
    (surfaceCodeAFTModel m T).threshold = ((104 * Real.exp 1) ^ 2)⁻¹ := by
  simp only [surfaceCodeAFTModel, AFTModel.threshold]
  congr 2
  push_cast
  ring

/-- **Certified sharp AFT threshold theorem on `surfaceCode m`**: for any `m, T : ℕ`, any
cluster-halving (in particular minimum-weight) decoder on `surfaceCodeAFTDem m T`, and any local
stochastic noise of rate `0 ≤ p < (104 * e)⁻²`, the logical failure probability is exponentially
suppressed in the exact code distance `m + 1`. -/
theorem surfaceCode_aft_threshold (m T : ℕ)
    {dec : Decoder (surfaceCodeAFTDem m T)} (hdec : dec.IsClusterHalving)
    {w : Finset (surfaceCodePhenomFaultModel m T).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((104 * Real.exp 1) ^ 2)⁻¹) :
    ∑ Φ with (surfaceCodeAFTDem m T).L *ᵥ
        (F2.indicator Φ + dec.decode ((surfaceCodeAFTDem m T).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (((T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
        (104 * Real.exp 1 * Real.sqrt p) ^ (m + 1) /
        (1 - 104 * Real.exp 1 * Real.sqrt p) := by
  have h := (surfaceCodeAFTModel m T).prob_logicalFail_le_vol hdec hw hp0
    (by rwa [surfaceCodeAFTModel_threshold])
  rw [(surfaceCodeAFTModel m T).sqrt_div_threshold hp0, surfaceCodeAFTModel_effDist] at h
  have h1 : Real.exp 1 * ((surfaceCodeAFTModel m T).Δ : ℝ) = 52 * Real.exp 1 := by
    simp only [surfaceCodeAFTModel]; push_cast; ring
  have h2 : 2 * Real.exp 1 * ((surfaceCodeAFTModel m T).Δ : ℝ) * Real.sqrt p =
      104 * Real.exp 1 * Real.sqrt p := by
    simp only [surfaceCodeAFTModel]; push_cast; ring
  rw [h1, h2] at h
  exact h

/-- **Certified non-vacuous Zhou et al. SI Theorem 10 / 11 witness on `surfaceCode m`**:
instantiating `zhou_si_theorem_10` directly on `surfaceCodeAFTDem m T` with `c = 4, r = 4, t = 1`,
`p₀ = (1536 * e)⁻²`, `n = (m + 1)^2 + m^2`, `k = 1`, and `d = m + 1` gives the exact printed
exponential bound for all `0 ≤ p < (121 / 144) * (1536 * e)⁻²`. -/
theorem surfaceCode_zhou_theorem_10 (m T : ℕ)
    {dec : Decoder (surfaceCodeAFTDem m T)} (hdec : dec.IsClusterHalving)
    {w : Finset (surfaceCodePhenomFaultModel m T).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * ((1536 * Real.exp 1) ^ 2)⁻¹) :
    ∑ Φ with (surfaceCodeAFTDem m T).L *ᵥ
        (F2.indicator Φ + dec.decode ((surfaceCodeAFTDem m T).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (((T + 1 : ℕ) : ℝ) * (4 * (((m + 1) ^ 2 + m ^ 2 : ℕ) : ℝ) - 1)) / (64 * Real.exp 1) *
        (p / ((1536 * Real.exp 1) ^ 2)⁻¹) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hkn : 1 ≤ 4 * ((m + 1) ^ 2 + m ^ 2) := by
    have : 1 ≤ (m + 1) ^ 2 + m ^ 2 := Nat.succ_le_of_lt (by positivity)
    omega
  have hdeg : ∀ μ : (surfaceCodePhenomFaultModel m T).Mech,
      ((surfaceCodeAFTDem m T).adjGraph.neighborFinset μ).card ≤ 48 * 4 * 4 := fun μ =>
    (degree_surfaceCodeAFTDem_le m T μ).trans (by decide)
  have hspread : ∀ f, (surfaceCodeAFTDem m T).IsLogical f → m + 1 ≤ 1 * hammingNorm f :=
    fun f hf => by simpa using distGE_surfaceCodeAFTDem m T f hf
  have hvol : Fintype.card (surfaceCodePhenomFaultModel m T).Mech ≤
      1 * 1 * (T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) := by
    simpa using card_surfaceCodePhenomFaultModel_le m T
  have h := zhou_si_theorem_10 (surfaceCodeAFTDem m T) (M_sub := 1) (B := 1) (T := T + 1)
    (n := (m + 1) ^ 2 + m ^ 2) (k := 1) (c := 4) (r := 4) (d := m + 1) (t := 1)
    (by decide) (by decide) (Nat.succ_pos m) (by decide) hkn hdeg hspread hvol hdec hw hp0
    (by rwa [zhouThreshold_four_four])
  rw [zhouThreshold_four_four] at h
  have hnum : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) *
      (4 * (((m + 1) ^ 2 + m ^ 2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
      ((T + 1 : ℕ) : ℝ) * (4 * (((m + 1) ^ 2 + m ^ 2 : ℕ) : ℝ) - 1) := by push_cast; ring
  have hden : (4 : ℝ) * Real.exp 1 * ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) = 64 * Real.exp 1 := by
    push_cast; ring
  have hexp : (((m + 1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ))) = ((m + 1 : ℕ) : ℝ) / 2 := by
    push_cast; ring
  rwa [hnum, hden, hexp] at h

/-- **Asymptotic AFT exponential suppression on `surfaceCode m`**: for any polynomially growing
circuit depth `T(m) + 1 ≤ C_T * (m + 1) ^ b` (covering both constant-depth AFT `b = 0` and
`O(d)`-depth memory `b = 1`) and any fixed physical rate `0 ≤ p < (104 * e)⁻²`, the surface-code
AFT logical failure bound tends to `0` as `m → ∞`. -/
theorem surfaceCode_aft_tendsto_zero {C_T : ℝ} {b : ℕ} {T : ℕ → ℕ} {p : ℝ}
    (hCT : 0 ≤ C_T) (hT : ∀ m, ((T m + 1 : ℕ) : ℝ) ≤ C_T * ((m + 1 : ℕ) : ℝ) ^ b)
    (hp0 : 0 ≤ p) (hp : p < ((104 * Real.exp 1) ^ 2)⁻¹) :
    Filter.Tendsto
      (fun m : ℕ =>
        (((T m + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
          (104 * Real.exp 1 * Real.sqrt p) ^ (m + 1) /
          (1 - 104 * Real.exp 1 * Real.sqrt p))
      Filter.atTop (nhds 0) := by
  have hr1 : 2 * Real.exp 1 * ((52 : ℕ) : ℝ) * Real.sqrt p < 1 :=
    two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (by decide) hp0 (by
      have heq : (2 * Real.exp 1 * ((52 : ℕ) : ℝ)) ^ 2 = (104 * Real.exp 1) ^ 2 := by
        push_cast; ring
      rwa [heq])
  have h104 : 2 * Real.exp 1 * ((52 : ℕ) : ℝ) * Real.sqrt p =
      104 * Real.exp 1 * Real.sqrt p := by push_cast; ring
  have h52 : Real.exp 1 * ((52 : ℕ) : ℝ) = 52 * Real.exp 1 := by push_cast; ring
  have hmain := tendsto_zero_of_poly_in_dist (Δ := 52) (a := b + 2) (A := 8 * C_T)
    (r := 104 * Real.exp 1 * Real.sqrt p)
    (V := fun m => (((T m + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ))
    (d_eff := fun m => m + 1) (by decide) (by positivity) (h104 ▸ hr1)
    (fun m => Nat.cast_nonneg _)
    (fun m => by
      have h4n : ((4 * ((m + 1) ^ 2 + m ^ 2) - 1 : ℕ) : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : 4 * ((m + 1) ^ 2 + m ^ 2) - 1 ≤ 8 * (m + 1) ^ 2 := by
          have : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
          omega
        exact_mod_cast hnat
      rw [Nat.cast_mul]
      calc ((T m + 1 : ℕ) : ℝ) * ((4 * ((m + 1) ^ 2 + m ^ 2) - 1 : ℕ) : ℝ)
          ≤ (C_T * ((m + 1 : ℕ) : ℝ) ^ b) * (8 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (hT m) h4n (Nat.cast_nonneg _) (by positivity)
        _ = 8 * C_T * ((m + 1 : ℕ) : ℝ) ^ (b + 2) := by rw [pow_add]; ring)
    (Filter.tendsto_add_atTop_nat 1)
  simpa only [h52] using hmain

end SurfaceCodeInstantiation

/-! ### Part 4: Heralded-erasure AFT extension -/

section ErasureAFT

namespace AFTModel

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]

/-- The pure heralded-erasure Peierls threshold rate `p_E₀ = (e * Δ)⁻¹` of an AFT model. -/
noncomputable def erasureThreshold (M : AFTModel Con Obs ι) : ℝ :=
  (Real.exp 1 * (M.Δ : ℝ))⁻¹

theorem erasureThreshold_pos (M : AFTModel Con Obs ι) : 0 < M.erasureThreshold := by
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  unfold erasureThreshold
  positivity

/-- The pure heralded-erasure threshold `(e * Δ)⁻¹` strictly dominates the pure Pauli threshold
`(2 * e * Δ)⁻²` for every AFT model (`Δ ≥ 1`). -/
theorem threshold_lt_erasureThreshold (M : AFTModel Con Obs ι) :
    M.threshold < M.erasureThreshold := by
  unfold threshold erasureThreshold
  have hΔ : (1 : ℝ) ≤ M.Δ := by exact_mod_cast M.hΔ_pos
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hpos : 0 < Real.exp 1 * (M.Δ : ℝ) := by positivity
  have hge1 : (1 : ℝ) ≤ Real.exp 1 * (M.Δ : ℝ) := by nlinarith
  rw [inv_lt_inv₀ (by positivity) hpos]
  have hsq : (2 * Real.exp 1 * (M.Δ : ℝ)) ^ 2 = 4 * (Real.exp 1 * (M.Δ : ℝ)) ^ 2 := by ring
  rw [hsq]
  nlinarith

/-- **Heralded-erasure AFT logical-cluster witness**: if an erasure-cluster-halving decoder fails
logically on an error `f` compatible with erasure set `E` and unheralded Pauli fault set `F`
(`supp f \ E ⊆ F`), then `M.problem.adjGraph` contains a connected cluster `C` of size at least
`M.effDist` (hence `M.d ≤ M.t * C.card`) satisfying `|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|`. -/
theorem exists_erasureHalfFaulty_cluster_of_fail (M : AFTModel Con Obs ι)
    {dec : ErasureDecoder M.problem} (hdec : dec.IsClusterHalving)
    {E F : Finset ι} {f : ι → F2} (hcompat : F2.support f \ E ⊆ F)
    (hfail : M.problem.L *ᵥ (f + dec.decode E (M.problem.H *ᵥ f)) ≠ 0) :
    ∃ C : Finset ι,
      M.effDist ≤ C.card ∧ M.d ≤ M.t * C.card ∧
      M.problem.adjGraph.IsConnectedFinset C ∧
      C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card := by
  obtain ⟨C, hdC, hconn, hhalf⟩ :=
    hdec.exists_erasureHalfFaulty_cluster_of_fail M.distGE_effDist hcompat hfail
  exact ⟨C, hdC, M.le_t_mul_effDist.trans (Nat.mul_le_mul_left M.t hdC), hconn, hhalf⟩

/-- **Joint Heralded-Erasure + Pauli AFT Threshold Theorem**: under joint local stochastic
erasure–Pauli noise with rates `(pE, pP)` satisfying `e * Δ * (pE + 2 * √pP) < 1`, any
erasure-cluster-halving decoder fails logically with probability at most
`(|ι| / (e * Δ)) * (e * Δ * (pE + 2 * √pP)) ^ d_eff / (1 - e * Δ * (pE + 2 * √pP))`. -/
theorem prob_logicalFail_erasure_le (M : AFTModel Con Obs ι)
    {dec : ErasureDecoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (hw : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        M.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (M.problem.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
        (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  hdec.prob_logicalFail_le M.degree_le M.hΔ_pos M.distGE_effDist M.effDist_pos hw hr

/-- Erasure-aware minimum-weight decoder specialization of `prob_logicalFail_erasure_le`. -/
theorem prob_logicalFail_erasure_le_of_isMinWeight (M : AFTModel Con Obs ι)
    {dec : ErasureDecoder M.problem} (hmin : dec.IsMinWeight)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (hw : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        M.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (M.problem.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
        (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  M.prob_logicalFail_erasure_le hmin.isClusterHalving hw hr

/-- Volume-bounded form of `prob_logicalFail_erasure_le` using `Fintype.card ι ≤ M.V`. -/
theorem prob_logicalFail_erasure_le_vol (M : AFTModel Con Obs ι)
    {dec : ErasureDecoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (hw : IsLocalStochastic w (erasurePauliRate pE pP))
    (hpE0 : 0 ≤ pE) (hr : Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        M.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (M.problem.H *ᵥ f)) ≠ 0, w Φ ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
        (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  have h1 := M.prob_logicalFail_erasure_le hdec hw hr
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  have hq0 : 0 ≤ Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP) := by positivity
  have hfac : 0 ≤ (Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
      (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
    div_nonneg (pow_nonneg hq0 _) (sub_pos.2 hr).le
  have hcard : (Fintype.card ι : ℝ) ≤ (M.V : ℝ) := by exact_mod_cast M.card_le
  have hdiv : (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) :=
    div_le_div_of_nonneg_right hcard (by positivity)
  calc ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          M.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (M.problem.H *ᵥ f)) ≠ 0, w Φ
      ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
            (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP))) := by
        simpa [mul_div_assoc] using h1
    _ ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
            (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP))) :=
        mul_le_mul_of_nonneg_right hdiv hfac
    _ = (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          (Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ M.effDist /
          (1 - Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
        rw [mul_div_assoc]

/-- **Pure heralded-erasure AFT specialization (`pP = 0`)**: whenever `pE < (e * Δ)⁻¹` (no
unheralded Pauli noise), logical failure probability decays as `(e * Δ * pE) ^ d_eff`. -/
theorem prob_logicalFail_pureErasure_le (M : AFTModel Con Obs ι)
    {dec : ErasureDecoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset (Bool × ι) → ℝ} {pE : ℝ}
    (hw : IsLocalStochastic w (erasurePauliRate pE 0))
    (hpE : pE < M.erasureThreshold) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        M.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (M.problem.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
        (Real.exp 1 * (M.Δ : ℝ) * pE) ^ M.effDist /
        (1 - Real.exp 1 * (M.Δ : ℝ) * pE) := by
  have hΔ : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
  have hpos : 0 < Real.exp 1 * (M.Δ : ℝ) := by positivity
  have hr : Real.exp 1 * (M.Δ : ℝ) * (pE + 2 * Real.sqrt 0) < 1 := by
    rw [Real.sqrt_zero, mul_zero, add_zero]
    have hmul := mul_lt_mul_of_pos_left hpE hpos
    rwa [erasureThreshold, mul_inv_cancel₀ hpos.ne'] at hmul
  have h := M.prob_logicalFail_erasure_le hdec hw hr
  simpa only [Real.sqrt_zero, mul_zero, add_zero] using h

end AFTModel

/-- **Asymptotic heralded-erasure AFT decay (`AFT.tendsto_zero_erasure`)**: for any family of
models with fixed bounded degree `Δ ≥ 1`, linearly growing effective distance `m / t ≤ d_eff m`
(`0 < t`), polynomial spacetime volume `0 ≤ V m ≤ A * m ^ a`, and joint erasure–Pauli rates
`0 ≤ pE`, `e * Δ * (pE + 2 * √pP) < 1`, the heralded-erasure AFT bound tends to `0` as `m → ∞`. -/
theorem tendsto_zero_erasure {Δ t a : ℕ} {A pE pP : ℝ}
    {V : ℕ → ℝ} {d_eff : ℕ → ℕ}
    (hΔ : 1 ≤ Δ) (ht : 0 < t) (hA : 0 ≤ A) (hpE0 : 0 ≤ pE)
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1)
    (hV0 : ∀ m, 0 ≤ V m) (hV : ∀ m, V m ≤ A * (m : ℝ) ^ a)
    (hd : ∀ m, m / t ≤ d_eff m) :
    Filter.Tendsto
      (fun m : ℕ =>
        V m / (Real.exp 1 * (Δ : ℝ)) *
          (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d_eff m /
          (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)))
      Filter.atTop (nhds 0) := by
  set r : ℝ := Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hden : 0 < Real.exp 1 * (Δ : ℝ) := by positivity
  have hr0 : 0 ≤ r := by positivity
  have h1r : 0 < 1 - r := sub_pos.2 hr
  have hdiv_tendsto : Filter.Tendsto (fun m : ℕ => m / t) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * t, fun m hm => (Nat.le_div_iff_mul_le ht).2 hm⟩
  have hbase : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ a * r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one a hr0 hr
  have htop : Filter.Tendsto
      (fun m : ℕ =>
        (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r))) *
          (((m / t : ℕ) : ℝ) ^ a * r ^ (m / t)))
      Filter.atTop (nhds 0) := by
    simpa using (hbase.comp hdiv_tendsto).const_mul
      (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r)))
  refine squeeze_zero' ?_ ?_ htop
  · exact Filter.Eventually.of_forall fun m =>
      div_nonneg (mul_nonneg (div_nonneg (hV0 m) hden.le) (pow_nonneg hr0 _)) h1r.le
  · refine Filter.eventually_atTop.2 ⟨t, fun m hm => ?_⟩
    have hk1 : 1 ≤ m / t := Nat.div_pos hm ht
    have hmlt : m ≤ 2 * t * (m / t) := by
      have hlt := Nat.lt_mul_div_succ m ht
      have : m / t + 1 ≤ 2 * (m / t) := by omega
      calc m ≤ t * (m / t + 1) := hlt.le
        _ ≤ t * (2 * (m / t)) := Nat.mul_le_mul_left t this
        _ = 2 * t * (m / t) := by ring
    have hm_cast : (m : ℝ) ≤ (2 * (t : ℝ)) * ((m / t : ℕ) : ℝ) := by exact_mod_cast hmlt
    have hpow_m : (m : ℝ) ^ a ≤ (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_cast a
    have hVm : V m ≤ A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by
      calc V m ≤ A * (m : ℝ) ^ a := hV m
        _ ≤ A * ((2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left hpow_m hA
        _ = A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a := by ring
    have hpow_r : r ^ d_eff m ≤ r ^ (m / t) := pow_le_pow_of_le_one hr0 hr.le (hd m)
    have hrew :
        (A * (2 * (t : ℝ)) ^ a / (Real.exp 1 * (Δ : ℝ) * (1 - r))) *
            (((m / t : ℕ) : ℝ) ^ a * r ^ (m / t)) =
          (A * (2 * (t : ℝ)) ^ a * ((m / t : ℕ) : ℝ) ^ a) / (Real.exp 1 * (Δ : ℝ)) *
            r ^ (m / t) / (1 - r) := by
      field_simp [hden.ne', h1r.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ h1r.le
    exact mul_le_mul (div_le_div_of_nonneg_right hVm hden.le) hpow_r
      (pow_nonneg hr0 _) (div_nonneg (by positivity) hden.le)

/-- **Certified heralded-erasure AFT threshold on `surfaceCode m`**: for any `m, T : ℕ`, any
erasure-cluster-halving (in particular erasure-aware minimum-weight) decoder on
`surfaceCodeAFTDem m T`, and any joint local stochastic erasure–Pauli noise with `0 ≤ pE` and
`52 * e * (pE + 2 * √pP) < 1`, logical failure is exponentially suppressed in `m + 1`. -/
theorem surfaceCode_aft_erasure_threshold (m T : ℕ)
    {dec : ErasureDecoder (surfaceCodeAFTDem m T)} (hdec : dec.IsClusterHalving)
    {w : Finset (Bool × (surfaceCodePhenomFaultModel m T).Mech) → ℝ} {pE pP : ℝ}
    (hw : IsLocalStochastic w (erasurePauliRate pE pP))
    (hpE0 : 0 ≤ pE) (hr : 52 * Real.exp 1 * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : (surfaceCodePhenomFaultModel m T).Mech → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        (surfaceCodeAFTDem m T).L *ᵥ
          (f + dec.decode (erasureSet Φ) ((surfaceCodeAFTDem m T).H *ᵥ f)) ≠ 0, w Φ ≤
      (((T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
        (52 * Real.exp 1 * (pE + 2 * Real.sqrt pP)) ^ (m + 1) /
        (1 - 52 * Real.exp 1 * (pE + 2 * Real.sqrt pP)) := by
  have h52 : Real.exp 1 * ((surfaceCodeAFTModel m T).Δ : ℝ) = 52 * Real.exp 1 := by
    simp only [surfaceCodeAFTModel]; push_cast; ring
  have h := (surfaceCodeAFTModel m T).prob_logicalFail_erasure_le_vol hdec hw hpE0
    (by rwa [h52])
  rw [h52, surfaceCodeAFTModel_effDist] at h
  exact h

/-- **Asymptotic heralded-erasure exponential suppression on `surfaceCode m`**: for any
polynomially growing depth `T(m) + 1 ≤ C_T * (m + 1) ^ b` and fixed rates `0 ≤ pE`,
`52 * e * (pE + 2 * √pP) < 1`, the heralded-erasure AFT bound tends to `0` as `m → ∞`. -/
theorem surfaceCode_aft_erasure_tendsto_zero {C_T : ℝ} {b : ℕ} {T : ℕ → ℕ} {pE pP : ℝ}
    (hCT : 0 ≤ C_T) (hT : ∀ m, ((T m + 1 : ℕ) : ℝ) ≤ C_T * ((m + 1 : ℕ) : ℝ) ^ b)
    (hpE0 : 0 ≤ pE) (hr : 52 * Real.exp 1 * (pE + 2 * Real.sqrt pP) < 1) :
    Filter.Tendsto
      (fun m : ℕ =>
        (((T m + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
          (52 * Real.exp 1 * (pE + 2 * Real.sqrt pP)) ^ (m + 1) /
          (1 - 52 * Real.exp 1 * (pE + 2 * Real.sqrt pP)))
      Filter.atTop (nhds 0) := by
  have h52 : Real.exp 1 * ((52 : ℕ) : ℝ) = 52 * Real.exp 1 := by push_cast; ring
  have hmain := tendsto_zero_of_poly_in_dist (Δ := 52) (a := b + 2) (A := 8 * C_T)
    (r := 52 * Real.exp 1 * (pE + 2 * Real.sqrt pP))
    (V := fun m => (((T m + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ))
    (d_eff := fun m => m + 1) (by decide) (by positivity) hr
    (fun m => Nat.cast_nonneg _)
    (fun m => by
      have h4n : ((4 * ((m + 1) ^ 2 + m ^ 2) - 1 : ℕ) : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : 4 * ((m + 1) ^ 2 + m ^ 2) - 1 ≤ 8 * (m + 1) ^ 2 := by
          have : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
          omega
        exact_mod_cast hnat
      rw [Nat.cast_mul]
      calc ((T m + 1 : ℕ) : ℝ) * ((4 * ((m + 1) ^ 2 + m ^ 2) - 1 : ℕ) : ℝ)
          ≤ (C_T * ((m + 1 : ℕ) : ℝ) ^ b) * (8 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (hT m) h4n (Nat.cast_nonneg _) (by positivity)
        _ = 8 * C_T * ((m + 1 : ℕ) : ℝ) ^ (b + 2) := by rw [pow_add]; ring)
    (Filter.tendsto_add_atTop_nat 1)
  simpa only [h52] using hmain

end ErasureAFT

end AFT
