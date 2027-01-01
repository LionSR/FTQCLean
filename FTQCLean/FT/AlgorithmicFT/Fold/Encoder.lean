/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.JointLayers
import FTQCLean.FT.Transversal.CliffordPower
import FTQCLean.Stabilizer.CSSLogical

/-!
# Fold `H` and fold `S` act on the surface-code space as logical `H` and `S`

Zhou et al., arXiv:2406.17653v2, surface-code realization (fold-transversal gates): on `B`
blocks of the unrotated surface code `surfaceCode m`, the gate lists of fold `H` and of fold `S`
(with `S` on the diagonal of the first sublattice and `S†` on the diagonal of the second,
`AFT.surfaceFoldCode`) map the code space onto itself, and on the encoded qubits they act as the
Hadamard gate and the phase gate `S` of the encoded qubit of the block, with no Pauli frame and
up to a global phase. The statements are encoder identities `U E = E V`: `E` is the encoder of
`B` blocks for the logical frame `X̄ = X(x̄)`, `Z̄ = Z(z̄)` of the surface code
(`surfaceCodeXLog`, `surfaceCodeZLog`), `U` the unitary of the gate list, and `V` a Clifford
unitary of the encoded qubits whose Pauli action is that of `H` (resp. `S`) on the encoded qubit
of block `b`.

## Main results

* `AFT.FoldEncoder.mem_stab_iff`: the stabilizer group of `B` surface-code blocks is the set of
  products of checks of the joint frame.
* `AFT.FoldEncoder.mapAut_layer`: every layer (transversal `CNOT`, fold `H`, fold `S`) preserves
  that stabilizer group.
* `AFT.FoldEncoder.foldH_logical_X`, `foldH_logical_Z`, `foldS_logical_X`, `foldS_logical_Z`:
  the images of the logical operators of block `b`, signs included: fold `H` exchanges `X̄_b`
  and `Z̄_b`; fold `S` sends `X̄_b` to `Ȳ_b = i X̄_b Z̄_b` and fixes `Z̄_b`.
* `AFT.FoldEncoder.foldH_encoder`, `AFT.FoldEncoder.foldS_encoder`: the encoder identities.
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace FoldEncoder

variable (m B : ℕ)

/-- **The stabilizer code of `B` surface-code blocks** (2406.17653, surface-code realization):
the `B`-fold block power of `surfaceCode m`. -/
abbrev stab : StabCode (Fin B × SurfaceQubit m) :=
  (surfaceCode m).toStabCode.blockPower (Fin B)

/-- The joint-frame circuit without layers, used only for its products of checks.
(2406.17653 SI §B) -/
noncomputable abbrev C0 : JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit :=
  (surfaceFoldCode m).circuit ([] : List (JLayer B)) (fun _ => false) (fun _ => false)

/-- The `Z` stabilizers of the surface code are the combinations of the rows of `surfaceCodeHZ`.
(2406.17653, surface-code realization) -/
theorem mem_C_Z_iff (z : SurfaceQubit m → F2) :
    z ∈ (surfaceCode m).C_Z ↔ ∃ c, c ᵥ* surfaceCodeHZ m = z := by
  rw [← ofGenerator_surfaceCodeHZ, LinearCode.mem_ofGenerator]

/-- The `X` stabilizers of the surface code are the reflections of the `Z` stabilizers.
(2406.17653, surface-code realization) -/
theorem mem_C_X_iff (x : SurfaceQubit m → F2) :
    x ∈ (surfaceCode m).C_X ↔ ∃ c, c ᵥ* surfaceCodeHZ m = x ∘ surfaceFold m := by
  rw [surfaceCode, mem_hgp_C_X_iff_fold, ← surfaceCode, mem_C_Z_iff]

/-- A row of a product with the check matrix is a combination of its rows. (2406.17653 SI §B) -/
theorem mul_apply_eq_vecMul (K : Matrix (Fin B × Bool) (Fin (surfaceNumZ m)) F2)
    (v : Fin B × Bool) (q : SurfaceQubit m) :
    (K * surfaceCodeHZ m) v q = (K v ᵥ* surfaceCodeHZ m) q := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **The stabilizer group of `B` surface-code blocks is the set of products of checks** of the
joint frame (2406.17653, surface-code realization). -/
theorem mem_stab_iff (P : Pauli (Fin B × SurfaceQubit m)) :
    P ∈ stab m B ↔ ∃ K, P = (C0 m B).checkOp K := by
  rw [CSSCode.mem_blockPower_iff]
  constructor
  · rintro ⟨hx, hz, hp⟩
    choose cx hcx using fun b => (mem_C_X_iff m _).1 (hx b)
    choose cz hcz using fun b => (mem_C_Z_iff m _).1 (hz b)
    obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin B × Bool) (Fin (surfaceNumZ m)) F2,
        ∀ b, K (b, true) = cx b ∧ K (b, false) = cz b :=
      ⟨Matrix.of fun v => if v.2 then cx v.1 else cz v.1, fun b => ⟨rfl, rfl⟩⟩
    refine ⟨K, ?_⟩
    ext1
    · funext p
      change P.x p = (K * surfaceCodeHZ m) (p.1, true) (surfaceFold m p.2)
      rw [mul_apply_eq_vecMul, (hK p.1).1, hcx p.1]
      simp
    · funext p
      change P.z p = (K * surfaceCodeHZ m) (p.1, false) p.2
      rw [mul_apply_eq_vecMul, (hK p.1).2, hcz p.1]
    · exact hp
  · rintro ⟨K, rfl⟩
    refine ⟨fun b => (mem_C_X_iff m _).2 ⟨K (b, true), ?_⟩,
      fun b => (mem_C_Z_iff m _).2 ⟨K (b, false), ?_⟩, rfl⟩
    · funext q
      change _ = (K * surfaceCodeHZ m) (b, true) (surfaceFold m (surfaceFold m q))
      rw [mul_apply_eq_vecMul, hgpFold_hgpFold]
    · funext q
      exact (mul_apply_eq_vecMul m B K _ q).symm

/-- **Every layer maps the stabilizer group of `B` surface-code blocks into itself** (Zhou et
al., arXiv:2406.17653v2, surface-code realization), signs included. -/
theorem apply_layer_mem (L : JLayer B) {P : Pauli (Fin B × SurfaceQubit m)} (hP : P ∈ stab m B) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates L) P ∈ stab m B := by
  obtain ⟨K, rfl⟩ := (mem_stab_iff m B P).1 hP
  rw [(C0 m B).apply_checkOp_of_unit_phase
    (FoldCode.surface_isSurface m ([] : List (JLayer B)) _ _).isCSS _ L.lay
    ((surfaceFoldCode m).hlay_layer L) (JLayer.lay_mul_self L)
    (fun v j => FoldCode.phase_apply_unit (surfaceFoldCode_signOK m) L v j) K]
  exact (mem_stab_iff m B _).2 ⟨_, rfl⟩

/-- **Every layer preserves the stabilizer group** (Zhou et al., arXiv:2406.17653v2,
surface-code realization): the Pauli automorphism of its gates maps the stabilizer group of `B`
surface-code blocks onto itself. -/
theorem mapAut_layer (L : JLayer B) :
    (stab m B).mapAut (CliffordCircuit.toPauliAut ((surfaceFoldCode m).layerGates L)) =
      stab m B :=
  StabCode.mapAut_eq_of_forall_apply_mem fun P hP => by
    rw [CliffordCircuit.toPauliAut_apply]
    exact apply_layer_mem m B L hP

/-- **The unitary of a layer** (2406.17653, surface-code realization): the matrix of its gate
list, a Clifford unitary. -/
noncomputable def layerU (L : JLayer B) : Clifford (Fin B × SurfaceQubit m) :=
  ⟨⟨CliffordCircuit.toMatrix ((surfaceFoldCode m).layerGates L),
      CliffordCircuit.toMatrix_mem_unitaryGroup _⟩,
    (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
      (CliffordCircuit.toPauliAut ((surfaceFoldCode m).layerGates L)) fun P => by
        rw [CliffordCircuit.toPauliAut_apply]
        exact CliffordCircuit.toMatrix_mul_toMatrix _ P).1⟩

/-- The unitary of a layer acts on Pauli operators by its gate list. (2406.17653 SI §B) -/
theorem conjAut_layerU (L : JLayer B) :
    Clifford.conjAut (layerU m B L) =
      CliffordCircuit.toPauliAut ((surfaceFoldCode m).layerGates L) :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq (CliffordCircuit.toMatrix_mem_unitaryGroup _)
    (CliffordCircuit.toPauliAut ((surfaceFoldCode m).layerGates L)) fun P => by
      rw [CliffordCircuit.toPauliAut_apply]
      exact CliffordCircuit.toMatrix_mul_toMatrix _ P).2

/-- The unitary of a layer preserves the stabilizer group. (2406.17653, surface-code
realization) -/
theorem mapAut_layerU (L : JLayer B) :
    (stab m B).mapAut (Clifford.conjAut (layerU m B L)) = stab m B := by
  rw [conjAut_layerU]
  exact mapAut_layer m B L

/-- **The logical frame of the surface code** (2406.17653, surface-code realization):
`X̄ = X(x̄)` on the first row and `Z̄ = Z(z̄)` on the first column of the first sublattice. -/
noncomputable def surfaceFrame : (surfaceCode m).toStabCode.LogicalFrame Unit :=
  (surfaceCode m).logicalFrameOfVectors (fun _ => surfaceCodeXLog m) (fun _ => surfaceCodeZLog m)
    (fun _ => surfaceCodeXLog_mem_C_Z_dual m) (fun _ => surfaceCodeZLog_mem_C_X_dual m)
    (fun _ => surfaceCodeZLog_dotProduct_xLog m) (fun i j h => absurd (Subsingleton.elim i j) h)
    (by rw [numLogical_surfaceCode]; rfl)

/-- **The logical frame of `B` surface-code blocks**: `X̄_b` and `Z̄_b` are the logical operators of
block `b`. (2406.17653, surface-code realization) -/
noncomputable def frame : (stab m B).LogicalFrame (Fin B × Unit) :=
  (surfaceFrame m).blockPower (Fin B)

/-- The logical `X̄_b`. (2406.17653, surface-code realization) -/
theorem frame_xbar (j : Fin B × Unit) :
    (frame m B).xbar j = embedBlock j.1 (Pauli.ofX (surfaceCodeXLog m)) := rfl

/-- The logical `Z̄_b`. (2406.17653, surface-code realization) -/
theorem frame_zbar (j : Fin B × Unit) :
    (frame m B).zbar j = embedBlock j.1 (Pauli.ofZ (surfaceCodeZLog m)) := rfl

/-! ### Fold `H` -/

/-- **The gates of fold `H` on Pauli operators** (2406.17653, surface-code realization): on block
`b` the `x` and `z` bits are exchanged and reflected; the phase changes by the overlaps of the
`x` and `z` bits of block `b`. -/
theorem apply_foldHGates (b : Fin B) (P : Pauli (Fin B × SurfaceQubit m)) :
    CliffordCircuit.apply ((surfaceFoldCode m).foldHGates b) P =
      ⟨fun p => if p.1 = b then P.z (b, surfaceFold m p.2) else P.x p,
        fun p => if p.1 = b then P.x (b, surfaceFold m p.2) else P.z p,
        P.phase + (((univ : Finset (SurfaceQubit m)).toList.map fun q => (b, q)).map
          fun i => F2.toPhase (P.x i * P.z i)).sum⟩ := by
  rw [FoldCode.foldHGates, LOp.apply_append, FoldCode.apply_swapGates,
    LOp.apply_hadGates _ ((Finset.nodup_toList _).map fun _ _ h => congrArg Prod.snd h)]
  ext1
  · funext p
    by_cases hp : p.1 = b
    · simp [hp]; rfl
    · simp only [hp, ite_false]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      split_ifs with h
      · obtain ⟨q, rfl⟩ := h
        exact absurd rfl hp
      · rfl
  · funext p
    by_cases hp : p.1 = b
    · simp [hp]; rfl
    · simp only [hp, ite_false]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      split_ifs with h
      · obtain ⟨q, rfl⟩ := h
        exact absurd rfl hp
      · rfl
  · rfl

/-- The phase sum of fold `H` vanishes on an operator without `x` bits or without `z` bits on
block `b`. (2406.17653, surface-code realization) -/
theorem foldH_phase_sum_eq_zero (b : Fin B) (P : Pauli (Fin B × SurfaceQubit m))
    (h : ∀ q, P.x (b, q) * P.z (b, q) = 0) :
    (((univ : Finset (SurfaceQubit m)).toList.map fun q => (b, q)).map
      fun i => F2.toPhase (P.x i * P.z i)).sum = 0 := by
  rw [List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  simp [h q]

/-- **Fold `H` on `X̄`** (Zhou et al., arXiv:2406.17653v2, surface-code realization): fold `H` on
block `b` sends `X̄_b` to `Z̄_b` (sign `+1`) and fixes the logical `X̄` of the other blocks. -/
theorem foldH_logical_X (b : Fin B) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.foldH b)) ((frame m B).xbar j) =
      if j.1 = b then (frame m B).zbar j else (frame m B).xbar j := by
  change CliffordCircuit.apply ((surfaceFoldCode m).foldHGates b) _ = _
  rw [apply_foldHGates, foldH_phase_sum_eq_zero m B b _ (fun q => by simp [frame_xbar])]
  by_cases hj : j.1 = b
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p; by_cases hp : p.1 = b <;> simp [frame_xbar, frame_zbar, hp, hj]
    · funext p
      by_cases hp : p.1 = b
      · simp only [frame_xbar, frame_zbar, hp, hj, ite_true, embedBlock_x, embedBlock_z,
          GenPauli.ofX_x,
          GenPauli.ofZ_z]
        exact congrFun (surfaceCodeXLog_comp_fold m) p.2
      · simp [frame_xbar, frame_zbar, hp, hj]
    · simp [frame_xbar, frame_zbar]
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      by_cases hp : p.1 = b
      · simp [frame_xbar, hp, Ne.symm hj]
      · simp [frame_xbar, hp]
    · funext p
      by_cases hp : p.1 = b
      · simp [frame_xbar, hp, Ne.symm hj]
      · simp [frame_xbar, hp]
    · simp [frame_xbar]

/-- **Fold `H` on `Z̄`** (Zhou et al., arXiv:2406.17653v2, surface-code realization): fold `H` on
block `b` sends `Z̄_b` to `X̄_b` (sign `+1`) and fixes the logical `Z̄` of the other blocks. -/
theorem foldH_logical_Z (b : Fin B) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.foldH b)) ((frame m B).zbar j) =
      if j.1 = b then (frame m B).xbar j else (frame m B).zbar j := by
  change CliffordCircuit.apply ((surfaceFoldCode m).foldHGates b) _ = _
  rw [apply_foldHGates, foldH_phase_sum_eq_zero m B b _ (fun q => by simp [frame_zbar])]
  by_cases hj : j.1 = b
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      by_cases hp : p.1 = b
      · simp only [frame_xbar, frame_zbar, hp, hj, ite_true, embedBlock_x, embedBlock_z,
          GenPauli.ofX_x,
          GenPauli.ofZ_z]
        exact congrFun (surfaceCodeZLog_comp_fold m) p.2
      · simp [frame_xbar, frame_zbar, hp, hj]
    · funext p; by_cases hp : p.1 = b <;> simp [frame_xbar, frame_zbar, hp, hj]
    · simp [frame_xbar, frame_zbar]
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      by_cases hp : p.1 = b
      · simp [frame_zbar, hp, Ne.symm hj]
      · simp [frame_zbar, hp]
    · funext p
      by_cases hp : p.1 = b
      · simp [frame_zbar, hp, Ne.symm hj]
      · simp [frame_zbar, hp]
    · simp [frame_zbar]

/-! ### Fold `S` -/

/-- **The gates of fold `S` on Pauli operators** (2406.17653, surface-code realization): the `x`
bits are fixed, the reflected `x` bits of block `b` are added to the `z` bits of block `b`, and
the phase changes by the phases of the gates on the `x` bits. -/
theorem apply_foldSGates (b : Fin B) (P : Pauli (Fin B × SurfaceQubit m)) :
    CliffordCircuit.apply ((surfaceFoldCode m).foldSGatesB b) P =
      ⟨P.x, fun p => P.z p + if p.1 = b then P.x (b, surfaceFold m p.2) else 0,
        P.phase + (∑ q ∈ (surfaceFoldCode m).fixedPts, ((P.x (b, q)).val : ZMod 4) +
          2 * ∑ q ∈ (surfaceFoldCode m).fixedNeg, ((P.x (b, q)).val : ZMod 4) +
          ∑ q ∈ (surfaceFoldCode m).reps,
            F2.toPhase (P.x (b, q) * P.x (b, surfaceFold m q)))⟩ := by
  have h := apply_diagGates _ ((surfaceFoldCode m).isDiag_foldSGatesB b) P
  ext1
  · exact h.1
  · funext p
    rw [h.2, Pi.add_apply, (surfaceFoldCode m).sum_diagZ_foldSGatesB]
    rfl
  · rw [apply_diagGates_phase _ ((surfaceFoldCode m).isDiag_foldSGatesB b),
      (surfaceFoldCode m).sum_diagPh_foldSGatesB]
    rfl

/-- **The phase of fold `S` on the logical `X̄`** (Zhou et al., arXiv:2406.17653v2, surface-code
realization): `x̄` meets the diagonal in the one qubit `(0, 0)` of the first sublattice, where
fold `S` applies `S`, and contains no pair `{q, σ q}`, so fold `S` contributes the phase `i`. -/
theorem foldS_phase_xLog :
    ∑ q ∈ (surfaceFoldCode m).fixedPts, ((surfaceCodeXLog m q).val : ZMod 4) +
      2 * ∑ q ∈ (surfaceFoldCode m).fixedNeg, ((surfaceCodeXLog m q).val : ZMod 4) +
      ∑ q ∈ (surfaceFoldCode m).reps,
        F2.toPhase (surfaceCodeXLog m q * surfaceCodeXLog m (surfaceFold m q)) = 1 := by
  have hfix : (surfaceFoldCode m).fixedPts = univ.filter fun q => surfaceFold m q = q := rfl
  have hneg : ∑ q ∈ (surfaceFoldCode m).fixedNeg, ((surfaceCodeXLog m q).val : ZMod 4) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hs := (Finset.mem_filter.1 hq).2.2
    rcases q with q | q
    · exact absurd hs (by simp [surfaceFoldCode])
    · simp [surfaceCodeXLog]
  have hpair : ∑ q ∈ (surfaceFoldCode m).reps,
      F2.toPhase (surfaceCodeXLog m q * surfaceCodeXLog m (surfaceFold m q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne := ((FoldCode.mem_reps _).1 hq).1
    rcases q with ⟨a, c⟩ | q
    · have h0 : surfaceCodeXLog m (Sum.inl (a, c)) * surfaceCodeXLog m
          (surfaceFold m (Sum.inl (a, c))) = 0 := by
        change (if a = 0 then (1 : F2) else 0) * (if c = 0 then 1 else 0) = 0
        by_cases ha : a = 0
        · by_cases hc : c = 0
          · subst ha; subst hc; exact absurd rfl hne
          · simp [hc]
        · simp [ha]
      rw [h0, map_zero]
    · simp [surfaceCodeXLog]
  have hdiag : ∑ a : Fin (m + 1), ((surfaceCodeXLog m (Sum.inl (a, a))).val : ZMod 4) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · rfl
    · intro a _ ha
      change (((if a = 0 then (1 : F2) else 0)).val : ZMod 4) = 0
      simp [ha]
    · simp
  rw [hneg, hpair, hfix, sum_fixed_surfaceFold, hdiag]
  simp [surfaceCodeXLog]

/-- **Fold `S` on `X̄`** (Zhou et al., arXiv:2406.17653v2, surface-code realization): fold `S` on
block `b` sends `X̄_b` to `Ȳ_b = i X̄_b Z̄_b` and fixes the logical `X̄` of the other blocks. -/
theorem foldS_logical_X (b : Fin B) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.foldS b)) ((frame m B).xbar j) =
      if j.1 = b then scalar 1 * (frame m B).xbar j * (frame m B).zbar j
      else (frame m B).xbar j := by
  change CliffordCircuit.apply ((surfaceFoldCode m).foldSGatesB b) _ = _
  rw [apply_foldSGates]
  by_cases hj : j.1 = b
  · simp only [hj, ↓reduceIte]
    have hx : ∀ q, ((frame m B).xbar j).x (b, q) = surfaceCodeXLog m q := fun q => by
      simp [frame_xbar, hj]
    simp only [hx]
    rw [foldS_phase_xLog]
    ext1
    · funext p; simp [frame_xbar, frame_zbar]
    · funext p
      by_cases hp : p.1 = b
      · simp only [frame_xbar, frame_zbar, hp, hj, ite_true, embedBlock_z, GenPauli.ofX_z,
          GenPauli.mul_z, Pi.add_apply, GenPauli.ofZ_z]
        simp only [Pi.zero_apply, zero_add, GenPauli.scalar_z, add_zero]
        exact congrFun (surfaceCodeXLog_comp_fold m) p.2
      · simp [frame_xbar, frame_zbar, hp, hj]
    · simp [frame_xbar, frame_zbar, GenPauli.scalar, dotProduct]
  · simp only [hj, ↓reduceIte]
    have hx : ∀ q, ((frame m B).xbar j).x (b, q) = 0 := fun q => by
      simp [frame_xbar, Ne.symm hj]
    simp only [hx]
    ext1
    · rfl
    · funext p; simp
    · simp

/-- **Fold `S` on `Z̄`** (Zhou et al., arXiv:2406.17653v2, surface-code realization): fold `S`
fixes every logical `Z̄`. -/
theorem foldS_logical_Z (b : Fin B) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.foldS b)) ((frame m B).zbar j) =
      (frame m B).zbar j := by
  change CliffordCircuit.apply ((surfaceFoldCode m).foldSGatesB b) _ = _
  rw [apply_foldSGates]
  have hx : ∀ q, ((frame m B).zbar j).x (b, q) = 0 := fun q => by simp [frame_zbar]
  simp only [hx]
  ext1
  · rfl
  · funext p; simp
  · simp

/-! ### The encoder identities -/

/-- **Fold `H` acts on the code space as the logical Hadamard gate** (Zhou et al.,
arXiv:2406.17653v2, surface-code realization, fold `H`): for the encoder `E` of `B` blocks of
`surfaceCode m` with the logical frame `X̄_b = X(x̄)`, `Z̄_b = Z(z̄)` on block `b`, the unitary
`U` of the gates of fold `H` on block `b` satisfies `U E = E V` for a Clifford unitary `V` of the
encoded qubits acting on Pauli operators as the Hadamard gate on the encoded qubit of block `b`
(so `V` is that Hadamard gate up to a global phase). -/
theorem foldH_encoder (z : (frame m B).ZeroState) (b : Fin B) :
    ∃ V : Clifford (Fin B × Unit), Clifford.conjAut V = PauliAut.hadamard (b, ()) ∧
      ((layerU m B (.foldH b) : Matrix.unitaryGroup (Fin B × SurfaceQubit m → F2) ℂ) :
          Matrix (Fin B × SurfaceQubit m → F2) (Fin B × SurfaceQubit m → F2) ℂ) *
          (frame m B).encoderMatrix z =
        (frame m B).encoderMatrix z * ((V : Matrix.unitaryGroup (Fin B × Unit → F2) ℂ) :
          Matrix (Fin B × Unit → F2) (Fin B × Unit → F2) ℂ) := by
  obtain ⟨V, hV, hUE⟩ := (frame m B).exists_clifford_mul_encoderMatrix z
    (layerU m B (.foldH b)) (mapAut_layerU m B _)
  refine ⟨V, hV.trans ((frame m B).autLogical_ext _ (fun j => ?_) (fun j => ?_)), hUE⟩
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, foldH_logical_X]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = b
    · subst hb
      rw [PauliAut.hadamard_X, StabCode.LogicalFrame.toHom_Z]
      simp only [↓reduceIte, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.hadamard_apply_of_eq_zero _ (by simp [X, hb]) (by simp [X]),
        StabCode.LogicalFrame.toHom_X]
      simp only [hb, ↓reduceIte, inv_mul_cancel]
      exact one_mem _
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, foldH_logical_Z]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = b
    · subst hb
      rw [PauliAut.hadamard_Z, StabCode.LogicalFrame.toHom_X]
      simp only [↓reduceIte, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.hadamard_apply_of_eq_zero _ (by simp [Z]) (by simp [Z, hb]),
        StabCode.LogicalFrame.toHom_Z]
      simp only [hb, ↓reduceIte, inv_mul_cancel]
      exact one_mem _

/-- **Fold `S` acts on the code space as the logical phase gate** (Zhou et al.,
arXiv:2406.17653v2, surface-code realization, fold-transversal `S` with `S` and `S†` on the two
diagonal sublattices): for the encoder `E` of `B` blocks of `surfaceCode m` with the logical
frame `X̄_b = X(x̄)`, `Z̄_b = Z(z̄)`, the unitary `U` of the gates of fold `S` on block `b`
satisfies `U E = E V` for a Clifford unitary `V` of the encoded qubits acting on Pauli operators
as the phase gate `S` on the encoded qubit of block `b` (`X̄ ↦ Ȳ`, `Z̄ ↦ Z̄`, no Pauli frame). -/
theorem foldS_encoder (z : (frame m B).ZeroState) (b : Fin B) :
    ∃ V : Clifford (Fin B × Unit), Clifford.conjAut V = PauliAut.phaseGate (b, ()) ∧
      ((layerU m B (.foldS b) : Matrix.unitaryGroup (Fin B × SurfaceQubit m → F2) ℂ) :
          Matrix (Fin B × SurfaceQubit m → F2) (Fin B × SurfaceQubit m → F2) ℂ) *
          (frame m B).encoderMatrix z =
        (frame m B).encoderMatrix z * ((V : Matrix.unitaryGroup (Fin B × Unit → F2) ℂ) :
          Matrix (Fin B × Unit → F2) (Fin B × Unit → F2) ℂ) := by
  obtain ⟨V, hV, hUE⟩ := (frame m B).exists_clifford_mul_encoderMatrix z
    (layerU m B (.foldS b)) (mapAut_layerU m B _)
  refine ⟨V, hV.trans ((frame m B).autLogical_ext _ (fun j => ?_) (fun j => ?_)), hUE⟩
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, foldS_logical_X]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = b
    · subst hb
      rw [PauliAut.phaseGate_X, Y_eq, map_mul, map_mul, StabCode.LogicalFrame.toHom_scalar,
        StabCode.LogicalFrame.toHom_X, StabCode.LogicalFrame.toHom_Z]
      simp only [↓reduceIte, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.phaseGate_apply_of_eq_zero _ (by simp [X, hb]),
        StabCode.LogicalFrame.toHom_X]
      simp only [hb, ↓reduceIte, inv_mul_cancel]
      exact one_mem _
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, foldS_logical_Z]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = b
    · subst hb
      rw [PauliAut.phaseGate_Z, StabCode.LogicalFrame.toHom_Z, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.phaseGate_apply_of_eq_zero _ (by simp [Z]), StabCode.LogicalFrame.toHom_Z,
        inv_mul_cancel]
      exact one_mem _

end FoldEncoder

end AFT
