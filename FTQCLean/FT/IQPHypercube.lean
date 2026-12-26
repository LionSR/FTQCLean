/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPHypercubeEncoding

/-!
# Hypercube IQP circuits on `[[8, 3, 2]]` code blocks

Bluvstein et al., arXiv:2312.03982, main text (Fig. 5) and Methods, paragraphs
"[[8,3,2]] circuit implementation" and "Classically hard circuits with [[8,3,2]] codes", and
ED Fig. 6b: logical qubits are encoded three to a block in `2^D` blocks of the `[[8, 3, 2]]`
cube code, the blocks sitting on the vertices `v ∈ F₂^D` of a `D`-dimensional hypercube. The
circuit alternates in-block layers (uniform `T†`, or `T` on one face and `T†` on the opposite
face, on every block) with layers of transversal `CNOT`s between the blocks `v` and `v + e_k`
along one direction `k` of the hypercube, with the control on the block with `v_k = 0` ("we keep
the control and target qubits the same throughout the circuit").

The physical register is `F₂^D × F₂^3` (block, cube vertex); the logical register is
`F₂^D × Fin 3`. The encoder `IQP.Hypercube.enc` and the transversal `CNOT`s are in
`FTQCLean.FT.IQPHypercubeEncoding`.

## Main statements

* `IQP.Hypercube.physPattern_mul_enc`: a transversal phase pattern whose weights are
  `≡ 4 e_v (mod 8)` on the two words of every coset acts as the logical sign
  `(-1)^{∑_v e_v}`; `IQP.Hypercube.circuitMatrix_tdagGates`,
  `IQP.Hypercube.circuitMatrix_topBottomGates` identify the single-block gates with the
  `[[8, 3, 2]]` gate table of `FTQCLean.Codes.Quantum.Cube832Gates`.
* `IQP.Hypercube.physCircuit_mul_enc`: **the physical hypercube circuit implements the logical
  hypercube IQP circuit** `IQP.Hypercube.logCircuit` on the code space, for every sequence of
  layers; `IQP.Hypercube.amplitude_logCircuit` gives its logical output amplitude as an IQP path
  sum.
* For `D = 4`: `48` logical qubits, `24` logical `CNOT`s per `CNOT` layer (so `96` in the four
  layers) and `16` logical `CCZ`s per in-block layer (so `48` in three layers), the counts of
  the source's 48-qubit circuit (`IQP.Hypercube.card_logical_four`,
  `IQP.Hypercube.length_cnotLayer_four`, `IQP.Hypercube.countCCZ_tdag_four`).

**Scope restriction (logical preparation and readout):** the preparation of `|+⟩_L` and the
logical `X`-basis readout are not physical gates in this file: the source initializes and measures
the code blocks in the `X` basis. Physical preparation of `|-_L, +_L, -_L⟩` and transversal
`X` readout are in `FT/IQPHypercubePreparation.lean`. Error detection, the anticoncentration of
the random hypercube ensemble (ED Fig. 8a, numerical) and its convergence to the uniform IQP
ensemble (cited from Kalinowski et al.) are not formalized.
-/

open Matrix Finset

namespace IQP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Hypercube

open Cube832

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ### In-block phase patterns -/

/-- The transversal phase pattern applying `eighthPhase (κ v x)` to the qubit at vertex `x` of
block `v` (arXiv:2312.03982, Methods: local Raman patterns of `T`, `T†`, `S`, `S†`). -/
noncomputable def physPattern (κ : (Fin D → F2) → (Fin 3 → ZMod 2) → ℤ) :
    Matrix ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ℂ :=
  piKron fun p : (Fin D → F2) × (Fin 3 → ZMod 2) => Qubit.eighthPhase (κ p.1 p.2)

/-- A phase pattern is diagonal with the product over the blocks of the block phases. -/
theorem physPattern_eq_diagonal (κ : (Fin D → F2) → (Fin 3 → ZMod 2) → ℤ) :
    physPattern κ = diagonal fun f => ∏ v,
      Complex.exp ((patternWeight (κ v) (fun x => f (v, x)) : ℂ) * (Real.pi / 4) *
        Complex.I) := by
  simp only [physPattern, Qubit.eighthPhase]
  rw [DecoherenceFree.piKron_diagonal]
  congr 1
  funext f
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Complex.exp_sum, patternWeight, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]

/-- **A transversal phase pattern acts on the encoded states as a logical sign**
(arXiv:2312.03982, Methods): if on every block `v` the weights of both words of the coset of
`|b⟩` are `≡ 4 e_v(b) (mod 8)`, the pattern acts on `|a⟩_L` as `(-1)^{∑_v e_v(a(v, ·))}`. -/
theorem physPattern_mul_enc (κ : (Fin D → F2) → (Fin 3 → ZMod 2) → ℤ)
    (e : (Fin D → F2) → (Fin 3 → F2) → F2)
    (hκ : ∀ v b, patternWeight (κ v) (linWord b) ≡ 4 * (e v b).val [ZMOD 8] ∧
      patternWeight (κ v) (1 + linWord b) ≡ 4 * (e v b).val [ZMOD 8]) :
    physPattern κ * enc = enc * phasedMap id fun a => ∑ v, e v fun i => a (v, i) := by
  rw [physPattern_eq_diagonal]
  refine diagonal_mul_eq _ fun g a hne => ?_
  have hall : ∀ v, InCoset (fun i => a (v, i)) (fun x => g (v, x)) := by
    by_contra hc
    apply hne
    change encState a g = 0
    rw [encState_eq_ite]
    simp only [hc, ite_false]
  rw [csgn_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [csgn_eq_neg_one_pow]
  rcases (inCoset_iff _ _).1 (hall v) with h | h <;> rw [h]
  · exact exp_mul_pi_div_four_of_modEq (hκ v _).1
  · exact exp_mul_pi_div_four_of_modEq (hκ v _).2

/-- The single-block logical gates of uniform `T†`, `CCZ · CZ₀₁ · CZ₀₂ · CZ₁₂ · Z₀ · Z₁ · Z₂`,
listed in the order of application (arXiv:2312.03982, Methods). -/
def tdagGates : List (Gate (Fin 3)) :=
  [.z 2, .z 1, .z 0, .cz 1 2, .cz 0 2, .cz 0 1, .ccz 0 1 2]

/-- The single-block logical gates of `T` top / `T†` bottom, `CCZ · CZ₁₂ · CZ₀₂ · Z₂`
(arXiv:2312.03982, Methods). -/
def topBottomGates : List (Gate (Fin 3)) :=
  [.z 2, .cz 0 2, .cz 1 2, .ccz 0 1 2]

/-- `tdagGates` is the logical gate of `Cube832.transversalTdag_mul_encoder`. -/
theorem circuitMatrix_tdagGates :
    circuitMatrix tdagGates =
      Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (0 : Fin 3) 1 * Clifford.cz (0 : Fin 3) 2 *
        Clifford.cz (1 : Fin 3) 2 * Pauli.toMatrix (Pauli.Z (0 : Fin 3)) *
        Pauli.toMatrix (Pauli.Z (1 : Fin 3)) * Pauli.toMatrix (Pauli.Z (2 : Fin 3)) := by
  simp [tdagGates, circuitMatrix, Gate.toMatrix_z, Gate.toMatrix_cz, Gate.toMatrix_ccz]

/-- `topBottomGates` is the logical gate of `Cube832.topBottomT_mul_encoder`. -/
theorem circuitMatrix_topBottomGates :
    circuitMatrix topBottomGates =
      Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (1 : Fin 3) 2 * Clifford.cz (0 : Fin 3) 2 *
        Pauli.toMatrix (Pauli.Z (2 : Fin 3)) := by
  simp [topBottomGates, circuitMatrix, Gate.toMatrix_z, Gate.toMatrix_cz, Gate.toMatrix_ccz]

/-- The single-block gate table: uniform `T†` on one `[[8, 3, 2]]` block implements
`tdagGates` (`Cube832.transversalTdag_mul_encoder`). -/
theorem phasePattern_uniformTdag_mul_encoder :
    phasePattern uniformTdag * encoder = encoder * circuitMatrix tdagGates := by
  rw [circuitMatrix_tdagGates]
  exact transversalTdag_mul_encoder

/-- The single-block gate table: `T` top / `T†` bottom on one `[[8, 3, 2]]` block implements
`topBottomGates` (`Cube832.topBottomT_mul_encoder`). -/
theorem phasePattern_topBottomT_mul_encoder :
    phasePattern topBottomT * encoder = encoder * circuitMatrix topBottomGates := by
  rw [circuitMatrix_topBottomGates]
  exact topBottomT_mul_encoder

/-- The sign exponent of `tdagGates` is `uniformTdagParity`. -/
theorem circuitPhase_tdagGates : circuitPhase tdagGates = uniformTdagParity := by
  funext s
  simp [circuitPhase, tdagGates, Gate.phase, Gate.bitMap, uniformTdagParity]
  ring

/-- The sign exponent of `topBottomGates` is `topBottomTParity`. -/
theorem circuitPhase_topBottomGates : circuitPhase topBottomGates = topBottomTParity := by
  funext s
  simp [circuitPhase, topBottomGates, Gate.phase, Gate.bitMap, topBottomTParity]
  ring

/-- The weights of uniform `T†` (as in `Cube832Gates`, checked by `decide`). -/
private theorem uniformTdag_weights' : ∀ a : Fin 3 → F2,
    patternWeight uniformTdag (linWord a) ≡ 4 * (uniformTdagParity a).val [ZMOD 8] ∧
      patternWeight uniformTdag (1 + linWord a) ≡ 4 * (uniformTdagParity a).val [ZMOD 8] := by
  unfold Int.ModEq
  decide

/-- The weights of `T` top / `T†` bottom (as in `Cube832Gates`, checked by `decide`). -/
private theorem topBottomT_weights' : ∀ a : Fin 3 → F2,
    patternWeight topBottomT (linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8] ∧
      patternWeight topBottomT (1 + linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8] := by
  unfold Int.ModEq
  decide

/-- The diagonal single-block gates `gs` applied to every block of a list of blocks. -/
def perBlock (gs : List (Gate (Fin 3))) :
    List (Fin D → F2) → List (Gate ((Fin D → F2) × Fin 3))
  | [] => []
  | v :: L => gs.map (Gate.map (v, ·)) ++ perBlock gs L

omit [Fintype ι] [DecidableEq ι] in
/-- The phase sum of relabelled gates. -/
private theorem sum_map_phase_map {ι' : Type*} (gs : List (Gate ι)) (e : ι → ι')
    (s : ι' → F2) :
    ((gs.map (Gate.map e)).map Gate.phase).sum s = (gs.map Gate.phase).sum (s ∘ e) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, Gate.phase_map]

/-- **In-block layers**: the per-block gates `gs` (diagonal) on the blocks of `L` form the
logical sign `(-1)^{∑_{v ∈ L} φ_gs(a(v, ·))}`. -/
theorem circuitMatrix_perBlock {gs : List (Gate (Fin 3))} (hgs : ∀ g ∈ gs, g.IsDiag)
    (L : List (Fin D → F2)) :
    circuitMatrix (perBlock gs L) =
      phasedMap id fun a => (L.map fun v => circuitPhase gs fun i => a (v, i)).sum := by
  have hd : ∀ g ∈ perBlock gs L, g.IsDiag := by
    induction L with
    | nil => simp [perBlock]
    | cons v L ih =>
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
        exact Gate.isDiag_map _ (hgs g' hg')
      · exact ih g hg
  rw [circuitMatrix_eq, (circuitMap_of_isDiag hd).1, (circuitMap_of_isDiag hd).2]
  congr 1
  funext a
  induction L with
  | nil => rfl
  | cons v L ih =>
    have hd' : ∀ g ∈ perBlock gs L, g.IsDiag := fun g hg =>
      hd g (List.mem_append_right _ hg)
    rw [perBlock, List.map_append, List.sum_append, Pi.add_apply, ih hd', sum_map_phase_map,
      (circuitMap_of_isDiag hgs).2, List.map_cons, List.sum_cons]
    rfl

/-! ### The hypercube circuit -/

/-- The layers of the hypercube circuit (arXiv:2312.03982, Methods and ED Fig. 6b): `.inl false` is
uniform `T†` on every physical qubit, `.inl true` is `T` on the face `x₂ = 0` and `T†` on the face
`x₂ = 1` of every block, and `.inr k` is the transversal `CNOT`s from block `v` to block `v + e_k`
for all `v` with `v_k = 0`. -/
abbrev Layer (D : ℕ) := Bool ⊕ Fin D

/-- The physical matrix of a layer, from the library's gates (`Qubit.eighthPhase`,
`Clifford.cnot`). -/
noncomputable def Layer.phys : Layer D →
    Matrix ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ℂ
  | .inl false => physPattern fun _ => uniformTdag
  | .inl true => physPattern fun _ => topBottomT
  | .inr k => circuitMatrix (transCNOT (Fin 3 → ZMod 2) (blockPairs k))

/-- The logical gates of a layer. -/
noncomputable def Layer.logical : Layer D → List (Gate ((Fin D → F2) × Fin 3))
  | .inl false => perBlock tdagGates (univ : Finset (Fin D → F2)).toList
  | .inl true => perBlock topBottomGates (univ : Finset (Fin D → F2)).toList
  | .inr k => transCNOT (Fin 3) (blockPairs k)

/-- **Each layer of the physical hypercube circuit implements its logical layer**
(arXiv:2312.03982, Methods). -/
theorem Layer.phys_mul_enc (L : Layer D) : L.phys * enc = enc * circuitMatrix L.logical := by
  rcases L with (_ | _) | k
  · rw [Layer.phys, Layer.logical, circuitMatrix_perBlock (by simp [tdagGates, Gate.IsDiag]),
      physPattern_mul_enc _ (fun _ => uniformTdagParity) fun _ => uniformTdag_weights']
    congr 2
    funext a
    rw [Finset.sum_map_toList, circuitPhase_tdagGates]
  · rw [Layer.phys, Layer.logical,
      circuitMatrix_perBlock (by simp [topBottomGates, Gate.IsDiag]),
      physPattern_mul_enc _ (fun _ => topBottomTParity) fun _ => topBottomT_weights']
    congr 2
    funext a
    rw [Finset.sum_map_toList, circuitPhase_topBottomGates]
  · exact transCNOT_mul_enc _ fun e he => fst_ne_snd_of_mem_blockPairs he

/-- The physical matrix of a sequence of layers, applied in list order. -/
noncomputable def physCircuit : List (Layer D) →
    Matrix ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ℂ
  | [] => 1
  | L :: Ls => physCircuit Ls * L.phys

/-- The logical hypercube IQP circuit of a sequence of layers. -/
noncomputable def logCircuit : List (Layer D) → List (Gate ((Fin D → F2) × Fin 3))
  | [] => []
  | L :: Ls => L.logical ++ logCircuit Ls

/-- **The physical hypercube circuit implements the logical hypercube IQP circuit**
(arXiv:2312.03982, Methods, "In our circuits we alternate layers of in-block transversal
entangling gates and out-block transversal CNOTs, entangling logical blocks on up to 4D
hypercubes"): on the code space of the `2^D` blocks of `[[8, 3, 2]]` codes, the physical
circuit of any sequence of layers acts as the logical circuit `logCircuit`. -/
theorem physCircuit_mul_enc (Ls : List (Layer D)) :
    physCircuit Ls * enc = enc * circuitMatrix (logCircuit Ls) := by
  induction Ls with
  | nil => simp [physCircuit, logCircuit, circuitMatrix]
  | cons L Ls ih =>
    rw [physCircuit, logCircuit, circuitMatrix_append, Matrix.mul_assoc, L.phys_mul_enc,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **The logical output amplitude of a hypercube circuit is an IQP path sum**
(arXiv:2312.03982, Methods: "these circuits are equivalent to an effective IQP circuit"):
with `|+⟩_L` inputs and `X`-basis readout of the `3 · 2^D` logical qubits,
`⟨x| H U_L H |0⟩ = 2^{-3·2^D} ∑_z (-1)^{φ(z) + x·L z}`. -/
theorem amplitude_logCircuit (Ls : List (Layer D)) (x : (Fin D → F2) × Fin 3 → F2) :
    (hadamardLayer ((Fin D → F2) × Fin 3) * circuitMatrix (logCircuit Ls) *
      hadamardLayer ((Fin D → F2) × Fin 3)) x 0 =
      ((((2 : ℝ) ^ (2 ^ D * 3))⁻¹ * ∑ z : (Fin D → F2) × Fin 3 → F2,
        sgn (circuitPhase (logCircuit Ls) z + x ⬝ᵥ circuitMap (logCircuit Ls) z) : ℝ) : ℂ) := by
  rw [amplitude_eq]
  simp [Fintype.card_prod, ZMod.card]

/-! ### The 48-qubit circuit -/

/-- The 48 logical qubits of the four-dimensional hypercube of 16 blocks (arXiv:2312.03982,
main text: "48 logical qubits ... on 4D hypercube"). -/
theorem card_logical_four : Fintype.card ((Fin 4 → F2) × Fin 3) = 48 := by
  simp [Fintype.card_prod, ZMod.card]

omit [DecidableEq Q] in
/-- A transversal `CNOT` has one gate per position. -/
private theorem length_blockCNOT (u w : Fin D → F2) :
    (blockCNOT Q u w).length = Fintype.card Q := by
  simp [blockCNOT]

omit [DecidableEq Q] in
/-- The number of gates of a layer of transversal `CNOT`s. -/
private theorem length_transCNOT (E : List ((Fin D → F2) × (Fin D → F2))) :
    (transCNOT Q E).length = E.length * Fintype.card Q := by
  induction E with
  | nil => simp [transCNOT]
  | cons e E ih => rw [transCNOT, List.length_append, length_blockCNOT, ih, List.length_cons]; ring

/-- Half of the 16 blocks are controls along each direction. -/
private theorem card_filter_four : ∀ k : Fin 4,
    (univ.filter fun v : Fin 4 → F2 => v k = 0).card = 8 := by
  decide

/-- Each `CNOT` layer of the 48-qubit circuit has `24` logical `CNOT`s, so the four layers have
`96` (arXiv:2312.03982, Methods: "circuits with 48 CCZs and 96 CNOTs"). -/
theorem length_cnotLayer_four (k : Fin 4) : (Layer.logical (D := 4) (.inr k)).length = 24 := by
  rw [Layer.logical, length_transCNOT, blockPairs, List.length_map, Finset.length_toList,
    card_filter_four]
  rfl

/-- Whether a gate is a `CCZ`. -/
def Gate.isCCZ : Gate ι → Bool
  | .inl S => S.length = 3
  | .inr _ => false

/-- Each uniform-`T†` layer of the 48-qubit circuit has `16` logical `CCZ`s, one per block, so
three in-block layers have `48` (arXiv:2312.03982, main text: "48 logical CCZ gates"). -/
theorem countCCZ_tdag_four :
    (Layer.logical (D := 4) (.inl false)).countP Gate.isCCZ = 16 := by
  have h : ∀ L : List (Fin 4 → F2),
      (perBlock tdagGates L).countP Gate.isCCZ = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons v L ih =>
      rw [perBlock, List.countP_append, ih]
      simp [tdagGates, Gate.map, Gate.isCCZ]
      ring
  rw [Layer.logical, h, Finset.length_toList, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rfl

end Hypercube

end IQP
