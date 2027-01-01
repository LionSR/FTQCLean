/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.LogicalAction
import FTQCLean.FT.AlgorithmicFT.Decoder.LabelledGates

/-!
# Fold-transversal `S` and transversal `H` as layers of Clifford gates

Zhou et al., arXiv:2406.17653v2, Definition of the surface-code transversal realization: the
logical `S` of the unrotated surface code is fold-transversal, `S` on the qubits fixed by the
reflection `σ` and `CZ` on each pair `{q, σ q}`; the logical `H` is transversal `H` followed by
the reflection. `FT/AlgorithmicFT/Fold/LogicalAction.lean` states both as maps of Pauli operators
modulo phases (`AFT.foldS`, `AFT.foldH`). Here they are written as lists of elementary Clifford
gates, the gates of a labelled stabilizer circuit (`AFT.LOp.gates`), and the operator carried
through each list is computed.

## Main definitions

* `AFT.foldSGates σ`: `S` on every qubit fixed by `σ`, then `CZ` on every pair `q < σ q`.
* `AFT.hLayerGates`: `H` on every qubit.

## Main results

* `AFT.apply_diagGates`: a list of `S` and `CZ` gates fixes the `x` bits and adds to the `z`
  bits the sum of the contributions of its gates.
* `AFT.apply_foldSGates`: **the carried operator of fold-transversal `S`**: for an involution
  `σ`, `(x, z) ↦ (x, z + x ∘ σ) = foldS σ (x, z)` modulo phases.
* `AFT.apply_hLayerGates`: transversal `H` exchanges the `x` and `z`
  bits, and fold `H` is transversal `H` followed by the relabelling of the qubits by `σ`.
* `AFT.fwdS_foldSGates`: the same for the Pauli frame carried through the labelled circuit.

**Scope restriction (fold gates, symplectic level):** phases are not tracked; the fold `H`
permutation is a relabelling of the qubits, not a list of `SWAP` gates. The circuit with these
layers, its detectors and the distance property with `t = 2` are not formalized. See
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contribution of a diagonal gate to the `z` bits, for `x` bits `x`: `S j` adds `x j` at
`j`; `CZ a b` adds `x b` at `a` and `x a` at `b`; the other gates contribute nothing. -/
def diagZ : CliffordGate ι → (ι → F2) → ι → F2
  | .S j, x => Pi.single j (x j)
  | .CZ a b _, x => Pi.single a (x b) + Pi.single b (x a)
  | _, _ => 0

/-- A gate is diagonal: an `S` or a `CZ`. -/
def IsDiag : CliffordGate ι → Prop
  | .S _ => True
  | .CZ _ _ _ => True
  | _ => False

/-- **Diagonal gates** (Zhou et al., arXiv:2406.17653v2, fold-transversal `S`): a list of `S` and
`CZ` gates fixes the `x` bits of a Pauli operator and adds to its `z` bits the contributions of
its gates. -/
theorem apply_diagGates (l : List (CliffordGate ι)) (hl : ∀ g ∈ l, IsDiag g) (P : Pauli ι) :
    (CliffordCircuit.apply l P).x = P.x ∧
      (CliffordCircuit.apply l P).z = P.z + (l.map fun g => diagZ g P.x).sum := by
  induction l generalizing P with
  | nil => exact ⟨rfl, by simp [CliffordCircuit.apply]⟩
  | cons g l ih =>
    have hg := hl g (by simp)
    obtain ⟨hx, hz⟩ := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) (g.apply P)
    have h1 : CliffordCircuit.apply (g :: l) P = CliffordCircuit.apply l (g.apply P) := rfl
    have hgx : (g.apply P).x = P.x := by
      cases g <;> first | rfl | exact absurd hg id
    have hgz : (g.apply P).z = P.z + diagZ g P.x := by
      cases g with
      | S j =>
        funext i
        by_cases h : i = j
        · subst h; simp [CliffordGate.apply, Pauli.phaseFun, diagZ]
        · simp [CliffordGate.apply, Pauli.phaseFun, diagZ, h]
      | CZ a b hab =>
        funext i
        by_cases ha : i = a
        · subst ha; simp [CliffordGate.apply, Pauli.czFun, diagZ, hab]
        · by_cases hb : i = b
          · subst hb; simp [CliffordGate.apply, Pauli.czFun, diagZ, ha]
          · simp [CliffordGate.apply, Pauli.czFun, diagZ, ha, hb]
      | _ => exact absurd hg id
    rw [h1, hx, hgx]
    refine ⟨rfl, ?_⟩
    rw [hz, hgx, hgz, List.map_cons, List.sum_cons, add_assoc]

variable [LinearOrder ι]

/-- The gate of the pair `{q, σ q}` of fold `S`: `CZ` on `q` and `σ q` when they differ (else
`S q`, unused). -/
def foldPairGate (σ : ι ≃ ι) (q : ι) : CliffordGate ι :=
  if h : q ≠ σ q then .CZ q (σ q) h else .S q

/-- **Fold-transversal `S` as gates** (Zhou et al., arXiv:2406.17653v2, surface-code transversal
realization): `S` on every qubit fixed by `σ`, then `CZ` on every pair `q < σ q`. -/
noncomputable def foldSGates (σ : ι ≃ ι) : List (CliffordGate ι) :=
  (univ.filter fun q => σ q = q).toList.map CliffordGate.S ++
    (univ.filter fun q => q < σ q).toList.map (foldPairGate σ)

/-- The gates of fold `S` are diagonal. -/
theorem isDiag_foldSGates (σ : ι ≃ ι) : ∀ g ∈ foldSGates σ, IsDiag g := by
  intro g hg
  simp only [foldSGates, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
  · trivial
  · unfold foldPairGate
    split_ifs <;> trivial

/-- The contributions of the gates of fold `S`, at the qubit `i`, add up to `x (σ i)`. -/
theorem sum_diagZ_foldSGates {σ : ι ≃ ι} (hσ : ∀ q, σ (σ q) = q) (x : ι → F2) (i : ι) :
    ((foldSGates σ).map fun g => diagZ g x).sum i = x (σ i) := by
  simp only [foldSGates, List.map_append, List.sum_append, List.map_map, Pi.add_apply]
  rw [Finset.sum_map_toList, Finset.sum_map_toList, Finset.sum_apply, Finset.sum_apply]
  have hpair : ∀ q ∈ univ.filter fun q => q < σ q,
      ((fun g => diagZ g x) ∘ foldPairGate σ) q i =
        (if i = q then x (σ q) else 0) + (if σ i = q then x q else 0) := by
    intro q hq
    have hne : q ≠ σ q := (mem_filter.1 hq).2.ne
    have hinv : (i = σ q) ↔ (σ i = q) :=
      ⟨fun h => by rw [h, hσ], fun h => by rw [← h, hσ]⟩
    simp only [Function.comp, foldPairGate, hne, ne_eq, not_false_eq_true, dite_true, diagZ,
      Pi.add_apply, Pi.single_apply, hinv]
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
  simp only [Function.comp, diagZ, Pi.single_apply, Finset.sum_ite_eq, mem_filter, mem_univ,
    true_and, hσ]
  rcases lt_trichotomy i (σ i) with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]
  · simp [← h]
  · simp [h, h.ne, not_lt.2 h.le]

/-- **The carried operator of fold-transversal `S`** (Zhou et al., arXiv:2406.17653v2,
surface-code transversal realization): for an involution `σ`, the gates of fold `S` map a Pauli
operator `(x, z)` to `(x, z + x ∘ σ) = foldS σ (x, z)`, modulo phases. -/
theorem apply_foldSGates {σ : ι ≃ ι} (hσ : ∀ q, σ (σ q) = q) (P : Pauli ι) :
    ((CliffordCircuit.apply (foldSGates σ) P).x, (CliffordCircuit.apply (foldSGates σ) P).z) =
      foldS σ (P.x, P.z) := by
  obtain ⟨hx, hz⟩ := apply_diagGates _ (isDiag_foldSGates σ) P
  rw [hx, hz]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Pi.add_apply, sum_diagZ_foldSGates hσ, foldS, Function.comp]

/-- **The carried frame of fold-transversal `S` in a labelled circuit** (Zhou et al.,
arXiv:2406.17653v2): the Pauli frame carried through the gates of fold `S` is the image of the
frame under `foldS σ`, modulo phases. -/
theorem fwdS_foldSGates {Mech Lbl : Type*} [Fintype Lbl] [DecidableEq Lbl] {σ : ι ≃ ι}
    (hσ : ∀ q, σ (σ q) = q) (e : Mech → F2) (P : Pauli ι) :
    LOp.fwdS e (LOp.gates (foldSGates σ) : List (LOp ι Mech Lbl)) P.toSymp =
      (CliffordCircuit.apply (foldSGates σ) P).toSymp ∧
      ((CliffordCircuit.apply (foldSGates σ) P).x, (CliffordCircuit.apply (foldSGates σ) P).z) =
        foldS σ (P.x, P.z) :=
  ⟨LOp.fwdS_gates e _ P, apply_foldSGates hσ P⟩

/-- **Transversal `H` as gates**: `H` on every qubit. -/
noncomputable def hLayerGates : List (CliffordGate ι) :=
  LOp.hadGates (univ : Finset ι).toList

/-- **The carried operator of transversal `H`**: it exchanges the `x` and `z` bits; fold `H` is
transversal `H` followed by the relabelling of the qubits by `σ` (Zhou et al.,
arXiv:2406.17653v2, surface-code transversal realization). -/
theorem apply_hLayerGates (σ : ι ≃ ι) (P : Pauli ι) :
    ((CliffordCircuit.apply hLayerGates P).x, (CliffordCircuit.apply hLayerGates P).z) =
      (P.z, P.x) ∧
    foldH σ (P.x, P.z) =
      ((CliffordCircuit.apply hLayerGates P).x ∘ σ,
        (CliffordCircuit.apply hLayerGates P).z ∘ σ) := by
  have h := LOp.apply_hadGates (univ : Finset ι).toList (Finset.nodup_toList _) P
  have h' : CliffordCircuit.apply hLayerGates P = _ := h
  rw [h']
  simp [foldH]

end AFT
