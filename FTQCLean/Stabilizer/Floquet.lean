/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.Distance

/-!
# Dynamical / Floquet Quantum Error-Correcting Codes: The Hastings–Haah Honeycomb Code

The **Hastings–Haah honeycomb code** (Hastings & Haah, *Quantum* **5**, 564 (2021),
`arXiv:2107.02194`; Gidney, Newman, Fowler, & Broughton, `arXiv:2108.10457`; Gottesman,
Chapters 15 / 20) is the prototypical Floquet / dynamical quantum error-correcting code: its
weight-2 check operators generate a gauge group with zero static logical qubits, yet measuring
them in a periodic 3-round schedule (`XX`, `YY`, `ZZ`) dynamically generates and protects `k = 2`
logical qubits on a torus, while implementing a period-3 `e ↔ m` anyon-swap automorphism (and
period-6 logical identity).

We formalize the full honeycomb code family on the periodic `3m × 3n` hexagonal lattice
(`ColorCode2D.HexVert m n`, `ColorCode2D.HexFace m n` from `FTQCLean.Stabilizer.ColorCode`, with
`18 * m * n` physical qubits and `9 * m * n` hexagonal plaquettes for all `m, n ≥ 1`):

1. **3-Edge-Colored Periodic Hexagonal Lattice & Weight-2 Check Operators (`Floquet`)**:
   * `matchPartner m n r : HexFace m n ≃ HexFace m n` defines 3 pairwise edge-disjoint perfect
     matchings (`r : Fin 3`, `0 = Red`, `1 = Green`, `2 = Blue`) forming a proper 3-edge-coloring
     of the honeycomb lattice such that each color-`c` hexagonal face is bounded by 6 alternating
     edges of colors `c + 1` and `c + 2`.
   * `edgeCheck m n r e` defines the weight-2 checks (`XX` for `r = 0`, `YY` for `r = 1`, `ZZ`
     for `r = 2`), and `plaquetteOp m n p` defines the weight-6 hexagonal plaquette operators
     (`-X^{⊗ 6}` on Red faces, `-Y^{⊗ 6}` on Green faces, `-Z^{⊗ 6}` on Blue faces).
   * `plaquette_eq_prod_edges`: every color-`c` plaquette equals the exact product of its 3
     color-`(c + 1)` and 3 color-`(c + 2)` boundary edge checks, is Hermitian, commutes with
     every plaquette and every edge check of all 3 rounds, and lies in the center of the gauge
     group `gaugeGroup m n`.

2. **Instantaneous Stabilizer Groups (`ISG r`), Exact Rank, and `k = 2` Logical Qubits**:
   * On a `3m × 3n` torus, all `9 * m * n` plaquettes multiply to `+1`, while the product of the
     `3 * m * n` color-`r` plaquettes equals `(-1)^{m n}` times the product of all `9 * m * n`
     round-`r` edge checks (`prod_plaquetteOp_all`, `prod_plaquetteOp_color`,
     `prod_edgeCheck_round`). Hence a round-`r` measurement outcome `s : HexFace m n → F2` can be
     consistent with `+1` plaquettes only if `∑ e, s e = (m * n : F2)` (all-zero when `m * n` is
     even, odd parity when `m * n` is odd), and every such `s` is consistent (`isg_well_defined`).
   * `isgWithOutcome m n r s hs` and canonical `isg m n r : StabCode (HexVert m n)` are proved
     well-defined (`-1 ∉ ISG`) via an exact 2-dimensional kernel characterization of the
     `18 * m * n` check generators, immediately yielding exact rank `18 * m * n - 2` and exact
     topological degeneracy `numLogical = 2` for every `m, n ≥ 1` and every round `r : Fin 3`.

3. **Dynamical Measurement Transition (`ISG r → ISG (r + 1)`) and Spacetime Detectors**:
   * `foldMeasure_eq_closure`: general unconditional identity characterizing sequential
     measurements of any pairwise commuting Hermitian family via `Pauli.measureSubgroup`.
   * `isg_transition` & `isg_transition_codeSpace`: measuring all `9 * m * n` round-`(r + 1)` edge
     checks in any order with plaquette-compatible outcomes transforms `isgWithOutcome m n r s hs`
     exactly into `isgWithOutcome m n (r + 1) s' hs'` (both as stabilizer groups and on Hilbert
     code spaces), preserving every plaquette unchanged.
   * `floquetCircuit m n T`, `plaquetteExtractMask`, `spacetimeDetectorMask`, `floquetDetectors`:
     formal multi-round `FlatCircuit` and `DetectorData` (`FTQCLean.Circuit.Dem`), proving both
     that 2-round weight-6 plaquette extractions are deterministic for `isg m n 0` and that
     weight-12 spacetime difference detectors comparing extractions 3 rounds apart satisfy
     `backPropSymp = 0` and are universally deterministic for every initial stabilizer code.

4. **Non-Contractible Logical String Operators and the Period-3 `e ↔ m` Automorphism**:
   * Explicit horizontal (`y = 0`) and vertical (`x = 0`) 6-round logical operator orbits
     `horizLog m n : Fin 6 → Pauli (HexVert m n)` and `vertLog m n : Fin 6 → Pauli (HexVert m n)`
     together with the gauge-commuting inner (fermion) logical operators `innerHoriz`, `innerVert`.
   * `logical_isSymplecticFamily`: at every step `t : Fin 6`, the two horizontal and vertical
     strings form an exact 2-qubit canonical symplectic family in `(isg m n r).normalizer`.
   * `honeycomb_period3_automorphism` & `honeycomb_period6_identity`: tracking any logical
     operator across 3 consecutive rounds (multiplying by active round-`r` edge checks so it
     commutes with round `r + 1`) maps `e_H ↔ m_H` and `e_V ↔ m_V` (strictly distinct logical
     cosets modulo `ISG r`, differing by the nontrivial inner logical operator `innerHoriz` /
     `innerVert`), while 6 consecutive rounds act as the logical identity.

## Main definitions

* `Floquet.matchPartner`, `Floquet.edgeVerts`, `Floquet.faceFalseVerts`: 3-edge-coloring and
  perfect matchings of the periodic `3m × 3n` honeycomb lattice.
* `Floquet.edgeCheck`, `Floquet.plaquetteOp`, `Floquet.gaugeGroup`: weight-2 edge checks,
  weight-6 plaquettes, and gauge group.
* `Floquet.isgWithOutcome`, `Floquet.isg`: Instantaneous Stabilizer Group at round `r : Fin 3`.
* `Floquet.foldMeasure`, `Floquet.IsCompatibleOutcome`, `Floquet.roundColor`,
  `Floquet.floquetCircuit`, `Floquet.plaquetteExtractMask`, `Floquet.spacetimeDetectorMask`,
  `Floquet.floquetDetectors`: multi-round measurement dynamics and spacetime DEM detectors.
* `Floquet.horizLog`, `Floquet.vertLog`, `Floquet.innerHoriz`, `Floquet.innerVert`: 6-round
  non-contractible logical string orbits and inner (fermion) logical operators.

## Main statements

* `Floquet.plaquette_eq_prod_edges`, `Floquet.plaquetteOp_mem_gaugeGroup`,
  `Floquet.plaquetteOp_commute_gaugeGroup`: plaquette factorization and gauge-group center.
* `Floquet.isg_well_defined`, `Floquet.isg_rank`, `Floquet.isg_numLogical_eq_two`: well-defined
  instantaneous stabilizer groups with exact rank `18 * m * n - 2` and `k = 2` logical qubits.
* `Floquet.isg_transition`, `Floquet.isg_transition_codeSpace`: exact one-round measurement
  transition `ISG r → ISG (r + 1)`.
* `Floquet.backPropSymp_spacetimeDetectorMask_eq_zero`,
  `Floquet.deterministicCheck_spacetimeDetectorMask`: universally deterministic weight-12
  spacetime detectors.
* `Floquet.logical_isSymplecticFamily`, `Floquet.honeycomb_period3_automorphism`,
  `Floquet.honeycomb_period6_identity`: canonical 2-qubit logical operators, nontrivial period-3
  `e ↔ m` automorphism, and period-6 logical identity.
-/

open Finset Matrix Module ColorCode2D

namespace Floquet

/-! ### Auxiliary `Fin 3`, `noncommProd`, Pauli-on-Finset, and `ZMod` arithmetic lemmas -/

private theorem fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  fin_cases r <;> simp

section NoncommHelpers

variable {G α β : Type*} [Group G]

private theorem noncommProd_mem_subgroup (H : Subgroup G) (s : Finset α) (f : α → G)
    (hf : (s : Set α).Pairwise (Function.onFun Commute f)) (hmem : ∀ a ∈ s, f a ∈ H) :
    s.noncommProd f hf ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; exact H.one_mem
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hf ha]
    exact H.mul_mem (hmem a (Finset.mem_insert_self a s))
      (ih _ fun b hb => hmem b (Finset.mem_insert_of_mem hb))

private theorem commute_noncommProd_right (Q : G) (s : Finset α) (f : α → G)
    (hf : (s : Set α).Pairwise (Function.onFun Commute f))
    (hc : ∀ a ∈ s, Commute Q (f a)) :
    Commute Q (s.noncommProd f hf) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; exact Commute.one_right Q
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hf ha]
    exact (hc a (Finset.mem_insert_self a s)).mul_right
      (ih _ fun b hb => hc b (Finset.mem_insert_of_mem hb))

private theorem commute_noncommProd_left (Q : G) (s : Finset α) (f : α → G)
    (hf : (s : Set α).Pairwise (Function.onFun Commute f))
    (hc : ∀ a ∈ s, Commute (f a) Q) :
    Commute (s.noncommProd f hf) Q :=
  (commute_noncommProd_right Q s f hf fun a ha => (hc a ha).symm).symm

private theorem noncommProd_map_eq (s : Finset α) (e : α ↪ β) (f : β → G)
    (hc : ∀ x y, Commute (f x) (f y))
    (hf : ((s.map e : Finset β) : Set β).Pairwise (Function.onFun Commute f))
    (hfe : (s : Set α).Pairwise (Function.onFun Commute (f ∘ e))) :
    (s.map e).noncommProd f hf = s.noncommProd (f ∘ e) hfe := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp [Finset.map_empty]
  | insert a s ha ih =>
    have hmap : (insert a s).map e = insert (e a) (s.map e) := Finset.map_insert e a s
    have hnot : e a ∉ s.map e := by simp [ha]
    have hpw : ((insert (e a) (s.map e) : Finset β) : Set β).Pairwise (Function.onFun Commute f) :=
      fun _ _ _ _ _ => hc _ _
    have h1 : ((insert a s).map e).noncommProd f hf =
        (insert (e a) (s.map e)).noncommProd f hpw := by
      simp [hmap]
    rw [h1, Finset.noncommProd_insert_of_notMem (s.map e) (e a) f hpw hnot,
      Finset.noncommProd_insert_of_notMem s a (f ∘ e) hfe ha,
      ih (fun _ _ _ _ _ => hc _ _) (fun _ _ _ _ _ => hc _ _)]
    rfl

end NoncommHelpers

section PauliOnFinset

variable {ι : Type*} [DecidableEq ι]

/-- Single-qubit Pauli operator of color `r : Fin 3` (`0 ↦ X`, `1 ↦ Y`, `2 ↦ Z`) at site `v`. -/
def pauliAt (r : Fin 3) (v : ι) : Pauli ι :=
  match r with
  | ⟨0, _⟩ => Pauli.X v
  | ⟨1, _⟩ => Pauli.Y v
  | ⟨2, _⟩ => Pauli.Z v

/-- Symplectic vector of the uniform color-`r` Pauli operator supported on `s : Finset ι`:
`X^{⊗ s}` for `r = 0`, `Y^{⊗ s}` for `r = 1`, `Z^{⊗ s}` for `r = 2`. -/
def sympOn (r : Fin 3) (s : Finset ι) : Symp ι F2 :=
  match r with
  | ⟨0, _⟩ => Symp.mk (colorIndicator s) 0
  | ⟨1, _⟩ => Symp.mk (colorIndicator s) (colorIndicator s)
  | ⟨2, _⟩ => Symp.mk 0 (colorIndicator s)

theorem colorIndicator_union_of_disjoint {s t : Finset ι} (h : Disjoint s t) :
    colorIndicator (s ∪ t) = colorIndicator s + colorIndicator t := by
  funext v
  by_cases hs : v ∈ s
  · have ht : v ∉ t := Finset.disjoint_left.1 h hs
    simp [colorIndicator, hs, ht]
  · by_cases ht : v ∈ t <;> simp [colorIndicator, hs, ht]

theorem sympOn_add_sympOn_succ (r : Fin 3) (s : Finset ι) :
    sympOn (r + 1) s + sympOn (r + 2) s = sympOn r s := by
  rcases fin3_cases r with rfl | rfl | rfl <;>
    apply Symp.ext_xz <;>
    simp [sympOn, F2.vec_add_self]

theorem sympOn_add_colorIndicator (r : Fin 3) {s₁ s₂ s₃ : Finset ι}
    (h : colorIndicator s₁ + colorIndicator s₂ = colorIndicator s₃) :
    sympOn r s₁ + sympOn r s₂ = sympOn r s₃ := by
  rcases fin3_cases r with rfl | rfl | rfl <;> simp [sympOn, h]

variable [Fintype ι]

/-- Uniform Hermitian Pauli operator of color `r : Fin 3` supported on `s : Finset ι`:
`X^{⊗ s}` (`r = 0`), `Y^{⊗ s}` (`r = 1`), `Z^{⊗ s}` (`r = 2`). -/
def pauliOn (r : Fin 3) (s : Finset ι) : Pauli ι :=
  Pauli.herm (sympOn r s)

theorem pauliOn_isHermitian (r : Fin 3) (s : Finset ι) : (pauliOn r s).IsHermitian :=
  Pauli.isHermitian_herm (sympOn r s)

@[simp] theorem toSymp_pauliOn (r : Fin 3) (s : Finset ι) : (pauliOn r s).toSymp = sympOn r s :=
  Pauli.toSymp_herm (sympOn r s)

@[simp] theorem pauliOn_empty (r : Fin 3) : pauliOn r (∅ : Finset ι) = 1 := by
  have h0 : colorIndicator (∅ : Finset ι) = 0 := by funext v; simp [colorIndicator]
  rcases fin3_cases r with rfl | rfl | rfl <;> simp [pauliOn, sympOn, h0, Pauli.herm_zero]

theorem numY_sympOn (r : Fin 3) (s : Finset ι) :
    Pauli.numY (sympOn r s) = if r = 1 then s.card else 0 := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simp [sympOn, Pauli.numY]
  · simp only [↓reduceIte, sympOn, Pauli.numY, Symp.mk_inl, Symp.mk_inr, and_self]
    refine congrArg Finset.card (Finset.ext fun v => ?_)
    by_cases hv : v ∈ s <;> simp [colorIndicator, hv]
  · simp [sympOn, Pauli.numY]

theorem pauliOn_zero_eq (s : Finset ι) : pauliOn 0 s = Pauli.ofX (colorIndicator s) := by
  ext1
  · rfl
  · rfl
  · simp [pauliOn, numY_sympOn]

theorem pauliOn_one_eq (s : Finset ι) :
    pauliOn 1 s = ⟨colorIndicator s, colorIndicator s, (s.card : ZMod 4)⟩ := by
  ext1
  · rfl
  · rfl
  · simp [pauliOn, numY_sympOn]

theorem pauliOn_two_eq (s : Finset ι) : pauliOn 2 s = Pauli.ofZ (colorIndicator s) := by
  ext1
  · rfl
  · rfl
  · simp [pauliOn, numY_sympOn]

theorem pauliOn_union_of_disjoint (r : Fin 3) {s t : Finset ι} (h : Disjoint s t) :
    pauliOn r (s ∪ t) = pauliOn r s * pauliOn r t := by
  have hind := colorIndicator_union_of_disjoint h
  have hdot : colorIndicator s ⬝ᵥ colorIndicator t = 0 := by
    rw [dotProduct_colorIndicator, Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty,
      Nat.cast_zero]
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [pauliOn_zero_eq, pauliOn_zero_eq, pauliOn_zero_eq, hind, GenPauli.ofX_add]
  · rw [pauliOn_one_eq, pauliOn_one_eq, pauliOn_one_eq]
    ext1
    · exact hind
    · exact hind
    · simp only [GenPauli.mul_phase, hdot, F2.toPhase_zero, add_zero,
        Finset.card_union_of_disjoint h, Nat.cast_add]
  · rw [pauliOn_two_eq, pauliOn_two_eq, pauliOn_two_eq, hind, GenPauli.ofZ_add]

theorem pauliOn_singleton (r : Fin 3) (v : ι) : pauliOn r {v} = pauliAt r v := by
  have hind : colorIndicator ({v} : Finset ι) = Pi.single v (1 : F2) := by
    funext w
    by_cases hw : w = v <;> simp [colorIndicator, hw]
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [pauliOn_zero_eq, hind]; rfl
  · rw [pauliOn_one_eq, hind]
    ext1 <;> simp [pauliAt, Pauli.Y]
  · rw [pauliOn_two_eq, hind]; rfl

theorem pauliOn_pair (r : Fin 3) {u v : ι} (huv : u ≠ v) :
    pauliOn r {u, v} = pauliAt r u * pauliAt r v := by
  rw [show ({u, v} : Finset ι) = {u} ∪ {v} by ext x; simp,
    pauliOn_union_of_disjoint r (Finset.disjoint_singleton.2 huv),
    pauliOn_singleton, pauliOn_singleton]

/-- Exact symplectic pairing between two uniform color-`r` Pauli operators: zero if they share the
same Pauli type, and the intersection cardinality modulo `2` otherwise. -/
theorem form_sympOn (r₁ r₂ : Fin 3) (s₁ s₂ : Finset ι) :
    Symp.form (sympOn r₁ s₁) (sympOn r₂ s₂) =
      if r₁ = r₂ then 0 else ((s₁ ∩ s₂).card : F2) := by
  rcases fin3_cases r₁ with rfl | rfl | rfl <;>
    rcases fin3_cases r₂ with rfl | rfl | rfl <;>
    simp [sympOn, Symp.form_eq_add, dotProduct_colorIndicator, Finset.inter_comm, F2.add_self]

/-- Two uniform color-`r` Pauli operators commute iff they have the same Pauli type or their
supports intersect in an even number of qubits. -/
theorem commute_pauliOn_iff (r₁ r₂ : Fin 3) (s₁ s₂ : Finset ι) :
    Commute (pauliOn r₁ s₁) (pauliOn r₂ s₂) ↔ r₁ = r₂ ∨ 2 ∣ (s₁ ∩ s₂).card := by
  rw [Pauli.commute_iff, toSymp_pauliOn, toSymp_pauliOn, form_sympOn]
  by_cases h : r₁ = r₂
  · simp [h]
  · simp [h, ZMod.natCast_eq_zero_iff]

theorem commute_pauliOn_same (r : Fin 3) (s₁ s₂ : Finset ι) :
    Commute (pauliOn r s₁) (pauliOn r s₂) :=
  (commute_pauliOn_iff r r s₁ s₂).2 (Or.inl rfl)

theorem pauliOn_biUnion_of_pairwiseDisjoint {α : Type*} (r : Fin 3)
    (t : Finset α) (f : α → Finset ι)
    (hdisj : (t : Set α).PairwiseDisjoint f) :
    pauliOn r (t.biUnion f) =
      t.noncommProd (fun a => pauliOn r (f a))
        (Pauli.setPairwise_commute (fun a b => commute_pauliOn_same r (f a) (f b)) _) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, pauliOn_empty, Finset.noncommProd_empty]
  | insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.noncommProd_insert_of_notMem t a _ _ ha]
    have hdisj_a : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [pauliOn_union_of_disjoint r hdisj_a, ih (hdisj.subset (Finset.subset_insert a t))]

/-- Cyclic multiplication rule for uniform Pauli operators on the same support `s`:
`pauliOn (r + 1) s * pauliOn (r + 2) s = i^{|s|} * pauliOn r s`. -/
theorem pauliOn_mul_pauliOn_succ (r : Fin 3) (s : Finset ι) :
    pauliOn (r + 1) s * pauliOn (r + 2) s =
      Pauli.scalar (s.card : ZMod 4) * pauliOn r s := by
  have hself : colorIndicator s ⬝ᵥ colorIndicator s = (s.card : F2) := by
    rw [dotProduct_colorIndicator, Finset.inter_self]
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
      pauliOn_one_eq, pauliOn_two_eq, pauliOn_zero_eq]
    ext1
    · simp
    · simp [F2.vec_add_self]
    · simp
  · rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
      pauliOn_two_eq, pauliOn_zero_eq, pauliOn_one_eq]
    ext1
    · simp
    · simp
    · simp only [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofX_phase, add_zero,
        GenPauli.ofZ_z, GenPauli.ofX_x, hself, zero_add, GenPauli.scalar_phase, GenPauli.scalar_z,
        zero_dotProduct, F2.toPhase_zero]
      exact (Pauli.natCast_add_natCast_eq_toPhase s.card).symm
  · rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide,
      pauliOn_zero_eq, pauliOn_one_eq, pauliOn_two_eq]
    ext1
    · simp [F2.vec_add_self]
    · simp
    · simp

/-- On a 6-qubit support (such as a hexagonal plaquette), `i^6 = -1`, so
`pauliOn (r + 1) s * pauliOn (r + 2) s = -pauliOn r s`. -/
theorem pauliOn_mul_pauliOn_of_card_six (r : Fin 3) {s : Finset ι} (hs : s.card = 6) :
    pauliOn (r + 1) s * pauliOn (r + 2) s = -pauliOn r s := by
  rw [pauliOn_mul_pauliOn_succ, hs, show ((6 : ℕ) : ZMod 4) = 2 by decide,
    ← GenPauli.neg_eq_scalar_mul]

/-- Triple product identity: `X^{⊗ s} * Y^{⊗ s} * Z^{⊗ s} = i^{|s|} I`. -/
theorem pauliOn_triple_prod (s : Finset ι) :
    pauliOn 0 s * pauliOn 1 s * pauliOn 2 s = Pauli.scalar (s.card : ZMod 4) := by
  have h01 := pauliOn_mul_pauliOn_succ 2 s
  rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] at h01
  rw [h01, mul_assoc, GenPauli.isHermitian_iff_mul_self.1 (pauliOn_isHermitian 2 s), mul_one]

end PauliOnFinset

section HexArithmetic

private theorem zmod_one_ne_zero {k : ℕ} (hk : 3 ≤ k) : (1 : ZMod k) ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_neg_one_ne_zero {k : ℕ} (hk : 3 ≤ k) : (-1 : ZMod k) ≠ 0 :=
  fun h => zmod_one_ne_zero hk (neg_eq_zero.1 h)

private theorem zmod_sub_one_ne_self {k : ℕ} (hk : 3 ≤ k) (a : ZMod k) : a - 1 ≠ a := by
  intro h
  have h0 : (-1 : ZMod k) = 0 := by
    have h1 := congrArg (· - a) h
    simpa [sub_eq_add_neg, add_comm] using h1
  exact zmod_neg_one_ne_zero hk h0

private theorem zmod_add_one_ne_self {k : ℕ} (hk : 3 ≤ k) (a : ZMod k) : a + 1 ≠ a := by
  intro h
  have h0 : (1 : ZMod k) = 0 := by
    have h1 := congrArg (· - a) h
    simpa [add_comm] using h1
  exact zmod_one_ne_zero hk h0

private theorem hexColor_sub_left (m n : ℕ) (a : ZMod (3 * m)) (b : ZMod (3 * n)) :
    hexColor m n (a - 1, b) = hexColor m n (a, b) - 1 := by
  change (hexMod3 m (a - 1) - hexMod3 n b : ZMod 3) =
    (hexMod3 m a - hexMod3 n b : ZMod 3) - 1
  rw [map_sub, map_one]
  ring

private theorem hexColor_add_left (m n : ℕ) (a : ZMod (3 * m)) (b : ZMod (3 * n)) :
    hexColor m n (a + 1, b) = hexColor m n (a, b) + 1 := by
  change (hexMod3 m (a + 1) - hexMod3 n b : ZMod 3) =
    (hexMod3 m a - hexMod3 n b : ZMod 3) + 1
  rw [map_add, map_one]
  ring

private theorem hexColor_sub_right (m n : ℕ) (a : ZMod (3 * m)) (b : ZMod (3 * n)) :
    hexColor m n (a, b - 1) = hexColor m n (a, b) + 1 := by
  change (hexMod3 m a - hexMod3 n (b - 1) : ZMod 3) =
    (hexMod3 m a - hexMod3 n b : ZMod 3) + 1
  rw [map_sub, map_one]
  ring

private theorem hexColor_add_right (m n : ℕ) (a : ZMod (3 * m)) (b : ZMod (3 * n)) :
    hexColor m n (a, b + 1) = hexColor m n (a, b) - 1 := by
  change (hexMod3 m a - hexMod3 n (b + 1) : ZMod 3) =
    (hexMod3 m a - hexMod3 n b : ZMod 3) - 1
  rw [map_add, map_one]
  ring

private theorem hexColor_add_diag (m n : ℕ) (a : ZMod (3 * m)) (b : ZMod (3 * n)) :
    hexColor m n (a + 1, b + 1) = hexColor m n (a, b) := by
  change (hexMod3 m (a + 1) - hexMod3 n (b + 1) : ZMod 3) =
    (hexMod3 m a - hexMod3 n b : ZMod 3)
  rw [map_add, map_add, map_one, map_one]
  ring

end HexArithmetic

/-! ### Part 1: 3-Edge-Colored Periodic Hexagonal Lattice & Weight-2 Check Operators -/

section Lattice

/-- Forward map of the color-`r` perfect matching on `HexVert m n`: maps the `false`-endpoint
`(x, y)` of a color-`r` edge to the coordinates `(x', y')` of its `true`-endpoint. -/
def matchPartnerFun (m n : ℕ) (r : Fin 3) (e : HexFace m n) : HexFace m n :=
  match r - hexColor m n e with
  | ⟨0, _⟩ => e
  | ⟨1, _⟩ => (e.1 - 1, e.2)
  | ⟨2, _⟩ => (e.1, e.2 - 1)

/-- Inverse map of the color-`r` perfect matching: maps a `true`-endpoint `(x', y')` back to its
paired `false`-endpoint `(x, y)`. -/
def matchPartnerInv (m n : ℕ) (r : Fin 3) (v : HexFace m n) : HexFace m n :=
  match r - hexColor m n v with
  | ⟨0, _⟩ => v
  | ⟨1, _⟩ => (v.1, v.2 + 1)
  | ⟨2, _⟩ => (v.1 + 1, v.2)

private theorem fin3_sub_sub_one {a b : Fin 3} (h : a - b = 1) : a - (b - 1) = 2 := by
  revert a b h; decide

private theorem fin3_sub_add_one {a b : Fin 3} (h : a - b = 2) : a - (b + 1) = 1 := by
  revert a b h; decide

private theorem matchPartner_left_inv (m n : ℕ) (r : Fin 3) (e : HexFace m n) :
    matchPartnerInv m n r (matchPartnerFun m n r e) = e := by
  rcases e with ⟨x, y⟩
  unfold matchPartnerFun matchPartnerInv
  rcases fin3_cases (r - hexColor m n (x, y)) with hd | hd | hd
  · simp [hd]
  · simp [hd, hexColor_sub_left, fin3_sub_sub_one hd]
  · simp [hd, hexColor_sub_right, fin3_sub_add_one hd]

private theorem matchPartner_right_inv (m n : ℕ) (r : Fin 3) (v : HexFace m n) :
    matchPartnerFun m n r (matchPartnerInv m n r v) = v := by
  rcases v with ⟨x, y⟩
  unfold matchPartnerFun matchPartnerInv
  rcases fin3_cases (r - hexColor m n (x, y)) with hd | hd | hd
  · simp [hd]
  · simp [hd, hexColor_add_right, fin3_sub_sub_one hd]
  · simp [hd, hexColor_add_left, fin3_sub_add_one hd]

/-- The color-`r` perfect matching bijection `HexFace m n ≃ HexFace m n` pairing each `false`
vertex `(x, y, false)` with its unique color-`r` neighbor `(x', y', true)`. -/
def matchPartner (m n : ℕ) (r : Fin 3) : HexFace m n ≃ HexFace m n where
  toFun := matchPartnerFun m n r
  invFun := matchPartnerInv m n r
  left_inv := matchPartner_left_inv m n r
  right_inv := matchPartner_right_inv m n r

/-- The 2-element qubit support of the color-`r` edge anchored at `false` vertex `e`. -/
def edgeVerts (m n : ℕ) (r : Fin 3) (e : HexFace m n) : Finset (HexVert m n) :=
  {(e.1, e.2, false), ((matchPartner m n r e).1, (matchPartner m n r e).2, true)}

/-- Every honeycomb edge contains exactly `2` vertices (one on each sublattice). -/
theorem edgeVerts_card (m n : ℕ) (r : Fin 3) (e : HexFace m n) :
    (edgeVerts m n r e).card = 2 := by
  rw [edgeVerts, Finset.card_pair]
  simp

/-- Distinct color-`r` edges are pairwise vertex-disjoint. -/
theorem edgeVerts_disjoint (m n : ℕ) (r : Fin 3) {e₁ e₂ : HexFace m n} (h : e₁ ≠ e₂) :
    Disjoint (edgeVerts m n r e₁) (edgeVerts m n r e₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
  rcases hv₁ with rfl | rfl <;> rcases hv₂ with hv₂ | hv₂
  · apply h
    ext
    · exact (Prod.mk.inj hv₂).1
    · exact (Prod.mk.inj (Prod.mk.inj hv₂).2).1
  · simp at hv₂
  · simp at hv₂
  · apply h
    apply (matchPartner m n r).injective
    ext
    · exact (Prod.mk.inj hv₂).1
    · exact (Prod.mk.inj (Prod.mk.inj hv₂).2).1

theorem edgeVerts_pairwiseDisjoint (m n : ℕ) (r : Fin 3) (s : Finset (HexFace m n)) :
    (s : Set (HexFace m n)).PairwiseDisjoint (edgeVerts m n r) :=
  fun _ _ _ _ hne => edgeVerts_disjoint m n r hne

/-- The color-`r` edges form a **perfect matching** covering all `18 * m * n` vertices. -/
theorem biUnion_edgeVerts_univ (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (Finset.univ : Finset (HexFace m n)).biUnion (edgeVerts m n r) = Finset.univ := by
  ext ⟨x, y, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  cases b
  · exact ⟨(x, y), by simp [edgeVerts]⟩
  · refine ⟨(matchPartner m n r).symm (x, y), ?_⟩
    simp [edgeVerts]

/-- Proper 3-edge-coloring: at every `false`-vertex, the 3 incident edges of colors `0, 1, 2`
have pairwise distinct `true`-endpoints (hence the 3 perfect matchings are edge-disjoint). -/
theorem matchPartner_ne_of_color_ne (m n : ℕ) [NeZero m] [NeZero n] {r₁ r₂ : Fin 3}
    (hr : r₁ ≠ r₂) (e : HexFace m n) :
    matchPartner m n r₁ e ≠ matchPartner m n r₂ e := by
  rcases e with ⟨x, y⟩
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have ha : x - 1 ≠ x := zmod_sub_one_ne_self hm3 x
  have hb : y - 1 ≠ y := zmod_sub_one_ne_self hn3 y
  have hd : r₁ - hexColor m n (x, y) ≠ r₂ - hexColor m n (x, y) := fun h => hr (sub_left_inj.1 h)
  change matchPartnerFun m n r₁ (x, y) ≠ matchPartnerFun m n r₂ (x, y)
  unfold matchPartnerFun
  rcases fin3_cases (r₁ - hexColor m n (x, y)) with h1 | h1 | h1 <;>
    rcases fin3_cases (r₂ - hexColor m n (x, y)) with h2 | h2 | h2 <;>
    simp [h1, h2, ha, hb, ha.symm, hb.symm] at hd ⊢

theorem edgeVerts_ne_of_color_ne (m n : ℕ) [NeZero m] [NeZero n] {r₁ r₂ : Fin 3}
    (hr : r₁ ≠ r₂) (e₁ e₂ : HexFace m n) :
    edgeVerts m n r₁ e₁ ≠ edgeVerts m n r₂ e₂ := by
  intro heq
  have h1 : (e₁.1, e₁.2, false) ∈ edgeVerts m n r₂ e₂ := heq ▸ (by simp [edgeVerts])
  simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, and_false, or_false, and_true] at h1
  have he : e₁ = e₂ := Prod.ext h1.1 h1.2
  subst he
  have h2 : ((matchPartner m n r₁ e₁).1, (matchPartner m n r₁ e₁).2, true) ∈
      edgeVerts m n r₂ e₁ := heq ▸ (by simp [edgeVerts])
  simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.true_eq_false, and_false, false_or, and_true] at h2
  exact matchPartner_ne_of_color_ne m n hr e₁ (Prod.ext h2.1 h2.2)

/-- The 3 `false`-sublattice vertices of hexagonal face `p = (a, b)`: these simultaneously index
the 3 boundary edges of color `hexColor p + 1` and the 3 boundary edges of color `hexColor p + 2`
around `p`. -/
def faceFalseVerts (m n : ℕ) (p : HexFace m n) : Finset (HexFace m n) :=
  {(p.1, p.2), (p.1 - 1, p.2), (p.1, p.2 - 1)}

theorem faceFalseVerts_card (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    (faceFalseVerts m n p).card = 3 := by
  rcases p with ⟨a, b⟩
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have ha : a - 1 ≠ a := zmod_sub_one_ne_self hm3 a
  have hb : b - 1 ≠ b := zmod_sub_one_ne_self hn3 b
  rw [faceFalseVerts, Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
    Finset.card_insert_of_notMem (by simp [ha, hb.symm]), Finset.card_singleton]

private theorem matchPartner_on_faceFalseVerts (m n : ℕ) (p : HexFace m n) {r : Fin 3}
    (hr : r ≠ hexColor m n p) :
    (r = hexColor m n p + 1 ∧
      matchPartner m n r (p.1, p.2) = (p.1 - 1, p.2) ∧
      matchPartner m n r (p.1 - 1, p.2) = (p.1 - 1, p.2 - 1) ∧
      matchPartner m n r (p.1, p.2 - 1) = (p.1, p.2 - 1)) ∨
    (r = hexColor m n p + 2 ∧
      matchPartner m n r (p.1, p.2) = (p.1, p.2 - 1) ∧
      matchPartner m n r (p.1 - 1, p.2) = (p.1 - 1, p.2) ∧
      matchPartner m n r (p.1, p.2 - 1) = (p.1 - 1, p.2 - 1)) := by
  set c : Fin 3 := hexColor m n p
  have hc0 : hexColor m n (p.1, p.2) = c := rfl
  have hc1 : hexColor m n (p.1 - 1, p.2) = c - 1 := hexColor_sub_left m n p.1 p.2
  have hc2 : hexColor m n (p.1, p.2 - 1) = c + 1 := hexColor_sub_right m n p.1 p.2
  have hdiff : r = c + 1 ∨ r = c + 2 := by
    have hne : r ≠ c := hr
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with hc | hc | hc <;>
      simp [hc] at hne ⊢
  rcases hdiff with hr1 | hr2
  · left
    refine ⟨hr1, ?_, ?_, ?_⟩
    · change matchPartnerFun m n r (p.1, p.2) = (p.1 - 1, p.2)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1, p.2) = 1 := by
        rw [hc0, hr1]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
    · change matchPartnerFun m n r (p.1 - 1, p.2) = (p.1 - 1, p.2 - 1)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1 - 1, p.2) = 2 := by
        rw [hc1, hr1]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
    · change matchPartnerFun m n r (p.1, p.2 - 1) = (p.1, p.2 - 1)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1, p.2 - 1) = 0 := by
        rw [hc2, hr1]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
  · right
    refine ⟨hr2, ?_, ?_, ?_⟩
    · change matchPartnerFun m n r (p.1, p.2) = (p.1, p.2 - 1)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1, p.2) = 2 := by
        rw [hc0, hr2]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
    · change matchPartnerFun m n r (p.1 - 1, p.2) = (p.1 - 1, p.2)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1 - 1, p.2) = 0 := by
        rw [hc1, hr2]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
    · change matchPartnerFun m n r (p.1, p.2 - 1) = (p.1 - 1, p.2 - 1)
      unfold matchPartnerFun
      have hd : r - hexColor m n (p.1, p.2 - 1) = 1 := by
        rw [hc2, hr2]; rcases fin3_cases c with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]

/-- For every face `p` and every color `r ≠ hexColor p`, the 3 boundary edges of color `r`
partition the 6 vertices of `hexFace m n p`. -/
theorem biUnion_faceFalseVerts_edgeVerts (m n : ℕ) (p : HexFace m n) {r : Fin 3}
    (hr : r ≠ hexColor m n p) :
    (faceFalseVerts m n p).biUnion (edgeVerts m n r) = hexFace m n p := by
  rcases matchPartner_on_faceFalseVerts m n p hr with
    ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ <;>
  · ext v
    rw [faceFalseVerts, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
    simp only [edgeVerts, h1, h2, h3, hexFace, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto

/-- Every edge of color `r ≠ hexColor p` is either contained in `hexFace m n p` (iff its
`false`-endpoint lies in `faceFalseVerts m n p`) or disjoint from `hexFace m n p`. -/
theorem edgeVerts_subset_or_disjoint_hexFace (m n : ℕ) (p : HexFace m n) {r : Fin 3}
    (hr : r ≠ hexColor m n p) (e : HexFace m n) :
    (e ∈ faceFalseVerts m n p ∧ edgeVerts m n r e ⊆ hexFace m n p) ∨
      (e ∉ faceFalseVerts m n p ∧ Disjoint (edgeVerts m n r e) (hexFace m n p)) := by
  by_cases he : e ∈ faceFalseVerts m n p
  · left
    refine ⟨he, ?_⟩
    rw [← biUnion_faceFalseVerts_edgeVerts m n p hr]
    exact Finset.subset_biUnion_of_mem _ he
  · right
    refine ⟨he, ?_⟩
    rw [← biUnion_faceFalseVerts_edgeVerts m n p hr, Finset.disjoint_biUnion_right]
    intro e' he'
    exact edgeVerts_disjoint m n r (fun h => he (h ▸ he'))

theorem edgeVerts_inter_hexFace_even (m n : ℕ) (p : HexFace m n) {r : Fin 3}
    (hr : r ≠ hexColor m n p) (e : HexFace m n) :
    2 ∣ (edgeVerts m n r e ∩ hexFace m n p).card := by
  rcases edgeVerts_subset_or_disjoint_hexFace m n p hr e with ⟨_, hsub⟩ | ⟨_, hdisj⟩
  · rw [Finset.inter_eq_left.2 hsub, edgeVerts_card]
  · rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty]
    exact dvd_zero 2

/-- The unique hexagonal face of color `c` containing the `false`-vertex `(x, y, false)`. -/
def faceOfColorFalse (m n : ℕ) (c : Fin 3) (e : HexFace m n) : HexFace m n :=
  match c - hexColor m n e with
  | ⟨0, _⟩ => e
  | ⟨1, _⟩ => (e.1 + 1, e.2)
  | ⟨2, _⟩ => (e.1, e.2 + 1)

theorem hexColor_faceOfColorFalse (m n : ℕ) (c : Fin 3) (e : HexFace m n) :
    hexColor m n (faceOfColorFalse m n c e) = c := by
  rcases e with ⟨x, y⟩
  unfold faceOfColorFalse
  rcases fin3_cases (c - hexColor m n (x, y)) with hd | hd | hd
  · simp only [hd]
    exact (sub_eq_zero.1 hd).symm
  · simp only [hd, hexColor_add_left]
    rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases (hexColor m n (x, y)) with h | h | h <;> rw [h] at hd ⊢ <;>
      first | decide | exact absurd hd (by decide)
  · simp only [hd, hexColor_add_right]
    rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases (hexColor m n (x, y)) with h | h | h <;> rw [h] at hd ⊢ <;>
      first | decide | exact absurd hd (by decide)

theorem mem_faceFalseVerts_iff_eq_faceOfColorFalse (m n : ℕ)
    {p : HexFace m n} {c : Fin 3} (hp : hexColor m n p = c) (e : HexFace m n) :
    e ∈ faceFalseVerts m n p ↔ p = faceOfColorFalse m n c e := by
  have h1 : e ∈ faceFalseVerts m n p ↔
      (p.1 = e.1 ∧ p.2 = e.2) ∨ (p.1 = e.1 + 1 ∧ p.2 = e.2) ∨ (p.1 = e.1 ∧ p.2 = e.2 + 1) := by
    simp only [faceFalseVerts, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨eq_add_of_sub_eq h1.symm, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, eq_add_of_sub_eq h2.symm⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨by rw [h1]; ring, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, by rw [h2]; ring⟩)
  rw [h1]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hp_eq : p = e := Prod.ext h1 h2
      subst hp_eq
      unfold faceOfColorFalse
      rw [← hp, sub_self]
    · have hp_eq : p = (e.1 + 1, e.2) := Prod.ext h1 h2
      subst hp_eq
      unfold faceOfColorFalse
      have hd : c - hexColor m n e = 1 := by
        rw [← hp, hexColor_add_left]
        rcases fin3_cases (hexColor m n e) with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
    · have hp_eq : p = (e.1, e.2 + 1) := Prod.ext h1 h2
      subst hp_eq
      unfold faceOfColorFalse
      have hd : c - hexColor m n e = 2 := by
        rw [← hp, hexColor_add_right]
        rcases fin3_cases (hexColor m n e) with hc | hc | hc <;> rw [hc] <;> decide
      simp [hd]
  · intro heq
    subst heq
    unfold faceOfColorFalse
    rcases fin3_cases (c - hexColor m n e) with hd | hd | hd <;> simp [hd]

/-- Faces of a fixed color `c` have pairwise disjoint `faceFalseVerts` covering all of
`HexFace m n`. -/
theorem faceFalseVerts_pairwiseDisjoint_of_color (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) :
    ((Finset.univ.filter fun p : HexFace m n => hexColor m n p = c) :
      Set (HexFace m n)).PairwiseDisjoint (faceFalseVerts m n) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_faceFalseVerts_iff_eq_faceOfColorFalse m n hp₁.2] at he₁
  rw [mem_faceFalseVerts_iff_eq_faceOfColorFalse m n hp₂.2] at he₂
  exact hne (he₁.trans he₂.symm)

theorem biUnion_faceFalseVerts_of_color (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) :
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).biUnion (faceFalseVerts m n) =
      Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨faceOfColorFalse m n c e, hexColor_faceOfColorFalse m n c e,
    (mem_faceFalseVerts_iff_eq_faceOfColorFalse m n
      (hexColor_faceOfColorFalse m n c e) e).2 rfl⟩

/-- The `3 * m * n` hexagonal faces of any fixed color `c : Fin 3` are pairwise vertex-disjoint
and partition all `18 * m * n` qubits. -/
theorem biUnion_hexFace_of_color (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) :
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).biUnion (hexFace m n) =
      Finset.univ := by
  have hr : c + 1 ≠ c := by rcases fin3_cases c with rfl | rfl | rfl <;> decide
  calc (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).biUnion (hexFace m n)
      = (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).biUnion
          (fun p => (faceFalseVerts m n p).biUnion (edgeVerts m n (c + 1))) := by
        refine Finset.biUnion_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        exact (biUnion_faceFalseVerts_edgeVerts m n p (hp.2 ▸ hr)).symm
    _ = ((Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).biUnion
          (faceFalseVerts m n)).biUnion (edgeVerts m n (c + 1)) := by
        rw [Finset.biUnion_biUnion]
    _ = (Finset.univ : Finset (HexFace m n)).biUnion (edgeVerts m n (c + 1)) := by
        rw [biUnion_faceFalseVerts_of_color]
    _ = Finset.univ := biUnion_edgeVerts_univ m n (c + 1)

/-- There are exactly `3 * m * n` faces of each color `c : Fin 3`. -/
theorem card_faces_of_color (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) :
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).card = 3 * m * n := by
  have h1 := congrArg Finset.card (biUnion_faceFalseVerts_of_color m n c)
  rw [Finset.card_biUnion (faceFalseVerts_pairwiseDisjoint_of_color m n c),
    Finset.card_univ, hex666_card_faces] at h1
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : HexFace m n => hexColor m n p = c),
      (faceFalseVerts m n p).card =
      (Finset.univ.filter fun p : HexFace m n => hexColor m n p = c).card * 3 := by
    rw [Finset.sum_congr rfl fun p _ => faceFalseVerts_card m n p, Finset.sum_const, smul_eq_mul]
  rw [h2] at h1
  have h9 : 9 * m * n = (3 * m * n) * 3 := by ring
  rw [h9] at h1
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h1

/-! #### Weight-2 edge checks, weight-6 plaquette operators, and the gauge group -/

/-- The weight-2 check operator on color-`r` edge `e`: `X_u X_v` (`r = 0`), `Y_u Y_v` (`r = 1`),
or `Z_u Z_v` (`r = 2`). -/
def edgeCheck (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (e : HexFace m n) :
    Pauli (HexVert m n) :=
  pauliOn r (edgeVerts m n r e)

theorem edgeCheck_zero (m n : ℕ) [NeZero m] [NeZero n] (e : HexFace m n) :
    edgeCheck m n 0 e =
      Pauli.X (e.1, e.2, false) *
        Pauli.X ((matchPartner m n 0 e).1, (matchPartner m n 0 e).2, true) :=
  pauliOn_pair 0 (by simp)

theorem edgeCheck_one (m n : ℕ) [NeZero m] [NeZero n] (e : HexFace m n) :
    edgeCheck m n 1 e =
      Pauli.Y (e.1, e.2, false) *
        Pauli.Y ((matchPartner m n 1 e).1, (matchPartner m n 1 e).2, true) :=
  pauliOn_pair 1 (by simp)

theorem edgeCheck_two (m n : ℕ) [NeZero m] [NeZero n] (e : HexFace m n) :
    edgeCheck m n 2 e =
      Pauli.Z (e.1, e.2, false) *
        Pauli.Z ((matchPartner m n 2 e).1, (matchPartner m n 2 e).2, true) :=
  pauliOn_pair 2 (by simp)

theorem edgeCheck_isHermitian (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (e : HexFace m n) :
    (edgeCheck m n r e).IsHermitian :=
  pauliOn_isHermitian r (edgeVerts m n r e)

theorem commute_edgeCheck_same_round (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (e₁ e₂ : HexFace m n) :
    Commute (edgeCheck m n r e₁) (edgeCheck m n r e₂) :=
  commute_pauliOn_same r _ _

/-- The weight-6 hexagonal plaquette operator on face `p`: `-X^{⊗ 6}` on Red faces (`color = 0`),
`-Y^{⊗ 6}` on Green faces (`color = 1`), and `-Z^{⊗ 6}` on Blue faces (`color = 2`). The minus
sign matches `i^6 = -1` so that `plaquetteOp m n p` equals the exact product of its 6 boundary
edge checks without any extra sign, and the product of all `9 * m * n` plaquettes is `+1`. -/
def plaquetteOp (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) : Pauli (HexVert m n) :=
  -pauliOn (hexColor m n p) (hexFace m n p)

@[simp] theorem toSymp_plaquetteOp (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    (plaquetteOp m n p).toSymp = sympOn (hexColor m n p) (hexFace m n p) := by
  rw [plaquetteOp, GenPauli.toSymp_neg, toSymp_pauliOn]

theorem plaquetteOp_isHermitian (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    (plaquetteOp m n p).IsHermitian := by
  rw [plaquetteOp, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
  exact GenPauli.isHermitian_iff_mul_self.1 (pauliOn_isHermitian _ _)

/-- Any two hexagonal plaquette operators commute. -/
theorem commute_plaquetteOp_plaquetteOp (m n : ℕ) [NeZero m] [NeZero n]
    (p₁ p₂ : HexFace m n) :
    Commute (plaquetteOp m n p₁) (plaquetteOp m n p₂) := by
  rw [Pauli.commute_iff, toSymp_plaquetteOp, toSymp_plaquetteOp]
  rw [← toSymp_pauliOn, ← toSymp_pauliOn, ← Pauli.commute_iff, commute_pauliOn_iff]
  exact Or.inr ((hex666 m n).even_inter p₁ p₂)

/-- Every hexagonal plaquette operator commutes with every weight-2 edge check of every round `r`.
-/
theorem commute_plaquetteOp_edgeCheck (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n)
    (r : Fin 3) (e : HexFace m n) :
    Commute (plaquetteOp m n p) (edgeCheck m n r e) := by
  rw [Pauli.commute_iff, toSymp_plaquetteOp, edgeCheck, toSymp_pauliOn, form_sympOn]
  by_cases hr : hexColor m n p = r
  · simp [hr]
  · simp only [hr, ↓reduceIte, ZMod.natCast_eq_zero_iff]
    rw [Finset.inter_comm]
    exact edgeVerts_inter_hexFace_even m n p (Ne.symm hr) e

/-- Product of the 3 color-`r` boundary edge checks around face `p` (`r ≠ hexColor p`) equals
`pauliOn r (hexFace m n p)`. -/
theorem prod_boundary_edgeChecks (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) {r : Fin 3}
    (hr : r ≠ hexColor m n p) :
    (faceFalseVerts m n p).noncommProd (edgeCheck m n r)
        (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n r) _) =
      pauliOn r (hexFace m n p) := by
  rw [← biUnion_faceFalseVerts_edgeVerts m n p hr,
    pauliOn_biUnion_of_pairwiseDisjoint r _ _ (edgeVerts_pairwiseDisjoint m n r _)]
  rfl

/-- **Plaquette Factorization Identity**: every color-`c` hexagonal plaquette operator equals the
exact product of its 3 color-`(c + 1)` boundary edge checks and its 3 color-`(c + 2)` boundary
edge checks. -/
theorem plaquette_eq_prod_edges (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    plaquetteOp m n p =
      (faceFalseVerts m n p).noncommProd (edgeCheck m n (hexColor m n p + 1))
          (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n _) _) *
      (faceFalseVerts m n p).noncommProd (edgeCheck m n (hexColor m n p + 2))
          (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n _) _) := by
  have h1 : hexColor m n p + 1 ≠ hexColor m n p := by
    rcases fin3_cases (hexColor m n p) with hc | hc | hc <;> simp [hc]
  have h2 : hexColor m n p + 2 ≠ hexColor m n p := by
    rcases fin3_cases (hexColor m n p) with hc | hc | hc <;> simp [hc]
  have hcard : (hexFace m n p).card = 6 := hex666_card_face m n p
  rw [prod_boundary_edgeChecks m n p h1, prod_boundary_edgeChecks m n p h2,
    pauliOn_mul_pauliOn_of_card_six (hexColor m n p) hcard, plaquetteOp]

/-- The **gauge group** of the honeycomb code, generated by all `27 * m * n` weight-2 edge checks
across all three rounds `r : Fin 3`. -/
def gaugeGroup (m n : ℕ) [NeZero m] [NeZero n] : Subgroup (Pauli (HexVert m n)) :=
  Subgroup.closure {P | ∃ (r : Fin 3) (e : HexFace m n), P = edgeCheck m n r e}

theorem edgeCheck_mem_gaugeGroup (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (e : HexFace m n) :
    edgeCheck m n r e ∈ gaugeGroup m n :=
  Subgroup.subset_closure ⟨r, e, rfl⟩

/-- Every hexagonal plaquette operator lies in the honeycomb gauge group. -/
theorem plaquetteOp_mem_gaugeGroup (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n) :
    plaquetteOp m n p ∈ gaugeGroup m n := by
  rw [plaquette_eq_prod_edges]
  refine (gaugeGroup m n).mul_mem ?_ ?_
  · exact noncommProd_mem_subgroup _ _ _ _ fun e _ => edgeCheck_mem_gaugeGroup m n _ e
  · exact noncommProd_mem_subgroup _ _ _ _ fun e _ => edgeCheck_mem_gaugeGroup m n _ e

/-- Every hexagonal plaquette operator commutes with the entire gauge group (lies in its center). -/
theorem plaquetteOp_commute_gaugeGroup (m n : ℕ) [NeZero m] [NeZero n] (p : HexFace m n)
    {Q : Pauli (HexVert m n)} (hQ : Q ∈ gaugeGroup m n) :
    Commute (plaquetteOp m n p) Q := by
  induction hQ using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨r, e, rfl⟩ := h
    exact commute_plaquetteOp_edgeCheck m n p r e
  | one => exact Commute.one_right _
  | mul _ _ _ _ h1 h2 => exact h1.mul_right h2
  | inv _ _ h1 => exact h1.inv_right

/-! #### Global product identities on the `3m × 3n` torus -/

private theorem noncommProd_neg {ι α : Type*} [Fintype ι] (s : Finset α)
    (f : α → Pauli ι) (hc : ∀ a b, Commute (f a) (f b)) :
    s.noncommProd (fun a => -f a)
        (Pauli.setPairwise_commute (fun a b => by
          rw [Pauli.commute_iff, GenPauli.toSymp_neg, GenPauli.toSymp_neg]
          exact Pauli.commute_iff.1 (hc a b)) _) =
      Pauli.signed (s.card : F2) (s.noncommProd f (Pauli.setPairwise_commute hc _)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha,
      Finset.noncommProd_insert_of_notMem s a _ _ ha,
      ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      Pauli.signed_add_one, Pauli.signed_eq_scalar_mul, Pauli.signed_eq_scalar_mul,
      GenPauli.neg_eq_scalar_mul, GenPauli.neg_eq_scalar_mul, mul_assoc (Pauli.scalar 2)]
    congr 1
    rw [← mul_assoc (f a), ← GenPauli.scalar_mul_comm (F2.toPhase (s.card : F2)) (f a), mul_assoc]

/-- Product of all `3 * m * n` plaquettes of color `r` equals `(-1)^{m n} * pauliOn r univ`. -/
theorem prod_plaquetteOp_color (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r).noncommProd
        (plaquetteOp m n)
        (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _) =
      Pauli.signed ((m * n : ℕ) : F2) (pauliOn r Finset.univ) := by
  have hc_neg : ∀ p₁ p₂ : HexFace m n,
      Commute (-pauliOn r (hexFace m n p₁)) (-pauliOn r (hexFace m n p₂)) := fun p₁ p₂ => by
    rw [Pauli.commute_iff, GenPauli.toSymp_neg, GenPauli.toSymp_neg]
    exact Pauli.commute_iff.1 (commute_pauliOn_same r _ _)
  have hcongr :
      (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r).noncommProd
          (plaquetteOp m n)
          (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _) =
        (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r).noncommProd
          (fun p => -pauliOn r (hexFace m n p))
          (Pauli.setPairwise_commute hc_neg _) := by
    refine Finset.noncommProd_congr rfl (fun p hp => ?_) _
    rw [Finset.mem_filter] at hp
    rw [plaquetteOp, hp.2]
  rw [hcongr, noncommProd_neg _ _ (fun p₁ p₂ => commute_pauliOn_same r _ _), card_faces_of_color]
  have hdisj :
      ((Finset.univ.filter fun p : HexFace m n => hexColor m n p = r) :
        Set (HexFace m n)).PairwiseDisjoint (hexFace m n) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact (hex666 m n).disjoint_same_color p₁ p₂ hne (hp₁.2.trans hp₂.2.symm)
  rw [← pauliOn_biUnion_of_pairwiseDisjoint r _ _ hdisj, biUnion_hexFace_of_color]
  have h3 : ((3 * m * n : ℕ) : F2) = ((m * n : ℕ) : F2) := by
    rw [show 3 * m * n = 3 * (m * n) by ring, Nat.cast_mul]
    rw [show ((3 : ℕ) : F2) = 1 by decide, one_mul]
  rw [h3]

/-- Product of all `9 * m * n` round-`r` edge checks equals `pauliOn r univ`. -/
theorem prod_edgeCheck_round (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (Finset.univ : Finset (HexFace m n)).noncommProd (edgeCheck m n r)
        (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n r) _) =
      pauliOn r Finset.univ := by
  rw [← biUnion_edgeVerts_univ m n r,
    pauliOn_biUnion_of_pairwiseDisjoint r _ _ (edgeVerts_pairwiseDisjoint m n r _)]
  rfl

/-- Product of all `9 * m * n` hexagonal plaquette operators on the `3m × 3n` torus equals `+1`
for every `m, n ≥ 1`. -/
theorem prod_plaquetteOp_all (m n : ℕ) [NeZero m] [NeZero n] :
    (Finset.univ : Finset (HexFace m n)).noncommProd (plaquetteOp m n)
        (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _) = 1 := by
  let S (c : Fin 3) : Finset (HexFace m n) :=
    Finset.univ.filter fun p : HexFace m n => hexColor m n p = c
  have hpart : (Finset.univ : Finset (HexFace m n)) = (S 0 ∪ S 1) ∪ S 2 := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, S, Finset.mem_filter, true_and, true_iff]
    rcases fin3_cases (hexColor m n p) with hc | hc | hc <;> simp [hc]
  have hd01 : Disjoint (S 0) (S 1) := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans h1)
  have hd012 : Disjoint (S 0 ∪ S 1) (S 2) := by
    rw [Finset.disjoint_left]
    intro p h01 h2
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
    rcases h01 with h0 | h1
    · exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans h2)
    · exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
  have hcomm : ∀ s : Finset (HexFace m n),
      (s : Set (HexFace m n)).Pairwise (Function.onFun Commute (plaquetteOp m n)) :=
    fun s => Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) (s : Set _)
  set ph : ZMod 4 := F2.toPhase ((m * n : ℕ) : F2)
  have hph_cases : ph = 0 ∨ ph = 2 := by
    rcases F2.eq_zero_or_eq_one ((m * n : ℕ) : F2) with h | h
    · left; simp [ph, h]
    · right; simp [ph, h]
  calc (Finset.univ : Finset (HexFace m n)).noncommProd (plaquetteOp m n) (hcomm _)
      = ((S 0 ∪ S 1) ∪ S 2).noncommProd (plaquetteOp m n) (hcomm _) := by
        refine Finset.noncommProd_congr hpart (fun _ _ => rfl) _
    _ = (S 0 ∪ S 1).noncommProd (plaquetteOp m n) (hcomm _) *
          (S 2).noncommProd (plaquetteOp m n) (hcomm _) :=
        Finset.noncommProd_union_of_disjoint hd012 _ _
    _ = (S 0).noncommProd (plaquetteOp m n) (hcomm _) *
          (S 1).noncommProd (plaquetteOp m n) (hcomm _) *
          (S 2).noncommProd (plaquetteOp m n) (hcomm _) := by
        rw [Finset.noncommProd_union_of_disjoint hd01]
    _ = Pauli.signed ((m * n : ℕ) : F2) (pauliOn 0 Finset.univ) *
          Pauli.signed ((m * n : ℕ) : F2) (pauliOn 1 Finset.univ) *
          Pauli.signed ((m * n : ℕ) : F2) (pauliOn 2 Finset.univ) := by
        rw [prod_plaquetteOp_color m n 0, prod_plaquetteOp_color m n 1,
          prod_plaquetteOp_color m n 2]
    _ = Pauli.scalar (ph + ph + ph) *
          (pauliOn 0 Finset.univ * pauliOn 1 Finset.univ * pauliOn 2 Finset.univ) := by
        simp only [Pauli.signed_eq_scalar_mul, show F2.toPhase ((m * n : ℕ) : F2) = ph from rfl]
        have hstep1 :
            (Pauli.scalar ph * pauliOn 0 (Finset.univ : Finset (HexVert m n))) *
              (Pauli.scalar ph * pauliOn 1 (Finset.univ : Finset (HexVert m n))) =
              Pauli.scalar (ph + ph) *
                (pauliOn 0 (Finset.univ : Finset (HexVert m n)) *
                  pauliOn 1 (Finset.univ : Finset (HexVert m n))) := by
          rw [mul_assoc (Pauli.scalar ph), ← mul_assoc (pauliOn 0 Finset.univ),
            ← GenPauli.scalar_mul_comm ph (pauliOn 0 Finset.univ),
            mul_assoc (Pauli.scalar ph) (pauliOn 0 Finset.univ),
            ← mul_assoc (Pauli.scalar ph) (Pauli.scalar ph), ← GenPauli.scalar_add]
        rw [hstep1, mul_assoc (Pauli.scalar (ph + ph)),
          ← mul_assoc (pauliOn 0 Finset.univ * pauliOn 1 Finset.univ),
          ← GenPauli.scalar_mul_comm ph (pauliOn 0 Finset.univ * pauliOn 1 Finset.univ),
          mul_assoc (Pauli.scalar ph) (pauliOn 0 Finset.univ * pauliOn 1 Finset.univ),
          ← mul_assoc (Pauli.scalar (ph + ph)) (Pauli.scalar ph), ← GenPauli.scalar_add]
    _ = 1 := by
        rw [pauliOn_triple_prod, Finset.card_univ, hex666_card_qubits, ← GenPauli.scalar_add,
          GenPauli.scalar_eq_one]
        have h18 : ((18 * m * n : ℕ) : ZMod 4) = ph := by
          rw [show 18 * m * n = 2 * (9 * (m * n)) by ring, Nat.cast_mul, Nat.cast_mul,
            show ((9 : ℕ) : ZMod 4) = 1 by decide, one_mul, show ((2 : ℕ) : ZMod 4) = 2 by rfl,
            two_mul, Pauli.natCast_add_natCast_eq_toPhase]
        rw [h18]
        rcases hph_cases with h | h <;> rw [h] <;> decide

end Lattice

/-! ### Part 2: Instantaneous Stabilizer Groups (`ISG r`), Exact Rank & `k = 2` Logical Qubits -/

section ISG

/-- Canonical round-`r` measurement outcome consistent with `+1` plaquettes on the `3m × 3n` torus:
all `0` (`+1` edge checks) when `m * n` is even, and a single `-1` sign on edge `(0, 0)` when
`m * n` is odd. -/
def canonicalOutcome (m n : ℕ) : HexFace m n → F2 :=
  fun e => if e = (0, 0) then ((m * n : ℕ) : F2) else 0

theorem sum_canonicalOutcome (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ e : HexFace m n, canonicalOutcome m n e = ((m * n : ℕ) : F2) := by
  simp [canonicalOutcome]

theorem canonicalOutcome_eq_zero_of_even {m n : ℕ} (heven : Even (m * n)) :
    canonicalOutcome m n = 0 := by
  funext e
  obtain ⟨k, hk⟩ := heven
  have h0 : ((m * n : ℕ) : F2) = 0 := by
    rw [hk, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : F2) = 0 by decide, zero_mul]
  simp [canonicalOutcome, h0]

/-- The `18 * m * n` check generators of `ISG r` with edge outcomes `s`: all `9 * m * n`
plaquettes (`Sum.inl p`) together with all `9 * m * n` signed round-`r` edge checks (`Sum.inr e`).
-/
def isgGen (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (s : HexFace m n → F2) :
    HexFace m n ⊕ HexFace m n → Pauli (HexVert m n)
  | Sum.inl p => plaquetteOp m n p
  | Sum.inr e => Pauli.signed (s e) (edgeCheck m n r e)

theorem isgGen_isHermitian (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (s : HexFace m n → F2)
    (i : HexFace m n ⊕ HexFace m n) : (isgGen m n r s i).IsHermitian := by
  cases i with
  | inl p => exact plaquetteOp_isHermitian m n p
  | inr e =>
    change (Pauli.signed (s e) (edgeCheck m n r e)).IsHermitian
    rcases F2.eq_zero_or_eq_one (s e) with h | h
    · rw [h, Pauli.signed_zero]; exact edgeCheck_isHermitian m n r e
    · rw [h, Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
      exact GenPauli.isHermitian_iff_mul_self.1 (edgeCheck_isHermitian m n r e)

theorem isgGen_commute (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (s : HexFace m n → F2)
    (i j : HexFace m n ⊕ HexFace m n) : Commute (isgGen m n r s i) (isgGen m n r s j) := by
  cases i with
  | inl p₁ =>
    cases j with
    | inl p₂ => exact commute_plaquetteOp_plaquetteOp m n p₁ p₂
    | inr e₂ =>
      exact (GenPauli.commute_congr rfl (Pauli.toSymp_signed _ _).symm).1
        (commute_plaquetteOp_edgeCheck m n p₁ r e₂)
  | inr e₁ =>
    cases j with
    | inl p₂ =>
      exact ((GenPauli.commute_congr rfl (Pauli.toSymp_signed _ _).symm).1
        (commute_plaquetteOp_edgeCheck m n p₂ r e₁)).symm
    | inr e₂ =>
      exact (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
        (Pauli.toSymp_signed _ _).symm).1 (commute_edgeCheck_same_round m n r e₁ e₂)

/-- The `F2`-linear map sending a check combination `(c, d)` to its symplectic vector in
`Symp (HexVert m n) F2`. -/
def isgCheckMap (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (HexFace m n ⊕ HexFace m n → F2) →ₗ[F2] Symp (HexVert m n) F2 where
  toFun g := ∑ i : HexFace m n ⊕ HexFace m n, g i • (isgGen m n r 0 i).toSymp
  map_add' g₁ g₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.smul_sum, mul_smul]

/-- The first global relation vector of `ISG r`: all `3 * m * n` color-`r` plaquettes plus all
`9 * m * n` round-`r` edge checks. -/
def isgRelColor (m n : ℕ) (r : Fin 3) : HexFace m n ⊕ HexFace m n → F2
  | Sum.inl p => if hexColor m n p = r then 1 else 0
  | Sum.inr _ => 1

/-- The second global relation vector of `ISG r`: all `9 * m * n` plaquettes (with zero edge
checks). -/
def isgRelAllPlaq (m n : ℕ) : HexFace m n ⊕ HexFace m n → F2
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- Helper: any function `f : HexFace m n → F2` invariant under `+(1, 1)` and `+(0, 3)` on all
faces of color `c` is constant on all faces of color `c`. -/
private theorem const_on_color_of_shifts (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3)
    (f : HexFace m n → F2)
    (hdiag : ∀ p : HexFace m n, hexColor m n p = c → f (p.1 + 1, p.2 + 1) = f p)
    (hstep3 : ∀ p : HexFace m n, hexColor m n p = c → f (p.1, p.2 + 3) = f p)
    (p₁ p₂ : HexFace m n) (hp₁ : hexColor m n p₁ = c) (hp₂ : hexColor m n p₂ = c) :
    f p₁ = f p₂ := by
  let c' : ZMod 3 := c
  have hdiag_nat : ∀ (k : ℕ) (p : HexFace m n), hexColor m n p = c →
      f (p.1 + (k : ZMod (3 * m)), p.2 + (k : ZMod (3 * n))) = f p := by
    intro k
    induction k with
    | zero => intro p _; simp
    | succ k ih =>
      intro p hp
      have hcol : hexColor m n (p.1 + (k : ZMod (3 * m)), p.2 + (k : ZMod (3 * n))) = c := by
        change (hexMod3 m (p.1 + (k : ZMod (3 * m))) -
          hexMod3 n (p.2 + (k : ZMod (3 * n))) : ZMod 3) = c'
        rw [map_add, map_add, map_natCast, map_natCast]
        have hp' : hexMod3 m p.1 - hexMod3 n p.2 = c' := hp
        linear_combination hp'
      have heq : (p.1 + ((k + 1 : ℕ) : ZMod (3 * m)), p.2 + ((k + 1 : ℕ) : ZMod (3 * n))) =
          ((p.1 + (k : ZMod (3 * m))) + 1, (p.2 + (k : ZMod (3 * n))) + 1) := by
        push_cast; ext <;> ring
      rw [heq, hdiag _ hcol, ih p hp]
  have hstep3_nat : ∀ (q : ℕ) (p : HexFace m n), hexColor m n p = c →
      f (p.1, p.2 + ((3 * q : ℕ) : ZMod (3 * n))) = f p := by
    intro q
    induction q with
    | zero => intro p _; simp
    | succ q ih =>
      intro p hp
      have hcol : hexColor m n (p.1, p.2 + ((3 * q : ℕ) : ZMod (3 * n))) = c := by
        change (hexMod3 m p.1 - hexMod3 n (p.2 + ((3 * q : ℕ) : ZMod (3 * n))) : ZMod 3) = c'
        rw [map_add, map_natCast, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul,
          add_zero]
        exact hp
      have heq : (p.1, p.2 + ((3 * (q + 1) : ℕ) : ZMod (3 * n))) =
          (p.1, (p.2 + ((3 * q : ℕ) : ZMod (3 * n))) + 3) := by
        push_cast; ext <;> ring
      rw [heq, hstep3 _ hcol, ih p hp]
  set k : ℕ := (p₂.1 - p₁.1).val
  have hk : p₁.1 + (k : ZMod (3 * m)) = p₂.1 := by simp [k]
  let pmid : HexFace m n := (p₂.1, p₁.2 + (k : ZMod (3 * n)))
  have hpmid_eq : f pmid = f p₁ := by
    have := hdiag_nat k p₁ hp₁
    rwa [hk] at this
  have hpmid_col : hexColor m n pmid = c := by
    change (hexMod3 m p₂.1 - hexMod3 n (p₁.2 + (k : ZMod (3 * n))) : ZMod 3) = c'
    have ha : hexMod3 m p₂.1 = hexMod3 m p₁.1 + (k : ZMod 3) := by
      rw [← hk, map_add, map_natCast]
    rw [ha, map_add, map_natCast]
    have hp₁' : hexMod3 m p₁.1 - hexMod3 n p₁.2 = c' := hp₁
    linear_combination hp₁'
  set diff : ZMod (3 * n) := p₂.2 - pmid.2
  have hdiff_mod3 : hexMod3 n diff = 0 := by
    rw [show diff = p₂.2 - pmid.2 from rfl, map_sub]
    have h1 : hexMod3 m p₂.1 - hexMod3 n p₂.2 = c' := hp₂
    have h2 : hexMod3 m p₂.1 - hexMod3 n pmid.2 = c' := hpmid_col
    linear_combination h2 - h1
  have h3dvd : 3 ∣ diff.val := by
    have hcast : ((diff.val : ℕ) : ZMod 3) = 0 := by
      rw [← map_natCast (hexMod3 n), ZMod.natCast_zmod_val, hdiff_mod3]
    exact (ZMod.natCast_eq_zero_iff diff.val 3).1 hcast
  obtain ⟨q, hq⟩ := h3dvd
  have hdest : (pmid.1, pmid.2 + ((3 * q : ℕ) : ZMod (3 * n))) = p₂ := by
    ext
    · rfl
    · dsimp only
      rw [← hq, ZMod.natCast_zmod_val, show diff = p₂.2 - pmid.2 from rfl, add_sub_cancel]
  rw [← hpmid_eq, ← hstep3_nat q pmid hpmid_col, hdest]

/-- Single-site coordinate evaluation of `isgCheckMap`: at any vertex `v`, the sum of check
symplectic vectors vanishes iff the 3 adjacent face coefficients (with the incident color-`r` edge
added to the color-`r` face) are all equal. -/
private theorem isgCheckMap_ker_at_vert (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    {g : HexFace m n ⊕ HexFace m n → F2} (hg : g ∈ LinearMap.ker (isgCheckMap m n r))
    (x : ZMod (3 * m)) (y : ZMod (3 * n)) (t : Bool) :
    let c₀ := hexColor m n (x, y)
    let f0 : HexFace m n := if t then (x + 1, y + 1) else (x, y)
    let f1 : HexFace m n := (x + 1, y)
    let f2 : HexFace m n := (x, y + 1)
    let e0 : HexFace m n := if t then (matchPartner m n r).symm (x, y) else (x, y)
    let a0 : F2 := g (Sum.inl f0) + if c₀ = r then g (Sum.inr e0) else 0
    let a1 : F2 := g (Sum.inl f1) + if c₀ + 1 = r then g (Sum.inr e0) else 0
    let a2 : F2 := g (Sum.inl f2) + if c₀ + 2 = r then g (Sum.inr e0) else 0
    a0 = a1 ∧ a1 = a2 := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have ha : x + 1 ≠ x := zmod_add_one_ne_self hm3 x
  have hb : y + 1 ≠ y := zmod_add_one_ne_self hn3 y
  let v : HexVert m n := (x, y, t)
  let c₀ : Fin 3 := hexColor m n (x, y)
  let f0 : HexFace m n := if t then (x + 1, y + 1) else (x, y)
  let f1 : HexFace m n := (x + 1, y)
  let f2 : HexFace m n := (x, y + 1)
  let e0 : HexFace m n := if t then (matchPartner m n r).symm (x, y) else (x, y)
  have hcol0 : hexColor m n f0 = c₀ := by
    cases t
    · rfl
    · exact hexColor_add_diag m n x y
  have hcol1 : hexColor m n f1 = c₀ + 1 := hexColor_add_left m n x y
  have hcol2 : hexColor m n f2 = c₀ + 2 := by
    have hsub : c₀ + 2 = c₀ - 1 := by rcases fin3_cases c₀ with hc | hc | hc <;> rw [hc] <;> decide
    rw [hsub]
    exact hexColor_add_right m n x y
  have hv_edge : ∀ e : HexFace m n, v ∈ edgeVerts m n r e ↔ e = e0 := by
    intro e
    cases t
    · simp only [v, e0, Bool.false_eq_true, ↓reduceIte, edgeVerts, Finset.mem_insert,
        Finset.mem_singleton, and_false, or_false, and_true, Prod.ext_iff]
      tauto
    · simp only [v, e0, ↓reduceIte, edgeVerts, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, and_true]
      constructor
      · intro ⟨h1, h2⟩
        have hmp : matchPartner m n r e = (x, y) := Prod.ext h1.symm h2.symm
        exact (Equiv.eq_symm_apply _).2 hmp
      · rintro rfl
        simp
  have hker : isgCheckMap m n r g = 0 := LinearMap.mem_ker.1 hg
  have heval_coord : ∀ (k : Fin 3 → F2),
      (∑ p : HexFace m n, g (Sum.inl p) * k (hexColor m n p) * colorIndicator (hexFace m n p) v) +
        (∑ e : HexFace m n, g (Sum.inr e) * k r * colorIndicator (edgeVerts m n r e) v) = 0 →
      (g (Sum.inl f0) + if c₀ = r then g (Sum.inr e0) else 0) * k c₀ +
      (g (Sum.inl f1) + if c₀ + 1 = r then g (Sum.inr e0) else 0) * k (c₀ + 1) +
      (g (Sum.inl f2) + if c₀ + 2 = r then g (Sum.inr e0) else 0) * k (c₀ + 2) = 0 := by
    intro k hsum
    have hface_sum :
        (∑ p : HexFace m n,
          g (Sum.inl p) * k (hexColor m n p) * colorIndicator (hexFace m n p) v) =
        g (Sum.inl f0) * k c₀ + g (Sum.inl f1) * k (c₀ + 1) + g (Sum.inl f2) * k (c₀ + 2) := by
      have hfilt : (∑ p : HexFace m n,
            g (Sum.inl p) * k (hexColor m n p) * colorIndicator (hexFace m n p) v) =
          ∑ p ∈ Finset.univ.filter (fun p : HexFace m n => v ∈ (hex666 m n).face p),
            g (Sum.inl p) * k (hexColor m n p) := by
        simp only [colorIndicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        rfl
      rw [hfilt, hex666_faces_containing m n v]
      cases t
      · simp only [v, f0, f1, f2, Bool.false_eq_true, ↓reduceIte] at hcol0 ⊢
        rw [Finset.sum_insert (by simp [ha.symm, hb.symm]),
          Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton,
          hcol0, hcol1, hcol2, add_assoc]
      · simp only [v, f0, f1, f2, ↓reduceIte] at hcol0 ⊢
        rw [Finset.sum_insert (by simp [ha, hb]),
          Finset.sum_insert (by simp [ha, hb.symm]), Finset.sum_singleton,
          hcol0, hcol1, hcol2, add_assoc]
    have hedge_sum :
        (∑ e : HexFace m n,
          g (Sum.inr e) * k r * colorIndicator (edgeVerts m n r e) v) =
        g (Sum.inr e0) * k r := by
      rw [Finset.sum_eq_single e0]
      · simp [colorIndicator, (hv_edge e0).2 rfl]
      · intro e _ he
        simp [colorIndicator, hv_edge, he]
      · intro h; exact absurd (Finset.mem_univ e0) h
    rw [hface_sum, hedge_sum] at hsum
    have hsplit : g (Sum.inr e0) * k r =
        (if c₀ = r then g (Sum.inr e0) else 0) * k c₀ +
        (if c₀ + 1 = r then g (Sum.inr e0) else 0) * k (c₀ + 1) +
        (if c₀ + 2 = r then g (Sum.inr e0) else 0) * k (c₀ + 2) := by
      rcases fin3_cases c₀ with hc | hc | hc <;>
        rcases fin3_cases r with rfl | rfl | rfl <;> simp [hc]
    rw [hsplit] at hsum
    linear_combination hsum
  have hx0 : Symp.x (isgCheckMap m n r g) v = 0 := by rw [hker]; rfl
  have hz0 : Symp.z (isgCheckMap m n r g) v = 0 := by rw [hker]; rfl
  have hsympX : ∀ (c : Fin 3) (s : Finset (HexVert m n)),
      Symp.x (sympOn c s) v = (if c = 0 ∨ c = 1 then (1 : F2) else 0) * colorIndicator s v := by
    intro c s; rcases fin3_cases c with rfl | rfl | rfl <;> simp [sympOn]
  have hsympZ : ∀ (c : Fin 3) (s : Finset (HexVert m n)),
      Symp.z (sympOn c s) v = (if c = 1 ∨ c = 2 then (1 : F2) else 0) * colorIndicator s v := by
    intro c s; rcases fin3_cases c with rfl | rfl | rfl <;> simp [sympOn]
  have hx_eq :
      (∑ p : HexFace m n,
          g (Sum.inl p) * (if hexColor m n p = 0 ∨ hexColor m n p = 1 then 1 else 0) *
            colorIndicator (hexFace m n p) v) +
      (∑ e : HexFace m n,
          g (Sum.inr e) * (if r = 0 ∨ r = 1 then 1 else 0) *
            colorIndicator (edgeVerts m n r e) v) = 0 := by
    simpa only [isgCheckMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, map_add,
      map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, isgGen,
      toSymp_plaquetteOp, Pauli.toSymp_signed, edgeCheck, toSymp_pauliOn, hsympX, mul_assoc]
      using hx0
  have hz_eq :
      (∑ p : HexFace m n,
          g (Sum.inl p) * (if hexColor m n p = 1 ∨ hexColor m n p = 2 then 1 else 0) *
            colorIndicator (hexFace m n p) v) +
      (∑ e : HexFace m n,
          g (Sum.inr e) * (if r = 1 ∨ r = 2 then 1 else 0) *
            colorIndicator (edgeVerts m n r e) v) = 0 := by
    simpa only [isgCheckMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, map_add,
      map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, isgGen,
      toSymp_plaquetteOp, Pauli.toSymp_signed, edgeCheck, toSymp_pauliOn, hsympZ, mul_assoc]
      using hz0
  have eqX := heval_coord (fun c => if c = 0 ∨ c = 1 then 1 else 0) hx_eq
  have eqZ := heval_coord (fun c => if c = 1 ∨ c = 2 then 1 else 0) hz_eq
  dsimp only
  generalize g (Sum.inl f0) + (if c₀ = r then g (Sum.inr e0) else 0) = a0 at eqX eqZ ⊢
  generalize g (Sum.inl f1) + (if c₀ + 1 = r then g (Sum.inr e0) else 0) = a1 at eqX eqZ ⊢
  generalize g (Sum.inl f2) + (if c₀ + 2 = r then g (Sum.inr e0) else 0) = a2 at eqX eqZ ⊢
  rcases fin3_cases c₀ with hc | hc | hc <;>
    rw [hc] at eqX eqZ <;> revert a0 a1 a2 eqX eqZ <;> decide

set_option linter.longDeclaration false in
/-- **Exact Kernel Theorem for `ISG r`**: every linear dependency among the `18 * m * n` check
generators of `ISG r` is a linear combination of the two global relation vectors `isgRelColor r`
and `isgRelAllPlaq`. -/
theorem isg_ker_eq_span (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    LinearMap.ker (isgCheckMap m n r) =
      Submodule.span F2 {isgRelColor m n r, isgRelAllPlaq m n} := by
  have hmem_col : isgRelColor m n r ∈ LinearMap.ker (isgCheckMap m n r) := by
    rw [LinearMap.mem_ker]
    change ∑ i : HexFace m n ⊕ HexFace m n, isgRelColor m n r i • (isgGen m n r 0 i).toSymp = 0
    rw [Fintype.sum_sum_type]
    have h1 : (∑ p : HexFace m n,
        isgRelColor m n r (Sum.inl p) • (isgGen m n r 0 (Sum.inl p)).toSymp) =
        sympOn r Finset.univ := by
      simp only [isgRelColor, isgGen, toSymp_plaquetteOp, ite_smul, one_smul, zero_smul,
        ← Finset.sum_filter]
      have hp := congrArg GenPauli.toSymp (prod_plaquetteOp_color m n r)
      rw [Pauli.toSymp_noncommProd, Pauli.toSymp_signed, toSymp_pauliOn] at hp
      simpa only [toSymp_plaquetteOp] using hp
    have h2 : (∑ e : HexFace m n,
        isgRelColor m n r (Sum.inr e) • (isgGen m n r 0 (Sum.inr e)).toSymp) =
        sympOn r Finset.univ := by
      simp only [isgRelColor, isgGen, Pauli.toSymp_signed, one_smul]
      have he := congrArg GenPauli.toSymp (prod_edgeCheck_round m n r)
      rw [Pauli.toSymp_noncommProd, toSymp_pauliOn] at he
      exact he
    rw [h1, h2, F2.vec_add_self]
  have hmem_all : isgRelAllPlaq m n ∈ LinearMap.ker (isgCheckMap m n r) := by
    rw [LinearMap.mem_ker]
    change ∑ i : HexFace m n ⊕ HexFace m n, isgRelAllPlaq m n i • (isgGen m n r 0 i).toSymp = 0
    rw [Fintype.sum_sum_type]
    simp only [isgRelAllPlaq, isgGen, one_smul, zero_smul, Finset.sum_const_zero, add_zero]
    have ha := congrArg GenPauli.toSymp (prod_plaquetteOp_all m n)
    rw [Pauli.toSymp_noncommProd, GenPauli.toSymp_one] at ha
    exact ha
  refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption))
  intro g hg
  let c : HexFace m n → F2 := fun p => g (Sum.inl p)
  let d : HexFace m n → F2 := fun e => g (Sum.inr e)
  have hcase0 : ∀ x y, hexColor m n (x, y) = r →
      c (x + 1, y + 1) = c (x, y) ∧ c (x + 1, y) = c (x, y + 1) ∧
      c (x, y) + d (x, y) = c (x + 1, y) := by
    intro x y hcol
    have hF := isgCheckMap_ker_at_vert m n r hg x y false
    have hT := isgCheckMap_ker_at_vert m n r hg x y true
    have hinv : (matchPartner m n r).symm (x, y) = (x, y) := by
      change matchPartnerInv m n r (x, y) = (x, y)
      unfold matchPartnerInv
      rw [hcol, sub_self]
    have hne1 : r + 1 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hne2 : r + 2 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    simp only [hcol, hinv, ↓reduceIte, Bool.false_eq_true, hne1, hne2, add_zero] at hF hT
    refine ⟨?_, hF.2, hF.1⟩
    have hsum : c (x + 1, y + 1) + d (x, y) = c (x, y) + d (x, y) := hT.1.trans hF.1.symm
    exact add_right_cancel hsum
  have hcase1 : ∀ x y, hexColor m n (x, y) = r + 1 →
      c (x + 1, y - 1) = c (x, y + 1) ∧ c (x, y) = c (x + 1, y) ∧
      c (x, y + 1) + d (x, y) = c (x, y) := by
    intro x y hcol
    have hF := isgCheckMap_ker_at_vert m n r hg x y false
    have hT := isgCheckMap_ker_at_vert m n r hg x (y - 1) true
    have hcolT : hexColor m n (x, y - 1) = r + 2 := by
      rw [hexColor_sub_right, hcol]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hinv : (matchPartner m n r).symm (x, y - 1) = (x, y) := by
      change matchPartnerInv m n r (x, y - 1) = (x, y)
      unfold matchPartnerInv
      have hd : r - hexColor m n (x, y - 1) = 1 := by
        rw [hcolT]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      simp [hd]
    have hne0 : r + 1 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hne1 : r + 1 + 1 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have heq2 : r + 1 + 2 = r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hneT0 : r + 2 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have heqT1 : r + 2 + 1 = r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hneT2 : r + 2 + 2 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    simp only [hcol, Bool.false_eq_true, ↓reduceIte, hne0, hne1, heq2, add_zero] at hF
    simp only [hcolT, hinv, ↓reduceIte, hneT0, heqT1, hneT2, add_zero, sub_add_cancel] at hT
    refine ⟨?_, hF.1, (hF.1.trans hF.2).symm⟩
    have hsum : c (x + 1, y - 1) + d (x, y) = c (x, y + 1) + d (x, y) :=
      hT.2.trans (hF.1.trans hF.2)
    exact add_right_cancel hsum
  have hcase2 : ∀ x y, hexColor m n (x, y) = r + 2 →
      c (x - 1, y + 1) = c (x + 1, y) ∧ c (x, y) = c (x, y + 1) ∧
      c (x + 1, y) + d (x, y) = c (x, y) := by
    intro x y hcol
    have hF := isgCheckMap_ker_at_vert m n r hg x y false
    have hT := isgCheckMap_ker_at_vert m n r hg (x - 1) y true
    have hcolT : hexColor m n (x - 1, y) = r + 1 := by
      rw [hexColor_sub_left, hcol]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hinv : (matchPartner m n r).symm (x - 1, y) = (x, y) := by
      change matchPartnerInv m n r (x - 1, y) = (x, y)
      unfold matchPartnerInv
      have hd : r - hexColor m n (x - 1, y) = 2 := by
        rw [hcolT]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      simp [hd]
    have hne0 : r + 2 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have heq1 : r + 2 + 1 = r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hne2 : r + 2 + 2 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hneT0 : r + 1 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have hneT1 : r + 1 + 1 ≠ r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    have heqT2 : r + 1 + 2 = r := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
    simp only [hcol, Bool.false_eq_true, ↓reduceIte, hne0, heq1, hne2, add_zero] at hF
    simp only [hcolT, hinv, ↓reduceIte, hneT0, hneT1, heqT2, add_zero, sub_add_cancel] at hT
    refine ⟨?_, hF.1.trans hF.2, hF.1.symm⟩
    have hsum : c (x - 1, y + 1) + d (x, y) = c (x + 1, y) + d (x, y) :=
      hT.2.symm.trans (hT.1.symm.trans (hF.1.trans hF.2).symm) |>.trans hF.1
    exact add_right_cancel hsum
  have hc_const_r : ∀ p₁ p₂ : HexFace m n, hexColor m n p₁ = r → hexColor m n p₂ = r →
      c p₁ = c p₂ := by
    refine const_on_color_of_shifts m n r c (fun p hp => (hcase0 p.1 p.2 hp).1) (fun p hp => ?_)
    have hcol1 : hexColor m n (p.1, p.2 + 2) = r + 1 := by
      let r' : ZMod 3 := r
      change (hexMod3 m p.1 - hexMod3 n (p.2 + 2) : ZMod 3) = r' + 1
      rw [map_add, map_ofNat]
      have hp' : hexMod3 m p.1 - hexMod3 n p.2 = r' := hp
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination hp' - h3
    have h1 := (hcase1 p.1 (p.2 + 2) hcol1).1
    have h2 := (hcase0 p.1 p.2 hp).1
    have heq1 : (p.1 + 1, p.2 + 2 - 1) = (p.1 + 1, p.2 + 1) := by ext <;> ring
    have heq2 : (p.1, p.2 + 2 + 1) = (p.1, p.2 + 3) := by ext <;> ring
    rw [heq1, heq2] at h1
    exact h1.symm.trans h2
  have hc_const_r1 : ∀ p₁ p₂ : HexFace m n, hexColor m n p₁ = r + 1 → hexColor m n p₂ = r + 1 →
      c p₁ = c p₂ := by
    refine const_on_color_of_shifts m n (r + 1) c (fun p hp => ?_) (fun p hp => ?_)
    · have hcol2 : hexColor m n (p.1 + 1, p.2) = r + 2 := by
        rw [hexColor_add_left, hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      exact (hcase2 (p.1 + 1) p.2 hcol2).2.1.symm.trans (hcase1 p.1 p.2 hp).2.1.symm
    · have hcol0 : hexColor m n (p.1 - 1, p.2) = r := by
        rw [hexColor_sub_left, hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      have hcol2 : hexColor m n (p.1 - 1, p.2 + 1) = r + 2 := by
        rw [hexColor_add_right, hcol0]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      have hcol1 : hexColor m n (p.1 - 1, p.2 + 2) = r + 1 := by
        rw [show p.2 + 2 = (p.2 + 1) + 1 by ring, hexColor_add_right, hcol2]
        rcases fin3_cases r with rfl | rfl | rfl <;> decide
      have hcol2' : hexColor m n (p.1, p.2 + 2) = r + 2 := by
        have := hexColor_add_left m n (p.1 - 1) (p.2 + 2)
        rw [sub_add_cancel, hcol1] at this
        rw [this]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      have hA : c (p.1, p.2) = c (p.1 - 1, p.2 + 1) := by
        have := (hcase0 (p.1 - 1) p.2 hcol0).2.1
        rwa [sub_add_cancel] at this
      have hB : c (p.1 - 1, p.2 + 1) = c (p.1 - 1, p.2 + 2) := by
        have := (hcase2 (p.1 - 1) (p.2 + 1) hcol2).2.1
        rwa [show p.2 + 1 + 1 = p.2 + 2 by ring] at this
      have hC : c (p.1 - 1, p.2 + 2) = c (p.1, p.2 + 2) := by
        have := (hcase1 (p.1 - 1) (p.2 + 2) hcol1).2.1
        rwa [sub_add_cancel] at this
      have hD : c (p.1, p.2 + 2) = c (p.1, p.2 + 3) := by
        have := (hcase2 p.1 (p.2 + 2) hcol2').2.1
        rwa [show p.2 + 2 + 1 = p.2 + 3 by ring] at this
      exact (hA.trans (hB.trans (hC.trans hD))).symm
  let p_r : HexFace m n := faceOfColorFalse m n r (0, 0)
  let p_r1 : HexFace m n := faceOfColorFalse m n (r + 1) (0, 0)
  have hp_r : hexColor m n p_r = r := hexColor_faceOfColorFalse m n r (0, 0)
  have hp_r1 : hexColor m n p_r1 = r + 1 := hexColor_faceOfColorFalse m n (r + 1) (0, 0)
  let α : F2 := c p_r
  let β : F2 := c p_r1
  have hc_r : ∀ p, hexColor m n p = r → c p = α := fun p hp => hc_const_r p p_r hp hp_r
  have hc_r1 : ∀ p, hexColor m n p = r + 1 → c p = β := fun p hp => hc_const_r1 p p_r1 hp hp_r1
  have hc_r2 : ∀ p, hexColor m n p = r + 2 → c p = β := by
    intro p hp
    have h1 : hexColor m n (p.1, p.2 + 1) = r + 1 := by
      rw [hexColor_add_right, hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
    exact (hcase2 p.1 p.2 hp).2.1.trans (hc_r1 _ h1)
  have hd_all : ∀ e, d e = α + β := by
    intro ⟨x, y⟩
    have hcases : hexColor m n (x, y) = r ∨ hexColor m n (x, y) = r + 1 ∨
        hexColor m n (x, y) = r + 2 := by
      rcases fin3_cases r with rfl | rfl | rfl <;>
        rcases fin3_cases (hexColor m n (x, y)) with hz | hz | hz <;> simp [hz]
    rcases hcases with h0 | h1 | h2
    · have hrel := (hcase0 x y h0).2.2
      have hx1 : hexColor m n (x + 1, y) = r + 1 := by rw [hexColor_add_left, h0]
      rw [hc_r _ h0, hc_r1 _ hx1, add_comm] at hrel
      exact (CharTwo.add_eq_iff_eq_add.1 hrel).trans (add_comm β α)
    · have hrel := (hcase1 x y h1).2.2
      have hy1 : hexColor m n (x, y + 1) = r := by
        rw [hexColor_add_right, h1]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      rw [hc_r _ hy1, hc_r1 _ h1, add_comm] at hrel
      exact (CharTwo.add_eq_iff_eq_add.1 hrel).trans (add_comm β α)
    · have hrel := (hcase2 x y h2).2.2
      have hx1 : hexColor m n (x + 1, y) = r := by
        rw [hexColor_add_left, h2]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
      rw [hc_r _ hx1, hc_r2 _ h2, add_comm] at hrel
      exact (CharTwo.add_eq_iff_eq_add.1 hrel).trans (add_comm β α)
  have hg_eq : g = (α + β) • isgRelColor m n r + β • isgRelAllPlaq m n := by
    funext i
    cases i with
    | inl p =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, isgRelColor, isgRelAllPlaq, mul_one]
      have hcases : hexColor m n p = r ∨ hexColor m n p = r + 1 ∨
          hexColor m n p = r + 2 := by
        rcases fin3_cases r with rfl | rfl | rfl <;>
          rcases fin3_cases (hexColor m n p) with hz | hz | hz <;> simp [hz]
      rcases hcases with h0 | h1 | h2
      · simp only [h0, ↓reduceIte, mul_one]
        change c p = (α + β) + β
        rw [hc_r p h0, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · have hne : hexColor m n p ≠ r := by
          rw [h1]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        simp only [hne, ↓reduceIte, mul_zero, zero_add]
        exact hc_r1 p h1
      · have hne : hexColor m n p ≠ r := by
          rw [h2]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        simp only [hne, ↓reduceIte, mul_zero, zero_add]
        exact hc_r2 p h2
    | inr e =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, isgRelColor, isgRelAllPlaq, mul_one,
        mul_zero, add_zero]
      exact hd_all e
  rw [hg_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The kernel of `isgCheckMap m n r` has exact dimension `2`. -/
theorem isg_finrank_ker (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    Module.finrank F2 (LinearMap.ker (isgCheckMap m n r)) = 2 := by
  rw [isg_ker_eq_span]
  let b : Fin 2 → HexFace m n ⊕ HexFace m n → F2 := ![isgRelColor m n r, isgRelAllPlaq m n]
  have hli : LinearIndependent F2 b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrFun hg (Sum.inr (0, 0))
    have h2 := congrFun hg (Sum.inl (faceOfColorFalse m n (r + 1) (0, 0)))
    have hcol : hexColor m n (faceOfColorFalse m n (r + 1) (0, 0)) ≠ r := by
      rw [hexColor_faceOfColorFalse]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, isgRelColor, isgRelAllPlaq, hcol, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2
    intro i; fin_cases i
    · exact h1
    · exact h2
  have hrange : ({isgRelColor m n r, isgRelAllPlaq m n} :
      Set (HexFace m n ⊕ HexFace m n → F2)) = Set.range b := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

private theorem noncommProd_signed {ι α : Type*} [Fintype ι] (s : Finset α)
    (b : α → F2) (f : α → Pauli ι) (hc : ∀ x y, Commute (f x) (f y)) :
    s.noncommProd (fun a => Pauli.signed (b a) (f a))
        (Pauli.setPairwise_commute (fun x y =>
          (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
            (Pauli.toSymp_signed _ _).symm).1 (hc x y)) _) =
      Pauli.signed (∑ a ∈ s, b a) (s.noncommProd f (Pauli.setPairwise_commute hc _)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha,
      Finset.noncommProd_insert_of_notMem s a _ _ ha,
      Finset.sum_insert ha, ih]
    simp only [Pauli.signed_eq_scalar_mul, map_add, GenPauli.scalar_add, mul_assoc]
    rw [← mul_assoc (f a), ← GenPauli.scalar_mul_comm (F2.toPhase (∑ x ∈ s, b x)) (f a),
      mul_assoc]

/-- **Well-definedness of `ISG r`**: for every `m, n ≥ 1`, round `r : Fin 3`, and parity-consistent
measurement outcome vector `s` (`∑ e, s e = (m * n : F2)`), the subgroup generated by all
`9 * m * n` plaquettes and all `9 * m * n` signed round-`r` edge checks does not contain `-1`. -/
theorem isg_well_defined (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (-1 : Pauli (HexVert m n)) ∉ Subgroup.closure (Set.range (isgGen m n r s)) := by
  have hsq : ∀ i, isgGen m n r s i * isgGen m n r s i = 1 :=
    fun i => GenPauli.isHermitian_iff_mul_self.1 (isgGen_isHermitian m n r s i)
  have hc := isgGen_commute m n r s
  have hrepr : ∀ P ∈ Subgroup.closure (Set.range (isgGen m n r s)),
      ∃ t : Finset (HexFace m n ⊕ HexFace m n),
        P = t.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) := by
    intro P hP
    induction hP using Subgroup.closure_induction_left with
    | one => exact ⟨∅, by simp⟩
    | mul_left _ hx _ _ ih =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := ih
      exact Pauli.exists_mul_noncommProd_eq hsq hc j t
    | inv_mul_cancel _ hx _ _ ih =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := ih
      rw [isgGen_isHermitian m n r s j]
      exact Pauli.exists_mul_noncommProd_eq hsq hc j t
  intro hneg
  obtain ⟨t, ht⟩ := hrepr (-1) hneg
  have hker : colorIndicator t ∈ LinearMap.ker (isgCheckMap m n r) := by
    rw [LinearMap.mem_ker]
    have hsymp := congrArg GenPauli.toSymp ht
    rw [Pauli.toSymp_noncommProd, GenPauli.toSymp_neg, GenPauli.toSymp_one] at hsymp
    change ∑ i : HexFace m n ⊕ HexFace m n, colorIndicator t i • (isgGen m n r 0 i).toSymp = 0
    have htsymp : ∀ i, (isgGen m n r 0 i).toSymp = (isgGen m n r s i).toSymp := by
      intro i; cases i <;> simp [isgGen]
    simp_rw [htsymp]
    simp only [colorIndicator, ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hsymp.symm
  rw [isg_ker_eq_span, Submodule.mem_span_pair] at hker
  obtain ⟨a, b, hab⟩ := hker
  let t₀ : Finset (HexFace m n ⊕ HexFace m n) :=
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r).map
      ⟨Sum.inl, Sum.inl_injective⟩
  let t_notr : Finset (HexFace m n ⊕ HexFace m n) :=
    (Finset.univ.filter fun p : HexFace m n => hexColor m n p ≠ r).map
      ⟨Sum.inl, Sum.inl_injective⟩
  let t_edge : Finset (HexFace m n ⊕ HexFace m n) :=
    (Finset.univ : Finset (HexFace m n)).map ⟨Sum.inr, Sum.inr_injective⟩
  let t₂ : Finset (HexFace m n ⊕ HexFace m n) :=
    (Finset.univ : Finset (HexFace m n)).map ⟨Sum.inl, Sum.inl_injective⟩
  have hd0 : Disjoint t₀ t_notr := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [t₀, t_notr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨p₁, hp₁, rfl⟩
    rcases h2 with ⟨p₂, hp₂, heq⟩
    exact hp₂ ((Sum.inl_injective heq) ▸ hp₁)
  have hd1 : Disjoint t₀ t_edge := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [t₀, t_edge, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; exact Sum.inr_ne_inl heq
  have hd2 : Disjoint t_notr t_edge := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [t_notr, t_edge, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩; exact Sum.inr_ne_inl heq
  have hprod_rel1 : (t₀ ∪ t_edge).noncommProd (isgGen m n r s)
      (Pauli.setPairwise_commute hc _) = 1 := by
    rw [Finset.noncommProd_union_of_disjoint hd1,
      noncommProd_map_eq _ _ _ hc _
        (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _),
      noncommProd_map_eq _ _ _ hc _
        (Pauli.setPairwise_commute (fun e₁ e₂ =>
          (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
            (Pauli.toSymp_signed _ _).symm).1 (commute_edgeCheck_same_round m n r e₁ e₂)) _)]
    change (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r).noncommProd
          (plaquetteOp m n) _ *
        (Finset.univ : Finset (HexFace m n)).noncommProd
          (fun e => Pauli.signed (s e) (edgeCheck m n r e)) _ = 1
    rw [prod_plaquetteOp_color m n r,
      noncommProd_signed Finset.univ s (edgeCheck m n r) (commute_edgeCheck_same_round m n r),
      hs, prod_edgeCheck_round m n r]
    have hH : (Pauli.signed ((m * n : ℕ) : F2)
        (pauliOn r (Finset.univ : Finset (HexVert m n)))).IsHermitian := by
      rcases F2.eq_zero_or_eq_one ((m * n : ℕ) : F2) with h | h
      · rw [h, Pauli.signed_zero]; exact pauliOn_isHermitian r _
      · rw [h, Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
        exact GenPauli.isHermitian_iff_mul_self.1 (pauliOn_isHermitian r _)
    exact GenPauli.isHermitian_iff_mul_self.1 hH
  have hprod_rel2 : t₂.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = 1 := by
    rw [noncommProd_map_eq _ _ _ hc _
      (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _)]
    exact prod_plaquetteOp_all m n
  have ht_eq_one : t.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = 1 := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · have hempty : t = ∅ := by
        ext i
        have hi := congrFun hab i
        by_cases h : i ∈ t <;> simp [colorIndicator, h] at hi ⊢
      subst hempty
      exact Finset.noncommProd_empty _ _
    · have hteq : t = t₂ := by
        ext i
        have hi := congrFun hab i
        cases i with
        | inl p =>
          by_cases h : Sum.inl p ∈ t <;> simp [t₂, colorIndicator, isgRelAllPlaq, h] at hi ⊢
        | inr e =>
          by_cases h : Sum.inr e ∈ t <;> simp [t₂, colorIndicator, isgRelAllPlaq, h] at hi ⊢
      subst hteq
      exact hprod_rel2
    · have hteq : t = t₀ ∪ t_edge := by
        ext i
        have hi := congrFun hab i
        cases i with
        | inl p =>
          by_cases h : Sum.inl p ∈ t <;> by_cases hc' : hexColor m n p = r <;>
            simp [t₀, t_edge, colorIndicator, isgRelColor, h, hc'] at hi ⊢
        | inr e =>
          by_cases h : Sum.inr e ∈ t <;> simp [t₀, t_edge, colorIndicator, isgRelColor, h] at hi ⊢
      subst hteq
      exact hprod_rel1
    · have ht₂_eq : t₂ = t₀ ∪ t_notr := by
        ext x
        simp only [t₂, t₀, t_notr, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨p, rfl⟩; by_cases hp : hexColor m n p = r
          · exact Or.inl ⟨p, hp, rfl⟩
          · exact Or.inr ⟨p, hp, rfl⟩
        · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨p, rfl⟩
      have ht_eq : t = t_notr ∪ t_edge := by
        ext i
        have hi := congrFun hab i
        cases i with
        | inl p =>
          simp only [t_notr, t_edge, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Sum.inl.injEq,
            reduceCtorEq, exists_const, or_false, exists_eq_right]
          by_cases h : Sum.inl p ∈ t <;> by_cases hc' : hexColor m n p = r <;>
            simp [colorIndicator, isgRelColor, isgRelAllPlaq, h, hc'] at hi ⊢
        | inr e =>
          simp only [t_notr, t_edge, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, reduceCtorEq, Sum.inr.injEq]
          by_cases h : Sum.inr e ∈ t <;>
            simp [colorIndicator, isgRelColor, isgRelAllPlaq, h] at hi ⊢
      have hP0_sq : t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
          t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = 1 := by
        refine GenPauli.isHermitian_iff_mul_self.1 ?_
        have hH : ∀ u : Finset (HexFace m n ⊕ HexFace m n),
            (u.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)).IsHermitian := by
          intro u
          induction u using Finset.induction_on with
          | empty => simpa using GenPauli.isHermitian_one
          | insert x u hx ih =>
            rw [Finset.noncommProd_insert_of_notMem u x _ _ hx]
            refine (isgGen_isHermitian m n r s x).mul ih ?_
            exact commute_noncommProd_right _ u _ _ fun y _ => hc x y
        exact hH t₀
      have h1 : t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
          t_edge.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = 1 := by
        rw [← Finset.noncommProd_union_of_disjoint hd1]
        exact hprod_rel1
      have h2 : t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
          t_notr.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = 1 := by
        rw [← Finset.noncommProd_union_of_disjoint hd0 _ (Pauli.setPairwise_commute hc _)]
        have h2' : (t₀ ∪ t_notr).noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) =
            t₂.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) := by
          rw [ht₂_eq]
        exact h2'.trans hprod_rel2
      have hP_comm : Commute (t_notr.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _))
          (t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)) :=
        commute_noncommProd_left _ t_notr _ _ fun x _ =>
          commute_noncommProd_right _ t₀ _ _ fun y _ => hc x y
      subst ht_eq
      rw [Finset.noncommProd_union_of_disjoint hd2]
      calc t_notr.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
            t_edge.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)
          = (t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
              t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)) *
            (t_notr.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
              t_edge.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)) := by
            rw [hP0_sq, one_mul]
        _ = (t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
              t_notr.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)) *
            (t₀.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) *
              t_edge.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _)) := by
            rw [mul_assoc (t₀.noncommProd _ _),
              ← mul_assoc (t₀.noncommProd _ _) (t_notr.noncommProd _ _),
              hP_comm.symm.eq, mul_assoc (t_notr.noncommProd _ _), ← mul_assoc, ← hP_comm.eq]
        _ = 1 := by rw [h2, h1, one_mul]
  rw [ht_eq_one] at ht
  exact GenPauli.neg_one_ne_one ht

/-- The **Instantaneous Stabilizer Group (ISG)** at round `r : Fin 3` with parity-consistent
measurement outcomes `s : HexFace m n → F2`. -/
def isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    StabCode (HexVert m n) :=
  StabCode.ofChecks (isgGen m n r s) (isg_well_defined m n r s hs)

/-- The canonical **Instantaneous Stabilizer Group `ISG r`** of the Hastings–Haah honeycomb code at
round `r : Fin 3` on the `3m × 3n` torus (`18 * m * n` qubits).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/honeycomb_floquet> -/
def isg (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) : StabCode (HexVert m n) :=
  isgWithOutcome m n r (canonicalOutcome m n) (sum_canonicalOutcome m n)

theorem isgWithOutcome_isGeneratedBy (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (isgWithOutcome m n r s hs).IsGeneratedBy (isgGen m n r s) :=
  StabCode.ofChecks_isGeneratedBy _ _

theorem plaquetteOp_mem_isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2))
    (p : HexFace m n) :
    plaquetteOp m n p ∈ isgWithOutcome m n r s hs :=
  (isgWithOutcome_isGeneratedBy m n r s hs).mem (Sum.inl p)

theorem signed_edgeCheck_mem_isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2))
    (e : HexFace m n) :
    Pauli.signed (s e) (edgeCheck m n r e) ∈ isgWithOutcome m n r s hs :=
  (isgWithOutcome_isGeneratedBy m n r s hs).mem (Sum.inr e)

theorem plaquetteOp_mem_isg (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) (p : HexFace m n) :
    plaquetteOp m n p ∈ isg m n r :=
  plaquetteOp_mem_isgWithOutcome m n r _ _ p

theorem edgeCheck_toSymp_mem_isg_hat (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (e : HexFace m n) :
    (edgeCheck m n r e).toSymp ∈ (isg m n r).hat := by
  have h := StabCode.toSymp_mem_hat (signed_edgeCheck_mem_isgWithOutcome m n r
    (canonicalOutcome m n) (sum_canonicalOutcome m n) e)
  rwa [Pauli.toSymp_signed] at h

theorem edgeCheck_mem_isg_of_even (m n : ℕ) [NeZero m] [NeZero n] (heven : Even (m * n))
    (r : Fin 3) (e : HexFace m n) :
    edgeCheck m n r e ∈ isg m n r := by
  have h : Pauli.signed (canonicalOutcome m n e) (edgeCheck m n r e) ∈ isg m n r :=
    signed_edgeCheck_mem_isgWithOutcome m n r (canonicalOutcome m n) (sum_canonicalOutcome m n) e
  have h0 : canonicalOutcome m n e = 0 := congrFun (canonicalOutcome_eq_zero_of_even heven) e
  rwa [h0, Pauli.signed_zero] at h

/-- All parity-consistent measurement outcome branches at round `r` have the exact same symplectic
subspace `hat = range (isgCheckMap m n r)`. -/
theorem isgWithOutcome_hat_eq_range (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (isgWithOutcome m n r s hs).hat = LinearMap.range (isgCheckMap m n r) := by
  rw [isgWithOutcome, StabCode.hat_ofChecks]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single (M := fun _ => F2) i (1 : F2), ?_⟩
    change ∑ j, Pi.single (M := fun _ => F2) i (1 : F2) j • (isgGen m n r 0 j).toSymp =
      (isgGen m n r s i).toSymp
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_smul]
      cases i <;> simp [isgGen]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rintro _ ⟨g, rfl⟩
    change ∑ i, g i • (isgGen m n r 0 i).toSymp ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hsymp : (isgGen m n r 0 i).toSymp = (isgGen m n r s i).toSymp := by
      cases i <;> simp [isgGen]
    rw [hsymp]
    exact Submodule.subset_span ⟨i, rfl⟩

theorem isgWithOutcome_hat_eq_isg_hat (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (isgWithOutcome m n r s hs).hat = (isg m n r).hat := by
  rw [isgWithOutcome_hat_eq_range, isg, isgWithOutcome_hat_eq_range]

/-- Every parity-consistent outcome branch at round `r` is Pauli-conjugate to `isg m n r`. -/
theorem exists_conj_isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    ∃ E : Pauli (HexVert m n), isgWithOutcome m n r s hs = (isg m n r).conj E :=
  StabCode.exists_conj_eq_of_hat_eq (isgWithOutcome_hat_eq_isg_hat m n r s hs).symm

/-- **Exact Rank Theorem for `ISG r`**: `rank (isgWithOutcome m n r s hs) + 2 = 18 * m * n`. -/
theorem isgWithOutcome_rank_add (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (isgWithOutcome m n r s hs).rank + 2 = 18 * m * n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (isgCheckMap m n r)
  rw [← isgWithOutcome_hat_eq_range m n r s hs, isg_finrank_ker,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hex666_card_faces] at hrn
  have h18 : 9 * m * n + 9 * m * n = 18 * m * n := by ring
  rw [h18] at hrn
  exact hrn

/-- Exact rank of `isg m n r`: `18 * m * n - 2`. -/
theorem isg_rank (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (isg m n r).rank = 18 * m * n - 2 := by
  have h : (isg m n r).rank + 2 = 18 * m * n :=
    isgWithOutcome_rank_add m n r (canonicalOutcome m n) (sum_canonicalOutcome m n)
  omega

/-- **Exact `k = 2` Logical Qubits Theorem**: for every `m, n ≥ 1`, every round `r : Fin 3`, and
every parity-consistent outcome `s`, the instantaneous stabilizer group of the Hastings–Haah
honeycomb code encodes **exact `k = 2` logical qubits**. -/
theorem isgWithOutcome_numLogical_eq_two (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    (isgWithOutcome m n r s hs).numLogical = 2 := by
  have h1 := (isgWithOutcome m n r s hs).rank_add_numLogical
  have h2 := isgWithOutcome_rank_add m n r s hs
  rw [hex666_card_qubits] at h1
  omega

theorem isg_numLogical_eq_two (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3) :
    (isg m n r).numLogical = 2 :=
  isgWithOutcome_numLogical_eq_two m n r (canonicalOutcome m n) (sum_canonicalOutcome m n)

end ISG

/-! ### Part 3: Dynamical Measurement Transition (`ISG r → ISG (r + 1)`) & Spacetime Detectors -/

section Dynamics

/-- Sequential measurement update of a Pauli subgroup `S` by a list `L` of `(P, b)` pairs
(measured Hermitian operator `P` with outcome bit `b`), iterating `Pauli.measureSubgroup`. -/
def foldMeasure {ι : Type*} [Fintype ι] (S : Subgroup (Pauli ι)) :
    List (Pauli ι × F2) → Subgroup (Pauli ι)
  | [] => S
  | (P, b) :: rest => foldMeasure (Pauli.measureSubgroup S P b) rest

/-- Sequential measurement projection matrix `Π_L = ∏_{(P, b) ∈ L} measProj P b` acting on
state vectors, with the head measurement applied rightmost (first in time). -/
noncomputable def foldMeasProj {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List (Pauli ι × F2) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | (P, b) :: rest => foldMeasProj rest * Pauli.measProj P b

private theorem isHermitian_signed' {ι : Type*} [Fintype ι] {b : F2} {P : Pauli ι}
    (hP : P.IsHermitian) : (Pauli.signed b P).IsHermitian := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simpa using hP
  · rw [Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
    exact GenPauli.isHermitian_iff_mul_self.1 hP

/-- Two-coset characterization of `Pauli.measureSubgroup S P b` for a Hermitian Pauli `P`. -/
private theorem mem_measureSubgroup_iff' {ι : Type*} [Fintype ι] {S : Subgroup (Pauli ι)}
    {P : Pauli ι} (hP : P.IsHermitian) (b : F2) {x : Pauli ι} :
    x ∈ Pauli.measureSubgroup S P b ↔
      (x ∈ S ∧ Commute x P) ∨ (Pauli.signed b P * x ∈ S ∧ Commute (Pauli.signed b P * x) P) := by
  set P' := Pauli.signed b P
  have hP'_inv : P'⁻¹ = P' := isHermitian_signed' hP
  have hP'_sq : P' * P' = 1 := GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed' hP)
  have hcommP' : ∀ {N : Pauli ι}, Commute N P → Commute N P' := fun hN =>
    (GenPauli.commute_congr rfl (Pauli.toSymp_signed b P).symm).1 hN
  let S₀ : Subgroup (Pauli ι) :=
    { carrier := {N | N ∈ S ∧ Commute N P}
      one_mem' := ⟨S.one_mem, Commute.one_left P⟩
      mul_mem' := fun ha hb => ⟨S.mul_mem ha.1 hb.1, ha.2.mul_left hb.2⟩
      inv_mem' := fun ha => ⟨S.inv_mem ha.1, ha.2.inv_left⟩ }
  let H : Subgroup (Pauli ι) :=
    { carrier := {y | y ∈ S₀ ∨ P' * y ∈ S₀}
      one_mem' := Or.inl S₀.one_mem
      mul_mem' := by
        rintro y z (hy | hy) (hz | hz)
        · exact Or.inl (S₀.mul_mem hy hz)
        · right
          rw [← mul_assoc, (hcommP' hy.2).symm.eq, mul_assoc]
          exact S₀.mul_mem hy hz
        · right
          rw [← mul_assoc]
          exact S₀.mul_mem hy hz
        · left
          have hyz : (P' * y) * (P' * z) = y * z := by
            rw [← mul_assoc (P' * y), (hcommP' hy.2).eq, ← mul_assoc, hP'_sq, one_mul]
          exact hyz ▸ S₀.mul_mem hy hz
      inv_mem' := by
        rintro y (hy | hy)
        · exact Or.inl (S₀.inv_mem hy)
        · right
          have h1 : P' * y = y * P' := by
            calc P' * y = (P' * y) * (P' * P') := by rw [hP'_sq, mul_one]
              _ = ((P' * y) * P') * P' := by rw [← mul_assoc]
              _ = (P' * (P' * y)) * P' := by rw [(hcommP' hy.2).eq]
              _ = y * P' := by rw [← mul_assoc, hP'_sq, one_mul]
          have hinv : P' * y⁻¹ = (P' * y)⁻¹ := by
            rw [h1, _root_.mul_inv_rev, hP'_inv]
          rw [hinv]
          exact S₀.inv_mem hy }
  have hEq : Pauli.measureSubgroup S P b = H := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun y hy => ?_
    · rintro y (rfl | hy)
      · exact Or.inr (by rw [hP'_sq]; exact S₀.one_mem)
      · exact Or.inl hy
    · rcases hy with hy | hy
      · exact Subgroup.subset_closure (Or.inr hy)
      · have h1 : P' ∈ Pauli.measureSubgroup S P b := Subgroup.subset_closure (Or.inl rfl)
        have h2 : P' * y ∈ Pauli.measureSubgroup S P b := Subgroup.subset_closure (Or.inr hy)
        have h3 : P' * (P' * y) = y := by rw [← mul_assoc, hP'_sq, one_mul]
        exact h3 ▸ (Pauli.measureSubgroup S P b).mul_mem h1 h2
  rw [hEq]
  rfl

/-- **General Commuting Multi-Measurement Theorem**: sequentially measuring any list `L` of
pairwise commuting Hermitian Pauli operators on a subgroup `S` produces the exact subgroup
generated by the measured signed operators `{(-1)^b P | (P, b) ∈ L}` together with all elements of
`S` that commute with every operator in `L` (independent of measurement order). -/
theorem foldMeasure_eq_closure {ι : Type*} [Fintype ι] (S : Subgroup (Pauli ι))
    (L : List (Pauli ι × F2))
    (hH : ∀ x ∈ L, x.1.IsHermitian)
    (hC : ∀ x ∈ L, ∀ y ∈ L, Commute x.1 y.1) :
    foldMeasure S L =
      Subgroup.closure ({Q | ∃ x ∈ L, Q = Pauli.signed x.2 x.1} ∪
        {N | N ∈ S ∧ ∀ x ∈ L, Commute N x.1}) := by
  induction L generalizing S with
  | nil =>
    simp [foldMeasure]
  | cons a rest ih =>
    rcases a with ⟨P, b⟩
    have hP : P.IsHermitian := hH (P, b) (List.mem_cons_self ..)
    have hH_rest : ∀ x ∈ rest, x.1.IsHermitian :=
      fun x hx => hH x (List.mem_cons_of_mem _ hx)
    have hC_rest : ∀ x ∈ rest, ∀ y ∈ rest, Commute x.1 y.1 :=
      fun x hx y hy => hC x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hCP : ∀ x ∈ rest, Commute P x.1 :=
      fun x hx => hC (P, b) (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
    have hP'_sq : Pauli.signed b P * Pauli.signed b P = 1 :=
      GenPauli.isHermitian_iff_mul_self.1 (isHermitian_signed' hP)
    rw [foldMeasure, ih (Pauli.measureSubgroup S P b) hH_rest hC_rest]
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
    · rintro Q (⟨x, hx, rfl⟩ | ⟨hQ, hQrest⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨x, List.mem_cons_of_mem _ hx, rfl⟩)
      · rcases (mem_measureSubgroup_iff' hP b).1 hQ with ⟨hQS, hQP⟩ | ⟨hyS, hyP⟩
        · refine Subgroup.subset_closure (Or.inr ⟨hQS, fun x hx => ?_⟩)
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hQP
          · exact hQrest x hx'
        · have hy_rest : ∀ x ∈ rest, Commute (Pauli.signed b P * Q) x.1 := by
            intro x hx
            have hc1 : Commute (Pauli.signed b P) x.1 :=
              (GenPauli.commute_congr (Pauli.toSymp_signed b P).symm rfl).1 (hCP x hx)
            exact hc1.mul_left (hQrest x hx)
          have hPmem : Pauli.signed b P ∈ Subgroup.closure
              ({Q | ∃ x ∈ (P, b) :: rest, Q = Pauli.signed x.2 x.1} ∪
                {N | N ∈ S ∧ ∀ x ∈ (P, b) :: rest, Commute N x.1}) :=
            Subgroup.subset_closure (Or.inl ⟨(P, b), List.mem_cons_self .., rfl⟩)
          have hymem : Pauli.signed b P * Q ∈ Subgroup.closure
              ({Q | ∃ x ∈ (P, b) :: rest, Q = Pauli.signed x.2 x.1} ∪
                {N | N ∈ S ∧ ∀ x ∈ (P, b) :: rest, Commute N x.1}) := by
            refine Subgroup.subset_closure (Or.inr ⟨hyS, fun x hx => ?_⟩)
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hyP
            · exact hy_rest x hx'
          have hQeq : Pauli.signed b P * (Pauli.signed b P * Q) = Q := by
            rw [← mul_assoc, hP'_sq, one_mul]
          exact hQeq ▸ Subgroup.mul_mem _ hPmem hymem
    · rintro Q (⟨x, hx, rfl⟩ | ⟨hQS, hQall⟩)
      · rcases List.mem_cons.1 hx with rfl | hx'
        · refine Subgroup.subset_closure (Or.inr ⟨Subgroup.subset_closure (Or.inl rfl),
            fun y hy => ?_⟩)
          exact (GenPauli.commute_congr (Pauli.toSymp_signed b P).symm rfl).1 (hCP y hy)
        · exact Subgroup.subset_closure (Or.inl ⟨x, hx', rfl⟩)
      · refine Subgroup.subset_closure (Or.inr ⟨Subgroup.subset_closure
          (Or.inr ⟨hQS, hQall (P, b) (List.mem_cons_self ..)⟩),
          fun y hy => hQall y (List.mem_cons_of_mem _ hy)⟩)

/-- Sequential measurement projection maps any state fixed by `S` into the fixed space of
`foldMeasure S L`. -/
theorem foldMeasProj_mulVec_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subgroup (Pauli ι)) (L : List (Pauli ι × F2))
    (hH : ∀ x ∈ L, x.1.IsHermitian)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ Pauli.fixedSpace (S : Set (Pauli ι))) :
    foldMeasProj L *ᵥ ψ ∈ Pauli.fixedSpace (foldMeasure S L : Set (Pauli ι)) := by
  induction L generalizing S ψ with
  | nil =>
    simpa [foldMeasProj, foldMeasure] using hψ
  | cons a rest ih =>
    rcases a with ⟨P, b⟩
    have hP : P.IsHermitian := hH (P, b) (List.mem_cons_self ..)
    have hH_rest : ∀ x ∈ rest, x.1.IsHermitian :=
      fun x hx => hH x (List.mem_cons_of_mem _ hx)
    rw [foldMeasProj, ← Matrix.mulVec_mulVec, foldMeasure]
    exact ih (Pauli.measureSubgroup S P b) hH_rest (Pauli.measProj_mulVec_mem hP b hψ)

/-- Plaquette-compatibility condition between round-`r` outcomes `s` and round-`(r + 1)` outcomes
`s'`: around every color-`(r + 2)` hexagonal plaquette `p`, the parity of its 3 round-`(r + 1)`
boundary edge outcomes equals the parity of its 3 round-`r` boundary edge outcomes (extracting the
`+1` plaquette `plaquetteOp m n p`). -/
def IsCompatibleOutcome (m n : ℕ) (r : Fin 3) (s s' : HexFace m n → F2) : Prop :=
  ∀ p : HexFace m n, hexColor m n p = r + 2 →
    ∑ e ∈ faceFalseVerts m n p, s' e = ∑ e ∈ faceFalseVerts m n p, s e

/-- Compatible round-`(r + 1)` outcomes automatically preserve the global parity `∑ e, s e`. -/
theorem IsCompatibleOutcome.sum_eq {m n : ℕ} [NeZero m] [NeZero n] {r : Fin 3}
    {s s' : HexFace m n → F2} (h : IsCompatibleOutcome m n r s s') :
    ∑ e : HexFace m n, s' e = ∑ e : HexFace m n, s e := by
  have hpart := biUnion_faceFalseVerts_of_color m n (r + 2)
  have hdisj := faceFalseVerts_pairwiseDisjoint_of_color m n (r + 2)
  calc ∑ e : HexFace m n, s' e
      = ∑ e ∈ (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r + 2).biUnion
          (faceFalseVerts m n), s' e := by rw [hpart]
    _ = ∑ p ∈ Finset.univ.filter (fun p : HexFace m n => hexColor m n p = r + 2),
          ∑ e ∈ faceFalseVerts m n p, s' e := Finset.sum_biUnion hdisj
    _ = ∑ p ∈ Finset.univ.filter (fun p : HexFace m n => hexColor m n p = r + 2),
          ∑ e ∈ faceFalseVerts m n p, s e := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact h p (Finset.mem_filter.1 hp).2
    _ = ∑ e ∈ (Finset.univ.filter fun p : HexFace m n => hexColor m n p = r + 2).biUnion
          (faceFalseVerts m n), s e := (Finset.sum_biUnion hdisj).symm
    _ = ∑ e : HexFace m n, s e := by rw [hpart]

set_option linter.longDeclaration false in
/-- **Exact One-Round Measurement Transition (`ISG r → ISG (r + 1)`)**: starting from
`isgWithOutcome m n r s hs` and measuring all `9 * m * n` round-`(r + 1)` edge checks in **any**
order `L` with plaquette-compatible outcomes `s'`, every plaquette survives unchanged and the
post-measurement stabilizer group equals `isgWithOutcome m n (r + 1) s' hs'` on the nose. -/
theorem isg_transition (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s s' : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2))
    (hcomp : IsCompatibleOutcome m n r s s')
    (L : List (Pauli (HexVert m n) × F2))
    (hL : ∀ x, x ∈ L ↔ ∃ e : HexFace m n, x = (edgeCheck m n (r + 1) e, s' e)) :
    foldMeasure (isgWithOutcome m n r s hs).toSubgroup L =
      (isgWithOutcome m n (r + 1) s' (hcomp.sum_eq.trans hs)).toSubgroup := by
  have hs' : ∑ e : HexFace m n, s' e = ((m * n : ℕ) : F2) := hcomp.sum_eq.trans hs
  have hH : ∀ x ∈ L, x.1.IsHermitian := by
    intro x hx
    obtain ⟨e, rfl⟩ := (hL x).1 hx
    exact edgeCheck_isHermitian m n (r + 1) e
  have hC : ∀ x ∈ L, ∀ y ∈ L, Commute x.1 y.1 := by
    intro x hx y hy
    obtain ⟨e₁, rfl⟩ := (hL x).1 hx
    obtain ⟨e₂, rfl⟩ := (hL y).1 hy
    exact commute_edgeCheck_same_round m n (r + 1) e₁ e₂
  rw [foldMeasure_eq_closure _ L hH hC]
  set S := isgWithOutcome m n r s hs
  set T := isgWithOutcome m n (r + 1) s' hs'
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro Q (⟨x, hx, rfl⟩ | ⟨hQS, hQcomm⟩)
    · obtain ⟨e, rfl⟩ := (hL x).1 hx
      exact signed_edgeCheck_mem_isgWithOutcome m n (r + 1) s' hs' e
    · -- Express `Q ∈ S` as a product of plaquettes and round-`r` edge checks.
      have hsq : ∀ i, isgGen m n r s i * isgGen m n r s i = 1 :=
        fun i => GenPauli.isHermitian_iff_mul_self.1 (isgGen_isHermitian m n r s i)
      have hc := isgGen_commute m n r s
      have hrepr : ∀ P ∈ S.toSubgroup, ∃ t : Finset (HexFace m n ⊕ HexFace m n),
          P = t.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) := by
        intro P hP
        change P ∈ Subgroup.closure (Set.range (isgGen m n r s)) at hP
        induction hP using Subgroup.closure_induction_left with
        | one => exact ⟨∅, by simp⟩
        | mul_left _ hx _ _ ih =>
          obtain ⟨j, rfl⟩ := hx; obtain ⟨t, rfl⟩ := ih
          exact Pauli.exists_mul_noncommProd_eq hsq hc j t
        | inv_mul_cancel _ hx _ _ ih =>
          obtain ⟨j, rfl⟩ := hx; obtain ⟨t, rfl⟩ := ih
          rw [isgGen_isHermitian m n r s j]
          exact Pauli.exists_mul_noncommProd_eq hsq hc j t
      obtain ⟨t, rfl⟩ := hrepr Q hQS
      let A : Finset (HexFace m n) := Finset.univ.filter fun p => Sum.inl p ∈ t
      let B : Finset (HexFace m n) := Finset.univ.filter fun e => Sum.inr e ∈ t
      have ht_split : t = A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext i
        cases i with
        | inl p => simp [A, B]
        | inr e => simp [A, B]
      have hdAB : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
          (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
      let P_A : Pauli (HexVert m n) :=
        A.noncommProd (plaquetteOp m n)
          (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _)
      let P_B : Pauli (HexVert m n) :=
        B.noncommProd (fun e => Pauli.signed (s e) (edgeCheck m n r e))
          (Pauli.setPairwise_commute (fun e₁ e₂ =>
            (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
              (Pauli.toSymp_signed _ _).symm).1 (commute_edgeCheck_same_round m n r e₁ e₂)) _)
      have hQ_eq : t.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) = P_A * P_B := by
        have h1 : t.noncommProd (isgGen m n r s) (Pauli.setPairwise_commute hc _) =
            (A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩).noncommProd
              (isgGen m n r s) (Pauli.setPairwise_commute hc _) := by
          rw [ht_split]
        rw [h1, Finset.noncommProd_union_of_disjoint hdAB,
          noncommProd_map_eq _ _ _ hc _
            (Pauli.setPairwise_commute (commute_plaquetteOp_plaquetteOp m n) _),
          noncommProd_map_eq _ _ _ hc _
            (Pauli.setPairwise_commute (fun e₁ e₂ =>
              (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                (Pauli.toSymp_signed _ _).symm).1 (commute_edgeCheck_same_round m n r e₁ e₂)) _)]
        rfl
      rw [hQ_eq]
      have hPA_mem : P_A ∈ T.toSubgroup :=
        noncommProd_mem_subgroup T.toSubgroup A _ _ fun p _ =>
          plaquetteOp_mem_isgWithOutcome m n (r + 1) s' hs' p
      -- `P_B` commutes with every round-`(r + 1)` edge check.
      have hPB_comm : ∀ e' : HexFace m n, Commute P_B (edgeCheck m n (r + 1) e') := by
        intro e'
        have hQ_e' : Commute (P_A * P_B) (edgeCheck m n (r + 1) e') := by
          rw [← hQ_eq]
          exact hQcomm (edgeCheck m n (r + 1) e', s' e') ((hL _).2 ⟨e', rfl⟩)
        have hPA_e' : Commute P_A (edgeCheck m n (r + 1) e') :=
          commute_noncommProd_left _ A _ _ fun p _ => commute_plaquetteOp_edgeCheck m n p (r + 1) e'
        rw [Pauli.commute_iff, GenPauli.toSymp_mul, map_add, LinearMap.add_apply,
          Pauli.commute_iff.1 hPA_e', zero_add] at hQ_e'
        exact Pauli.commute_iff.2 hQ_e'
      -- Commutation forces `B` to be invariant across every color-`(r + 1)` edge.
      have hPB_symp : P_B.toSymp = sympOn r (B.biUnion (edgeVerts m n r)) := by
        have h1 : P_B = Pauli.signed (∑ e ∈ B, s e) (pauliOn r (B.biUnion (edgeVerts m n r))) := by
          rw [pauliOn_biUnion_of_pairwiseDisjoint r B (edgeVerts m n r)
            (edgeVerts_pairwiseDisjoint m n r B)]
          exact noncommProd_signed B s (edgeCheck m n r) (commute_edgeCheck_same_round m n r)
        rw [h1, Pauli.toSymp_signed, toSymp_pauliOn]
      have hB_inv : ∀ e' : HexFace m n,
          e' ∈ B ↔ (matchPartner m n r).symm (matchPartner m n (r + 1) e') ∈ B := by
        intro e'
        have h0 := Pauli.commute_iff.1 (hPB_comm e')
        rw [hPB_symp, edgeCheck, toSymp_pauliOn, form_sympOn] at h0
        have hrne : r ≠ r + 1 := by rcases fin3_cases r with rfl | rfl | rfl <;> decide
        simp only [hrne, ↓reduceIte] at h0
        set v₁ : HexVert m n := (e'.1, e'.2, false)
        set v₂ : HexVert m n :=
          ((matchPartner m n (r + 1) e').1, (matchPartner m n (r + 1) e').2, true)
        have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂]
        have hv1_mem : v₁ ∈ B.biUnion (edgeVerts m n r) ↔ e' ∈ B := by
          simp only [Finset.mem_biUnion, v₁, edgeVerts, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Bool.false_eq_true, and_false, or_false, and_true]
          constructor
          · rintro ⟨e, heB, h1, h2⟩; exact (Prod.ext h1.symm h2.symm) ▸ heB
          · intro heB; exact ⟨e', heB, rfl, rfl⟩
        have hv2_mem : v₂ ∈ B.biUnion (edgeVerts m n r) ↔
            (matchPartner m n r).symm (matchPartner m n (r + 1) e') ∈ B := by
          simp only [Finset.mem_biUnion, v₂, edgeVerts, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, and_true]
          constructor
          · rintro ⟨e, heB, h1, h2⟩
            have hmp : matchPartner m n r e = matchPartner m n (r + 1) e' :=
              Prod.ext h1.symm h2.symm
            rwa [← (Equiv.eq_symm_apply _).2 hmp]
          · intro heB
            refine ⟨(matchPartner m n r).symm (matchPartner m n (r + 1) e'), heB, ?_⟩
            simp
        have hinter : ((B.biUnion (edgeVerts m n r) ∩ edgeVerts m n (r + 1) e').card : F2) =
            (if e' ∈ B then 1 else 0) +
              (if (matchPartner m n r).symm (matchPartner m n (r + 1) e') ∈ B then 1 else 0) := by
          have hpair : edgeVerts m n (r + 1) e' = {v₁, v₂} := rfl
          rw [hpair]
          by_cases h1 : e' ∈ B <;> by_cases h2 :
              (matchPartner m n r).symm (matchPartner m n (r + 1) e') ∈ B
          · have heq : B.biUnion (edgeVerts m n r) ∩ {v₁, v₂} = {v₁, v₂} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact And.right
              · rintro (rfl | rfl)
                · exact ⟨hv1_mem.2 h1, Or.inl rfl⟩
                · exact ⟨hv2_mem.2 h2, Or.inr rfl⟩
            rw [heq, Finset.card_pair hv12]; simp only [h1, h2, ↓reduceIte]; decide
          · have heq : B.biUnion (edgeVerts m n r) ∩ {v₁, v₂} = {v₁} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, rfl | rfl⟩
                · rfl
                · exact absurd (hv2_mem.1 hw) h2
              · rintro rfl; exact ⟨hv1_mem.2 h1, Or.inl rfl⟩
            rw [heq, Finset.card_singleton]; simp [h1, h2]
          · have heq : B.biUnion (edgeVerts m n r) ∩ {v₁, v₂} = {v₂} := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, rfl | rfl⟩
                · exact absurd (hv1_mem.1 hw) h1
                · rfl
              · rintro rfl; exact ⟨hv2_mem.2 h2, Or.inr rfl⟩
            rw [heq, Finset.card_singleton]; simp [h1, h2]
          · have heq : B.biUnion (edgeVerts m n r) ∩ {v₁, v₂} = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with ⟨hw, rfl | rfl⟩
              · exact h1 (hv1_mem.1 hw)
              · exact h2 (hv2_mem.1 hw)
            rw [heq, Finset.card_empty]; simp [h1, h2]
        rw [hinter] at h0
        by_cases h1 : e' ∈ B <;> by_cases h2 :
            (matchPartner m n r).symm (matchPartner m n (r + 1) e') ∈ B <;> simp [h1, h2] at h0 ⊢
      -- Hence `B` is constant on each color-`(r + 2)` face's `faceFalseVerts`.
      have hB_face : ∀ p : HexFace m n, hexColor m n p = r + 2 →
          ∀ e ∈ faceFalseVerts m n p, e ∈ B ↔ p ∈ B := by
        intro p hp e he
        have hr_ne : r ≠ hexColor m n p := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hr1_ne : r + 1 ≠ hexColor m n p := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hr_eq : r = hexColor m n p + 1 := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hr1_eq : r + 1 = hexColor m n p + 2 := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hmr := matchPartner_on_faceFalseVerts m n p hr_ne
        have hmr1 := matchPartner_on_faceFalseVerts m n p hr1_ne
        have hne12 : hexColor m n p + 1 ≠ hexColor m n p + 2 := by
          rcases fin3_cases (hexColor m n p) with hc | hc | hc <;> rw [hc] <;> decide
        rcases hmr with ⟨_, h0r, _, h2r⟩ | ⟨hbad, _⟩
        · rcases hmr1 with ⟨hbad, _⟩ | ⟨_, h0r1, h1r1, _⟩
          · exact absurd (hr1_eq.symm.trans hbad) hne12.symm
          · have hstep1 : (p.1, p.2) ∈ B ↔ (p.1, p.2 - 1) ∈ B := by
              have h := hB_inv (p.1, p.2)
              rwa [h0r1, ← h2r, Equiv.symm_apply_apply] at h
            have hstep2 : (p.1 - 1, p.2) ∈ B ↔ (p.1, p.2) ∈ B := by
              have h := hB_inv (p.1 - 1, p.2)
              rwa [h1r1, ← h0r, Equiv.symm_apply_apply, h0r] at h
            simp only [faceFalseVerts, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · rfl
            · exact hstep2
            · exact hstep1.symm
        · exact absurd (hr_eq.symm.trans hbad) hne12
      -- Partition `B` into whole triples `faceFalseVerts p` for color-`(r + 2)` faces `p ∈ C`.
      let C : Finset (HexFace m n) :=
        Finset.univ.filter fun p : HexFace m n => hexColor m n p = r + 2 ∧ p ∈ B
      have hB_eq : B = C.biUnion (faceFalseVerts m n) := by
        ext e
        simp only [Finset.mem_biUnion, C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heB
          let p := faceOfColorFalse m n (r + 2) e
          have hp : hexColor m n p = r + 2 := hexColor_faceOfColorFalse m n (r + 2) e
          have he_in : e ∈ faceFalseVerts m n p :=
            (mem_faceFalseVerts_iff_eq_faceOfColorFalse m n hp e).2 rfl
          exact ⟨p, ⟨hp, (hB_face p hp e he_in).1 heB⟩, he_in⟩
        · rintro ⟨p, ⟨hp, hpB⟩, he_in⟩
          exact (hB_face p hp e he_in).2 hpB
      have hC_disj : (C : Set (HexFace m n)).PairwiseDisjoint (faceFalseVerts m n) := by
        refine (faceFalseVerts_pairwiseDisjoint_of_color m n (r + 2)).subset ?_
        intro p hp
        simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      -- Each color-`(r + 2)` face's signed round-`r` edge product lies in `T`.
      have hface_mem_T : ∀ p ∈ C,
          (faceFalseVerts m n p).noncommProd (fun e => Pauli.signed (s e) (edgeCheck m n r e))
            (Pauli.setPairwise_commute (fun e₁ e₂ =>
              (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                (Pauli.toSymp_signed _ _).symm).1 (commute_edgeCheck_same_round m n r e₁ e₂)) _) ∈
            T.toSubgroup := by
        intro p hpC
        have hp : hexColor m n p = r + 2 := (Finset.mem_filter.1 hpC).2.1
        rw [noncommProd_signed _ s _ (commute_edgeCheck_same_round m n r), ← hcomp p hp]
        have h1 : hexColor m n p + 1 = r := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have h2 : hexColor m n p + 2 = r + 1 := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hpf := plaquette_eq_prod_edges m n p
        rw [h1, h2] at hpf
        have hr1_ne : r + 1 ≠ hexColor m n p := by
          rw [hp]; rcases fin3_cases r with rfl | rfl | rfl <;> decide
        have hsq2 :
            (faceFalseVerts m n p).noncommProd (edgeCheck m n (r + 1))
                (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n (r + 1)) _) *
            (faceFalseVerts m n p).noncommProd (edgeCheck m n (r + 1))
                (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n (r + 1)) _) = 1 := by
          rw [prod_boundary_edgeChecks m n p hr1_ne]
          exact GenPauli.isHermitian_iff_mul_self.1 (pauliOn_isHermitian (r + 1) _)
        have hedge_eq :
            (faceFalseVerts m n p).noncommProd (edgeCheck m n r)
              (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n r) _) =
            plaquetteOp m n p *
              (faceFalseVerts m n p).noncommProd (edgeCheck m n (r + 1))
                (Pauli.setPairwise_commute (commute_edgeCheck_same_round m n (r + 1)) _) := by
          rw [hpf, mul_assoc, hsq2, mul_one]
        rw [hedge_eq, Pauli.signed_eq_scalar_mul,
          ← mul_assoc (Pauli.scalar _), GenPauli.scalar_mul_comm _ (plaquetteOp m n p),
          mul_assoc (plaquetteOp m n p), ← Pauli.signed_eq_scalar_mul,
          ← noncommProd_signed _ s' _ (commute_edgeCheck_same_round m n (r + 1))]
        exact T.toSubgroup.mul_mem
          (plaquetteOp_mem_isgWithOutcome m n (r + 1) s' hs' p)
          (noncommProd_mem_subgroup T.toSubgroup _ _ _ fun e _ =>
            signed_edgeCheck_mem_isgWithOutcome m n (r + 1) s' hs' e)
      have hPB_mem : P_B ∈ T.toSubgroup := by
        have hPB_eq : P_B = (C.biUnion (faceFalseVerts m n)).noncommProd
            (fun e => Pauli.signed (s e) (edgeCheck m n r e))
            (Pauli.setPairwise_commute (fun e₁ e₂ =>
              (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                (Pauli.toSymp_signed _ _).symm).1
                (commute_edgeCheck_same_round m n r e₁ e₂)) _) := by
          dsimp only [P_B]
          rw [hB_eq]
        rw [hPB_eq]
        have key : ∀ D : Finset (HexFace m n),
            (D : Set (HexFace m n)).PairwiseDisjoint (faceFalseVerts m n) →
            (∀ p ∈ D, (faceFalseVerts m n p).noncommProd
              (fun e => Pauli.signed (s e) (edgeCheck m n r e))
              (Pauli.setPairwise_commute (fun e₁ e₂ =>
                (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                  (Pauli.toSymp_signed _ _).symm).1
                  (commute_edgeCheck_same_round m n r e₁ e₂)) _) ∈ T.toSubgroup) →
            (D.biUnion (faceFalseVerts m n)).noncommProd
              (fun e => Pauli.signed (s e) (edgeCheck m n r e))
              (Pauli.setPairwise_commute (fun e₁ e₂ =>
                (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                  (Pauli.toSymp_signed _ _).symm).1
                  (commute_edgeCheck_same_round m n r e₁ e₂)) _) ∈ T.toSubgroup := by
          intro D hC_disj hface_mem_T
          induction D using Finset.induction_on with
          | empty =>
            have hemp : (∅ : Finset (HexFace m n)).biUnion (faceFalseVerts m n) = ∅ :=
              Finset.biUnion_empty
            simp only [hemp]
            exact T.toSubgroup.one_mem
          | insert p C hpC ih =>
            have hins : (insert p C).biUnion (faceFalseVerts m n) =
                faceFalseVerts m n p ∪ C.biUnion (faceFalseVerts m n) := Finset.biUnion_insert
            have hdisj_p : Disjoint (faceFalseVerts m n p) (C.biUnion (faceFalseVerts m n)) := by
              rw [Finset.disjoint_biUnion_right]
              intro q hq
              exact hC_disj (Finset.mem_insert_self p C) (Finset.mem_insert_of_mem hq)
                (fun h => hpC (h ▸ hq))
            have h1 : ((insert p C).biUnion (faceFalseVerts m n)).noncommProd
                (fun e => Pauli.signed (s e) (edgeCheck m n r e))
                  (Pauli.setPairwise_commute (fun e₁ e₂ =>
                    (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                      (Pauli.toSymp_signed _ _).symm).1
                      (commute_edgeCheck_same_round m n r e₁ e₂)) _) =
                (faceFalseVerts m n p ∪ C.biUnion (faceFalseVerts m n)).noncommProd
                  (fun e => Pauli.signed (s e) (edgeCheck m n r e))
                  (Pauli.setPairwise_commute (fun e₁ e₂ =>
                    (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
                      (Pauli.toSymp_signed _ _).symm).1
                      (commute_edgeCheck_same_round m n r e₁ e₂)) _) := by
              simp only [hins]
            rw [h1, Finset.noncommProd_union_of_disjoint hdisj_p]
            exact T.toSubgroup.mul_mem
              (hface_mem_T p (Finset.mem_insert_self p C))
              (ih (hC_disj.subset (Finset.subset_insert p C))
                fun q hq => hface_mem_T q (Finset.mem_insert_of_mem hq))
        exact key C hC_disj hface_mem_T
      exact T.toSubgroup.mul_mem hPA_mem hPB_mem
  · change Subgroup.closure (Set.range (isgGen m n (r + 1) s')) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl p =>
      refine Subgroup.subset_closure (Or.inr ⟨plaquetteOp_mem_isgWithOutcome m n r s hs p,
        fun x hx => ?_⟩)
      obtain ⟨e, rfl⟩ := (hL x).1 hx
      exact commute_plaquetteOp_edgeCheck m n p (r + 1) e
    | inr e =>
      exact Subgroup.subset_closure (Or.inl ⟨(edgeCheck m n (r + 1) e, s' e),
        (hL _).2 ⟨e, rfl⟩, rfl⟩)

/-- **Hilbert-space measurement transition (`ISG r → ISG (r + 1)`)**: projecting any code state
`ψ ∈ (isgWithOutcome m n r s hs).codeSpace` by all `9 * m * n` round-`(r + 1)` edge measurements
with compatible outcomes `s'` lands in `(isgWithOutcome m n (r + 1) s' hs').codeSpace`. -/
theorem isg_transition_codeSpace (m n : ℕ) [NeZero m] [NeZero n] (r : Fin 3)
    (s s' : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2))
    (hcomp : IsCompatibleOutcome m n r s s')
    (L : List (Pauli (HexVert m n) × F2))
    (hL : ∀ x, x ∈ L ↔ ∃ e : HexFace m n, x = (edgeCheck m n (r + 1) e, s' e))
    {ψ : (HexVert m n → F2) → ℂ} (hψ : ψ ∈ (isgWithOutcome m n r s hs).codeSpace) :
    foldMeasProj L *ᵥ ψ ∈ (isgWithOutcome m n (r + 1) s' (hcomp.sum_eq.trans hs)).codeSpace := by
  have hH : ∀ x ∈ L, x.1.IsHermitian := by
    intro x hx; obtain ⟨e, rfl⟩ := (hL x).1 hx; exact edgeCheck_isHermitian m n (r + 1) e
  have hmem := foldMeasProj_mulVec_mem (isgWithOutcome m n r s hs).toSubgroup L hH hψ
  rwa [isg_transition m n r s s' hs hcomp L hL] at hmem

/-! #### Multi-round Floquet measurement circuit and spacetime DEM detectors (`Dem.lean`) -/

/-- The check color measured in round `t` of the period-3 schedule: `t mod 3`. -/
def roundColor (t : ℕ) : Fin 3 := (t : ZMod 3)

/-- Canonical enumeration of the `9 * m * n` hexagonal faces / edges per round. -/
noncomputable def hexFaceEquiv (m n : ℕ) [NeZero m] [NeZero n] :
    Fin (9 * m * n) ≃ HexFace m n :=
  (Fintype.equivFinOfCardEq (hex666_card_faces m n)).symm

/-- Measurement list for `T` consecutive rounds of the Hastings–Haah honeycomb code: round
`t : Fin T` measures all `9 * m * n` edge checks of color `roundColor t.val`. -/
noncomputable def floquetMeasList (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ) :
    List (Pauli (HexVert m n)) :=
  List.ofFn fun idx : Fin (T * (9 * m * n)) =>
    let p := finProdFinEquiv.symm idx
    edgeCheck m n (roundColor p.1.val) (hexFaceEquiv m n p.2)

/-- The `T`-round flat measurement circuit (`FlatCircuit`, from `FTQCLean.Circuit.Dem`) of the
Hastings–Haah honeycomb code, containing `T * (9 * m * n)` weight-2 `mpp` instructions. -/
noncomputable def floquetCircuit (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ) :
    FlatCircuit (HexVert m n) :=
  (floquetMeasList m n T).map CircuitInstr.mpp

theorem floquetCircuit_numMeas (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ) :
    (floquetCircuit m n T).numMeas = T * (9 * m * n) := by
  rw [floquetCircuit, FlatCircuit.numMeas_map_mpp, floquetMeasList, List.length_ofFn]

/-- Index bijection `(Fin T × HexFace m n) ≃ Fin (floquetCircuit m n T).numMeas` locating the
measurement of edge `e` in round `t`. -/
noncomputable def floquetMeasEquiv (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ) :
    Fin T × HexFace m n ≃ Fin (floquetCircuit m n T).numMeas :=
  ((Equiv.refl (Fin T)).prodCongr (hexFaceEquiv m n).symm).trans
    (finProdFinEquiv.trans (finCongr (floquetCircuit_numMeas m n T).symm))

theorem floquetCircuit_measPauli (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : Fin T) (e : HexFace m n) :
    (floquetCircuit m n T).measPauli (floquetMeasEquiv m n T (t, e)) =
      edgeCheck m n (roundColor t.val) e := by
  have h := FlatCircuit.measPauli_map_mpp (floquetMeasList m n T) (floquetMeasEquiv m n T (t, e))
  refine h.trans ?_
  have hv : (floquetMeasEquiv m n T (t, e)).val =
      (finProdFinEquiv (t, (hexFaceEquiv m n).symm e)).val := rfl
  simp only [floquetMeasList, List.getElem_ofFn, hv, Fin.eta, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

theorem floquetCircuit_backPropSymp (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (w : Fin (floquetCircuit m n T).numMeas → F2) :
    (floquetCircuit m n T).backPropSymp w =
      ∑ t : Fin T, ∑ e : HexFace m n,
        w (floquetMeasEquiv m n T (t, e)) • (edgeCheck m n (roundColor t.val) e).toSymp := by
  unfold FlatCircuit.backPropSymp
  rw [← Equiv.sum_comp (floquetMeasEquiv m n T), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∀ k, (floquetCircuit m n T).cliffordPrefix k = 1 :=
    FlatCircuit.cliffordPrefix_map_mpp _
  rw [h1, inv_one, PauliAut.one_apply, floquetCircuit_measPauli]

/-- Weight-6 plaquette extraction mask in `floquetCircuit m n T` at rounds `(t, t + 1)` for a
face `p` of color `(t + 2 : Fin 3)`: XORs the 3 round-`t` and 3 round-`(t + 1)` boundary edges of
`p`. -/
noncomputable def plaquetteExtractMask (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : ℕ) (p : HexFace m n) :
    Fin (floquetCircuit m n T).numMeas → F2 :=
  fun k =>
    let te := (floquetMeasEquiv m n T).symm k
    if (te.1.val = t ∨ te.1.val = t + 1) ∧ te.2 ∈ faceFalseVerts m n p then 1 else 0

/-- Back-propagating the weight-6 plaquette extraction mask at rounds `(t, t + 1)` for a
color-`(t + 2)` face `p` recovers `(plaquetteOp m n p).toSymp` identically. -/
theorem backPropSymp_plaquetteExtractMask (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : ℕ) (ht : t + 1 < T) (p : HexFace m n)
    (hp : hexColor m n p = roundColor (t + 2)) :
    (floquetCircuit m n T).backPropSymp (plaquetteExtractMask m n T t p) =
      (plaquetteOp m n p).toSymp := by
  rw [floquetCircuit_backPropSymp]
  let t0 : Fin T := ⟨t, by omega⟩
  let t1 : Fin T := ⟨t + 1, ht⟩
  have ht01 : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp [t0, t1] at this
  have hsum :
      (∑ s : Fin T, ∑ e : HexFace m n,
        plaquetteExtractMask m n T t p (floquetMeasEquiv m n T (s, e)) •
          (edgeCheck m n (roundColor s.val) e).toSymp) =
      (∑ e ∈ faceFalseVerts m n p, (edgeCheck m n (roundColor t) e).toSymp) +
      (∑ e ∈ faceFalseVerts m n p, (edgeCheck m n (roundColor (t + 1)) e).toSymp) := by
    have hinner : ∀ s : Fin T,
        (∑ e : HexFace m n,
          plaquetteExtractMask m n T t p (floquetMeasEquiv m n T (s, e)) •
            (edgeCheck m n (roundColor s.val) e).toSymp) =
        if s = t0 ∨ s = t1 then
          ∑ e ∈ faceFalseVerts m n p, (edgeCheck m n (roundColor s.val) e).toSymp
        else 0 := by
      intro s
      by_cases hs : s = t0 ∨ s = t1
      · have hsv : s.val = t ∨ s.val = t + 1 := by rcases hs with rfl | rfl <;> simp [t0, t1]
        simp only [hs, ↓reduceIte, plaquetteExtractMask, Equiv.symm_apply_apply, hsv, true_and,
          ite_smul, one_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      · have hsv : ¬ (s.val = t ∨ s.val = t + 1) := by
          rintro (h | h)
          · exact hs (Or.inl (Fin.ext h))
          · exact hs (Or.inr (Fin.ext h))
        simp [hs, plaquetteExtractMask, hsv]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun s : Fin T => s = t0 ∨ s = t1) = {t0, t1} := by
      ext s; simp
    rw [hfilt, Finset.sum_pair ht01]
  rw [hsum]
  have hp1 : hexColor m n p + 1 = roundColor t := by
    rw [hp]
    have : ((t + 2 : ℕ) : ZMod 3) + 1 = (t : ZMod 3) := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      push_cast
      linear_combination h3
    exact this
  have hp2 : hexColor m n p + 2 = roundColor (t + 1) := by
    rw [hp]
    have : ((t + 2 : ℕ) : ZMod 3) + 2 = ((t + 1 : ℕ) : ZMod 3) := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      push_cast
      linear_combination h3
    exact this
  have hpf := congrArg GenPauli.toSymp (plaquette_eq_prod_edges m n p)
  rw [GenPauli.toSymp_mul, Pauli.toSymp_noncommProd, Pauli.toSymp_noncommProd, hp1, hp2] at hpf
  exact hpf.symm

/-- For an initial state in `isg m n 0`, extracting any Blue (`color = 2`) plaquette during rounds
`0` and `1` is a deterministic check (`DeterministicCheck`). -/
theorem deterministicCheck_plaquetteExtractMask (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (hT : 1 < T) (p : HexFace m n) (hp : hexColor m n p = 2) :
    DeterministicCheck (floquetCircuit m n T) (isg m n 0)
      (plaquetteExtractMask m n T 0 p) := by
  rw [DeterministicCheck, backPropSymp_plaquetteExtractMask m n T 0 hT p hp]
  exact StabCode.toSymp_mem_hat (plaquetteOp_mem_isg m n 0 p)

/-- **Weight-12 Honeycomb Spacetime Detector**: XOR of two consecutive extractions of the same
color-`(t + 2)` plaquette `p` at rounds `(t, t + 1)` and `(t + 3, t + 4)`. -/
noncomputable def spacetimeDetectorMask (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : ℕ) (p : HexFace m n) :
    Fin (floquetCircuit m n T).numMeas → F2 :=
  plaquetteExtractMask m n T t p + plaquetteExtractMask m n T (t + 3) p

/-- **Universal Spacetime Detector Vanishing**: the back-propagated symplectic vector of every
weight-12 honeycomb spacetime detector is identically `0`. -/
theorem backPropSymp_spacetimeDetectorMask_eq_zero (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : ℕ) (ht : t + 4 < T) (p : HexFace m n)
    (hp : hexColor m n p = roundColor (t + 2)) :
    (floquetCircuit m n T).backPropSymp (spacetimeDetectorMask m n T t p) = 0 := by
  have hp3 : hexColor m n p = roundColor (t + 3 + 2) := by
    rw [hp]
    change ((t + 2 : ℕ) : ZMod 3) = ((t + 3 + 2 : ℕ) : ZMod 3)
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination -h3
  rw [spacetimeDetectorMask, FlatCircuit.backPropSymp_add,
    backPropSymp_plaquetteExtractMask m n T t (by omega) p hp,
    backPropSymp_plaquetteExtractMask m n T (t + 3) ht p hp3, F2.vec_add_self]

/-- Every honeycomb spacetime detector is deterministic (`DeterministicCheck`) for **every**
initial stabilizer code `S` (including the trivial stabilizer `⊥`). -/
theorem deterministicCheck_spacetimeDetectorMask (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (t : ℕ) (ht : t + 4 < T) (p : HexFace m n)
    (hp : hexColor m n p = roundColor (t + 2)) (S : StabCode (HexVert m n)) :
    DeterministicCheck (floquetCircuit m n T) S (spacetimeDetectorMask m n T t p) :=
  deterministicCheck_of_backPropSymp_eq_zero
    (backPropSymp_spacetimeDetectorMask_eq_zero m n T t ht p hp) S

/-- The `DetectorData` packaging all weight-12 spacetime detectors of a `T`-round honeycomb
circuit (`t + 4 < T`, one detector per color-`(t + 2)` plaquette per time step). -/
noncomputable def floquetDetectors (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ) :
    DetectorData (floquetCircuit m n T)
      {d : Fin (T - 4) × HexFace m n // hexColor m n d.2 = roundColor (d.1.val + 2)} Empty where
  det := Matrix.of fun d k =>
    spacetimeDetectorMask m n T d.val.1.val d.val.2 k
  obs := Matrix.of fun o _ => o.elim

/-- All spacetime detectors in `floquetDetectors m n T` are universally deterministic for every
initial stabilizer code `S`. -/
theorem floquetDetectors_isDeterministic (m n : ℕ) [NeZero m] [NeZero n] (T : ℕ)
    (S : StabCode (HexVert m n)) :
    (floquetDetectors m n T).IsDeterministic S := fun d =>
  deterministicCheck_spacetimeDetectorMask m n T d.val.1.val (by have := d.val.1.isLt; omega)
    d.val.2 d.property S

end Dynamics

/-! ### Part 4: Logical String Operators & the Hastings–Haah Period-3 `e ↔ m` Automorphism -/

section LogicalAutomorphism

/-- A color `c : Fin 3` viewed as an element of the ring `ZMod 3` (definitionally the identity). -/
private abbrev toZ3 (c : Fin 3) : ZMod 3 := c

/-- The `2 * m` color-`c` edges lying along the horizontal zig-zag cycle `y = 0`. -/
def horizEdges (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) : Finset (HexFace m n) :=
  Finset.univ.filter fun e : HexFace m n => e.2 = 0 ∧ (matchPartner m n c e).2 = 0

/-- The `2 * n` color-`c` edges lying along the vertical zig-zag cycle `x = 0`. -/
def vertEdges (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) : Finset (HexFace m n) :=
  Finset.univ.filter fun e : HexFace m n => e.1 = 0 ∧ (matchPartner m n c e).1 = 0

/-- The `4 * m` qubit vertices covered by the color-`c` edges along the horizontal cycle `y = 0`. -/
def horizEdgeSupport (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) : Finset (HexVert m n) :=
  (horizEdges m n c).biUnion (edgeVerts m n c)

/-- The `4 * n` qubit vertices covered by the color-`c` edges along the vertical cycle `x = 0`. -/
def vertEdgeSupport (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3) : Finset (HexVert m n) :=
  (vertEdges m n c).biUnion (edgeVerts m n c)

private theorem mem_horizEdges_iff (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3)
    (e : HexFace m n) :
    e ∈ horizEdges m n c ↔ e.2 = 0 ∧ hexMod3 m e.1 ≠ toZ3 c + 1 := by
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have hneg1 : (-1 : ZMod (3 * n)) ≠ 0 := zmod_neg_one_ne_zero hn3
  rcases e with ⟨x, y⟩
  simp only [horizEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨rfl, hmp⟩
    refine ⟨rfl, ?_⟩
    have hcol : toZ3 (hexColor m n (x, 0)) = hexMod3 m x := by
      change hexMod3 m _ - hexMod3 n _ = _
      simp
    change (matchPartnerFun m n c (x, 0)).2 = 0 at hmp
    unfold matchPartnerFun at hmp
    rcases fin3_cases (c - hexColor m n (x, 0)) with hd | hd | hd
    · intro heq
      have h0 : toZ3 c - hexMod3 m x = 0 := hcol ▸ hd
      rw [heq] at h0
      exact (by decide : (-1 : ZMod 3) ≠ 0) (by linear_combination h0)
    · intro heq
      have h1 : toZ3 c - hexMod3 m x = 1 := hcol ▸ hd
      rw [heq] at h1
      exact (by decide : (-1 : ZMod 3) ≠ 1) (by linear_combination h1)
    · simp only [hd, zero_sub] at hmp
      exact absurd hmp hneg1
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    have hcol : toZ3 (hexColor m n (x, 0)) = hexMod3 m x := by
      change hexMod3 m _ - hexMod3 n _ = _
      simp
    change (matchPartnerFun m n c (x, 0)).2 = 0
    unfold matchPartnerFun
    rcases fin3_cases (c - hexColor m n (x, 0)) with hd | hd | hd
    · simp [hd]
    · simp [hd]
    · exfalso
      apply hx
      have h2 : toZ3 c - hexMod3 m x = 2 := hcol ▸ hd
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination -h2 - h3

private theorem mem_horizEdgeSupport_iff (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3)
    (v : HexVert m n) :
    v ∈ horizEdgeSupport m n c ↔
      v.2.1 = 0 ∧ (if v.2.2 then hexMod3 m v.1 ≠ toZ3 c + 2
        else hexMod3 m v.1 ≠ toZ3 c + 1) := by
  have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have h1ne0 : (1 : ZMod (3 * n)) ≠ 0 := zmod_one_ne_zero hn3
  rcases v with ⟨x, y, b⟩
  cases b
  · simp only [horizEdgeSupport, Finset.mem_biUnion, edgeVerts, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false, or_false, and_true,
      ↓reduceIte]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have heq : e = (x, y) := Prod.ext h1.symm h2.symm
      subst heq
      exact (mem_horizEdges_iff m n c (x, y)).1 he
    · intro h
      exact ⟨(x, y), (mem_horizEdges_iff m n c (x, y)).2 h, rfl, rfl⟩
  · simp only [horizEdgeSupport, Finset.mem_biUnion, edgeVerts, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, and_true,
      ↓reduceIte]
    have hiff : (∃ e ∈ horizEdges m n c, x = (matchPartner m n c e).1 ∧
        y = (matchPartner m n c e).2) ↔ (matchPartner m n c).symm (x, y) ∈ horizEdges m n c := by
      constructor
      · rintro ⟨e, he, h1, h2⟩
        have hmp : matchPartner m n c e = (x, y) := Prod.ext h1.symm h2.symm
        rwa [← (Equiv.eq_symm_apply _).2 hmp]
      · intro h
        refine ⟨(matchPartner m n c).symm (x, y), h, ?_⟩
        simp
    rw [hiff]
    simp only [horizEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨hinv, rfl⟩
      refine ⟨rfl, ?_⟩
      have hcol : toZ3 (hexColor m n (x, 0)) = hexMod3 m x := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      change (matchPartnerInv m n c (x, 0)).2 = 0 at hinv
      unfold matchPartnerInv at hinv
      rcases fin3_cases (c - hexColor m n (x, 0)) with hd | hd | hd
      · intro heq
        have h0 : toZ3 c - hexMod3 m x = 0 := hcol ▸ hd
        rw [heq] at h0
        exact (by decide : (-2 : ZMod 3) ≠ 0) (by linear_combination h0)
      · simp only [hd, zero_add] at hinv
        exact absurd hinv h1ne0
      · intro heq
        have h2 : toZ3 c - hexMod3 m x = 2 := hcol ▸ hd
        rw [heq] at h2
        exact (by decide : (-2 : ZMod 3) ≠ 2) (by linear_combination h2)
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, rfl⟩
      have hcol : toZ3 (hexColor m n (x, 0)) = hexMod3 m x := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      change (matchPartnerInv m n c (x, 0)).2 = 0
      unfold matchPartnerInv
      rcases fin3_cases (c - hexColor m n (x, 0)) with hd | hd | hd
      · simp [hd]
      · exfalso
        apply hx
        have h1 : toZ3 c - hexMod3 m x = 1 := hcol ▸ hd
        have h3 : (3 : ZMod 3) = 0 := by decide
        linear_combination -h1 - h3
      · simp [hd]

private theorem mem_vertEdges_iff (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3)
    (e : HexFace m n) :
    e ∈ vertEdges m n c ↔ e.1 = 0 ∧ toZ3 c + hexMod3 n e.2 ≠ 1 := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have hneg1 : (-1 : ZMod (3 * m)) ≠ 0 := zmod_neg_one_ne_zero hm3
  rcases e with ⟨x, y⟩
  simp only [vertEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨rfl, hmp⟩
    refine ⟨rfl, ?_⟩
    have hcol : toZ3 (hexColor m n (0, y)) = -hexMod3 n y := by
      change hexMod3 m _ - hexMod3 n _ = _
      simp
    change (matchPartnerFun m n c (0, y)).1 = 0 at hmp
    unfold matchPartnerFun at hmp
    rcases fin3_cases (c - hexColor m n (0, y)) with hd | hd | hd
    · have h0 : toZ3 c - (-hexMod3 n y) = 0 := hcol ▸ hd
      intro heq
      exact (by decide : (1 : ZMod 3) ≠ 0) (by linear_combination -heq + h0)
    · simp only [hd, zero_sub] at hmp
      exact absurd hmp hneg1
    · have h2 : toZ3 c - (-hexMod3 n y) = 2 := hcol ▸ hd
      intro heq
      exact (by decide : (1 : ZMod 3) ≠ 2) (by linear_combination -heq + h2)
  · rintro ⟨rfl, hy⟩
    refine ⟨rfl, ?_⟩
    have hcol : toZ3 (hexColor m n (0, y)) = -hexMod3 n y := by
      change hexMod3 m _ - hexMod3 n _ = _
      simp
    change (matchPartnerFun m n c (0, y)).1 = 0
    unfold matchPartnerFun
    rcases fin3_cases (c - hexColor m n (0, y)) with hd | hd | hd
    · simp [hd]
    · exfalso
      apply hy
      have h1 : toZ3 c - (-hexMod3 n y) = 1 := hcol ▸ hd
      linear_combination h1
    · simp [hd]

private theorem mem_vertEdgeSupport_iff (m n : ℕ) [NeZero m] [NeZero n] (c : Fin 3)
    (v : HexVert m n) :
    v ∈ vertEdgeSupport m n c ↔
      v.1 = 0 ∧ (if v.2.2 then toZ3 c + hexMod3 n v.2.1 ≠ 2
        else toZ3 c + hexMod3 n v.2.1 ≠ 1) := by
  have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  have h1ne0 : (1 : ZMod (3 * m)) ≠ 0 := zmod_one_ne_zero hm3
  rcases v with ⟨x, y, b⟩
  cases b
  · simp only [vertEdgeSupport, Finset.mem_biUnion, edgeVerts, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false, or_false, and_true,
      ↓reduceIte]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have heq : e = (x, y) := Prod.ext h1.symm h2.symm
      subst heq
      exact (mem_vertEdges_iff m n c (x, y)).1 he
    · intro h
      exact ⟨(x, y), (mem_vertEdges_iff m n c (x, y)).2 h, rfl, rfl⟩
  · simp only [vertEdgeSupport, Finset.mem_biUnion, edgeVerts, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or, and_true,
      ↓reduceIte]
    have hiff : (∃ e ∈ vertEdges m n c, x = (matchPartner m n c e).1 ∧
        y = (matchPartner m n c e).2) ↔ (matchPartner m n c).symm (x, y) ∈ vertEdges m n c := by
      constructor
      · rintro ⟨e, he, h1, h2⟩
        have hmp : matchPartner m n c e = (x, y) := Prod.ext h1.symm h2.symm
        rwa [← (Equiv.eq_symm_apply _).2 hmp]
      · intro h
        refine ⟨(matchPartner m n c).symm (x, y), h, ?_⟩
        simp
    rw [hiff]
    simp only [vertEdges, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨hinv, rfl⟩
      refine ⟨rfl, ?_⟩
      have hcol : toZ3 (hexColor m n (0, y)) = -hexMod3 n y := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      change (matchPartnerInv m n c (0, y)).1 = 0 at hinv
      unfold matchPartnerInv at hinv
      rcases fin3_cases (c - hexColor m n (0, y)) with hd | hd | hd
      · have h0 : toZ3 c - (-hexMod3 n y) = 0 := hcol ▸ hd
        intro heq
        exact (by decide : (2 : ZMod 3) ≠ 0) (by linear_combination -heq + h0)
      · have h1 : toZ3 c - (-hexMod3 n y) = 1 := hcol ▸ hd
        intro heq
        exact (by decide : (2 : ZMod 3) ≠ 1) (by linear_combination -heq + h1)
      · simp only [hd, zero_add] at hinv
        exact absurd hinv h1ne0
    · rintro ⟨rfl, hy⟩
      refine ⟨?_, rfl⟩
      have hcol : toZ3 (hexColor m n (0, y)) = -hexMod3 n y := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      change (matchPartnerInv m n c (0, y)).1 = 0
      unfold matchPartnerInv
      rcases fin3_cases (c - hexColor m n (0, y)) with hd | hd | hd
      · simp [hd]
      · simp [hd]
      · exfalso
        apply hy
        have h2 : toZ3 c - (-hexMod3 n y) = 2 := hcol ▸ hd
        linear_combination h2

/-- Color-sum identity along the horizontal zig-zag cycle: every vertex on `y = 0` belongs to
exactly 2 of the 3 edge-color supports, so their binary indicators sum to `0`. -/
private theorem horizEdgeSupport_colorIndicator_sum (m n : ℕ) [NeZero m] [NeZero n] :
    colorIndicator (horizEdgeSupport m n 0) + colorIndicator (horizEdgeSupport m n 1) =
      colorIndicator (horizEdgeSupport m n 2) := by
  funext ⟨x, y, b⟩
  simp only [Pi.add_apply, colorIndicator, mem_horizEdgeSupport_iff]
  by_cases hy : y = 0
  · subst hy
    cases b <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      generalize hexMod3 m x = z
      revert z; decide
  · simp [hy]

/-- Color-sum identity along the vertical zig-zag cycle: every vertex on `x = 0` belongs to
exactly 2 of the 3 edge-color supports, so their binary indicators sum to `0`. -/
private theorem vertEdgeSupport_colorIndicator_sum (m n : ℕ) [NeZero m] [NeZero n] :
    colorIndicator (vertEdgeSupport m n 0) + colorIndicator (vertEdgeSupport m n 1) =
      colorIndicator (vertEdgeSupport m n 2) := by
  funext ⟨x, y, b⟩
  simp only [Pi.add_apply, colorIndicator, mem_vertEdgeSupport_iff]
  by_cases hx : x = 0
  · subst hx
    cases b <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      generalize hexMod3 n y = z
      revert z; decide
  · simp [hx]

/-- Every hexagonal plaquette intersects `horizEdgeSupport m n c` in an even number of vertices. -/
private theorem horizEdgeSupport_inter_hexFace_even (m n : ℕ) [NeZero m] [NeZero n]
    (c : Fin 3) (p : HexFace m n) :
    2 ∣ (horizEdgeSupport m n c ∩ hexFace m n p).card := by
  by_cases hc : c = hexColor m n p
  · subst hc
    rcases p with ⟨a, b⟩
    have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    have ha : a - 1 ≠ a := zmod_sub_one_ne_self hm3 a
    have hb1 : (1 : ZMod (3 * n)) ≠ 0 := zmod_one_ne_zero hn3
    by_cases hb0 : b = 0
    · subst hb0
      have hcol : toZ3 (hexColor m n (a, 0)) = hexMod3 m a := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      have heq : horizEdgeSupport m n (hexColor m n (a, 0)) ∩ hexFace m n (a, 0) =
          {(a, 0, false), (a - 1, 0, false)} := by
        ext ⟨x, y, t⟩
        simp only [Finset.mem_inter, mem_horizEdgeSupport_iff, hexFace, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        simp only [hcol]
        have hneg1 : (-1 : ZMod (3 * n)) ≠ 0 := zmod_neg_one_ne_zero hn3
        constructor
        · rintro ⟨⟨rfl, hmod⟩, hmem⟩
          rcases hmem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
              ⟨rfl, _, rfl⟩ | ⟨_, h0, _⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact absurd (by simpa using h0.symm) hneg1
          · exact absurd (by simpa using h0.symm) hneg1
          · exfalso
            simp only [↓reduceIte, map_sub, map_one] at hmod
            exact hmod (by
              have h3 : (3 : ZMod 3) = 0 := by decide
              linear_combination -h3)
          · exact absurd (by simpa using h0.symm) hneg1
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · refine ⟨⟨rfl, ?_⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            intro h; exact (by decide : (1 : ZMod 3) ≠ 0) (by linear_combination -h)
          · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one]
            intro h; exact (by decide : (2 : ZMod 3) ≠ 0) (by linear_combination -h)
      rw [heq, Finset.card_pair (by simp [ha.symm])]
    · by_cases hbe1 : b = 1
      · subst hbe1
        have hcol : toZ3 (hexColor m n (a, 1)) = hexMod3 m a - 1 := by
          change hexMod3 m _ - hexMod3 n _ = _
          simp
        have heq : horizEdgeSupport m n (hexColor m n (a, 1)) ∩ hexFace m n (a, 1) =
            {(a - 1, 0, true), (a, 0, true)} := by
          ext ⟨x, y, t⟩
          simp only [Finset.mem_inter, mem_horizEdgeSupport_iff, hexFace, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          simp only [hcol, sub_self]
          constructor
          · rintro ⟨⟨rfl, hmod⟩, hmem⟩
            rcases hmem with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ |
                ⟨_, h0, _⟩ | ⟨rfl, _, rfl⟩
            · exact absurd h0.symm hb1
            · exact absurd h0.symm hb1
            · exfalso
              simp only [Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at hmod
              exact hmod rfl
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact absurd h0.symm hb1
            · exact Or.inr ⟨rfl, rfl, rfl⟩
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
            · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
              simp only [↓reduceIte, map_sub, map_one]
              intro h; exact (by decide : (2 : ZMod 3) ≠ 0) (by linear_combination -h)
            · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
              simp only [↓reduceIte]
              intro h; exact (by decide : (1 : ZMod 3) ≠ 0) (by linear_combination -h)
        rw [heq, Finset.card_pair (by simp [ha])]
      · have hemp : horizEdgeSupport m n (hexColor m n (a, b)) ∩ hexFace m n (a, b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨x, y, t⟩ hv
          simp only [Finset.mem_inter, mem_horizEdgeSupport_iff, hexFace, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at hv
          rcases hv with ⟨⟨rfl, _⟩, hmem⟩
          rcases hmem with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
              ⟨_, h0, _⟩ | ⟨_, h0, _⟩
          · exact hb0 h0.symm
          · exact hb0 h0.symm
          · exact hbe1 (sub_eq_zero.1 h0.symm)
          · exact hbe1 (sub_eq_zero.1 h0.symm)
          · exact hb0 h0.symm
          · exact hbe1 (sub_eq_zero.1 h0.symm)
        rw [hemp, Finset.card_empty]
        exact dvd_zero 2
  · -- `c ≠ hexColor m n p`: every color-`c` edge intersects `hexFace m n p` in `0` or `2` vertices.
    rw [horizEdgeSupport, Finset.biUnion_inter]
    rw [Finset.card_biUnion]
    · exact Finset.dvd_sum fun e _ => edgeVerts_inter_hexFace_even m n p hc e
    · intro e₁ _ e₂ _ hne
      exact (edgeVerts_disjoint m n c hne).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Every hexagonal plaquette intersects `vertEdgeSupport m n c` in an even number of vertices. -/
private theorem vertEdgeSupport_inter_hexFace_even (m n : ℕ) [NeZero m] [NeZero n]
    (c : Fin 3) (p : HexFace m n) :
    2 ∣ (vertEdgeSupport m n c ∩ hexFace m n p).card := by
  by_cases hc : c = hexColor m n p
  · subst hc
    rcases p with ⟨a, b⟩
    have hm3 : 3 ≤ 3 * m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    have hn3 : 3 ≤ 3 * n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    have hb : b - 1 ≠ b := zmod_sub_one_ne_self hn3 b
    have ha1 : (1 : ZMod (3 * m)) ≠ 0 := zmod_one_ne_zero hm3
    by_cases ha0 : a = 0
    · subst ha0
      have hcol : toZ3 (hexColor m n (0, b)) = -hexMod3 n b := by
        change hexMod3 m _ - hexMod3 n _ = _
        simp
      have heq : vertEdgeSupport m n (hexColor m n (0, b)) ∩ hexFace m n (0, b) =
          {(0, b, false), (0, b - 1, false)} := by
        ext ⟨x, y, t⟩
        simp only [Finset.mem_inter, mem_vertEdgeSupport_iff, hexFace, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        simp only [hcol]
        have hneg1 : (-1 : ZMod (3 * m)) ≠ 0 := zmod_neg_one_ne_zero hm3
        constructor
        · rintro ⟨⟨rfl, hmod⟩, hmem⟩
          rcases hmem with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ |
              ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact absurd (by simpa using h0.symm) hneg1
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact absurd (by simpa using h0.symm) hneg1
          · exact absurd (by simpa using h0.symm) hneg1
          · exfalso
            simp only [↓reduceIte, map_sub, map_one] at hmod
            exact hmod (by
              have h3 : (3 : ZMod 3) = 0 := by decide
              linear_combination -h3)
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · refine ⟨⟨rfl, ?_⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
            simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel]
            decide
          · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
            simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one]
            intro h; exact (by decide : (-1 : ZMod 3) ≠ 1) (by linear_combination h)
      rw [heq, Finset.card_pair (by simp [hb.symm])]
    · by_cases hae1 : a = 1
      · subst hae1
        have hcol : toZ3 (hexColor m n (1, b)) = 1 - hexMod3 n b := by
          change hexMod3 m _ - hexMod3 n _ = _
          simp
        have heq : vertEdgeSupport m n (hexColor m n (1, b)) ∩ hexFace m n (1, b) =
            {(0, b - 1, true), (0, b, true)} := by
          ext ⟨x, y, t⟩
          simp only [Finset.mem_inter, mem_vertEdgeSupport_iff, hexFace, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          simp only [hcol, sub_self]
          constructor
          · rintro ⟨⟨rfl, hmod⟩, hmem⟩
            rcases hmem with ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ |
                ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
            · exact absurd h0.symm ha1
            · exfalso
              simp only [Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at hmod
              exact hmod rfl
            · exact absurd h0.symm ha1
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl, rfl⟩
            · exact absurd h0.symm ha1
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
            · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
              simp only [↓reduceIte, map_sub, map_one]
              intro h; exact (by decide : (0 : ZMod 3) ≠ 2) (by linear_combination h)
            · refine ⟨⟨rfl, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
              simp only [↓reduceIte, sub_add_cancel]
              decide
        rw [heq, Finset.card_pair (by simp [hb])]
      · have hemp : vertEdgeSupport m n (hexColor m n (a, b)) ∩ hexFace m n (a, b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨x, y, t⟩ hv
          simp only [Finset.mem_inter, mem_vertEdgeSupport_iff, hexFace, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at hv
          rcases hv with ⟨⟨rfl, _⟩, hmem⟩
          rcases hmem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
              ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · exact ha0 h0.symm
          · exact hae1 (sub_eq_zero.1 h0.symm)
          · exact ha0 h0.symm
          · exact hae1 (sub_eq_zero.1 h0.symm)
          · exact hae1 (sub_eq_zero.1 h0.symm)
          · exact ha0 h0.symm
        rw [hemp, Finset.card_empty]
        exact dvd_zero 2
  · rw [vertEdgeSupport, Finset.biUnion_inter]
    rw [Finset.card_biUnion]
    · exact Finset.dvd_sum fun e _ => edgeVerts_inter_hexFace_even m n p hc e
    · intro e₁ _ e₂ _ hne
      exact (edgeVerts_disjoint m n c hne).mono Finset.inter_subset_left Finset.inter_subset_left

/-- The Pauli type (`0 = X, 1 = Y, 2 = Z`) of the 6-round honeycomb logical string orbit at
step `t : Fin 6`: `(Z, Y, Y, X, X, Z)`. -/
def logOrbitPauli (t : Fin 6) : Fin 3 :=
  match t with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2

/-- The edge color (`0 = R, 1 = G, 2 = B`) supporting the 6-round honeycomb logical string orbit
at step `t : Fin 6`: `(R, R, B, B, G, G)`. -/
def logOrbitColor (t : Fin 6) : Fin 3 :=
  match t with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1

/-- The active measurement round `t mod 3` at Floquet step `t : Fin 6`. -/
def stepRound (t : Fin 6) : Fin 3 :=
  roundColor t.val

/-- The **6-round horizontal logical string orbit** `horizLog m n t` along the horizontal cycle
`y = 0`: `t = 0` is the electric string `e_H` (`Z` on Red edges), `t = 3` is the magnetic string
`m_H` (`X` on Blue edges), and `t ↦ t + 1` tracks the logical operator across one round of edge
measurements. -/
def horizLog (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) : Pauli (HexVert m n) :=
  pauliOn (logOrbitPauli t) (horizEdgeSupport m n (logOrbitColor t))

/-- The **6-round vertical logical string orbit** `vertLog m n t` along the vertical cycle
`x = 0`: `t = 0` is the electric string `e_V` (`Z` on Red edges), `t = 3` is the magnetic string
`m_V` (`X` on Blue edges). -/
def vertLog (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) : Pauli (HexVert m n) :=
  pauliOn (logOrbitPauli t) (vertEdgeSupport m n (logOrbitColor t))

/-- The **horizontal inner (fermion `ψ_H = e_H * m_H`) logical operator** along `y = 0`: commutes
with every weight-2 edge check of all 3 rounds and every plaquette, yet is a nontrivial logical
operator in every `ISG r`. -/
def innerHoriz (m n : ℕ) [NeZero m] [NeZero n] : Pauli (HexVert m n) :=
  Pauli.herm (Symp.mk (colorIndicator (horizEdgeSupport m n 2))
    (colorIndicator (horizEdgeSupport m n 0)))

/-- The **vertical inner (fermion `ψ_V = e_V * m_V`) logical operator** along `x = 0`. -/
def innerVert (m n : ℕ) [NeZero m] [NeZero n] : Pauli (HexVert m n) :=
  Pauli.herm (Symp.mk (colorIndicator (vertEdgeSupport m n 2))
    (colorIndicator (vertEdgeSupport m n 0)))

theorem horizLog_isHermitian (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (horizLog m n t).IsHermitian :=
  pauliOn_isHermitian _ _

theorem vertLog_isHermitian (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (vertLog m n t).IsHermitian :=
  pauliOn_isHermitian _ _

/-- Product of all signed round-`(t mod 3)` edge checks along the horizontal cycle `y = 0`,
multiplied onto `horizLog m n t` during the transition `t → t + 1`. -/
def horizStepUpdate (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) (s : HexFace m n → F2) :
    Pauli (HexVert m n) :=
  (horizEdges m n (stepRound t)).noncommProd
    (fun e => Pauli.signed (s e) (edgeCheck m n (stepRound t) e))
    (Pauli.setPairwise_commute (fun e₁ e₂ =>
      (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
        (Pauli.toSymp_signed _ _).symm).1
        (commute_edgeCheck_same_round m n (stepRound t) e₁ e₂)) _)

/-- Product of all signed round-`(t mod 3)` edge checks along the vertical cycle `x = 0`,
multiplied onto `vertLog m n t` during the transition `t → t + 1`. -/
def vertStepUpdate (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) (s : HexFace m n → F2) :
    Pauli (HexVert m n) :=
  (vertEdges m n (stepRound t)).noncommProd
    (fun e => Pauli.signed (s e) (edgeCheck m n (stepRound t) e))
    (Pauli.setPairwise_commute (fun e₁ e₂ =>
      (GenPauli.commute_congr (Pauli.toSymp_signed _ _).symm
        (Pauli.toSymp_signed _ _).symm).1
        (commute_edgeCheck_same_round m n (stepRound t) e₁ e₂)) _)

theorem horizStepUpdate_mem_isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    horizStepUpdate m n t s ∈ isgWithOutcome m n (stepRound t) s hs :=
  noncommProd_mem_subgroup _ _ _ _ fun e _ =>
    signed_edgeCheck_mem_isgWithOutcome m n (stepRound t) s hs e

theorem vertStepUpdate_mem_isgWithOutcome (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) (hs : ∑ e : HexFace m n, s e = ((m * n : ℕ) : F2)) :
    vertStepUpdate m n t s ∈ isgWithOutcome m n (stepRound t) s hs :=
  noncommProd_mem_subgroup _ _ _ _ fun e _ =>
    signed_edgeCheck_mem_isgWithOutcome m n (stepRound t) s hs e

theorem toSymp_horizStepUpdate (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) :
    (horizStepUpdate m n t s).toSymp =
      sympOn (stepRound t) (horizEdgeSupport m n (stepRound t)) := by
  rw [horizStepUpdate, noncommProd_signed _ s _ (commute_edgeCheck_same_round m n _),
    Pauli.toSymp_signed, ← toSymp_pauliOn, horizEdgeSupport,
    pauliOn_biUnion_of_pairwiseDisjoint _ _ _ (edgeVerts_pairwiseDisjoint m n _ _)]
  rfl

theorem toSymp_vertStepUpdate (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) :
    (vertStepUpdate m n t s).toSymp =
      sympOn (stepRound t) (vertEdgeSupport m n (stepRound t)) := by
  rw [vertStepUpdate, noncommProd_signed _ s _ (commute_edgeCheck_same_round m n _),
    Pauli.toSymp_signed, ← toSymp_pauliOn, vertEdgeSupport,
    pauliOn_biUnion_of_pairwiseDisjoint _ _ _ (edgeVerts_pairwiseDisjoint m n _ _)]
  rfl

/-- **One-round horizontal logical transport**: multiplying `horizLog m n t` by the
round-`(t mod 3)` stabilizer `horizStepUpdate m n t s` yields `horizLog m n (t + 1)` up to a
phase. -/
theorem horizLog_step_transition (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) :
    (horizLog m n t * horizStepUpdate m n t s).toSymp = (horizLog m n (t + 1)).toSymp := by
  have hsum := horizEdgeSupport_colorIndicator_sum m n
  have h01 : colorIndicator (horizEdgeSupport m n 0) + colorIndicator (horizEdgeSupport m n 1) =
      colorIndicator (horizEdgeSupport m n 2) := hsum
  have h20 : colorIndicator (horizEdgeSupport m n 2) + colorIndicator (horizEdgeSupport m n 0) =
      colorIndicator (horizEdgeSupport m n 1) := by
    rw [← h01, add_comm (colorIndicator (horizEdgeSupport m n 0)), add_assoc, F2.vec_add_self,
      add_zero]
  have h12 : colorIndicator (horizEdgeSupport m n 1) + colorIndicator (horizEdgeSupport m n 2) =
      colorIndicator (horizEdgeSupport m n 0) := by
    rw [← h01, add_comm (colorIndicator (horizEdgeSupport m n 0)), ← add_assoc, F2.vec_add_self,
      zero_add]
  rw [GenPauli.toSymp_mul, horizLog, horizLog, toSymp_pauliOn, toSymp_pauliOn,
    toSymp_horizStepUpdate]
  fin_cases t
  · change sympOn 2 (horizEdgeSupport m n 0) + sympOn 0 (horizEdgeSupport m n 0) =
      sympOn 1 (horizEdgeSupport m n 0)
    exact sympOn_add_sympOn_succ 1 _
  · change sympOn 1 (horizEdgeSupport m n 0) + sympOn 1 (horizEdgeSupport m n 1) =
      sympOn 1 (horizEdgeSupport m n 2)
    exact sympOn_add_colorIndicator 1 h01
  · change sympOn 1 (horizEdgeSupport m n 2) + sympOn 2 (horizEdgeSupport m n 2) =
      sympOn 0 (horizEdgeSupport m n 2)
    exact sympOn_add_sympOn_succ 0 _
  · change sympOn 0 (horizEdgeSupport m n 2) + sympOn 0 (horizEdgeSupport m n 0) =
      sympOn 0 (horizEdgeSupport m n 1)
    exact sympOn_add_colorIndicator 0 h20
  · change sympOn 0 (horizEdgeSupport m n 1) + sympOn 1 (horizEdgeSupport m n 1) =
      sympOn 2 (horizEdgeSupport m n 1)
    exact sympOn_add_sympOn_succ 2 _
  · change sympOn 2 (horizEdgeSupport m n 1) + sympOn 2 (horizEdgeSupport m n 2) =
      sympOn 2 (horizEdgeSupport m n 0)
    exact sympOn_add_colorIndicator 2 h12

/-- **One-round vertical logical transport**: multiplying `vertLog m n t` by the round-`(t mod 3)`
stabilizer `vertStepUpdate m n t s` yields `vertLog m n (t + 1)` up to a phase. -/
theorem vertLog_step_transition (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s : HexFace m n → F2) :
    (vertLog m n t * vertStepUpdate m n t s).toSymp = (vertLog m n (t + 1)).toSymp := by
  have hsum := vertEdgeSupport_colorIndicator_sum m n
  have h01 : colorIndicator (vertEdgeSupport m n 0) + colorIndicator (vertEdgeSupport m n 1) =
      colorIndicator (vertEdgeSupport m n 2) := hsum
  have h20 : colorIndicator (vertEdgeSupport m n 2) + colorIndicator (vertEdgeSupport m n 0) =
      colorIndicator (vertEdgeSupport m n 1) := by
    rw [← h01, add_comm (colorIndicator (vertEdgeSupport m n 0)), add_assoc, F2.vec_add_self,
      add_zero]
  have h12 : colorIndicator (vertEdgeSupport m n 1) + colorIndicator (vertEdgeSupport m n 2) =
      colorIndicator (vertEdgeSupport m n 0) := by
    rw [← h01, add_comm (colorIndicator (vertEdgeSupport m n 0)), ← add_assoc, F2.vec_add_self,
      zero_add]
  rw [GenPauli.toSymp_mul, vertLog, vertLog, toSymp_pauliOn, toSymp_pauliOn, toSymp_vertStepUpdate]
  fin_cases t
  · change sympOn 2 (vertEdgeSupport m n 0) + sympOn 0 (vertEdgeSupport m n 0) =
      sympOn 1 (vertEdgeSupport m n 0)
    exact sympOn_add_sympOn_succ 1 _
  · change sympOn 1 (vertEdgeSupport m n 0) + sympOn 1 (vertEdgeSupport m n 1) =
      sympOn 1 (vertEdgeSupport m n 2)
    exact sympOn_add_colorIndicator 1 h01
  · change sympOn 1 (vertEdgeSupport m n 2) + sympOn 2 (vertEdgeSupport m n 2) =
      sympOn 0 (vertEdgeSupport m n 2)
    exact sympOn_add_sympOn_succ 0 _
  · change sympOn 0 (vertEdgeSupport m n 2) + sympOn 0 (vertEdgeSupport m n 0) =
      sympOn 0 (vertEdgeSupport m n 1)
    exact sympOn_add_colorIndicator 0 h20
  · change sympOn 0 (vertEdgeSupport m n 1) + sympOn 1 (vertEdgeSupport m n 1) =
      sympOn 2 (vertEdgeSupport m n 1)
    exact sympOn_add_sympOn_succ 2 _
  · change sympOn 2 (vertEdgeSupport m n 1) + sympOn 2 (vertEdgeSupport m n 2) =
      sympOn 2 (vertEdgeSupport m n 0)
    exact sympOn_add_colorIndicator 2 h12

/-- At every step `t : Fin 6`, `horizLog m n t` commutes with all plaquettes and all active
round-`(stepRound t)` edge checks, hence lies in `(isg m n (stepRound t)).normalizer` (and also
in `(isg m n (stepRound (t - 1))).normalizer`). -/
theorem horizLog_mem_normalizer (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    horizLog m n t ∈ (isg m n (stepRound t)).normalizer := by
  rw [isg, ← (isgWithOutcome_isGeneratedBy m n (stepRound t) _ _).syndrome_eq_zero_iff,
    Pauli.syndrome_eq_zero_iff]
  intro i
  cases i with
  | inl p =>
    change Commute (plaquetteOp m n p) (horizLog m n t)
    rw [Pauli.commute_iff, toSymp_plaquetteOp, horizLog, toSymp_pauliOn, form_sympOn]
    by_cases h : hexColor m n p = logOrbitPauli t
    · simp [h]
    · simp only [h, ↓reduceIte, ZMod.natCast_eq_zero_iff]
      rw [Finset.inter_comm]
      exact horizEdgeSupport_inter_hexFace_even m n (logOrbitColor t) p
  | inr e =>
    change Commute (Pauli.signed _ (edgeCheck m n (stepRound t) e)) (horizLog m n t)
    rw [GenPauli.commute_congr (Pauli.toSymp_signed _ _) rfl, edgeCheck, horizLog,
      commute_pauliOn_iff]
    have hcase : stepRound t = logOrbitPauli t ∨ stepRound t = logOrbitColor t := by
      fin_cases t <;> decide
    rcases hcase with h | h
    · exact Or.inl h
    · right
      rw [h]
      by_cases he : e ∈ horizEdges m n (logOrbitColor t)
      · have hsub : edgeVerts m n (logOrbitColor t) e ⊆ horizEdgeSupport m n (logOrbitColor t) :=
          Finset.subset_biUnion_of_mem _ he
        rw [Finset.inter_eq_left.2 hsub, edgeVerts_card]
      · have hdisj : Disjoint (edgeVerts m n (logOrbitColor t) e)
            (horizEdgeSupport m n (logOrbitColor t)) := by
          rw [horizEdgeSupport, Finset.disjoint_biUnion_right]
          intro e' he'
          exact edgeVerts_disjoint m n _ (fun h' => he (h' ▸ he'))
        rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty]
        exact dvd_zero 2

/-- At every step `t : Fin 6`, `vertLog m n t` lies in `(isg m n (stepRound t)).normalizer`. -/
theorem vertLog_mem_normalizer (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    vertLog m n t ∈ (isg m n (stepRound t)).normalizer := by
  rw [isg, ← (isgWithOutcome_isGeneratedBy m n (stepRound t) _ _).syndrome_eq_zero_iff,
    Pauli.syndrome_eq_zero_iff]
  intro i
  cases i with
  | inl p =>
    change Commute (plaquetteOp m n p) (vertLog m n t)
    rw [Pauli.commute_iff, toSymp_plaquetteOp, vertLog, toSymp_pauliOn, form_sympOn]
    by_cases h : hexColor m n p = logOrbitPauli t
    · simp [h]
    · simp only [h, ↓reduceIte, ZMod.natCast_eq_zero_iff]
      rw [Finset.inter_comm]
      exact vertEdgeSupport_inter_hexFace_even m n (logOrbitColor t) p
  | inr e =>
    change Commute (Pauli.signed _ (edgeCheck m n (stepRound t) e)) (vertLog m n t)
    rw [GenPauli.commute_congr (Pauli.toSymp_signed _ _) rfl, edgeCheck, vertLog,
      commute_pauliOn_iff]
    have hcase : stepRound t = logOrbitPauli t ∨ stepRound t = logOrbitColor t := by
      fin_cases t <;> decide
    rcases hcase with h | h
    · exact Or.inl h
    · right
      rw [h]
      by_cases he : e ∈ vertEdges m n (logOrbitColor t)
      · have hsub : edgeVerts m n (logOrbitColor t) e ⊆ vertEdgeSupport m n (logOrbitColor t) :=
          Finset.subset_biUnion_of_mem _ he
        rw [Finset.inter_eq_left.2 hsub, edgeVerts_card]
      · have hdisj : Disjoint (edgeVerts m n (logOrbitColor t) e)
            (vertEdgeSupport m n (logOrbitColor t)) := by
          rw [vertEdgeSupport, Finset.disjoint_biUnion_right]
          intro e' he'
          exact edgeVerts_disjoint m n _ (fun h' => he (h' ▸ he'))
        rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty]
        exact dvd_zero 2

theorem stepRound_add_three (t : Fin 6) : stepRound (t + 3) = stepRound t := by
  fin_cases t <;> decide

theorem horizLog_shift3_mem_normalizer (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    horizLog m n (t + 3) ∈ (isg m n (stepRound t)).normalizer := by
  rw [← stepRound_add_three t]
  exact horizLog_mem_normalizer m n (t + 3)

theorem vertLog_shift3_mem_normalizer (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    vertLog m n (t + 3) ∈ (isg m n (stepRound t)).normalizer := by
  rw [← stepRound_add_three t]
  exact vertLog_mem_normalizer m n (t + 3)

/-! #### Exact canonical symplectic pairing and inner logical operators -/

private theorem horizEdgeSupport_0_inter_2_even (m n : ℕ) [NeZero m] [NeZero n] :
    2 ∣ (horizEdgeSupport m n 0 ∩ horizEdgeSupport m n 2).card := by
  let S := horizEdgeSupport m n 0 ∩ horizEdgeSupport m n 2
  let SF := S.filter fun v => !v.2.2
  let ST := S.filter fun v => v.2.2
  have hcard : S.card = SF.card + ST.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v.2.2)
    have hneg : S.filter (fun v => ¬ v.2.2) = SF := by
      ext v; simp [SF]
    rw [hneg] at this
    change ST.card + SF.card = S.card at this
    omega
  have hbij : SF.card = ST.card := by
    refine Finset.card_bij (fun v _ => (v.1 + 1, v.2.1, true)) ?_ ?_ ?_
    · intro ⟨x, y, b⟩ hv
      simp only [SF, ST, S, Finset.mem_filter, Finset.mem_inter, mem_horizEdgeSupport_iff,
        Bool.not_eq_true'] at hv ⊢
      rcases hv with ⟨⟨⟨rfl, h0⟩, ⟨_, h2⟩⟩, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h2
      have hx2 : hexMod3 m x = 2 := by
        generalize hexMod3 m x = z at h0 h2; revert z h0 h2; decide
      refine ⟨⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩, trivial⟩ <;>
        simp only [↓reduceIte, map_add, map_one, ne_eq, hx2] <;> decide
    · intro ⟨x₁, y₁, b₁⟩ h₁ ⟨x₂, y₂, b₂⟩ h₂ heq
      simp only [SF, Finset.mem_filter, Bool.not_eq_true'] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      rw [h₁.2, h₂.2]
      exact Prod.ext (add_right_cancel heq.1) (Prod.ext heq.2.1 rfl)
    · intro ⟨x, y, b⟩ hv
      simp only [ST, S, Finset.mem_filter, Finset.mem_inter, mem_horizEdgeSupport_iff] at hv
      rcases hv with ⟨⟨⟨rfl, h0⟩, ⟨_, h2⟩⟩, rfl⟩
      simp only [↓reduceIte] at h0 h2
      have hx0 : hexMod3 m x = 0 := by
        generalize hexMod3 m x = z at h0 h2; revert z h0 h2; decide
      refine ⟨(x - 1, 0, false), ?_, by simp⟩
      simp only [SF, S, Finset.mem_filter, Finset.mem_inter, mem_horizEdgeSupport_iff,
        Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, map_sub, map_one, hx0]
      exact ⟨⟨⟨trivial, by decide⟩, ⟨trivial, by decide⟩⟩, trivial⟩
  rw [hcard, hbij, ← two_mul]
  exact dvd_mul_right 2 _

private theorem vertEdgeSupport_0_inter_2_even (m n : ℕ) [NeZero m] [NeZero n] :
    2 ∣ (vertEdgeSupport m n 0 ∩ vertEdgeSupport m n 2).card := by
  let S := vertEdgeSupport m n 0 ∩ vertEdgeSupport m n 2
  let SF := S.filter fun v => !v.2.2
  let ST := S.filter fun v => v.2.2
  have hcard : S.card = SF.card + ST.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v.2.2)
    have hneg : S.filter (fun v => ¬ v.2.2) = SF := by
      ext v; simp [SF]
    rw [hneg] at this
    change ST.card + SF.card = S.card at this
    omega
  have hbij : SF.card = ST.card := by
    refine Finset.card_bij (fun v _ => (v.1, v.2.1 + 1, true)) ?_ ?_ ?_
    · intro ⟨x, y, b⟩ hv
      simp only [SF, ST, S, Finset.mem_filter, Finset.mem_inter, mem_vertEdgeSupport_iff,
        Bool.not_eq_true'] at hv ⊢
      rcases hv with ⟨⟨⟨rfl, h0⟩, ⟨_, h2⟩⟩, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h2
      have hy0 : hexMod3 n y = 0 := by
        generalize hexMod3 n y = z at h0 h2; revert z h0 h2; decide
      refine ⟨⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩, trivial⟩ <;>
        simp only [↓reduceIte, map_add, map_one, ne_eq, hy0] <;> decide
    · intro ⟨x₁, y₁, b₁⟩ h₁ ⟨x₂, y₂, b₂⟩ h₂ heq
      simp only [SF, Finset.mem_filter, Bool.not_eq_true'] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      rw [h₁.2, h₂.2]
      exact Prod.ext heq.1 (Prod.ext (add_right_cancel heq.2.1) rfl)
    · intro ⟨x, y, b⟩ hv
      simp only [ST, S, Finset.mem_filter, Finset.mem_inter, mem_vertEdgeSupport_iff] at hv
      rcases hv with ⟨⟨⟨rfl, h0⟩, ⟨_, h2⟩⟩, rfl⟩
      simp only [↓reduceIte] at h0 h2
      have hy1 : hexMod3 n y = 1 := by
        generalize hexMod3 n y = z at h0 h2; revert z h0 h2; decide
      refine ⟨(0, y - 1, false), ?_, by simp⟩
      simp only [SF, S, Finset.mem_filter, Finset.mem_inter, mem_vertEdgeSupport_iff,
        Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte, map_sub, map_one, hy1]
      exact ⟨⟨⟨trivial, by decide⟩, ⟨trivial, by decide⟩⟩, trivial⟩
  rw [hcard, hbij, ← two_mul]
  exact dvd_mul_right 2 _

private theorem form_step_invariant (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    {A B A' B' U_A U_B : Pauli (HexVert m n)}
    (hA : A ∈ (isg m n (stepRound t)).normalizer)
    (hB : B ∈ (isg m n (stepRound t)).normalizer)
    (hUA : U_A ∈ isg m n (stepRound t))
    (hUB : U_B ∈ isg m n (stepRound t))
    (hA' : (A * U_A).toSymp = A'.toSymp)
    (hB' : (B * U_B).toSymp = B'.toSymp) :
    Symp.form A'.toSymp B'.toSymp = Symp.form A.toSymp B.toSymp := by
  rw [← hA', ← hB', GenPauli.toSymp_mul, GenPauli.toSymp_mul, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply]
  have h1 : Symp.form A.toSymp U_B.toSymp = 0 :=
    Symp.form_eq_zero_comm.2 (Pauli.commute_iff.1 (hA U_B hUB))
  have h2 : Symp.form U_A.toSymp B.toSymp = 0 := Pauli.commute_iff.1 (hB U_A hUA)
  have h3 : Symp.form U_A.toSymp U_B.toSymp = 0 :=
    Pauli.commute_iff.1 ((isg m n (stepRound t)).commute hUA hUB)
  simp only [h1, h2, h3, add_zero]

private theorem form_horiz_vert_base (m n : ℕ) [NeZero m] [NeZero n] :
    Symp.form (horizLog m n 0).toSymp (vertLog m n 3).toSymp = 1 ∧
    Symp.form (horizLog m n 3).toSymp (vertLog m n 0).toSymp = 1 ∧
    Symp.form (horizLog m n 0).toSymp (horizLog m n 3).toSymp = 0 ∧
    Symp.form (vertLog m n 0).toSymp (vertLog m n 3).toSymp = 0 ∧
    Symp.form (horizLog m n 0).toSymp (vertLog m n 0).toSymp = 0 ∧
    Symp.form (horizLog m n 3).toSymp (vertLog m n 3).toSymp = 0 := by
  have h03 : horizEdgeSupport m n 0 ∩ vertEdgeSupport m n 2 = {(0, 0, false)} := by
    ext ⟨x, y, b⟩
    simp only [Finset.mem_inter, mem_horizEdgeSupport_iff, mem_vertEdgeSupport_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hH⟩, ⟨rfl, hV⟩⟩
      cases b
      · exact ⟨rfl, rfl, rfl⟩
      · exfalso
        simp only [map_zero] at hH hV
        revert hH hV
        decide
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> simp only [map_zero] <;> decide
  have h30 : horizEdgeSupport m n 2 ∩ vertEdgeSupport m n 0 = {(0, 0, true)} := by
    ext ⟨x, y, b⟩
    simp only [Finset.mem_inter, mem_horizEdgeSupport_iff, mem_vertEdgeSupport_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hH⟩, ⟨rfl, hV⟩⟩
      cases b
      · exfalso
        simp only [map_zero] at hH hV
        revert hH hV
        decide
      · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> simp only [map_zero] <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Symp.form (sympOn 2 (horizEdgeSupport m n 0)) (sympOn 0 (vertEdgeSupport m n 2)) = 1
    simp only [form_sympOn, show ¬((2 : Fin 3) = 0) by decide, ↓reduceIte]
    rw [h03,
      Finset.card_singleton, Nat.cast_one]
  · change Symp.form (sympOn 0 (horizEdgeSupport m n 2)) (sympOn 2 (vertEdgeSupport m n 0)) = 1
    simp only [form_sympOn, show ¬((0 : Fin 3) = 2) by decide, ↓reduceIte]
    rw [h30,
      Finset.card_singleton, Nat.cast_one]
  · change Symp.form (sympOn 2 (horizEdgeSupport m n 0)) (sympOn 0 (horizEdgeSupport m n 2)) = 0
    simp only [form_sympOn, show ¬((2 : Fin 3) = 0) by decide, ↓reduceIte]
    rw [ZMod.natCast_eq_zero_iff]
    exact horizEdgeSupport_0_inter_2_even m n
  · change Symp.form (sympOn 2 (vertEdgeSupport m n 0)) (sympOn 0 (vertEdgeSupport m n 2)) = 0
    simp only [form_sympOn, show ¬((2 : Fin 3) = 0) by decide, ↓reduceIte]
    rw [ZMod.natCast_eq_zero_iff]
    exact vertEdgeSupport_0_inter_2_even m n
  · change Symp.form (sympOn 2 (horizEdgeSupport m n 0)) (sympOn 2 (vertEdgeSupport m n 0)) = 0
    simp only [form_sympOn, ↓reduceIte]
  · change Symp.form (sympOn 0 (horizEdgeSupport m n 2)) (sympOn 0 (vertEdgeSupport m n 2)) = 0
    simp only [form_sympOn, ↓reduceIte]

/-- All six pairwise symplectic pairings of the horizontal and vertical logical strings at
Floquet step `k`, transported from step `0` along the measurement schedule. -/
private theorem logical_forms (m n : ℕ) [NeZero m] [NeZero n] (k : Fin 6) :
    Symp.form (horizLog m n k).toSymp (vertLog m n (k + 3)).toSymp = 1 ∧
    Symp.form (horizLog m n (k + 3)).toSymp (vertLog m n k).toSymp = 1 ∧
    Symp.form (horizLog m n k).toSymp (horizLog m n (k + 3)).toSymp = 0 ∧
    Symp.form (vertLog m n k).toSymp (vertLog m n (k + 3)).toSymp = 0 ∧
    Symp.form (horizLog m n k).toSymp (vertLog m n k).toSymp = 0 ∧
    Symp.form (horizLog m n (k + 3)).toSymp (vertLog m n (k + 3)).toSymp = 0 := by
  have hstep : ∀ k : Fin 6,
      (Symp.form (horizLog m n k).toSymp (vertLog m n (k + 3)).toSymp = 1 ∧
       Symp.form (horizLog m n (k + 3)).toSymp (vertLog m n k).toSymp = 1 ∧
       Symp.form (horizLog m n k).toSymp (horizLog m n (k + 3)).toSymp = 0 ∧
       Symp.form (vertLog m n k).toSymp (vertLog m n (k + 3)).toSymp = 0 ∧
       Symp.form (horizLog m n k).toSymp (vertLog m n k).toSymp = 0 ∧
       Symp.form (horizLog m n (k + 3)).toSymp (vertLog m n (k + 3)).toSymp = 0) →
      (Symp.form (horizLog m n (k + 1)).toSymp (vertLog m n (k + 1 + 3)).toSymp = 1 ∧
       Symp.form (horizLog m n (k + 1 + 3)).toSymp (vertLog m n (k + 1)).toSymp = 1 ∧
       Symp.form (horizLog m n (k + 1)).toSymp (horizLog m n (k + 1 + 3)).toSymp = 0 ∧
       Symp.form (vertLog m n (k + 1)).toSymp (vertLog m n (k + 1 + 3)).toSymp = 0 ∧
       Symp.form (horizLog m n (k + 1)).toSymp (vertLog m n (k + 1)).toSymp = 0 ∧
       Symp.form (horizLog m n (k + 1 + 3)).toSymp (vertLog m n (k + 1 + 3)).toSymp = 0) := by
    intro k ⟨h1, h2, h3, h4, h5, h6⟩
    have hshift : k + 1 + 3 = k + 3 + 1 := add_right_comm k 1 3
    rw [hshift]
    have hHk := horizLog_mem_normalizer m n k
    have hHk3 := horizLog_shift3_mem_normalizer m n k
    have hVk := vertLog_mem_normalizer m n k
    have hVk3 := vertLog_shift3_mem_normalizer m n k
    have hUHk : horizStepUpdate m n k (canonicalOutcome m n) ∈ isg m n (stepRound k) :=
      horizStepUpdate_mem_isgWithOutcome m n k _ _
    have hUHk3 : horizStepUpdate m n (k + 3) (canonicalOutcome m n) ∈ isg m n (stepRound k) := by
      rw [← stepRound_add_three k]
      exact horizStepUpdate_mem_isgWithOutcome m n (k + 3) _ _
    have hUVk : vertStepUpdate m n k (canonicalOutcome m n) ∈ isg m n (stepRound k) :=
      vertStepUpdate_mem_isgWithOutcome m n k _ _
    have hUVk3 : vertStepUpdate m n (k + 3) (canonicalOutcome m n) ∈ isg m n (stepRound k) := by
      rw [← stepRound_add_three k]
      exact vertStepUpdate_mem_isgWithOutcome m n (k + 3) _ _
    have tH := horizLog_step_transition m n k (canonicalOutcome m n)
    have tH3 := horizLog_step_transition m n (k + 3) (canonicalOutcome m n)
    have tV := vertLog_step_transition m n k (canonicalOutcome m n)
    have tV3 := vertLog_step_transition m n (k + 3) (canonicalOutcome m n)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (form_step_invariant m n k hHk hVk3 hUHk hUVk3 tH tV3).trans h1
    · exact (form_step_invariant m n k hHk3 hVk hUHk3 hUVk tH3 tV).trans h2
    · exact (form_step_invariant m n k hHk hHk3 hUHk hUHk3 tH tH3).trans h3
    · exact (form_step_invariant m n k hVk hVk3 hUVk hUVk3 tV tV3).trans h4
    · exact (form_step_invariant m n k hHk hVk hUHk hUVk tH tV).trans h5
    · exact (form_step_invariant m n k hHk3 hVk3 hUHk3 hUVk3 tH3 tV3).trans h6
  have h0 := form_horiz_vert_base m n
  have h1 := hstep 0 h0
  have h2 := hstep 1 h1
  have h3 := hstep 2 h2
  have h4 := hstep 3 h3
  have h5 := hstep 4 h4
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- **Canonical 2-Qubit Symplectic Relations at Every Round**: at every Floquet step `t : Fin 6`,
the pair of horizontal logical operators `![horizLog t, horizLog (t + 3)]` and vertical logical
operators `![vertLog (t + 3), vertLog t]` form an exact 2-qubit canonical symplectic family in
`(isg m n (stepRound t)).normalizer`. -/
theorem logical_isSymplecticFamily (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (Symp.form (ι := HexVert m n) (K := F2)).IsSymplecticFamily
      (fun j : Fin 2 => (![horizLog m n t, horizLog m n (t + 3)] j).toSymp)
      (fun j : Fin 2 => (![vertLog m n (t + 3), vertLog m n t] j).toSymp) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := logical_forms m n t
  refine
    { apply_x_x := fun i j => ?_
      apply_z_z := fun i j => ?_
      apply_z_x_self := fun i => ?_
      apply_z_x_of_ne := fun i j hij => ?_ }
  · fin_cases i <;> fin_cases j
    · simp
    · exact h3
    · rw [Symp.form_comm]; exact h3
    · simp
  · fin_cases i <;> fin_cases j
    · simp
    · rw [Symp.form_comm]; exact h4
    · exact h4
    · simp
  · fin_cases i
    · rw [Symp.form_comm]; exact h1
    · rw [Symp.form_comm]; exact h2
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Symp.form_comm]; exact h6
    · rw [Symp.form_comm]; exact h5
    · exact absurd rfl hij

/-- At every Floquet step `t : Fin 6`, the electric and magnetic horizontal strings differ by
the invariant inner (fermion) logical operator `innerHoriz m n`. -/
theorem toSymp_horizLog_add_shift3 (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (horizLog m n t).toSymp + (horizLog m n (t + 3)).toSymp = (innerHoriz m n).toSymp := by
  have hsum := horizEdgeSupport_colorIndicator_sum m n
  have h12 : colorIndicator (horizEdgeSupport m n 1) + colorIndicator (horizEdgeSupport m n 2) =
      colorIndicator (horizEdgeSupport m n 0) := by
    rw [← hsum, add_comm (colorIndicator (horizEdgeSupport m n 0)), ← add_assoc, F2.vec_add_self,
      zero_add]
  rw [innerHoriz, Pauli.toSymp_herm, horizLog, horizLog, toSymp_pauliOn, toSymp_pauliOn]
  fin_cases t <;> apply Symp.ext_xz <;>
    simp [logOrbitPauli, logOrbitColor, sympOn, hsum, h12, add_comm]

/-- At every Floquet step `t : Fin 6`, the electric and magnetic vertical strings differ by
the invariant inner (fermion) logical operator `innerVert m n`. -/
theorem toSymp_vertLog_add_shift3 (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (vertLog m n t).toSymp + (vertLog m n (t + 3)).toSymp = (innerVert m n).toSymp := by
  have hsum := vertEdgeSupport_colorIndicator_sum m n
  have h12 : colorIndicator (vertEdgeSupport m n 1) + colorIndicator (vertEdgeSupport m n 2) =
      colorIndicator (vertEdgeSupport m n 0) := by
    rw [← hsum, add_comm (colorIndicator (vertEdgeSupport m n 0)), ← add_assoc, F2.vec_add_self,
      zero_add]
  rw [innerVert, Pauli.toSymp_herm, vertLog, vertLog, toSymp_pauliOn, toSymp_pauliOn]
  fin_cases t <;> apply Symp.ext_xz <;>
    simp [logOrbitPauli, logOrbitColor, sympOn, hsum, h12, add_comm]

/-- The inner logical operator `innerHoriz m n` lies in the honeycomb gauge group up to phase
(as the product of all `6 * m` weight-2 edge checks along `y = 0`), yet commutes with the entire
gauge group and is a **nontrivial** logical operator in every `ISG r` (exhibiting Hastings–Haah's
dynamically generated logical qubits from a static `k = 0` gauge group). -/
theorem innerHoriz_toSymp_mem_gaugeGroup (m n : ℕ) [NeZero m] [NeZero n] :
    ∃ Q ∈ gaugeGroup m n, Q.toSymp = (innerHoriz m n).toSymp := by
  let Q0 := pauliOn 0 (horizEdgeSupport m n 0)
  let Q1 := pauliOn 1 (horizEdgeSupport m n 1)
  let Q2 := pauliOn 2 (horizEdgeSupport m n 2)
  have hmem : ∀ c : Fin 3, pauliOn c (horizEdgeSupport m n c) ∈ gaugeGroup m n := fun c => by
    rw [horizEdgeSupport, pauliOn_biUnion_of_pairwiseDisjoint c _ _
      (edgeVerts_pairwiseDisjoint m n c _)]
    exact noncommProd_mem_subgroup _ _ _ _ fun e _ => edgeCheck_mem_gaugeGroup m n c e
  refine ⟨Q0 * Q1 * Q2, (gaugeGroup m n).mul_mem ((gaugeGroup m n).mul_mem (hmem 0) (hmem 1))
    (hmem 2), ?_⟩
  have hsum := horizEdgeSupport_colorIndicator_sum m n
  have h12 : colorIndicator (horizEdgeSupport m n 1) + colorIndicator (horizEdgeSupport m n 2) =
      colorIndicator (horizEdgeSupport m n 0) := by
    rw [← hsum, add_comm (colorIndicator (horizEdgeSupport m n 0)), ← add_assoc, F2.vec_add_self,
      zero_add]
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, toSymp_pauliOn, toSymp_pauliOn, toSymp_pauliOn,
    innerHoriz, Pauli.toSymp_herm]
  apply Symp.ext_xz
  · simp [sympOn, hsum]
  · simp [sympOn, h12]

/-- `innerHoriz m n` commutes with every operator in the honeycomb gauge group. -/
theorem innerHoriz_commute_gaugeGroup (m n : ℕ) [NeZero m] [NeZero n]
    {Q : Pauli (HexVert m n)} (hQ : Q ∈ gaugeGroup m n) :
    Commute (innerHoriz m n) Q := by
  induction hQ using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨r, e, rfl⟩ := h
    obtain ⟨t, ht⟩ : ∃ t : Fin 6, stepRound t = r := by
      rcases fin3_cases r with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have h1 : Commute (horizLog m n t) (edgeCheck m n r e) := by
      have hm := horizLog_mem_normalizer m n t
      rw [ht] at hm
      exact ((GenPauli.commute_congr (Pauli.toSymp_signed _ _) rfl).1
        (hm _ (signed_edgeCheck_mem_isgWithOutcome m n r _ _ e))).symm
    have h2 : Commute (horizLog m n (t + 3)) (edgeCheck m n r e) := by
      have hm := horizLog_shift3_mem_normalizer m n t
      rw [ht] at hm
      exact ((GenPauli.commute_congr (Pauli.toSymp_signed _ _) rfl).1
        (hm _ (signed_edgeCheck_mem_isgWithOutcome m n r _ _ e))).symm
    rw [Pauli.commute_iff, ← toSymp_horizLog_add_shift3 m n t, map_add, LinearMap.add_apply,
      Pauli.commute_iff.1 h1, Pauli.commute_iff.1 h2, add_zero]
  | one => exact Commute.one_right _
  | mul _ _ _ _ h1 h2 => exact h1.mul_right h2
  | inv _ _ h1 => exact h1.inv_right

/-- `innerHoriz m n` does NOT lie in `(isg m n r).hat`: it is a nontrivial logical operator at
every round `r : Fin 3`. -/
theorem innerHoriz_notMem_isg_hat (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (innerHoriz m n).toSymp ∉ (isg m n (stepRound t)).hat := by
  intro hmem
  have hform : Symp.form (innerHoriz m n).toSymp (vertLog m n t).toSymp = 0 :=
    Symp.mem_dual.1 (StabCode.mem_normalizer_iff_toSymp.1 (vertLog_mem_normalizer m n t)) _ hmem
  obtain ⟨-, h1, -, -, h0, -⟩ := logical_forms m n t
  rw [← toSymp_horizLog_add_shift3 m n t, map_add, LinearMap.add_apply, h0, h1, zero_add] at hform
  exact one_ne_zero hform

/-- `innerVert m n` does NOT lie in `(isg m n r).hat`: it is a nontrivial logical operator at
every round `r : Fin 3`. -/
theorem innerVert_notMem_isg_hat (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6) :
    (innerVert m n).toSymp ∉ (isg m n (stepRound t)).hat := by
  intro hmem
  have hform : Symp.form (innerVert m n).toSymp (horizLog m n t).toSymp = 0 :=
    Symp.mem_dual.1 (StabCode.mem_normalizer_iff_toSymp.1 (horizLog_mem_normalizer m n t)) _ hmem
  obtain ⟨h1', -, -, -, h0', -⟩ := logical_forms m n t
  have h0 : Symp.form (vertLog m n t).toSymp (horizLog m n t).toSymp = 0 := by
    rw [Symp.form_comm]; exact h0'
  have h1 : Symp.form (vertLog m n (t + 3)).toSymp (horizLog m n t).toSymp = 1 := by
    rw [Symp.form_comm]; exact h1'
  rw [← toSymp_vertLog_add_shift3 m n t, map_add, LinearMap.add_apply, h0, h1, zero_add] at hform
  exact one_ne_zero hform

/-- **Hastings–Haah Period-3 `e ↔ m` Automorphism Theorem**: tracking a logical string operator
across 3 consecutive measurement rounds (`t → t + 1 → t + 2 → t + 3`), multiplying at each step
`k` by the active round-`(stepRound k)` stabilizer `horizStepUpdate` / `vertStepUpdate` so that
the representative commutes with the next round's checks:
1. Maps `horizLog m n t` (`e_H`) to `horizLog m n (t + 3)` (`m_H`) and `vertLog m n t` (`e_V`)
   to `vertLog m n (t + 3)` (`m_V`),
2. Maps `horizLog m n (t + 3)` (`m_H`) back to `horizLog m n t` (`e_H`) and `vertLog m n (t + 3)`
   (`m_V`) back to `vertLog m n t` (`e_V`),
3. Acts **nontrivially** on the logical quotient `N(ISG r) / ⟨i⟩ ISG r`, because `e_H` and `m_H`
   (resp. `e_V` and `m_V`) lie in strictly distinct logical cosets differing by the nontrivial
   inner logical operator `innerHoriz` (resp. `innerVert`). -/
theorem honeycomb_period3_automorphism (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s₀ s₁ s₂ : HexFace m n → F2) :
    (horizLog m n t *
      horizStepUpdate m n t s₀ *
      horizStepUpdate m n (t + 1) s₁ *
      horizStepUpdate m n (t + 2) s₂).toSymp = (horizLog m n (t + 3)).toSymp ∧
    (vertLog m n t *
      vertStepUpdate m n t s₀ *
      vertStepUpdate m n (t + 1) s₁ *
      vertStepUpdate m n (t + 2) s₂).toSymp = (vertLog m n (t + 3)).toSymp ∧
    (horizLog m n t).toSymp + (horizLog m n (t + 3)).toSymp ∉ (isg m n (stepRound t)).hat ∧
    (vertLog m n t).toSymp + (vertLog m n (t + 3)).toSymp ∉ (isg m n (stepRound t)).hat := by
  have hH : (horizLog m n t * horizStepUpdate m n t s₀ *
      horizStepUpdate m n (t + 1) s₁ * horizStepUpdate m n (t + 2) s₂).toSymp =
      (horizLog m n (t + 3)).toSymp := by
    calc (horizLog m n t * horizStepUpdate m n t s₀ *
            horizStepUpdate m n (t + 1) s₁ * horizStepUpdate m n (t + 2) s₂).toSymp
        = (horizLog m n t * horizStepUpdate m n t s₀).toSymp +
            (horizStepUpdate m n (t + 1) s₁).toSymp +
            (horizStepUpdate m n (t + 2) s₂).toSymp := by
          simp [GenPauli.toSymp_mul]
      _ = (horizLog m n (t + 1) * horizStepUpdate m n (t + 1) s₁).toSymp +
            (horizStepUpdate m n (t + 2) s₂).toSymp := by
          rw [horizLog_step_transition m n t s₀, GenPauli.toSymp_mul]
      _ = (horizLog m n (t + 1 + 1) * horizStepUpdate m n (t + 2) s₂).toSymp := by
          rw [horizLog_step_transition m n (t + 1) s₁, GenPauli.toSymp_mul]
      _ = (horizLog m n (t + 3)).toSymp := by
          rw [show t + 1 + 1 = t + 2 by rw [add_assoc]; rfl,
            horizLog_step_transition m n (t + 2) s₂,
            show t + 2 + 1 = t + 3 by rw [add_assoc]; rfl]
  have hV : (vertLog m n t * vertStepUpdate m n t s₀ *
      vertStepUpdate m n (t + 1) s₁ * vertStepUpdate m n (t + 2) s₂).toSymp =
      (vertLog m n (t + 3)).toSymp := by
    calc (vertLog m n t * vertStepUpdate m n t s₀ *
            vertStepUpdate m n (t + 1) s₁ * vertStepUpdate m n (t + 2) s₂).toSymp
        = (vertLog m n t * vertStepUpdate m n t s₀).toSymp +
            (vertStepUpdate m n (t + 1) s₁).toSymp +
            (vertStepUpdate m n (t + 2) s₂).toSymp := by
          simp [GenPauli.toSymp_mul]
      _ = (vertLog m n (t + 1) * vertStepUpdate m n (t + 1) s₁).toSymp +
            (vertStepUpdate m n (t + 2) s₂).toSymp := by
          rw [vertLog_step_transition m n t s₀, GenPauli.toSymp_mul]
      _ = (vertLog m n (t + 1 + 1) * vertStepUpdate m n (t + 2) s₂).toSymp := by
          rw [vertLog_step_transition m n (t + 1) s₁, GenPauli.toSymp_mul]
      _ = (vertLog m n (t + 3)).toSymp := by
          rw [show t + 1 + 1 = t + 2 by rw [add_assoc]; rfl, vertLog_step_transition m n (t + 2) s₂,
            show t + 2 + 1 = t + 3 by rw [add_assoc]; rfl]
  refine ⟨hH, hV, ?_, ?_⟩
  · rw [toSymp_horizLog_add_shift3]; exact innerHoriz_notMem_isg_hat m n t
  · rw [toSymp_vertLog_add_shift3]; exact innerVert_notMem_isg_hat m n t

/-- **Period-6 Logical Identity**: applying two consecutive 3-round periods (6 rounds total) maps
every logical string operator `horizLog m n t` and `vertLog m n t` back to itself (up to a
deterministic measurement-outcome phase). -/
theorem honeycomb_period6_identity (m n : ℕ) [NeZero m] [NeZero n] (t : Fin 6)
    (s₀ s₁ s₂ s₃ s₄ s₅ : HexFace m n → F2) :
    (horizLog m n t *
      horizStepUpdate m n t s₀ * horizStepUpdate m n (t + 1) s₁ * horizStepUpdate m n (t + 2) s₂ *
      horizStepUpdate m n (t + 3) s₃ * horizStepUpdate m n (t + 4) s₄ *
      horizStepUpdate m n (t + 5) s₅).toSymp = (horizLog m n t).toSymp ∧
    (vertLog m n t *
      vertStepUpdate m n t s₀ * vertStepUpdate m n (t + 1) s₁ * vertStepUpdate m n (t + 2) s₂ *
      vertStepUpdate m n (t + 3) s₃ * vertStepUpdate m n (t + 4) s₄ *
      vertStepUpdate m n (t + 5) s₅).toSymp = (vertLog m n t).toSymp := by
  obtain ⟨hH1, hV1, _, _⟩ := honeycomb_period3_automorphism m n t s₀ s₁ s₂
  obtain ⟨hH2, hV2, _, _⟩ := honeycomb_period3_automorphism m n (t + 3) s₃ s₄ s₅
  have h6 : t + 3 + 3 = t := by fin_cases t <;> decide
  have h4 : t + 3 + 1 = t + 4 := by rw [add_assoc]; rfl
  have h5 : t + 3 + 2 = t + 5 := by rw [add_assoc]; rfl
  rw [h4, h5, h6] at hH2 hV2
  constructor
  · calc (horizLog m n t * horizStepUpdate m n t s₀ * horizStepUpdate m n (t + 1) s₁ *
            horizStepUpdate m n (t + 2) s₂ * horizStepUpdate m n (t + 3) s₃ *
            horizStepUpdate m n (t + 4) s₄ * horizStepUpdate m n (t + 5) s₅).toSymp
        = (horizLog m n t * horizStepUpdate m n t s₀ * horizStepUpdate m n (t + 1) s₁ *
            horizStepUpdate m n (t + 2) s₂).toSymp +
            (horizStepUpdate m n (t + 3) s₃).toSymp +
            (horizStepUpdate m n (t + 4) s₄).toSymp +
            (horizStepUpdate m n (t + 5) s₅).toSymp := by
          simp [GenPauli.toSymp_mul]
      _ = (horizLog m n (t + 3) * horizStepUpdate m n (t + 3) s₃ *
            horizStepUpdate m n (t + 4) s₄ * horizStepUpdate m n (t + 5) s₅).toSymp := by
          rw [hH1]; simp [GenPauli.toSymp_mul]
      _ = (horizLog m n t).toSymp := hH2
  · calc (vertLog m n t * vertStepUpdate m n t s₀ * vertStepUpdate m n (t + 1) s₁ *
            vertStepUpdate m n (t + 2) s₂ * vertStepUpdate m n (t + 3) s₃ *
            vertStepUpdate m n (t + 4) s₄ * vertStepUpdate m n (t + 5) s₅).toSymp
        = (vertLog m n t * vertStepUpdate m n t s₀ * vertStepUpdate m n (t + 1) s₁ *
            vertStepUpdate m n (t + 2) s₂).toSymp +
            (vertStepUpdate m n (t + 3) s₃).toSymp +
            (vertStepUpdate m n (t + 4) s₄).toSymp +
            (vertStepUpdate m n (t + 5) s₅).toSymp := by
          simp [GenPauli.toSymp_mul]
      _ = (vertLog m n (t + 3) * vertStepUpdate m n (t + 3) s₃ *
            vertStepUpdate m n (t + 4) s₄ * vertStepUpdate m n (t + 5) s₅).toSymp := by
          rw [hV1]; simp [GenPauli.toSymp_mul]
      _ = (vertLog m n t).toSymp := hV2

end LogicalAutomorphism

end Floquet
