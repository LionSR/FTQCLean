/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.FT.Transversal
import FTQCLean.Stabilizer.Hilbert.GaugeFixing

/-!
# Code switching between CSS codes by gauge fixing

Two CSS codes `A` and `B` on the same qubits are related by gauge fixing when `B` has extra
`X`-type stabilizers `a_i` and `A` has extra `Z`-type stabilizers `b_i`, paired so that `a_i`
and `b_j` anticommute exactly when `i = j`. To switch from `A` to `B` one measures the `X^{a_i}`
and applies `Z^{b_i}` for each outcome `-1`; to switch back one measures the `Z^{b_i}` and
applies `X^{a_i}`. The corrected state does not depend on the outcomes and lies in the code
space of the target code, and the logical operators commuting with every gauge operator are
preserved.

The main instance switches between the `[[15, 1, 3]]` quantum Reed-Muller code, which has a
transversal `T`, and the self-dual code whose stabilizers are the Steane code on the face
`x₃ = 0` of the tetrahedron and a self-dual state on the opposite half, which has a transversal
Hadamard. Together they give a universal fault-tolerant gate set without magic state
distillation.

Source: J. T. Anderson, G. Duclos-Cianci and D. Poulin, *Fault-tolerant conversion between the
Steane and Reed-Muller quantum codes*, Phys. Rev. Lett. 113, 080501 (2014); A. Paetznick and
B. W. Reichardt, *Universal fault-tolerant quantum computation with only transversal gates and
error correction*, Phys. Rev. Lett. 111, 090505 (2013); H. Bombín, *Gauge color codes*, New J.
Phys. 17, 083002 (2015).

## Main definitions

* `CSSCode.fixX φ`, `CSSCode.fixZ φ`: the vectors whose `X`-type (`Z`-type) operator fixes `φ`.
* `CSSCode.gaugeMats v`: the gauge pairs `(X^{a_i}, Z^{b_i})` of a list of vector pairs.
* `CSSCode.GaugeFixable A B v`: the relations between two CSS codes and their gauge vectors.
* `QRM15Switch.faceCode`: the self-dual `15`-qubit code with the Steane code on a face.
* `QRM15Switch.gaugeVecs`: the three gauge pairs between `QRM15` and `faceCode`.

## Main statements

* `CSSCode.GaugeFixable.switch_mem_codeSpace`, `CSSCode.GaugeFixable.switchBack_mem_codeSpace`:
  the switched states lie in the target code spaces.
* `CSSCode.GaugeFixable.branch_mulVec`: the corrected state does not depend on the outcomes.
* `CSSCode.GaugeFixable.switchBack_switch`: switching back gives `2⁻ᵏ ψ`.
* `QRM15Switch.gaugeFixable`: `QRM15` and `faceCode` are related by gauge fixing.
* `QRM15Switch.numLogical_faceCode`, `QRM15Switch.distance_faceCode`: `faceCode` is a
  `[[15, 1, 3]]` code.
* `QRM15Switch.switch_mulVec_mem`, `QRM15Switch.branch_mulVec`,
  `QRM15Switch.switchBack_switch`: the switch to the code with transversal Hadamard, which has
  `map_codeSpace_transversalH`.
* `CSSCode.GaugeFixable.faultyBranch_toMatrix`, `CSSCode.GaugeFixable.add_mem_C_Z_of_syn`:
  with an input error and wrong gauge outcomes the switch leaves the error and gauge errors,
  which the gauge-aware decoder of `B` corrects.
* `CSSCode.GaugeFixable.dual`, `CSSCode.GaugeFixable.faultyBranch_swap_toMatrix`,
  `CSSCode.GaugeFixable.add_mem_C_X_of_syn`: the same for the switch back.
* `QRM15Switch.faultySwitch`, `QRM15Switch.gauge_decodes`, `QRM15Switch.faultySwitchBack`,
  `QRM15Switch.gauge_decodes_back`: the switches between `QRM15` and `faceCode` tolerate one
  error together with any number of wrong gauge outcomes.
* `QRM15Switch.hadamardSwitch_mulVec_mem`, `QRM15Switch.star_hadamardSwitch_dotProduct`,
  `QRM15Switch.hadamardSwitch_logicalX`, `QRM15Switch.hadamardSwitch_logicalZ`: switching to
  `faceCode`, applying the transversal Hadamard and switching back is a logical Hadamard of
  `QRM15`, up to the normalization `2⁻³`. With the transversal `T` of `QRM15`
  (`QRM15.map_codeSpace_transversalT`) this gives a universal gate set.
-/

open Finset Matrix GaugeFixing

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Operators fixing a state -/

/-- The vectors `x` whose `X`-type operator `X^x` fixes `φ`. -/
def fixX (φ : (ι → F2) → ℂ) : Submodule F2 (ι → F2) where
  carrier := {x | Pauli.toMatrix (Pauli.ofX x : Pauli ι) *ᵥ φ = φ}
  add_mem' {x y} hx hy := by
    have hx' : Pauli.toMatrix (Pauli.ofX x : Pauli ι) *ᵥ φ = φ := hx
    have hy' : Pauli.toMatrix (Pauli.ofX y : Pauli ι) *ᵥ φ = φ := hy
    change Pauli.toMatrix (Pauli.ofX (x + y) : Pauli ι) *ᵥ φ = φ
    rw [GenPauli.ofX_add, map_mul, ← mulVec_mulVec, hy', hx']
  zero_mem' := by
    change Pauli.toMatrix (Pauli.ofX 0 : Pauli ι) *ᵥ φ = φ
    simp
  smul_mem' c x hx := by
    have hx' : Pauli.toMatrix (Pauli.ofX x : Pauli ι) *ᵥ φ = φ := hx
    change Pauli.toMatrix (Pauli.ofX (c • x) : Pauli ι) *ᵥ φ = φ
    rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) c with rfl | rfl
    · simp
    · rwa [one_smul]

/-- The vectors `z` whose `Z`-type operator `Z^z` fixes `φ`. -/
def fixZ (φ : (ι → F2) → ℂ) : Submodule F2 (ι → F2) where
  carrier := {z | Pauli.toMatrix (Pauli.ofZ z : Pauli ι) *ᵥ φ = φ}
  add_mem' {x y} hx hy := by
    have hx' : Pauli.toMatrix (Pauli.ofZ x : Pauli ι) *ᵥ φ = φ := hx
    have hy' : Pauli.toMatrix (Pauli.ofZ y : Pauli ι) *ᵥ φ = φ := hy
    change Pauli.toMatrix (Pauli.ofZ (x + y) : Pauli ι) *ᵥ φ = φ
    rw [GenPauli.ofZ_add, map_mul, ← mulVec_mulVec, hy', hx']
  zero_mem' := by
    change Pauli.toMatrix (Pauli.ofZ 0 : Pauli ι) *ᵥ φ = φ
    simp
  smul_mem' c x hx := by
    have hx' : Pauli.toMatrix (Pauli.ofZ x : Pauli ι) *ᵥ φ = φ := hx
    change Pauli.toMatrix (Pauli.ofZ (c • x) : Pauli ι) *ᵥ φ = φ
    rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) c with rfl | rfl
    · simp
    · rwa [one_smul]

theorem mem_fixX {φ : (ι → F2) → ℂ} {x : ι → F2} :
    x ∈ fixX φ ↔ Pauli.toMatrix (Pauli.ofX x : Pauli ι) *ᵥ φ = φ :=
  Iff.rfl

theorem mem_fixZ {φ : (ι → F2) → ℂ} {z : ι → F2} :
    z ∈ fixZ φ ↔ Pauli.toMatrix (Pauli.ofZ z : Pauli ι) *ᵥ φ = φ :=
  Iff.rfl

/-- A state lies in the code space of a CSS code exactly when it is fixed by the `X`-type and
the `Z`-type stabilizers. -/
theorem mem_codeSpace_iff_le {C : CSSCode ι} {φ : (ι → F2) → ℂ} :
    φ ∈ C.toStabCode.codeSpace ↔ C.C_X ≤ fixX φ ∧ C.C_Z ≤ fixZ φ := by
  refine ⟨fun h => ⟨fun x hx => StabCode.mem_codeSpace.1 h _ (ofX_mem_toStabCode hx),
    fun z hz => StabCode.mem_codeSpace.1 h _ (ofZ_mem_toStabCode hz)⟩, fun ⟨hX, hZ⟩ => ?_⟩
  refine StabCode.mem_codeSpace.2 fun P hP => ?_
  obtain ⟨hx, hz, hp⟩ := mem_toStabCode.1 hP
  rw [GenPauli.eq_scalar_mul_ofX_mul_ofZ P, hp, GenPauli.scalar_zero, one_mul, map_mul,
    ← mulVec_mulVec, mem_fixZ.1 (hZ hz), mem_fixX.1 (hX hx)]

/-! ### Gauge operators -/

omit [DecidableEq ι] in
theorem form_ofX_ofZ (a b : ι → F2) :
    Symp.form (Pauli.ofX a : Pauli ι).toSymp (Pauli.ofZ b : Pauli ι).toSymp = a ⬝ᵥ b := by
  rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk, zero_dotProduct, zero_sub,
    CharTwo.neg_eq]

omit [DecidableEq ι] in
theorem form_ofZ_ofX (a b : ι → F2) :
    Symp.form (Pauli.ofZ b : Pauli ι).toSymp (Pauli.ofX a : Pauli ι).toSymp = a ⬝ᵥ b := by
  rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk, zero_dotProduct, sub_zero,
    dotProduct_comm]

theorem commute_toMatrix_ofX_ofX (a a' : ι → F2) :
    Commute (Pauli.toMatrix (Pauli.ofX a : Pauli ι)) (Pauli.toMatrix (Pauli.ofX a')) :=
  Pauli.toMatrix_mul_eq_iff.2 (by
    rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, Symp.form_mk, zero_dotProduct, dotProduct_zero,
      sub_zero])

theorem commute_toMatrix_ofZ_ofZ (b b' : ι → F2) :
    Commute (Pauli.toMatrix (Pauli.ofZ b : Pauli ι)) (Pauli.toMatrix (Pauli.ofZ b')) :=
  Pauli.toMatrix_mul_eq_iff.2 (by
    rw [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.form_mk, zero_dotProduct, dotProduct_zero,
      sub_zero])

theorem commute_toMatrix_ofX_ofZ {a b : ι → F2} (h : a ⬝ᵥ b = 0) :
    Commute (Pauli.toMatrix (Pauli.ofX a : Pauli ι)) (Pauli.toMatrix (Pauli.ofZ b)) :=
  Pauli.toMatrix_mul_eq_iff.2 (by rw [form_ofX_ofZ, h])

theorem commute_toMatrix_ofZ_ofX {a b : ι → F2} (h : a ⬝ᵥ b = 0) :
    Commute (Pauli.toMatrix (Pauli.ofZ b : Pauli ι)) (Pauli.toMatrix (Pauli.ofX a)) :=
  (commute_toMatrix_ofX_ofZ h).symm

omit [DecidableEq ι] in
theorem isHermitian_ofX (a : ι → F2) : (Pauli.ofX a : Pauli ι).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofX_add, F2.vec_add_self, GenPauli.ofX_zero]

omit [DecidableEq ι] in
theorem isHermitian_ofZ (b : ι → F2) : (Pauli.ofZ b : Pauli ι).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofZ_add, F2.vec_add_self, GenPauli.ofZ_zero]

/-- The gauge pairs `(X^{a_i}, Z^{b_i})` of a list of vector pairs `(a_i, b_i)`. -/
noncomputable def gaugeMats (v : List ((ι → F2) × (ι → F2))) :
    List (Matrix (ι → F2) (ι → F2) ℂ × Matrix (ι → F2) (ι → F2) ℂ) :=
  v.map fun p => (Pauli.toMatrix (Pauli.ofX p.1 : Pauli ι), Pauli.toMatrix (Pauli.ofZ p.2))

/-- The symplectic relations of the gauge vectors: `a_i ⬝ b_j = 1` exactly when `i = j`. -/
structure GaugeVecs (v : List ((ι → F2) × (ι → F2))) : Prop where
  anti : ∀ p ∈ v, p.1 ⬝ᵥ p.2 = 1
  pairwise : v.Pairwise fun p q => p.1 ⬝ᵥ q.2 = 0 ∧ q.1 ⬝ᵥ p.2 = 0

theorem GaugeVecs.gaugePairs {v : List ((ι → F2) × (ι → F2))} (hv : GaugeVecs v) :
    GaugePairs (gaugeMats v) where
  herm_fst q hq := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact Pauli.isHermitian_toMatrix_iff.2 (isHermitian_ofX p.1)
  herm_snd q hq := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact Pauli.isHermitian_toMatrix_iff.2 (isHermitian_ofZ p.2)
  sq_fst q hq := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact Pauli.toMatrix_mul_self_of_isHermitian (isHermitian_ofX p.1)
  sq_snd q hq := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact Pauli.toMatrix_mul_self_of_isHermitian (isHermitian_ofZ p.2)
  anti q hq := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact Pauli.toMatrix_mul_eq_neg_iff.2 (by rw [form_ofX_ofZ, hv.anti p hp])
  pairwise := by
    rw [gaugeMats, List.pairwise_map]
    exact hv.pairwise.imp fun ⟨h1, h2⟩ => ⟨commute_toMatrix_ofX_ofX _ _,
      commute_toMatrix_ofZ_ofZ _ _, commute_toMatrix_ofX_ofZ h1, commute_toMatrix_ofZ_ofX h2⟩

/-! ### Commutation signs and corrections -/

/-- Two Pauli matrices commute or anticommute, according to their symplectic form. -/
theorem commSign_toMatrix (P Q : Pauli ι) :
    CommSign (Pauli.toMatrix P) (Pauli.toMatrix Q)
      (decide (Symp.form P.toSymp Q.toSymp = 1)) := by
  rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) (Symp.form P.toSymp Q.toSymp) with hc | hc
  · have hd : decide (Symp.form P.toSymp Q.toSymp = 1) = false := by rw [hc]; decide
    simp only [CommSign, hd, Bool.false_eq_true, ↓reduceIte]
    exact Pauli.toMatrix_mul_eq_iff.2 hc
  · have hd : decide (Symp.form P.toSymp Q.toSymp = 1) = true := by rw [hc]; decide
    simp only [CommSign, hd, ↓reduceIte]
    exact Pauli.toMatrix_mul_eq_neg_iff.2 hc

omit [Fintype ι] [DecidableEq ι] in
theorem forall₂_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) (R : β → γ → Prop)
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

omit [DecidableEq ι] in
/-- The combination `Σ_{c_i} b_i` of the `Z`-gauges selected by `c`. -/
def gaugeSum : List ((ι → F2) × (ι → F2)) → List Bool → (ι → F2)
  | p :: v, b :: c => (if b then p.2 else 0) + gaugeSum v c
  | _, _ => 0

theorem corrOp_gaugeMats : ∀ (v : List ((ι → F2) × (ι → F2))) (c : List Bool),
    corrOp (gaugeMats v) c = Pauli.toMatrix (Pauli.ofZ (gaugeSum v c) : Pauli ι)
  | [], c => by
    cases c <;> simp [corrOp, gaugeMats, gaugeSum]
  | _ :: _, [] => by simp [corrOp, gaugeMats, gaugeSum]
  | p :: v, b :: c => by
    have ih := corrOp_gaugeMats v c
    simp only [gaugeMats, List.map_cons] at ih ⊢
    rw [corrOp, ih, gaugeSum, GenPauli.ofZ_add, map_mul]
    cases b <;> simp [pw]

omit [Fintype ι] [DecidableEq ι] in
theorem gaugeSum_mem : ∀ (v : List ((ι → F2) × (ι → F2))) (c : List Bool),
    gaugeSum v c ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z}
  | [], c => by cases c <;> exact Submodule.zero_mem _
  | _ :: _, [] => Submodule.zero_mem _
  | p :: v, b :: c => by
    refine add_mem ?_ (Submodule.span_mono ?_ (gaugeSum_mem v c))
    · cases b
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨p, List.mem_cons_self .., rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem sgn_eq_one_or : ∀ r τ : List Bool, sgn r τ = 1 ∨ sgn r τ = -1
  | [], τ => by cases τ <;> simp [sgn]
  | _ :: _, [] => by simp [sgn]
  | a :: r, b :: τ => by
    rcases sgn_eq_one_or r τ with h | h <;> cases a <;> cases b <;> simp [sgn, h]

omit [DecidableEq ι] in
theorem GaugeVecs.tail {p : (ι → F2) × (ι → F2)} {v : List ((ι → F2) × (ι → F2))}
    (hv : GaugeVecs (p :: v)) : GaugeVecs v where
  anti q hq := hv.anti q (List.mem_cons_of_mem _ hq)
  pairwise := (List.pairwise_cons.1 hv.pairwise).2

omit [DecidableEq ι] in
theorem GaugeVecs.sum_gen : ∀ {v : List ((ι → F2) × (ι → F2))}, GaugeVecs v → ∀ q ∈ v,
    (v.map fun p => (p.1 ⬝ᵥ q.2) • p.2).sum = q.2
  | [], _, q, hq => absurd hq List.not_mem_nil
  | p :: v, hv, q, hq => by
    have hrel := (List.pairwise_cons.1 hv.pairwise).1
    rw [List.map_cons, List.sum_cons]
    by_cases hqp : q = p
    · subst hqp
      have hz : v.map (fun p' => (p'.1 ⬝ᵥ q.2) • p'.2) = v.map fun _ => 0 :=
        List.map_congr_left fun p' hp' => by rw [(hrel p' hp').2, zero_smul]
      rw [hz, hv.anti q (List.mem_cons_self ..), one_smul]
      simp
    · have hqv : q ∈ v := (List.mem_cons.1 hq).resolve_left hqp
      rw [(hrel q hqv).1, zero_smul, zero_add, hv.tail.sum_gen q hqv]

omit [DecidableEq ι] in
theorem GaugeVecs.sum_eq {v : List ((ι → F2) × (ι → F2))} (hv : GaugeVecs v) {m : ι → F2}
    (hm : m ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z}) :
    (v.map fun p => (p.1 ⬝ᵥ m) • p.2).sum = m := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    exact hv.sum_gen q hq
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [dotProduct_add, add_smul, List.sum_map_add, hx, hy]
  | smul c x _ hx =>
    rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) c with rfl | rfl
    · simp
    · simpa using hx

omit [DecidableEq ι] in
/-- A combination of the `Z`-gauges orthogonal to every `X`-gauge vanishes. -/
theorem GaugeVecs.eq_zero_of_mem_span {v : List ((ι → F2) × (ι → F2))} (hv : GaugeVecs v)
    {m : ι → F2} (hm : m ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z})
    (h0 : ∀ p ∈ v, p.1 ⬝ᵥ m = 0) : m = 0 := by
  rw [← hv.sum_eq hm, List.map_congr_left fun p hp => by rw [h0 p hp, zero_smul]]
  simp

omit [DecidableEq ι] in
theorem GaugeVecs.swap {v : List ((ι → F2) × (ι → F2))} (hv : GaugeVecs v) :
    GaugeVecs (v.map Prod.swap) where
  anti q hq := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [Prod.fst_swap, Prod.snd_swap, dotProduct_comm]
    exact hv.anti p hp
  pairwise := by
    rw [List.pairwise_map]
    refine hv.pairwise.imp fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
    · rw [Prod.fst_swap, Prod.snd_swap, dotProduct_comm]
      exact h2
    · rw [Prod.fst_swap, Prod.snd_swap, dotProduct_comm]
      exact h1

omit [Fintype ι] [DecidableEq ι] in
theorem setOf_swap_snd (v : List ((ι → F2) × (ι → F2))) :
    {z | ∃ q ∈ v.map Prod.swap, q.2 = z} = {x | ∃ p ∈ v, p.1 = x} := by
  ext x
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.swap, ⟨p, hp, rfl⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem setOf_swap_fst (v : List ((ι → F2) × (ι → F2))) :
    {x | ∃ q ∈ v.map Prod.swap, q.1 = x} = {z | ∃ p ∈ v, p.2 = z} := by
  ext x
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.swap, ⟨p, hp, rfl⟩, rfl⟩

theorem corrOp_gaugeMats_swap : ∀ (v : List ((ι → F2) × (ι → F2))) (c : List Bool),
    corrOp ((gaugeMats v).map Prod.swap) c =
      Pauli.toMatrix (Pauli.ofX (gaugeSum (v.map Prod.swap) c) : Pauli ι)
  | [], c => by
    cases c <;> simp [corrOp, gaugeMats, gaugeSum]
  | _ :: _, [] => by simp [corrOp, gaugeMats, gaugeSum]
  | p :: v, b :: c => by
    have ih := corrOp_gaugeMats_swap v c
    simp only [gaugeMats, List.map_cons] at ih ⊢
    rw [corrOp, ih, gaugeSum, GenPauli.ofX_add, map_mul]
    cases b <;> simp [pw]

/-! ### Gauge fixing between two CSS codes -/

/-- The relations making the CSS codes `A` and `B` related by gauge fixing with the gauge vectors
`v = [(a_i, b_i)]`: the `X`-stabilizers of `B` are those of `A` and the `a_i`, the `Z`-stabilizers
of `A` are those of `B` and the `b_i`. -/
structure GaugeFixable (A B : CSSCode ι) (v : List ((ι → F2) × (ι → F2))) : Prop where
  vecs : GaugeVecs v
  fst_mem : ∀ p ∈ v, p.1 ∈ B.C_X
  snd_mem : ∀ p ∈ v, p.2 ∈ A.C_Z
  C_X_le : A.C_X ≤ B.C_X
  C_Z_le : B.C_Z ≤ A.C_Z
  C_X_le_sup : B.C_X ≤ A.C_X ⊔ Submodule.span F2 {x | ∃ p ∈ v, p.1 = x}
  C_Z_le_sup : A.C_Z ≤ B.C_Z ⊔ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z}

namespace GaugeFixable

variable {A B : CSSCode ι} {v : List ((ι → F2) × (ι → F2))}

theorem mem_gaugeMats {q} (hq : q ∈ gaugeMats v) :
    ∃ p ∈ v, q = (Pauli.toMatrix (Pauli.ofX p.1 : Pauli ι), Pauli.toMatrix (Pauli.ofZ p.2)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact ⟨p, hp, rfl⟩

theorem mem_gaugeMats_swap {q} (hq : q ∈ (gaugeMats v).map Prod.swap) :
    ∃ p ∈ v, q = (Pauli.toMatrix (Pauli.ofZ p.2 : Pauli ι), Pauli.toMatrix (Pauli.ofX p.1)) := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨p, hp, rfl⟩ := mem_gaugeMats hq'
  exact ⟨p, hp, rfl⟩

/-- The partners `Z^{b_i}` fix the states of `A`. -/
theorem snd_mulVec (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) : ∀ q ∈ gaugeMats v, q.2 *ᵥ ψ = ψ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_gaugeMats hq
  exact (mem_codeSpace_iff_le.1 hψ).2 (h.snd_mem p hp)

/-- The partners `X^{a_i}` fix the states of `B`. -/
theorem fst_mulVec (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) : ∀ q ∈ (gaugeMats v).map Prod.swap, q.2 *ᵥ φ = φ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_gaugeMats_swap hq
  exact (mem_codeSpace_iff_le.1 hφ).1 (h.fst_mem p hp)

/-- **Switching from `A` to `B`.** Projecting a state of `A` onto the `+1` eigenspaces of the
`X^{a_i}` gives a state of `B`. -/
theorem switch_mem_codeSpace (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) :
    projList (gaugeMats v) *ᵥ ψ ∈ B.toStabCode.codeSpace := by
  have hl := h.vecs.gaugePairs
  obtain ⟨hX, hZ⟩ := mem_codeSpace_iff_le.1 hψ
  refine mem_codeSpace_iff_le.2 ⟨h.C_X_le_sup.trans (sup_le ?_ ?_), ?_⟩
  · intro y hy
    refine mulVec_projList_of_commute (fun q hq => ?_) (hX hy)
    obtain ⟨p, -, rfl⟩ := mem_gaugeMats hq
    exact commute_toMatrix_ofX_ofX _ _
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have hq : (Pauli.toMatrix (Pauli.ofX p.1 : Pauli ι), Pauli.toMatrix (Pauli.ofZ p.2)) ∈
        gaugeMats v := List.mem_map_of_mem hp
    exact mulVec_projList_of_mem hl hq ψ
  · intro z hz
    refine mulVec_projList_of_commute (fun q hq => ?_) (hZ (h.C_Z_le hz))
    obtain ⟨p, hp, rfl⟩ := mem_gaugeMats hq
    exact commute_toMatrix_ofZ_ofX (B.dotProduct_eq_zero (h.fst_mem p hp) hz)

/-- **Switching from `B` to `A`.** Projecting a state of `B` onto the `+1` eigenspaces of the
`Z^{b_i}` gives a state of `A`. -/
theorem switchBack_mem_codeSpace (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) :
    projList ((gaugeMats v).map Prod.swap) *ᵥ φ ∈ A.toStabCode.codeSpace := by
  have hl := h.vecs.gaugePairs.swap
  obtain ⟨hX, hZ⟩ := mem_codeSpace_iff_le.1 hφ
  refine mem_codeSpace_iff_le.2 ⟨fun y hy => ?_, h.C_Z_le_sup.trans (sup_le ?_ ?_)⟩
  · refine mulVec_projList_of_commute (fun q hq => ?_) (hX (h.C_X_le hy))
    obtain ⟨p, hp, rfl⟩ := mem_gaugeMats_swap hq
    exact commute_toMatrix_ofX_ofZ (A.dotProduct_eq_zero hy (h.snd_mem p hp))
  · intro z hz
    refine mulVec_projList_of_commute (fun q hq => ?_) (hZ hz)
    obtain ⟨p, -, rfl⟩ := mem_gaugeMats_swap hq
    exact commute_toMatrix_ofZ_ofZ _ _
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have hq : (Pauli.toMatrix (Pauli.ofZ p.2 : Pauli ι), Pauli.toMatrix (Pauli.ofX p.1)) ∈
        (gaugeMats v).map Prod.swap :=
      List.mem_map_of_mem (f := Prod.swap) (List.mem_map_of_mem (l := v) hp)
    exact mulVec_projList_of_mem hl hq φ

/-- **Outcome independence.** Whatever the outcomes of the measurements of the `X^{a_i}`, the
state corrected by the `Z^{b_i}` is the projected state. -/
theorem branch_mulVec (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) (s : List Bool) (hs : s.length = v.length) :
    branch (gaugeMats v) s *ᵥ ψ = projList (gaugeMats v) *ᵥ ψ :=
  GaugeFixing.branch_mulVec s h.vecs.gaugePairs (by rw [hs, gaugeMats, List.length_map])
    (h.snd_mulVec hψ)

/-- Outcome independence for the switch back to `A`. -/
theorem branch_swap_mulVec (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) (s : List Bool) (hs : s.length = v.length) :
    branch ((gaugeMats v).map Prod.swap) s *ᵥ φ = projList ((gaugeMats v).map Prod.swap) *ᵥ φ :=
  GaugeFixing.branch_mulVec s h.vecs.gaugePairs.swap
    (by rw [hs, gaugeMats, List.length_map, List.length_map]) (h.fst_mulVec hφ)

/-- The switch from `A` to `B` multiplies the squared norm by `2⁻ᵏ`. -/
theorem star_switch_dotProduct (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) :
    star (projList (gaugeMats v) *ᵥ ψ) ⬝ᵥ (projList (gaugeMats v) *ᵥ ψ) =
      (1 / 2 : ℂ) ^ v.length * (star ψ ⬝ᵥ ψ) := by
  rw [star_projList_mulVec_dotProduct h.vecs.gaugePairs (h.snd_mulVec hψ), gaugeMats,
    List.length_map]

/-- The switch from `B` to `A` multiplies the squared norm by `2⁻ᵏ`. -/
theorem star_switchBack_dotProduct (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) :
    star (projList ((gaugeMats v).map Prod.swap) *ᵥ φ) ⬝ᵥ
        (projList ((gaugeMats v).map Prod.swap) *ᵥ φ) =
      (1 / 2 : ℂ) ^ v.length * (star φ ⬝ᵥ φ) := by
  rw [star_projList_mulVec_dotProduct h.vecs.gaugePairs.swap (h.fst_mulVec hφ), gaugeMats,
    List.length_map, List.length_map]

/-- Switching from `A` to `B` and back gives `2⁻ᵏ ψ`. -/
theorem switchBack_switch (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) :
    projList ((gaugeMats v).map Prod.swap) *ᵥ (projList (gaugeMats v) *ᵥ ψ) =
      (1 / 2 : ℂ) ^ v.length • ψ := by
  rw [projList_swap_mulVec_projList h.vecs.gaugePairs (h.snd_mulVec hψ), gaugeMats,
    List.length_map]

/-- Switching from `B` to `A` and back gives `2⁻ᵏ φ`. -/
theorem switch_switchBack (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) :
    projList (gaugeMats v) *ᵥ (projList ((gaugeMats v).map Prod.swap) *ᵥ φ) =
      (1 / 2 : ℂ) ^ v.length • φ := by
  have key := projList_swap_mulVec_projList h.vecs.gaugePairs.swap (h.fst_mulVec hφ)
  rwa [List.map_map, Prod.swap_swap_eq, List.map_id, gaugeMats, List.length_map,
    List.length_map] at key

/-- `X`-type operators commute with the switch from `A` to `B`. -/
theorem switch_ofX_comm (u : ι → F2) (ψ : (ι → F2) → ℂ) :
    projList (gaugeMats v) *ᵥ (Pauli.toMatrix (Pauli.ofX u : Pauli ι) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX u : Pauli ι) *ᵥ (projList (gaugeMats v) *ᵥ ψ) :=
  projList_mulVec_comm (fun q hq => by
    obtain ⟨p, -, rfl⟩ := mem_gaugeMats hq
    exact commute_toMatrix_ofX_ofX _ _) ψ

/-- A `Z`-type operator orthogonal to every `a_i` commutes with the switch from `A` to `B`. -/
theorem switch_ofZ_comm {u : ι → F2} (hu : ∀ p ∈ v, p.1 ⬝ᵥ u = 0) (ψ : (ι → F2) → ℂ) :
    projList (gaugeMats v) *ᵥ (Pauli.toMatrix (Pauli.ofZ u : Pauli ι) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ u : Pauli ι) *ᵥ (projList (gaugeMats v) *ᵥ ψ) :=
  projList_mulVec_comm (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_gaugeMats hq
    exact commute_toMatrix_ofZ_ofX (hu p hp)) ψ

/-- An `X`-type operator orthogonal to every `b_i` commutes with the switch from `B` to `A`. -/
theorem switchBack_ofX_comm {u : ι → F2} (hu : ∀ p ∈ v, u ⬝ᵥ p.2 = 0) (φ : (ι → F2) → ℂ) :
    projList ((gaugeMats v).map Prod.swap) *ᵥ (Pauli.toMatrix (Pauli.ofX u : Pauli ι) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX u : Pauli ι) *ᵥ (projList ((gaugeMats v).map Prod.swap) *ᵥ φ) :=
  projList_mulVec_comm (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_gaugeMats_swap hq
    exact commute_toMatrix_ofX_ofZ (hu p hp)) φ

/-- `Z`-type operators commute with the switch from `B` to `A`. -/
theorem switchBack_ofZ_comm (u : ι → F2) (φ : (ι → F2) → ℂ) :
    projList ((gaugeMats v).map Prod.swap) *ᵥ (Pauli.toMatrix (Pauli.ofZ u : Pauli ι) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofZ u : Pauli ι) *ᵥ (projList ((gaugeMats v).map Prod.swap) *ᵥ φ) :=
  projList_mulVec_comm (fun q hq => by
    obtain ⟨p, -, rfl⟩ := mem_gaugeMats_swap hq
    exact commute_toMatrix_ofZ_ofZ _ _) φ

/-! ### Errors and wrong outcomes -/

omit [DecidableEq ι] in
theorem span_snd_le (h : GaugeFixable A B v) :
    Submodule.span F2 {z | ∃ p ∈ v, p.2 = z} ≤ A.C_Z :=
  Submodule.span_le.2 (by rintro _ ⟨p, hp, rfl⟩; exact h.snd_mem p hp)

/-- **Switching with errors and wrong outcomes.** Let the input `E ψ` carry an arbitrary Pauli
error `E`. Whatever the true outcomes `t` and the reported outcomes `r` of the gauge
measurements, the corrected state is `± E Z^k` times the ideal switched state, for some
combination `k` of the `Z`-gauges `b_i`. -/
theorem faultyBranch_toMatrix (h : GaugeFixable A B v) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ A.toStabCode.codeSpace) (E : Pauli ι) {t r : List Bool}
    (ht : t.length = v.length) (hr : r.length = v.length) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∃ k ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z},
      faultyBranch (gaugeMats v) t r *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
        c • (Pauli.toMatrix (E * Pauli.ofZ k) *ᵥ (projList (gaugeMats v) *ᵥ ψ)) := by
  refine ⟨sgn r (v.map fun p => decide (Symp.form (Pauli.ofZ p.2 : Pauli ι).toSymp E.toSymp = 1)),
    sgn_eq_one_or _ _,
    gaugeSum v (effCorr t r
      (v.map fun p => decide (Symp.form (Pauli.ofX p.1 : Pauli ι).toSymp E.toSymp = 1))),
    gaugeSum_mem _ _, ?_⟩
  rw [faultyBranch_mulVec h.vecs.gaugePairs
      (forall₂_map v _ _ _ fun p _ => commSign_toMatrix (Pauli.ofX p.1) E)
      (forall₂_map v _ _ _ fun p _ => commSign_toMatrix (Pauli.ofZ p.2) E)
      (by rw [ht, gaugeMats, List.length_map]) (by rw [hr, gaugeMats, List.length_map])
      (h.snd_mulVec hψ), corrOp_gaugeMats, map_mul, ← mulVec_mulVec]

omit [DecidableEq ι] in
/-- **The gauge-aware decoder.** If the `Z`-errors `z`, `z'` are distinguished by the
`X`-stabilizers of `A`, then the errors `z + k` and `z' + k'`, with gauge errors `k`, `k'` left
by wrong outcomes, are distinguished by the `X`-stabilizers of `B`: the errors with the same
syndrome differ by a `Z`-stabilizer of `B`. -/
theorem add_mem_C_Z_of_syn (h : GaugeFixable A B v) {z z' k k' : ι → F2}
    (hA : (∀ x ∈ A.C_X, x ⬝ᵥ z = x ⬝ᵥ z') → z + z' ∈ A.C_Z)
    (hk : k ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z})
    (hk' : k' ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z})
    (hsyn : ∀ y ∈ B.C_X, y ⬝ᵥ (z + k) = y ⬝ᵥ (z' + k')) :
    z + k + (z' + k') ∈ B.C_Z := by
  have hkA := h.span_snd_le hk
  have hkA' := h.span_snd_le hk'
  have hzz : z + z' ∈ A.C_Z := hA fun x hx => by
    have hx' := hsyn x (h.C_X_le hx)
    rwa [dotProduct_add, dotProduct_add, A.dotProduct_eq_zero hx hkA,
      A.dotProduct_eq_zero hx hkA', add_zero, add_zero] at hx'
  have hw : z + k + (z' + k') ∈ A.C_Z := by
    rw [show z + k + (z' + k') = (z + z') + (k + k') by abel]
    exact add_mem hzz (add_mem hkA hkA')
  obtain ⟨u, hu, m, hm, hum⟩ := Submodule.mem_sup.1 (h.C_Z_le_sup hw)
  have hm0 : m = 0 := h.vecs.eq_zero_of_mem_span hm fun p hp => by
    have h3 : p.1 ⬝ᵥ (z + k + (z' + k')) = 0 := by
      rw [dotProduct_add, hsyn p.1 (h.fst_mem p hp), CharTwo.add_self_eq_zero]
    rwa [← hum, dotProduct_add, B.dotProduct_eq_zero (h.fst_mem p hp) hu, zero_add] at h3
  rw [← hum, hm0, add_zero]
  exact hu

omit [DecidableEq ι] in
/-- The gauge-aware decoder corrects the `Z`-errors of weight at most `t`, together with any
gauge errors, when the `Z`-distance of `A` is at least `2 t + 1`. -/
theorem add_mem_C_Z_of_syn_of_weight (h : GaugeFixable A B v) {t : ℕ}
    (hd : A.ZDistGE (2 * t + 1)) {z z' k k' : ι → F2} (hz : hammingNorm z ≤ t)
    (hz' : hammingNorm z' ≤ t) (hk : k ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z})
    (hk' : k' ∈ Submodule.span F2 {z | ∃ p ∈ v, p.2 = z})
    (hsyn : ∀ y ∈ B.C_X, y ⬝ᵥ (z + k) = y ⬝ᵥ (z' + k')) :
    z + k + (z' + k') ∈ B.C_Z := by
  refine h.add_mem_C_Z_of_syn (fun hx => hd _ ?_ ?_) hk hk' hsyn
  · refine LinearCode.mem_dual.2 fun x hx' => ?_
    rw [dotProduct_add, hx x hx', CharTwo.add_self_eq_zero]
  · have := hammingNorm_add_le z z'
    omega

omit [DecidableEq ι] in
/-- The relations of gauge fixing are symmetric under exchanging `X` and `Z`: the dual of `B`
and the dual of `A` are related by the swapped gauge vectors. -/
theorem dual (h : GaugeFixable A B v) : GaugeFixable B.dual A.dual (v.map Prod.swap) where
  vecs := h.vecs.swap
  fst_mem q hq := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact h.snd_mem p hp
  snd_mem q hq := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact h.fst_mem p hp
  C_X_le := h.C_Z_le
  C_Z_le := h.C_X_le
  C_X_le_sup := by
    rw [setOf_swap_fst]
    exact h.C_Z_le_sup
  C_Z_le_sup := by
    rw [setOf_swap_snd]
    exact h.C_X_le_sup

/-- **Switching back with errors and wrong outcomes.** For every Pauli error `E` on a state of
`B` and all true and reported outcomes of the `Z`-gauge measurements, the corrected state is
`± E X^k` times the ideal switched state, with `k` a combination of the `X`-gauges `a_i`. -/
theorem faultyBranch_swap_toMatrix (h : GaugeFixable A B v) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ B.toStabCode.codeSpace) (E : Pauli ι) {t r : List Bool}
    (ht : t.length = v.length) (hr : r.length = v.length) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∃ k ∈ Submodule.span F2 {x | ∃ p ∈ v, p.1 = x},
      faultyBranch ((gaugeMats v).map Prod.swap) t r *ᵥ (Pauli.toMatrix E *ᵥ φ) =
        c • (Pauli.toMatrix (E * Pauli.ofX k) *ᵥ
          (projList ((gaugeMats v).map Prod.swap) *ᵥ φ)) := by
  have hσ : List.Forall₂ (fun q b => CommSign q.1 (Pauli.toMatrix E) b)
      ((gaugeMats v).map Prod.swap)
      (v.map fun p => decide (Symp.form (Pauli.ofZ p.2 : Pauli ι).toSymp E.toSymp = 1)) := by
    rw [gaugeMats, List.map_map]
    exact forall₂_map v _ _ _ fun p _ => commSign_toMatrix (Pauli.ofZ p.2) E
  have hτ : List.Forall₂ (fun q b => CommSign q.2 (Pauli.toMatrix E) b)
      ((gaugeMats v).map Prod.swap)
      (v.map fun p => decide (Symp.form (Pauli.ofX p.1 : Pauli ι).toSymp E.toSymp = 1)) := by
    rw [gaugeMats, List.map_map]
    exact forall₂_map v _ _ _ fun p _ => commSign_toMatrix (Pauli.ofX p.1) E
  refine ⟨sgn r (v.map fun p => decide (Symp.form (Pauli.ofX p.1 : Pauli ι).toSymp E.toSymp = 1)),
    sgn_eq_one_or _ _, gaugeSum (v.map Prod.swap) (effCorr t r
      (v.map fun p => decide (Symp.form (Pauli.ofZ p.2 : Pauli ι).toSymp E.toSymp = 1))),
    setOf_swap_snd v ▸ gaugeSum_mem _ _, ?_⟩
  rw [faultyBranch_mulVec h.vecs.gaugePairs.swap hσ hτ
      (by rw [ht, gaugeMats, List.length_map, List.length_map])
      (by rw [hr, gaugeMats, List.length_map, List.length_map])
      (h.fst_mulVec hφ), corrOp_gaugeMats_swap, map_mul, ← mulVec_mulVec]

omit [DecidableEq ι] in
/-- **The gauge-aware decoder of `A`.** After the switch back, `X`-errors distinguished by the
`Z`-stabilizers of `B`, together with gauge errors `k`, `k'`, are distinguished by the
`Z`-stabilizers of `A`. -/
theorem add_mem_C_X_of_syn (h : GaugeFixable A B v) {x x' k k' : ι → F2}
    (hB : (∀ y ∈ B.C_Z, y ⬝ᵥ x = y ⬝ᵥ x') → x + x' ∈ B.C_X)
    (hk : k ∈ Submodule.span F2 {x | ∃ p ∈ v, p.1 = x})
    (hk' : k' ∈ Submodule.span F2 {x | ∃ p ∈ v, p.1 = x})
    (hsyn : ∀ y ∈ A.C_Z, y ⬝ᵥ (x + k) = y ⬝ᵥ (x' + k')) :
    x + k + (x' + k') ∈ A.C_X :=
  h.dual.add_mem_C_Z_of_syn hB ((setOf_swap_snd v).symm ▸ hk) ((setOf_swap_snd v).symm ▸ hk')
    hsyn

end GaugeFixable

end CSSCode

/-! ### Switching between `QRM15` and a code with transversal Hadamard -/

namespace QRM15Switch

/-- The supports of the stabilizer monomials of `faceCode`: `x₀, x₁, x₂, x₃` and
`x₀ x₃, x₁ x₃, x₂ x₃`. -/
def faceSets : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 3}, {1, 3}, {2, 3}}

/-- The span of the punctured monomials of `faceSets`. On the face `x₃ = 0` of the tetrahedron
the monomials `x₀, x₁, x₂` give the Steane code; on the half `x₃ = 1` all seven monomials give a
self-dual `[8, 4, 4]` code. -/
def faceSpan : LinearCode F2 {x : Fin 4 → ZMod 2 // x ≠ 0} :=
  Submodule.span F2 (puncturedMonomial '' (faceSets : Set (Finset (Fin 4))))

theorem faceSets_union : ∀ S ∈ faceSets, ∀ T ∈ faceSets, (S ∪ T).Nonempty ∧ #(S ∪ T) < 4 := by
  decide

theorem faceSpan_le_dual : faceSpan ≤ faceSpan.dual := by
  rw [faceSpan, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  refine LinearCode.mem_dual.2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, hT, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := faceSets_union T hT S hS
    exact dotProduct_puncturedMonomial h1 h2
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- The self-dual `15`-qubit code with the `X`- and `Z`-stabilizers `faceSpan`: the Steane code
on the face `x₃ = 0` together with a self-dual state on the opposite half. It has a transversal
Hadamard. -/
def faceCode : CSSCode {x : Fin 4 → ZMod 2 // x ≠ 0} where
  C_X := faceSpan
  C_Z := faceSpan
  orth := faceSpan_le_dual

theorem isSelfDual_faceCode : faceCode.IsSelfDual := rfl

/-- Transversal Hadamard preserves the code space of `faceCode`. -/
theorem map_codeSpace_transversalH :
    faceCode.toStabCode.codeSpace.map
        (Clifford.transversalH {x : Fin 4 → ZMod 2 // x ≠ 0}).mulVecLin =
      faceCode.toStabCode.codeSpace :=
  isSelfDual_faceCode.map_codeSpace_transversalH

theorem sets_one : ∀ S : Finset (Fin 4), 1 ≤ #S → #S ≤ 1 → S ∈ faceSets := by decide

theorem faceSets_card : ∀ S ∈ faceSets, 1 ≤ #S ∧ #S ≤ 2 := by decide

theorem gaugeFixable_C_X_le : QRM15.C_X ≤ faceCode.C_X := by
  change puncturedReedMullerEven 1 4 ≤ faceSpan
  exact Submodule.span_mono (Set.image_mono fun S hS => Finset.mem_coe.2 (sets_one S hS.1 hS.2))

theorem gaugeFixable_C_Z_le : faceCode.C_Z ≤ QRM15.C_Z := by
  change faceSpan ≤ puncturedReedMullerEven 2 4
  rw [faceSpan, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨h1, h2⟩ := faceSets_card S hS
  exact puncturedMonomial_mem_puncturedReedMullerEven h1 h2

/-! #### `faceCode` is a `[[15, 1, 3]]` code -/

theorem faceSets_card_lt : ∀ S ∈ faceSets, #S < 4 := by decide

/-- The seven monomials of `faceSets` are linearly independent, so `faceSpan` has dimension
`7`. -/
theorem finrank_faceSpan : Module.finrank F2 faceSpan = 7 := by
  have hli : LinearIndependent F2 (fun S : faceSets => puncturedMonomial (m := 4) S.val) :=
    (linearIndependent_puncturedMonomial_lt 4).comp
      (fun S : faceSets => (⟨S.val, faceSets_card_lt S.val S.property⟩ :
        {S : Finset (Fin 4) // #S < 4}))
      (fun S T h => Subtype.ext (congrArg (fun x : {S : Finset (Fin 4) // #S < 4} => x.val) h))
  have hspan :
      faceSpan = Submodule.span F2 (Set.range fun S : faceSets => puncturedMonomial S.val) := by
    rw [faceSpan, Set.image_eq_range]
    rfl
  rw [hspan, finrank_span_eq_card hli]
  rfl

/-- `faceCode` encodes one logical qubit. -/
theorem numLogical_faceCode : faceCode.toStabCode.numLogical = 1 := by
  have h := faceCode.numLogical_toStabCode_add
  change _ + Module.finrank F2 faceSpan + Module.finrank F2 faceSpan = _ at h
  rw [finrank_faceSpan, QRM15.card] at h
  omega

/-- A weight-`3` logical operator of `faceCode`: the Hamming codeword `(1 + x₂) (1 + x₃)` on the
face `x₃ = 0`. -/
def faceLogical : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 :=
  1 + puncturedMonomial {2} + puncturedMonomial {3} + puncturedMonomial {2, 3}

theorem hammingNorm_faceLogical : hammingNorm faceLogical = 3 := by
  decide +kernel

theorem faceSets_dotProduct_faceLogical :
    ∀ S ∈ faceSets, puncturedMonomial S ⬝ᵥ faceLogical = 0 := by
  decide +kernel

theorem faceLogical_mem_dual : faceLogical ∈ faceSpan.dual := by
  refine LinearCode.mem_dual.2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, hT, rfl⟩ := hy
    exact faceSets_dotProduct_faceLogical T hT
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem faceLogical_notMem : faceLogical ∉ faceSpan := by
  intro h
  have h2 := QRM15.two_dvd_hammingNorm_C_Z faceLogical (gaugeFixable_C_Z_le h)
  rw [hammingNorm_faceLogical] at h2
  omega

/-- `faceCode` has `Z`-distance `3`. -/
theorem zDistance_faceCode : faceCode.zDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hle : faceCode.zDistance ≤ (hammingNorm faceLogical : ℕ∞) :=
      iInf_le (fun w : {w : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 //
        w ∈ faceCode.C_X.dual ∧ w ∉ faceCode.C_Z} => (hammingNorm w.val : ℕ∞))
        ⟨faceLogical, faceLogical_mem_dual, faceLogical_notMem⟩
    simpa [hammingNorm_faceLogical] using hle
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, CSSCode.le_zDistance_iff]
    intro z hz hw
    by_cases hz0 : z = 0
    · rw [hz0]
      exact Submodule.zero_mem _
    exfalso
    have hparams : (binaryHammingCode (Fin 4)).HasParams 15 11 3 :=
      binaryHammingCode_hasParams (κ := Fin 4) (by simp) (by decide) (by simp)
    have hzH : z ∈ binaryHammingCode (Fin 4) := by
      rw [← QRM15.dual_C_X_eq_binaryHammingCode]
      exact LinearCode.dual_anti gaugeFixable_C_X_le hz
    have h3 := LinearCode.minDist_le_hammingNorm _ hzH hz0
    rw [hparams.minDist_eq] at h3
    exact absurd (Nat.cast_le.1 h3) (by omega)

/-- `faceCode` has `X`-distance `3`. -/
theorem xDistance_faceCode : faceCode.xDistance = 3 :=
  zDistance_faceCode

/-- `faceCode` has distance `3`: it is a `[[15, 1, 3]]` code. -/
theorem distance_faceCode : faceCode.toStabCode.distance = 3 := by
  rw [CSSCode.distance_toStabCode, xDistance_faceCode, zDistance_faceCode]
  decide

/-- The gauge pairs: the `X`-gauge `x_i x₃` of `faceCode` and the `Z`-gauge `x_j x_k` of `QRM15`,
with `{i, j, k} = {0, 1, 2}`. -/
def gaugeVecs :
    List (({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) × ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2)) :=
  [(puncturedMonomial {0, 3}, puncturedMonomial {1, 2}),
    (puncturedMonomial {1, 3}, puncturedMonomial {0, 2}),
    (puncturedMonomial {2, 3}, puncturedMonomial {0, 1})]

theorem gaugeVecs_rel : CSSCode.GaugeVecs gaugeVecs where
  anti := by decide +kernel
  pairwise := by decide +kernel

theorem faceSets_cases :
    ∀ S ∈ faceSets, #S = 1 ∨ S = {0, 3} ∨ S = {1, 3} ∨ S = {2, 3} := by decide

theorem sets_two : ∀ S : Finset (Fin 4), 1 ≤ #S → #S ≤ 2 →
    S ∈ faceSets ∨ S = {1, 2} ∨ S = {0, 2} ∨ S = {0, 1} := by decide

/-- **`QRM15` and `faceCode` are related by gauge fixing** with the three gauge pairs
`(x_i x₃, x_j x_k)` (Anderson, Duclos-Cianci and Poulin). -/
theorem gaugeFixable : CSSCode.GaugeFixable QRM15 faceCode gaugeVecs where
  vecs := gaugeVecs_rel
  fst_mem p hp := by
    simp only [gaugeVecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨{0, 3}, Finset.mem_coe.2 (by decide), rfl⟩
    · exact Submodule.subset_span ⟨{1, 3}, Finset.mem_coe.2 (by decide), rfl⟩
    · exact Submodule.subset_span ⟨{2, 3}, Finset.mem_coe.2 (by decide), rfl⟩
  snd_mem p hp := by
    simp only [gaugeVecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    change p.2 ∈ puncturedReedMullerEven 2 4
    rcases hp with rfl | rfl | rfl
    · exact puncturedMonomial_mem_puncturedReedMullerEven (S := {1, 2}) (by decide) (by decide)
    · exact puncturedMonomial_mem_puncturedReedMullerEven (S := {0, 2}) (by decide) (by decide)
    · exact puncturedMonomial_mem_puncturedReedMullerEven (S := {0, 1}) (by decide) (by decide)
  C_X_le := gaugeFixable_C_X_le
  C_Z_le := gaugeFixable_C_Z_le
  C_X_le_sup := by
    change faceSpan ≤ puncturedReedMullerEven 1 4 ⊔ _
    rw [faceSpan, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    rcases faceSets_cases S hS with h | rfl | rfl | rfl
    · exact Submodule.mem_sup_left (puncturedMonomial_mem_puncturedReedMullerEven h.ge h.le)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {0, 3}, puncturedMonomial {1, 2}), by simp [gaugeVecs], rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {1, 3}, puncturedMonomial {0, 2}), by simp [gaugeVecs], rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {2, 3}, puncturedMonomial {0, 1}), by simp [gaugeVecs], rfl⟩)
  C_Z_le_sup := by
    change puncturedReedMullerEven 2 4 ≤ faceSpan ⊔ _
    rw [puncturedReedMullerEven, Submodule.span_le]
    rintro _ ⟨S, ⟨h1, h2⟩, rfl⟩
    rcases sets_two S h1 h2 with h | rfl | rfl | rfl
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨S, Finset.mem_coe.2 h, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {0, 3}, puncturedMonomial {1, 2}), by simp [gaugeVecs], rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {1, 3}, puncturedMonomial {0, 2}), by simp [gaugeVecs], rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨(puncturedMonomial {2, 3}, puncturedMonomial {0, 1}), by simp [gaugeVecs], rfl⟩)

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The switch from `QRM15` to `faceCode`: the projector onto the `+1` eigenspaces of the three
`X`-gauges. -/
noncomputable def switch : Matrix (Q15 → F2) (Q15 → F2) ℂ := projList (CSSCode.gaugeMats gaugeVecs)

/-- The switch from `faceCode` to `QRM15`: the projector onto the `+1` eigenspaces of the three
`Z`-gauges. -/
noncomputable def switchBack : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  projList ((CSSCode.gaugeMats gaugeVecs).map Prod.swap)

theorem switch_mulVec_mem {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    switch *ᵥ ψ ∈ faceCode.toStabCode.codeSpace :=
  gaugeFixable.switch_mem_codeSpace hψ

theorem switchBack_mulVec_mem {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ faceCode.toStabCode.codeSpace) :
    switchBack *ᵥ φ ∈ QRM15.toStabCode.codeSpace :=
  gaugeFixable.switchBack_mem_codeSpace hφ

/-- Whatever the outcomes of the three `X`-gauge measurements, the corrected state is
`switch ψ`. -/
theorem branch_mulVec {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace)
    (s : List Bool) (hs : s.length = 3) :
    branch (CSSCode.gaugeMats gaugeVecs) s *ᵥ ψ = switch *ᵥ ψ :=
  gaugeFixable.branch_mulVec hψ s hs

/-- Whatever the outcomes of the three `Z`-gauge measurements, the corrected state is
`switchBack φ`. -/
theorem branch_swap_mulVec {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ faceCode.toStabCode.codeSpace)
    (s : List Bool) (hs : s.length = 3) :
    branch ((CSSCode.gaugeMats gaugeVecs).map Prod.swap) s *ᵥ φ = switchBack *ᵥ φ :=
  gaugeFixable.branch_swap_mulVec hφ s hs

theorem star_switch_dotProduct {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    star (switch *ᵥ ψ) ⬝ᵥ (switch *ᵥ ψ) = (1 / 8 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [switch, gaugeFixable.star_switch_dotProduct hψ]
  norm_num [gaugeVecs]

theorem star_switchBack_dotProduct {φ : (Q15 → F2) → ℂ}
    (hφ : φ ∈ faceCode.toStabCode.codeSpace) :
    star (switchBack *ᵥ φ) ⬝ᵥ (switchBack *ᵥ φ) = (1 / 8 : ℂ) * (star φ ⬝ᵥ φ) := by
  rw [switchBack, gaugeFixable.star_switchBack_dotProduct hφ]
  norm_num [gaugeVecs]

theorem switchBack_switch {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    switchBack *ᵥ (switch *ᵥ ψ) = (1 / 8 : ℂ) • ψ := by
  rw [switch, switchBack, gaugeFixable.switchBack_switch hψ]
  norm_num [gaugeVecs]

theorem switch_switchBack {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ faceCode.toStabCode.codeSpace) :
    switch *ᵥ (switchBack *ᵥ φ) = (1 / 8 : ℂ) • φ := by
  rw [switch, switchBack, gaugeFixable.switch_switchBack hφ]
  norm_num [gaugeVecs]

theorem gauge_fst_dotProduct_one : ∀ p ∈ gaugeVecs, p.1 ⬝ᵥ (1 : Q15 → F2) = 0 := by
  decide +kernel

theorem one_dotProduct_gauge_snd : ∀ p ∈ gaugeVecs, (1 : Q15 → F2) ⬝ᵥ p.2 = 0 := by
  decide +kernel

/-- The switch preserves the logical `X̄ = X^{⊗15}`. -/
theorem switch_logicalX (ψ : (Q15 → F2) → ℂ) :
    switch *ᵥ (Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ (switch *ᵥ ψ) :=
  CSSCode.GaugeFixable.switch_ofX_comm 1 ψ

/-- The switch preserves the logical `Z̄ = Z^{⊗15}`. -/
theorem switch_logicalZ (ψ : (Q15 → F2) → ℂ) :
    switch *ᵥ (Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ (switch *ᵥ ψ) :=
  CSSCode.GaugeFixable.switch_ofZ_comm gauge_fst_dotProduct_one ψ

theorem switchBack_logicalX (φ : (Q15 → F2) → ℂ) :
    switchBack *ᵥ (Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ (switchBack *ᵥ φ) :=
  CSSCode.GaugeFixable.switchBack_ofX_comm one_dotProduct_gauge_snd φ

theorem switchBack_logicalZ (φ : (Q15 → F2) → ℂ) :
    switchBack *ᵥ (Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ (switchBack *ᵥ φ) :=
  CSSCode.GaugeFixable.switchBack_ofZ_comm 1 φ

/-! ### A logical Hadamard for `QRM15` by code switching -/

/-- The logical Hadamard of `QRM15` by code switching: switch to `faceCode`, apply the
transversal Hadamard, and switch back. -/
noncomputable def hadamardSwitch : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  switchBack * Clifford.transversalH Q15 * switch

theorem transversalH_mulVec_mem {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ faceCode.toStabCode.codeSpace) :
    Clifford.transversalH Q15 *ᵥ φ ∈ faceCode.toStabCode.codeSpace := by
  rw [← map_codeSpace_transversalH]
  exact Submodule.mem_map_of_mem hφ

/-- The code-switched Hadamard preserves the code space of `QRM15`. -/
theorem hadamardSwitch_mulVec_mem {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    hadamardSwitch *ᵥ ψ ∈ QRM15.toStabCode.codeSpace := by
  rw [hadamardSwitch, ← mulVec_mulVec, ← mulVec_mulVec]
  exact switchBack_mulVec_mem (transversalH_mulVec_mem (switch_mulVec_mem hψ))

theorem star_transversalH_mulVec_dotProduct (φ : (Q15 → F2) → ℂ) :
    star (Clifford.transversalH Q15 *ᵥ φ) ⬝ᵥ (Clifford.transversalH Q15 *ᵥ φ) =
      star φ ⬝ᵥ φ := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').1 Clifford.transversalH_mem_unitaryGroup, one_mulVec]

/-- The code-switched Hadamard multiplies the squared norm of a code state by `2⁻⁶`: up to
this normalization it is an isometry of the code space. -/
theorem star_hadamardSwitch_dotProduct {ψ : (Q15 → F2) → ℂ}
    (hψ : ψ ∈ QRM15.toStabCode.codeSpace) :
    star (hadamardSwitch *ᵥ ψ) ⬝ᵥ (hadamardSwitch *ᵥ ψ) = (1 / 64 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [hadamardSwitch, ← mulVec_mulVec, ← mulVec_mulVec,
    star_switchBack_dotProduct (transversalH_mulVec_mem (switch_mulVec_mem hψ)),
    star_transversalH_mulVec_dotProduct, star_switch_dotProduct hψ]
  ring

/-- The code-switched Hadamard exchanges the logical operators: `H̄ X̄ = Z̄ H̄`. -/
theorem hadamardSwitch_logicalX (ψ : (Q15 → F2) → ℂ) :
    hadamardSwitch *ᵥ (Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ (hadamardSwitch *ᵥ ψ) := by
  rw [hadamardSwitch, ← mulVec_mulVec, ← mulVec_mulVec, switch_logicalX, mulVec_mulVec
    (M := Clifford.transversalH Q15), Clifford.transversalH_mul_toMatrix,
    PauliAut.transversalH_ofX, ← mulVec_mulVec, switchBack_logicalZ, ← mulVec_mulVec,
    ← mulVec_mulVec]

/-- The code-switched Hadamard exchanges the logical operators: `H̄ Z̄ = X̄ H̄`. -/
theorem hadamardSwitch_logicalZ (ψ : (Q15 → F2) → ℂ) :
    hadamardSwitch *ᵥ (Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ (hadamardSwitch *ᵥ ψ) := by
  rw [hadamardSwitch, ← mulVec_mulVec, ← mulVec_mulVec, switch_logicalZ, mulVec_mulVec
    (M := Clifford.transversalH Q15), Clifford.transversalH_mul_toMatrix,
    PauliAut.transversalH_ofZ, ← mulVec_mulVec, switchBack_logicalX, ← mulVec_mulVec,
    ← mulVec_mulVec]

/-! ### Fault tolerance of the switch -/

theorem zDistGE_QRM15 : QRM15.ZDistGE 3 :=
  CSSCode.le_zDistance_iff.1 (by rw [QRM15.zDistance_eq]; rfl)

theorem xDistGE_faceCode : faceCode.XDistGE 3 :=
  CSSCode.le_xDistance_iff.1 (by rw [xDistance_faceCode]; rfl)

/-- **The switch with an error and wrong outcomes.** For every Pauli error `E` on the input and
all true and reported outcomes of the three gauge measurements, the corrected state is
`± E Z^k` times the ideal switched state, with `k` a combination of the `Z`-gauges. -/
theorem faultySwitch {ψ : (Q15 → F2) → ℂ} (hψ : ψ ∈ QRM15.toStabCode.codeSpace)
    (E : Pauli Q15) {t r : List Bool} (ht : t.length = 3) (hr : r.length = 3) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∃ k ∈ Submodule.span F2 {z | ∃ p ∈ gaugeVecs, p.2 = z},
      faultyBranch (CSSCode.gaugeMats gaugeVecs) t r *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
        c • (Pauli.toMatrix (E * Pauli.ofZ k) *ᵥ (switch *ᵥ ψ)) :=
  gaugeFixable.faultyBranch_toMatrix hψ E ht hr

/-- **The switch tolerates one `Z`-error and any number of wrong outcomes.** The `Z`-errors left
after the switch, a `Z`-error of weight at most one together with any gauge error, are
distinguished by the `X`-stabilizers of `faceCode`: two of them with the same syndrome differ by
a `Z`-stabilizer. -/
theorem gauge_decodes {z z' k k' : Q15 → F2} (hz : hammingNorm z ≤ 1) (hz' : hammingNorm z' ≤ 1)
    (hk : k ∈ Submodule.span F2 {z | ∃ p ∈ gaugeVecs, p.2 = z})
    (hk' : k' ∈ Submodule.span F2 {z | ∃ p ∈ gaugeVecs, p.2 = z})
    (hsyn : ∀ y ∈ faceCode.C_X, y ⬝ᵥ (z + k) = y ⬝ᵥ (z' + k')) :
    z + k + (z' + k') ∈ faceCode.C_Z :=
  gaugeFixable.add_mem_C_Z_of_syn_of_weight (t := 1) zDistGE_QRM15 hz hz' hk hk' hsyn

/-- The `X`-errors are not touched by the switch; those of weight at most one are distinguished
by the `Z`-stabilizers of `faceCode`. -/
theorem faceCode_decodes_X {x x' : Q15 → F2} (hx : hammingNorm x ≤ 1)
    (hx' : hammingNorm x' ≤ 1) (hsyn : ∀ y ∈ faceCode.C_Z, y ⬝ᵥ x = y ⬝ᵥ x') :
    x + x' ∈ faceCode.C_X := by
  refine xDistGE_faceCode _ (LinearCode.mem_dual.2 fun y hy => ?_) ?_
  · rw [dotProduct_add, hsyn y hy, CharTwo.add_self_eq_zero]
  · have := hammingNorm_add_le x x'
    omega

/-- **The switch back with an error and wrong outcomes.** -/
theorem faultySwitchBack {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ faceCode.toStabCode.codeSpace)
    (E : Pauli Q15) {t r : List Bool} (ht : t.length = 3) (hr : r.length = 3) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∃ k ∈ Submodule.span F2 {x | ∃ p ∈ gaugeVecs, p.1 = x},
      faultyBranch ((CSSCode.gaugeMats gaugeVecs).map Prod.swap) t r *ᵥ
          (Pauli.toMatrix E *ᵥ φ) =
        c • (Pauli.toMatrix (E * Pauli.ofX k) *ᵥ (switchBack *ᵥ φ)) :=
  gaugeFixable.faultyBranch_swap_toMatrix hφ E ht hr

/-- **The switch back tolerates one `X`-error and any number of wrong outcomes.** -/
theorem gauge_decodes_back {x x' k k' : Q15 → F2} (hx : hammingNorm x ≤ 1)
    (hx' : hammingNorm x' ≤ 1) (hk : k ∈ Submodule.span F2 {x | ∃ p ∈ gaugeVecs, p.1 = x})
    (hk' : k' ∈ Submodule.span F2 {x | ∃ p ∈ gaugeVecs, p.1 = x})
    (hsyn : ∀ y ∈ QRM15.C_Z, y ⬝ᵥ (x + k) = y ⬝ᵥ (x' + k')) :
    x + k + (x' + k') ∈ QRM15.C_X :=
  gaugeFixable.add_mem_C_X_of_syn (fun hs => faceCode_decodes_X hx hx' hs) hk hk' hsyn

end QRM15Switch
