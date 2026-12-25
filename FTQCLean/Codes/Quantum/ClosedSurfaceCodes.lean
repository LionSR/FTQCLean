/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological
import FTQCLean.Binary.LabelledCycles
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Surface codes on closed surfaces: `k = 2g`, the dual graph, and distance as a systole

Gottesman (§17.1.4, 2026 draft) generalizes the toric code to a graph `G` cellulating an
arbitrary closed surface `Σ`: qubits on the edges, `Z_f` on the boundary of every face and
`X_v` on the star of every vertex. He asserts that the logical operators are the homology and
cohomology classes of `Σ`, that the number of logical qubits is twice the genus, that a surface
without boundary always gives an even number of logical qubits, and that the distance is the
length of the shortest nontrivial loop.

We model a cellulated closed *orientable* surface by a **combinatorial map** (a rotation
system): a finite set `D` of darts (half-edges) with three permutations

* `σ`, the counterclockwise rotation of the darts around their vertex,
* `α`, the fixed-point-free involution exchanging the two darts of an edge,
* `φ = σ * α`, the face permutation.

Vertices, edges and faces are the cycles of `σ`, `α` and `φ`. By the Heffter–Edmonds–Ringel
rotation principle every cellular embedding of a graph in a closed orientable surface arises in
this way, and the genus of the surface is defined by Euler's formula `χ = 2 - 2g`.

## Main results

* `SurfaceCode.sign_eq_neg_one_pow`: the sign of a permutation of `n` points with `c` cycles
  (fixed points included) is `(-1) ^ (n + c)`.
* `CombinatorialMap.starCheck_mul_faceCheck_transpose`: the star and face incidence matrices
  satisfy `∂₁ ∂₂ = 0`, so `CombinatorialMap.code` is a CSS code and
  `CombinatorialMap.complex` is a chain complex (`code_eq_css`).
* `CombinatorialMap.vecMul_starCheck_eq_zero_iff`,
  `CombinatorialMap.vecMul_faceCheck_eq_zero_iff`: **Eq. (17.3) for every connected closed
  surface**. The only product of stars, and the only product of faces, equal to the identity is
  the empty or the total one.
* `CombinatorialMap.dual`, `dual_dual`, `dual_starCheck`, `dual_faceCheck`, `code_dual`,
  `connected_dual`, `eulerChar_dual`, `dual_isCycle_iff`, `dual_isBoundary_iff`:
  **Definition 17.2**. The dual map has the faces as vertices and the vertices as faces; its
  cycles and boundaries are the cocycles and coboundaries of the primal map, and its surface
  code is the primal one with `X` and `Z` exchanged.
* `CombinatorialMap.even_eulerChar`: the Euler characteristic of a closed orientable surface is
  even (a parity argument on `sign φ = sign σ · sign α`).
* `CombinatorialMap.natCast_numLogical`, `CombinatorialMap.numLogical_eq_two_mul_genus`,
  `CombinatorialMap.even_numLogical`: **k = 2 - χ = 2g** for every connected map, so a closed
  orientable surface encodes an even number of qubits (§17.1.4, p. 333).
* `CombinatorialMap.zDistance_eq_iInf_simpleLoop`,
  `CombinatorialMap.xDistance_eq_iInf_dualSimpleLoop`,
  `CombinatorialMap.distance_eq_min_systole`: the distance is the length of the shortest
  homologically nontrivial simple loop of `G` or of the dual graph `G⊥` (§17.1.4, p. 333 and
  p. 335).
* `CombinatorialMap.torus1`, `CombinatorialMap.genus2`: connected one-vertex maps of genus `1`
  and `2`, encoding `2` and `4` qubits.
* `SurfaceCode.Hemicube.numLogical_code`: **erratum**. The hemicube (the antipodal quotient of
  the cube, a cellulation of the projective plane `ℝP²` with `4` vertices, `6` edges and
  `3` faces, each edge on two faces) gives a surface code with exactly one logical qubit. The
  claim of p. 335 that a manifold without boundary always gives an even number of logical
  qubits needs orientability; for a closed surface the count is `dim H₁(Σ; ℤ₂) = 2 - χ`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
§17.1.2 (Eq. (17.3), Definition 17.2) and §17.1.4 (surface codes on general surfaces).
-/

open Equiv Equiv.Perm Finset Matrix

namespace SurfaceCode

/-! ### Ranks from one-dimensional left kernels -/

section Rank

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
/-- If the only vanishing combinations of the rows of `d` are the empty and the total one,
then `rank d = |V| - 1`. -/
theorem rank_eq_card_sub_one [Finite E] [Nonempty V] (d : Matrix V E F2)
    (h : ∀ a : V → F2, a ᵥ* d = 0 ↔ a = 0 ∨ a = 1) : d.rank = Fintype.card V - 1 := by
  have := Fintype.ofFinite E
  have hker : LinearMap.ker dᵀ.mulVecLin = Submodule.span F2 {(1 : V → F2)} := by
    ext a
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, h,
      Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨c, rfl⟩
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · exact Or.inl (zero_smul _ _)
      · exact Or.inr (one_smul _ _)
  have h1 : (1 : V → F2) ≠ 0 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro h0
    exact one_ne_zero (congrFun h0 v)
  have := Matrix.finrank_ker_mulVecLin_add_rank dᵀ
  rw [hker, finrank_span_singleton h1, Matrix.rank_transpose] at this
  omega

end Rank

/-! ### Counting the cycles of a permutation -/

section Cycles

variable {D : Type*}

/-- The cycles of a permutation, fixed points included, as a quotient of its domain. -/
abbrev Orbits (π : Perm D) : Type _ := Quotient (SameCycle.setoid π)

/-- The cycle of `d` under `π`. -/
abbrev orbit (π : Perm D) (d : D) : Orbits π := Quotient.mk (SameCycle.setoid π) d

theorem orbit_eq_orbit_iff {π : Perm D} {d d' : D} : orbit π d = orbit π d' ↔ SameCycle π d d' :=
  Quotient.eq

@[simp] theorem orbit_apply (π : Perm D) (d : D) : orbit π (π d) = orbit π d :=
  orbit_eq_orbit_iff.2 (sameCycle_apply_left.2 (SameCycle.refl _ _))

/-- The cycles of a fixed-point-free involution are pairs. -/
theorem sameCycle_iff_of_involution {α : Perm D} (hα : ∀ d, α (α d) = d) {d d' : D} :
    SameCycle α d d' ↔ d' = d ∨ d' = α d := by
  constructor
  · rintro ⟨i, rfl⟩
    have hαα : α * α = 1 := Equiv.ext hα
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm, _root_.zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hα d)
    | pred i ih =>
      have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
      rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg_one, Perm.mul_apply, hinv]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hα d)
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)

instance [Nonempty D] (π : Perm D) : Nonempty (Orbits π) :=
  Nonempty.map (orbit π) ‹_›

variable [Fintype D] [DecidableEq D]

instance (π : Perm D) : DecidableRel (SameCycle.setoid π).r :=
  inferInstanceAs (DecidableRel (SameCycle π))

/-- The cycles of `π` are its fixed points and the supports of its cycle factors. -/
private noncomputable def orbitsEquiv (π : Perm D) :
    Orbits π ≃ {d // π d = d} ⊕ {c // c ∈ π.cycleFactorsFinset} := by
  refine Equiv.ofBijective (Quotient.lift (fun d => if h : π d = d then Sum.inl ⟨d, h⟩
      else Sum.inr ⟨π.cycleOf d, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 h)⟩) ?_)
    ⟨?_, ?_⟩
  · intro a b (hab : SameCycle π a b)
    by_cases ha : π a = a
    · obtain rfl := hab.eq_of_left ha
      rfl
    · have hb : ¬π b = b := fun hb => ha (hab.apply_eq_self_iff.2 hb)
      simp only [ha, hb, ↓reduceDIte, hab.cycleOf_eq]
  · intro x y
    induction x using Quotient.ind with | _ a => ?_
    induction y using Quotient.ind with | _ b => ?_
    intro h
    simp only [Quotient.lift_mk] at h
    apply Quotient.sound
    change SameCycle π a b
    by_cases ha : π a = a <;> by_cases hb : π b = b <;>
      simp only [ha, hb, ↓reduceDIte, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
    · exact h ▸ SameCycle.refl _ _
    · have hb' : b ∈ (π.cycleOf b).support :=
        mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, mem_support.2 hb⟩
      rw [← h] at hb'
      exact (mem_support_cycleOf_iff.1 hb').1
  · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
    · exact ⟨orbit π d, by simp [hd]⟩
    · obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
      have haπ : a ∈ π.support := mem_cycleFactorsFinset_support_le hc ha
      refine ⟨orbit π a, ?_⟩
      simp only [Quotient.lift_mk, mem_support.1 haπ, ↓reduceDIte, Sum.inr.injEq,
        Subtype.mk.injEq]
      exact (cycle_is_cycleOf ha hc).symm

/-- The number of cycles of `π` is the number of its cycle factors plus the number of its
fixed points. -/
theorem card_orbits (π : Perm D) :
    Fintype.card (Orbits π) =
      Multiset.card π.cycleType + (univ.filter fun d => π d = d).card := by
  rw [Fintype.card_congr (orbitsEquiv π), Fintype.card_sum, Fintype.card_subtype,
    Fintype.card_coe, cycleType_def, Multiset.card_map, add_comm]
  rfl

/-- **The sign of a permutation from its number of cycles.** A permutation of `n` points with
`c` cycles, fixed points included, has sign `(-1) ^ (n + c)`. -/
theorem sign_eq_neg_one_pow (π : Perm D) :
    sign π = (-1 : ℤˣ) ^ (Fintype.card D + Fintype.card (Orbits π)) := by
  have hsupp : π.support.card + (univ.filter fun d => π d = d).card = Fintype.card D := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset D)) (fun d => π d ≠ d)
    simpa [support] using this
  have h := card_orbits π
  rw [sign_of_cycleType, sum_cycleType]
  rw [show Fintype.card D + Fintype.card (Orbits π) =
      (π.support.card + Multiset.card π.cycleType) +
        2 * (univ.filter fun d => π d = d).card by omega]
  simp [pow_add, pow_mul]

theorem neg_one_pow_eq_neg_one_pow_iff (a b : ℕ) :
    (-1 : ℤˣ) ^ a = (-1) ^ b ↔ a % 2 = b % 2 := by
  rw [Int.units_pow_eq_pow_mod_two _ a, Int.units_pow_eq_pow_mod_two _ b]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]

/-- Summing over the darts of the edge of `d` picks out `d` and `α d`. -/
theorem sum_orbit_eq_of_involution {α : Perm D} (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d)
    {R : Type*} [AddCommMonoid R] (g : D → R) (d : D) :
    ∑ d', (if orbit α d' = orbit α d then g d' else 0) = g d + g (α d) := by
  have hfilter : (univ.filter fun d' => orbit α d' = orbit α d) = {d, α d} := by
    ext d'
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, orbit_eq_orbit_iff]
    rw [sameCycle_comm (f := α), sameCycle_iff_of_involution hα]
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair (hne d).symm]

/-- A fixed-point-free involution on `n` points has `n / 2` cycles. -/
theorem card_eq_two_mul_card_orbits {α : Perm D} (hα : ∀ d, α (α d) = d)
    (hne : ∀ d, α d ≠ d) : Fintype.card D = 2 * Fintype.card (Orbits α) := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := orbit α) (t := univ)
    (fun _ _ => mem_univ _), ← Finset.card_univ (α := Orbits α), Finset.card_eq_sum_ones,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Quotient.ind with | _ d => ?_
  have h := sum_orbit_eq_of_involution hα hne (fun _ => (1 : ℕ)) d
  rw [Finset.sum_boole] at h
  simpa using h

end Cycles

/-! ### Three-term chain complexes -/

/-- The chain complex `F --∂₂--> E --∂₁--> V` concentrated in degrees `2`, `1`, `0`. -/
def twoComplex {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
    [DecidableEq E] [DecidableEq F] (d₁ : Matrix V E F2) (d₂ : Matrix E F F2)
    (h : d₁ * d₂ = 0) : BasedComplex where
  Cell
    | 0 => V
    | 1 => E
    | 2 => F
    | _ + 3 => Empty
  fin
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  dec
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  d
    | 0 => d₁
    | 1 => d₂
    | _ + 2 => 0
  sq
    | 0 => h
    | 1 => Matrix.mul_zero _
    | _ + 2 => Matrix.zero_mul _

/-! ### Combinatorial maps -/

/-- A **combinatorial map** (rotation system) on a finite set `D` of darts. The permutation `σ`
rotates the darts around their vertex, the fixed-point-free involution `α` exchanges the two
darts of an edge, and `φ = σ * α` walks around the faces. It describes a graph cellularly
embedded in a closed orientable surface, and every such embedding arises in this way. -/
structure CombinatorialMap (D : Type) [Fintype D] [DecidableEq D] where
  /-- The rotation of the darts around their vertex. -/
  σ : Perm D
  /-- The involution exchanging the two darts of an edge. -/
  α : Perm D
  /-- The face permutation. -/
  φ : Perm D
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d
  mul_eq : σ * α = φ

namespace CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- The vertices: the cycles of `σ`. -/
abbrev Vertex : Type := Orbits M.σ

/-- The edges: the cycles of `α`, pairs of darts. -/
abbrev Edge : Type := Orbits M.α

/-- The faces: the cycles of `φ`. -/
abbrev Face : Type := Orbits M.φ

/-- The incidence of the cycles of `π` with the edges: the number of darts of the edge in the
cycle, mod two. -/
def incidence (π : Perm D) : Matrix (Orbits π) M.Edge F2 := fun x e =>
  ∑ d, if orbit π d = x ∧ orbit M.α d = e then 1 else 0

/-- The star of each vertex: the `X_v` checks of Eq. (17.2). -/
def starCheck : Matrix M.Vertex M.Edge F2 := M.incidence M.σ

/-- The boundary of each face: the `Z_f` checks of Eq. (17.1). -/
def faceCheck : Matrix M.Face M.Edge F2 := M.incidence M.φ

theorem incidence_apply_orbit (π : Perm D) (x : Orbits π) (d : D) :
    M.incidence π x (orbit M.α d) =
      (if orbit π d = x then 1 else 0) + if orbit π (M.α d) = x then 1 else 0 := by
  rw [← sum_orbit_eq_of_involution M.α_α M.α_ne (fun d' => if orbit π d' = x then (1 : F2) else 0)]
  refine Finset.sum_congr rfl fun d' _ => ?_
  by_cases h : orbit M.α d' = orbit M.α d <;> simp [h]

/-- The coboundary of a set `a` of vertices (or faces): an edge is in it when an odd number of
its two ends lie in `a`. -/
theorem vecMul_incidence (π : Perm D) (a : Orbits π → F2) (d : D) :
    (a ᵥ* M.incidence π) (orbit M.α d) = a (orbit π d) + a (orbit π (M.α d)) := by
  have h : ∀ e, (a ᵥ* M.incidence π) e = ∑ d', if orbit M.α d' = e then a (orbit π d') else 0 := by
    intro e
    simp only [vecMul, dotProduct, incidence, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    by_cases h : orbit M.α d' = e <;> simp [h]
  rw [h, sum_orbit_eq_of_involution M.α_α M.α_ne]

/-- The boundary of an edge set at a cycle `v` of `π`: the parity of its darts at `v`. -/
theorem incidence_mulVec (π : Perm D) (x : M.Edge → F2) (v : Orbits π) :
    (M.incidence π *ᵥ x) v = ∑ d, if orbit π d = v then x (orbit M.α d) else 0 := by
  simp only [mulVec, dotProduct, incidence, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : orbit π d = v <;> simp [h]

/-- Every edge has two ends: the total coboundary vanishes. -/
theorem one_vecMul_incidence (π : Perm D) : (1 : Orbits π → F2) ᵥ* M.incidence π = 0 := by
  funext e
  induction e using Quotient.ind with | _ d => ?_
  rw [vecMul_incidence]
  exact F2.add_self 1

theorem φ_α_apply (d : D) : M.φ (M.α d) = M.σ d := by
  rw [← M.mul_eq, Perm.mul_apply, M.α_α]

theorem orbit_φ_α (d : D) : orbit M.φ (M.α d) = orbit M.φ (M.σ d) := by
  rw [← M.φ_α_apply, orbit_apply]

/-- **∂₁ ∂₂ = 0.** Every star meets every face boundary in an even number of edges, so the
`Z_f` and the `X_v` commute (§17.1.4). -/
theorem starCheck_mul_faceCheck_transpose : M.starCheck * M.faceCheckᵀ = 0 := by
  ext v f
  rw [Matrix.mul_apply, Matrix.zero_apply]
  change (M.starCheck *ᵥ fun e => M.faceCheck f e) v = 0
  rw [starCheck, incidence_mulVec]
  simp only [faceCheck, incidence_apply_orbit, orbit_φ_α]
  have hshift : (∑ d, if orbit M.σ d = v then (if orbit M.φ (M.σ d) = f then (1 : F2) else 0)
      else 0) = ∑ d, if orbit M.σ d = v then (if orbit M.φ d = f then (1 : F2) else 0) else 0 := by
    rw [← Equiv.sum_comp M.σ
      (fun d => if orbit M.σ d = v then (if orbit M.φ d = f then (1 : F2) else 0) else 0)]
    simp only [orbit_apply]
  simp only [ite_add_zero, Finset.sum_add_distrib, hshift]
  exact F2.add_self _

/-- The surface code of the map: qubits on the edges, `X_v` on the stars and `Z_f` on the face
boundaries (Eqs. (17.1)–(17.2), §17.1.4).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
def code : CSSCode M.Edge :=
  CSSCode.ofCheck M.starCheck M.faceCheck M.starCheck_mul_faceCheck_transpose

/-- The cellular chain complex `C₂ → C₁ → C₀` of the map over `ℤ₂`. -/
def complex : BasedComplex :=
  twoComplex M.starCheck M.faceCheckᵀ M.starCheck_mul_faceCheck_transpose

/-- The surface code is the homological CSS code of the cellular chain complex at degree `1`. -/
theorem code_eq_css : M.code = M.complex.css 0 := by
  ext x
  · rfl
  · change x ∈ LinearCode.ofGenerator M.faceCheck ↔ x ∈ LinearCode.ofGenerator M.faceCheckᵀᵀ
    rw [Matrix.transpose_transpose]

/-- The number of logical qubits is the first Betti number `dim H₁(Σ; ℤ₂)`. -/
theorem numLogical_code_eq_betti : M.code.toStabCode.numLogical = M.complex.betti 1 := by
  rw [code_eq_css]
  exact M.complex.numLogical_css_eq_betti 0

/-! ### Connectivity -/

/-- The map is connected: a nonempty set of darts closed under `σ` and `α` contains every
dart. -/
def Connected : Prop :=
  ∀ S : Set D, (∀ d ∈ S, M.σ d ∈ S) → (∀ d ∈ S, M.α d ∈ S) → S.Nonempty → S = Set.univ

variable {M} in
/-- On a connected map a function on darts that is invariant under `σ` and `α` is
constant. -/
theorem Connected.eq_of_invariant (hc : M.Connected) {β : Type*} (g : D → β)
    (hσ : ∀ d, g (M.σ d) = g d) (hα : ∀ d, g (M.α d) = g d) (d d' : D) : g d = g d' := by
  have h := hc {x | g x = g d} (fun x hx => (hσ x).trans hx) (fun x hx => (hα x).trans hx)
    ⟨d, rfl⟩
  have hd' : d' ∈ {x | g x = g d} := h ▸ Set.mem_univ d'
  exact hd'.symm

/-- A map with a single vertex is connected. -/
theorem connected_of_sameCycle (h : ∀ d d', SameCycle M.σ d d') : M.Connected := by
  intro S hσ _ ⟨d, hd⟩
  refine Set.eq_univ_of_forall fun d' => ?_
  obtain ⟨i, -, rfl⟩ := (h d d').exists_nat_pow_eq
  induction i with
  | zero => exact hd
  | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hσ _ ih

/-! ### The dual map (Definition 17.2) -/

/-- **Definition 17.2.** The dual map: its vertices are the faces of `M`, its edges are the
edges of `M`, and its faces are the vertices of `M`. The dual edge of `e` joins the two faces on
either side of `e`. -/
def dual : CombinatorialMap D where
  σ := M.φ
  α := M.α
  φ := M.σ
  α_α := M.α_α
  α_ne := M.α_ne
  mul_eq := by
    rw [← M.mul_eq, mul_assoc, show M.α * M.α = 1 from Equiv.ext M.α_α, mul_one]

@[simp] theorem dual_dual : M.dual.dual = M := rfl

theorem dual_vertex : M.dual.Vertex = M.Face := rfl

theorem dual_face : M.dual.Face = M.Vertex := rfl

/-- The stars of the dual map are the face boundaries of `M`. -/
theorem dual_starCheck : M.dual.starCheck = M.faceCheck := rfl

/-- The face boundaries of the dual map are the stars of `M`. -/
theorem dual_faceCheck : M.dual.faceCheck = M.starCheck := rfl

/-- The surface code of the dual map is the surface code of `M` with `X` and `Z` exchanged. -/
theorem code_dual : M.dual.code = M.code.dual := rfl

/-- The ends of the dual edge through the dart `d` are the faces of `d` and of `α d`, the two
faces of `M` on either side of the edge. -/
theorem dual_incidence_apply (f : M.Face) (d : D) :
    M.dual.starCheck f (orbit M.α d) =
      (if orbit M.φ d = f then 1 else 0) + if orbit M.φ (M.α d) = f then 1 else 0 :=
  M.incidence_apply_orbit M.φ f d

theorem connected_dual (hc : M.Connected) : M.dual.Connected := by
  intro S hφ hα hS
  refine hc S (fun d hd => ?_) hα hS
  rw [← M.φ_α_apply]
  exact hφ _ (hα d hd)

theorem connected_dual_iff : M.dual.Connected ↔ M.Connected :=
  ⟨fun h => M.dual.connected_dual h, M.connected_dual⟩

/-! ### Eq. (17.3): the only relations among the stars and among the faces -/

/-- **Eq. (17.3) for the stars of any closed surface.** On a connected map the product of the
`X_v` over a set `a` of vertices is the identity exactly when `a` is empty or contains every
vertex. -/
theorem vecMul_starCheck_eq_zero_iff (hc : M.Connected) (a : M.Vertex → F2) :
    a ᵥ* M.starCheck = 0 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have hα : ∀ d, a (orbit M.σ (M.α d)) = a (orbit M.σ d) := by
      intro d
      have h' := congrFun h (orbit M.α d)
      rw [starCheck, vecMul_incidence, Pi.zero_apply, CharTwo.add_eq_zero] at h'
      exact h'.symm
    have hconst := hc.eq_of_invariant (fun d => a (orbit M.σ d)) (fun d => by simp) hα
    by_cases h0 : ∀ d, a (orbit M.σ d) = 0
    · left
      funext v
      induction v using Quotient.ind with | _ d => exact h0 d
    · right
      simp only [not_forall] at h0
      obtain ⟨d₀, hd₀⟩ := h0
      funext v
      induction v using Quotient.ind with | _ d => ?_
      rw [Pi.one_apply]
      exact (hconst d d₀).trans (F2.eq_one_of_ne_zero hd₀)
  · rintro (rfl | rfl)
    · exact zero_vecMul _
    · exact M.one_vecMul_incidence _

/-- **Eq. (17.3)** (`∏_f Z_f = I`, and no other product of the `Z_f` is trivial) for any
connected closed surface. -/
theorem vecMul_faceCheck_eq_zero_iff (hc : M.Connected) (a : M.Face → F2) :
    a ᵥ* M.faceCheck = 0 ↔ a = 0 ∨ a = 1 :=
  M.dual.vecMul_starCheck_eq_zero_iff (M.connected_dual hc) a

theorem rank_starCheck [Nonempty D] (hc : M.Connected) :
    M.starCheck.rank = Fintype.card M.Vertex - 1 :=
  rank_eq_card_sub_one _ (M.vecMul_starCheck_eq_zero_iff hc)

theorem rank_faceCheck [Nonempty D] (hc : M.Connected) :
    M.faceCheck.rank = Fintype.card M.Face - 1 :=
  rank_eq_card_sub_one _ (M.vecMul_faceCheck_eq_zero_iff hc)

/-! ### Euler characteristic and genus -/

/-- The Euler characteristic `χ = V - E + F`. -/
def eulerChar : ℤ :=
  (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge + Fintype.card M.Face

/-- The genus, defined by Euler's formula `χ = 2 - 2g`. -/
def genus : ℕ := ((2 - M.eulerChar) / 2).toNat

theorem eulerChar_dual : M.dual.eulerChar = M.eulerChar := by
  simp only [eulerChar]
  change (Fintype.card M.Face : ℤ) - Fintype.card M.Edge + Fintype.card M.Vertex = _
  ring

theorem genus_dual : M.dual.genus = M.genus := by
  simp only [genus, eulerChar_dual]

/-- Every edge has two darts. -/
theorem card_darts : Fintype.card D = 2 * Fintype.card M.Edge :=
  card_eq_two_mul_card_orbits M.α_α M.α_ne

/-- **The Euler characteristic of a closed orientable surface is even.** Since `φ = σ α`,
`sign φ = sign σ · sign α`, and a permutation of `n` darts with `c` cycles has sign
`(-1) ^ (n + c)`. -/
theorem even_eulerChar : Even M.eulerChar := by
  have h := congrArg sign M.mul_eq
  rw [Perm.sign_mul, sign_eq_neg_one_pow, sign_eq_neg_one_pow, sign_eq_neg_one_pow, ← pow_add,
    neg_one_pow_eq_neg_one_pow_iff] at h
  have hc := M.card_darts
  rw [eulerChar, Int.even_iff]
  change (Fintype.card D + Fintype.card M.Vertex + (Fintype.card D + Fintype.card M.Edge)) % 2 =
    (Fintype.card D + Fintype.card M.Face) % 2 at h
  omega

/-- **k = 2 - χ.** A connected closed orientable surface code encodes `2 - χ` qubits: the only
relations among the `n = E` checks are the two of Eq. (17.3). -/
theorem natCast_numLogical [Nonempty D] (hc : M.Connected) :
    (M.code.toStabCode.numLogical : ℤ) = 2 - M.eulerChar := by
  have h := CSSCode.numLogical_ofCheck_add M.starCheck M.faceCheck
    M.starCheck_mul_faceCheck_transpose
  have hV := M.rank_starCheck hc
  have hF := M.rank_faceCheck hc
  have hV1 : 0 < Fintype.card M.Vertex := Fintype.card_pos
  have hF1 : 0 < Fintype.card M.Face := Fintype.card_pos
  change M.code.toStabCode.numLogical + M.starCheck.rank + M.faceCheck.rank =
    Fintype.card M.Edge at h
  rw [eulerChar]
  omega

theorem eulerChar_le_two [Nonempty D] (hc : M.Connected) : M.eulerChar ≤ 2 := by
  have := M.natCast_numLogical hc
  omega

/-- Euler's formula `χ = 2 - 2g`. -/
theorem eulerChar_eq_two_sub_two_mul_genus [Nonempty D] (hc : M.Connected) :
    M.eulerChar = 2 - 2 * M.genus := by
  obtain ⟨m, hm⟩ := M.even_eulerChar
  have h := M.eulerChar_le_two hc
  rw [genus, hm, show (2 - (m + m)) / 2 = 1 - m by omega, Int.toNat_of_nonneg (by omega)]
  omega

/-- **The number of logical qubits is twice the genus** (§17.1.4, p. 333). -/
theorem numLogical_eq_two_mul_genus [Nonempty D] (hc : M.Connected) :
    M.code.toStabCode.numLogical = 2 * M.genus := by
  have h1 := M.natCast_numLogical hc
  have h2 := M.eulerChar_eq_two_sub_two_mul_genus hc
  omega

/-- A closed orientable surface code encodes an even number of qubits (§17.1.4, p. 335). -/
theorem even_numLogical [Nonempty D] (hc : M.Connected) :
    Even M.code.toStabCode.numLogical := by
  rw [M.numLogical_eq_two_mul_genus hc]
  exact even_two_mul _

/-- The first Betti number of a connected closed orientable surface is `2g`. -/
theorem betti_one_eq_two_mul_genus [Nonempty D] (hc : M.Connected) :
    M.complex.betti 1 = 2 * M.genus := by
  rw [← numLogical_code_eq_betti, M.numLogical_eq_two_mul_genus hc]

/-! ### Distance: the shortest homologically nontrivial loop -/

/-- An edge set is a boundary when it is the boundary of a set of faces: a product of `Z_f`. -/
def IsBoundary (z : M.Edge → F2) : Prop := ∃ a : M.Face → F2, a ᵥ* M.faceCheck = z

theorem mem_dual_C_X_iff (z : M.Edge → F2) : z ∈ M.code.C_X.dual ↔ M.starCheck *ᵥ z = 0 := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem mem_C_Z_iff (z : M.Edge → F2) : z ∈ M.code.C_Z ↔ M.IsBoundary z := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  rfl

theorem mem_dual_C_Z_iff (x : M.Edge → F2) : x ∈ M.code.C_Z.dual ↔ M.faceCheck *ᵥ x = 0 := by
  rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem mem_C_X_iff (x : M.Edge → F2) :
    x ∈ M.code.C_X ↔ ∃ a : M.Vertex → F2, a ᵥ* M.starCheck = x := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]

/-- **Definition 17.2: cycles of the dual graph are cocycles.** An edge set is a cycle of the
dual graph exactly when it meets every face boundary of `M` evenly, i.e. commutes with every
`Z_f`. -/
theorem dual_isCycle_iff (x : M.Edge → F2) :
    M.dual.starCheck *ᵥ x = 0 ↔ M.faceCheck *ᵥ x = 0 := Iff.rfl

/-- **Definition 17.2: boundaries of the dual graph are coboundaries**, products of stars
`X_v` of `M`. -/
theorem dual_isBoundary_iff (x : M.Edge → F2) :
    M.dual.IsBoundary x ↔ ∃ a : M.Vertex → F2, a ᵥ* M.starCheck = x := Iff.rfl

theorem numLogical_code_dual :
    M.dual.code.toStabCode.numLogical = M.code.toStabCode.numLogical :=
  M.code.numLogical_dual

/-- The two ends of an edge, read off one of its darts. -/
noncomputable def ends (e : M.Edge) : M.Vertex × M.Vertex :=
  (orbit M.σ e.out, orbit M.σ (M.α e.out))

/-- The star incidence of an edge is the mod-two indicator of its two ends; a loop edge has
zero column. -/
theorem starCheck_apply (v : M.Vertex) (e : M.Edge) :
    M.starCheck v e = EndpointPairing.mark (M.ends e).1 (M.ends e).2 v := by
  conv_lhs => rw [← Quotient.out_eq e]
  rw [starCheck, incidence_apply_orbit]
  simp [ends, EndpointPairing.mark, Pi.single_apply, eq_comm]

/-- The indicator vector of a set of edges. -/
def indicator {ι : Type*} [DecidableEq ι] (C : Finset ι) : ι → F2 := fun e => if e ∈ C then 1 else 0

omit [Fintype D] [DecidableEq D] in
theorem hammingNorm_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) :
    hammingNorm (indicator C) = C.card := by
  rw [hammingNorm]
  congr 1
  ext e
  by_cases h : e ∈ C <;> simp [indicator, h]

omit [Fintype D] [DecidableEq D] in
theorem eq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F2) :
    z = indicator (univ.filter fun e => z e ≠ 0) := by
  funext e
  rcases F2.eq_zero_or_eq_one (z e) with h | h <;> simp [indicator, h]

theorem starCheck_mulVec_indicator (C : Finset M.Edge) :
    M.starCheck *ᵥ indicator C = ∑ e ∈ C, LabelledCycles.edgeMark M.ends e := by
  funext v
  simp only [mulVec, dotProduct, indicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_apply, starCheck_apply, LabelledCycles.edgeMark]

/-- A **simple loop** of the graph: a single loop edge, or a cycle of distinct edges through
distinct vertices (`LabelledCycles.IsSimpleCycle`; two parallel edges form a loop of length
two). -/
def IsSimpleLoop (C : Finset M.Edge) : Prop :=
  (∃ e, C = {e} ∧ (M.ends e).1 = (M.ends e).2) ∨ LabelledCycles.IsSimpleCycle M.ends C

omit [Fintype D] [DecidableEq D] in
/-- Along a walk, the mod-two endpoint indicators of the traversed edges telescope. -/
theorem sum_edgeMark_of_walk {ι V : Type*} [DecidableEq V] (ends : ι → V × V) {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (ls : List ι)
    (h : ls.map (LabelledCycles.footprint ends) = p.edges) :
    (ls.map (LabelledCycles.edgeMark ends)).sum = EndpointPairing.mark u v := by
  induction p generalizing ls with
  | nil =>
    rw [SimpleGraph.Walk.edges_nil, List.map_eq_nil_iff] at h
    subst h
    simp [EndpointPairing.mark, F2.vec_add_self]
  | @cons u w v hadj p ih =>
    cases ls with
    | nil => simp at h
    | cons i ls =>
      rw [List.map_cons, SimpleGraph.Walk.edges_cons, List.cons.injEq] at h
      have hmark : LabelledCycles.edgeMark ends i = EndpointPairing.mark u w := by
        rcases Sym2.eq_iff.mp h.1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
          simp [LabelledCycles.edgeMark, EndpointPairing.mark, a, b, add_comm]
      rw [List.map_cons, List.sum_cons, ih ls h.2, hmark, EndpointPairing.mark,
        EndpointPairing.mark, add_assoc, ← add_assoc (Pi.single w 1) (Pi.single w 1),
        F2.vec_add_self, zero_add]
      rfl

omit [Fintype D] [DecidableEq D] in
/-- The endpoint marks of the edges of a simple loop cancel. -/
theorem sum_edgeMark_of_simpleLoop {ι V : Type*} [DecidableEq ι] [DecidableEq V] (ends : ι → V × V)
    {C : Finset ι}
    (hC : (∃ e, C = {e} ∧ (ends e).1 = (ends e).2) ∨ LabelledCycles.IsSimpleCycle ends C) :
    ∑ e ∈ C, LabelledCycles.edgeMark ends e = 0 := by
  rcases hC with ⟨e, rfl, he⟩ | ⟨r, -, -, p, -, ls, hls, hnd, hC⟩
  · rw [Finset.sum_singleton, LabelledCycles.edgeMark, EndpointPairing.mark, he]
    exact F2.vec_add_self _
  · rw [← hC, List.sum_toFinset _ hnd, List.map_cons, List.sum_cons,
      sum_edgeMark_of_walk ends p ls hls]
    exact F2.vec_add_self _

/-- A simple loop is a cycle: it commutes with every star. -/
theorem starCheck_mulVec_indicator_of_isSimpleLoop {C : Finset M.Edge} (hC : M.IsSimpleLoop C) :
    M.starCheck *ᵥ indicator C = 0 := by
  rw [starCheck_mulVec_indicator]
  exact sum_edgeMark_of_simpleLoop M.ends hC

omit [Fintype D] [DecidableEq D] in
private theorem list_sum_indicator {ι : Type*} [DecidableEq ι] (cs : List (Finset ι))
    (h : cs.Pairwise _root_.Disjoint) :
    (cs.map indicator).sum = fun e => if ∃ C ∈ cs, e ∈ C then 1 else 0 := by
  induction cs with
  | nil => funext e; simp
  | cons C cs ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    funext e
    by_cases hC : e ∈ C
    · have hn : ¬∃ C' ∈ cs, e ∈ C' := fun ⟨C', hC', heC'⟩ =>
        Finset.disjoint_left.mp (h.1 C' hC') hC heC'
      simp [indicator, hC, hn]
    · simp [indicator, hC]

omit [Fintype D] [DecidableEq D] in
/-- **Extracting a loop.** In a graph with edge ends `ends`, a set of edges with no boundary whose
indicator lies outside a subspace `W` contains a simple loop outside `W`. It splits into its loop
edges and edge-disjoint simple cycles (`LabelledCycles.decompose`); if all the pieces lay in `W`, so
would their sum. -/
theorem exists_simpleLoop_not_mem {ι V : Type*} [Fintype ι] [DecidableEq ι] [Finite V]
    [DecidableEq V] (ends : ι → V × V) (W : Submodule F2 (ι → F2)) (z : ι → F2)
    (hz : ∑ e with z e ≠ 0, LabelledCycles.edgeMark ends e = 0) (hnt : z ∉ W) :
    ∃ C, ((∃ e, C = {e} ∧ (ends e).1 = (ends e).2) ∨ LabelledCycles.IsSimpleCycle ends C) ∧
      indicator C ∉ W ∧ C.card ≤ hammingNorm z := by
  classical
  set S := univ.filter fun e => z e ≠ 0 with hS
  have hzS : z = indicator S := eq_indicator z
  have hcardS : S.card = hammingNorm z := rfl
  let loop : ι → Prop := fun e => (ends e).1 = (ends e).2
  set Sl := S.filter loop
  set Sn := S.filter fun e => ¬loop e
  have hloop0 : ∑ e ∈ Sl, LabelledCycles.edgeMark ends e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [LabelledCycles.edgeMark, EndpointPairing.mark, (Finset.mem_filter.1 he).2]
    exact F2.vec_add_self _
  have heven : ∑ e ∈ Sn, LabelledCycles.edgeMark ends e = 0 := by
    have h := Finset.sum_filter_add_sum_filter_not S loop (LabelledCycles.edgeMark ends)
    rw [hloop0, zero_add, hz] at h
    exact h
  obtain ⟨cs, hdisj, hcyc, hcover⟩ := LabelledCycles.decompose ends Sn
    (fun e he => (Finset.mem_filter.1 he).2) heven
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  apply hnt
  have hpiece : ∀ C ⊆ S,
      ((∃ e, C = {e} ∧ (ends e).1 = (ends e).2) ∨ LabelledCycles.IsSimpleCycle ends C) →
      indicator C ∈ W := by
    intro C hCS hC
    by_contra hb
    have := hno C hC hb
    have := Finset.card_le_card hCS
    omega
  have hSl : indicator Sl = ∑ e ∈ Sl, indicator ({e} : Finset ι) := by
    funext e
    rw [Finset.sum_apply]
    by_cases he : e ∈ Sl <;> simp [indicator, he]
  have hSn : indicator Sn = (cs.map indicator).sum := by
    rw [list_sum_indicator cs hdisj]
    funext e
    simp only [indicator, hcover]
  have hsplit : indicator S = indicator Sl + indicator Sn := by
    funext e
    by_cases h1 : e ∈ S <;> by_cases h2 : loop e <;> simp [indicator, Sl, Sn, h1, h2]
  rw [hzS, hsplit, hSl, hSn]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun e he => ?_) (list_sum_mem fun x hx => ?_)
  · refine hpiece {e} ?_ (Or.inl ⟨e, rfl, (Finset.mem_filter.1 he).2⟩)
    exact Finset.singleton_subset_iff.2 (Finset.mem_filter.1 he).1
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
    refine hpiece C (fun e he => ?_) (Or.inr (hcyc C hC))
    exact (Finset.mem_filter.1 ((hcover e).2 ⟨C, hC, he⟩)).1

/-- **Every homologically nontrivial cycle contains a nontrivial simple loop.** -/
theorem exists_simpleLoop (z : M.Edge → F2) (hz : M.starCheck *ᵥ z = 0)
    (hnt : ¬M.IsBoundary z) :
    ∃ C, M.IsSimpleLoop C ∧ ¬M.IsBoundary (indicator C) ∧ C.card ≤ hammingNorm z := by
  simp_rw [← mem_C_Z_iff] at hnt ⊢
  refine exists_simpleLoop_not_mem M.ends M.code.C_Z z ?_ hnt
  rw [← starCheck_mulVec_indicator, ← eq_indicator, hz]

/-- **The `Z` distance is the shortest nontrivial loop** (§17.1.4, p. 333): the least length
of a simple loop of `G` that is not the boundary of a set of faces. -/
theorem zDistance_eq_iInf_simpleLoop :
    M.code.zDistance =
      ⨅ C : {C : Finset M.Edge // M.IsSimpleLoop C ∧ ¬M.IsBoundary (indicator C)},
        (C.val.card : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun ⟨C, hC, hnt⟩ => ?_
    rw [← hammingNorm_indicator C]
    refine iInf_le_of_le ⟨indicator C, ?_, ?_⟩ le_rfl
    · exact (M.mem_dual_C_X_iff _).2 (M.starCheck_mulVec_indicator_of_isSimpleLoop hC)
    · rwa [mem_C_Z_iff]
  · rw [CSSCode.zDistance]
    refine le_iInf fun ⟨z, hz, hnt⟩ => ?_
    rw [mem_C_Z_iff] at hnt
    obtain ⟨C, hC, hCnt, hcard⟩ := M.exists_simpleLoop z ((M.mem_dual_C_X_iff z).1 hz) hnt
    exact iInf_le_of_le ⟨C, hC, hCnt⟩ (by exact_mod_cast hcard)

/-- **The `X` distance is the shortest nontrivial loop of the dual graph** (§17.1.2: logical
`X` operators are the nontrivial cocycles): the least length of a simple loop of `G⊥` that is
not a coboundary, a product of stars of `G`. -/
theorem xDistance_eq_iInf_dualSimpleLoop :
    M.code.xDistance =
      ⨅ C : {C : Finset M.Edge // M.dual.IsSimpleLoop C ∧ ¬M.dual.IsBoundary (indicator C)},
        (C.val.card : ℕ∞) := by
  rw [← CSSCode.zDistance_dual, ← code_dual]
  exact M.dual.zDistance_eq_iInf_simpleLoop

/-- **The distance of a closed surface code is the length of the shortest nontrivial loop**
of the graph or of its dual graph (§17.1.2 and §17.1.4). -/
theorem distance_eq_min_systole :
    M.code.toStabCode.distance =
      min (⨅ C : {C : Finset M.Edge // M.IsSimpleLoop C ∧ ¬M.IsBoundary (indicator C)},
          (C.val.card : ℕ∞))
        (⨅ C : {C : Finset M.Edge // M.dual.IsSimpleLoop C ∧ ¬M.dual.IsBoundary (indicator C)},
          (C.val.card : ℕ∞)) := by
  rw [CSSCode.distance_toStabCode, min_comm, zDistance_eq_iInf_simpleLoop,
    xDistance_eq_iInf_dualSimpleLoop]

end CombinatorialMap

/-! ### Examples: a torus and a double torus with one vertex -/

namespace CombinatorialMap

/-- The one-vertex torus: two loop edges `a`, `b` and one square face `a b a⁻¹ b⁻¹`. -/
def torus1 : CombinatorialMap (Fin 4) where
  σ := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  α := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  φ := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
  α_α := by decide
  α_ne := by decide
  mul_eq := by decide

theorem torus1_connected : torus1.Connected :=
  connected_of_sameCycle _ (by decide)

theorem torus1_card : Fintype.card torus1.Vertex = 1 ∧ Fintype.card torus1.Edge = 2 ∧
    Fintype.card torus1.Face = 1 := by decide

theorem torus1_eulerChar : torus1.eulerChar = 0 := by
  rw [eulerChar, torus1_card.1, torus1_card.2.1, torus1_card.2.2]
  rfl

theorem torus1_genus : torus1.genus = 1 := by
  rw [genus, torus1_eulerChar]
  rfl

theorem torus1_numLogical : torus1.code.toStabCode.numLogical = 2 := by
  rw [torus1.numLogical_eq_two_mul_genus torus1_connected, torus1_genus]

/-- A one-vertex double torus: four loop edges and a single octagonal face. -/
def genus2 : CombinatorialMap (Fin 8) where
  σ := ⟨![2, 3, 1, 4, 6, 7, 5, 0], ![7, 2, 0, 1, 3, 6, 4, 5], by decide, by decide⟩
  α := ⟨![1, 0, 3, 2, 5, 4, 7, 6], ![1, 0, 3, 2, 5, 4, 7, 6], by decide, by decide⟩
  φ := ⟨![3, 2, 4, 1, 7, 6, 0, 5], ![6, 3, 1, 0, 2, 7, 5, 4], by decide, by decide⟩
  α_α := by decide
  α_ne := by decide
  mul_eq := by decide

theorem genus2_connected : genus2.Connected :=
  connected_of_sameCycle _ (by decide)

theorem genus2_card : Fintype.card genus2.Vertex = 1 ∧ Fintype.card genus2.Edge = 4 ∧
    Fintype.card genus2.Face = 1 := by decide

theorem genus2_genus : genus2.genus = 2 := by
  rw [genus, eulerChar, genus2_card.1, genus2_card.2.1, genus2_card.2.2]
  rfl

theorem genus2_numLogical : genus2.code.toStabCode.numLogical = 4 := by
  rw [genus2.numLogical_eq_two_mul_genus genus2_connected, genus2_genus]

end CombinatorialMap

/-! ### Erratum: a closed non-orientable surface with one logical qubit -/

namespace Hemicube

/-- The six edges of the complete graph `K₄`, the 1-skeleton of the hemicube. The edges
`2 i` and `2 i + 1` form the `i`-th perfect matching. -/
def ends : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]

/-- Vertex–edge incidence of `K₄`. -/
def starCheck : Matrix (Fin 4) (Fin 6) F2 := fun v e =>
  if v = (ends e).1 ∨ v = (ends e).2 then 1 else 0

/-- The three square faces of the hemicube: face `i` is the `4`-cycle formed by the edges
outside the `i`-th perfect matching. -/
def faceCheck : Matrix (Fin 3) (Fin 6) F2 := fun f e => if e.val / 2 = f.val then 0 else 1

theorem starCheck_mul_faceCheck_transpose : starCheck * faceCheckᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The surface code of the hemicube. -/
def code : CSSCode (Fin 6) :=
  CSSCode.ofCheck starCheck faceCheck starCheck_mul_faceCheck_transpose

/-- Its cellular chain complex. -/
def complex : BasedComplex := twoComplex starCheck faceCheckᵀ starCheck_mul_faceCheck_transpose

/-- Every edge has two distinct ends. -/
theorem ends_ne : ∀ e, (ends e).1 ≠ (ends e).2 := by decide

/-- Every edge lies on exactly two faces: the surface is closed. -/
theorem card_faces_of_edge : ∀ e, (univ.filter fun f => faceCheck f e = 1).card = 2 := by
  decide

/-- Every face is a closed walk of four edges, entering and leaving each vertex once. -/
theorem card_face_edges_at_vertex :
    ∀ f v, (univ.filter fun e => faceCheck f e = 1 ∧ starCheck v e = 1).card = 2 := by
  decide

/-- Every vertex has degree three, and any two of its edges are consecutive on exactly one
face: the link of every vertex is a triangle, so the complex is a closed surface. -/
theorem vertex_link : (∀ v, (univ.filter fun e => starCheck v e = 1).card = 3) ∧
    ∀ v e e', e ≠ e' → starCheck v e = 1 → starCheck v e' = 1 →
      (univ.filter fun f => faceCheck f e = 1 ∧ faceCheck f e' = 1).card = 1 := by
  refine ⟨by decide, ?_⟩
  intro v e e'
  fin_cases v <;> fin_cases e <;> fin_cases e' <;> decide

/-- Euler characteristic `4 - 6 + 3 = 1`, that of the projective plane. -/
theorem eulerChar : (4 : ℤ) - 6 + 3 = 1 := by norm_num

/-- The hemicube is connected: the only vanishing products of stars are trivial. -/
theorem vecMul_starCheck_eq_zero_iff : ∀ a : Fin 4 → F2, a ᵥ* starCheck = 0 ↔ a = 0 ∨ a = 1 := by
  decide

/-- Eq. (17.3) holds for the hemicube: the product of all three faces is the only relation. -/
theorem vecMul_faceCheck_eq_zero_iff : ∀ a : Fin 3 → F2, a ᵥ* faceCheck = 0 ↔ a = 0 ∨ a = 1 := by
  decide

/-- **Erratum (§17.1.4, p. 335).** The surface code of the hemicube, a cellulation of the
closed surface `ℝP²`, encodes exactly one logical qubit. A surface code on a manifold without
boundary need not encode an even number of qubits; orientability is needed
(`CombinatorialMap.even_numLogical`). -/
theorem numLogical_code : code.toStabCode.numLogical = 1 := by
  have h := CSSCode.numLogical_ofCheck_add starCheck faceCheck starCheck_mul_faceCheck_transpose
  rw [rank_eq_card_sub_one _ vecMul_starCheck_eq_zero_iff,
    rank_eq_card_sub_one _ vecMul_faceCheck_eq_zero_iff] at h
  simp only [Fintype.card_fin] at h
  change code.toStabCode.numLogical + (4 - 1) + (3 - 1) = 6 at h
  omega

theorem not_even_numLogical_code : ¬Even code.toStabCode.numLogical := by
  rw [numLogical_code]
  decide

theorem betti_one_complex : complex.betti 1 = 1 := by
  have h := complex.betti_succ_add_ranks 0
  change complex.betti 1 + starCheck.rank + faceCheckᵀ.rank = 6 at h
  rw [Matrix.rank_transpose, rank_eq_card_sub_one _ vecMul_starCheck_eq_zero_iff,
    rank_eq_card_sub_one _ vecMul_faceCheck_eq_zero_iff] at h
  simp only [Fintype.card_fin] at h
  omega

/-- The hemicube is not orientable: no combinatorial map has its cell counts, since the Euler
characteristic of a closed orientable surface is even. -/
theorem not_orientable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D) :
    ¬(Fintype.card M.Vertex = 4 ∧ Fintype.card M.Edge = 6 ∧ Fintype.card M.Face = 3) := by
  rintro ⟨hV, hE, hF⟩
  have h := M.even_eulerChar
  rw [CombinatorialMap.eulerChar, hV, hE, hF] at h
  exact absurd h (by decide)

end Hemicube

end SurfaceCode
