/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.BPT.TopologicalGatesTorus
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes
import FTQCLean.Codes.Quantum.Toric.Lattice

/-!
# Bravyi–König for the surface code and the toric code

Two instances of `BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_torus` with `D = 2`: the
logical gates of the rotated surface code (open boundaries) and of the toric code (periodic
boundaries) implemented by locality-preserving unitaries are Clifford gates. In both cases the
generators fit in `2 × 2` boxes and the distance grows linearly with the side, so the size
condition holds once the side exceeds a multiple of `ρ²`.

Source: S. Bravyi, R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609v1, Theorem 1 and the
toric-code example (the case `D = 2`: such gates are in the Clifford group).

## Main statements

* `BravyiKoenig.mem_clifford_of_isLocalityPreserving_rotatedSurfaceCode`
* `BravyiKoenig.mem_clifford_of_isLocalityPreserving_toricCode`
* `BravyiKoenig.isCycLocal_toric`: the toric code has range `2` on the torus.
-/

namespace BravyiKoenig

open Matrix Pauli Clifford ManyBody StabCode

/-- Grid distance below `w` gives cyclic distance below `w`: codes local on the open grid are
local on the torus (Bravyi–König, arXiv:1206.1609, Theorem 1). -/
theorem cycLt_of_lt {L w x y : ℕ} (h₁ : x < y + w) (h₂ : y < x + w) : CycLt L w x y :=
  Or.inl ⟨h₁, h₂⟩

/-- Grid distance at most `r` gives cyclic distance at most `r`. -/
theorem cycLe_of_le {L r x y : ℕ} (h₁ : x ≤ y + r) (h₂ : y ≤ x + r) : CycLe L r x y :=
  Or.inl ⟨h₁, h₂⟩

/-- The position of a qubit `(r, c)` of the `n × n` grid as a site of `(ℤ/n)^2`. -/
def gridPos {n : ℕ} (x : Fin n × Fin n) : Fin 2 → Fin n := ![x.1, x.2]

/-- One qubit of the grid sits at each site. -/
theorem card_filter_gridPos_le {n : ℕ} (x : Fin 2 → Fin n) :
    (Finset.univ.filter fun v : Fin n × Fin n => gridPos v = x).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have h := ha.trans hb.symm
  exact Prod.ext (by simpa [gridPos] using congrFun h 0) (by simpa [gridPos] using congrFun h 1)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Bravyi–König, Theorem 1, for the surface code.** For the rotated surface code of distance
`2m + 1` on the `(2m+1) × (2m+1)` grid (`rotatedSurfaceCode m`, generators in `2 × 2` boxes),
logical frames `L₁`, `L₂` with encoders `J₁`, `J₂`, and a unitary `U` preserving the code space
that is locality preserving with radius `ρ` for a graph whose edges join qubits at grid distance
at most one in each coordinate, the logical gate `J₂† U J₁` is a Clifford gate, provided
`(60 ρ + 28)^2 < 2m + 1`. A depth-`h` circuit of gates of range `r` has `ρ = h r`
(`isLocalityPreserving_circuit`). This is the instance `D = 2`, `w = 2` of
`mem_hierarchy_of_isLocalityPreserving_torus`.

**Local fix (asymptotic condition made explicit):** the source's "`L` large enough" is the
condition `(60 ρ + 28)^2 < 2m + 1` (`docs/paper-gaps/bk13_topological_gates.tex`). -/
theorem mem_clifford_of_isLocalityPreserving_rotatedSurfaceCode (m : ℕ)
    (L₁ L₂ : (rotatedSurfaceCode m).toStabCode.LogicalFrame κ) (z₁ : L₁.ZeroState)
    (z₂ : L₂.ZeroState) {Γ : SimpleGraph (Fin (2 * m + 1) × Fin (2 * m + 1))}
    (hΓ : ∀ u v, Γ.Adj u v → (u.1 : ℕ) ≤ v.1 + 1 ∧ (v.1 : ℕ) ≤ u.1 + 1 ∧
      (u.2 : ℕ) ≤ v.2 + 1 ∧ (v.2 : ℕ) ≤ u.2 + 1)
    {U : Matrix ((Fin (2 * m + 1) × Fin (2 * m + 1)) → F2)
      ((Fin (2 * m + 1) × Fin (2 * m + 1)) → F2) ℂ}
    (hU : U ∈ unitaryGroup ((Fin (2 * m + 1) × Fin (2 * m + 1)) → F2) ℂ)
    (hmor : U * (rotatedSurfaceCode m).toStabCode.projector * Uᴴ =
      (rotatedSurfaceCode m).toStabCode.projector)
    {ρ : ℕ} (hloc : IsLocalityPreserving Γ U ρ) (hsize : (60 * ρ + 28) ^ 2 < 2 * m + 1) :
    (⟨(L₂.encoderMatrix z₂)ᴴ * U * L₁.encoderMatrix z₁,
        logical_mem_unitaryGroup (L₁.conjTranspose_encoderMatrix_mul_self z₁)
          (L₂.conjTranspose_encoderMatrix_mul_self z₂) hU
          (by rw [← L₁.projector_eq z₁, ← L₂.projector_eq z₂]; exact hmor)⟩ :
      Matrix.unitaryGroup (κ → F2) ℂ) ∈ Clifford κ := by
  obtain ⟨G, hG, hbox⟩ := rotatedSurfaceCode_isLocal2D m
  have hGs : (rotatedSurfaceCode m).toStabCode.IsGeneratedBy (fun g : G => g.val) := by
    unfold IsGeneratedBy
    rw [Subtype.range_coe]
    exact hG
  have hlocG : IsCycLocal gridPos (fun g : G => g.val) 2 := by
    intro a u hu v hv i
    have h₁ := hbox a.val a.property u hu v hv
    have h₂ := hbox a.val a.property v hv u hu
    fin_cases i
    · exact cycLt_of_lt (by simpa [gridPos] using h₁.1) (by simpa [gridPos] using h₂.1)
    · exact cycLt_of_lt (by simpa [gridPos] using h₁.2) (by simpa [gridPos] using h₂.2)
  have hd : (rotatedSurfaceCode m).toStabCode.DistGE (2 * m + 1) :=
    le_distance_iff.1 (by rw [rotatedSurfaceCode_distance]; rfl)
  rw [← mem_hierarchy_two_iff]
  refine mem_hierarchy_of_isLocalityPreserving_torus gridPos card_filter_gridPos_le hGs hGs
    hlocG hlocG (by norm_num) hd hd L₁ L₂ z₁ z₂ (fun u v huv i => ?_) hU hmor hloc (by norm_num) ?_
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hΓ u v huv
    fin_cases i
    · exact cycLe_of_le (by simpa [gridPos] using h₁) (by simpa [gridPos] using h₂)
    · exact cycLe_of_le (by simpa [gridPos] using h₃) (by simpa [gridPos] using h₄)
  · convert hsize using 1
    norm_num
    ring


open ToricLattice

/-- `a` and `a + 1` in `ℤ/L` are at cyclic distance at most one. -/
theorem cycLe_val_add_one {L : ℕ} [NeZero L] (a : ZMod L) : CycLe L 1 a.val (a + 1).val := by
  have hx := ZMod.val_lt a
  have hL := NeZero.pos L
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  unfold CycLe
  rcases Nat.lt_or_ge 1 L with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    rcases Nat.lt_or_ge (a.val + 1) L with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · rw [show a.val + 1 = L by omega, Nat.mod_self]
      omega
  · have hL1 : L = 1 := by omega
    subst hL1
    simp only [Nat.mod_self, add_zero, Nat.mod_one]
    omega

/-- Equal or neighbouring elements of `ℤ/L` are at cyclic distance at most one. -/
theorem cycLe_val_of_rel {L : ℕ} [NeZero L] {a b : ZMod L} (h : a = b ∨ a + 1 = b ∨ b + 1 = a) :
    CycLe L 1 a.val b.val := by
  rcases h with rfl | rfl | rfl
  · exact cycLe_of_le (by omega) (by omega)
  · exact cycLe_val_add_one a
  · have := cycLe_val_add_one b
    unfold CycLe at this ⊢
    omega

/-- Cyclic distance at most one is cyclic distance below two. -/
theorem cycLt_two_of_cycLe_one {L x y : ℕ} (h : CycLe L 1 x y) : CycLt L 2 x y := by
  unfold CycLe CycLt at *
  omega

/-- The position of an edge of the `L × L` torus (`ToricLattice.Edge L`): the vertex `(i, j)` it
starts from, as a site of `(ℤ/L)^2`; two edges sit at each vertex. -/
def edgePos {L : ℕ} [NeZero L] (e : Edge L) : Fin 2 → Fin L :=
  ![⟨(e.elim id id).1.val, ZMod.val_lt _⟩, ⟨(e.elim id id).2.val, ZMod.val_lt _⟩]

/-- At most two edges of the torus sit at each vertex. -/
theorem card_filter_edgePos_le {L : ℕ} [NeZero L] (x : Fin 2 → Fin L) :
    (Finset.univ.filter fun e : Edge L => edgePos e = x).card ≤ 2 := by
  have key : ∀ a b : ZMod L × ZMod L, edgePos (Sum.inl a) = edgePos (Sum.inr b) ∨
      edgePos (Sum.inl a) = edgePos (Sum.inl b) ∨ edgePos (Sum.inr a) = edgePos (Sum.inr b) →
      a = b := by
    intro a b h
    have h' : ![(⟨a.1.val, ZMod.val_lt _⟩ : Fin L), ⟨a.2.val, ZMod.val_lt _⟩] =
        ![⟨b.1.val, ZMod.val_lt _⟩, ⟨b.2.val, ZMod.val_lt _⟩] := by
      rcases h with h | h | h <;> simpa [edgePos] using h
    have h0 := congrArg Fin.val (congrFun h' 0)
    have h1 := congrArg Fin.val (congrFun h' 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (ZMod.val_injective L h0) (ZMod.val_injective L h1)
  calc (Finset.univ.filter fun e : Edge L => edgePos e = x).card
      ≤ (Finset.univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.isLeft)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro e he e' he' hee
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        have hp := he.trans he'.symm
        rcases e with a | a <;> rcases e' with b | b <;> simp at hee
        · rw [key a b (Or.inr (Or.inl hp))]
        · rw [key a b (Or.inr (Or.inr hp))]
    _ = 2 := rfl


/-- Two elements of `ℤ/L`, each equal to `c` or to `c - 1`, are equal or neighbours. -/
theorem rel_of_near {L : ℕ} {a b c : ZMod L} (ha : a = c ∨ a + 1 = c) (hb : b = c ∨ b + 1 = c) :
    a = b ∨ a + 1 = b ∨ b + 1 = a := by
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl (add_right_cancel h.symm)

/-- The vertex `c` such that every edge of the check `k` of the toric code starts at `c`,
`c - e₁` or `c - e₂` (the vertex of a star, the corner `p + (1, 1)` of a plaquette `p`). -/
def toricCentre {L : ℕ} : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) → ZMod L × ZMod L :=
  Sum.elim id fun p => (p.1 + 1, p.2 + 1)

/-- Every edge in the support of a star or plaquette check of the toric code
(Trivedi, NAT3045 (2026), Part 2, Definition 4.1) starts at distance at most one, coordinatewise
and downwards, from the vertex `toricCentre k`. -/
theorem near_of_mem_support_toric {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (k : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) {e : Edge L}
    (he : e ∈ (CSSCode.checkGenerators (starCheck L) (plaquetteCheck L) k).support) :
    ((e.elim id id).1 = (toricCentre k).1 ∨ (e.elim id id).1 + 1 = (toricCentre k).1) ∧
      ((e.elim id id).2 = (toricCentre k).2 ∨ (e.elim id id).2 + 1 = (toricCentre k).2) := by
  rcases k with v | p
  · simp only [CSSCode.checkGenerators_inl, GenPauli.mem_support, GenPauli.ofX_x,
      GenPauli.ofX_z, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Matrix.row_apply] at he
    rcases e with b | b
    · rw [starCheck_apply_inl hL] at he
      have hb : b = v ∨ b = (v.1 - 1, v.2) := by by_contra h; exact he (ite_eq_right h)
      rcases hb with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (sub_add_cancel _ _), Or.inl rfl⟩
    · rw [starCheck_apply_inr hL] at he
      have hb : b = v ∨ b = (v.1, v.2 - 1) := by by_contra h; exact he (ite_eq_right h)
      rcases hb with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (sub_add_cancel _ _)⟩
  · simp only [CSSCode.checkGenerators_inr, GenPauli.mem_support, GenPauli.ofZ_x,
      GenPauli.ofZ_z, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Matrix.row_apply] at he
    rcases e with b | b
    · rw [plaquetteCheck_apply_inl hL] at he
      have hb : b = p ∨ b = (p.1, p.2 + 1) := by by_contra h; exact he (ite_eq_right h)
      rcases hb with rfl | rfl
      · exact ⟨Or.inr rfl, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · rw [plaquetteCheck_apply_inr hL] at he
      have hb : b = p ∨ b = (p.1 + 1, p.2) := by by_contra h; exact he (ite_eq_right h)
      rcases hb with rfl | rfl
      · exact ⟨Or.inr rfl, Or.inr rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- The star and plaquette checks of the toric code have range `2` on the torus
(Bravyi–König, arXiv:1206.1609, the toric-code example: a topological stabilizer code). -/
theorem isCycLocal_toric {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    IsCycLocal edgePos (CSSCode.checkGenerators (starCheck L) (plaquetteCheck L)) 2 := by
  intro k u hu v hv i
  have hu' := near_of_mem_support_toric hL k hu
  have hv' := near_of_mem_support_toric hL k hv
  fin_cases i
  · exact cycLt_two_of_cycLe_one (cycLe_val_of_rel (rel_of_near hu'.1 hv'.1))
  · exact cycLt_two_of_cycLe_one (cycLe_val_of_rel (rel_of_near hu'.2 hv'.2))


/-- **Bravyi–König, Theorem 1, for the toric code** (the source's example: locality-preserving
logical gates of the toric code are Clifford gates). For the toric code on the `L × L` torus
(`ToricLattice.toricLatticeCode`, qubits on the edges, distance `L`), logical frames `L₁`, `L₂`
with encoders `J₁`, `J₂`, and a unitary `U` preserving the code space that is locality preserving
with radius `ρ` for a graph whose edges join edges of the torus starting at vertices at cyclic
distance at most one in each coordinate, the logical gate `J₂† U J₁` is a Clifford gate,
provided `2 (60 ρ + 28)^2 < L`. This is the instance `D = 2`, `w = 2`, `μ = 2` of
`mem_hierarchy_of_isLocalityPreserving_torus`.

**Local fix (asymptotic condition made explicit):** the source's "`L` large enough" is the
condition `2 (60 ρ + 28)^2 < L` (`docs/paper-gaps/bk13_topological_gates.tex`). -/
theorem mem_clifford_of_isLocalityPreserving_toricCode {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (L₁ L₂ : (toricLatticeCode L hL).toStabCode.LogicalFrame κ) (z₁ : L₁.ZeroState)
    (z₂ : L₂.ZeroState) {Γ : SimpleGraph (Edge L)}
    (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (edgePos u i) (edgePos v i))
    {U : Matrix (Edge L → F2) (Edge L → F2) ℂ} (hU : U ∈ unitaryGroup (Edge L → F2) ℂ)
    (hmor : U * (toricLatticeCode L hL).toStabCode.projector * Uᴴ =
      (toricLatticeCode L hL).toStabCode.projector)
    {ρ : ℕ} (hloc : IsLocalityPreserving Γ U ρ) (hsize : 2 * (60 * ρ + 28) ^ 2 < L) :
    (⟨(L₂.encoderMatrix z₂)ᴴ * U * L₁.encoderMatrix z₁,
        logical_mem_unitaryGroup (L₁.conjTranspose_encoderMatrix_mul_self z₁)
          (L₂.conjTranspose_encoderMatrix_mul_self z₂) hU
          (by rw [← L₁.projector_eq z₁, ← L₂.projector_eq z₂]; exact hmor)⟩ :
      Matrix.unitaryGroup (κ → F2) ℂ) ∈ Clifford κ := by
  have hGs := CSSCode.ofCheck_isGeneratedBy (starCheck L) (plaquetteCheck L)
    (starCheck_mul_plaquetteCheck_transpose hL)
  have hd : (toricLatticeCode L hL).toStabCode.DistGE L :=
    le_distance_iff.1 (by rw [distance_toricLatticeCode])
  rw [← mem_hierarchy_two_iff]
  refine mem_hierarchy_of_isLocalityPreserving_torus edgePos card_filter_edgePos_le hGs hGs
    (isCycLocal_toric hL) (isCycLocal_toric hL) (by norm_num) hd hd L₁ L₂ z₁ z₂ hΓ hU hmor hloc
    (by norm_num) ?_
  convert hsize using 1
  norm_num
  ring

end BravyiKoenig
