/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDual

/-!
# Defects, braiding, the Hamiltonian and the Hadamard symmetry of the toric code

This file adds the physical picture of §17.1.3, the transversal Hadamard of §17.3.1, the
preparation of §17.3.2 and the likelihood weights of §17.2.3 to the toric-code geometry of
`FTQCLean.Codes.Quantum.ToricGeometry` and `FTQCLean.Codes.Quantum.ToricDual`.

## Main results

* `mulVec_stabilizer_sign`: a stabilizer element acting on `E |ψ⟩`, for `|ψ⟩` in the code
  space, gives the commutation sign of the stabilizer with `E`.
* `faceBoundary_dotProduct`, `starChain_dotProduct`: the boundary maps are adjoint, so a
  closed `Z` loop enclosing the faces `F` meets an `X` error in as many qubits, mod two, as
  there are dual defects inside `F`.
* `braiding_primal_around_dual`, `braiding_dual_around_primal`, `braiding_same_type`:
  moving a primal defect around a contractible loop multiplies the state by `-1` to the
  number of dual defects enclosed, and symmetrically. A defect circling defects of its own
  type gives no phase (§17.1.3).
* `hamiltonian_mulVec`: for the Hamiltonian of Eq. (17.5), the state `X^x Z^z |ψ⟩` is an
  eigenvector whose energy is the number of defects, primal plus dual.
* `card_defects_single_edge`: a single-qubit `Z` creates a pair of primal defects, moves a
  defect, or annihilates a pair, so the number of defects changes by `+2`, `0` or `-2`.
* `diagShift`, `shiftChain_mem_C_Z_iff`, `shiftChain_mem_C_X_iff`: the diagonal shift of
  Figure 17.19 carries stars onto faces and faces onto stars. So transversal Hadamard
  followed by this permutation of qubits preserves the stabilizer.
* `hadamardShift_logicalZ`, `hadamardShift_logicalX`: its logical action exchanges the
  windings, `Z̄^w ↦ X̄^{w.swap}` and `X̄^x ↦ Z̄^{x.swap}`, that is `SWAP₁₂ (H̄ ⊗ H̄)`.
* `prepare_zero_any_pairing`: when `|0̄ 0̄⟩` is prepared by measuring the stars on `|0…0⟩`,
  any pairing of the primal defects gives a correction that restores `|0̄ 0̄⟩` exactly.
* `faultProb_eq`, `faultProb_le_iff`: Eqs. (17.11)–(17.12). With independent data and
  syndrome faults, maximum likelihood is minimum total log-odds weight.
  `book_eq17_11_constant_wrong` shows that the constant printed in Eqs. (17.11) and (17.13),
  `p^{nT} q^{n'(T-1)}`, must be `(1-p)^{nT} (1-q)^{n'(T-1)}`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.1.3 (Eq. (17.5), defects and anyons), §17.2.3 (Eqs. (17.11)–(17.13)), §17.3.1
(Figure 17.19) and §17.3.2.
-/

open Matrix

namespace Toric

variable {L : ℕ}

section Sign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Pauli operator fixing `|ψ⟩` acts on `E |ψ⟩` by the commutation sign of the two
Pauli operators. -/
theorem mulVec_stabilizer_sign {S E : Pauli ι} {ψ : (ι → F2) → ℂ}
    (hS : Pauli.toMatrix S *ᵥ ψ = ψ) :
    Pauli.toMatrix S *ᵥ (Pauli.toMatrix E *ᵥ ψ) =
      ((-1 : ℂ) ^ (Symp.form S.toSymp E.toSymp).val) • (Pauli.toMatrix E *ᵥ ψ) := by
  rcases F2.eq_zero_or_eq_one (Symp.form S.toSymp E.toSymp) with h | h
  · rw [mulVec_mulVec, Pauli.toMatrix_mul_eq_iff.mpr h, ← mulVec_mulVec, hS, h]
    simp
  · rw [mulVec_mulVec, Pauli.toMatrix_mul_eq_neg_iff.mpr h, neg_mulVec, ← mulVec_mulVec, hS, h]
    simp [show (1 : F2).val = 1 from rfl]

omit [DecidableEq ι] in
theorem form_ofZ_ofX (z x : ι → F2) :
    Symp.form (Pauli.ofZ z : Pauli ι).toSymp (Pauli.ofX x : Pauli ι).toSymp = z ⬝ᵥ x := by
  simp [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX]

omit [DecidableEq ι] in
theorem form_ofX_ofZ (x z : ι → F2) :
    Symp.form (Pauli.ofX x : Pauli ι).toSymp (Pauli.ofZ z : Pauli ι).toSymp = x ⬝ᵥ z := by
  simp [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX]

end Sign

/-! ### Adjoint boundary maps -/

/-- The `X` chain of a set `a` of stars (vertex operators). -/
def starChain (hL : 2 ≤ L) (a : Site L → F2) : Edge L → F2 :=
  a ᵥ* hgpHX (ringRepCheck L hL) (ringRepCheck L hL)

theorem starChain_mem (hL : 2 ≤ L) (a : Site L → F2) : starChain hL a ∈ (toricCode L hL).C_X :=
  LinearCode.mem_ofGenerator.mpr ⟨a, rfl⟩

theorem faceBoundary_mem (hL : 2 ≤ L) (a : Site L → F2) :
    faceBoundary a ∈ (toricCode L hL).C_Z :=
  (mem_zStabilizers_iff hL _).mpr ⟨a, rfl⟩

/-- The intersection number of the boundary of a set of faces with an `X` chain is the
number of dual defects of the chain inside those faces, mod two. -/
theorem faceBoundary_dotProduct (hL : 2 ≤ L) (a : Site L → F2) (x : Edge L → F2) :
    faceBoundary a ⬝ᵥ x = a ⬝ᵥ plaquetteBoundary x := by
  rw [← vecMul_checks_eq_faceBoundary hL, ← zChecks_mulVec_eq_plaquetteBoundary hL,
    dotProduct_mulVec]

/-- The intersection number of a product of stars with a `Z` chain is the number of primal
defects of the chain at those stars, mod two. -/
theorem starChain_dotProduct (hL : 2 ≤ L) (a : Site L → F2) (z : Edge L → F2) :
    starChain hL a ⬝ᵥ z = a ⬝ᵥ boundary z := by
  rw [starChain, ← checks_mulVec_eq_boundary hL, dotProduct_mulVec]

/-! ### Braiding (§17.1.3) -/

/-- **A primal defect circling dual defects.** Transporting a primal defect around the
boundary of the faces `a` applies `Z` on that closed loop. On a state `X^x |ψ⟩` with `|ψ⟩`
in the code space it multiplies by `-1` to the number of dual defects of `x` enclosed. -/
theorem braiding_primal_around_dual (hL : 2 ≤ L) (a : Site L → F2) (x : Edge L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ (faceBoundary a)) *ᵥ (Pauli.toMatrix (Pauli.ofX x) *ᵥ ψ) =
      ((-1 : ℂ) ^ (a ⬝ᵥ plaquetteBoundary x).val) • (Pauli.toMatrix (Pauli.ofX x) *ᵥ ψ) := by
  rw [mulVec_stabilizer_sign (StabCode.mem_codeSpace.mp hψ _
      (CSSCode.ofZ_mem_toStabCode (faceBoundary_mem hL a))),
    form_ofZ_ofX, faceBoundary_dotProduct hL]

/-- **A dual defect circling primal defects.** Applying `X` on the coboundary of the stars
`a` to `Z^z |ψ⟩` multiplies by `-1` to the number of primal defects of `z` at those stars. -/
theorem braiding_dual_around_primal (hL : 2 ≤ L) (a : Site L → F2) (z : Edge L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofX (starChain hL a)) *ᵥ (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) =
      ((-1 : ℂ) ^ (a ⬝ᵥ boundary z).val) • (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) := by
  rw [mulVec_stabilizer_sign (StabCode.mem_codeSpace.mp hψ _
      (CSSCode.ofX_mem_toStabCode (starChain_mem hL a))),
    form_ofX_ofZ, starChain_dotProduct hL]

/-- A primal defect circling primal defects picks up no phase. -/
theorem braiding_same_type (hL : 2 ≤ L) (a : Site L → F2) (z : Edge L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ (faceBoundary a)) *ᵥ (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ := by
  rw [mulVec_stabilizer_sign (StabCode.mem_codeSpace.mp hψ _
      (CSSCode.ofZ_mem_toStabCode (faceBoundary_mem hL a)))]
  simp [GenPauli.toSymp_ofZ]

/-- A single dual defect inside a single face is detected with phase `-1`: the plaquette
operator itself anticommutes with an `X` error creating a dual defect there. -/
theorem braiding_single_face (hL : 2 ≤ L) (f : Site L) (x : Edge L → F2)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (hx : plaquetteBoundary x f = 1) :
    Pauli.toMatrix (Pauli.ofZ (faceBoundary (Pi.single f 1))) *ᵥ
        (Pauli.toMatrix (Pauli.ofX x) *ᵥ ψ) = -(Pauli.toMatrix (Pauli.ofX x) *ᵥ ψ) := by
  rw [braiding_primal_around_dual hL _ x hψ, single_one_dotProduct, hx]
  simp [show (1 : F2).val = 1 from rfl]

/-! ### The Hamiltonian of Eq. (17.5) -/

/-- **Eq. (17.5).** `H = ½ ∑_f (I - Z_f) + ½ ∑_v (I - X_v)`, summed over *all* faces and
vertices. -/
noncomputable def hamiltonian (hL : 2 ≤ L) : Matrix (Edge L → F2) (Edge L → F2) ℂ :=
  ∑ f : Site L, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (Pauli.ofZ (faceBoundary (Pi.single f 1)))) +
    ∑ v : Site L, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (Pauli.ofX (starChain hL (Pi.single v 1))))

private theorem half_sub_sign {ι : Type*} (c : F2) (φ : ι → ℂ) :
    (1 / 2 : ℂ) • (φ - ((-1 : ℂ) ^ c.val) • φ) = (c.val : ℂ) • φ := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · ext t
    simp [show (1 : F2).val = 1 from rfl]
    ring

private theorem sum_val_eq_hammingNorm {α : Type*} [Fintype α] (p : α → F2) :
    ∑ i, ((p i).val : ℂ) = (hammingNorm p : ℂ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (p i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- **Energy equals the number of defects (§17.1.3).** For `|ψ⟩` in the code space and
any `X` chain `x` and `Z` chain `z`, the state `X^x Z^z |ψ⟩` is an eigenvector of the
Hamiltonian (17.5) with eigenvalue the number of dual defects of `x` plus the number of
primal defects of `z`. -/
theorem hamiltonian_mulVec (hL : 2 ≤ L) (x z : Edge L → F2) {ψ : (Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    hamiltonian hL *ᵥ (Pauli.toMatrix (Pauli.ofX x * Pauli.ofZ z) *ᵥ ψ) =
      ((hammingNorm (plaquetteBoundary x) + hammingNorm (boundary z) : ℕ) : ℂ) •
        (Pauli.toMatrix (Pauli.ofX x * Pauli.ofZ z) *ᵥ ψ) := by
  set E : Pauli (Edge L) := Pauli.ofX x * Pauli.ofZ z
  set φ := Pauli.toMatrix E *ᵥ ψ
  have hface : ∀ f : Site L, Pauli.toMatrix (Pauli.ofZ (faceBoundary (Pi.single f 1))) *ᵥ φ =
      ((-1 : ℂ) ^ (plaquetteBoundary x f).val) • φ := by
    intro f
    rw [mulVec_stabilizer_sign (StabCode.mem_codeSpace.mp hψ _
      (CSSCode.ofZ_mem_toStabCode (faceBoundary_mem hL _)))]
    congr 3
    simp only [E, GenPauli.toSymp_mul, map_add, form_ofZ_ofX]
    rw [faceBoundary_dotProduct hL, single_one_dotProduct]
    simp [GenPauli.toSymp_ofZ]
  have hstar : ∀ v : Site L, Pauli.toMatrix (Pauli.ofX (starChain hL (Pi.single v 1))) *ᵥ φ =
      ((-1 : ℂ) ^ (boundary z v).val) • φ := by
    intro v
    rw [mulVec_stabilizer_sign (StabCode.mem_codeSpace.mp hψ _
      (CSSCode.ofX_mem_toStabCode (starChain_mem hL _)))]
    congr 3
    simp only [E, GenPauli.toSymp_mul, map_add, form_ofX_ofZ]
    rw [starChain_dotProduct hL, single_one_dotProduct]
    simp [GenPauli.toSymp_ofX]
  rw [hamiltonian, add_mulVec, sum_mulVec, sum_mulVec]
  simp only [smul_mulVec, sub_mulVec, one_mulVec, hface, hstar, half_sub_sign]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, sum_val_eq_hammingNorm,
    sum_val_eq_hammingNorm, Nat.cast_add]

/-! ### Creating, moving and annihilating defects -/

private theorem rotate_val (i : Fin L) : (finRotate L i).val = (i.val + 1) % L := by
  have := i.neZero
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.add_mod_mod]

private theorem rotate_ne (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have h := congrArg Fin.val heq
  rw [rotate_val] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

private theorem rotate_symm_ne (hL : 2 ≤ L) (i : Fin L) : (finRotate L).symm i ≠ i := by
  intro h
  apply rotate_ne hL i
  conv_lhs => rw [← h]
  exact (finRotate L).apply_symm_apply i

theorem edgeEnds_ne (hL : 2 ≤ L) (q : Edge L) : (edgeEnds q).1 ≠ (edgeEnds q).2 := by
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [edgeEnds, ne_eq, Prod.mk.injEq, and_true]
    exact rotate_symm_ne hL i
  · simp only [edgeEnds, ne_eq, Prod.mk.injEq, true_and]
    intro h
    exact rotate_ne hL j h.symm

/-- Toggling one entry of a binary vector changes its weight by `+1` or `-1`. -/
theorem hammingNorm_add_single {α : Type*} [Fintype α] [DecidableEq α] (s : α → F2) (u : α) :
    (hammingNorm (s + Pi.single u 1) : ℤ) = hammingNorm s + if s u = 0 then 1 else -1 := by
  classical
  simp only [hammingNorm]
  by_cases hu : s u = 0
  · have : (Finset.univ.filter fun i => (s + Pi.single u 1 : α → F2) i ≠ 0) =
        insert u (Finset.univ.filter fun i => s i ≠ 0) := by
      ext i
      by_cases hi : i = u
      · subst hi; simp [hu]
      · simp [hi]
    rw [this, Finset.card_insert_of_notMem (by simp [hu])]
    simp only [hu, ite_true]
    push_cast
    ring
  · have hu1 : s u = 1 := F2.eq_one_of_ne_zero hu
    have : (Finset.univ.filter fun i => (s + Pi.single u 1 : α → F2) i ≠ 0) =
        (Finset.univ.filter fun i => s i ≠ 0).erase u := by
      ext i
      by_cases hi : i = u
      · subst hi; simp [hu1, F2.add_self]
      · simp [Pi.single_apply, hi]
    rw [this, Finset.card_erase_of_mem (by simp [hu]),
      Nat.cast_sub (Finset.card_pos.mpr ⟨u, by simp [hu]⟩)]
    simp only [hu, ite_false]
    push_cast
    ring

/-- **Pair creation, transport and annihilation (§17.1.3).** A single-qubit `Z` on the edge
`q` toggles the primal defects at its two ends, so the number of primal defects changes by
`+1` or `-1` at each end: `+2` (pair creation), `0` (a defect moves) or `-2` (two defects
annihilate). -/
theorem card_defects_single_edge (hL : 2 ≤ L) (e : Edge L → F2) (q : Edge L) :
    (hammingNorm (boundary (e + Pi.single q 1)) : ℤ) = hammingNorm (boundary e) +
      (if boundary e (edgeEnds q).1 = 0 then 1 else -1) +
      (if boundary e (edgeEnds q).2 = 0 then 1 else -1) := by
  have hne := edgeEnds_ne hL q
  rw [map_add, boundary_single_edge, pairSyndrome, ← add_assoc, hammingNorm_add_single,
    hammingNorm_add_single]
  simp only [Pi.add_apply, Pi.single_apply, Ne.symm hne, ite_false, add_zero]

/-- The number of primal defects changes by `-2`, `0` or `2` under a single `Z`. -/
theorem card_defects_single_edge_cases (hL : 2 ≤ L) (e : Edge L → F2) (q : Edge L) :
    (hammingNorm (boundary (e + Pi.single q 1)) : ℤ) - hammingNorm (boundary e) ∈
      ({-2, 0, 2} : Set ℤ) := by
  rw [card_defects_single_edge hL]
  split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega

/-! ### §17.3.1: transversal Hadamard composed with a diagonal shift -/

/-- **The diagonal shift of Figure 17.19.** A horizontal edge moves to the vertical edge
above and to its left, and a vertical edge to the horizontal edge above and to its left:
`(i, j)ₕ ↦ (i - 1, j)ᵥ` and `(i, j)ᵥ ↦ (i, j + 1)ₕ` in the edge labels of `Edge L`. -/
def diagShift : Edge L ≃ Edge L where
  toFun
    | .inl (i, j) => .inr ((finRotate L).symm i, j)
    | .inr (i, j) => .inl (i, finRotate L j)
  invFun
    | .inl (i, j) => .inr (i, (finRotate L).symm j)
    | .inr (i, j) => .inl (finRotate L i, j)
  left_inv q := by
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · exact congrArg Sum.inl (Prod.ext ((finRotate L).apply_symm_apply i) rfl)
    · exact congrArg Sum.inr (Prod.ext rfl ((finRotate L).symm_apply_apply j))
  right_inv q := by
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · exact congrArg Sum.inl (Prod.ext rfl ((finRotate L).apply_symm_apply j))
    · exact congrArg Sum.inr (Prod.ext ((finRotate L).symm_apply_apply i) rfl)

@[simp] theorem diagShift_symm_inl (i j : Fin L) :
    diagShift.symm (.inl (i, j) : Edge L) = .inr (i, (finRotate L).symm j) := rfl

@[simp] theorem diagShift_symm_inr (i j : Fin L) :
    diagShift.symm (.inr (i, j) : Edge L) = .inl (finRotate L i, j) := rfl

/-- Move the content of every qubit `q` to `diagShift q`. -/
def shiftChain (e : Edge L → F2) : Edge L → F2 := e ∘ diagShift.symm

theorem shiftChain_injective : Function.Injective (shiftChain : (Edge L → F2) → _) :=
  fun e f h => by
    funext q
    simpa [shiftChain] using congrFun h (diagShift q)

@[simp] theorem shiftChain_inl (e : Edge L → F2) (i j : Fin L) :
    shiftChain e (.inl (i, j)) = e (.inr (i, (finRotate L).symm j)) := rfl

@[simp] theorem shiftChain_inr (e : Edge L → F2) (i j : Fin L) :
    shiftChain e (.inr (i, j)) = e (.inl (finRotate L i, j)) := rfl

/-- The star chain in coordinates: an edge lies in the coboundary of the stars `a` when an
odd number of its two ends are in `a`. -/
theorem starChain_apply (hL : 2 ≤ L) (a : Site L → F2) (q : Edge L) :
    starChain hL a q = a (edgeEnds q).2 + a (edgeEnds q).1 := by
  rw [starChain, vecMul_xChecks_eq_dualFaceBoundary hL]
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · rfl
  · exact add_comm _ _

/-- **Stars go to faces.** The diagonal shift carries the star of each vertex `v` onto the
boundary of the face `v`; hence it carries every `X` stabilizer onto a `Z` stabilizer. -/
theorem shiftChain_starChain (hL : 2 ≤ L) (a : Site L → F2) :
    shiftChain (starChain hL a) = faceBoundary a := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · rw [shiftChain_inl, starChain_apply]
    simp only [edgeEnds, Equiv.apply_symm_apply, faceBoundary]
  · rw [shiftChain_inr, starChain_apply]
    simp only [edgeEnds, Equiv.symm_apply_apply, faceBoundary]
    exact add_comm _ _

/-- **Faces go to stars.** The diagonal shift carries the boundary of the face `(i, j)` onto
the star of the vertex `(i - 1, j + 1)`. -/
theorem shiftChain_faceBoundary (hL : 2 ≤ L) (a : Site L → F2) :
    shiftChain (faceBoundary a) =
      starChain hL (fun v => a (finRotate L v.1, (finRotate L).symm v.2)) := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · rw [shiftChain_inl, starChain_apply]
    simp only [edgeEnds, Equiv.apply_symm_apply, faceBoundary]
    exact add_comm _ _
  · rw [shiftChain_inr, starChain_apply]
    simp only [edgeEnds, Equiv.symm_apply_apply, faceBoundary]

/-- `X` stabilizers of the toric code are exactly the chains shifted onto `Z` stabilizers. -/
theorem shiftChain_mem_C_Z_iff (hL : 2 ≤ L) (e : Edge L → F2) :
    shiftChain e ∈ (toricCode L hL).C_Z ↔ e ∈ (toricCode L hL).C_X := by
  rw [mem_zStabilizers_iff hL]
  constructor
  · rintro ⟨a, ha⟩
    rw [← shiftChain_starChain hL] at ha
    exact shiftChain_injective ha ▸ starChain_mem hL a
  · intro he
    obtain ⟨a, rfl⟩ := LinearCode.mem_ofGenerator.mp he
    exact ⟨a, (shiftChain_starChain hL a).symm⟩

/-- `Z` stabilizers of the toric code are exactly the chains shifted onto `X` stabilizers. -/
theorem shiftChain_mem_C_X_iff (hL : 2 ≤ L) (e : Edge L → F2) :
    shiftChain e ∈ (toricCode L hL).C_X ↔ e ∈ (toricCode L hL).C_Z := by
  rw [mem_zStabilizers_iff hL]
  constructor
  · intro he
    obtain ⟨b, hb⟩ := LinearCode.mem_ofGenerator.mp he
    refine ⟨fun v => b ((finRotate L).symm v.1, finRotate L v.2), shiftChain_injective ?_⟩
    rw [shiftChain_faceBoundary hL]
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact hb
  · rintro ⟨a, rfl⟩
    rw [shiftChain_faceBoundary hL]
    exact starChain_mem hL _

/-- The plaquette syndrome of a shifted chain is the vertex syndrome of the chain. -/
theorem plaquetteBoundary_shiftChain (e : Edge L → F2) :
    plaquetteBoundary (shiftChain e) = boundary e := by
  funext ⟨i, j⟩
  rw [plaquetteBoundary_apply]
  simp only [shiftChain_inl, shiftChain_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  change _ = e (.inl (i, j)) + e (.inl (finRotate L i, j)) +
    (e (.inr (i, j)) + e (.inr (i, (finRotate L).symm j)))
  abel

/-- The vertex syndrome of a shifted chain is the plaquette syndrome of the chain, read at
the face `(i + 1, j - 1)`. -/
theorem boundary_shiftChain (e : Edge L → F2) (v : Site L) :
    boundary (shiftChain e) v =
      plaquetteBoundary e (finRotate L v.1, (finRotate L).symm v.2) := by
  obtain ⟨i, j⟩ := v
  rw [plaquetteBoundary_apply]
  change shiftChain e (.inl (i, j)) + shiftChain e (.inl (finRotate L i, j)) +
    (shiftChain e (.inr (i, j)) + shiftChain e (.inr (i, (finRotate L).symm j))) = _
  simp only [shiftChain_inl, shiftChain_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  abel

/-- The dual winding of a shifted chain is the swapped winding of the chain. -/
theorem dualWinding_shiftChain (cut : Site L) (e : Edge L → F2) :
    dualWinding cut (shiftChain e) =
      (winding (finRotate L cut.1, (finRotate L).symm cut.2) e).swap := rfl

/-- The winding of a shifted chain is the swapped dual winding of the chain. -/
theorem winding_shiftChain (cut : Site L) (e : Edge L → F2) :
    winding cut (shiftChain e) = (dualWinding cut e).swap := by
  ext
  · change ∑ j, e (.inr (cut.1, (finRotate L).symm j)) = ∑ i, e (.inr (cut.1, i))
    exact Equiv.sum_comp (finRotate L).symm fun i => e (.inr (cut.1, i))
  · change ∑ i, e (.inl (finRotate L i, cut.2)) = ∑ j, e (.inl (j, cut.2))
    exact Equiv.sum_comp (finRotate L) fun i => e (.inl (i, cut.2))

/-- **The logical action of transversal Hadamard plus the diagonal shift (§17.3.1).** After
`H^{⊗n}` the `Z`-type representative of `Z̄^w` becomes an `X`-type chain. Shifted, it is
equivalent modulo `X` stabilizers to the `X`-type representative of `X̄^{w.swap}`: the two
encoded qubits are exchanged. -/
theorem hadamardShift_logicalZ (hL : 2 ≤ L) (b c : Site L) (w : F2 × F2) :
    shiftChain (loops b w) + dualLoops c w.swap ∈ (toricCode L hL).C_X := by
  rw [xCorrection_iff hL c, plaquetteBoundary_shiftChain, boundary_loops,
    dualWinding_shiftChain, winding_loops]
  refine ⟨?_, ?_⟩
  · funext p
    simp [plaquetteBoundary, dualLoops, boundary_loops]
  · simp [dualWinding, dualLoops, winding_loops]

/-- The `X`-type representative of `X̄^x` becomes, after `H^{⊗n}` and the shift, a `Z`-type
chain equivalent modulo `Z` stabilizers to the representative of `Z̄^{x.swap}`. -/
theorem hadamardShift_logicalX (hL : 2 ≤ L) (a c : Site L) (x : F2 × F2) :
    shiftChain (dualLoops a x) + loops c x.swap ∈ (toricCode L hL).C_Z := by
  rw [correction_iff hL c, winding_shiftChain, winding_loops, boundary_loops]
  refine ⟨?_, ?_⟩
  · funext v
    rw [boundary_shiftChain]
    simp [plaquetteBoundary, dualLoops, boundary_loops]
  · simp [dualWinding, dualLoops, winding_loops]

/-! ### §17.3.2: preparing `|0̄ 0̄⟩` with an arbitrary pairing -/

/-- **Any pairing prepares `|0̄⟩` (§17.3.2).** Measuring the stars on `|0…0⟩` leaves `Z^c`
applied to the encoded `|0̄ 0̄⟩ = |C_X⟩`, where the primal defects are the endpoints of `c`.
Correcting with `Z^{c'}` for *any* chain `c'` with the same endpoints restores `|0̄ 0̄⟩`
exactly, even when `c + c'` winds around the torus: a logical `Z̄` acts trivially on it. -/
theorem prepare_zero_any_pairing (hL : 2 ≤ L) {c c' : Edge L → F2}
    (h : boundary c = boundary c') :
    Pauli.toMatrix (Pauli.ofZ c') *ᵥ (Pauli.toMatrix (Pauli.ofZ c) *ᵥ
        (toricCode L hL).cosetState 0) = (toricCode L hL).cosetState 0 := by
  have hclosed : c' + c ∈ (toricCode L hL).C_X.dual := by
    rw [mem_dual_xStabilizers_iff hL, map_add, h, F2.vec_add_self]
  rw [mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add,
    CSSCode.toMatrix_ofZ_mulVec_cosetState hclosed, dotProduct_zero]
  simp

/-! ### §17.2.3: likelihood weights for the phenomenological model -/

section Likelihood

variable {D S : Type*} [Fintype D] [Fintype S] [DecidableEq D]
  [DecidableEq S]

/-- The probability of the data faults `A` and syndrome-bit faults `B` when every data
location fails independently with probability `p` and every syndrome bit with probability
`q`. -/
noncomputable def faultProb (p q : ℝ) (A : Finset D) (B : Finset S) : ℝ :=
  (∏ d, if d ∈ A then p else 1 - p) * ∏ s, if s ∈ B then q else 1 - q

private theorem prod_ite_mem {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) {r : ℝ}
    (hr : r ≠ 1) :
    (∏ d, if d ∈ A then r else 1 - r) = (r / (1 - r)) ^ A.card * (1 - r) ^ Fintype.card α := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, div_pow]
  have hc : (Finset.univ.filter fun d => d ∉ A).card = Fintype.card α - A.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [hc, pow_sub₀ _ h1 (Finset.card_le_univ A)]
  field_simp

/-- **Eq. (17.11), corrected.** The probability of `a` data faults and `b` syndrome faults
is `(p/(1-p))^a (q/(1-q))^b (1-p)^{nT} (1-q)^{n'(T-1)}`, where `nT` and `n'(T-1)` are the
numbers of data and syndrome locations. -/
theorem faultProb_eq (p q : ℝ) (hp : p ≠ 1) (hq : q ≠ 1) (A : Finset D) (B : Finset S) :
    faultProb p q A B = (p / (1 - p)) ^ A.card * (q / (1 - q)) ^ B.card *
      ((1 - p) ^ Fintype.card D * (1 - q) ^ Fintype.card S) := by
  rw [faultProb, prod_ite_mem A hp, prod_ite_mem B hq]
  ring

/-- **The constant printed in Eqs. (17.11) and (17.13) is wrong.** The book's factor
`p^{nT} q^{n'(T-1)}` must be `(1-p)^{nT} (1-q)^{n'(T-1)}`: with one data location, no
syndrome locations, `p = 1/4` and no faults, the probability is `3/4`, not `1/4`. -/
theorem book_eq17_11_constant_wrong :
    faultProb (D := Unit) (S := Empty) (1 / 4) (1 / 4) ∅ ∅ ≠
      ((1 / 4) / (1 - 1 / 4)) ^ (0 : ℕ) * ((1 / 4) / (1 - 1 / 4)) ^ (0 : ℕ) *
        ((1 / 4 : ℝ) ^ Fintype.card Unit * (1 / 4 : ℝ) ^ Fintype.card Empty) := by
  simp [faultProb]
  norm_num

/-- **Eq. (17.12): maximum likelihood is minimum weight.** For `0 < p, q < 1/2` put the
log-odds weights `h = log((1-p)/p) > 0` on data faults and `v = log((1-q)/q) > 0` on
syndrome faults. A set of faults is at least as likely as another exactly when its total
weight is at most the other's. -/
theorem faultProb_le_iff {p q : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) (hq : 0 < q) (hq' : q < 1 / 2)
    (A A' : Finset D) (B B' : Finset S) :
    faultProb p q A B ≤ faultProb p q A' B' ↔
      A'.card * Real.log ((1 - p) / p) + B'.card * Real.log ((1 - q) / q) ≤
        A.card * Real.log ((1 - p) / p) + B.card * Real.log ((1 - q) / q) := by
  have hp1 : p ≠ 1 := by linarith
  have hq1 : q ≠ 1 := by linarith
  have hodds : ∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ n : ℕ,
      (r / (1 - r)) ^ n = Real.exp (-(n * Real.log ((1 - r) / r))) := by
    intro r hr hr' n
    have hpos : 0 < r / (1 - r) := div_pos hr (by linarith)
    rw [show (1 - r) / r = (r / (1 - r))⁻¹ by rw [inv_div], Real.log_inv, mul_neg, neg_neg,
      ← Real.log_pow, Real.exp_log (pow_pos hpos n)]
  have hK : 0 < (1 - p) ^ Fintype.card D * (1 - q) ^ Fintype.card S :=
    mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  rw [faultProb_eq p q hp1 hq1, faultProb_eq p q hp1 hq1, hodds p hp hp', hodds p hp hp',
    hodds q hq hq', hodds q hq hq', ← Real.exp_add, ← Real.exp_add,
    mul_le_mul_iff_left₀ hK, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

end Likelihood

end Toric
