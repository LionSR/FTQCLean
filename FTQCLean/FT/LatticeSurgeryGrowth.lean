/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryInjection
import FTQCLean.FT.LatticeSurgeryMulti
import FTQCLean.Stabilizer.InterleavedConcatenation

/-!
# Growing an injected planar patch on the physical qubits

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §4.2, Fig. 7(d)–(e), line 289 of `Planar.tex`) grow an injected patch to a
larger distance: "Additional physical qubits are prepared in `|0⟩`, …, and then merged into the
original logical qubit to give a distance-4 logical qubit in state `α|0⟩_L + β|1⟩_L`".

**Corrected (false-source):** the printed growth is false when the patch is grown past the ends
of its logical `X̄` strings. With every new qubit in `|0⟩`, the product of the new face checks is
`Z̄` of the small patch times `Z` on the new column (`prod_newFaces`), and `Z` on the new column
is a logical `Z̄` of the grown patch that fixes the input; so every outcome branch is fixed by
`Z̄` of the grown patch (`growZero_logZ_fixed`), and for the input `|+̄⟩` (`α = β`) some branch
occurs with nonzero amplitude and is not a Pauli-frame image of `|+̄⟩`
(`growZero_ketPlus_not_frame`). The corrected growth prepares the new qubits past the `X̄` ends in
`|+⟩` (the growth adds no qubit past the `Z̄` ends here); then every outcome branch is the grown
logical state `α|0̄⟩ + β|1̄⟩` up to a Pauli frame `X(w)` chosen by the outcomes
(`surfaceGrow_frame`), for any `α`, `β`. The generic statement is code deformation of a CSS code
by qubits in `|+⟩` (`deform_frame`). Documented in `docs/paper-gaps/hfdv12_injection_growth.tex`.

The grown patch is the rectangular planar code
`CSSCode.hgp (openRepCheck m) (openRepCheck (m + 1))` (`colGrownCode m`): `surfaceCode m` with one
more column of data qubits and one more column of dual qubits, on the right, where the logical
`X̄` rows end. The source draws the patch transposed, with `X̄` along a column, and its Fig. 7(d)
adds qubits beyond the bottom boundary, where those columns end (and beyond the right boundary,
where the logical `Z̄` strings end, which is the growth of `LatticeSurgery.grow_by_merge`). Faults
are not modelled.

## Main declarations

* `PatchGrowth.commute_synProj`, `PatchGrowth.synProj_fixed`: a Pauli operator commuting with
  every measured check commutes with each outcome projector, so it fixes every branch of an input
  it fixes.
* `PatchGrowth.coeff_eq_zero_of_logZ_fixed`: a state fixed by `Z̄` is a Pauli-frame image of
  `|+̄⟩` only if it is zero.
* `PatchGrowth.deform_frame`: **code deformation.** Measuring the checks of a CSS code with one
  logical qubit on `α|W⟩ + β|x + W⟩`, where `W` contains `C_X` and is orthogonal to `Z̄`,
  gives `c X(w) (α|0̄⟩ + β|1̄⟩)` in every branch.
* `PatchGrowth.newFaces_sum`, `PatchGrowth.prod_newFaces`: the operator identity
  `∏ (new faces) = Z(old right column) Z(new column)`.
* `PatchGrowth.growZero_logZ_fixed`, `PatchGrowth.growZero_ketPlus_not_frame`: the counterexample
  to the printed growth.
* `PatchGrowth.surfaceGrow_frame`: the corrected growth.
-/

open Finset Matrix

namespace PatchGrowth

open LatticeSurgery CSSCode PlanarInjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Measuring checks that commute with a fixed operator -/

omit [Fintype ι] [DecidableEq ι] in
theorem vec_sub_eq_add (a b : ι → F2) : a - b = a + b := by
  funext i
  simp [sub_eq_add_neg]

/-- A matrix commuting with a Pauli operator commutes with both of its outcome projectors. -/
theorem measProj_commute {A : Matrix (ι → F2) (ι → F2) ℂ} {P : Pauli ι}
    (h : Commute A (Pauli.toMatrix P)) (b : F2) : Commute A (Pauli.measProj P b) := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [AncillaMeas.measProj_zero_eq]
    exact ((Commute.one_right A).add_right h).smul_right _
  · rw [AncillaMeas.measProj_one_eq]
    exact ((Commute.one_right A).sub_right h).smul_right _

/-- A matrix commuting with every measured check commutes with every outcome projector. -/
theorem commute_synProj {A : Matrix (ι → F2) (ι → F2) ℂ} {r : ℕ} {M : Fin r → Pauli ι}
    (h : ∀ j, Commute A (Pauli.toMatrix (M j))) (s : Fin r → F2) :
    Commute A (AncillaMeas.synProj M s) := by
  refine Commute.list_prod_right _ _ fun B hB => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
  exact measProj_commute (h j) (s j)

/-- **A fixed operator stays fixed in every branch.** If `A` commutes with every measured check
and fixes `ψ`, then it fixes every outcome branch of `ψ`. -/
theorem synProj_fixed {A : Matrix (ι → F2) (ι → F2) ℂ} {r : ℕ} {M : Fin r → Pauli ι}
    (h : ∀ j, Commute A (Pauli.toMatrix (M j))) (s : Fin r → F2) {ψ : (ι → F2) → ℂ}
    (hψ : A *ᵥ ψ = ψ) : A *ᵥ (AncillaMeas.synProj M s *ᵥ ψ) = AncillaMeas.synProj M s *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec, (commute_synProj h s).eq, ← Matrix.mulVec_mulVec, hψ]

/-- The outcome projectors of a measurement sum to the identity. -/
theorem sum_synProj' {r : ℕ} (M : Fin r → Pauli ι) : ∑ s, AncillaMeas.synProj M s = 1 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin r → F2 => ∑ j, s j),
    show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [LatticeSurgery.sum_synProj_eq_measProj]
  exact AncillaMeas.measProj_zero_add_measProj_one _

/-- Measuring two families of checks on a nonzero state leaves a nonzero branch. -/
theorem exists_twoRound_branch_ne_zero {r r' : ℕ} (M : Fin r → Pauli ι) (N : Fin r' → Pauli ι)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ s t, AncillaMeas.synProj M s *ᵥ (AncillaMeas.synProj N t *ᵥ ψ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hψ
  have e : ∑ s, ∑ t, AncillaMeas.synProj M s *ᵥ (AncillaMeas.synProj N t *ᵥ ψ) = ψ := by
    simp only [← Matrix.mulVec_sum, ← Matrix.sum_mulVec, sum_synProj', Matrix.one_mulVec]
  rw [← e]
  exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => hcon s t

/-- `Z(b)` and `X(a)` commute when `b · a = 0`. -/
theorem commute_toMatrix_ofZ_ofX {a b : ι → F2} (h : b ⬝ᵥ a = 0) :
    Commute (Pauli.toMatrix (Pauli.ofZ b)) (Pauli.toMatrix (Pauli.ofX a)) := by
  refine Pauli.toMatrix_mul_eq_iff.2 ?_
  rw [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX, Symp.form_mk, h]
  simp

/-- `Z` operators commute. -/
theorem commute_toMatrix_ofZ_ofZ (b b' : ι → F2) :
    Commute (Pauli.toMatrix (Pauli.ofZ b)) (Pauli.toMatrix (Pauli.ofZ b')) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← GenPauli.ofZ_add, ← GenPauli.ofZ_add,
    add_comm]

/-! ### States fixed by `Z̄` are not frames of `|+̄⟩` -/

/-- **A `Z̄`-eigenstate is no Pauli frame of `|+̄⟩`.** If `Z̄ Φ = Φ` and `Φ = c P |+̄⟩` for a
Pauli operator `P`, then `c = 0`: `P` commutes or anticommutes with `Z̄`, so
`Z̄ P |+̄⟩ = ±P |-̄⟩`, which is orthogonal to `P |+̄⟩`. -/
theorem coeff_eq_zero_of_logZ_fixed (B : LogicalBlock ι) {Φ : (ι → F2) → ℂ}
    (hΦ : Pauli.toMatrix B.logZ *ᵥ Φ = Φ) (P : Pauli ι) (c : ℂ)
    (h : Φ = c • (Pauli.toMatrix P *ᵥ B.ketPlus)) : c = 0 := by
  subst h
  have hu : star (Pauli.toMatrix P) * Pauli.toMatrix P = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup P)
  obtain ⟨ε, hZP⟩ : ∃ ε : ℂ, Pauli.toMatrix B.logZ * Pauli.toMatrix P =
      ε • (Pauli.toMatrix P * Pauli.toMatrix B.logZ) := by
    rcases F2.eq_zero_or_eq_one (Symp.form B.logZ.toSymp P.toSymp) with e | e
    · exact ⟨1, by rw [one_smul]; exact Pauli.toMatrix_mul_eq_iff.2 e⟩
    · exact ⟨-1, by rw [neg_one_smul]; exact Pauli.toMatrix_mul_eq_neg_iff.2 e⟩
  have hZ : Pauli.toMatrix B.logZ *ᵥ (Pauli.toMatrix P *ᵥ B.ketPlus) =
      ε • (Pauli.toMatrix P *ᵥ B.ketX 1) := by
    rw [Matrix.mulVec_mulVec, hZP, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      LogicalBlock.ketPlus, LogicalBlock.logZ_mulVec_ketX, zero_add]
  rw [Matrix.mulVec_smul, hZ] at hΦ
  have h2 := congrArg (fun v => star B.ketPlus ⬝ᵥ (star (Pauli.toMatrix P) *ᵥ v)) hΦ
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, dotProduct_smul,
    LogicalBlock.ketPlus, LogicalBlock.star_ketX_dotProduct, smul_eq_mul] at h2
  simpa using h2.symm

/-! ### Code deformation by qubits in `|+⟩` -/

section Deformation

variable {r r' : ℕ} (h : Fin r → ι → F2) (hz : Fin r' → ι → F2) {C : CSSCode ι}

open Classical in
/-- The unnormalized state `|u + W⟩`, the uniform superposition over a coset of `W`. -/
noncomputable def cosetW (W : Submodule F2 (ι → F2)) (u : ι → F2) : (ι → F2) → ℂ :=
  fun y => if y + u ∈ W then 1 else 0

/-- `Z` checks are diagonal: measuring them keeps the basis states of the outcome syndrome. -/
theorem synProj_ofZ_mulVec (s : Fin r' → F2) (φ : (ι → F2) → ℂ) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) s *ᵥ φ =
      fun y => if (fun k => hz k ⬝ᵥ y) = s then φ y else 0 := by
  have hφ : φ = ∑ v, φ v • PlanarInjection.basisVec v := by
    funext y
    simp [PlanarInjection.basisVec, Finset.sum_apply]
  have hmem : ∀ v, PlanarInjection.basisVec v ∈
      Pauli.syndromeSpace (fun k => Pauli.ofZ (hz k)) (fun k => hz k ⬝ᵥ v) :=
    fun v k => toMatrix_ofZ_mulVec_basisVec _ _
  conv_lhs => rw [hφ, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, AncillaMeas.synProj_mulVec_of_mem_syndromeSpace (hmem _)]
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · by_cases hy : (fun k => hz k ⬝ᵥ y) = s
    · simp [hy, PlanarInjection.basisVec]
    · simp [Ne.symm hy, hy]
  · intro v _ hv
    split_ifs <;> simp [PlanarInjection.basisVec, Ne.symm hv]
  · simp

omit [DecidableEq ι] in
theorem mem_dual_C_Z_iff_checks (hCZ : C.C_Z = LinearCode.ofGenerator (Matrix.of hz)) (v : ι → F2) :
    v ∈ C.C_Z.dual ↔ ∀ k, hz k ⬝ᵥ v = 0 := by
  rw [hCZ, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, funext_iff]
  rfl

/-- Measuring the `X` checks on a coset state gives the outcome `0` and no other. -/
theorem synProj_ofX_mulVec_cosetState (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
    (s : Fin r → F2) (u : ι → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofX (h j)) s *ᵥ C.cosetState u =
      if s = 0 then C.cosetState u else 0 := by
  refine AncillaMeas.synProj_mulVec_of_mem_syndromeSpace (fun j => ?_) s
  rw [C.toMatrix_ofX_mulVec_cosetState, Pi.zero_apply, show (0 : F2).val = 0 from rfl, pow_zero,
    one_smul]
  refine cosetState_eq_of_sub_mem ?_
  rw [add_sub_cancel_left, hC]
  exact LinearCode.row_mem_ofGenerator _ j

variable (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
  (hCZ : C.C_Z = LinearCode.ofGenerator (Matrix.of hz)) (W : Submodule F2 (ι → F2))
  (hW : ∀ j, h j ∈ W) (x zl : ι → F2) (hx : x ∈ C.C_Z.dual) (hzl : zl ∈ C.C_X.dual)
  (hdot : x ⬝ᵥ zl = 1) (hzW : ∀ w ∈ W, zl ⬝ᵥ w = 0) (hk : C.toStabCode.numLogical = 1)

include hx hzl hdot hk in
omit [DecidableEq ι] in
/-- With one logical qubit, an element of `C_Z^⊥` orthogonal to `Z̄` is in `C_X`. -/
theorem mem_C_X_of_dotProduct_eq_zero {v : ι → F2} (hv : v ∈ C.C_Z.dual) (h0 : zl ⬝ᵥ v = 0) :
    v ∈ C.C_X := by
  let b : C.LogicalBasis Unit := LogicalBasis.ofPairing (fun _ => x) (fun _ => zl)
    (fun _ => hx) (fun _ => hzl) (fun _ _ => by simp [dotProduct_comm, hdot]) (by simp [hk])
  exact b.mem_C_X_of_forall hv fun _ => by rw [dotProduct_comm]; exact h0

include hC hW in
omit [DecidableEq ι] in
theorem C_X_le (y : ι → F2) (hy : y ∈ C.C_X) : y ∈ W := by
  obtain ⟨κ, rfl⟩ := (mem_C_X_iff h hC y).1 hy
  exact W.sum_mem fun j _ => W.smul_mem _ (hW j)

include hC hCZ hW hx hzl hdot hzW hk in
/-- **Measuring the `Z` checks on `|u + W⟩`.** If `w₀ ∈ W` has the outcome as its syndrome, the
branch is the coset state `|w₀ + u + C_X⟩`. -/
theorem synProj_ofZ_mulVec_cosetW (sZ : Fin r' → F2) {w₀ : ι → F2} (hw₀ : w₀ ∈ W)
    (hs : (fun k => hz k ⬝ᵥ w₀) = sZ) {u : ι → F2} (hu : u ∈ C.C_Z.dual) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ cosetW W u = C.cosetState (w₀ + u) := by
  have hdu := (mem_dual_C_Z_iff_checks hz hCZ u).1 hu
  rw [synProj_ofZ_mulVec]
  funext y
  simp only [cosetW, CSSCode.cosetState]
  have hsub : y - (w₀ + u) = (y + u) + w₀ := by
    rw [vec_sub_eq_add]; abel
  rw [hsub]
  by_cases hyu : y + u + w₀ ∈ C.C_X
  · have hdual := C.orth hyu
    have hk' := (mem_dual_C_Z_iff_checks hz hCZ _).1 hdual
    have hsy : (fun k => hz k ⬝ᵥ y) = sZ := by
      rw [← hs]
      funext k
      have := hk' k
      rw [dotProduct_add, dotProduct_add, hdu k, add_zero] at this
      exact sub_eq_zero.1 (by rw [sub_eq_add_neg, F2.neg_eq]; exact this)
    have hmem : y + u ∈ W := by
      have := W.add_mem (C_X_le h hC W hW _ hyu) hw₀
      rwa [add_assoc, F2.vec_add_self, add_zero] at this
    simp [hsy, hmem, hyu]
  · simp only [hyu, ↓reduceIte]
    split_ifs with hsy hmem
    · exfalso
      refine hyu (mem_C_X_of_dotProduct_eq_zero x zl hx hzl hdot hk ?_ ?_)
      · rw [mem_dual_C_Z_iff_checks hz hCZ]
        intro k
        have e : hz k ⬝ᵥ y = hz k ⬝ᵥ w₀ := congrFun (hsy.trans hs.symm) k
        rw [dotProduct_add, dotProduct_add, hdu k, add_zero, e, F2.add_self]
      · exact hzW _ (W.add_mem hmem hw₀)
    · rfl
    · rfl

include hCZ in
/-- If no element of `W` has syndrome `s_Z`, the outcome `s_Z` never occurs on `|u + W⟩`. -/
theorem synProj_ofZ_mulVec_cosetW_eq_zero (sZ : Fin r' → F2)
    (hno : ∀ w ∈ W, (fun k => hz k ⬝ᵥ w) ≠ sZ) {u : ι → F2} (hu : u ∈ C.C_Z.dual) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ cosetW W u = 0 := by
  have hdu := (mem_dual_C_Z_iff_checks hz hCZ u).1 hu
  rw [synProj_ofZ_mulVec]
  funext y
  simp only [cosetW, Pi.zero_apply]
  split_ifs with hsy hmem
  · refine absurd ?_ (hno _ hmem)
    rw [← hsy]
    funext k
    rw [dotProduct_add, hdu k, add_zero]
  · rfl
  · rfl

include hC hCZ hW hx hzl hdot hzW hk in
/-- **Code deformation by qubits in `|+⟩`** (Horsman et al., arXiv:1111.4022, §4.2,
Fig. 7(d)–(e), corrected). Let `C` be a CSS code with one logical qubit, `X̄ = X(x)`,
`Z̄ = Z(zl)`, generators `h` of `C_X` and `hz` of `C_Z`, and let `W` be a subspace containing the
`h_j` and orthogonal to `zl`. Measuring the `Z` checks and then the `X` checks on
`α|W⟩ + β|x + W⟩` gives, in every branch, `c X(w) (α|0̄⟩ + β|1̄⟩)` for a frame `w` and a scalar
`c`: the logical state is preserved up to a Pauli frame chosen by the outcomes. -/
theorem deform_frame (α β : ℂ) (sX : Fin r → F2) (sZ : Fin r' → F2) :
    ∃ (w : ι → F2) (c : ℂ),
      AncillaMeas.synProj (fun j => Pauli.ofX (h j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
            (α • cosetW W 0 + β • cosetW W x)) =
        c • (Pauli.toMatrix (Pauli.ofX w) *ᵥ
          (α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
            β • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1)) := by
  by_cases hex : ∃ w ∈ W, (fun k => hz k ⬝ᵥ w) = sZ
  · obtain ⟨w₀, hw₀, hs⟩ := hex
    have e0 := synProj_ofZ_mulVec_cosetW h hz hC hCZ W hW x zl hx hzl hdot hzW hk sZ hw₀ hs
      C.C_Z.dual.zero_mem
    have e1 := synProj_ofZ_mulVec_cosetW h hz hC hCZ W hW x zl hx hzl hdot hzW hk sZ hw₀ hs hx
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, e0, e1, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_ofX_mulVec_cosetState h hC, synProj_ofX_mulVec_cosetState h hC]
    refine ⟨w₀, if sX = 0 then ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ) else 0, ?_⟩
    split_ifs with h0
    · have hN : ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < Nat.card C.C_X :=
          Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨0, C.C_X.zero_mem⟩, inferInstance⟩)
        exact_mod_cast (Real.sqrt_pos.2 this).ne'
      rw [LogicalBlock.ofCSS_ket_one, LogicalBlock.ket_zero]
      change _ = _ • (_ *ᵥ (α • (((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState 0) + _))
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, C.toMatrix_ofX_mulVec_cosetState,
        smul_add, smul_smul]
      rw [add_zero, zero_add, add_comm x w₀]
      congr 2 <;> field_simp
    · simp
  · push Not at hex
    refine ⟨0, 0, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_ofZ_mulVec_cosetW_eq_zero hz hCZ W sZ hex C.C_Z.dual.zero_mem,
      synProj_ofZ_mulVec_cosetW_eq_zero hz hCZ W sZ hex hx]
    simp

end Deformation

/-! ### The planar patch grown by one column -/

section Planar

variable (m : ℕ)

/-- The qubits of the planar patch grown by one column: data qubits `(r, c)` with `m + 2`
columns and dual qubits `(i, j)` with `m + 1` columns. -/
abbrev GrownQubit : Type :=
  (Fin (m + 1) × Fin (m + 2)) ⊕ (Fin m × Fin (m + 1))

/-- The planar patch grown by one column past the ends of its `X̄` rows. -/
def colGrownCode : CSSCode (GrownQubit m) :=
  CSSCode.hgp (openRepCheck m) (openRepCheck (m + 1))

/-- The small patch sits in the left `m + 1` columns of the grown patch. -/
def emb : SurfaceQubit m → GrownQubit m :=
  Sum.map (fun p => (p.1, p.2.castSucc)) (fun p => (p.1, p.2.castSucc))

/-- The data qubits of column `c` of the grown patch. -/
def gCol (c : Fin (m + 2)) : GrownQubit m → F2 :=
  Sum.elim (fun p => if p.2 = c then 1 else 0) 0

/-- The data qubits of row `r` of the grown patch: a logical `X̄`. -/
def gRow (r : Fin (m + 1)) : GrownQubit m → F2 :=
  Sum.elim (fun p => if p.1 = r then 1 else 0) 0

/-- The new column of data qubits. -/
abbrev newCol : GrownQubit m → F2 := gCol m (Fin.last (m + 1))

/-- The `X` checks of the grown patch, indexed by `Fin`. -/
noncomputable def grownXChecks : Fin (Fintype.card (Fin m × Fin (m + 2))) → GrownQubit m → F2 :=
  fun j => hgpHX (openRepCheck m) (openRepCheck (m + 1)) ((Fintype.equivFin _).symm j)

/-- The `Z` checks of the grown patch, indexed by `Fin`. -/
noncomputable def grownZChecks :
    Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → GrownQubit m → F2 :=
  fun k => hgpHZ (openRepCheck m) (openRepCheck (m + 1)) ((Fintype.equivFin _).symm k)

theorem grown_C_X_eq :
    (colGrownCode m).C_X = LinearCode.ofGenerator (Matrix.of (grownXChecks m)) := by
  rw [colGrownCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.ofGenerator,
    LinearCode.ofGenerator]
  congr 1
  exact ((Fintype.equivFin _).symm.surjective.range_comp _).symm

theorem grown_C_Z_eq :
    (colGrownCode m).C_Z = LinearCode.ofGenerator (Matrix.of (grownZChecks m)) := by
  rw [colGrownCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.ofGenerator,
    LinearCode.ofGenerator]
  congr 1
  exact ((Fintype.equivFin _).symm.surjective.range_comp _).symm

/-- The grown patch encodes one logical qubit. -/
theorem numLogical_colGrownCode : (colGrownCode m).toStabCode.numLogical = 1 := by
  rw [colGrownCode, CSSCode.numLogical_hgp, finrank_ofCheck_openRepCheck,
    finrank_ofCheck_openRepCheck, finrank_ofCheck_openRepCheck_transpose]
  simp

theorem gCol_dotProduct (c : Fin (m + 2)) (v : GrownQubit m → F2) :
    gCol m c ⬝ᵥ v = ∑ r, v (.inl (r, c)) := by
  simp [gCol, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Every data column is a logical `Z̄` of the grown patch. -/
theorem gCol_mem_dual_C_X (c₀ : Fin (m + 2)) : gCol m c₀ ∈ (colGrownCode m).C_X.dual := by
  rw [colGrownCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨i, c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, gCol, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hswap : ∀ r : Fin (m + 1),
      ∑ c' : Fin (m + 2), (if c = c' then openRepCheck m i r else 0) *
        (if c' = c₀ then (1 : F2) else 0) =
      if c = c₀ then openRepCheck m i r else 0 := fun r => by
    rw [Finset.sum_eq_single c]
    · by_cases hc : c = c₀ <;> simp [hc]
    · intro c' _ hc'; simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [hswap]
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte]
    have := openRepCheck_mulVec_apply m (fun _ => 1) i
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    rw [this, F2.add_self]
  · simp [hc]

/-- Every data row is a logical `X̄` of the grown patch. -/
theorem gRow_mem_dual_C_Z (r₀ : Fin (m + 1)) : gRow m r₀ ∈ (colGrownCode m).C_Z.dual := by
  rw [colGrownCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨r', j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, gRow, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r']
  · by_cases h : r' = r₀
    · simp only [h, ite_true, mul_one]
      have := openRepCheck_mulVec_apply (m + 1) (fun _ => 1) j
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this, F2.add_self]
    · simp [h]
  · intro r'' _ hr''; exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr'']
  · simp

theorem gRow_dotProduct_gCol (r₀ : Fin (m + 1)) (c₀ : Fin (m + 2)) :
    gRow m r₀ ⬝ᵥ gCol m c₀ = 1 := by
  rw [dotProduct_comm, gCol_dotProduct, Finset.sum_eq_single r₀]
  · simp [gRow]
  · intro r _ hr; simp [gRow, hr]
  · simp

/-- The grown patch with `X̄` along the top row and `Z̄` along the new column. -/
noncomputable def colGrownBlock : LogicalBlock (GrownQubit m) :=
  LogicalBlock.ofCSS (colGrownCode m) (gRow m 0) (newCol m) (gRow_mem_dual_C_Z m 0)
    (gCol_mem_dual_C_X m _) (gRow_dotProduct_gCol m 0 _)

/-! #### The operator identity -/

/-- The face checks along the new column, `(r, m)` for every row gap `r`. -/
def newFace (r : Fin (m + 1)) : GrownQubit m → F2 :=
  hgpHZ (openRepCheck m) (openRepCheck (m + 1)) (r, Fin.last m)

/-- **The new faces multiply to `Z̄` of the small patch times `Z` on the new column**, as bit
strings: their sum is the old right column plus the new column (the dual qubits cancel in
pairs). -/
theorem newFaces_sum :
    ∑ r, newFace m r = gCol m (Fin.last m).castSucc + newCol m := by
  funext q
  rcases q with ⟨r', c⟩ | ⟨i, j⟩
  · simp only [newFace, Finset.sum_apply, hgpHZ_apply_inl, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.add_apply, gCol, Sum.elim_inl]
    simp only [openRepCheck, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    have hc := c.isLt
    by_cases h1 : c.val = m
    · simp [h1]
    · by_cases h2 : c.val = m + 1
      · simp [h2]
      · simp [h1, h2]
  · simp only [newFace, Finset.sum_apply, hgpHZ_apply_inr, Pi.add_apply, gCol, Sum.elim_inr,
      Pi.zero_apply, add_zero]
    split_ifs
    · have := openRepCheck_mulVec_apply m (fun _ => 1) i
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this, F2.add_self]
    · simp

omit [DecidableEq ι] in
/-- `Z` of a sum of bit strings is the ordered product of the `Z` operators. -/
theorem ofZ_sum {n : ℕ} (f : Fin n → ι → F2) :
    (Pauli.ofZ (∑ i, f i) : Pauli ι) = (List.ofFn fun i => Pauli.ofZ (f i)).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons, GenPauli.ofZ_add, ih]

/-- **The operator identity** (Horsman et al., arXiv:1111.4022, Fig. 7(d)–(e), corrected): the
product of the new face checks is `Z` on the old right column (the logical `Z̄` of the small
patch, carried into the grown patch) times `Z` on the new column. -/
theorem prod_newFaces :
    (List.ofFn fun r => (Pauli.ofZ (newFace m r) : Pauli (GrownQubit m))).prod =
      Pauli.ofZ (gCol m (Fin.last m).castSucc) * Pauli.ofZ (newCol m) := by
  rw [← ofZ_sum, newFaces_sum, GenPauli.ofZ_add]

/-- The old right column of the grown patch is the logical `Z̄` of the small patch on the
embedded qubits, and vanishes on the new qubits. -/
theorem gCol_castSucc_comp_emb (c : Fin (m + 1)) :
    gCol m c.castSucc ∘ emb m =
      Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.2 = c then (1 : F2) else 0) 0 := by
  funext q
  rcases q with ⟨r, c'⟩ | ⟨i, j⟩ <;> simp [gCol, emb, Fin.castSucc_inj]

/-! #### The printed growth: new qubits in `|0⟩` -/

/-- The input of the printed growth: the state `ψ` of the small patch and `|0⟩` on every new
qubit. -/
def zeroPad (ψ : (SurfaceQubit m → F2) → ℂ) : (GrownQubit m → F2) → ℂ := fun y =>
  if (∀ r, y (.inl (r, Fin.last (m + 1))) = 0) ∧ ∀ i, y (.inr (i, Fin.last m)) = 0 then
    ψ (y ∘ emb m) else 0

/-- `Z` on the new column fixes every input of the printed growth. -/
theorem newCol_mulVec_zeroPad (ψ : (SurfaceQubit m → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ (newCol m)) *ᵥ zeroPad m ψ = zeroPad m ψ := by
  rw [CSSPrep.toMatrix_ofZ_mulVec']
  funext y
  simp only [zeroPad]
  split_ifs with hy
  · rw [gCol_dotProduct, Finset.sum_eq_zero fun r _ => hy.1 r]
    simp [show (0 : F2).val = 0 from rfl]
  · rw [mul_zero]

theorem commute_newCol_grownXChecks (j : Fin (Fintype.card (Fin m × Fin (m + 2)))) :
    Commute (Pauli.toMatrix (Pauli.ofZ (newCol m)))
      (Pauli.toMatrix (Pauli.ofX (grownXChecks m j))) :=
  commute_toMatrix_ofZ_ofX (LinearCode.mem_dual.1 (gCol_mem_dual_C_X m _) _
    (grown_C_X_eq m ▸ LinearCode.row_mem_ofGenerator _ j) |>.symm.trans (dotProduct_comm _ _)
    |>.symm)

/-- **Every branch of the printed growth is fixed by `Z̄` of the grown patch** (Horsman et al.,
arXiv:1111.4022, Fig. 7(d)–(e), refuted). With the small patch in any state `ψ` and every new
qubit in `|0⟩`, every outcome `(s_X, s_Z)` of the checks of the grown patch leaves a state fixed
by `Z` on the new column, a logical `Z̄` of the grown patch: the growth measures `Z̄`. -/
theorem growZero_logZ_fixed (ψ : (SurfaceQubit m → F2) → ℂ)
    (sX : Fin (Fintype.card (Fin m × Fin (m + 2))) → F2)
    (sZ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → F2) :
    Pauli.toMatrix (colGrownBlock m).logZ *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (grownXChecks m j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (grownZChecks m k)) sZ *ᵥ zeroPad m ψ)) =
      AncillaMeas.synProj (fun j => Pauli.ofX (grownXChecks m j)) sX *ᵥ
        (AncillaMeas.synProj (fun k => Pauli.ofZ (grownZChecks m k)) sZ *ᵥ zeroPad m ψ) :=
  synProj_fixed (commute_newCol_grownXChecks m) sX
    (synProj_fixed (fun _ => commute_toMatrix_ofZ_ofZ _ _) sZ (newCol_mulVec_zeroPad m ψ))

/-- The extension of a configuration of the small patch by `0` on the new qubits. -/
def pushZero (v : SurfaceQubit m → F2) : GrownQubit m → F2 :=
  Sum.elim (fun p => if h : p.2 = Fin.last (m + 1) then 0 else v (.inl (p.1, p.2.castPred h)))
    (fun p => if h : p.2 = Fin.last m then 0 else v (.inr (p.1, p.2.castPred h)))

theorem pushZero_comp_emb (v : SurfaceQubit m → F2) : pushZero m v ∘ emb m = v := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp [pushZero, emb, Fin.castSucc_ne_last]

theorem zeroPad_ne_zero {ψ : (SurfaceQubit m → F2) → ℂ} (hψ : ψ ≠ 0) : zeroPad m ψ ≠ 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hψ
  refine Function.ne_iff.2 ⟨pushZero m v, ?_⟩
  have hz : (∀ r, pushZero m v (.inl (r, Fin.last (m + 1))) = 0) ∧
      ∀ i, pushZero m v (.inr (i, Fin.last m)) = 0 :=
    ⟨fun r => by simp [pushZero], fun i => by simp [pushZero]⟩
  simp only [zeroPad, Pi.zero_apply, hz, implies_true, and_self, ↓reduceIte, pushZero_comp_emb]
  exact hv

/-- **The printed growth is false** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(d)–(e), line 289
of `Planar.tex`: "Additional physical qubits are prepared in `|0⟩` … to give a distance-4 logical
qubit in state `α|0⟩_L + β|1⟩_L`"). Take the small patch in
`|+̄⟩` (`α = β`) and every new qubit in `|0⟩`. Some outcome of the checks of the grown patch occurs
with nonzero amplitude, and its branch is not `c P |+̄⟩` for any Pauli frame `P` and scalar `c`:
the logical state is not preserved. -/
theorem growZero_ketPlus_not_frame (B : LogicalBlock (SurfaceQubit m)) :
    ∃ sX sZ,
      AncillaMeas.synProj (fun j => Pauli.ofX (grownXChecks m j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (grownZChecks m k)) sZ *ᵥ
            zeroPad m B.ketPlus) ≠ 0 ∧
        ∀ (P : Pauli (GrownQubit m)) (c : ℂ),
          AncillaMeas.synProj (fun j => Pauli.ofX (grownXChecks m j)) sX *ᵥ
              (AncillaMeas.synProj (fun k => Pauli.ofZ (grownZChecks m k)) sZ *ᵥ
                zeroPad m B.ketPlus) ≠
            c • (Pauli.toMatrix P *ᵥ (colGrownBlock m).ketPlus) := by
  have hne : B.ketPlus ≠ 0 := fun h0 => by
    have := B.star_ketX_dotProduct 0 0
    simp [LogicalBlock.ketPlus] at h0
    simp [h0] at this
  obtain ⟨sX, sZ, hs⟩ := exists_twoRound_branch_ne_zero _ _ (zeroPad_ne_zero m hne)
  refine ⟨sX, sZ, hs, fun P c heq => hs ?_⟩
  have hc := coeff_eq_zero_of_logZ_fixed _ (growZero_logZ_fixed m B.ketPlus sX sZ) P c heq
  rw [heq, hc, zero_smul]

/-! #### The corrected growth: new qubits in `|+⟩` -/

/-- The input of the corrected growth, unnormalized: the state `ψ` of the small patch and `|+⟩`
on every new qubit. -/
def plusPad (ψ : (SurfaceQubit m → F2) → ℂ) : (GrownQubit m → F2) → ℂ := fun y =>
  ψ (y ∘ emb m)

/-- The configurations of the grown patch whose restriction to the small patch is in `C_X`. -/
def extW : Submodule F2 (GrownQubit m → F2) :=
  (surfaceCode m).C_X.comap (LinearMap.funLeft F2 F2 (emb m))

theorem mem_extW (y : GrownQubit m → F2) : y ∈ extW m ↔ y ∘ emb m ∈ (surfaceCode m).C_X :=
  Iff.rfl

/-- The `X` checks of the grown patch restrict to `X` checks of the small patch (or to `0` on the
new column). -/
theorem grownXChecks_mem_extW (j : Fin (Fintype.card (Fin m × Fin (m + 2)))) :
    grownXChecks m j ∈ extW m := by
  rw [mem_extW, grownXChecks]
  obtain ⟨i, c⟩ := (Fintype.equivFin (Fin m × Fin (m + 2))).symm j
  induction c using Fin.lastCases with
  | last =>
    convert (surfaceCode m).C_X.zero_mem
    funext q
    rcases q with ⟨r, c'⟩ | ⟨i', j'⟩
    · simp only [emb, Function.comp_apply, Sum.map_inl, hgpHX_apply_inl, Pi.zero_apply]
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.symm (Fin.castSucc_ne_last _)
    · simp only [emb, Function.comp_apply, Sum.map_inr, hgpHX_apply_inr, Pi.zero_apply]
      split_ifs
      · simp only [openRepCheck, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
        have := j'.isLt
        rw [ite_eq_right_iff]
        intro h
        omega
      · rfl
  | cast c =>
    have e : hgpHX (openRepCheck m) (openRepCheck (m + 1)) (i, c.castSucc) ∘ emb m =
        hgpHX (openRepCheck m) (openRepCheck m) (i, c) := by
      funext q
      rcases q with ⟨r, c'⟩ | ⟨i', j'⟩
      · simp [emb, Fin.castSucc_inj]
      · simp only [emb, Function.comp_apply, Sum.map_inr, hgpHX_apply_inr]
        split_ifs
        · simp [openRepCheck]
        · rfl
    rw [e, surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X]
    exact LinearCode.row_mem_ofGenerator _ _

theorem gRow_comp_emb : gRow m 0 ∘ emb m = xRow m 0 := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp [gRow, xRow, emb]

theorem gCol_zero_dotProduct_eq_zero (w : GrownQubit m → F2) (hw : w ∈ extW m) :
    gCol m 0 ⬝ᵥ w = 0 := by
  have h := LinearCode.mem_dual.1 (surfaceZLogLeft_mem_dual_C_X m) _ hw
  rw [gCol_dotProduct, ← h]
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceZLogLeft, emb]

theorem plusPad_ket (a : F2) :
    plusPad m ((rowBlock m 0).ket a) =
      ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
        cosetW (extW m) (if a = 0 then 0 else gRow m 0) := by
  funext y
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [plusPad, rowBlock, LogicalBlock.ket_zero, Pi.smul_apply, cosetW, ↓reduceIte]
    change ((Real.sqrt _ : ℝ) : ℂ)⁻¹ • (surfaceCode m).cosetState 0 (y ∘ emb m) = _
    have h1 : y ∘ emb m - 0 ∈ (surfaceCode m).C_X ↔ y + 0 ∈ extW m := by
      rw [sub_zero, add_zero]; rfl
    simp only [CSSCode.cosetState, smul_eq_mul]
    split_ifs with ha hb hb
    · rfl
    · exact absurd (h1.1 ha) hb
    · exact absurd (h1.2 hb) ha
    · rfl
  · rw [rowBlock, LogicalBlock.ofCSS_ket_one]
    simp only [plusPad, Pi.smul_apply, cosetW, CSSCode.cosetState,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    have e : y ∘ emb m - xRow m 0 = (y + gRow m 0) ∘ emb m := by
      rw [Function.comp_def, Function.comp_def, ← gRow_comp_emb]
      funext q
      simp [sub_eq_add_neg]
    rw [e, mem_extW]

/-- **The corrected growth** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(d)–(e), corrected).
Grow the planar patch of distance `m + 1` holding `α|0̄⟩ + β|1̄⟩` by one column past the ends of
its `X̄` rows, with every new qubit in `|+⟩`, and measure the `Z` checks and then the `X` checks of
the grown patch. Every outcome branch is `c X(w) (α|0̄⟩ + β|1̄⟩)` in the grown patch: the logical
state is preserved up to the Pauli frame `X(w)` chosen by the outcomes. -/
theorem surfaceGrow_frame (α β : ℂ) (sX : Fin (Fintype.card (Fin m × Fin (m + 2))) → F2)
    (sZ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → F2) :
    ∃ (w : GrownQubit m → F2) (c : ℂ),
      AncillaMeas.synProj (fun j => Pauli.ofX (grownXChecks m j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (grownZChecks m k)) sZ *ᵥ
            plusPad m (α • (rowBlock m 0).ket 0 + β • (rowBlock m 0).ket 1)) =
        c • (Pauli.toMatrix (Pauli.ofX w) *ᵥ
          (α • (colGrownBlock m).ket 0 + β • (colGrownBlock m).ket 1)) := by
  have hin : plusPad m (α • (rowBlock m 0).ket 0 + β • (rowBlock m 0).ket 1) =
      ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
        (α • cosetW (extW m) 0 + β • cosetW (extW m) (gRow m 0)) := by
    have e0 := plusPad_ket m 0
    have e1 := plusPad_ket m 1
    simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte] at e0 e1
    funext y
    have h0 := congrFun e0 y
    have h1 := congrFun e1 y
    simp only [plusPad, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1 ⊢
    rw [h0, h1]
    ring
  obtain ⟨w, c, hwc⟩ := deform_frame (grownXChecks m) (grownZChecks m) (grown_C_X_eq m)
    (grown_C_Z_eq m) (extW m) (grownXChecks_mem_extW m) (gRow m 0) (gCol m 0)
    (gRow_mem_dual_C_Z m 0) (gCol_mem_dual_C_X m 0) (gRow_dotProduct_gCol m 0 0)
    (gCol_zero_dotProduct_eq_zero m) (numLogical_colGrownCode m) α β sX sZ
  refine ⟨w, ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ * c, ?_⟩
  rw [hin, Matrix.mulVec_smul, Matrix.mulVec_smul, hwc, smul_smul]
  rfl

end Planar

end PatchGrowth
