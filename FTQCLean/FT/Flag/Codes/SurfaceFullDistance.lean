/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.WeightFour
import FTQCLean.FT.Flag.Schedules.Grid
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes

/-!
# Flag error correction of the rotated surface code to its full distance

On the rotated surface code of distance `2 m + 1` every `X`-type logical operator meets every
row and every `Z`-type logical operator meets every column. Each check, measured by a
two-ancilla flagged circuit on its (at most four) qubits, acts on two rows and two columns. By
`flagDistinguishable_of_grid` the flagged errors are distinguishable for `t ≤ m` faults, and since
the two-ancilla circuit on at most four gates is a `t`-flag gadget for every `t`, the
block-restart flag protocol is fault tolerant for `t ≤ m` faults with two ancillas per check, for
**every** gate order (`flagCircuitShorEC_isFTEC_rotatedSurface`).

## Main statements

* `PauliFrame.rotatedSurfaceCode_xLogical_meets_row`,
  `PauliFrame.rotatedSurfaceCode_zLogical_meets_col`: the crossing properties.
* `PauliFrame.flagCircuitShorEC_isFTEC_rotatedSurface`: ECRP and ECCP for `t ≤ m` faults, for any
  two-ancilla circuits measuring a generating set of checks, each on at most four qubits in two
  rows and two columns.
-/

open Finset Matrix

namespace PauliFrame

/-! ### Crossing properties of the rotated surface code -/

section Crossing

variable (m : ℕ)

/-- An `X`-type logical operator of the rotated surface code meets every row. -/
theorem rotatedSurfaceCode_xLogical_meets_row {x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2}
    (hx : x ∈ (rotatedSurfaceCode m).C_Z.dual) (hnot : x ∉ (rotatedSurfaceCode m).C_X)
    (r : Fin (2 * m + 1)) : ∃ c : Fin (2 * m + 1), x (r, c) ≠ 0 := by
  have hdot : x ⬝ᵥ rotZLog m = 1 := dotProduct_rotZLog_eq_one_of_notMem_C_X m hx hnot
  have hdiff := rotZRow_add_rotZLog_mem_C_Z m r
  have horth : (rotZRow m r + rotZLog m) ⬝ᵥ x = 0 := LinearCode.mem_dual.1 hx _ hdiff
  rw [add_dotProduct, dotProduct_comm (rotZRow m r), dotProduct_comm (rotZLog m), hdot] at horth
  have hxr : x ⬝ᵥ rotZRow m r = 1 := by
    generalize x ⬝ᵥ rotZRow m r = v at horth ⊢
    revert v horth; decide
  by_contra hall
  push Not at hall
  have h0 : x ⬝ᵥ rotZRow m r = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type, rotZRow]
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun c' _ => ?_
    by_cases hrr' : r' = r
    · subst hrr'; simp [hall c']
    · simp [hrr']
  rw [h0] at hxr
  exact zero_ne_one hxr

/-- A `Z`-type logical operator of the rotated surface code meets every column. -/
theorem rotatedSurfaceCode_zLogical_meets_col {z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2}
    (hz : z ∈ (rotatedSurfaceCode m).C_X.dual) (hnot : z ∉ (rotatedSurfaceCode m).C_Z)
    (k : Fin (2 * m + 1)) : ∃ r : Fin (2 * m + 1), z (r, k) ≠ 0 := by
  let e := gridRot90 m
  let revCheck : (Fin (2 * m + 2) × Fin m) ≃ (Fin (2 * m + 2) × Fin m) :=
    Equiv.prodCongr (Equiv.ofBijective Fin.rev Fin.rev_bijective)
      (Equiv.ofBijective Fin.rev Fin.rev_bijective)
  have hrev_invol : ∀ k, revCheck (revCheck k) = k := fun ⟨a, j⟩ => by
    simp [revCheck]
  have hrotHZ_e : ∀ k q, rotHZ m k (e q) = rotHX m (revCheck k) q := by
    intro ⟨a, j⟩ ⟨r, c⟩
    exact rotHX_comp_rot180 m a j r c
  have hrotHX_symm : ∀ k q, rotHX m k (e.symm q) = rotHZ m (revCheck k) q := by
    intro k q
    have h := hrotHZ_e (revCheck k) (e.symm q)
    rw [e.apply_symm_apply, hrev_invol] at h
    exact h.symm
  -- `z ∘ e` is an `X`-type logical operator
  have hz' : z ∘ e ∈ (rotatedSurfaceCode m).C_Z.dual := by
    have hzX : rotHX m *ᵥ z = 0 := by
      rw [rotatedSurfaceCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] at hz
      exact hz
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    have hcomp : rotHZ m *ᵥ (z ∘ e) = rotHX m *ᵥ z := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      have hsub : ∀ p, rotHZ m k p = rotHX m k (e p) := fun _ => rfl
      simp_rw [hsub]
      exact Fintype.sum_equiv e (fun p => rotHX m k (e p) * z (e p))
        (fun q => rotHX m k q * z q) (fun _ => rfl)
    rw [hcomp, hzX]
  have hnot' : z ∘ e ∉ (rotatedSurfaceCode m).C_X := by
    intro hmem
    apply hnot
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator] at hmem
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c ∘ revCheck, ?_⟩
    funext q
    have hq := congrFun hc (e.symm q)
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, e.apply_symm_apply] at hq ⊢
    rw [← hq]
    have h1 : ∀ k, c k * rotHX m k (e.symm q) = c k * rotHZ m (revCheck k) q := fun k => by
      rw [hrotHX_symm]
    simp_rw [h1]
    exact (Fintype.sum_equiv revCheck (fun k => c k * rotHZ m (revCheck k) q)
      (fun k => c (revCheck k) * rotHZ m k q) (fun k => by rw [hrev_invol])).symm
  obtain ⟨c, hc⟩ := rotatedSurfaceCode_xLogical_meets_row m hz' hnot' k.rev
  refine ⟨c, ?_⟩
  simpa [e] using hc

end Crossing

/-! ### The flag protocol on the rotated surface code -/

section Protocol

/-- A transported vector lives on the image of the positions. -/
theorem support_push_subset {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (pos : κ → ι)
    (v : Symp κ F2) : Symp.support (push pos v) ⊆ univ.image pos := by
  intro i hi
  by_contra hn
  have h0 : univ.filter (fun k => pos k = i) = ∅ := Finset.filter_eq_empty_iff.2 fun k _ hk =>
    hn (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
  refine Symp.notMem_support.2 ⟨?_, ?_⟩ hi
  · change Symp.x (push pos v) i = 0
    rw [x_push, h0, Finset.sum_empty]
  · change Symp.z (push pos v) i = 0
    rw [z_push, h0, Finset.sum_empty]

variable {m : ℕ} {wd : ℕ → ℕ}

/-- The geometric conditions of `flagDistinguishable_of_grid` for the rotated surface code. -/
theorem rotatedSurface_hX (u : Fin (2 * m + 1) × Fin (2 * m + 1) → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual (rotatedSurfaceCode m).toStabCode.hat)
    (hcard : ((univ.filter fun i => u i ≠ 0).image Prod.fst).card < 2 * m + 1) :
    Symp.mk u 0 ∈ (rotatedSurfaceCode m).toStabCode.hat := by
  rw [CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨?_, (rotatedSurfaceCode m).C_Z.zero_mem⟩
  by_contra hn
  have hall : (univ : Finset (Fin (2 * m + 1))) ⊆ (univ.filter fun i => u i ≠ 0).image Prod.fst :=
    fun r _ => by
      obtain ⟨c, hc⟩ := rotatedSurfaceCode_xLogical_meets_row m hu.1 hn r
      exact Finset.mem_image.2 ⟨(r, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩
  have := Finset.card_le_card hall
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem rotatedSurface_hZ (u : Fin (2 * m + 1) × Fin (2 * m + 1) → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual (rotatedSurfaceCode m).toStabCode.hat)
    (hcard : ((univ.filter fun i => u i ≠ 0).image Prod.snd).card < 2 * m + 1) :
    Symp.mk 0 u ∈ (rotatedSurfaceCode m).toStabCode.hat := by
  rw [CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨(rotatedSurfaceCode m).C_X.zero_mem, ?_⟩
  by_contra hn
  have hall : (univ : Finset (Fin (2 * m + 1))) ⊆ (univ.filter fun i => u i ≠ 0).image Prod.snd :=
    fun k _ => by
      obtain ⟨r, hr⟩ := rotatedSurfaceCode_zLogical_meets_col m hu.2 hn k
      exact Finset.mem_image.2 ⟨(r, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩
  have := Finset.card_le_card hall
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Flag error correction of the rotated surface code to its full distance with two ancillas
per check.** For distance `2 m + 1` and `t ≤ m` faults, any two-ancilla flagged circuits measuring
a generating set of checks, each on at most four qubits lying in two rows and two columns, in any
gate order: the block-restart flag protocol with `N ≥ (t + 1)²` rounds per block and `B ≥ t + 1`
blocks satisfies ECRP and ECCP for `t` faults. -/
theorem flagCircuitShorEC_isFTEC_rotatedSurface {t : ℕ} (ht : t ≤ m) {M : ℕ}
    (C : (j : ℕ) → FlagCircuit (Fin (2 * m + 1) × Fin (2 * m + 1)) (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin M => (C j).pauli) =
      (rotatedSurfaceCode m).toStabCode.hat)
    (hw : ∀ j < M, wd j ≤ 4)
    (hrow : ∀ j < M, ((univ.image (C j).pos).image Prod.fst).card ≤ 2)
    (hcol : ∀ j < M, ((univ.image (C j).pos).image Prod.snd).card ≤ 2) {N B : ℕ}
    (hN : (t + 1) * (t + 1) ≤ N) (hB : t + 1 ≤ B) :
    (flagShorEC (fun j => (C j).flagGadget) M (fun j => (C j).pauli) (circuitFlagged M C)
      t N B).IsFTEC (rotatedSurfaceCode m).toStabCode.hat t := by
  refine flagCircuitShorEC_isFTEC_weightFour (StabCode.hat_le_dual _) C hM hw ?_ hN hB
  refine flagDistinguishable_of_grid (rotatedSurfaceCode m).isCSS_hat Prod.fst Prod.snd
    (N := 2 * m + 1) (by omega) rotatedSurface_hX rotatedSurface_hZ
    (fun j => if j < M then univ.image (C j).pos else ∅) ?_ ?_ ?_
  · intro j c v h hh
    unfold circuitFlagged at hh
    split_ifs at hh with hj
    · obtain ⟨φ, -, -, rfl⟩ := hh
      simp only [hj, ↓reduceIte]
      exact support_push_subset _ _
    · exact absurd hh (Set.notMem_empty _)
  · intro j
    split_ifs with hj
    · exact hrow j hj
    · simp
  · intro j
    split_ifs with hj
    · exact hcol j hj
    · simp

end Protocol

end PauliFrame
