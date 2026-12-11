/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BoundedSurfaceCodes
import FTQCLean.Binary.PeelingML
import FTQCLean.Binary.UnionFind

/-!
# Peeling and union-find decoding of surface codes with boundaries

Delfosse–Zémor's "Surfaces with boundaries" (arXiv:1703.01517v1, Algorithm 2, Theorem 2) treat
a surface code whose open boundary vertices carry no `X_v` check. In the library this is
`BoundedSurface.Cellulation.code R S`: qubits on the edges, `X_v` on the vertices outside the
rough boundaries `R`, `Z_f` on the faces outside the smooth boundaries `S`. The open vertices are
therefore `R`, and the syndrome of a `Z` error is its relative boundary with `O = R`.

## Main results

* `relBd_apply_eq`: the relative boundary at a vertex outside `R` is the outcome of the check
  `X_v`; it vanishes on `R`.
* `mem_C_X_dual_iff_relBd`: a `Z` operator commutes with the stabilizer iff it is a relative
  cycle.
* `surface_peeling_isML`: **Theorem 2 of Delfosse–Zémor** for every surface code with
  boundaries, `Z` part: peeling a spanning relative forest of the erasure is a
  maximum-likelihood erasure decoder.
* `surface_uf_corrects_erasure`: **Theorem 1 of Delfosse–Nickerson with `s = 0`** for every
  surface code with boundaries: the union-find decoder corrects every `Z` error inside an
  erasure of fewer than `d_Z` edges.

* `surface_peeling_isML_X`, `surface_uf_corrects_erasure_X`: the `X` part, from the dual
  cellulation `K.dual.code S R`, which is the original code with `X` and `Z` exchanged
  (`Cellulation.code_dual`): the syndrome of an `X` error is its relative boundary in the graph
  `K.sides`, with the smooth boundaries `S` open.
* `surface_peeling_isML_pauli`, `surface_uf_corrects_pauli_erasure`: the two parts together, for
  Pauli errors `(x, z)` supported in the erasure.

Sources: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Algorithm 2, Theorem 2; N. Delfosse and
N. H. Nickerson, arXiv:1709.06218v3, Theorem 1; Gottesman (2026 draft), §17.1.4.
-/

open Finset Peeling Matrix

namespace BoundedSurface.Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F) (R : Finset V) (S : Finset F)

omit [Fintype V] [Fintype F] in
theorem bd_eq (z : E → F2) (v : V) :
    BoundedSurface.bd K.ends z v = Peeling.bd K.ends z v := by
  rw [Peeling.bd_apply]
  simp only [BoundedSurface.bd, Matrix.mulVec, dotProduct, BoundedSurface.incid]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

omit [Fintype V] [Fintype F] in
/-- The relative boundary with open vertices `R` is the `X`-check syndrome, extended by zero on
the rough boundaries. -/
theorem relBd_apply_eq (z : E → F2) (v : V) :
    relBd K.ends (· ∈ R) z v = if h : v ∈ R then 0 else (K.xChecks R *ᵥ z) ⟨v, h⟩ := by
  rw [relBd_eq_ite]
  split_ifs with h
  · rfl
  · rw [xChecks_mulVec, bd_eq]

/-- A `Z` operator commutes with the stabilizer exactly when it is a relative cycle. -/
theorem mem_C_X_dual_iff_relBd (z : E → F2) :
    z ∈ (K.code R S).C_X.dual ↔ relBd K.ends (· ∈ R) z = 0 := by
  rw [mem_C_X_dual_iff]
  constructor
  · intro h
    funext v
    rw [relBd_eq_ite]
    split_ifs with hv
    · rfl
    · rw [← bd_eq]; exact h v hv
  · intro h v hv
    have := congrFun h v
    rw [relBd_eq_ite] at this
    simp only [hv, ↓reduceIte] at this
    rw [bd_eq]; exact this

theorem C_Z_le_ker : (K.code R S).C_Z ≤ LinearMap.ker (relBd K.ends (· ∈ R)) := fun z hz =>
  (K.mem_C_X_dual_iff_relBd R S z).1 ((K.code R S).C_Z_le_C_X_dual hz)

/-- **Theorem 2 of Delfosse–Zémor for surface codes with boundaries** (`Z` part). Let `F₀` be a
spanning relative forest of the erasure `ε`, the rough boundaries `R` being the open vertices. A
decoder returning on every realised syndrome the result of a complete run of the peeling loop on
`F₀` succeeds, up to `Z` stabilizers, on at least as many `Z` errors inside `ε` as any decoder. -/
theorem surface_peeling_isML [DecidableEq E] {ε F₀ : Finset E}
    (hF : IsForest K.ends (· ∈ R) F₀) (hs : Spans K.ends (· ∈ R) ε F₀)
    {D₀ : (V → F2) → (E → F2)}
    (hD₀ : ∀ σ ∈ ErasureML.realised (supp ε).toAddSubgroup
        (relBd K.ends (· ∈ R)).toAddMonoidHom,
      ∃ σ', Run K.ends (· ∈ R) (F₀, σ, 0) (∅, σ', D₀ σ))
    (D : (V → F2) → (E → F2)) :
    ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_Z.toAddSubgroup
      (relBd K.ends (· ∈ R)).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_Z.toAddSubgroup
      (relBd K.ends (· ∈ R)).toAddMonoidHom D₀ :=
  peeling_isML hF hs (K.C_Z_le_ker R S) hD₀ D

/-- **Theorem 1 of Delfosse–Nickerson with `s = 0` for surface codes with boundaries.** If the
`Z` error `z` lies inside an erasure `ε` with fewer than `d` edges, where `d ≤ d_Z`, the
union-find decoder corrects it: the residual is a `Z` stabilizer. -/
theorem surface_uf_corrects_erasure [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).zDistance) {z : E → F2} {ε F₀ : Finset E}
    (hz : z ∈ supp ε) (ht : ε.card < d)
    (hF : IsForest K.ends (· ∈ R) F₀)
    (hs : Spans K.ends (· ∈ R)
      (UnionFind.ufErasure K.ends (· ∈ R) (relBd K.ends (· ∈ R) z) ε) F₀)
    {σ' : V → F2} {C : E → F2}
    (hrun : Run K.ends (· ∈ R) (F₀, relBd K.ends (· ∈ R) z, 0) (∅, σ', C)) :
    z + C ∈ (K.code R S).C_Z := by
  have hD := CSSCode.le_zDistance_iff.mp hd
  exact UnionFind.uf_corrects_erasure
    (fun w hw0 hw => hD w ((K.mem_C_X_dual_iff_relBd R S w).2 hw0) hw) hz ht hF hs hrun

/-! ### The `X` part and Pauli errors, through the dual cellulation -/

/-- **Theorem 2 of Delfosse–Zémor for surface codes with boundaries, `X` part.** The syndrome
of an `X` error is its relative boundary in the dual cellulation (edges join the faces on their
two sides), the smooth boundaries `S` being the open vertices. Peeling a spanning relative
forest of the erasure in that graph is a maximum-likelihood erasure decoder for `X` errors. -/
theorem surface_peeling_isML_X [DecidableEq E] {ε F₀ : Finset E}
    (hF : IsForest K.sides (· ∈ S) F₀) (hs : Spans K.sides (· ∈ S) ε F₀)
    {D₀ : (F → F2) → (E → F2)}
    (hD₀ : ∀ σ ∈ ErasureML.realised (supp ε).toAddSubgroup
        (relBd K.sides (· ∈ S)).toAddMonoidHom,
      ∃ σ', Run K.sides (· ∈ S) (F₀, σ, 0) (∅, σ', D₀ σ))
    (D : (F → F2) → (E → F2)) :
    ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_X.toAddSubgroup
      (relBd K.sides (· ∈ S)).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_X.toAddSubgroup
      (relBd K.sides (· ∈ S)).toAddMonoidHom D₀ :=
  K.dual.surface_peeling_isML S R hF hs hD₀ D

/-- The syndrome map of Pauli errors `(x, z)` on a surface code with boundaries: the relative
boundary of `x` in the dual cellulation (open vertices `S`) and of `z` in the cellulation (open
vertices `R`). -/
noncomputable def pauliSyndrome :
    (E → F2) × (E → F2) →+ (F → F2) × (V → F2) :=
  (relBd K.sides (· ∈ S)).toAddMonoidHom.prodMap (relBd K.ends (· ∈ R)).toAddMonoidHom

/-- **Theorem 2 of Delfosse–Zémor for surface codes with boundaries, Pauli errors.** Peeling the
`X` syndrome on a spanning relative forest `Fx` of the erasure in the dual cellulation and the
`Z` syndrome on a spanning relative forest `Fz` in the cellulation succeeds, up to stabilizers, on
at least as many Pauli errors `(x, z)` supported in the erasure as any decoder: under uniformly
random Pauli errors on the erasure it is a maximum-likelihood decoder. -/
theorem surface_peeling_isML_pauli [DecidableEq E] {ε Fx Fz : Finset E}
    (hFx : IsForest K.sides (· ∈ S) Fx) (hsx : Spans K.sides (· ∈ S) ε Fx)
    (hFz : IsForest K.ends (· ∈ R) Fz) (hsz : Spans K.ends (· ∈ R) ε Fz)
    {Dx : (F → F2) → (E → F2)} {Dz : (V → F2) → (E → F2)}
    (hDx : ∀ σ, ∃ σ', Run K.sides (· ∈ S) (Fx, σ, 0) (∅, σ', Dx σ))
    (hDz : ∀ σ, ∃ σ', Run K.ends (· ∈ R) (Fz, σ, 0) (∅, σ', Dz σ))
    (D : (F → F2) × (V → F2) → (E → F2) × (E → F2)) :
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((K.code R S).C_X.toAddSubgroup.prod (K.code R S).C_Z.toAddSubgroup)
      (K.pauliSyndrome R S) D ≤
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((K.code R S).C_X.toAddSubgroup.prod (K.code R S).C_Z.toAddSubgroup)
      (K.pauliSyndrome R S) (fun σ => (Dx σ.1, Dz σ.2)) := by
  classical
  refine ErasureML.success_le_success ?_ (fun σ hσ => ?_) D
  · intro xz hxz
    rw [AddSubgroup.mem_prod] at hxz
    exact Prod.ext (K.dual.C_Z_le_ker S R hxz.1) (K.C_Z_le_ker R S hxz.2)
  · unfold ErasureML.realised at hσ
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.1 hσ
    have hxz : x ∈ supp ε ∧ z ∈ supp ε := by simpa [AddSubgroup.mem_prod] using hxz
    obtain ⟨σx, hrx⟩ := hDx (relBd K.sides (· ∈ S) x)
    obtain ⟨σz, hrz⟩ := hDz (relBd K.ends (· ∈ R) z)
    obtain ⟨-, hAx, hσx⟩ := (peeling_decoder hFx hsx hxz.1).2.1 σx _ hrx
    obtain ⟨-, hAz, hσz⟩ := (peeling_decoder hFz hsz hxz.2).2.1 σz _ hrz
    exact ⟨AddSubgroup.mem_prod.2 ⟨hAx, hAz⟩, Prod.ext hσx hσz⟩

/-- **Theorem 1 of Delfosse–Nickerson with `s = 0` for surface codes with boundaries, `X`
part.** If the `X` error `x` lies inside an erasure `ε` with fewer than `d` edges, where
`d ≤ d_X`, union-find on the dual cellulation corrects it. -/
theorem surface_uf_corrects_erasure_X [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).xDistance) {x : E → F2} {ε F₀ : Finset E}
    (hx : x ∈ supp ε) (ht : ε.card < d)
    (hF : IsForest K.sides (· ∈ S) F₀)
    (hs : Spans K.sides (· ∈ S)
      (UnionFind.ufErasure K.sides (· ∈ S) (relBd K.sides (· ∈ S) x) ε) F₀)
    {σ' : F → F2} {C : E → F2}
    (hrun : Run K.sides (· ∈ S) (F₀, relBd K.sides (· ∈ S) x, 0) (∅, σ', C)) :
    x + C ∈ (K.code R S).C_X :=
  K.dual.surface_uf_corrects_erasure S R hd hx ht hF hs hrun

/-- **Theorem 1 of Delfosse–Nickerson with `s = 0` for surface codes with boundaries, Pauli
errors.** If both parts of a Pauli error lie inside an erasure with fewer than `d` edges, where
`d` is at most the distance, union-find on the dual cellulation and on the cellulation corrects
it up to stabilizers. -/
theorem surface_uf_corrects_pauli_erasure [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance) {x z : E → F2} {ε Fx Fz : Finset E}
    (hx : x ∈ supp ε) (hz : z ∈ supp ε) (ht : ε.card < d)
    (hFx : IsForest K.sides (· ∈ S) Fx)
    (hsx : Spans K.sides (· ∈ S)
      (UnionFind.ufErasure K.sides (· ∈ S) (relBd K.sides (· ∈ S) x) ε) Fx)
    (hFz : IsForest K.ends (· ∈ R) Fz)
    (hsz : Spans K.ends (· ∈ R)
      (UnionFind.ufErasure K.ends (· ∈ R) (relBd K.ends (· ∈ R) z) ε) Fz)
    {σx : F → F2} {σz : V → F2} {Cx Cz : E → F2}
    (hrx : Run K.sides (· ∈ S) (Fx, relBd K.sides (· ∈ S) x, 0) (∅, σx, Cx))
    (hrz : Run K.ends (· ∈ R) (Fz, relBd K.ends (· ∈ R) z, 0) (∅, σz, Cz)) :
    x + Cx ∈ (K.code R S).C_X ∧ z + Cz ∈ (K.code R S).C_Z := by
  rw [CSSCode.distance_toStabCode] at hd
  exact ⟨K.surface_uf_corrects_erasure_X R S (hd.trans (min_le_left _ _)) hx ht hFx hsx hrx,
    K.surface_uf_corrects_erasure R S (hd.trans (min_le_right _ _)) hz ht hFz hsz hrz⟩

end BoundedSurface.Cellulation
