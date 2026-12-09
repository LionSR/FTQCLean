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

The `X` part is the same statement for the dual cellulation, `K.dual.code S R`, which is the
original code with `X` and `Z` exchanged (`Cellulation.code_dual`).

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

end BoundedSurface.Cellulation
