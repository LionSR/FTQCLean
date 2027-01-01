/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Decoding
import FTQCLean.Binary.UnionFind.PeelingML
import FTQCLean.Binary.UnionFind.Radius

/-!
# Peeling and union-find decoding of the toric code

The toric code of the library (`toricCode L hL`, vertex boundary `Toric.boundary`) is the
surface code of the periodic square lattice, the setting of Delfosse–Zémor and
Delfosse–Nickerson. This file presents the lattice as a graph `toricEnds : Edge L → Site L ×
Site L` (horizontal edge `(i, j)` from `(i, j)` to `(i - 1, j)`, vertical edge `(i, j)` from
`(i, j)` to `(i, j + 1)`, matching the incidences of `Toric.boundary`), with no open vertex, and
specializes the decoders.

## Main results

* `relBd_toricEnds`: the relative boundary of the graph is the vertex boundary of the toric code.
* `toric_peeling_isML`: **peeling is a maximum-likelihood erasure decoder for the toric code**
  (Delfosse–Zémor, Theorem 1, for the `Z` part; the stabilizer space is the space of face
  boundaries `(toricCode L hL).C_Z`).
* `toric_uf_corrects`: **union-find decoding corrects `t` erased edges and `s` `Z` errors when
  `t + 2s < L`** (Delfosse–Nickerson, Theorem 1 with `d = L`), using the `Z` distance
  `zDistance_toricCode`.

Sources: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Theorem 1; N. Delfosse and N. H.
Nickerson, arXiv:1709.06218v3, Theorem 1; Gottesman (2026 draft), §17.1 (the toric code).
-/

open Finset Peeling

namespace Toric

variable {L : ℕ}

/-- The toric lattice as a graph: the ends of each edge, matching `Toric.boundary`. -/
def toricEnds : Edge L → Site L × Site L
  | .inl (i, j) => ((i, j), ((finRotate L).symm i, j))
  | .inr (i, j) => ((i, j), (i, finRotate L j))

theorem sum_mul_single_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → F2) (a : α) :
    ∑ x, f x * (Pi.single x (1 : F2) : α → F2) a = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (mem_univ a) h

/-- **The relative boundary of the toric graph is the vertex boundary of the toric code.** -/
theorem relBd_toricEnds :
    relBd (toricEnds (L := L)) (fun _ => False) = boundary := by
  refine LinearMap.ext fun z => funext fun v => ?_
  rw [relBd_apply]
  simp only [ite_false]
  rw [Fintype.sum_sum_type]
  simp only [toricEnds, EndpointPairing.mark, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [Prod.mk.eta]
  rw [sum_mul_single_eq (fun x : Site L => z (.inl x)),
    sum_mul_single_eq (fun x : Site L => z (.inr x))]
  have h2 : ∑ x : Site L, z (.inl x) *
      (Pi.single ((finRotate L).symm x.1, x.2) (1 : F2) : Site L → F2) v =
      z (.inl (finRotate L v.1, v.2)) := by
    rw [Finset.sum_eq_single (finRotate L v.1, v.2)]
    · simp only [Equiv.symm_apply_apply, Prod.mk.eta, Pi.single_eq_same, mul_one]
    · intro b _ hb
      have : ((finRotate L).symm b.1, b.2) ≠ v := by
        intro h
        apply hb
        rw [← h]
        simp only [Equiv.apply_symm_apply]
      rw [Pi.single_eq_of_ne (Ne.symm this), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h4 : ∑ x : Site L, z (.inr x) *
      (Pi.single (x.1, finRotate L x.2) (1 : F2) : Site L → F2) v =
      z (.inr (v.1, (finRotate L).symm v.2)) := by
    rw [Finset.sum_eq_single (v.1, (finRotate L).symm v.2)]
    · simp only [Equiv.apply_symm_apply, Prod.mk.eta, Pi.single_eq_same, mul_one]
    · intro b _ hb
      have : (b.1, finRotate L b.2) ≠ v := by
        intro h
        apply hb
        rw [← h]
        simp only [Equiv.symm_apply_apply]
      rw [Pi.single_eq_of_ne (Ne.symm this), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [h2, h4]
  rfl

/-- **Peeling is a maximum-likelihood erasure decoder for the toric code** (Delfosse–Zémor,
Theorem 1, `Z` part). Let `F` be a spanning forest of the erasure `ε` in the toric lattice. A
decoder that returns on every realised syndrome the result of a complete run of the peeling loop
on `F` succeeds, up to face boundaries, on at least as many `Z` errors inside `ε` as any decoder
`D`. -/
theorem toric_peeling_isML (hL : 2 ≤ L) {ε F : Finset (Edge L)}
    (hF : IsForest toricEnds (fun _ => False) F) (hs : Spans toricEnds (fun _ => False) ε F)
    {D₀ : (Site L → F2) → (Edge L → F2)}
    (hD₀ : ∀ σ ∈ ErasureML.realised (supp ε).toAddSubgroup
        (relBd toricEnds (fun _ => False)).toAddMonoidHom,
      ∃ σ', Run toricEnds (fun _ => False) (F, σ, 0) (∅, σ', D₀ σ))
    (D : (Site L → F2) → (Edge L → F2)) :
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_Z.toAddSubgroup
      boundary.toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_Z.toAddSubgroup
      boundary.toAddMonoidHom D₀ := by
  have hS : (toricCode L hL).C_Z ≤ LinearMap.ker (relBd toricEnds (fun _ => False)) := by
    intro x hx
    rw [LinearMap.mem_ker, relBd_toricEnds]
    obtain ⟨a, rfl⟩ := (mem_zStabilizers_iff hL x).1 hx
    exact boundary_faceBoundary hL a
  have := peeling_isML hF hs hS hD₀ D
  rwa [relBd_toricEnds] at this

/-- **Union-find decoding corrects `t` erased edges and `s` `Z` errors on the toric code when
`t + 2s < L`** (Delfosse–Nickerson, Theorem 1 with `d = L`): the residual of the error and the
correction is a product of face operators. The error is arbitrary on the erased edges. -/
theorem toric_uf_corrects (hL : 2 ≤ L) {z : Edge L → F2} {ε F : Finset (Edge L)}
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < L)
    (hF : IsForest toricEnds (fun _ => False) F)
    (hs : Spans toricEnds (fun _ => False)
      (UnionFind.ufErasure toricEnds (fun _ => False)
        (relBd toricEnds (fun _ => False) z) ε) F)
    {σ' : Site L → F2} {C : Edge L → F2}
    (hrun : Run toricEnds (fun _ => False) (F, relBd toricEnds (fun _ => False) z, 0)
      (∅, σ', C)) :
    z + C ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  refine UnionFind.uf_corrects (d := L) (fun w hw0 hw => hd w ?_ hw) hts hF hs hrun
  rw [relBd_toricEnds] at hw0
  exact (mem_dual_xStabilizers_iff hL w).2 hw0

/-- A vertex cycle of weight below `L` is a `Z` stabilizer. -/
theorem mem_C_Z_of_relBd (hL : 2 ≤ L) (w : Edge L → F2)
    (hw0 : relBd toricEnds (fun _ => False) w = 0) (hw : #(univ.filter (w · ≠ 0)) < L) :
    w ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  rw [relBd_toricEnds] at hw0
  exact hd w ((mem_dual_xStabilizers_iff hL w).2 hw0) hw

end Toric
