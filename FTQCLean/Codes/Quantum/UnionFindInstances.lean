/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindTheorem
import FTQCLean.Codes.Quantum.ToricErasurePauli
import FTQCLean.Codes.Quantum.BoundedSurfaceErasure

/-!
# Theorem 1 of Delfosse–Nickerson on the toric code and on surface codes with boundaries

Delfosse–Nickerson (arXiv:1709.06218v3, Theorem 1): the union-find decoder corrects any
combination of `t` erased qubits and `s` errors with `t + 2s < d`. The generic statement is
`UnionFind.uf_corrects`; this file instantiates it.

* `Toric.toric_uf_corrects`, `Toric.toric_uf_corrects_X`, `Toric.toric_uf_corrects_pauli`: the
  `L × L` toric code, `d = L`, for `Z` errors on the vertex graph, `X` errors on the plaquette
  graph, and Pauli errors (each part with its own number of errors outside the erasure).
* `BoundedSurface.Cellulation.surface_uf_corrects`, `surface_uf_corrects_X`,
  `surface_uf_corrects_pauli`: surface codes with boundaries (`Cellulation.code R S`), with the
  rough boundaries `R` as open vertices for `Z` errors and the smooth boundaries `S` as open
  vertices of the dual cellulation for `X` errors, for any `d` at most the relevant distance.

The source states the torus. Clusters meeting an open vertex do not grow (`UnionFind.grow`).

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3, Theorem 1.
-/

open Finset Peeling

namespace Toric

variable {L : ℕ}

/-- **Theorem 1 of Delfosse–Nickerson on the toric code, `Z` errors.** If the `Z` error `z` has
`s` edges outside the erasure `ε` and `|ε| + 2s < L`, union-find decoding on the vertex graph
corrects it: the residual is a product of face operators. -/
theorem toric_uf_corrects (hL : 2 ≤ L) {z : Edge L → F2} {ε F : Finset (Edge L)}
    (htd : ε.card + 2 * #(univ.filter (z · ≠ 0) \ ε) < L)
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
  refine UnionFind.uf_corrects (fun w hw0 hw => hd w ?_ hw) htd hF hs hrun
  rw [relBd_toricEnds] at hw0
  exact (mem_dual_xStabilizers_iff hL w).2 hw0

/-- **Theorem 1 of Delfosse–Nickerson on the toric code, `X` errors.** If the `X` error `x` has
`s` edges outside the erasure `ε` and `|ε| + 2s < L`, union-find decoding on the plaquette graph
corrects it. -/
theorem toric_uf_corrects_X (hL : 2 ≤ L) {x : Edge L → F2} {ε F : Finset (Edge L)}
    (htd : ε.card + 2 * #(univ.filter (x · ≠ 0) \ ε) < L)
    (hF : IsForest plaquetteEnds (fun _ => False) F)
    (hs : Spans plaquetteEnds (fun _ => False)
      (UnionFind.ufErasure plaquetteEnds (fun _ => False)
        (relBd plaquetteEnds (fun _ => False) x) ε) F)
    {σ' : Site L → F2} {C : Edge L → F2}
    (hrun : Run plaquetteEnds (fun _ => False) (F, relBd plaquetteEnds (fun _ => False) x, 0)
      (∅, σ', C)) :
    x + C ∈ (toricCode L hL).C_X :=
  UnionFind.uf_corrects (fun w hw0 hw => mem_C_X_of_relBd hL w hw0 hw) htd hF hs hrun

/-- **Theorem 1 of Delfosse–Nickerson on the toric code, Pauli errors.** If the `X` part has
`s_X` and the `Z` part `s_Z` edges outside the erasure `ε`, with `|ε| + 2 s_X < L` and
`|ε| + 2 s_Z < L`, union-find decoding on the plaquette graph and on the vertex graph corrects
the error up to stabilizers. -/
theorem toric_uf_corrects_pauli (hL : 2 ≤ L) {x z : Edge L → F2}
    {ε Fx Fz : Finset (Edge L)}
    (htx : ε.card + 2 * #(univ.filter (x · ≠ 0) \ ε) < L)
    (htz : ε.card + 2 * #(univ.filter (z · ≠ 0) \ ε) < L)
    (hFx : IsForest plaquetteEnds (fun _ => False) Fx)
    (hsx : Spans plaquetteEnds (fun _ => False)
      (UnionFind.ufErasure plaquetteEnds (fun _ => False)
        (relBd plaquetteEnds (fun _ => False) x) ε) Fx)
    (hFz : IsForest toricEnds (fun _ => False) Fz)
    (hsz : Spans toricEnds (fun _ => False)
      (UnionFind.ufErasure toricEnds (fun _ => False)
        (relBd toricEnds (fun _ => False) z) ε) Fz)
    {σx σz : Site L → F2} {Cx Cz : Edge L → F2}
    (hrx : Run plaquetteEnds (fun _ => False) (Fx, relBd plaquetteEnds (fun _ => False) x, 0)
      (∅, σx, Cx))
    (hrz : Run toricEnds (fun _ => False) (Fz, relBd toricEnds (fun _ => False) z, 0)
      (∅, σz, Cz)) :
    x + Cx ∈ (toricCode L hL).C_X ∧ z + Cz ∈ (toricCode L hL).C_Z :=
  ⟨toric_uf_corrects_X hL htx hFx hsx hrx, toric_uf_corrects hL htz hFz hsz hrz⟩

end Toric

namespace BoundedSurface.Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F) (R : Finset V) (S : Finset F)

/-- **Theorem 1 of Delfosse–Nickerson for surface codes with boundaries, `Z` errors.** If the
`Z` error `z` has `s` edges outside the erasure `ε` and `|ε| + 2s < d`, where `d ≤ d_Z`,
union-find decoding with the rough boundaries as open vertices corrects it: the residual is a
`Z` stabilizer. -/
theorem surface_uf_corrects [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).zDistance) {z : E → F2} {ε F₀ : Finset E}
    (htd : ε.card + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
    (hF : IsForest K.ends (· ∈ R) F₀)
    (hs : Spans K.ends (· ∈ R)
      (UnionFind.ufErasure K.ends (· ∈ R) (relBd K.ends (· ∈ R) z) ε) F₀)
    {σ' : V → F2} {C : E → F2}
    (hrun : Run K.ends (· ∈ R) (F₀, relBd K.ends (· ∈ R) z, 0) (∅, σ', C)) :
    z + C ∈ (K.code R S).C_Z := by
  have hD := CSSCode.le_zDistance_iff.mp hd
  exact UnionFind.uf_corrects
    (fun w hw0 hw => hD w ((K.mem_C_X_dual_iff_relBd R S w).2 hw0) hw) htd hF hs hrun

/-- **Theorem 1 of Delfosse–Nickerson for surface codes with boundaries, `X` errors.** If the
`X` error `x` has `s` edges outside the erasure `ε` and `|ε| + 2s < d`, where `d ≤ d_X`,
union-find decoding on the dual cellulation, with the smooth boundaries as open vertices,
corrects it. -/
theorem surface_uf_corrects_X [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).xDistance) {x : E → F2} {ε F₀ : Finset E}
    (htd : ε.card + 2 * #(univ.filter (x · ≠ 0) \ ε) < d)
    (hF : IsForest K.sides (· ∈ S) F₀)
    (hs : Spans K.sides (· ∈ S)
      (UnionFind.ufErasure K.sides (· ∈ S) (relBd K.sides (· ∈ S) x) ε) F₀)
    {σ' : F → F2} {C : E → F2}
    (hrun : Run K.sides (· ∈ S) (F₀, relBd K.sides (· ∈ S) x, 0) (∅, σ', C)) :
    x + C ∈ (K.code R S).C_X :=
  K.dual.surface_uf_corrects S R hd htd hF hs hrun

/-- **Theorem 1 of Delfosse–Nickerson for surface codes with boundaries, Pauli errors.** If the
`X` part has `s_X` and the `Z` part `s_Z` edges outside the erasure `ε`, with `|ε| + 2 s_X < d`
and `|ε| + 2 s_Z < d`, where `d` is at most the distance, union-find decoding on the dual
cellulation and on the cellulation corrects the error up to stabilizers. -/
theorem surface_uf_corrects_pauli [DecidableEq E] {d : ℕ}
    (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance) {x z : E → F2} {ε Fx Fz : Finset E}
    (htx : ε.card + 2 * #(univ.filter (x · ≠ 0) \ ε) < d)
    (htz : ε.card + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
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
  exact ⟨K.surface_uf_corrects_X R S (hd.trans (min_le_left _ _)) htx hFx hsx hrx,
    K.surface_uf_corrects R S (hd.trans (min_le_right _ _)) htz hFz hsz hrz⟩

end BoundedSurface.Cellulation
