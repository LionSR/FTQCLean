/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.ErasurePauli
import FTQCLean.Codes.Quantum.Surface.BoundedErasure

/-!
# Theorem 1 of Delfosse–Nickerson for Pauli errors, one bound per sector

Delfosse–Nickerson (arXiv:1709.06218v3, Theorem 1): the union-find decoder corrects any
combination of `t` erased qubits and `s` errors with `t + 2s < d`. The generic statement is
`UnionFind.uf_corrects`; the toric and surface instances are `Toric.toric_uf_corrects`,
`Toric.toric_uf_corrects_X`, `Toric.toric_uf_corrects_pauli` and
`BoundedSurface.Cellulation.surface_uf_corrects`, `surface_uf_corrects_X`,
`surface_uf_corrects_pauli`. The Pauli statements there count the edges outside the erasure on
which the `X` part or the `Z` part is nonzero. The statements here take a separate count for each
part, which is weaker as a hypothesis, since the two decoders run independently:

* `Toric.toric_uf_corrects_pauli_sectors`: the `L × L` toric code, `d = L`.
* `BoundedSurface.Cellulation.surface_uf_corrects_pauli_sectors`: surface codes with boundaries,
  for any `d` at most the distance.

The source states the torus. Clusters meeting an open vertex do not grow (`UnionFind.grow`).

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3, Theorem 1.
-/

open Finset Peeling

namespace Toric

variable {L : ℕ}

/-- **Theorem 1 of Delfosse–Nickerson on the toric code, Pauli errors.** If the `X` part has
`s_X` and the `Z` part `s_Z` edges outside the erasure `ε`, with `|ε| + 2 s_X < L` and
`|ε| + 2 s_Z < L`, union-find decoding on the plaquette graph and on the vertex graph corrects
the error up to stabilizers. -/
theorem toric_uf_corrects_pauli_sectors (hL : 2 ≤ L) {x z : Edge L → F2}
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

/-- **Theorem 1 of Delfosse–Nickerson for surface codes with boundaries, Pauli errors.** If the
`X` part has `s_X` and the `Z` part `s_Z` edges outside the erasure `ε`, with `|ε| + 2 s_X < d`
and `|ε| + 2 s_Z < d`, where `d` is at most the distance, union-find decoding on the dual
cellulation and on the cellulation corrects the error up to stabilizers. -/
theorem surface_uf_corrects_pauli_sectors [DecidableEq E] {d : ℕ}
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
