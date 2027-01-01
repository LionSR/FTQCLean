/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Radius
import FTQCLean.Codes.Quantum.Surface.BoundedErasure
import FTQCLean.Codes.Quantum.Toric.ErasurePauli
import FTQCLean.FT.Decoding.UnionFind.PlanarCode
import FTQCLean.FT.Decoding.UnionFind.ToricCode

/-!
# Theorem 1 of Delfosse–Nickerson for toric and surface codes

The union-find decoder corrects every combination of `t` erased qubits and `s` errors outside the
erasure with `t + 2 s < d` (Delfosse–Nickerson, arXiv:1709.06218v3, Theorem 1). The general
theorem on graphs is `UnionFind.uf_corrects`, and its instances for one part of the error are
`Toric.toric_uf_corrects`, `Toric.toric_uf_corrects_X`
(`FTQCLean/Codes/Quantum/Toric/ErasurePauli.lean`) and `surface_uf_corrects`,
`surface_uf_corrects_X` (`FTQCLean/Codes/Quantum/Surface/BoundedErasure.lean`). There the theorem
for Pauli errors counts `s` once for both parts together.

Here, for a Pauli error `(x, z)`, the number `s` is counted for the two parts separately, so the
hypotheses are `t + 2 s_x < d` and `t + 2 s_z < d`, which are weaker than `t + 2 s < d` for the
support of `(x, z)`.

## Main statements

* `UnionFind.not_pauliFailsAt`: on any two graphs.
* `Toric.toric_not_pauliFailsAt`, `BoundedSurface.Cellulation.surface_not_pauliFailsAt`,
  `SurfaceCode.planar_uf_corrects_pauli`.
-/

open Finset Peeling UnionFind

namespace UnionFind

variable {U V E : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {endsX : E → U × U} {OX : U → Prop} [DecidablePred OX] {endsZ : E → V × V}
  {OZ : V → Prop} [DecidablePred OZ] {SX SZ : Submodule F2 (E → F2)}

/-- The two union-find decoders correct every Pauli error `(x, z)` with `t + 2 s_x < d` and
`t + 2 s_z < d`, if every relative cycle of weight less than `d` is a stabilizer. -/
theorem not_pauliFailsAt {d : ℕ}
    (hdX : ∀ w, relBd endsX OX w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SX)
    (hdZ : ∀ w, relBd endsZ OZ w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ SZ)
    {x z : E → F2} {ε : Finset E} (hx : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < d)
    (hz : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d) :
    ¬ PauliFailsAt endsX OX endsZ OZ SX SZ x z ε := by
  rintro ⟨Fx, σx, Cx, Fz, σz, Cz, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
  exact h7 ⟨uf_corrects hdX hx h1 h2 h3, uf_corrects hdZ hz h4 h5 h6⟩

end UnionFind

namespace Toric

variable {L : ℕ}

/-- **Delfosse–Nickerson, Theorem 1, for the toric code, Pauli errors**: no run of the two
union-find decoders fails if `t + 2 s_x < L` and `t + 2 s_z < L`. -/
theorem toric_not_pauliFailsAt (hL : 2 ≤ L) {x z : Edge L → F2} {ε : Finset (Edge L)}
    (hx : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < L)
    (hz : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < L) :
    ¬ PauliFailsAt plaquetteEnds (fun _ => False) toricEnds (fun _ => False)
      (toricCode L hL).C_X (toricCode L hL).C_Z x z ε :=
  not_pauliFailsAt (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) hx hz

end Toric

namespace BoundedSurface.Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  [DecidableEq E] (K : Cellulation V E F) (R : Finset V) (S : Finset F)

/-- **Delfosse–Nickerson, Theorem 1, for every surface code with boundaries, Pauli errors**: no run
of the two union-find decoders fails if `t + 2 s_x < d` and `t + 2 s_z < d`, where `d` is at most
the distance of the code. -/
theorem surface_not_pauliFailsAt {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance)
    {x z : E → F2} {ε : Finset E} (hx : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < d)
    (hz : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d) :
    ¬ PauliFailsAt K.sides (· ∈ S) K.ends (· ∈ R) (K.code R S).C_X (K.code R S).C_Z x z ε := by
  rw [CSSCode.distance_toStabCode] at hd
  rintro ⟨Fx, σx, Cx, Fz, σz, Cz, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
  exact h7 ⟨K.surface_uf_corrects_X R S (hd.trans (min_le_left _ _)) hx h1 h2 h3,
    K.surface_uf_corrects R S (hd.trans (min_le_right _ _)) hz h4 h5 h6⟩

end BoundedSurface.Cellulation

namespace SurfaceCode

/-- **Delfosse–Nickerson, Theorem 1, for the planar code** of distance `d = m + 1 ≥ 2`: no run of
the two union-find decoders fails if `t + 2 s_x < d` and `t + 2 s_z < d`. -/
theorem planar_uf_corrects_pauli {m : ℕ} (hm : 1 ≤ m) {x z : SurfaceQubit m → F2}
    {ε : Finset (SurfaceQubit m)} (hx : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < m + 1)
    (hz : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < m + 1) :
    ¬ PauliFailsAt planarEndsX (· = none) planarEndsZ (· = none) (surfaceCode m).C_X
      (surfaceCode m).C_Z x z ε :=
  not_pauliFailsAt (mem_C_X_of_relBd hm) (mem_C_Z_of_relBd hm) hx hz

end SurfaceCode
