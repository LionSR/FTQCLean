/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindDistance
import FTQCLean.FT.UnionFind.PlanarCode
import FTQCLean.FT.UnionFind.ToricCode

/-!
# Theorem 1 of Delfosse–Nickerson for toric and surface codes

The union-find decoder corrects every combination of `t` erased qubits and `s` errors outside the
erasure with `t + 2 s < d` (Delfosse–Nickerson, arXiv:1709.06218v3, Theorem 1). The general
theorem on graphs is `UnionFind.uf_corrects`. Here are its instances for the toric code, for every
surface code with boundaries and for the planar code. The case `s = 0` is in
`FTQCLean/Codes/Quantum/ToricErasurePauli.lean` and
`FTQCLean/Codes/Quantum/BoundedSurfaceErasure.lean`.

For a Pauli error `(x, z)` the number `s` is counted for the two parts separately, so a `Y` error
counts once: the hypotheses are `t + 2 s_x < d` and `t + 2 s_z < d`.

## Main statements

* `Toric.toric_uf_corrects`, `Toric.toric_uf_corrects_X`, `Toric.toric_uf_corrects_pauli`.
* `BoundedSurface.Cellulation.surface_uf_corrects`, `surface_uf_corrects_X`,
  `surface_uf_corrects_pauli`.
* `SurfaceCode.planar_uf_corrects_pauli`.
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

/-- **Delfosse–Nickerson, Theorem 1, for the toric code, `Z` errors**: union-find corrects `t`
erased qubits and `s` errors outside the erasure if `t + 2 s < L`. -/
theorem toric_uf_corrects (hL : 2 ≤ L) {z : Edge L → F2} {ε F : Finset (Edge L)}
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < L) (hF : IsForest toricEnds (fun _ => False) F)
    (hs : Spans toricEnds (fun _ => False)
      (ufErasure toricEnds (fun _ => False) (relBd toricEnds (fun _ => False) z) ε) F)
    {σ' : Site L → F2} {C : Edge L → F2}
    (hrun : Run toricEnds (fun _ => False) (F, relBd toricEnds (fun _ => False) z, 0)
      (∅, σ', C)) : z + C ∈ (toricCode L hL).C_Z :=
  uf_corrects (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) hts hF hs hrun

/-- **Delfosse–Nickerson, Theorem 1, for the toric code, `X` errors.** -/
theorem toric_uf_corrects_X (hL : 2 ≤ L) {x : Edge L → F2} {ε F : Finset (Edge L)}
    (hts : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < L)
    (hF : IsForest plaquetteEnds (fun _ => False) F)
    (hs : Spans plaquetteEnds (fun _ => False)
      (ufErasure plaquetteEnds (fun _ => False) (relBd plaquetteEnds (fun _ => False) x) ε) F)
    {σ' : Site L → F2} {C : Edge L → F2}
    (hrun : Run plaquetteEnds (fun _ => False) (F, relBd plaquetteEnds (fun _ => False) x, 0)
      (∅, σ', C)) : x + C ∈ (toricCode L hL).C_X :=
  uf_corrects (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h) hts hF hs hrun

/-- **Delfosse–Nickerson, Theorem 1, for the toric code, Pauli errors**: no run of the two
union-find decoders fails if `t + 2 s_x < L` and `t + 2 s_z < L`. -/
theorem toric_uf_corrects_pauli (hL : 2 ≤ L) {x z : Edge L → F2} {ε : Finset (Edge L)}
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

/-- **Delfosse–Nickerson, Theorem 1, for every surface code with boundaries, `Z` errors**:
union-find corrects `t` erased qubits and `s` errors outside the erasure if `t + 2 s < d ≤ d_Z`. -/
theorem surface_uf_corrects {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).zDistance) {z : E → F2}
    {ε F₀ : Finset E} (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
    (hF : IsForest K.ends (· ∈ R) F₀)
    (hs : Spans K.ends (· ∈ R) (ufErasure K.ends (· ∈ R) (relBd K.ends (· ∈ R) z) ε) F₀)
    {σ' : V → F2} {C : E → F2}
    (hrun : Run K.ends (· ∈ R) (F₀, relBd K.ends (· ∈ R) z, 0) (∅, σ', C)) :
    z + C ∈ (K.code R S).C_Z := by
  have hD := CSSCode.le_zDistance_iff.mp hd
  exact uf_corrects (fun w hw0 hw => hD w ((K.mem_C_X_dual_iff_relBd R S w).2 hw0) hw) hts hF hs
    hrun

/-- **Delfosse–Nickerson, Theorem 1, for every surface code with boundaries, `X` errors.** -/
theorem surface_uf_corrects_X {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).xDistance) {x : E → F2}
    {ε F₀ : Finset E} (hts : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < d)
    (hF : IsForest K.sides (· ∈ S) F₀)
    (hs : Spans K.sides (· ∈ S) (ufErasure K.sides (· ∈ S) (relBd K.sides (· ∈ S) x) ε) F₀)
    {σ' : F → F2} {C : E → F2}
    (hrun : Run K.sides (· ∈ S) (F₀, relBd K.sides (· ∈ S) x, 0) (∅, σ', C)) :
    x + C ∈ (K.code R S).C_X :=
  K.dual.surface_uf_corrects S R hd hts hF hs hrun

/-- **Delfosse–Nickerson, Theorem 1, for every surface code with boundaries, Pauli errors**: no run
of the two union-find decoders fails if `t + 2 s_x < d` and `t + 2 s_z < d`, where `d` is at most
the distance of the code. -/
theorem surface_uf_corrects_pauli {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance)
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
theorem planar_uf_corrects_pauli {m : ℕ} (hm : 1 ≤ m) {x z : PlanarQubit m → F2}
    {ε : Finset (PlanarQubit m)} (hx : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < m + 1)
    (hz : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < m + 1) :
    ¬ PauliFailsAt planarEndsX (· = none) planarEndsZ (· = none) (surfaceCode m).C_X
      (surfaceCode m).C_Z x z ε :=
  not_pauliFailsAt (mem_C_X_of_relBd hm) (mem_C_Z_of_relBd hm) hx hz

end SurfaceCode
