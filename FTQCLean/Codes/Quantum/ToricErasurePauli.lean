/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricErasure
import FTQCLean.Codes.Quantum.ToricDual

/-!
# Erasure decoding of `X` errors and of Pauli errors on the toric code

`FTQCLean/Codes/Quantum/ToricErasure.lean` treats `Z` errors, whose syndrome lives on the
vertices. An `X` error is detected by the plaquettes (`Toric.plaquetteBoundary`). This file
presents the plaquettes as a graph on the same edge set, `plaquetteEnds` (the toric graph moved
by the HGP factor swap, with the coordinates of each site exchanged), whose relative boundary is
the plaquette syndrome. Peeling and union-find then decode `X` errors, and the two decoders
together decode Pauli errors.

## Main results

* `relBd_plaquetteEnds`: the relative boundary of the plaquette graph is the plaquette syndrome.
* `toric_peeling_isML_X`: peeling is a maximum-likelihood erasure decoder for `X` errors.
* `toric_peeling_isML_pauli`: **peeling on both graphs is a maximum-likelihood erasure decoder
  for Pauli errors** on the toric code (Delfosse–Zémor, Theorem 1). The Pauli errors supported
  in the erasure are counted as pairs `(x, z)`; success means `x + C_x ∈ C_X` and
  `z + C_z ∈ C_Z`.
* `toric_uf_corrects_X`, `toric_uf_corrects_pauli`: union-find decoding corrects `t` erased edges
  and `s` Pauli errors when `t + 2s < L` (Delfosse–Nickerson, Theorem 1 with `d = L`).

Sources: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Theorem 1; N. Delfosse and N. H.
Nickerson, arXiv:1709.06218v3, Theorem 1; Gottesman (2026 draft), §17.1.
-/

open Finset Peeling

namespace Toric

variable {L : ℕ}

/-- The edge relabelling of the HGP factor swap (`dualChain e = e ∘ edgeSwap`). -/
abbrev edgeSwap : Edge L ≃ Edge L := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

/-- The plaquette lattice as a graph on the physical edges: the ends of the edge `q` are the two
plaquettes it borders. -/
def plaquetteEnds (q : Edge L) : Site L × Site L :=
  ((toricEnds (edgeSwap.symm q)).1.swap, (toricEnds (edgeSwap.symm q)).2.swap)

theorem single_swap_apply (a p : Site L) :
    (Pi.single a.swap (1 : F2) : Site L → F2) p = (Pi.single a (1 : F2) : Site L → F2) p.swap := by
  by_cases h : a = p.swap
  · subst h; simp
  · rw [Pi.single_eq_of_ne (fun h' => h (by rw [h', Prod.swap_swap])),
      Pi.single_eq_of_ne (Ne.symm h)]

/-- **The relative boundary of the plaquette graph is the plaquette syndrome.** -/
theorem relBd_plaquetteEnds (e : Edge L → F2) :
    relBd (plaquetteEnds (L := L)) (fun _ => False) e = plaquetteBoundary e := by
  funext p
  rw [relBd_apply, plaquetteBoundary, ← relBd_toricEnds, relBd_apply]
  simp only [ite_false]
  simp only [plaquetteEnds, EndpointPairing.mark, Pi.add_apply, single_swap_apply]
  rw [← Equiv.sum_comp edgeSwap]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The `X` stabilizers have no plaquette syndrome. -/
theorem C_X_le_ker (hL : 2 ≤ L) :
    (toricCode L hL).C_X ≤ LinearMap.ker (relBd plaquetteEnds (fun _ => False)) := by
  intro x hx
  rw [LinearMap.mem_ker, relBd_plaquetteEnds]
  obtain ⟨a, ha⟩ := (mem_zStabilizers_iff hL _).1 ((mem_xStabilizers_iff_dual hL x).1 hx)
  funext p
  simp only [plaquetteBoundary, ← ha, boundary_faceBoundary hL a, Pi.zero_apply]

/-- A plaquette cycle of weight below `L` is an `X` stabilizer. -/
theorem mem_C_X_of_relBd (hL : 2 ≤ L) (w : Edge L → F2)
    (hw0 : relBd plaquetteEnds (fun _ => False) w = 0) (hw : hammingNorm w < L) :
    w ∈ (toricCode L hL).C_X := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  rw [mem_xStabilizers_iff_dual]
  refine hd (dualChain w) ((mem_dual_xStabilizers_iff hL _).2 ?_) (by simpa using hw)
  rw [relBd_plaquetteEnds] at hw0
  funext v
  simpa [plaquetteBoundary] using congrFun hw0 v.swap

/-- **Peeling is a maximum-likelihood erasure decoder for `X` errors on the toric code**
(Delfosse–Zémor, Theorem 1, `X` part), with the plaquette graph and the `X` stabilizers. -/
theorem toric_peeling_isML_X (hL : 2 ≤ L) {ε F : Finset (Edge L)}
    (hF : IsForest plaquetteEnds (fun _ => False) F)
    (hs : Spans plaquetteEnds (fun _ => False) ε F)
    {D₀ : (Site L → F2) → (Edge L → F2)}
    (hD₀ : ∀ σ ∈ ErasureML.realised (supp ε).toAddSubgroup
        (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom,
      ∃ σ', Run plaquetteEnds (fun _ => False) (F, σ, 0) (∅, σ', D₀ σ))
    (D : (Site L → F2) → (Edge L → F2)) :
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_X.toAddSubgroup
      (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_X.toAddSubgroup
      (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom D₀ :=
  peeling_isML hF hs (C_X_le_ker hL) hD₀ D

/-- The syndrome map of Pauli errors `(x, z)`: plaquette syndrome of `x`, vertex syndrome
of `z`. -/
noncomputable def pauliSyndrome :
    (Edge L → F2) × (Edge L → F2) →+ (Site L → F2) × (Site L → F2) :=
  (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom.prodMap
    (relBd toricEnds (fun _ => False)).toAddMonoidHom

/-- **Peeling is a maximum-likelihood erasure decoder for Pauli errors on the toric code**
(Delfosse–Zémor, Theorem 1). Let `Fx`, `Fz` be spanning forests of the erasure `ε` in the
plaquette and the vertex graph. The decoder that peels the plaquette syndrome on `Fx` and the
vertex syndrome on `Fz` succeeds, up to stabilizers, on at least as many Pauli errors supported
in `ε` as any decoder `D`: under uniformly random Pauli errors on the erasure it is a
maximum-likelihood decoder. -/
theorem toric_peeling_isML_pauli (hL : 2 ≤ L) {ε Fx Fz : Finset (Edge L)}
    (hFx : IsForest plaquetteEnds (fun _ => False) Fx)
    (hsx : Spans plaquetteEnds (fun _ => False) ε Fx)
    (hFz : IsForest toricEnds (fun _ => False) Fz)
    (hsz : Spans toricEnds (fun _ => False) ε Fz)
    {Dx Dz : (Site L → F2) → (Edge L → F2)}
    (hDx : ∀ σ, ∃ σ', Run plaquetteEnds (fun _ => False) (Fx, σ, 0) (∅, σ', Dx σ))
    (hDz : ∀ σ, ∃ σ', Run toricEnds (fun _ => False) (Fz, σ, 0) (∅, σ', Dz σ))
    (D : (Site L → F2) × (Site L → F2) → (Edge L → F2) × (Edge L → F2)) :
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((toricCode L hL).C_X.toAddSubgroup.prod (toricCode L hL).C_Z.toAddSubgroup)
      pauliSyndrome D ≤
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((toricCode L hL).C_X.toAddSubgroup.prod (toricCode L hL).C_Z.toAddSubgroup)
      pauliSyndrome (fun σ => (Dx σ.1, Dz σ.2)) := by
  classical
  have hSz : (toricCode L hL).C_Z ≤ LinearMap.ker (relBd toricEnds (fun _ => False)) := by
    intro x hx
    rw [LinearMap.mem_ker, relBd_toricEnds]
    obtain ⟨a, rfl⟩ := (mem_zStabilizers_iff hL x).1 hx
    exact boundary_faceBoundary hL a
  refine ErasureML.success_le_success ?_ (fun σ hσ => ?_) D
  · intro xz hxz
    rw [AddSubgroup.mem_prod] at hxz
    exact Prod.ext (C_X_le_ker hL hxz.1) (hSz hxz.2)
  · unfold ErasureML.realised at hσ
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.1 hσ
    have hxz : x ∈ supp ε ∧ z ∈ supp ε := by simpa [AddSubgroup.mem_prod] using hxz
    obtain ⟨σx, hrx⟩ := hDx (relBd plaquetteEnds (fun _ => False) x)
    obtain ⟨σz, hrz⟩ := hDz (relBd toricEnds (fun _ => False) z)
    obtain ⟨-, hAx, hσx⟩ := (peeling_decoder hFx hsx hxz.1).2.1 σx _ hrx
    obtain ⟨-, hAz, hσz⟩ := (peeling_decoder hFz hsz hxz.2).2.1 σz _ hrz
    exact ⟨AddSubgroup.mem_prod.2 ⟨hAx, hAz⟩, Prod.ext hσx hσz⟩

/-- **Union-find decoding corrects `t` erased edges and `s` `X` errors on the toric code when
`t + 2s < L`** (Delfosse–Nickerson, Theorem 1 with `d = L`, `X` part). -/
theorem toric_uf_corrects_X (hL : 2 ≤ L) {x : Edge L → F2} {ε F : Finset (Edge L)}
    (hts : #ε + 2 * #(univ.filter (x · ≠ 0) \ ε) < L)
    (hF : IsForest plaquetteEnds (fun _ => False) F)
    (hs : Spans plaquetteEnds (fun _ => False)
      (UnionFind.ufErasure plaquetteEnds (fun _ => False)
        (relBd plaquetteEnds (fun _ => False) x) ε) F)
    {σ' : Site L → F2} {C : Edge L → F2}
    (hrun : Run plaquetteEnds (fun _ => False) (F, relBd plaquetteEnds (fun _ => False) x, 0)
      (∅, σ', C)) :
    x + C ∈ (toricCode L hL).C_X :=
  UnionFind.uf_corrects (d := L) (fun w hw0 hw => mem_C_X_of_relBd hL w hw0 hw) hts hF hs hrun

/-- **Union-find decoding corrects `t` erased edges and `s` Pauli errors on the toric code when
`t + 2s < L`** (Delfosse–Nickerson, Theorem 1 with `d = L`): run on the plaquette graph for the `X`
part and on the vertex graph for the `Z` part, the residual is a stabilizer. The error is arbitrary
on the erased edges. -/
theorem toric_uf_corrects_pauli (hL : 2 ≤ L) {x z : Edge L → F2}
    {ε Fx Fz : Finset (Edge L)}
    (hts : #ε + 2 * #((univ.filter fun e => x e ≠ 0 ∨ z e ≠ 0) \ ε) < L)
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
  ⟨toric_uf_corrects_X hL (lt_of_le_of_lt (by gcongr; tauto) hts) hFx hsx hrx,
    toric_uf_corrects hL (lt_of_le_of_lt (by gcongr; tauto) hts) hFz hsz hrz⟩

end Toric
