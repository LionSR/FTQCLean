/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.PeelingRun
import FTQCLean.Codes.Quantum.ToricErasurePauli
import FTQCLean.Codes.Quantum.BoundedSurfaceErasure

/-!
# Linear-time computable erasure decoders for toric and bounded surface codes

This file instantiates the 100% computable linear-time BFS-peeling decoder `Peeling.decodeLinearC`
(`FTQCLean/Binary/PeelingRun.lean`) on:

1. **The toric code** `toricCode L hL` (`2 L²` physical qubits, `L²` vertices, `L²` plaquettes):
   - `Toric.decodeErasureLinearC` (`Z` errors, `≤ 46 L²` operations,
     `Toric.decodeErasureLinearC_isML`),
   - `Toric.decodeErasureXLinearC` (`X` errors, `≤ 46 L²` operations,
     `Toric.decodeErasureXLinearC_isML`),
   - `Toric.decodeErasurePauliLinearC` (full Pauli errors `(x, z)`, `≤ 92 L²` operations,
     `Toric.decodeErasurePauliLinearC_isML`).
2. **Every surface code with boundaries** `BoundedSurface.Cellulation.code R S`:
   - `BoundedSurface.Cellulation.decodeErasureLinearC` (`Z` errors, `≤ 16 |V| + 15 |E|`
     operations, `decodeErasureLinearC_isML`),
   - `BoundedSurface.Cellulation.decodeErasureXLinearC` (`X` errors, `≤ 16 |F| + 15 |E|`
     operations, `decodeErasureXLinearC_isML`),
   - `BoundedSurface.Cellulation.decodeErasurePauliLinearC` (full Pauli errors `(x, z)`,
     `≤ 16 |V| + 16 |F| + 30 |E|` operations, `decodeErasurePauliLinearC_isML`).

Source: N. Delfosse and G. Zémor, *Linear-time maximum likelihood decoding of surface codes over
the quantum erasure channel*, arXiv:1703.01517v1 (Phys. Rev. Research 2, 033042 (2020)),
Algorithms 1 and 2, Theorems 1 and 2.
-/

open Finset Peeling

/-! ### Toric code instances -/

namespace Toric

/-- Computable exhaustive nodup list of all `L²` sites of the `L × L` torus. -/
def siteList (L : ℕ) : List (Site L) :=
  (List.finRange L).flatMap fun i => (List.finRange L).map fun j => (i, j)

/-- Computable exhaustive nodup list of all `2 L²` edges of the `L × L` torus. -/
def edgeList (L : ℕ) : List (Edge L) :=
  (siteList L).map Sum.inl ++ (siteList L).map Sum.inr

theorem mem_siteList {L : ℕ} (v : Site L) : v ∈ siteList L := by
  rcases v with ⟨i, j⟩
  simp [siteList, List.mem_finRange]

theorem nodup_siteList (L : ℕ) : (siteList L).Nodup := by
  unfold siteList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange L).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange L).imp_of_mem fun {i j} _ _ hij => ?_
  intro x hxi hxj
  simp only [List.mem_map, List.mem_finRange, true_and] at hxi hxj
  obtain ⟨_, rfl⟩ := hxi
  obtain ⟨_, h⟩ := hxj
  exact hij (Prod.mk.inj h).1.symm

theorem mem_edgeList {L : ℕ} (e : Edge L) : e ∈ edgeList L := by
  cases e with
  | inl v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, mem_siteList v, rfl⟩)
  | inr v => exact List.mem_append_right _ (List.mem_map.2 ⟨v, mem_siteList v, rfl⟩)

theorem nodup_edgeList (L : ℕ) : (edgeList L).Nodup := by
  unfold edgeList
  rw [List.nodup_append]
  refine ⟨(nodup_siteList L).map Sum.inl_injective,
    (nodup_siteList L).map Sum.inr_injective, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_map] at ha hb
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, rfl⟩ := hb
  cases hab

/-- **Computable linear-time `Z`-erasure decoder on the toric code** (`≤ 46 L²` ops). -/
def decodeErasureLinearC (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    Costed (Edge L → F2) :=
  Peeling.decodeLinearC (toricEnds (L := L)) (fun _ => False) (siteList L) (edgeList L) erased σ

/-- **Computable linear-time `X`-erasure decoder on the toric code** (`≤ 46 L²` ops). -/
def decodeErasureXLinearC (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    Costed (Edge L → F2) :=
  Peeling.decodeLinearC (plaquetteEnds (L := L)) (fun _ => False) (siteList L) (edgeList L)
    erased σ

/-- **Computable linear-time Pauli-erasure decoder on the toric code** (`≤ 92 L²` ops). -/
def decodeErasurePauliLinearC (L : ℕ) (erased : Edge L → Bool)
    (σ : (Site L → F2) × (Site L → F2)) : Costed ((Edge L → F2) × (Edge L → F2)) := do
  let cx ← decodeErasureXLinearC L erased σ.1
  let cz ← decodeErasureLinearC L erased σ.2
  pure (cx, cz)

private theorem card_site_peeling (L : ℕ) : Fintype.card (Site L) = L * L := by
  simp [Site]

private theorem card_edge_peeling (L : ℕ) : Fintype.card (Edge L) = 2 * (L * L) := by
  simp [Edge, Site]; ring

/-- Exact linear-time complexity bound `≤ 46 L²` for `Toric.decodeErasureLinearC`. -/
theorem decodeErasureLinearC_cost_le (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    (decodeErasureLinearC L erased σ).cost ≤ 46 * (L * L) := by
  have h := (Peeling.decodeLinearC_spec (toricEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased σ).2.2.2.1
  rw [card_site_peeling, card_edge_peeling] at h
  change (Peeling.decodeLinearC (toricEnds (L := L)) (fun _ => False) (siteList L) (edgeList L)
    erased σ).cost ≤ _
  omega

/-- Exact linear-time complexity bound `≤ 46 L²` for `Toric.decodeErasureXLinearC`. -/
theorem decodeErasureXLinearC_cost_le (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    (decodeErasureXLinearC L erased σ).cost ≤ 46 * (L * L) := by
  have h := (Peeling.decodeLinearC_spec (plaquetteEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased σ).2.2.2.1
  rw [card_site_peeling, card_edge_peeling] at h
  change (Peeling.decodeLinearC (plaquetteEnds (L := L)) (fun _ => False) (siteList L) (edgeList L)
    erased σ).cost ≤ _
  omega

/-- Exact linear-time complexity bound `≤ 92 L²` for `Toric.decodeErasurePauliLinearC`. -/
theorem decodeErasurePauliLinearC_cost_le (L : ℕ) (erased : Edge L → Bool)
    (σ : (Site L → F2) × (Site L → F2)) :
    (decodeErasurePauliLinearC L erased σ).cost ≤ 92 * (L * L) := by
  have hx := decodeErasureXLinearC_cost_le L erased σ.1
  have hz := decodeErasureLinearC_cost_le L erased σ.2
  change (decodeErasureXLinearC L erased σ.1).cost +
    ((decodeErasureLinearC L erased σ.2).cost + 0) ≤ _
  omega

/-- **Theorem 1 of Delfosse–Zémor (`Z` part), computable linear-time form**:
`Toric.decodeErasureLinearC` is a maximum-likelihood erasure decoder for `toricCode L hL`. -/
theorem decodeErasureLinearC_isML {L : ℕ} (hL : 2 ≤ L) (erased : Edge L → Bool)
    (D : (Site L → F2) → (Edge L → F2)) :
    let ε : Finset (Edge L) := univ.filter fun e => erased e = true
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_Z.toAddSubgroup
      boundary.toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_Z.toAddSubgroup
      boundary.toAddMonoidHom (fun σ => (decodeErasureLinearC L erased σ).val) := by
  obtain ⟨horder, hF, hS, _, _⟩ := Peeling.bfsForestC_spec (toricEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased
  exact toric_peeling_isML hL hF hS (fun σ _ => ⟨_, (peelStackC_run horder σ 0).1⟩) D

/-- **Theorem 1 of Delfosse–Zémor (`X` part), computable linear-time form**:
`Toric.decodeErasureXLinearC` is a maximum-likelihood erasure decoder for `X` errors on
`toricCode L hL`. -/
theorem decodeErasureXLinearC_isML {L : ℕ} (hL : 2 ≤ L) (erased : Edge L → Bool)
    (D : (Site L → F2) → (Edge L → F2)) :
    let ε : Finset (Edge L) := univ.filter fun e => erased e = true
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_X.toAddSubgroup
      (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup (toricCode L hL).C_X.toAddSubgroup
      (relBd plaquetteEnds (fun _ => False)).toAddMonoidHom
      (fun σ => (decodeErasureXLinearC L erased σ).val) := by
  obtain ⟨horder, hF, hS, _, _⟩ := Peeling.bfsForestC_spec (plaquetteEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased
  exact toric_peeling_isML_X hL hF hS (fun σ _ => ⟨_, (peelStackC_run horder σ 0).1⟩) D

/-- **Theorem 1 of Delfosse–Zémor (full Pauli errors), computable linear-time form**:
`Toric.decodeErasurePauliLinearC` is a maximum-likelihood Pauli-erasure decoder for
`toricCode L hL` running in `≤ 92 L²` operations. -/
theorem decodeErasurePauliLinearC_isML {L : ℕ} (hL : 2 ≤ L) (erased : Edge L → Bool)
    (D : (Site L → F2) × (Site L → F2) → (Edge L → F2) × (Edge L → F2)) :
    let ε : Finset (Edge L) := univ.filter fun e => erased e = true
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((toricCode L hL).C_X.toAddSubgroup.prod (toricCode L hL).C_Z.toAddSubgroup)
      pauliSyndrome D ≤
    ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
      ((toricCode L hL).C_X.toAddSubgroup.prod (toricCode L hL).C_Z.toAddSubgroup)
      pauliSyndrome (fun σ => (decodeErasurePauliLinearC L erased σ).val) := by
  obtain ⟨hox, hFx, hSx, _, _⟩ := Peeling.bfsForestC_spec (plaquetteEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased
  obtain ⟨hoz, hFz, hSz, _, _⟩ := Peeling.bfsForestC_spec (toricEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased
  exact toric_peeling_isML_pauli hL hFx hSx hFz hSz
    (fun σ => ⟨_, (peelStackC_run hox σ 0).1⟩)
    (fun σ => ⟨_, (peelStackC_run hoz σ 0).1⟩) D

end Toric

/-! ### Bounded surface-code instances -/

namespace BoundedSurface.Cellulation

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- **Computable linear-time `Z`-erasure decoder** on a surface code with rough boundaries `R`
(Delfosse–Zémor Algorithm 2, `≤ 16 |V| + 15 |E|` ops). -/
def decodeErasureLinearC (K : Cellulation V E F) (R : Finset V)
    (vList : List V) (eList : List E) (erased : E → Bool) (σ : V → F2) : Costed (E → F2) :=
  Peeling.decodeLinearC K.ends (· ∈ R) vList eList erased σ

/-- **Computable linear-time `X`-erasure decoder** on a surface code with smooth boundaries `S`
(Delfosse–Zémor Algorithm 2 on the dual cellulation, `≤ 16 |F| + 15 |E|` ops). -/
def decodeErasureXLinearC (K : Cellulation V E F) (S : Finset F)
    (fList : List F) (eList : List E) (erased : E → Bool) (σ : F → F2) : Costed (E → F2) :=
  Peeling.decodeLinearC K.sides (· ∈ S) fList eList erased σ

/-- **Computable linear-time Pauli-erasure decoder** on a surface code with boundaries `R, S`
(`≤ 16 |V| + 16 |F| + 30 |E|` ops). -/
def decodeErasurePauliLinearC (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    (vList : List V) (fList : List F) (eList : List E) (erased : E → Bool)
    (σ : (F → F2) × (V → F2)) : Costed ((E → F2) × (E → F2)) := do
  let cx ← K.decodeErasureXLinearC S fList eList erased σ.1
  let cz ← K.decodeErasureLinearC R vList eList erased σ.2
  pure (cx, cz)

/-- Linear-time complexity and maximum-likelihood optimality of `decodeErasureLinearC`
(Delfosse–Zémor, Theorem 2, `Z` part). -/
theorem decodeErasureLinearC_spec (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) :
    let ε : Finset E := univ.filter fun e => erased e = true
    (∀ σ, (K.decodeErasureLinearC R vList eList erased σ).cost ≤
      16 * Fintype.card V + 15 * Fintype.card E) ∧
    (∀ D : (V → F2) → (E → F2),
      ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_Z.toAddSubgroup
        (relBd K.ends (· ∈ R)).toAddMonoidHom D ≤
      ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_Z.toAddSubgroup
        (relBd K.ends (· ∈ R)).toAddMonoidHom
        (fun σ => (K.decodeErasureLinearC R vList eList erased σ).val)) := by
  obtain ⟨horder, hF, hS, _, _⟩ := Peeling.bfsForestC_spec K.ends (· ∈ R)
    hvNodup hvAll heNodup heAll erased
  refine ⟨fun σ => (Peeling.decodeLinearC_spec K.ends (· ∈ R)
      hvNodup hvAll heNodup heAll erased σ).2.2.2.1, fun D => ?_⟩
  exact K.surface_peeling_isML R S hF hS (fun σ _ => ⟨_, (peelStackC_run horder σ 0).1⟩) D

/-- Linear-time complexity and maximum-likelihood optimality of `decodeErasureXLinearC`
(Delfosse–Zémor, Theorem 2, `X` part). -/
theorem decodeErasureXLinearC_spec (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) :
    let ε : Finset E := univ.filter fun e => erased e = true
    (∀ σ, (K.decodeErasureXLinearC S fList eList erased σ).cost ≤
      16 * Fintype.card F + 15 * Fintype.card E) ∧
    (∀ D : (F → F2) → (E → F2),
      ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_X.toAddSubgroup
        (relBd K.sides (· ∈ S)).toAddMonoidHom D ≤
      ErasureML.success (supp ε).toAddSubgroup (K.code R S).C_X.toAddSubgroup
        (relBd K.sides (· ∈ S)).toAddMonoidHom
        (fun σ => (K.decodeErasureXLinearC S fList eList erased σ).val)) := by
  obtain ⟨horder, hF, hS, _, _⟩ := Peeling.bfsForestC_spec K.sides (· ∈ S)
    hfNodup hfAll heNodup heAll erased
  refine ⟨fun σ => (Peeling.decodeLinearC_spec K.sides (· ∈ S)
      hfNodup hfAll heNodup heAll erased σ).2.2.2.1, fun D => ?_⟩
  exact K.surface_peeling_isML_X R S hF hS (fun σ _ => ⟨_, (peelStackC_run horder σ 0).1⟩) D

/-- **Theorem 2 of Delfosse–Zémor (full Pauli errors), computable linear-time form**:
`BoundedSurface.Cellulation.decodeErasurePauliLinearC` is a maximum-likelihood Pauli-erasure
decoder on `K.code R S`, running in `≤ 16 |V| + 16 |F| + 30 |E|` elementary RAM operations. -/
theorem decodeErasurePauliLinearC_spec (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) :
    let ε : Finset E := univ.filter fun e => erased e = true
    (∀ σ, (K.decodeErasurePauliLinearC R S vList fList eList erased σ).cost ≤
      16 * Fintype.card V + 16 * Fintype.card F + 30 * Fintype.card E) ∧
    (∀ D : (F → F2) × (V → F2) → (E → F2) × (E → F2),
      ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
        ((K.code R S).C_X.toAddSubgroup.prod (K.code R S).C_Z.toAddSubgroup)
        (K.pauliSyndrome R S) D ≤
      ErasureML.success ((supp ε).toAddSubgroup.prod (supp ε).toAddSubgroup)
        ((K.code R S).C_X.toAddSubgroup.prod (K.code R S).C_Z.toAddSubgroup)
        (K.pauliSyndrome R S)
        (fun σ => (K.decodeErasurePauliLinearC R S vList fList eList erased σ).val)) := by
  obtain ⟨hox, hFx, hSx, _, _⟩ := Peeling.bfsForestC_spec K.sides (· ∈ S)
    hfNodup hfAll heNodup heAll erased
  obtain ⟨hoz, hFz, hSz, _, _⟩ := Peeling.bfsForestC_spec K.ends (· ∈ R)
    hvNodup hvAll heNodup heAll erased
  refine ⟨fun σ => ?_, fun D => ?_⟩
  · have hx := (Peeling.decodeLinearC_spec K.sides (· ∈ S)
      hfNodup hfAll heNodup heAll erased σ.1).2.2.2.1
    have hz := (Peeling.decodeLinearC_spec K.ends (· ∈ R)
      hvNodup hvAll heNodup heAll erased σ.2).2.2.2.1
    change (K.decodeErasureXLinearC S fList eList erased σ.1).cost +
      ((K.decodeErasureLinearC R vList eList erased σ.2).cost + 0) ≤ _
    unfold decodeErasureXLinearC decodeErasureLinearC
    omega
  · exact K.surface_peeling_isML_pauli R S hFx hSx hFz hSz
      (fun σ => ⟨_, (peelStackC_run hox σ 0).1⟩)
      (fun σ => ⟨_, (peelStackC_run hoz σ 0).1⟩) D

end BoundedSurface.Cellulation
