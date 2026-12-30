/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindRun
import FTQCLean.Codes.Quantum.PeelingRunInstances
import FTQCLean.Codes.Quantum.UnionFindInstances

/-!
# Computable `O(N log N)` Union–Find decoders for toric and bounded surface codes

This file instantiates the 100% computable Union–Find decoder `UnionFind.decodeUFC`
(`FTQCLean/Binary/UnionFindRun.lean`, union-by-size + `O(1)`-mergeable binary boundary trees +
linear-time BFS peeling) on:

1. **The toric code** `toricCode L hL` (`2 L²` physical qubits, `N = 3 L²`):
   - `Toric.decodeUFC` (`Z` errors, `≤ 30 L² (log₂(3 L²) + 1) + 306 L² + 2` ops,
     `Toric.decodeUFC_corrects`),
   - `Toric.decodeUFXC` (`X` errors, `≤ 30 L² (log₂(3 L²) + 1) + 306 L² + 2` ops,
     `Toric.decodeUFXC_corrects`),
   - `Toric.decodeUFPauliC` (full Pauli errors `(x, z)`,
     `≤ 60 L² (log₂(3 L²) + 1) + 612 L² + 4` ops, `Toric.decodeUFPauliC_corrects_sectors`).
2. **Every surface code with boundaries** `BoundedSurface.Cellulation.code R S`:
   - `BoundedSurface.Cellulation.decodeUFC` (`Z` errors,
     `≤ 10 (|V|+|E|) (log₂(|V|+|E|) + 1) + 102 (|V|+|E|) + 2` ops, `decodeUFC_corrects`),
   - `BoundedSurface.Cellulation.decodeUFXC` (`X` errors,
     `≤ 10 (|F|+|E|) (log₂(|F|+|E|) + 1) + 102 (|F|+|E|) + 2` ops, `decodeUFXC_corrects`),
   - `BoundedSurface.Cellulation.decodeUFPauliC` (full Pauli errors `(x, z)`,
     `decodeUFPauliC_cost_le`, `decodeUFPauliC_corrects_sectors`).

Note on complexity: this file establishes the computable `O(N log N)` bound from union-by-size
without path compression (`UnionFind.decodeUFC_spec`). Tarjan's tighter `O(n α(n))` amortized bound
with path compression is not formalized here.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3 (Quantum 5, 595 (2021)), Algorithms 1 and 2, Theorem 1.
-/

open Finset Peeling UnionFind

/-! ### Toric code instances -/

namespace Toric

/-- **Computable `O(L² log L)` Union–Find `Z`-error decoder on the toric code**. -/
def decodeUFC (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) : Costed (Edge L → F2) :=
  UnionFind.decodeUFC (toricEnds (L := L)) (fun _ => False) (siteList L) (edgeList L) erased σ

/-- **Computable `O(L² log L)` Union–Find `X`-error decoder on the toric code**. -/
def decodeUFXC (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) : Costed (Edge L → F2) :=
  UnionFind.decodeUFC (plaquetteEnds (L := L)) (fun _ => False) (siteList L) (edgeList L) erased σ

/-- **Computable `O(L² log L)` Union–Find Pauli decoder on the toric code**. -/
def decodeUFPauliC (L : ℕ) (erased : Edge L → Bool)
    (σ : (Site L → F2) × (Site L → F2)) : Costed ((Edge L → F2) × (Edge L → F2)) := do
  let cx ← decodeUFXC L erased σ.1
  let cz ← decodeUFC L erased σ.2
  pure (cx, cz)

private theorem card_site_uf (L : ℕ) : Fintype.card (Site L) = L * L := by
  simp [Site]

private theorem card_edge_uf (L : ℕ) : Fintype.card (Edge L) = 2 * (L * L) := by
  simp [Edge, Site]; ring

theorem decodeUFC_cost_le (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    (decodeUFC L erased σ).cost ≤
      30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) + 306 * (L * L) + 2 := by
  have h := (UnionFind.decodeUFC_spec (toricEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased σ).1
  rw [card_site_uf, card_edge_uf] at h
  have h3 : L * L + 2 * (L * L) = 3 * (L * L) := by ring
  rw [h3] at h
  have h1 : 10 * (3 * (L * L)) * (Nat.log 2 (3 * (L * L)) + 1) =
      30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) := by ring
  rw [h1] at h
  change (UnionFind.decodeUFC (toricEnds (L := L)) (fun _ => False)
    (siteList L) (edgeList L) erased σ).cost ≤ _
  omega

theorem decodeUFXC_cost_le (L : ℕ) (erased : Edge L → Bool) (σ : Site L → F2) :
    (decodeUFXC L erased σ).cost ≤
      30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) + 306 * (L * L) + 2 := by
  have h := (UnionFind.decodeUFC_spec (plaquetteEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList erased σ).1
  rw [card_site_uf, card_edge_uf] at h
  have h3 : L * L + 2 * (L * L) = 3 * (L * L) := by ring
  rw [h3] at h
  have h1 : 10 * (3 * (L * L)) * (Nat.log 2 (3 * (L * L)) + 1) =
      30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) := by ring
  rw [h1] at h
  change (UnionFind.decodeUFC (plaquetteEnds (L := L)) (fun _ => False)
    (siteList L) (edgeList L) erased σ).cost ≤ _
  omega

theorem decodeUFPauliC_cost_le (L : ℕ) (erased : Edge L → Bool)
    (σ : (Site L → F2) × (Site L → F2)) :
    (decodeUFPauliC L erased σ).cost ≤
      60 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) + 612 * (L * L) + 4 := by
  have hx := decodeUFXC_cost_le L erased σ.1
  have hz := decodeUFC_cost_le L erased σ.2
  change (decodeUFXC L erased σ.1).cost + ((decodeUFC L erased σ.2).cost + 0) ≤ _
  have h2 : 30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) +
      30 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) =
      60 * (L * L) * (Nat.log 2 (3 * (L * L)) + 1) := by ring
  omega

/-- **Theorem 1 of Delfosse–Nickerson (`Z` part), computable `O(L² log L)` form** on
`toricCode L hL`. -/
theorem decodeUFC_corrects {L : ℕ} (hL : 2 ≤ L) {erased : Edge L → Bool} {z : Edge L → F2}
    (hts : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (z · ≠ 0) \ univ.filter fun e => erased e = true) < L) :
    z + (decodeUFC L erased (relBd toricEnds (fun _ => False) z)).val ∈
      (toricCode L hL).C_Z := by
  obtain ⟨_, ⟨F, σ', hF, hS, hrun⟩, _⟩ := UnionFind.decodeUFC_spec
    (toricEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList
    erased (relBd toricEnds (fun _ => False) z)
  exact toric_uf_corrects hL hts hF hS hrun

/-- **Theorem 1 of Delfosse–Nickerson (`X` part), computable `O(L² log L)` form** on
`toricCode L hL`. -/
theorem decodeUFXC_corrects {L : ℕ} (hL : 2 ≤ L) {erased : Edge L → Bool} {x : Edge L → F2}
    (hts : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (x · ≠ 0) \ univ.filter fun e => erased e = true) < L) :
    x + (decodeUFXC L erased (relBd plaquetteEnds (fun _ => False) x)).val ∈
      (toricCode L hL).C_X := by
  obtain ⟨_, ⟨F, σ', hF, hS, hrun⟩, _⟩ := UnionFind.decodeUFC_spec
    (plaquetteEnds (L := L)) (fun _ => False)
    (nodup_siteList L) mem_siteList (nodup_edgeList L) mem_edgeList
    erased (relBd plaquetteEnds (fun _ => False) x)
  exact toric_uf_corrects_X hL hts hF hS hrun

/-- **Theorem 1 of Delfosse–Nickerson (full Pauli errors, per-sector counts), computable
`O(L² log L)` form** on `toricCode L hL`. -/
theorem decodeUFPauliC_corrects_sectors {L : ℕ} (hL : 2 ≤ L) {erased : Edge L → Bool}
    {x z : Edge L → F2}
    (htx : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (x · ≠ 0) \ univ.filter fun e => erased e = true) < L)
    (htz : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (z · ≠ 0) \ univ.filter fun e => erased e = true) < L) :
    let corr := (decodeUFPauliC L erased
      (relBd plaquetteEnds (fun _ => False) x, relBd toricEnds (fun _ => False) z)).val
    x + corr.1 ∈ (toricCode L hL).C_X ∧ z + corr.2 ∈ (toricCode L hL).C_Z :=
  ⟨decodeUFXC_corrects hL htx, decodeUFC_corrects hL htz⟩

end Toric

/-! ### Bounded surface-code instances -/

namespace BoundedSurface.Cellulation

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- **Computable `O((|V|+|E|) log(|V|+|E|))` Union–Find `Z`-error decoder** on a bounded
surface code `K.code R S`. -/
def decodeUFC (K : Cellulation V E F) (R : Finset V)
    (vList : List V) (eList : List E) (erased : E → Bool) (σ : V → F2) : Costed (E → F2) :=
  UnionFind.decodeUFC K.ends (· ∈ R) vList eList erased σ

/-- **Computable `O((|F|+|E|) log(|F|+|E|))` Union–Find `X`-error decoder** on a bounded
surface code `K.code R S`. -/
def decodeUFXC (K : Cellulation V E F) (S : Finset F)
    (fList : List F) (eList : List E) (erased : E → Bool) (σ : F → F2) : Costed (E → F2) :=
  UnionFind.decodeUFC K.sides (· ∈ S) fList eList erased σ

/-- **Computable `O(N log N)` Union–Find Pauli decoder** on a bounded surface code `K.code R S`. -/
def decodeUFPauliC (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    (vList : List V) (fList : List F) (eList : List E) (erased : E → Bool)
    (σ : (F → F2) × (V → F2)) : Costed ((E → F2) × (E → F2)) := do
  let cx ← K.decodeUFXC S fList eList erased σ.1
  let cz ← K.decodeUFC R vList eList erased σ.2
  pure (cx, cz)

omit [Fintype F] in
theorem decodeUFC_cost_le (K : Cellulation V E F) (R : Finset V)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : V → F2) :
    let N := Fintype.card V + Fintype.card E
    (K.decodeUFC R vList eList erased σ).cost ≤ 10 * N * (Nat.log 2 N + 1) + 102 * N + 2 :=
  (UnionFind.decodeUFC_spec K.ends (· ∈ R) hvNodup hvAll heNodup heAll erased σ).1

omit [Fintype V] in
theorem decodeUFXC_cost_le (K : Cellulation V E F) (S : Finset F)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : F → F2) :
    let N := Fintype.card F + Fintype.card E
    (K.decodeUFXC S fList eList erased σ).cost ≤ 10 * N * (Nat.log 2 N + 1) + 102 * N + 2 :=
  (UnionFind.decodeUFC_spec K.sides (· ∈ S) hfNodup hfAll heNodup heAll erased σ).1

theorem decodeUFPauliC_cost_le (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    (erased : E → Bool) (σ : (F → F2) × (V → F2)) :
    let Nx := Fintype.card F + Fintype.card E
    let Nz := Fintype.card V + Fintype.card E
    (K.decodeUFPauliC R S vList fList eList erased σ).cost ≤
      10 * Nx * (Nat.log 2 Nx + 1) + 102 * Nx +
      10 * Nz * (Nat.log 2 Nz + 1) + 102 * Nz + 4 := by
  have hx := K.decodeUFXC_cost_le S hfNodup hfAll heNodup heAll erased σ.1
  have hz := K.decodeUFC_cost_le R hvNodup hvAll heNodup heAll erased σ.2
  change (K.decodeUFXC S fList eList erased σ.1).cost +
    ((K.decodeUFC R vList eList erased σ.2).cost + 0) ≤ _
  omega

/-- **Theorem 1 of Delfosse–Nickerson (`Z` part), computable `O((|V|+|E|) log(|V|+|E|))` form**
for every bounded surface code `K.code R S`. -/
theorem decodeUFC_corrects (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).zDistance)
    {erased : E → Bool} {z : E → F2}
    (hts : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (z · ≠ 0) \ univ.filter fun e => erased e = true) < d) :
    z + (K.decodeUFC R vList eList erased (relBd K.ends (· ∈ R) z)).val ∈ (K.code R S).C_Z := by
  obtain ⟨_, ⟨F₀, σ', hF, hS, hrun⟩, _⟩ := UnionFind.decodeUFC_spec
    K.ends (· ∈ R) hvNodup hvAll heNodup heAll erased (relBd K.ends (· ∈ R) z)
  exact K.surface_uf_corrects R S hd hts hF hS hrun

/-- **Theorem 1 of Delfosse–Nickerson (`X` part), computable `O((|F|+|E|) log(|F|+|E|))` form**
for every bounded surface code `K.code R S`. -/
theorem decodeUFXC_corrects (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).xDistance)
    {erased : E → Bool} {x : E → F2}
    (hts : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (x · ≠ 0) \ univ.filter fun e => erased e = true) < d) :
    x + (K.decodeUFXC S fList eList erased (relBd K.sides (· ∈ S) x)).val ∈ (K.code R S).C_X := by
  obtain ⟨_, ⟨F₀, σ', hF, hS, hrun⟩, _⟩ := UnionFind.decodeUFC_spec
    K.sides (· ∈ S) hfNodup hfAll heNodup heAll erased (relBd K.sides (· ∈ S) x)
  exact K.surface_uf_corrects_X R S hd hts hF hS hrun

/-- **Theorem 1 of Delfosse–Nickerson (full Pauli errors, per-sector counts), computable
`O(N log N)` form** for every bounded surface code `K.code R S`. -/
theorem decodeUFPauliC_corrects_sectors (K : Cellulation V E F) (R : Finset V) (S : Finset F)
    {vList : List V} (hvNodup : vList.Nodup) (hvAll : ∀ v : V, v ∈ vList)
    {fList : List F} (hfNodup : fList.Nodup) (hfAll : ∀ f : F, f ∈ fList)
    {eList : List E} (heNodup : eList.Nodup) (heAll : ∀ e : E, e ∈ eList)
    {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance)
    {erased : E → Bool} {x z : E → F2}
    (htx : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (x · ≠ 0) \ univ.filter fun e => erased e = true) < d)
    (htz : #(univ.filter fun e => erased e = true) +
      2 * #(univ.filter (z · ≠ 0) \ univ.filter fun e => erased e = true) < d) :
    let corr := (K.decodeUFPauliC R S vList fList eList erased
      (relBd K.sides (· ∈ S) x, relBd K.ends (· ∈ R) z)).val
    x + corr.1 ∈ (K.code R S).C_X ∧ z + corr.2 ∈ (K.code R S).C_Z := by
  rw [CSSCode.distance_toStabCode] at hd
  exact ⟨K.decodeUFXC_corrects R S hfNodup hfAll heNodup heAll (hd.trans (min_le_left _ _)) htx,
    K.decodeUFC_corrects R S hvNodup hvAll heNodup heAll (hd.trans (min_le_right _ _)) htz⟩

end BoundedSurface.Cellulation
