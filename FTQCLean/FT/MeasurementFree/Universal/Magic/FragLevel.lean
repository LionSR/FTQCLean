/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Simulation
import FTQCLean.FT.ExRec.SimLevelFragile

/-!
# One level of a tower with fragile gadget locations, coherently ideal locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (magic states
are produced with errors by a gadget that is not fault tolerant) with Section 15.3.1 (no
measurement: the locations outside the fault path are ideal up to operators diagonal in the
classical data they read), Section 14.3 (Procedure 14.1, Lemma 14.5, Theorem 14.6) and
Theorem 10.4.

`HilbertMB.CohLevelF` is `HilbertMB.FragLevel` for the noise class of `HilbertMB.CohLevel` and the
rule `HilbertMB.FragRule.criterion`. A location is bad when its extended rectangle, truncated by
Procedure 14.1, has `t + 1` faults, or when one of its fragile gadget locations is faulty
(`fragCount`: one criterion for Procedure 14.1, so that the simulation of
`FTQCLean.FT.MeasurementFree.Universal.TwoCode.Simulation` applies as it stands). One level maps the
rates of the ordinary locations and of the fragile ones by `fragStep`
(`HilbertMB.FragLevel.profileReduces`).

## Main definitions

* `HilbertMB.CohLevelF`, `HilbertMB.CohLevelF.ofWitness`.

## Main statements

* `HilbertMB.exists_advNoise_zero_cohTowerF`: `l` levels of a tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 14.3, 15.3.1, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **One level of a tower with fragile gadget locations and coherently ideal locations**
(Gottesman, Sections 13.5, 14.3, 15.3.1): as `CohLevel`, with a set `frag j` of gadget
locations of every location `j` of `C`, the simulation being confined to the bad locations of
Procedure 14.1 for the criterion `fragCount frag t`. This is `FragLevel` for the noise
`noisyCoh`. -/
abbrev CohLevelF {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out} {C : ChCircuit n (B → Lb) Out}
    {S' S : Type} {cfg' : (B' → Lb') → S'} {inv' : ℕ → S' → Prop} {cfg : (B → Lb) → S}
    {inv : ℕ → S → Prop} (hC' : C'.IsClassical cfg' inv') (blk' : Fin (n' + 2) → Finset B')
    (hC : C.IsClassical cfg inv) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] : Type :=
  FragLevel (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) (FragRule.criterion Λ.W t Le Lg)

/-- **One level with fragile gadget locations from simulations by codes** (Gottesman,
Lemma 14.5 and Theorem 14.6, with Sections 13.5, 15.3.1): if every realization of `C'` with
block-local faults and coherently ideal locations is a realization of a simulation `FT(C)`
whose exRecs with at most `t` faults, none at a fragile location, are correct up to the labels,
then `C'` and `C` form a level of a tower with fragile locations. -/
noncomputable def CohLevelF.ofWitness {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B']
    [Fintype Lb'] [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out}
    {blk' : Fin (n' + 2) → Finset B'} {C : ChCircuit n (B → Lb) Out} {S' S : Type}
    {cfg' : (B' → Lb') → S'} {inv' : ℕ → S' → Prop} {cfg : (B → Lb) → S} {inv : ℕ → S → Prop}
    (hC' : C'.IsClassical cfg' inv') (hC : C.IsClassical cfg inv) {Λ : Layout n B Lk}
    {t : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (frag : Fin (n + 2) → Finset Lg)
    (hgate : C.GateLocal Λ.blk)
    (sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyCohRealization blk' F'),
      Nonempty (CohWitness C Λ (fragCount frag t) (F'.map e) r.real.toCohRealization.out)) :
    CohLevelF hC' blk' hC Λ t Le Lg where
  e := e
  frag := frag
  sim {F'} (r : C'.AnyCohRealization blk' F') := by
    obtain ⟨w⟩ := sim r
    exact ⟨⟨⟨w.Rb, inferInstance, inferInstance⟩,
        w.real.simRealCoh _ w.dec_local hgate w.correct⟩,
      (w.real.simRealCoh_out w.dec_local hgate w.correct).trans w.out_eq⟩

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb Lk Le Lg S : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

/-- **`l` levels of a tower with fragile locations and coherently ideal locations**
(Gottesman, Theorem 10.4 with Theorems 14.6, 14.7 and Sections 13.5, 15.3.1, `t = 1`): noise of
rate `p` with `C(A, 2) p ≤ 1 / 2` on the level `l` is simulated by noise on the level `0`
whose ordinary locations have the rate `(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose fragile
locations have the rate `(2 N + 3) p`. -/
theorem exists_advNoise_zero_cohTowerF (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {cfg : ∀ k, (B k → Lb k) → S k}
    {inv : ∀ k, ℕ → S k → Prop} (hC : ∀ k, (C k).IsClassical (cfg k) (inv k))
    (H : ∀ k, CohLevelF (hC (k + 1)) (Λ (k + 1)).blk (hC k) (Λ k) 1 (Le k) (Lg k))
    (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((C l).noisyCoh (Λ l).blk (hC l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise ((C 0).noisyCoh (Λ 0).blk (hC 0)) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l :=
  FragLevel.exists_advNoise_zero (Nc := fun k => (C k).noisyCoh (Λ k).blk (hC k))
    (W := fun k => (Λ k).W) H kind hfrag hord hone hN hA2 hA hp0 hp l ν hν

end Tower

end HilbertMB
