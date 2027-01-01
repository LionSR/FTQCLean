/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Teleport
import FTQCLean.FT.Noise.TailBounds.FaultSetBound

/-!
# Injected errors on the single-shot engine

In Gottesman's constant-overhead scheme a teleported gate consumes encoded ancilla blocks that
are prepared elsewhere (by a concatenated code, Gottesman `arXiv:1310.2984v3`, Section 6) and
enter the memory with an error: outside a failure event of the preparation, the error of the
fresh blocks is supported in a random region (Fawzi–Grospellier–Leverrier `arXiv:1808.03821`,
Lemma 5). The failure bounds of the single-shot engine (`SingleShotCSS.GatesMeasBound`,
`SingleShotCSS.TeleMeasBound`) take the fresh blocks to be resets with zero error.

This file shows that injected errors cost nothing beyond the failure probability of their
preparation, provided the faults of the engine and the injected regions are **jointly** local
stochastic: an injected error at an elementary location `e` of the extraction circuit is the
fault of one more physical location whose only elementary location is `e`. So the injected run
is a run of the engine on the location type `Λ ⊕ (E_X ⊕ E_Z)` with at most one more physical
location per elementary location (`K' + 1` instead of `K'`).

The statement is proved once, for any failure predicate of the error vectors of the two sectors
(`SingleShotCirc.CompositeFailBound`): the failure bounds of the engine are of this form for every
fixed circuit (`SingleShotCSS.TeleMeasBound.compositeFailBound`,
`SingleShotCSS.GatesMeasBound.compositeFailBound`).

## Main definitions

* `SingleShotCirc.SectorErr`: the error vector of one sector: the flips of the extraction
  locations and the read-out flips.
* `SingleShotCirc.CompositeFailBound`: for every physical circuit with at most `s` elementary
  locations per physical location and at most `K'` physical locations per elementary location,
  every local stochastic law of rate `p` and every adversary, the failure predicate holds with
  probability at most `ε`.
* `SingleShotCSS.BlockCircFail`: the failure predicate of the block circuits of `hgp H H`: a
  final logical error or a wrong measured outcome in either sector.

## Main statements

* `SingleShotCirc.CompositeFailBound.inject`: **injected errors**. Let the faults `Φ` of the
  engine and the injected regions `J_X`, `J_Z` be jointly local stochastic of rate `p` on a
  probability space `(Ω, μ)`, let the adversary choose with any kernel, and let the error vectors
  be supported, outside a failure event of probability at most `δ`, in the spread of the faults
  of the engine plus the injected regions (and the read-out flips in the faulty read-out
  locations). Then a failure bound `ε` of the engine with `K' + 1` physical locations per
  elementary location gives failure probability at most `ε + δ`.
* `SingleShotCSS.TeleMeasBound.compositeFailBound`,
  `SingleShotCSS.GatesMeasBound.compositeFailBound`: the bounds of the engine are composite
  failure bounds for every fixed circuit.

**Scope restriction (injection at the level of error vectors):** the injected error is a Pauli
error vector of the extraction circuit, in the coordinates of the error-tracking theorems; a
representative of the ancilla error modulo the stabilizer subspace of the ideal ancilla state
must be chosen first (`FTQCLean/FT/Tower/Unencode/Supply.lean`). That the subspace is absorbed by
the ideal ancilla state is a statement about states, not proved here
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF SmallSetFlip

namespace SingleShotCirc

/-- The error vector of one sector of the extraction circuit: the flips of the extraction
locations and the read-out flips. -/
abbrev SectorErr (β Q C : Type) (S T : ℕ) : Type :=
  (ExtLoc (β × Q) (β × C) S T → F2) × (RLoc β Q T → F2)

variable {β Q C C' : Type} [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C']
  {S T : ℕ}

/-! ### Auxiliary facts -/

/-- A random set transported along an equivalence keeps its tail bound. -/
theorem isLocalStochasticSet_map_equiv {Ω α γ : Type*} [Fintype Ω] [DecidableEq α]
    [DecidableEq γ] {μ : Ω → ℝ} {X : Ω → Finset α} {p : ℝ} (hX : IsLocalStochasticSet μ X p)
    (e : α ≃ γ) : IsLocalStochasticSet μ (fun ω => (X ω).map e.toEmbedding) p := by
  intro A
  have h : ∀ ω, A ⊆ (X ω).map e.toEmbedding ↔ A.map e.symm.toEmbedding ⊆ X ω := fun ω => by
    refine ⟨fun h a ha => ?_, fun h b hb => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
      exact mem_map_equiv.1 (h hb)
    · exact mem_map_equiv.2 (h (mem_map_of_mem _ hb))
  simp_rw [h]
  exact (hX _).trans_eq (by rw [card_map])

/-- Summing over the fibres of `g` a function of the fibre and the point. -/
theorem sum_fiber_comp {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] (g : ι → κ) (F : κ → ι → M) :
    ∑ j, ∑ i with g i = j, F j i = ∑ i, F (g i) i := by
  rw [← Finset.sum_fiberwise univ g fun i => F (g i) i]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

/-- The realized flips of a vector supported in the realized set are the vector itself. -/
theorem restrictTo_eq_self {Q' C'' : Type*} [DecidableEq Q'] [DecidableEq C'']
    {U : Finset (ExtLoc Q' C'' S T)}
    {a : ExtLoc Q' C'' S T → F2} (h : ∀ e, a e ≠ 0 → e ∈ U) : restrictTo U a = a := by
  funext e
  unfold restrictTo
  split_ifs with he
  · rfl
  · by_contra hne
    exact he (h e (Ne.symm hne))

/-- The read-out flips of a vector supported in the faulty read-out locations are the vector
itself. -/
theorem readFlip_eq_self {Λ : Type*} [DecidableEq Λ] {ω : Finset (Λ ⊕ RLoc β Q T)}
    {y : RLoc β Q T → F2} (h : ∀ r, y r ≠ 0 → Sum.inr r ∈ ω) : readFlip ω y = y := by
  funext r
  unfold readFlip
  split_ifs with hr
  · rfl
  · by_contra hne
    exact hr (h r (Ne.symm hne))

/-! ### Injected errors -/

/-- The physical locations of the engine with one more location for every elementary location
of either sector: an injected error there flips that elementary location only. -/
abbrev InjLoc (Λ : Type) (β Q C C' : Type) (S T : ℕ) : Type :=
  Λ ⊕ (ExtLoc (β × Q) (β × C) S T ⊕ ExtLoc (β × Q) (β × C') S T)

/-- The spread of the physical locations with injection, in the sector of `X` errors. -/
def injEffX {Λ : Type} (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T)) :
    InjLoc Λ β Q C C' S T → Finset (ExtLoc (β × Q) (β × C) S T) :=
  Sum.elim effX (Sum.elim (fun e => {e}) fun _ => ∅)

/-- The spread of the physical locations with injection, in the sector of `Z` errors. -/
def injEffZ {Λ : Type} (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T)) :
    InjLoc Λ β Q C C' S T → Finset (ExtLoc (β × Q) (β × C') S T) :=
  Sum.elim effZ (Sum.elim (fun _ => ∅) fun e => {e})

omit [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C'] in
theorem card_injEffX_le {Λ : Type} {effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T)} {s : ℕ}
    (hs : 1 ≤ s) (h : ∀ l, #(effX l) ≤ s) (l : InjLoc Λ β Q C C' S T) :
    #(injEffX (C' := C') effX l) ≤ s := by
  rcases l with l | e | e
  · exact h l
  · simpa [injEffX] using hs
  · simp [injEffX]

omit [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C'] in
theorem card_injEffZ_le {Λ : Type} {effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T)} {s : ℕ}
    (hs : 1 ≤ s) (h : ∀ l, #(effZ l) ≤ s) (l : InjLoc Λ β Q C C' S T) :
    #(injEffZ (C := C) effZ l) ≤ s := by
  rcases l with l | e | e
  · exact h l
  · simp [injEffZ]
  · simpa [injEffZ] using hs

/-- The faulty locations with injection: the faulty locations of the engine, the injected
elementary locations of both sectors, and the faulty read-out locations. -/
def injPath {Λ : Type} [DecidableEq Λ] (Φ : Finset (Λ ⊕ RLoc β Q T))
    (JX : Finset (ExtLoc (β × Q) (β × C) S T)) (JZ : Finset (ExtLoc (β × Q) (β × C') S T)) :
    Finset (InjLoc Λ β Q C C' S T ⊕ RLoc β Q T) :=
  (Φ.toLeft.disjSum (JX.disjSum JZ)).disjSum Φ.toRight

omit [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C'] in
/-- The faulty locations with injection are the joint random set read along a reassociation of
the sums. -/
theorem injPath_eq_map {Λ : Type} [DecidableEq Λ] (Φ : Finset (Λ ⊕ RLoc β Q T))
    (JX : Finset (ExtLoc (β × Q) (β × C) S T)) (JZ : Finset (ExtLoc (β × Q) (β × C') S T)) :
    injPath Φ JX JZ = (Φ.disjSum (JX.disjSum JZ)).map
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm)).toEmbedding := by
  ext x
  rcases x with (l | e | e) | r <;> simp [injPath]

variable [Fintype β] [Fintype Q] [Fintype C] [Fintype C']

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **A failure bound for composite faults** (Fawzi–Grospellier–Leverrier `arXiv:1808.03821`,
Section 4; Gottesman `arXiv:1310.2984v3`, Section 6). For every physical circuit with locations
`Λ`, whose location `l` spreads onto the elementary locations `effX l` and `effZ l` of the two
sectors (at most `s` of each, and every elementary location in the spread of at most `K'`
physical locations), together with the read-out locations, every law `w` of the faulty locations
that is local stochastic of rate `p` and every adversary `ad` choosing the error vectors given the
faulty locations, the predicate `Fail` of the realized error vectors of the two sectors holds with
probability at most `ε`. -/
def CompositeFailBound (Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop)
    [∀ a b, Decidable (Fail a b)] (s K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset (Λ ⊕ RLoc β Q T) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (ad : Finset (Λ ⊕ RLoc β Q T) → SectorErr β Q C S T × SectorErr β Q C' S T → ℝ),
    (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
    ∑ ω, ∑ x, (if Fail (restrictTo (ω.toLeft.biUnion effX) x.1.1, readFlip ω x.1.2)
        (restrictTo (ω.toLeft.biUnion effZ) x.2.1, readFlip ω x.2.2)
      then w ω * ad ω x else 0) ≤ ε

omit [DecidableEq C'] in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
theorem card_filter_injEffX_le {Λ : Type} [Fintype Λ]
    {effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T)} {K' : ℕ}
    (h : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') (e : ExtLoc (β × Q) (β × C) S T) :
    #(univ.filter fun l : InjLoc Λ β Q C C' S T => e ∈ injEffX effX l) ≤ K' + 1 := by
  classical
  have hsub : (univ.filter fun l : InjLoc Λ β Q C C' S T => e ∈ injEffX effX l) ⊆
      (univ.filter fun l : Λ => e ∈ effX l).map Function.Embedding.inl ∪ {Sum.inr (Sum.inl e)} := by
    rintro (l | e' | e') hl
    · exact mem_union_left _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩))
    · have : e = e' := by simpa [injEffX] using (mem_filter.1 hl).2
      subst this
      exact mem_union_right _ (mem_singleton_self _)
    · exact absurd (mem_filter.1 hl).2 (by simp [injEffX])
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    rw [card_map, card_singleton]
    exact Nat.add_le_add_right (h e) 1))

omit [DecidableEq C] in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
theorem card_filter_injEffZ_le {Λ : Type} [Fintype Λ]
    {effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T)} {K' : ℕ}
    (h : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') (e : ExtLoc (β × Q) (β × C') S T) :
    #(univ.filter fun l : InjLoc Λ β Q C C' S T => e ∈ injEffZ effZ l) ≤ K' + 1 := by
  classical
  have hsub : (univ.filter fun l : InjLoc Λ β Q C C' S T => e ∈ injEffZ effZ l) ⊆
      (univ.filter fun l : Λ => e ∈ effZ l).map Function.Embedding.inl ∪ {Sum.inr (Sum.inr e)} := by
    rintro (l | e' | e') hl
    · exact mem_union_left _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩))
    · exact absurd (mem_filter.1 hl).2 (by simp [injEffZ])
    · have : e = e' := by simpa [injEffZ] using (mem_filter.1 hl).2
      subst this
      exact mem_union_right _ (mem_singleton_self _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    rw [card_map, card_singleton]
    exact Nat.add_le_add_right (h e) 1))

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **Injected errors cost only the failure probability of their preparation** (Gottesman
`arXiv:1310.2984v3`, Section 6: the ancilla blocks of a teleported gate are prepared and
unencoded elsewhere; Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Lemma 5 and Theorem 1).
Let `CompositeFailBound Fail s (K' + 1) p ε` hold with `1 ≤ s`, and fix a physical circuit `Λ`
with spreads `effX`, `effZ` of sizes at most `s` and multiplicities at most `K'`. On a finite
probability space `(Ω, μ)` let

* `Φ ω` be the faulty locations of the circuit and of the read-out, and `J_X ω`, `J_Z ω` sets of
  elementary locations of the two sectors (the injected regions), such that the disjoint union
  of the three is local stochastic of rate `p`;
* the adversary choose `x` with any kernel `κ ω`, and the error vectors of the two sectors be
  `err ω x`;
* outside an event `fail` of probability at most `δ`, the flips of each sector lie in the spread
  of the faulty locations of the circuit plus the injected region of that sector, and the
  read-out flips in the faulty read-out locations.

Then `Fail` of the error vectors has probability at most `ε + δ`. The injected errors are the
faults of one more physical location per elementary location. -/
theorem CompositeFailBound.inject {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {p ε : ℝ}
    (h : CompositeFailBound Fail s (K' + 1) p ε) (hs : 1 ≤ s)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {Ω E : Type*} [Fintype Ω] [Fintype E] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (Φ : Ω → Finset (Λ ⊕ RLoc β Q T))
    (JX : Ω → Finset (ExtLoc (β × Q) (β × C) S T))
    (JZ : Ω → Finset (ExtLoc (β × Q) (β × C') S T))
    (hLS : IsLocalStochasticSet μ (fun ω => (Φ ω).disjSum ((JX ω).disjSum (JZ ω))) p)
    {κ : Ω → E → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1)
    (err : Ω → E → SectorErr β Q C S T × SectorErr β Q C' S T) (fail : Ω → Prop)
    (hX : ∀ ω, ¬ fail ω → ∀ x e, (err ω x).1.1 e ≠ 0 → e ∈ (Φ ω).toLeft.biUnion effX ∪ JX ω)
    (hZ : ∀ ω, ¬ fail ω → ∀ x e, (err ω x).2.1 e ≠ 0 → e ∈ (Φ ω).toLeft.biUnion effZ ∪ JZ ω)
    (hRX : ∀ ω, ¬ fail ω → ∀ x r, (err ω x).1.2 r ≠ 0 → Sum.inr r ∈ Φ ω)
    (hRZ : ∀ ω, ¬ fail ω → ∀ x r, (err ω x).2.2 r ≠ 0 → Sum.inr r ∈ Φ ω)
    {δ : ℝ} (hδ : ∑ ω with fail ω, μ ω ≤ δ) :
    ∑ ω, ∑ x, (if Fail (err ω x).1 (err ω x).2 then μ ω * κ ω x else 0) ≤ ε + δ := by
  -- the faulty locations with injection and their law
  set g : Ω → Finset (InjLoc Λ β Q C C' S T ⊕ RLoc β Q T) :=
    fun ω => injPath (Φ ω) (JX ω) (JZ ω) with hg_def
  have hg : IsLocalStochasticSet μ g p := by
    have h1 := isLocalStochasticSet_map_equiv hLS ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))
    simpa only [hg_def, injPath_eq_map] using h1
  set w : Finset (InjLoc Λ β Q C C' S T ⊕ RLoc β Q T) → ℝ :=
    fun ω' => ∑ ω with g ω = ω', μ ω with hw_def
  have hw0 : ∀ ω', 0 ≤ w ω' := fun ω' => sum_nonneg fun ω _ => hμ0 ω
  have hw : IsLocalStochastic w fun _ => p := by
    refine isLocalStochastic_const_iff.2 ⟨hw0, ?_, ?_⟩
    · rw [hw_def, Finset.sum_fiberwise univ g μ, hμ1]
    · exact (IsLocalStochasticSet.pushforward_iff μ g id p).2 hg
  -- the error vectors, cleared on the failure event
  set v : Ω → E → SectorErr β Q C S T × SectorErr β Q C' S T :=
    fun ω x => if fail ω then 0 else err ω x with hv_def
  -- the adversary of the injected run
  set ad : Finset (InjLoc Λ β Q C C' S T ⊕ RLoc β Q T) →
      SectorErr β Q C S T × SectorErr β Q C' S T → ℝ :=
    fun ω' y => if w ω' = 0 then (if y = 0 then 1 else 0) else
      (∑ ω with g ω = ω', ∑ x with v ω x = y, μ ω * κ ω x) / w ω' with had_def
  have hkey : ∀ ω' y, w ω' * ad ω' y = ∑ ω with g ω = ω', ∑ x with v ω x = y, μ ω * κ ω x := by
    intro ω' y
    by_cases h0 : w ω' = 0
    · have hμ : ∀ ω ∈ univ.filter fun ω => g ω = ω', μ ω = 0 :=
        (sum_eq_zero_iff_of_nonneg fun ω _ => hμ0 ω).1 h0
      rw [h0, zero_mul]
      exact (sum_eq_zero fun ω hω => sum_eq_zero fun x _ => by rw [hμ ω hω, zero_mul]).symm
    · simp only [had_def, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  have had0 : ∀ ω' y, 0 ≤ ad ω' y := by
    intro ω' y
    simp only [had_def]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (sum_nonneg fun ω _ => sum_nonneg fun x _ =>
        mul_nonneg (hμ0 ω) (hκ0 ω x)) (hw0 ω')
  have had1 : ∀ ω', ∑ y, ad ω' y = 1 := by
    intro ω'
    by_cases h0 : w ω' = 0
    · simp [had_def, h0]
    · simp only [had_def, h0, ↓reduceIte]
      rw [← sum_div, div_eq_one_iff_eq h0, sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_fiberwise univ (v ω) fun x => μ ω * κ ω x, ← mul_sum, hκ1, mul_one]
  have hmain := h (InjLoc Λ β Q C C' S T) (injEffX effX) (injEffZ effZ)
    (card_injEffX_le hs hsX) (card_injEffZ_le hs hsZ) (card_filter_injEffX_le hKX)
    (card_filter_injEffZ_le hKZ) w hw ad had0 had1
  -- the realized error vectors of the injected run are the cleared error vectors
  have hreal : ∀ ω x,
      ((restrictTo ((g ω).toLeft.biUnion (injEffX effX)) (v ω x).1.1,
          readFlip (g ω) (v ω x).1.2),
        (restrictTo ((g ω).toLeft.biUnion (injEffZ effZ)) (v ω x).2.1,
          readFlip (g ω) (v ω x).2.2)) = v ω x := by
    intro ω x
    by_cases hf : fail ω
    · have h0 : v ω x = 0 := by simp [hv_def, hf]
      rw [h0]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
        first
        | exact restrictTo_eq_self fun e he => absurd rfl he
        | exact readFlip_eq_self fun r hr => absurd rfl hr
    · have hvx : v ω x = err ω x := by simp [hv_def, hf]
      rw [hvx]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · refine restrictTo_eq_self fun e he => ?_
        rcases mem_union.1 (hX ω hf x e he) with h1 | h1
        · obtain ⟨l, hl, hel⟩ := mem_biUnion.1 h1
          exact mem_biUnion.2 ⟨Sum.inl l, by simpa [hg_def, injPath] using hl, hel⟩
        · exact mem_biUnion.2 ⟨Sum.inr (Sum.inl e), by simpa [hg_def, injPath] using h1,
            by simp [injEffX]⟩
      · exact readFlip_eq_self fun r hr => by
          simpa [hg_def, injPath] using hRX ω hf x r hr
      · refine restrictTo_eq_self fun e he => ?_
        rcases mem_union.1 (hZ ω hf x e he) with h1 | h1
        · obtain ⟨l, hl, hel⟩ := mem_biUnion.1 h1
          exact mem_biUnion.2 ⟨Sum.inl l, by simpa [hg_def, injPath] using hl, hel⟩
        · exact mem_biUnion.2 ⟨Sum.inr (Sum.inr e), by simpa [hg_def, injPath] using h1,
            by simp [injEffZ]⟩
      · exact readFlip_eq_self fun r hr => by
          simpa [hg_def, injPath] using hRZ ω hf x r hr
  -- the failure probability of the injected run with cleared errors
  have hrun : ∑ ω, ∑ x, (if Fail (v ω x).1 (v ω x).2 then μ ω * κ ω x else 0) ≤ ε := by
    refine le_trans (le_of_eq ?_) hmain
    have hstep : ∀ ω' y, (if Fail (restrictTo (ω'.toLeft.biUnion (injEffX effX)) y.1.1,
          readFlip ω' y.1.2) (restrictTo (ω'.toLeft.biUnion (injEffZ effZ)) y.2.1,
          readFlip ω' y.2.2) then w ω' * ad ω' y else 0) =
        ∑ ω with g ω = ω', ∑ x with v ω x = y,
          (if Fail (restrictTo (ω'.toLeft.biUnion (injEffX effX)) y.1.1, readFlip ω' y.1.2)
            (restrictTo (ω'.toLeft.biUnion (injEffZ effZ)) y.2.1, readFlip ω' y.2.2)
            then μ ω * κ ω x else 0) := by
      intro ω' y
      split_ifs
      · exact hkey ω' y
      · simp
    simp_rw [hstep]
    rw [Finset.sum_congr rfl fun ω' _ => Finset.sum_comm]
    rw [sum_fiber_comp g (fun ω' ω => ∑ y, ∑ x with v ω x = y,
      (if Fail (restrictTo (ω'.toLeft.biUnion (injEffX effX)) y.1.1, readFlip ω' y.1.2)
        (restrictTo (ω'.toLeft.biUnion (injEffZ effZ)) y.2.1, readFlip ω' y.2.2)
        then μ ω * κ ω x else 0))]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_fiber_comp (v ω) (fun y x =>
      (if Fail (restrictTo ((g ω).toLeft.biUnion (injEffX effX)) y.1.1, readFlip (g ω) y.1.2)
        (restrictTo ((g ω).toLeft.biUnion (injEffZ effZ)) y.2.1, readFlip (g ω) y.2.2)
        then μ ω * κ ω x else 0))]
    refine sum_congr rfl fun x _ => ?_
    have hr := hreal ω x
    simp only [Prod.ext_iff] at hr
    rw [hr.1.1, hr.1.2, hr.2.1, hr.2.2]
  -- the original run differs only on the failure event
  have hcomp : ∀ ω, ∑ x, (if Fail (err ω x).1 (err ω x).2 then μ ω * κ ω x else 0) ≤
      ∑ x, (if Fail (v ω x).1 (v ω x).2 then μ ω * κ ω x else 0) +
        (if fail ω then μ ω else 0) := by
    intro ω
    by_cases hf : fail ω
    · simp only [hf, ↓reduceIte]
      refine le_add_of_nonneg_of_le (sum_nonneg fun x _ => ?_) ?_
      · split_ifs
        · exact mul_nonneg (hμ0 ω) (hκ0 ω x)
        · exact le_rfl
      · calc ∑ x, (if Fail (err ω x).1 (err ω x).2 then μ ω * κ ω x else 0)
            ≤ ∑ x, μ ω * κ ω x := sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (hμ0 ω) (hκ0 ω x)
          _ = μ ω := by rw [← mul_sum, hκ1, mul_one]
    · have hvx : ∀ x, v ω x = err ω x := fun x => by simp [hv_def, hf]
      simp only [hvx, hf, ↓reduceIte, add_zero, le_refl]
  calc ∑ ω, ∑ x, (if Fail (err ω x).1 (err ω x).2 then μ ω * κ ω x else 0)
      ≤ ∑ ω, (∑ x, (if Fail (v ω x).1 (v ω x).2 then μ ω * κ ω x else 0) +
          (if fail ω then μ ω else 0)) := sum_le_sum fun ω _ => hcomp ω
    _ = ∑ ω, ∑ x, (if Fail (v ω x).1 (v ω x).2 then μ ω * κ ω x else 0) +
          ∑ ω with fail ω, μ ω := by rw [sum_add_distrib, sum_filter]
    _ ≤ ε + δ := add_le_add hrun hδ

end SingleShotCirc

namespace SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The failure of a block circuit of `hgp H H`** with gate steps `Ms`, measurements `Meas`,
schedules `τX`, `τZ` and decoders `decS`, `decS₁`, as a predicate of the error vectors of the two
sectors: a final logical error or a wrong measured outcome, in the sector of `X` errors or of `Z`
errors. This is the event bounded by `GatesMeasBound` and `TeleMeasBound`. -/
abbrev BlockCircFail (H : Matrix κ ι F2) {S T B : ℕ}
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (Ms : ℕ → Matrix (Fin B) (Fin B) F2) (Meas : Finset (Fin (T + 1) × Fin B))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) :
    Prop :=
  (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s)) (bstab (stab H)) decS a.1 ∨
      ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
        decS₁ m a.1 a.2) ∨
    (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
        (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS) b.1 ∨
      ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
        (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m b.1 b.2)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **`TeleMeasBound` is a composite failure bound for every teleportation circuit**: for gate
steps that are CNOT layers and resets, measurements, schedules and stopped decoders, the failure
of the block circuit is bounded by `ε` for every physical circuit, law and adversary. So
`SingleShotCirc.CompositeFailBound.inject` applies to it. -/
theorem TeleMeasBound.compositeFailBound {H : Matrix κ ι F2} {S T B s K' : ℕ} {p ε : ℝ}
    (h : TeleMeasBound H S T B s K' p ε) (Ms : ℕ → Matrix (Fin B) (Fin B) F2)
    (hMs : ∀ s, TeleStep (Ms s)) (Meas : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) :
    CompositeFailBound (BlockCircFail H τX τZ Ms Meas decS decS₁) s K' p ε :=
  h Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **`GatesMeasBound` is a composite failure bound for every circuit with block-linear
gates** of row degree at most `a` and column degree at most `d`. -/
theorem GatesMeasBound.compositeFailBound {H : Matrix κ ι F2} {S T B a d s K' : ℕ} {p ε : ℝ}
    (h : GatesMeasBound H S T B a d s K' p ε) (Ms : ℕ → Matrix (Fin B) (Fin B) F2)
    (hMa : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hMd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (Meas : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) :
    CompositeFailBound (BlockCircFail H τX τZ Ms Meas decS decS₁) s K' p ε :=
  h Ms hMa hMd Meas τX τZ decS hdecS decS₁ hdecS₁

end SingleShotCSS
