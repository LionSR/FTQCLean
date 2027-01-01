/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Circ
import FTQCLean.FT.MeasurementFree.Universal.Magic.Fac
import FTQCLean.FT.MeasurementFree.Universal.Magic.Merge
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# One round of magic state distillation without measurement is a level reduction (§15.3.1)

Gottesman, Section 13.5 with Section 15.3.1 (pp. 288–291) and Section 14.3: a round of
distillation whose decisions are gates controlled by bits squares the error rate of the magic
states.

For a circuit `X` with classical wires and preparations of magic states, and the circuit
`X.dist` in which every such preparation is a factory
(`FTQCLean.FT.MeasurementFree.Universal.Magic.Circ`), a realization of `X.dist` with block-local
faults and coherently ideal locations has the outcome distribution of such a realization of `X`
whose faulty locations are

* the preparations of magic states whose factory has two faulty magic states, or a fault at
  another location;
* the other locations whose segment has a fault.

This is a level reduction in the sense of `LevelReduction`: the rate `q` of the magic states
and `e` of the other locations become `105 q² + 178 e` and `193 e`.

## Main definitions

* `MFGad.LvlT.distBad`, `MFGad.LvlT.distMal`: the bad locations and the malignant sets.
* `MFGad.LvlT.distRed`: the level reduction; `MFGad.dStep`: its action on the two rates.

## Main statements

* `MFGad.LvlT.exists_sim_dist`: the simulation.
* `MFGad.LvlT.profileReduces_dist`, `MFGad.profileReduces_distN`: one round, `k` rounds.
* `MFGad.dStep_iterate_true_le`: the error rate of the magic states after `k` rounds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291), Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The slots of a segment that tolerate one fault**: the fifteen preparations of magic
states of a factory; none for a location that is not the preparation of a magic state. -/
noncomputable def LvlT.tol (X : LvlT Out) (j : Fin (X.n + 2)) : Finset (Fin facK) :=
  if X.isT j = true then tSlots else ∅

/-- **The bad locations of a fault path of the circuit of factories**: the locations whose
segment has a fault outside the preparations of magic states of a factory, or two faulty
preparations of magic states. -/
noncomputable def LvlT.distBad (X : LvlT Out) (F' : Finset (Fin (slotN X.n facK + 2))) :
    Finset (Fin (X.n + 2)) :=
  univ.filter fun j => (∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ F') ∨
    2 ≤ #((X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ F')

/-- **The malignant sets of a location**: the single slots of its segment outside the
preparations of magic states of a factory, and the pairs of such preparations. -/
noncomputable def LvlT.distMal (X : LvlT Out) (j : Fin (X.n + 2)) :
    Finset (Finset (Fin (slotN X.n facK + 2))) :=
  ((univ \ X.tol j).image fun s => {slotIx X.n facK (j, s)}) ∪
    ((X.tol j).powersetCard 2).image fun T => T.image fun s => slotIx X.n facK (j, s)

/-- The operators of a location depend only on whether it is faulty, not on how this is
stated. -/
theorem locSet_congr {W : Type} [Fintype W] [DecidableEq W] (k : WLoc W) {P Q : Prop}
    [Decidable P] [Decidable Q] (h : P ↔ Q) : locSet k P = locSet k Q := by
  by_cases hP : P
  · rw [locSet, locSet, ite_eq_left hP, ite_eq_left (h.1 hP)]
  · rw [locSet, locSet, ite_eq_right hP, ite_eq_right (mt h.2 hP)]

/-- The wires of a slot of the segment of a location in a round of distillation are wires
`(w, f)` with `w` a wire of the location. -/
theorem fst_mem_supp_of_mem_distSeg {W : Type} [DecidableEq W] (k : WLoc W) (s : ℕ)
    {x : W × FW} (hx : x ∈ (distSeg k s).supp) : x.1 ∈ k.supp := by
  by_cases h : ∃ a, k = prepT a
  · obtain ⟨a, rfl⟩ := h
    rw [distSeg_prepT, List.getD_eq_getElem?_getD, List.getElem?_map] at hx
    cases hs : facL[s]? with
    | none => simp [hs, WLoc.supp] at hx
    | some k' =>
      rw [hs, Option.map_some, Option.getD_some, WLoc.supp_map] at hx
      obtain ⟨f, -, rfl⟩ := mem_map.1 hx
      simp [prepT, WLoc.supp]
  · rw [distSeg_of_notMem fun ⟨a, ha⟩ => h ⟨a, ha.symm⟩] at hx
    split_ifs at hx
    · rw [WLoc.supp_map] at hx
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
      exact hw
    · simp [WLoc.supp] at hx

/-- **The segment of a location other than a magic state, without faults**: every product of
one ideal Kraus operator per slot is a Kraus operator of the location on the wires
`(w, FW.out)`. -/
theorem exists_sum_liftI_distSeg_of_notMem {W : Type} [Fintype W] [DecidableEq W]
    {k : WLoc W} (hk : k ∉ (tFr : Set (WLoc W)))
    {Y : ℕ → Matrix (W × FW → F2) (W × FW → F2) ℂ}
    (hY : ∀ s < facK, Y s ∈ Set.range (distSeg k s).fam.op) :
    ∃ R : k.fam.idx → Matrix (W × FW → F2) (W × FW → F2) ℂ,
      (∀ a, Matrix.IsSupportedOn (X := fun _ : W × FW => F2) (R a)
        (univ.filter fun x : W × FW => x.2 ≠ FW.out)) ∧
      prodUpTo Y facK = ∑ a, liftI (fun w : W => (w, FW.out)) (k.fam.op a) * R a := by
  classical
  have h1 : ∀ t < facK - 1, Y (1 + t) = 1 := by
    intro t ht
    have h := hY (1 + t) (by unfold facK at ht ⊢; omega)
    rw [distSeg_of_notMem hk, ite_eq_right (by omega)] at h
    obtain ⟨x, hx⟩ := h
    rw [← hx]
    exact (Matrix.one_mul _).trans (projOn_empty x)
  have hprod : prodUpTo Y facK = Y 0 := by
    rw [show facK = 1 + (facK - 1) from rfl, prodUpTo_add, prodUpTo_congr h1, prodUpTo_one',
      Matrix.one_mul, prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
  have hmem : Y 0 ∈ listProds ([k].map (WLoc.map (Function.Embedding.sectL W FW.out))) ∅ := by
    have h := hY 0 (by decide)
    rw [distSeg_of_notMem hk, ite_eq_left rfl] at h
    obtain ⟨x, hx⟩ := h
    refine ⟨fun _ => Y 0, fun l hl => ?_, by rw [List.length_map, List.length_singleton,
      prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]⟩
    obtain rfl : l = 0 := by simpa using hl
    change Y 0 ∈ locSet (k.map (Function.Embedding.sectL W FW.out)) (0 ∈ (∅ : Finset ℕ))
    rw [locSet, ite_eq_right (notMem_empty 0)]
    exact ⟨x, hx⟩
  obtain ⟨P₀, ⟨Y₀, hY₀, rfl⟩, hP⟩ := exists_liftI_of_mem_listProds_map _ [k] ∅ hmem
  obtain ⟨a, ha⟩ : Y₀ 0 ∈ Set.range k.fam.op := by
    have h : Y₀ 0 ∈ locSet k (0 ∈ (∅ : Finset ℕ)) := hY₀ 0 (by simp)
    rwa [locSet, ite_eq_right (notMem_empty 0)] at h
  refine ⟨fun b => if b = a then 1 else 0, fun b => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact isSupportedOn_one _
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  · rw [hprod, hP, List.length_singleton, prodUpTo_succ, prodUpTo_zero, Matrix.mul_one, ← ha]
    dsimp only
    rw [sum_eq_single a (fun b _ hb => by rw [ite_eq_right hb, Matrix.mul_zero])
        fun h => absurd (mem_univ a) h, ite_eq_left rfl, Matrix.mul_one]
    rfl

/-- **The factory of a magic state with at most one faulty magic state** (Gottesman,
Sections 13.5, 15.3.1): every product of one operator per slot of the segment of the
preparation of a magic state on `a`, ideal or arbitrary on the wires of the slot at the
positions `F` of at most one of the fifteen magic states of the factory, is a Kraus operator of
the preparation of the magic state on the wire `(a, FW.out)` times an operator on the
ancillas. -/
theorem exists_sum_liftI_distSeg_prepT {W : Type} [Fintype W] [DecidableEq W] (a : W)
    {F : Finset ℕ} (hF : ∀ l ∈ F, ∃ i : Fin 15, l = 62 + 5 * i.val) (hc : #F ≤ 1)
    {Y : ℕ → Matrix (W × FW → F2) (W × FW → F2) ℂ}
    (hY : ∀ s < facK, Y s ∈ locSet (distSeg (prepT a) s) (s ∈ F)) :
    ∃ R : (prepT a).fam.idx → Matrix (W × FW → F2) (W × FW → F2) ℂ,
      (∀ b, Matrix.IsSupportedOn (X := fun _ : W × FW => F2) (R b)
        (univ.filter fun x : W × FW => x.2 ≠ FW.out)) ∧
      prodUpTo Y facK = ∑ b, liftI (fun w : W => (w, FW.out)) ((prepT a).fam.op b) * R b := by
  classical
  set e := Function.Embedding.sectR a FW with he
  have hmem : prodUpTo Y facK ∈ listProds (facL.map (WLoc.map e)) F := by
    refine ⟨Y, fun l hl => ?_, by rw [List.length_map, length_facL]⟩
    rw [List.length_map, length_facL] at hl
    simpa only [distSeg_prepT] using hY l hl
  obtain ⟨P₀, hP₀, hP⟩ := exists_liftI_of_mem_listProds_map e facL F hmem
  obtain ⟨s, R, hR, rfl⟩ := listProds_facL hF hc hP₀
  obtain ⟨b, hlift⟩ : ∃ b : (prepT a).fam.idx, liftI e (eraseOp {FW.out} (tState FW.out) s) =
      liftI (fun w : W => (w, FW.out)) ((prepT a).fam.op b) := by
    let b : Lab ({a} : Finset W) := ⟨fun w => if w = a then s.val FW.out else 0,
      fun w hw => ite_eq_right (mt mem_singleton.2 hw)⟩
    refine ⟨b, ?_⟩
    have hS1 : ({FW.out} : Finset FW).map e = {(a, FW.out)} := by simp [he]
    have hS2 : ({a} : Finset W).map (Function.Embedding.sectL W FW.out) = {(a, FW.out)} := by
      simp
    rw [liftI_eraseOp e hS1 (ζ' := tState (a, FW.out)) (fun σ => by simp [tState, labOf, he])]
    change _ = liftI (Function.Embedding.sectL W FW.out) (eraseOp {a} (tState a) b)
    rw [liftI_eraseOp _ hS2 (ζ' := tState (a, FW.out)) (fun σ => by simp [tState, labOf])]
    refine congrArg _ (labOf_congr fun w hw => ?_)
    obtain rfl := mem_singleton.1 hw
    have h1 : Function.extend e s.val 0 (a, FW.out) = s.val FW.out :=
      e.injective.extend_apply _ _ _
    have h2 : Function.extend (Function.Embedding.sectL W FW.out) b.val 0 (a, FW.out) =
        s.val FW.out :=
      ((Function.Embedding.sectL W FW.out).injective.extend_apply _ _ a).trans (by simp [b])
    rw [h1, h2]
  refine ⟨fun b' => if b' = b then liftI e R else 0, fun b' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · refine (isSupportedOn_liftI e.injective hR).mono fun x hx => ?_
      obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
      simpa [he] using hf
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  · rw [hP, liftI_mul e.injective, hlift]
    dsimp only
    rw [sum_eq_single b (fun b' _ hb' => by rw [ite_eq_right hb', Matrix.mul_zero])
        fun h => absurd (mem_univ _) h, ite_eq_left rfl]

/-- **One round of distillation without measurement simulates the circuit** (Gottesman,
Sections 13.5, 15.3.1, in the form of Lemma 14.5): a realization of the circuit of factories
with block-local faults confined to `F'` and coherently ideal locations elsewhere has the
outcome distribution of such a realization of the circuit, with faults confined to the bad
locations of `F'`: a factory with at most one faulty magic state and no other fault is a
coherently ideal preparation of the magic state. -/
theorem LvlT.exists_sim_dist (X : LvlT Out) {F' : Finset (Fin (slotN X.n facK + 2))}
    (r : X.dist.Ws.noisy.Real F') :
    ∃ r0 : X.Ws.noisy.Real (X.distBad F'), X.Ws.noisy.out r0 = X.dist.Ws.noisy.out r := by
  have hkind : ∀ j (s : Fin facK),
      X.distWs.kind (slotIx X.n facK (j, s)) = distSeg (X.Ws.kind j) s.val :=
    fun j s => slotKind_slotIx (fun j => distSeg (X.Ws.kind j)) j s
  refine exists_cohReal_merge X.Ws.circuit X.Ws.supp X.distWs FW.out rfl (fun _ => rfl)
    (fun j s x hx => ?_) F' (X.distBad F') (fun j hj Y hY => ?_) r
  · rw [WSpec.supp, hkind] at hx
    exact fst_mem_supp_of_mem_distSeg _ _ hx
  obtain ⟨hb1, hb2⟩ := not_or.1 fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
  set G : Finset ℕ :=
    (univ.filter fun s : Fin facK => slotIx X.n facK (j, s) ∈ F').image Fin.val with hGdef
  have hG : ∀ s : Fin facK, s.val ∈ G ↔ slotIx X.n facK (j, s) ∈ F' := by
    intro s
    simp only [hGdef, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨s', hs', hs⟩ => Fin.ext hs ▸ hs', fun h => ⟨s, h, rfl⟩⟩
  have hY' : ∀ l < facK, Y l ∈ locSet (distSeg (X.Ws.kind j) l) (l ∈ G) := by
    intro l hl
    have h := hY ⟨l, hl⟩
    rwa [hkind, locSet_congr _ (hG ⟨l, hl⟩).symm] at h
  cases hT : X.isT j
  · have hk : X.Ws.kind j ∉ (tFr : Set (WLoc X.W)) := by simpa [LvlT.isT] using hT
    have htol : X.tol j = ∅ := by simp [LvlT.tol, hT]
    refine exists_sum_liftI_distSeg_of_notMem hk fun l hl => ?_
    have hlG : l ∉ G := fun h => hb1 ⟨⟨l, hl⟩, by simp [htol], (hG ⟨l, hl⟩).1 h⟩
    have h := hY' l hl
    rwa [locSet, ite_eq_right hlG] at h
  · obtain ⟨a, ha⟩ : X.Ws.kind j ∈ (tFr : Set (WLoc X.W)) := by simpa [LvlT.isT] using hT
    have htol : X.tol j = tSlots := by simp [LvlT.tol, hT]
    have hsub : ∀ s : Fin facK, slotIx X.n facK (j, s) ∈ F' → s ∈ tSlots := fun s hs => by
      by_contra hn
      exact hb1 ⟨s, htol ▸ hn, hs⟩
    rw [← ha] at hY'
    have hGF : ∀ l ∈ G, ∃ i : Fin 15, l = 62 + 5 * i.val := by
      intro l hl
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hl
      obtain ⟨i, hi⟩ := (mem_filter.1 (hsub s (mem_filter.1 hs).2)).2
      exact ⟨i, hi⟩
    have hGc : #G ≤ 1 := by
      have hfil : (univ.filter fun s : Fin facK => slotIx X.n facK (j, s) ∈ F') =
          (X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ F' := by
        ext s
        simp only [mem_filter, mem_univ, true_and, htol]
        exact ⟨fun h => ⟨hsub s h, h⟩, fun h => h.2⟩
      refine card_image_le.trans ?_
      rw [hfil]
      omega
    have h := exists_sum_liftI_distSeg_prepT a hGF hGc hY'
    rw [ha] at h
    exact h

/-- The bad locations have pairwise disjoint malignant witnesses in the fault path: the
segments of different locations are disjoint. -/
theorem LvlT.exists_disjoint_witness_dist (X : LvlT Out)
    (F' : Finset (Fin (slotN X.n facK + 2))) :
    ∃ g : Fin (X.n + 2) → Finset (Fin (slotN X.n facK + 2)),
      (∀ j ∈ X.distBad F', g j ∈ X.distMal j ∧ g j ⊆ F') ∧
        ∀ j ∈ X.distBad F', ∀ j' ∈ X.distBad F', j ≠ j' → Disjoint (g j) (g j') := by
  classical
  have key : ∀ j, ∃ S : Finset (Fin (slotN X.n facK + 2)),
      (j ∈ X.distBad F' → S ∈ X.distMal j ∧ S ⊆ F') ∧
        ∀ x ∈ S, ∃ s, x = slotIx X.n facK (j, s) := by
    intro j
    by_cases h1 : ∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ F'
    · obtain ⟨s, hs, hsF⟩ := h1
      refine ⟨{slotIx X.n facK (j, s)}, fun _ => ⟨?_, by simpa using hsF⟩,
        fun x hx => ⟨s, by simpa using hx⟩⟩
      exact mem_union_left _ (mem_image.2 ⟨s, by simpa using hs, rfl⟩)
    by_cases h2 : 2 ≤ #((X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ F')
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h2
      refine ⟨T.image fun s => slotIx X.n facK (j, s), fun _ => ⟨?_, ?_⟩, ?_⟩
      · exact mem_union_right _ (mem_image.2
          ⟨T, mem_powersetCard.2 ⟨hT.trans (filter_subset _ _), hTc⟩, rfl⟩)
      · intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 (hT hs)).2
      · intro x hx
        obtain ⟨s, -, rfl⟩ := mem_image.1 hx
        exact ⟨s, rfl⟩
    · exact ⟨∅, fun hj => ((mem_filter.1 hj).2.elim h1 h2).elim, by simp⟩
  choose g hg hgs using key
  refine ⟨g, fun j hj => hg j hj, fun j _ j' _ hne => disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨s, rfl⟩ := hgs j x hx
  obtain ⟨s', hs'⟩ := hgs j' _ hx'
  exact hne (congrArg Prod.fst ((slotIx X.n facK).injective hs'))

/-- **One round of magic state distillation without measurement as a level reduction**
(Gottesman, Sections 13.5, 15.3.1 with Lemma 14.5 and Procedure 14.1). -/
noncomputable def LvlT.distRed (X : LvlT Out) :
    LevelReduction X.dist.Ws.noisy X.Ws.noisy where
  bad := X.distBad
  malignant := X.distMal
  sim r := X.exists_sim_dist r
  exists_disjoint_witness := X.exists_disjoint_witness_dist

/-- **The rate of a location after a round of distillation** (Gottesman, Section 13.5,
Theorem 14.6): if the preparations of magic states of the circuit of factories have rates at
most `q` and its other locations rates at most `e`, a preparation of a magic state of the
circuit has the rate at most `105 q² + 178 e` and another location at most `193 e`. -/
theorem LvlT.distRed_rate_le (X : LvlT Out) {p : Fin (slotN X.n facK + 2) → ℝ} {q e : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq : ∀ x, X.dist.isT x = true → p x ≤ q)
    (he : ∀ x, X.dist.isT x = false → p x ≤ e) (j : Fin (X.n + 2)) :
    X.distRed.rate p j ≤ if X.isT j = true then 105 * q ^ 2 + 178 * e else 193 * e := by
  classical
  set f : Finset (Fin (slotN X.n facK + 2)) → ℝ := fun S => ∏ l ∈ S, p l with hf
  have hf0 : ∀ S, 0 ≤ f S := fun S => prod_nonneg fun l _ => hp0 l
  have hA : ∀ s ∉ X.tol j, X.dist.isT (slotIx X.n facK (j, s)) = false := by
    intro s hs
    rw [X.isT_dist]
    cases hj : X.isT j
    · rfl
    · simp only [LvlT.tol, hj, ↓reduceIte] at hs
      simp [hs]
  have hB : ∀ s ∈ X.tol j, X.dist.isT (slotIx X.n facK (j, s)) = true := by
    intro s hs
    rw [X.isT_dist]
    cases hj : X.isT j
    · simp [LvlT.tol, hj] at hs
    · simp only [LvlT.tol, hj, ↓reduceIte] at hs
      simp [hs]
  have hsumA : ∑ S ∈ (univ \ X.tol j).image (fun s => {slotIx X.n facK (j, s)}), f S ≤
      #(univ \ X.tol j) * e := by
    refine (sum_image_le_of_nonneg fun S _ => hf0 S).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    simp only [hf, prod_singleton]
    exact he _ (hA s (mem_sdiff.1 hs).2)
  have hsumB : ∑ S ∈ ((X.tol j).powersetCard 2).image
      (fun T => T.image fun s => slotIx X.n facK (j, s)), f S ≤
      #((X.tol j).powersetCard 2) * q ^ 2 := by
    refine (sum_image_le_of_nonneg fun S _ => hf0 S).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun T hT => ?_
    obtain ⟨hTs, hTc⟩ := mem_powersetCard.1 hT
    simp only [hf]
    rw [prod_image fun s _ s' _ h => (Prod.ext_iff.1 ((slotIx X.n facK).injective h)).2]
    exact (prod_le_prod₀ (fun s _ => hp0 _) fun s hs => hq _ (hB s (hTs hs))).trans
      (by rw [prod_const, hTc])
  have hsum : X.distRed.rate p j ≤ #(univ \ X.tol j) * e +
      #((X.tol j).powersetCard 2) * q ^ 2 := by
    have h := sum_union_inter (s₁ := (univ \ X.tol j).image fun s => {slotIx X.n facK (j, s)})
      (s₂ := ((X.tol j).powersetCard 2).image fun T => T.image fun s => slotIx X.n facK (j, s))
      (f := f)
    have h0 := sum_nonneg (s := ((univ \ X.tol j).image fun s => {slotIx X.n facK (j, s)}) ∩
      ((X.tol j).powersetCard 2).image fun T => T.image fun s => slotIx X.n facK (j, s))
      fun S _ => hf0 S
    change ∑ S ∈ X.distMal j, f S ≤ _
    rw [LvlT.distMal]
    linarith
  cases hj : X.isT j
  · have ht : X.tol j = ∅ := by simp [LvlT.tol, hj]
    rw [ht, sdiff_empty, card_univ, Fintype.card_fin, card_powersetCard, card_empty] at hsum
    simpa [facK] using hsum
  · have ht : X.tol j = tSlots := by simp [LvlT.tol, hj]
    rw [ht, card_sdiff_of_subset (subset_univ _), card_powersetCard, card_tSlots, card_univ,
      Fintype.card_fin] at hsum
    simp only [↓reduceIte]
    norm_num [facK, Nat.choose] at hsum
    linarith

/-- **The two rates after a round of distillation**: `105 q² + 178 e` for the magic states
(`true`) and `193 e` for the other locations (`false`). -/
def dStep (r : Bool → ℝ) : Bool → ℝ
  | true => 105 * r true ^ 2 + 178 * r false
  | false => 193 * r false

/-- The map of the two rates preserves nonnegative rates. -/
theorem dStep_nonneg {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ dStep r := by
  intro b
  have h1 := hr true
  have h0 := hr false
  simp only [Pi.zero_apply] at h1 h0 ⊢
  cases b
  · exact mul_nonneg (by norm_num) h0
  · exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) h0)

/-- The rate of the locations other than preparations of magic states after `k` rounds. -/
theorem dStep_iterate_false (k : ℕ) (r : Bool → ℝ) :
    (dStep^[k] r) false = 193 ^ k * r false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dStep, ih]
    ring

/-- The rates stay nonnegative under any number of rounds. -/
theorem dStep_iterate_nonneg (k : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ dStep^[k] r := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dStep_nonneg ih

/-- **The rate of the magic states after `k` rounds of distillation**: if `105 q ≤ 1 / 4`
and `105 · 193 ^ k e ≤ 1 / 16`, then `105 q_k ≤ (105 q) ^ (2 ^ k) + 420 · 193 ^ k e`, for
the rates `q` of the magic states and `e` of the other locations before the rounds. -/
theorem dStep_iterate_true_le (k : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r)
    (hq : 105 * r true ≤ 1 / 4) (he : 105 * 193 ^ k * r false ≤ 1 / 16) :
    105 * (dStep^[k] r) true ≤ (105 * r true) ^ 2 ^ k + 420 * 193 ^ k * r false := by
  have he0 : 0 ≤ r false := hr false
  have hq0 : 0 ≤ r true := hr true
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    have hη0 : 0 ≤ 105 * 193 ^ k * r false := by positivity
    have hη : 105 * 193 ^ k * r false ≤ 1 / 16 := by
      refine le_trans ?_ he
      rw [pow_succ]
      nlinarith
    have hu0 : 0 ≤ 105 * (dStep^[k] r) true :=
      mul_nonneg (by norm_num) (dStep_iterate_nonneg k hr true)
    have hA0 : 0 ≤ (105 * r true) ^ 2 ^ k := by positivity
    have hA : (105 * r true) ^ 2 ^ k ≤ 1 / 4 :=
      (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans hq
    have hsq := mul_le_mul (ih hη) (ih hη) hu0 (by positivity)
    rw [Function.iterate_succ_apply', dStep, dStep_iterate_false, pow_succ 2 k, pow_mul,
      pow_succ 193 k]
    nlinarith

/-- **One round of magic state distillation without measurement squares the error rate of
the magic states** (Gottesman, Section 13.5 with Section 15.3.1 and Theorem 14.6): adversarial
noise on the circuit of factories with the rate `r true` at the preparations of magic states
and `r false` at the other locations is such noise on the circuit with the rates
`105 (r true)² + 178 r false` and `193 r false`. -/
theorem LvlT.profileReduces_dist (X : LvlT Out) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I X.dist.Ws.noisy X.Ws.noisy X.dist.isT X.isT r (dStep r) := by
  refine X.distRed.profileReduces fun j => ?_
  have h := X.distRed_rate_le (p := fun x => r (X.dist.isT x)) (q := r true) (e := r false)
    (fun x => hr _) (fun x hx => by rw [hx]) (fun x hx => by rw [hx]) j
  cases hj : X.isT j <;> simp only [hj, dStep] at h ⊢ <;> exact h

/-- **`k` rounds of magic state distillation without measurement** (Gottesman, Section 13.5
with Section 15.3.1): the two rates are mapped `k` times by `MFGad.dStep`. -/
theorem profileReduces_distN (X : LvlT Out) (I : Type*) [Fintype I] (k : ℕ) {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I (distN X k).Ws.noisy X.Ws.noisy (distN X k).isT X.isT r
      (dStep^[k] r) := by
  induction k generalizing r with
  | zero => exact fun ν hν => ⟨ν, rfl, hν⟩
  | succ k ih =>
    intro ν hν
    obtain ⟨ν₁, h1, hr1⟩ := (distN X k).profileReduces_dist I hr ν hν
    obtain ⟨ν₀, h0, hr0⟩ := ih (dStep_nonneg hr) ν₁ hr1
    exact ⟨ν₀, h0.trans h1, by rwa [Function.iterate_succ_apply]⟩

end MFGad

end HilbertMB
