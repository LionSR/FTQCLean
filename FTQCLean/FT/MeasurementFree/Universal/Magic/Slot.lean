/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.Spec
import FTQCLean.FT.ExRec.Hilbert.Steane.ECChannel

/-!
# Circuits with classical wires whose locations are replaced by segments (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 13.5: in a measurement-free protocol the
preparation of a good magic state is itself a circuit without measurement, on ancilla wires.
This file holds what the constructions of that kind share: every location of a circuit is
replaced by a segment of `K` locations on the wires `W × A`, the wire `w` of the circuit being
`(w, a₀)` and the wires `(w, a)`, `a ≠ a₀`, its ancillas.

## Main definitions

* `MFGad.slotN`, `MFGad.slotIx`, `MFGad.slotKind`: the locations of the segments, in time order.
* `MFGad.ancInput`: the input state with the ancillas in `|0⟩`.
* `MFGad.locSet`, `MFGad.listProds`: the operators of a location that is ideal or faulty, and
  the products of one operator per location of a list.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- **The number of locations, minus two, of a circuit of `n + 2` segments of `K` locations.** -/
def slotN (n K : ℕ) : ℕ := (n + 2) * K - 2

theorem slotN_add_two (n K : ℕ) [NeZero K] : slotN n K + 2 = (n + 2) * K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have h : 2 ≤ (n + 2) * K := (Nat.le_add_left 2 n).trans (Nat.le_mul_of_pos_right _ hK)
  exact Nat.sub_add_cancel h

/-- **The location of the slot `s` of the segment `j`**: the segments follow each other in
time order. -/
def slotIx (n K : ℕ) [NeZero K] : Fin (n + 2) × Fin K ≃ Fin (slotN n K + 2) :=
  finProdFinEquiv.trans (finCongr (slotN_add_two n K).symm)

/-- The time of the slot `s` of the segment `j`. -/
theorem slotIx_val (n K : ℕ) [NeZero K] (j : Fin (n + 2)) (s : Fin K) :
    (slotIx n K (j, s)).val = s.val + K * j.val :=
  rfl

/-- The segments are in time order, and so are the slots of a segment. -/
theorem slotIx_lt_iff (n K : ℕ) [NeZero K] (j j' : Fin (n + 2)) (s s' : Fin K) :
    slotIx n K (j, s) < slotIx n K (j', s') ↔ j < j' ∨ j = j' ∧ s < s' := by
  rw [Fin.lt_def, slotIx_val, slotIx_val, Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  have hs := s.isLt
  have hs' := s'.isLt
  constructor
  · intro h
    by_contra hc
    rcases lt_trichotomy j.val j'.val with h1 | h1 | h1
    · exact hc (Or.inl h1)
    · rw [h1] at h
      exact hc (Or.inr ⟨h1, by omega⟩)
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at this
      omega
  · rintro (h | ⟨h, h'⟩)
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · rw [h]
      omega

variable {W' : Type}

/-- **The locations of a circuit made of segments**: the location of the slot `s` of the
segment `j` is `seg j s`. -/
def slotKind {n K : ℕ} [NeZero K] (seg : Fin (n + 2) → ℕ → WLoc W')
    (p : Fin (slotN n K + 2)) : WLoc W' :=
  seg ((slotIx n K).symm p).1 ((slotIx n K).symm p).2.val

theorem slotKind_slotIx {n K : ℕ} [NeZero K] (seg : Fin (n + 2) → ℕ → WLoc W')
    (j : Fin (n + 2)) (s : Fin K) : slotKind seg (slotIx n K (j, s)) = seg j s.val := by
  rw [slotKind, Equiv.symm_apply_apply]

variable {W A : Type}

/-- **The input state with the ancillas in `|0⟩`**: the wire `w` is `(w, a₀)`, the wires
`(w, a)` with `a ≠ a₀` are its ancillas. -/
noncomputable def ancInput [DecidableEq A] [Fintype W] [Fintype A] (a₀ : A)
    (input : (W → F2) → ℂ) (σ : W × A → F2) : ℂ :=
  input (fun w => σ (w, a₀)) * if ∀ w a, a ≠ a₀ → σ (w, a) = 0 then 1 else 0

/-- The input state with the ancillas in `|0⟩` is normalized. -/
theorem ancInput_norm [DecidableEq A] [Fintype W] [Fintype A] [DecidableEq W] (a₀ : A)
    {input : (W → F2) → ℂ} (h : star input ⬝ᵥ input = 1) :
    star (ancInput a₀ input) ⬝ᵥ ancInput a₀ input = 1 := by
  have hanc : ∀ σ : W × A → F2, star (ancInput a₀ input σ) * ancInput a₀ input σ ≠ 0 →
      ∀ w a, a ≠ a₀ → σ (w, a) = 0 := by
    intro σ hσ
    by_contra hc
    exact hσ (by rw [ancInput, ite_eq_right hc, mul_zero, mul_zero])
  have hval : ∀ σ : W × A → F2, (∀ w a, a ≠ a₀ → σ (w, a) = 0) →
      ancInput a₀ input σ = input fun w => σ (w, a₀) := fun σ hσ => by
    rw [ancInput, ite_eq_left hσ, mul_one]
  rw [← h]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_bij_ne_zero (fun σ _ _ => fun w => σ (w, a₀)) (fun _ _ _ => mem_univ _)
    (fun σ₁ _ h₁ σ₂ _ h₂ he => ?_) (fun x _ hx => ?_) (fun σ _ hσ => by rw [hval σ (hanc σ hσ)])
  · funext ⟨w, a⟩
    by_cases ha : a = a₀
    · subst ha
      exact congrFun he w
    · rw [hanc σ₁ h₁ w a ha, hanc σ₂ h₂ w a ha]
  · set σ : W × A → F2 := fun p => if p.2 = a₀ then x p.1 else 0
    have hx' : (fun w => σ (w, a₀)) = x := funext fun w => ite_eq_left rfl
    refine ⟨σ, mem_univ _, ?_, hx'⟩
    rwa [hval σ fun w a ha => ite_eq_right ha, hx']

variable [Fintype W] [DecidableEq W]

/-- **The operators of a location**: its ideal Kraus operators, or, when it is faulty, every
operator on its wires. -/
noncomputable def locSet (k : WLoc W) (faulty : Prop) [Decidable faulty] :
    Set (Matrix (W → F2) (W → F2) ℂ) :=
  if faulty then {M | Matrix.IsSupportedOn (X := fun _ : W => F2) M k.supp}
  else Set.range k.fam.op

/-- **The products, in time order, of one operator per location of a list** whose locations
at the positions of `F` are faulty. -/
noncomputable def listProds (L : List (WLoc W)) (F : Finset ℕ) : Set (Matrix (W → F2) (W → F2) ℂ) :=
  prodSet (fun l => locSet (L.getD l (WLoc.idle ∅)) (l ∈ F)) L.length

/-- A product, in time order, of operators placed on other wires is the placed product. -/
theorem liftI_prodUpTo {W' : Type} [Fintype W'] [DecidableEq W'] {e : W → W'}
    (he : Function.Injective e) (Y : ℕ → Matrix (W → F2) (W → F2) ℂ) :
    ∀ m, liftI e (prodUpTo Y m) = prodUpTo (fun l => liftI e (Y l)) m
  | 0 => liftI_one e
  | m + 1 => by rw [prodUpTo_succ, prodUpTo_succ, liftI_mul he, liftI_prodUpTo he Y m]

omit [Fintype W] [DecidableEq W] in
/-- Every value of the placed wires `S'` is the value of the wires `S` pushed along `e`. -/
theorem labOf_extend_surjective {W' : Type} [DecidableEq W'] (e : W ↪ W') {S : Finset W}
    {S' : Finset W'} (hS : S.map e = S') :
    Function.Surjective fun s : Lab S => labOf S' (Function.extend e s.val 0) := by
  subst hS
  intro b
  refine ⟨labPull e S b, ?_⟩
  change labOf (S.map e) (labPush e S (labPull e S b)).val = b
  rw [labOf_val]
  exact (labEquiv e S).right_inv b

/-- **Every Kraus operator of a location placed on other wires is a placed Kraus operator of
the location.** -/
theorem exists_fam_map_eq {W' : Type} [Fintype W'] [DecidableEq W'] (e : W ↪ W') (k : WLoc W)
    (b : (k.map e).fam.idx) : ∃ a, (k.map e).fam.op b = liftI e (k.fam.op a) := by
  cases k with
  | idle S =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e (Finset.map_empty e) b
    exact ⟨s, (liftI_mul_projOn e (liftI_one _) (Finset.map_empty e) s).symm⟩
  | hold S =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e rfl b
    exact ⟨s, (liftI_mul_projOn e (liftI_one _) rfl s).symm⟩
  | cnot x y =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e (Finset.map_empty e) b
    exact ⟨s, (liftI_mul_projOn e (liftI_permM e (cnotMap_comp e x y)
      (offImg_cnotMap e x y)) (Finset.map_empty e) s).symm⟩
  | had x =>
    have hU : liftI e (on1 x hadM) = on1 (e x) hadM := by
      rw [on1_eq_ctl1, on1_eq_ctl1]
      exact liftI_ctl1 e (Finset.map_empty e) x fun _ => rfl
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e (Finset.map_empty e) b
    exact ⟨s, (liftI_mul_projOn e hU (Finset.map_empty e) s).symm⟩
  | prep S ζ =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e rfl b
    exact ⟨s, (liftI_eraseOp e rfl (ζ := ζ) (ζ' := fun s => ζ (labPull e S s))
      (fun σ => by simp only [labPull_labOf_map]) s).symm⟩
  | reset c =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e (Finset.map_singleton e c) b
    exact ⟨s, (liftI_eraseOp e (Finset.map_singleton e c)
      (ζ := fun s => if s.val c = 0 then 1 else 0)
      (ζ' := fun s => if s.val (e c) = 0 then 1 else 0) (fun σ => by simp [labOf]) s).symm⟩
  | copy q c =>
    have hD : ({q, c} : Finset W).map e = {e q, e c} := by
      rw [Finset.map_insert, Finset.map_singleton]
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e hD b
    exact ⟨s, (liftI_mul_projOn e (liftI_permM e (cnotMap_comp e q c)
      (offImg_cnotMap e q c)) hD s).symm⟩
  | bgate S g =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e rfl b
    exact ⟨s, (liftI_mul_projOn e (liftI_permM e (bgMap_comp e S g)
      (offImg_bgMap e S _)) rfl s).symm⟩
  | cpauli S q x y =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e rfl b
    exact ⟨s, (liftI_mul_projOn e (liftI_ctl1 e rfl q fun σ => by
      simp only [labPull_labOf_map]) rfl s).symm⟩
  | cphase c q j =>
    obtain ⟨s, rfl⟩ := labOf_extend_surjective e (toFinset_optionMap e c).symm b
    exact ⟨s, (liftI_mul_projOn e (liftI_ctl1 e (toFinset_optionMap e c).symm q
      fun σ => by simp only [forall_toFinset_optionMap_iff]) (toFinset_optionMap e c).symm
      s).symm⟩

omit [DecidableEq W] in
/-- **An operator on placed wires is a placed operator**: an operator supported on the wires
`e w`, `w ∈ S`, is `liftI e M₀` for the operator `M₀` supported on `S` read off the
configurations that vanish off the image of `e`. -/
theorem exists_liftI_of_isSupportedOn {W' : Type} [Fintype W'] [DecidableEq W'] (e : W ↪ W')
    {S : Finset W} {M : Matrix (W' → F2) (W' → F2) ℂ}
    (hM : Matrix.IsSupportedOn (X := fun _ : W' => F2) M (S.map e)) :
    ∃ M₀, Matrix.IsSupportedOn (X := fun _ : W => F2) M₀ S ∧ M = liftI e M₀ := by
  have hg : ∀ (u : W → F2) (σ : W' → F2) (w : W), glueI e u σ (e w) = u w :=
    fun u σ w => congrFun (glueI_comp e.injective u σ) w
  have hoff : ∀ (u : W → F2) (σ : W' → F2) (v : W'), (∀ w, e w ≠ v) → glueI e u σ v = σ v :=
    fun u σ v hv => offImg_glueI e u σ v hv
  refine ⟨Matrix.of fun u v => M (glueI e u 0) (glueI e v 0), ⟨fun u v ⟨w, hw, hne⟩ => ?_,
    fun u v u' v' h1 h2 h3 h4 => ?_⟩, ?_⟩
  · refine hM.1 _ _ ⟨e w, fun hm => hw ((Finset.mem_map' e).1 hm), ?_⟩
    rwa [hg, hg]
  · refine hM.apply_eq (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      rw [hg, hg, h1 w hw]
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      rw [hg, hg, h2 w hw]
    · by_cases hv : ∃ w, e w = x
      · obtain ⟨w, rfl⟩ := hv
        have hw : w ∉ S := fun hw => hx (Finset.mem_map_of_mem e hw)
        rw [hg, hg, hg, hg]
        exact iff_of_true (h3 w hw) (h4 w hw)
      · push Not at hv
        rw [hoff _ _ _ hv, hoff _ _ _ hv, hoff _ _ _ hv, hoff _ _ _ hv]
  · ext σ τ
    simp only [liftI, of_apply]
    split_ifs with h
    · refine hM.apply_eq (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hx
        rw [hg]
        rfl
      · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hx
        rw [hg]
        rfl
      · by_cases hv : ∃ w, e w = x
        · obtain ⟨w, rfl⟩ := hv
          rw [hg, hg]
          rfl
        · push Not at hv
          rw [hoff _ _ _ hv, hoff _ _ _ hv]
          exact iff_of_true (h x hv) rfl
    · unfold F2.EqOffRange at h
      push Not at h
      obtain ⟨x, hx, hne⟩ := h
      refine hM.1 σ τ ⟨x, fun hm => ?_, hne⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hm
      exact hx w rfl

/-- **The operators of a location placed on other wires are placed operators of the
location**, ideal or arbitrary on its wires. -/
theorem exists_liftI_of_mem_locSet {W' : Type} [Fintype W'] [DecidableEq W'] (e : W ↪ W')
    (k : WLoc W) (faulty : Prop) [Decidable faulty] {M : Matrix (W' → F2) (W' → F2) ℂ}
    (hM : M ∈ locSet (k.map e) faulty) : ∃ M₀ ∈ locSet k faulty, M = liftI e M₀ := by
  unfold locSet at hM ⊢
  split_ifs at hM ⊢ with hf
  · rw [WLoc.supp_map] at hM
    obtain ⟨M₀, h₀, rfl⟩ := exists_liftI_of_isSupportedOn e hM
    exact ⟨M₀, h₀, rfl⟩
  · obtain ⟨b, rfl⟩ := hM
    obtain ⟨a, ha⟩ := exists_fam_map_eq e k b
    exact ⟨_, ⟨a, rfl⟩, ha⟩

/-- **Products of operators of a list placed on other wires**: every product of one operator
per location of the list `L` placed on the wires `e w`, ideal or arbitrary on the wires of the
location, is such a product for `L`, placed on the wires `e w`. -/
theorem exists_liftI_of_mem_listProds_map {W' : Type} [Fintype W'] [DecidableEq W']
    (e : W ↪ W') (L : List (WLoc W)) (F : Finset ℕ) {P : Matrix (W' → F2) (W' → F2) ℂ}
    (hP : P ∈ listProds (L.map (WLoc.map e)) F) : ∃ P₀ ∈ listProds L F, P = liftI e P₀ := by
  obtain ⟨Y, hY, rfl⟩ := hP
  rw [List.length_map] at hY ⊢
  have h : ∀ l, l < L.length →
      ∃ M₀ ∈ locSet (L.getD l (WLoc.idle ∅)) (l ∈ F), Y l = liftI e M₀ := by
    intro l hl
    have h1 : Y l ∈ locSet ((L.map (WLoc.map e)).getD l (WLoc.idle ∅)) (l ∈ F) := hY l hl
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map] at h1
    rw [List.getD_eq_getElem _ _ hl]
    exact exists_liftI_of_mem_locSet e _ _ h1
  choose g hg hgY using h
  refine ⟨prodUpTo (fun l => if hl : l < L.length then g l hl else 1) L.length,
    ⟨_, fun l hl => ?_, rfl⟩, ?_⟩
  · rw [dite_eq_left hl]
    exact hg l hl
  · rw [liftI_prodUpTo e.injective]
    exact prodUpTo_congr fun l hl => by rw [dite_eq_left hl]; exact hgY l hl

end MFGad

end HilbertMB
