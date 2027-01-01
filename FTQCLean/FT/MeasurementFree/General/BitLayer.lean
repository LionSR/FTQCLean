/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.WireStep
/-!
# Layers of gates on bits (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): the classical processing of a gadget without
measurement is done by reversible gates on bits. This file defines the gate that adds functions
of some bits to other bits, and describes the runs of a layer of gates on disjoint bits: each
fault spoils the bits of one gate.

## Main definitions

* `WRun.addAct`, `WRun.addPerm`: the reversible gate that adds functions of the bits of `C` to
  the bits of `T`.
* `WRun.IsBitGate`: a location that acts on bits only, as a map on their values.

## Main statements

* `WRun.IsBitGate.layer`: a run of a layer of gates on disjoint bits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WRun

variable {V A : Type} [DecidableEq V]

/-! ### Additions of functions of bits to bits -/

section Add

/-- **The addition of functions of the bits of `C` to the bits of `T`.** -/
def addAct (C T : Finset V) (F : (V → F2) → V → F2) (σ : V → F2) (v : V) : F2 :=
  if v ∈ T then σ v + F (labOf C σ).val v else σ v

variable {C T : Finset V}

/-- An addition does not change the bits it reads. -/
theorem labOf_addAct (h : Disjoint C T) (F : (V → F2) → V → F2) (σ : V → F2) :
    labOf C (addAct C T F σ) = labOf C σ :=
  labOf_eq_labOf_iff.2 fun _ hv => ite_eq_right (disjoint_left.1 h hv)

/-- An addition twice changes nothing. -/
theorem addAct_addAct (h : Disjoint C T) (F : (V → F2) → V → F2) (σ : V → F2) :
    addAct C T F (addAct C T F σ) = σ := by
  funext v
  rw [addAct, labOf_addAct h, addAct]
  split_ifs
  · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rfl

/-- **The reversible gate of an addition** on the bits `C ∪ T`. -/
def addPerm (h : Disjoint C T) (F : (V → F2) → V → F2) : Equiv.Perm (Lab (C ∪ T)) :=
  Function.Involutive.toPerm
    (fun s => ⟨addAct C T F s.val, fun v hv =>
      (ite_eq_right fun hT => hv (mem_union_right _ hT)).trans (s.property v hv)⟩)
    fun s => Subtype.ext (addAct_addAct h F s.val)

/-- The gate of an addition acts on configurations as the addition. -/
theorem bgMap_addPerm (h : Disjoint C T) (F : (V → F2) → V → F2) (σ : V → F2) :
    bgMap (C ∪ T) (addPerm h F) σ = addAct C T F σ := by
  have hC : labOf C (labOf (C ∪ T) σ).val = labOf C σ :=
    labOf_eq_labOf_iff.2 fun v hv => ite_eq_left (mem_union_left _ hv)
  funext v
  by_cases hv : v ∈ C ∪ T
  · refine (ite_eq_left hv).trans ?_
    change addAct C T F (labOf (C ∪ T) σ).val v = _
    have h1 : (labOf (C ∪ T) σ).val v = σ v := ite_eq_left hv
    rw [addAct, hC, h1, addAct]
  · exact (ite_eq_right hv).trans
      (ite_eq_right fun hT => hv (mem_union_right _ hT)).symm

end Add

/-! ### Layers of gates on disjoint bits -/

variable [Fintype V] [Fintype A] {qw : A ↪ V}

/-- **The location `k` acts on bits only, as the map `f`**: it acts on no qubit, a nonzero block
of its Kraus operators is the identity on the qubits from `z` to `f z`, and the new values of
its bits depend on their old values only. -/
structure IsBitGate (qw : A ↪ V) (k : WLoc V) (f : (V → F2) → V → F2) : Prop where
  /-- The location acts on no qubit. -/
  off : ∀ a, qw a ∉ k.supp
  /-- The location maps the values `z` of the bits to `f z`. -/
  step : ∀ {z z₁ : V → F2} (g : k.fam.idx), IsCl qw z → IsCl qw z₁ →
    bsl qw z₁ z (k.fam.op g) ≠ 0 → z₁ = f z ∧ bsl qw z₁ z (k.fam.op g) = 1
  /-- The new values of the bits of the location depend on their old values only. -/
  on : ∀ {z y : V → F2}, (∀ v ∈ k.supp, z v = y v) → ∀ v ∈ k.supp, f z v = f y v
  /-- The other bits keep their values. -/
  out : ∀ (z : V → F2) (v : V), v ∉ k.supp → f z v = z v

/-- The reset of a bit. -/
theorem isBitGate_reset {c : V} (hc : ∀ a, qw a ≠ c) :
    IsBitGate qw (WLoc.reset c) fun z => Function.update z c 0 where
  off a ha := hc a (mem_singleton.1 ha)
  step _ hz hz₁ h := bsl_reset hc hz hz₁ h
  on _ v hv := by
    obtain rfl := mem_singleton.1 hv
    rw [Function.update_self, Function.update_self]
  out _ v hv := Function.update_of_ne (fun h => hv (mem_singleton.2 h)) _ _

/-- An addition of functions of bits to bits. -/
theorem isBitGate_add {C T : Finset V} (h : Disjoint C T) (F : (V → F2) → V → F2)
    (hq : ∀ a, qw a ∉ C ∪ T) :
    IsBitGate qw (WLoc.bgate (C ∪ T) (addPerm h F)) (addAct C T F) where
  off := hq
  step _ hz hz₁ hne := by
    have := bsl_bgate hq (addPerm h F) hz hz₁ hne
    rwa [bgMap_addPerm] at this
  on {z y} hzy v hv := by
    have hC : labOf C z = labOf C y :=
      labOf_eq_labOf_iff.2 fun w hw => hzy w (mem_union_left _ hw)
    rw [addAct, addAct, hC, hzy v hv]
  out z v hv := ite_eq_right fun hT => hv (mem_union_right _ hT)

/-- Bits that wait. -/
theorem isBitGate_hold {S : Finset V} (hq : ∀ a, qw a ∉ S) :
    IsBitGate qw (WLoc.hold S) id where
  off := hq
  step _ hz hz₁ h := bsl_hold hq hz hz₁ h
  on h := h
  out _ _ _ := rfl

/-- **A layer of gates on disjoint bits** (Gottesman, Section 15.3.1): in a run with `s` faults
all gates but at most `s` give the bits their ideal values, the other bits keep their values and
the qubits are multiplied by a scalar. -/
theorem IsBitGate.layer [DecidableEq A] {ι : Type} {k : ι → WLoc V}
    {f : ι → (V → F2) → V → F2} (hk : ∀ i, IsBitGate qw (k i) (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (k i).supp (k j).supp) {l : List ι} (hl : l.Nodup) {s : ℕ}
    {z z' : V → F2} {B : Matrix (A → F2) (A → F2) ℂ} (hz : IsCl qw z)
    (h : WRun qw (l.map k) s z z' B) :
    (∃ c : ℂ, B = c • 1) ∧ (∀ v, (∀ i ∈ l, v ∉ (k i).supp) → z' v = z v) ∧
      ∃ G : Finset ι, G.card ≤ s ∧ ∀ i ∈ l, i ∉ G → ∀ v ∈ (k i).supp, z' v = f i z v := by
  classical
  induction l generalizing s z B with
  | nil =>
    cases h
    exact ⟨⟨1, (one_smul _ _).symm⟩, fun _ _ => rfl, ∅, Nat.zero_le _, fun _ h => by simp at h⟩
  | cons i l ih =>
    have hil : i ∉ l := (List.nodup_cons.1 hl).1
    have hoff : ∀ j ∈ l, ∀ v ∈ (k i).supp, v ∉ (k j).supp := fun j hj v hv =>
      disjoint_left.1 (hd i j fun h => hil (h ▸ hj)) hv
    cases h with
    | ok g h₁ hne hr =>
      obtain ⟨rfl, h2⟩ := (hk i).step g hz h₁ hne
      obtain ⟨⟨c, rfl⟩, hfr, G, hG, hGi⟩ := ih (List.nodup_cons.1 hl).2 h₁ hr
      refine ⟨⟨c, by rw [h2, Matrix.mul_one]⟩, fun v hv => ?_, G, hG, fun j hj hjG v hv => ?_⟩
      · rw [hfr v fun j hj => hv j (List.mem_cons_of_mem _ hj),
          (hk i).out z v (hv i List.mem_cons_self)]
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact hfr v fun j' hj' => hoff j' hj' v hv
        · rw [hGi j hj hjG v hv]
          exact (hk j).on (fun w hw => (hk i).out z w fun hw' => hoff j hj w hw' hw) v hv
    | @fault _ _ s _ _ _ _ B₁ h₁ ho hB hr =>
      obtain ⟨⟨c, rfl⟩, hfr, G, hG, hGi⟩ := ih (List.nodup_cons.1 hl).2 h₁ hr
      have hB' : Matrix.IsSupportedOn (X := fun _ : A => F2) B₁ ∅ := by
        have : (univ.filter fun a => qw a ∈ (k i).supp) = ∅ :=
          filter_eq_empty_iff.2 fun a _ => (hk i).off a
        rwa [this] at hB
      obtain ⟨c', rfl⟩ : ∃ c' : ℂ, B₁ = c' • 1 := by
        refine ⟨B₁ (fun _ => 0) fun _ => 0, ?_⟩
        ext q' q
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs with hq
        · subst hq
          rw [mul_one]
          exact hB'.2 _ _ _ _ (by simp) (by simp) (fun _ _ => rfl) fun _ _ => rfl
        · rw [mul_zero]
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hq
          exact hB'.1 _ _ ⟨a, notMem_empty a, ha⟩
      refine ⟨⟨c * c', by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]⟩, fun v hv => ?_,
        insert i G, (card_insert_le _ _).trans (by omega), fun j hj hjG v hv => ?_⟩
      · rw [hfr v fun j hj => hv j (List.mem_cons_of_mem _ hj),
          ho v (hv i List.mem_cons_self)]
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd (mem_insert_self _ _) hjG
        · rw [hGi j hj (fun h => hjG (mem_insert_of_mem h)) v hv]
          exact (hk j).on (fun w hw => ho w fun hw' => hoff j hj w hw' hw) v hv

end WRun

end HilbertMB
