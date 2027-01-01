/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitCircuit.Links
import FTQCLean.FT.Tower.BitCircuit.LinkGadgets

/-!
# Good extended rectangles with one fault

The extended rectangle (exRec) of a location `j` of a circuit consists of the error-correction (EC)
gadgets on the incoming links of `j` (leading), the gadget of `j` and the EC gadgets on its
outgoing links (trailing). In the proof of the threshold theorem the trailing EC gadgets shared
with a bad exRec are removed (Definition 14.3 and Procedure 14.1). For a code correcting `t = 1`
error a good exRec has at most one faulty location, so a fault in one part of it leaves the other
parts free of faults. This file states these facts for the circuit graph `BitTower.wiring` of any
circuit, any labels of the locations of the gadgets and any type `V` of faults with a zero. They
hold for every code; the level reductions of the towers use them.

## Main definitions

* `BitTower.InTrunc hP B j s`: the site `s` lies in the exRec of `j`, truncated at the outgoing
  links whose consumer lies in `B`.
* `BitTower.GoodOne hP B F`: the truncated exRec of every location outside `B` has at most one
  site with a nonzero fault.
* `BitTower.LeadClean F j q`: the leading EC gadgets of `j` on the qubit `q` are fault-free.

## Main statements

* `BitTower.goodOne_of_bad`: the bad locations of Procedure 14.1 for `t = 1` have this property.
* `BitTower.GoodOne.trail_faulty`, `BitTower.GoodOne.lead_of_gad`, `BitTower.GoodOne.of_lead`: a
  fault in the trailing EC gadget, in the gadget, or in a leading EC gadget of a good location
  leaves the rest of its exRec free of faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definitions 14.2, 14.3 and 14.4, Procedure 14.1 (for `t = 1`).
-/

open Finset

namespace BitTower

open DagExRec (Site)

variable {I Q L Le V : Type} {Lg : L → Type} [HasSupp I Q] [DecidableEq Q] [DecidableEq L]
  [Zero V] {P : List (L × I)}

/-- The location consuming a link comes after the one producing it. -/
theorem prod_ne_cons (hP : (P.map Prod.fst).Nodup) (k : Link P) : k.val.1 ≠ k.cons := fun h => by
  have := lpos_lt_of_nextUse hP k.nextUse_eq
  rw [h] at this
  exact lt_irrefl _ this

/-- The site `s` lies in the exRec of `j`, truncated at the outgoing links whose consumer lies in
`B` (Definitions 14.2 and 14.3). -/
def InTrunc (hP : (P.map Prod.fst).Nodup) (B : Finset L) (j : L) (s : Site (Link P) Le Lg) :
    Prop :=
  (wiring P hP).inExRec j (fun k => decide (k.val.1 = j ∧ k.cons ∈ B)) s = true

/-- **Good exRecs with one fault**: the exRec of a location outside `B`, truncated at the links
into `B`, has at most one site with a nonzero fault. -/
def GoodOne (hP : (P.map Prod.fst).Nodup) (B : Finset L) (F : Site (Link P) Le Lg → V) : Prop :=
  ∀ j, j ∉ B → ∀ s₁ s₂, InTrunc hP B j s₁ → InTrunc hP B j s₂ → F s₁ ≠ 0 → F s₂ ≠ 0 → s₁ = s₂

/-- The leading EC gadgets of `j` on the qubit `q` are fault-free. -/
def LeadClean (F : Site (Link P) Le Lg → V) (j : L) (q : Q) : Prop :=
  ∀ k : Link P, k.cons = j → k.val.2 = q → ∀ e, F (Site.ec k e) = 0

theorem leadClean_iff (hP : (P.map Prod.fst).Nodup) {F : Site (Link P) Le Lg → V} {k : Link P} :
    LeadClean F k.cons k.val.2 ↔ ∀ e, F (Site.ec k e) = 0 :=
  ⟨fun h => h k rfl rfl, fun h k' hc hq => by
    rw [link_eq_of_cons_eq hP hq hc]
    exact h⟩

variable {hP : (P.map Prod.fst).Nodup} {B : Finset L} {F : Site (Link P) Le Lg → V}

theorem inTrunc_gad (l : L) (g : Lg l) : InTrunc (Le := Le) hP B l (Site.gad l g) :=
  ((wiring P hP).inExRec_gad l _ l g).mpr rfl

theorem inTrunc_lead {l : L} {k : Link P} (hk : k.cons = l) (e : Le) :
    InTrunc (Lg := Lg) hP B l (Site.ec k e) :=
  ((wiring P hP).inExRec_ec l _ k e).mpr (Or.inl hk)

theorem inTrunc_trail {l : L} {k : Link P} (hk : k.val.1 = l) (hc : k.cons ∉ B) (e : Le) :
    InTrunc (Lg := Lg) hP B l (Site.ec k e) :=
  ((wiring P hP).inExRec_ec l _ k e).mpr (Or.inr ⟨hk, by simp [hc]⟩)

section Bad

variable [Fintype L] {t : ℕ} {Φ : Finset (Site (Link P) Le Lg)}

/-- The truncation of Procedure 14.1 removes the links into the bad locations. -/
theorem mem_faultsIn_iff {l : L} {s : Site (Link P) Le Lg} :
    s ∈ (wiring P hP).faultsIn Φ l ((wiring P hP).cutOf t Φ l) ↔
      s ∈ Φ ∧ InTrunc hP ((wiring P hP).bad t Φ) l s := by
  have h : (wiring P hP).cutOf t Φ l =
      fun k => decide (k.val.1 = l ∧ k.cons ∈ (wiring P hP).bad t Φ) := funext fun k => by
    rw [Bool.eq_iff_iff, (wiring P hP).cutBy_eq_true_iff, decide_eq_true_iff]
    rfl
  rw [h]
  exact mem_filter

/-- **A good exRec has at most one faulty location** (Procedure 14.1 with `t = 1`). -/
theorem goodOne_of_bad (hF : ∀ s, s ∉ Φ → F s = 0) : GoodOne hP ((wiring P hP).bad 1 Φ) F :=
  fun _ hj _ _ h₁ h₂ f₁ f₂ =>
    card_le_one.mp ((wiring P hP).card_faultsIn_le_of_notMem_bad hj)
      _ (mem_faultsIn_iff.mpr ⟨by_contra fun h => f₁ (hF _ h), h₁⟩)
      _ (mem_faultsIn_iff.mpr ⟨by_contra fun h => f₂ (hF _ h), h₂⟩)

end Bad

namespace GoodOne

variable (hG : GoodOne hP B F) {l : L} (hl : l ∉ B)
include hG hl

theorem excl {s₀ s : Site (Link P) Le Lg} (h₀ : InTrunc hP B l s₀) (f₀ : F s₀ ≠ 0)
    (hs : InTrunc hP B l s) (hne : s ≠ s₀) : F s = 0 :=
  by_contra fun h => hne (hG l hl s s₀ hs h₀ h f₀)

/-- A part of a good exRec has at most one fault. -/
theorem part_single {α : Type} [Inhabited α] (σ : α → Site (Link P) Le Lg)
    (hσ : ∀ a, InTrunc hP B l (σ a)) (hinj : Function.Injective σ) :
    ∃ a₀, ∀ a, a ≠ a₀ → F (σ a) = 0 := by
  by_cases h : ∃ a, F (σ a) ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    exact ⟨a₀, fun a ha => hG.excl hl (hσ a₀) h₀ (hσ a) fun he => ha (hinj he)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨default, fun a _ => h a⟩

/-- If a part of a good exRec has a fault, a disjoint part has none. -/
theorem part_excl {α γ : Type} {σ : α → Site (Link P) Le Lg} {τ : γ → Site (Link P) Le Lg}
    (hσ : ∀ a, InTrunc hP B l (σ a)) (hτ : ∀ c, InTrunc hP B l (τ c)) (hd : ∀ a c, σ a ≠ τ c)
    (h : ¬∀ a, F (σ a) = 0) (c : γ) : F (τ c) = 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp h
  exact hG.excl hl (hσ a) ha (hτ c) (hd a c).symm

/-- **The trailing EC gadget of a good location**: if it has a fault, the rest of the exRec has
none. -/
theorem trail_faulty {k : Link P} (hk : k.val.1 = l) (hc : k.cons ∉ B)
    (hec : ¬∀ e, F (Site.ec k e) = 0) : (∀ g, F (Site.gad l g) = 0) ∧ ∀ q, LeadClean F l q :=
  ⟨hG.part_excl hl (inTrunc_trail hk hc) (inTrunc_gad l) (fun _ _ => Site.ec_ne_gad _ _ _ _) hec,
    fun _ _ hk' _ => hG.part_excl hl (inTrunc_trail hk hc) (inTrunc_lead hk') (fun _ _ he =>
      prod_ne_cons hP k (hk.trans ((Site.ec_injective2 he).1 ▸ hk').symm)) hec⟩

/-- The trailing EC gadget of a good location has at most one fault. -/
theorem trail_single [Inhabited Le] {k : Link P} (hk : k.val.1 = l) (hc : k.cons ∉ B) :
    ∃ e₀, ∀ e, e ≠ e₀ → F (Site.ec k e) = 0 :=
  hG.part_single hl _ (inTrunc_trail hk hc) fun _ _ he => (Site.ec_injective2 he).2

/-- The gadget of a good location has at most one fault. -/
theorem gad_single [Inhabited (Lg l)] : ∃ g₀, ∀ g, g ≠ g₀ → F (Site.gad l g) = 0 :=
  hG.part_single hl _ (inTrunc_gad l) (Site.gad_injective l)

/-- If the gadget of a good location has a fault, its leading EC gadgets have none. -/
theorem lead_of_gad (hg : ¬∀ g, F (Site.gad l g) = 0) (q : Q) : LeadClean F l q :=
  fun _ hk _ => hG.part_excl hl (inTrunc_gad l) (inTrunc_lead hk)
    (fun _ _ => (Site.ec_ne_gad _ _ _ _).symm) hg

/-- If a leading EC gadget of a good location has a fault, the gadget and the other leading EC
gadgets have none. -/
theorem of_lead {q : Q} (hq : ¬LeadClean F l q) :
    (∀ g, F (Site.gad l g) = 0) ∧ ∀ q', q' ≠ q → LeadClean F l q' := by
  simp only [LeadClean, not_forall] at hq
  obtain ⟨k, hk, hkq, e, he⟩ := hq
  have hex : ¬∀ _ : Unit, F (Site.ec k e) = 0 := fun h => he (h ())
  exact ⟨hG.part_excl hl (fun _ => inTrunc_lead hk e) (inTrunc_gad l)
    (fun _ _ => Site.ec_ne_gad _ _ _ _) hex, fun q' hq' k' hk' hkq' =>
      hG.part_excl hl (fun _ => inTrunc_lead hk e) (inTrunc_lead hk') (fun _ _ he' =>
        hq' (hkq'.symm.trans ((Site.ec_injective2 he').1 ▸ hkq))) hex⟩

end GoodOne

end BitTower
