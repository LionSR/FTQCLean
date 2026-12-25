/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Step
import FTQCLean.FT.Tower.AGP.Witness

/-!
# The extended rectangles of the simulation

The extended rectangle of a location `l` of the simulated circuit consists of the error
corrections before it, its gadget and the error corrections after it. Which error corrections
come before it is the *context* of `l`: the last locations on its inputs. This file places the
abstract rectangle of `FTQCLean.FT.Tower.AGP.Witness` in the simulation (`AGP.place`), defines the
malignant sets of a location with a given context (`AGP.mal`) as sets of locations of the
simulation with their contexts, and shows that an incorrect rectangle contains one of them
(`AGP.exists_mal`).

All rectangles are parts of the one of the `CNOT`, except that the leading error correction of a
preparation is the attempt which prepares the block.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Sections 3.1 and 8.2.
-/

open Finset

namespace AGP

open CSSTower

/-- The context of a location: the last locations, with the number of the output, on its first and
second input. -/
abbrev Cx (L : Type) : Type := Option (L × Bool) × Option (L × Bool)

set_option synthInstance.maxSize 1000 in
instance {L : Type} [DecidableEq L] : DecidableEq (Cx (FL L)) :=
  inferInstanceAs (DecidableEq (Option (FL L × Bool) × Option (FL L × Bool)))

instance {L : Type} [DecidableEq L] : DecidableEq (FL L × Cx (FL L)) :=
  instDecidableEqProd

section Place

variable {L : Type}

/-- The error correction in the region `r` of the rectangle of `l` with the context `c`. For the
basis `b = true` the second qubit of a `CNOT` is its control. -/
def er (b : Bool) (l : L) (c : Cx L) (r : Rg) : Option (L × Bool) :=
  if r.1 then some (l, b ^^ r.2) else if b ^^ r.2 then c.2 else c.1

/-- The ancilla `s` of the rectangle; `pr` says that `l` is a preparation. -/
def slX (pr b : Bool) (l : L) (c : Cx L) (s : Sl) : Option (Slot L) :=
  if pr && !s.1.1 then (if s.1.2 = b ∧ s.2 = b then some (.inl l) else none) else
    (er b l c s.1).map fun e => .inr (e, s.2)

/-- **The place of a location of the rectangle in the simulation**, with its context, when the
ancilla `s` uses the attempt `τ s`. -/
def place (pr b : Bool) (l : L) (c : Cx L) (τ : Sl → Fin 3) : XL → Option (FL L × Cx (FL L))
  | .inl (s, t, x) => (slX pr b l c s).map fun σ => (att σ t x, ctxA σ t x)
  | .inr (.inl (s, m, i)) => if pr && !s.1.1 then none else
      (er b l c s.1).map fun e => (ecl e s.2 m i, ctxM e (fun h => τ (s.1, h))
        (fun i => some (gad e.1 i, e.2)) s.2 (m, i))
  | .inr (.inr i) => some (gad l i,
      if pr then (some (att (.inl l) (τ ((false, b), b)) (.inr (2, i)), false), none) else
        (lE c.1 i, lE c.2 i))

/-- Does the location belong to the part of the rectangle which is considered? A trailing error
correction may be left out. -/
def live (b : Bool) (own : Bool → Prop) : XL → Prop
  | .inl (s, _, _) => s.1.1 = true → own (b ^^ s.1.2)
  | .inr (.inl (s, _, _)) => s.1.1 = true → own (b ^^ s.1.2)
  | .inr (.inr _) => True

/-- Is it a location of the gate? -/
def isGate : XL → Bool
  | .inr (.inr _) => true
  | _ => false

open Classical in
/-- **The faults of the simulation in the rectangle**; `cv` translates the faults of the gate. -/
noncomputable def phi (F : FL L → Fault) (cv : Fault → Fault) (pr b : Bool) (l : L) (c : Cx L)
    (own : Bool → Prop) (x : XL) : Fault :=
  if live b own x then (place pr b l c 0 x).elim 0 fun z =>
    if isGate x then cv (F z.1) else F z.1 else 0

theorem place_fst (pr b : Bool) (l : L) (c : Cx L) (τ τ' : Sl → Fin 3) (x : XL) :
    (place pr b l c τ x).map Prod.fst = (place pr b l c τ' x).map Prod.fst := by
  rcases x with ⟨s, t, x⟩ | ⟨s, m, i⟩ | i
  · rfl
  · simp only [place]
    split_ifs
    · rfl
    · cases er b l c s.1 <;> rfl
  · rfl

theorem place_att (pr b : Bool) (l : L) (c : Cx L) (τ τ' : Sl → Fin 3) (s : Sl) (t : Fin 3)
    (x : AL) : place pr b l c τ (.inl (s, t, x)) = place pr b l c τ' (.inl (s, t, x)) := rfl

/-- The error corrections of the rectangle are different. -/
def Sep (b : Bool) (l : L) (c : Cx L) : Prop :=
  ∀ r r' e, er b l c r = some e → er b l c r' = some e → r = r'

theorem place_injective {pr b : Bool} {l : L} {c : Cx L} (hs : Sep b l c) {τ : Sl → Fin 3}
    {x x' : XL} {z z' : FL L × Cx (FL L)} (h : place pr b l c τ x = some z)
    (h' : place pr b l c τ x' = some z') (hz : z.1 = z'.1) : x = x' := by
  have hsl : ∀ {s s' : Sl} {σ}, slX pr b l c s = some σ → slX pr b l c s' = some σ → s = s' := by
    rintro ⟨r, h⟩ ⟨r', h'⟩ σ h1 h2
    simp only [slX] at h1 h2
    split_ifs at h1 h2 with a1 a2 a3 a4 a5 a6
    · obtain ⟨⟨r1, r2⟩, ⟨r1', r2'⟩⟩ := r, r'
      simp_all
    · simp only [Option.some.injEq] at h1
      obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp h2
      rw [← h1] at he
      simp at he
    · simp only [Option.some.injEq] at h2
      obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.mp h1
      rw [← h2] at he
      simp at he
    · obtain ⟨e, h1, he⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨e', h2, he'⟩ := Option.map_eq_some_iff.mp h2
      rw [← he'] at he
      simp only [Sum.inr.injEq, Prod.mk.injEq] at he
      have h1 : er b l c r = some e' := he.1 ▸ h1
      have hr : r = r' := hs _ _ _ h1 h2
      rw [hr, he.2]
  rcases x with ⟨s, t, x⟩ | ⟨s, m, i⟩ | i <;> rcases x' with ⟨s', t', x'⟩ | ⟨s', m', i'⟩ | i' <;>
    simp only [place] at h h'
  · obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl, rfl⟩ := hz
    rw [hsl h1 h2]
  · obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    split_ifs at h'
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp at hz
  · obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Option.some.injEq] at h'
    subst h'
    simp at hz
  · split_ifs at h
    obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp at hz
  · split_ifs at h h'
    obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, h3, rfl, rfl⟩ := hz
    rw [Prod.ext (hs _ _ _ h1 h2) h3]
  · split_ifs at h
    obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Option.some.injEq] at h'
    subst h'
    simp at hz
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp at hz
  · simp only [Option.some.injEq] at h
    subst h
    split_ifs at h'
    obtain ⟨σ', h2, rfl⟩ := Option.map_eq_some_iff.mp h'
    simp at hz
  · simp only [Option.some.injEq] at h h'
    subst h h'
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at hz
    rw [hz]

/-- The homes of the locations of a rectangle. -/
theorem home_place {pr b : Bool} {l : L} {c : Cx L} {τ : Sl → Fin 3} {own : Bool → Prop} {x : XL}
    {z : FL L × Cx (FL L)} (h : place pr b l c τ x = some z) (hx : live b own x) :
    home z.1 = .inl l ∨ (∃ k, own k ∧ home z.1 = .inr (l, k)) ∨
      ∃ e, (c.1 = some e ∨ c.2 = some e) ∧ home z.1 = .inr e := by
  have key : ∀ (r : Rg) e, er b l c r = some e → (r.1 = true → own (b ^^ r.2)) →
      (∃ k, own k ∧ e = (l, k)) ∨ (c.1 = some e ∨ c.2 = some e) := by
    intro r e he hr
    unfold er at he
    split_ifs at he with h1 h2
    · exact .inl ⟨_, hr h1, by simpa using he.symm⟩
    · exact .inr (.inr he)
    · exact .inr (.inl he)
  rcases x with ⟨s, t, x⟩ | ⟨s, m, i⟩ | i <;> simp only [place] at h
  · obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold slX at h1
    split_ifs at h1 with h2 h3
    · simp only [Option.some.injEq] at h1
      subst h1
      exact .inl rfl
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h1
      rcases key _ e he hx with ⟨k, hk, rfl⟩ | h
      · exact .inr (.inl ⟨k, hk, rfl⟩)
      · exact .inr (.inr ⟨e, h, rfl⟩)
  · split_ifs at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases key _ e he hx with ⟨k, hk, rfl⟩ | h
    · exact .inr (.inl ⟨k, hk, rfl⟩)
    · exact .inr (.inr ⟨e, h, rfl⟩)
  · simp only [Option.some.injEq] at h
    subst h
    exact .inl rfl

/-! ### The malignant sets -/

variable [DecidableEq L]

/-- The set of locations of the simulation, with contexts, of a member of the family. -/
def img (pr b : Bool) (l : L) (c : Cx L) (y : (Sl → Fin 3) × Finset XL) :
    Finset (FL L × Cx (FL L)) :=
  (y.2.image (place pr b l c y.1)).eraseNone

/-- **The malignant sets of the location** `l` with the context `c`. -/
def mal (pr b : Bool) (l : L) (c : Cx L) : Finset (Finset (FL L × Cx (FL L))) :=
  ({y ∈ fam (pairsR pr b) | #(img pr b l c y) = #y.2} : Finset _).image (img pr b l c)

/-- **The enumerator of the malignant sets** of a location. -/
theorem sum_mal_le (pr b : Bool) (l : L) (c : Cx L) {q : ℝ} (hq : 0 ≤ q) :
    ∑ S ∈ mal pr b l c, q ^ #S ≤ (1 + 50 * q + (50 * q) ^ 2) ^ 8 *
      (37689 * q ^ 2 + (Nat.choose 575 3 : ℕ) * q ^ 3) + 8 * (50 * q) ^ 3 := by
  refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans ?_
  refine le_trans ?_ (sum_fam_le (card_pairsR_le pr b) hq)
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hq _

/-- **An incorrect rectangle contains a malignant set.** -/
theorem exists_mal {F : FL L → Fault} {cv : Fault → Fault} (hcv : cv 0 = 0) {pr b : Bool} {l : L}
    {c : Cx L} (hs : Sep b l c) {own : Bool → Prop} {ctx : FL L → Cx (FL L)}
    (hctx : ∀ x z, live b own x →
      place pr b l c (pickF (phi F cv pr b l c own)) x = some z → ctx z.1 = z.2)
    (hB : if pr then (∀ u, u ∉ regP b → useF (phi F cv pr b l c own) u = 0) ∧
        errP b (useF (phi F cv pr b l c own)) = true else Bad (useF (phi F cv pr b l c own))) :
    ∃ S ∈ mal pr b l c, ∀ z ∈ S, F z.1 ≠ 0 ∧ z.2 = ctx z.1 ∧
      (home z.1 = .inl l ∨ (∃ k, own k ∧ home z.1 = .inr (l, k)) ∨
        ∃ e, (c.1 = some e ∨ c.2 = some e) ∧ home z.1 = .inr e) := by
  set φ := phi F cv pr b l c own with hφ
  obtain ⟨⟨τ, T⟩, hy, hT⟩ : ∃ y ∈ fam (pairsR pr b), ∀ x ∈ y.2, φ x ≠ 0 ∧
      (y.1 = pickF φ ∨ ∃ s t a, x = .inl (s, t, a)) := by
    cases pr
    · exact exists_mem_fam (B := Bad) (fun f h1 h2 h3 => support_mem_malPairs h1 h2 h3) hB
    · exact exists_mem_fam (B := fun f => (∀ u, u ∉ regP b → f u = 0) ∧ errP b f = true)
        (fun f h1 h2 h3 => support_mem_regP h2.1 h1 h2.2 h3) hB
  have hT' : ∀ x ∈ T, live b own x ∧ ∃ z, place pr b l c τ x = some z ∧ F z.1 ≠ 0 ∧
      z.2 = ctx z.1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hT x hx
    have hl : live b own x := by
      by_contra hn
      exact h1 (by rw [hφ, phi, ite_eq_right hn])
    have hp : place pr b l c τ x = place pr b l c (pickF φ) x := by
      rcases h2 with h2 | ⟨s, t, a, rfl⟩
      · rw [← h2]
      · rfl
    obtain ⟨z₀, hz₀⟩ : ∃ z, place pr b l c 0 x = some z := by
      rw [hφ, phi, ite_eq_left hl] at h1
      cases h : place pr b l c 0 x with
      | none => rw [h] at h1; exact absurd rfl h1
      | some z => exact ⟨z, rfl⟩
    have h3 := place_fst pr b l c (pickF φ) 0 x
    rw [hz₀] at h3
    obtain ⟨z, hz, hzz⟩ := Option.map_eq_some_iff.mp h3
    refine ⟨hl, z, hp.trans hz, ?_, (hctx x z hl hz).symm⟩
    intro h0
    rw [hφ, phi, ite_eq_left hl, hz₀] at h1
    simp only [Option.elim_some, ← hzz, h0, hcv, ite_self, ne_eq, not_true_eq_false] at h1
  have hinj : #(img pr b l c (τ, T)) = #T := by
    refine (card_bij (fun x hx => (hT' x hx).2.choose) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
      fun z hz => ?_).symm
    · exact mem_eraseNone.mpr (mem_image.mpr ⟨x, hx, (hT' x hx).2.choose_spec.1⟩)
    · exact place_injective hs (hT' x hx).2.choose_spec.1 (hT' x' hx').2.choose_spec.1
        (congrArg Prod.fst he)
    · obtain ⟨x, hx, hxz⟩ := mem_image.mp (mem_eraseNone.mp hz)
      exact ⟨x, hx, Option.some.inj ((hT' x hx).2.choose_spec.1.symm.trans hxz)⟩
  refine ⟨_, mem_image_of_mem _ (mem_filter.mpr ⟨hy, hinj⟩), fun z hz => ?_⟩
  obtain ⟨x, hx, hxz⟩ := mem_image.mp (mem_eraseNone.mp hz)
  obtain ⟨hl, z', hz', h1, h2⟩ := hT' x hx
  obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hxz)
  exact ⟨h1, h2, home_place hz' hl⟩

/-! ### The faults in the regions -/

variable {β : L → Bool} {F : FL L → Fault} {ω : FL L → Bool} {cv : Fault → Fault} {pr : Bool}
  {l : L} {c : Cx L} {own : Bool → Prop} {r : FL L → Bool}

omit [DecidableEq L] in
theorem phi_att {s : Sl} (hl : s.1.1 = true → own (β l ^^ s.1.2)) (t : Fin 3) (x : AL) :
    phi F cv pr (β l) l c own (.inl (s, t, x)) =
      (slX pr (β l) l c s).elim 0 fun σ => F (att σ t x) := by
  rw [phi, ite_eq_left (show live (β l) own (.inl (s, t, x)) from hl)]
  simp only [place, isGate]
  cases slX pr (β l) l c s <;> rfl

omit [DecidableEq L] in
theorem phi_ecl {s : Sl} (hl : s.1.1 = true → own (β l ^^ s.1.2)) (hp : (pr && !s.1.1) = false)
    (m : Bool) (i : Fin 7) : phi F cv pr (β l) l c own (.inr (.inl (s, m, i))) =
      (er (β l) l c s.1).elim 0 fun e => F (ecl e s.2 m i) := by
  rw [phi, ite_eq_left (show live (β l) own (.inr (.inl (s, m, i))) from hl)]
  simp only [place, isGate, hp]
  cases er (β l) l c s.1 <;> rfl

omit [DecidableEq L] in
theorem phi_gate (i : Fin 7) :
    phi F cv pr (β l) l c own (.inr (.inr i)) = cv (F (gad l i)) := by
  rw [phi, ite_eq_left (show live (β l) own (.inr (.inr i)) from trivial)]
  rfl

/-- The records of an ancilla. -/
def SlOK (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (r : FL L → Bool) (σ : Slot L) :
    Prop :=
  ∀ t x, r (att σ t x) = (attE β F ω σ t).r x

omit [DecidableEq L] in
/-- The abstract rectangle uses the attempt which the simulation uses. -/
theorem pickF_phi {s : Sl} (hl : s.1.1 = true → own (β l ^^ s.1.2)) {σ : Slot L}
    (hs : slX pr (β l) l c s = some σ) (hσ : pol β σ = s.2) (hr : SlOK β F ω r σ) :
    pickF (phi F cv pr (β l) l c own) s = pick r σ := by
  have h : ∀ t, accF (phi F cv pr (β l) l c own) s t ↔ Exact (vrec r σ t) 0 := by
    intro t
    have h1 : vrec r σ t = vw (pol β σ) (fun x => F (att σ t x)) fun x => ω (att σ t x) :=
      funext fun i => (hr t _).trans (attE_vrec σ t i)
    have h2 : (fun x => phi F cv pr (β l) l c own (.inl (s, t, x))) = fun x => F (att σ t x) := by
      funext x
      rw [phi_att hl, hs]
      rfl
    rw [accF, h1, h2, hσ, ← exact_vw_clean]
  simp only [pickF, pick, h]

omit [DecidableEq L] in
theorem slX_eq {s : Sl} (hp : (pr && !s.1.1) = false) :
    slX pr (β l) l c s = (er (β l) l c s.1).map fun e => .inr (e, s.2) := by
  rw [slX, hp]
  rfl

omit [DecidableEq L] in
/-- The faults of the abstract rectangle in a region are those of its error correction. -/
theorem rgF_phi {g : Rg} (hl : g.1 = true → own (β l ^^ g.2)) (hp : (pr && !g.1) = false)
    (hr : ∀ e, er (β l) l c g = some e → ∀ h, SlOK β F ω r (.inr (e, h))) :
    rgF (useF (phi F cv pr (β l) l c own)) g = fO F r (er (β l) l c g) := by
  funext ⟨h, y⟩
  have hs := slX_eq (β := β) (l := l) (c := c) (pr := pr) (s := (g, h)) hp
  cases he : er (β l) l c g with
  | none =>
    rw [he] at hs
    rcases y with x | ⟨m, i⟩
    · rw [rgF, useF, up, phi_att (s := (g, h)) hl, hs]
      rfl
    · rw [rgF, useF, up, phi_ecl (s := (g, h)) hl hp, he]
      rfl
  | some e =>
    rw [he] at hs
    rcases y with x | ⟨m, i⟩
    · rw [rgF, useF, up, phi_att (s := (g, h)) hl, hs,
        pickF_phi (s := (g, h)) hl hs rfl (hr e he h)]
      rfl
    · rw [rgF, useF, up, phi_ecl (s := (g, h)) hl hp, he]
      rfl

omit [DecidableEq L] in
theorem gtF_phi (p j : Bool) : gtF (useF (phi F cv pr (β l) l c own)) p j = fun i =>
    if j then (fpic p (cv (F (gad l i)))).1.2 else (fpic p (cv (F (gad l i)))).1.1 := by
  funext i
  rw [gtF, useF, up, phi_gate]

end Place

end AGP
