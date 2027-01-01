/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.UnivTower
import FTQCLean.FT.Generic.CoherentNoise.Tower
import FTQCLean.FT.NearestNeighbor.Routed.SharpRates

/-!
# Lemma 15.7 for a kit with fragile gadgets: one level

Gottesman, Section 15.8.3, Lemma 15.7, with Section 13.5. A kit for a universal gate set injects
magic states: the injection gadget is an encoding circuit, which is correct when it has no fault and
is not fault tolerant (`Kit.IsFTF`, the fragile shapes). In Procedure 14.1 for such a kit, a
location of a fragile shape is bad already when one location of its gadget is faulty.

The decoder of one level (`Kit.runDec`) is the same as for a fault-tolerant kit. A faulty location
in the gadget of a fragile shape is counted as faults at all locations of that gadget; there are at
least `t + 1` of them, so the location is bad in Procedure 14.1, and a good location of a fragile
shape has no fault in its gadget.

A family of fault-path operators has two rates, `r false` at the locations of ordinary shapes and
`r true` at the locations of fragile shapes. One level maps the ordinary rate as before and adds to
the fragile rate at most `4 A` times the ordinary rate, `A` the number of locations of an extended
rectangle: the fragile rate has no constant factor, because a fragile gadget has at most one
location of a fragile shape (`Kit.FragLocal`).

## Main definitions

* `Kit.badF`: the bad locations of a fault path, with the fragile shapes.
* `Kit.fragTrunc`: the map of the two rates.

## Main statements

* `Kit.isSpanDecoder_runDec_frag`: **the decoder of one level for a kit with fragile gadgets.**
* `Kit.isLocallyBounded_badF`: **the two rates of one level.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.59)-(15.96); Definition 10.5; Procedure 14.1; Sections 13.2,
13.5, 14.7.6.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)
  (fr' : A'.Sh → Bool) (t : ℕ)

/-! ### The bad locations -/

/-- The places of the locations of the gadget of `j`, if the shape of `j` is fragile. -/
def fragSites (j : Fin (n + 2)) : Finset (Fin K.glen) :=
  univ.filter fun a => fr' (C.prog.sh j) = true ∧ a.val < K.ng (C.prog.sh j) + 2

/-- **The bad locations of a fault path of the compiled circuit, with the fragile shapes `fr'`**
(Procedure 14.1 and Section 13.5): a faulty location in the gadget of a fragile shape counts as
faults at all locations of the gadget. -/
noncomputable def badF (Φ : Finset (Fin (K.nc C + 2))) : Finset (Fin (n + 2)) :=
  C.layout.W.bad t (DagExRec.Wiring.fillFrag (Lg := fun _ => Fin K.glen) (K.fragSites C fr')
    (Φ.map (K.ce C)))

variable {K C fr' t}

/-- A location of a gadget at its place in the extended rectangles. -/
theorem ce_symm_inl (j : Fin (n + 2)) (i : Fin (K.ng (C.prog.sh j) + 2)) :
    K.ce C ((K.locE C).symm (.inl ⟨j, i⟩)) = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j
      (Fin.castLE (K.ng_le (C.prog.sh j)) i) := by
  change K.csite C (K.locE C ((K.locE C).symm (.inl ⟨j, i⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **A fault path is contained in one whose bad locations in Procedure 14.1 are its bad locations
with the fragile shapes**, and which has no fault in the gadget of a good location of a fragile
shape. -/
theorem exists_superset_badF [DecidableEq Out]
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) (Φ : Finset (Fin (K.nc C + 2))) :
    ∃ Φ', Φ ⊆ Φ' ∧ Bd K C t Φ' = K.badF C fr' t Φ ∧
      ∀ j, fr' (C.prog.sh j) = true → j ∉ Bd K C t Φ' → #(gF K C Φ' j) = 0 := by
  classical
  set Y := DagExRec.Wiring.fillFrag (Lg := fun _ => Fin K.glen) (K.fragSites C fr')
    (Φ.map (K.ce C)) with hY
  have hr : ∀ s ∈ Y, ∃ x, K.ce C x = s := by
    intro s hs
    simp only [hY, DagExRec.Wiring.fillFrag, mem_union, mem_filter, mem_univ, true_and] at hs
    rcases hs with hs | ⟨j, -, a, ha, rfl⟩
    · obtain ⟨x, -, rfl⟩ := mem_map.1 hs
      exact ⟨x, rfl⟩
    · exact ⟨_, ce_symm_inl j ⟨a.val, (mem_filter.1 ha).2.2⟩⟩
  have hmap : (Y.preimage (K.ce C) (K.ce C).injective.injOn).map (K.ce C) = Y := by
    ext s
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_preimage.1 hx
    · intro hs
      obtain ⟨x, rfl⟩ := hr s hs
      exact ⟨x, mem_preimage.2 hs, rfl⟩
  have hBd : Bd K C t (Y.preimage (K.ce C) (K.ce C).injective.injOn) = K.badF C fr' t Φ := by
    change C.layout.W.bad t ((Y.preimage (K.ce C) (K.ce C).injective.injOn).map (K.ce C)) = _
    rw [hmap]
    rfl
  refine ⟨Y.preimage (K.ce C) (K.ce C).injective.injOn,
    fun x hx => mem_preimage.2 (mem_union_left _ (mem_map_of_mem _ hx)), hBd, fun j hj hjb => ?_⟩
  rw [hBd] at hjb
  by_contra hne
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
  have hi' : K.ce C ((K.locE C).symm (.inl ⟨j, i⟩)) ∈ Y := mem_preimage.1 (mem_filter.1 hi).2
  rw [ce_symm_inl] at hi'
  have hfs : ∀ a : Fin (K.ng (C.prog.sh j) + 2), Fin.castLE (K.ng_le (C.prog.sh j)) a ∈
      K.fragSites C fr' j := fun a => mem_filter.2 ⟨mem_univ _, hj, a.isLt⟩
  have hhit : ∃ b ∈ K.fragSites C fr' j, (DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j b :
      Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen)) ∈ Φ.map (K.ce C) :=
    (DagExRec.Wiring.gad_mem_fillFrag.1 hi').elim (fun h => ⟨_, hfs i, h⟩) fun h => h.2
  refine hjb (C.layout.W.mem_bad_iff.2 ?_)
  refine (hsz _ hj).trans ?_
  rw [← Fintype.card_fin (K.ng (C.prog.sh j) + 2), ← card_univ]
  refine card_le_card_of_injOn (fun a => DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j
    (Fin.castLE (K.ng_le (C.prog.sh j)) a)) (fun a _ => mem_filter.2
      ⟨DagExRec.Wiring.gad_mem_fillFrag.2 (Or.inr ⟨hfs a, hhit⟩),
        (C.layout.W.inExRec_gad _ _ _ _).2 rfl⟩) fun a _ a' _ h => ?_
  exact Fin.castLE_injective _ (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective h)).2)

/-- **Lemma 15.7 for one level of a kit with fragile gadgets** (Gottesman, Section 15.8.3 with
Section 13.5): for a kit that is fault tolerant with the fragile shapes `fr'` for a code correcting
`t` errors, the gadgets of the fragile shapes having at least `t + 1` locations, the decoder
`runDec` is an isometry that respects the readouts and maps the fault runs of the compiled circuit
on a fault path to fault runs of `C` on its bad locations `Kit.badF`. -/
theorem isSpanDecoder_runDec_frag [Inhabited Lb] (hK : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) :
    IsSpanDecoder (K.compile C).runSpan C.runSpan (K.badF C fr' t) (K.compile C).readR C.readR
      ((K.compile C).Rec × (B → Rb)) (K.runDec C) where
  isRec := isRecDecoder_runDec
  mem Φ ξ hξ := by
    classical
    obtain ⟨Φ', h1, h2, h3⟩ := exists_superset_badF (C := C) hsz Φ
    rw [← h2]
    refine runDec_mem_slices hK.ec (fun j p hj => ?_)
      fun o => (K.compile C).runV_mono h1 _ (hξ o)
    cases hf : fr' (C.prog.sh j)
    · exact Or.inl (hK.gad _ hf p)
    · exact Or.inr ⟨h3 j hf hj, hK.gad0 _ hf p⟩

/-! ### The rates -/

/-- **The map of the two rates of one level** (Gottesman, Section 14.7.6 and eqs. (15.64)-(15.66)):
the ordinary rate `q` is mapped to `C(A, t + 1) (4 q) ^ (t + 1) (1 + 4 q) ^ A`, the fragile rate `x`
to `x + 4 A q`, for extended rectangles of at most `A` locations. -/
noncomputable def fragTrunc (A t : ℕ) (r : Bool → ℝ) : Bool → ℝ
  | false => truncRate A t (r false)
  | true => r true + 4 * A * r false

theorem fragTrunc_nonneg (A t : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ fragTrunc A t r
  | false => truncRate_nonneg _ _ (hr false)
  | true => add_nonneg (hr true) (mul_nonneg (by positivity) (hr false))

section Rates

variable (K C) in
/-- The rate of a location of the compiled circuit at its place in the extended rectangles. -/
noncomputable def siteRate (ρ : Fin (K.nc C + 2) → ℝ) :
    Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen) → ℝ :=
  Function.extend (K.ce C) ρ 0

theorem siteRate_ce (ρ : Fin (K.nc C + 2) → ℝ) (x : Fin (K.nc C + 2)) :
    K.siteRate C ρ (K.ce C x) = ρ x :=
  (K.ce C).injective.extend_apply _ _ x

theorem siteRate_nonneg {ρ : Fin (K.nc C + 2) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (s) :
    0 ≤ K.siteRate C ρ s := by
  by_cases h : ∃ x, K.ce C x = s
  · obtain ⟨x, rfl⟩ := h
    rw [siteRate_ce]
    exact hρ _
  · rw [siteRate, Function.extend_apply' _ _ _ h]
    exact le_rfl

/-- **The only location of a fragile shape of an extended rectangle**: the rates at the places of
the extended rectangle of `j` are at most `r false`, except at one place, of rate at most `r true`,
if the shape of `j` is fragile. -/
theorem siteRate_le {fr : A.Sh → Bool} (hF : K.FragLocal fr' fr) {r : Bool → ℝ} (hr : 0 ≤ r)
    (j : Fin (n + 2)) :
    (∀ s ∈ C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false,
      K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))) s ≤ r false) ∨
    fr' (C.prog.sh j) = true ∧
      ∃ y ∈ C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false,
        K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))) y = r true ∧
        ∀ s ∈ C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false,
          s ≠ y → K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))) s ≤ r false := by
  classical
  set E := C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false
    with hE
  have key : ∀ x, fr ((K.compile C).prog.sh x) = true → K.ce C x ∈ E →
      ∃ i, K.locE C x = .inl ⟨j, i⟩ ∧ fr (K.gsh (C.prog.sh j) i) = true := by
    intro x hx hxE
    change fr (K.csh C (K.locE C x)) = true at hx
    have hce : K.ce C x = K.csite C (K.locE C x) := rfl
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩
    · rw [hl] at hx
      rw [hce, hl] at hxE
      obtain rfl : j' = j :=
        (C.layout.W.inExRec_gad _ _ _ _).1 (C.layout.W.mem_exRec.1 hxE)
      exact ⟨i, rfl, hx⟩
    · rw [hl] at hx
      exact absurd (hF.ec i) (by rw [show fr (K.ec.sh i) = true from hx]; simp)
  by_cases h : ∃ x, fr ((K.compile C).prog.sh x) = true ∧ K.ce C x ∈ E
  · obtain ⟨x, hx, hxE⟩ := h
    obtain ⟨i, hi, hfi⟩ := key x hx hxE
    refine Or.inr ⟨?_, K.ce C x, hxE, by rw [siteRate_ce, hx], fun s hs hsx => ?_⟩
    · cases hf : fr' (C.prog.sh j)
      · rw [hF.gad _ hf i] at hfi
        exact hfi
      · rfl
    · by_cases hsr : ∃ z, K.ce C z = s
      · obtain ⟨z, rfl⟩ := hsr
        rw [siteRate_ce]
        cases hz : fr ((K.compile C).prog.sh z)
        · exact le_rfl
        · obtain ⟨i', hi', hfi'⟩ := key z hz hs
          obtain rfl := card_le_one.1 (hF.one (C.prog.sh j)) i (mem_filter.2 ⟨mem_univ _, hfi⟩) i'
            (mem_filter.2 ⟨mem_univ _, hfi'⟩)
          exact absurd (congrArg (K.ce C) ((K.locE C).injective (hi'.trans hi.symm))) hsx
      · rw [siteRate, Function.extend_apply' _ _ _ hsr]
        exact hr false
  · refine Or.inl fun s hs => ?_
    by_cases hsr : ∃ z, K.ce C z = s
    · obtain ⟨z, rfl⟩ := hsr
      rw [siteRate_ce]
      cases hz : fr ((K.compile C).prog.sh z)
      · exact le_rfl
      · exact absurd ⟨z, hz, hs⟩ h
    · rw [siteRate, Function.extend_apply' _ _ _ hsr]
      exact hr false

/-- The sets of at least `m` elements of `E`, weighted by the product of rates at most `q`. -/
theorem sum_prod_card_ge_le {α : Type*} {E : Finset α} {a : α → ℝ} {q : ℝ} (m : ℕ)
    (ha : ∀ x, 0 ≤ a x) (hq : 0 ≤ q) (h : ∀ x ∈ E, a x ≤ q) :
    ∑ Y ∈ E.powerset with m ≤ #Y, ∏ x ∈ Y, a x ≤ (#E).choose m * q ^ m * (1 + q) ^ #E := by
  refine (sum_le_sum fun Y hY => ?_).trans (CoherentTower.sum_powerset_card_ge_le E m hq)
  rw [← prod_const]
  exact prod_le_prod₀ (fun x _ => ha x) fun x hx => h x (mem_powerset.1 (mem_filter.1 hY).1 hx)

/-- **The arithmetic of the two rates**: `m` locations of rate at most `q` and one of rate at
most `x`, for `m ≤ A`, `32 A q ≤ 1` and `8 x ≤ 1`. -/
theorem fragile_pair_le {m A : ℕ} (hm : m ≤ A) {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hAq : 32 * A * q ≤ 1) (hx8 : 8 * x ≤ 1) :
    (1 + 4 * q) ^ A ≤ 5 / 4 ∧ (m.choose 2 : ℝ) * (4 * q) ^ 2 * (1 + 4 * q) ^ m +
      4 * x * (m * (4 * q) * (1 + 4 * q) ^ m) ≤ 3 * A * q := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hAq0 : 0 ≤ A * q := by positivity
  have h1 : (1 + 4 * q) ^ A ≤ 5 / 4 := by
    have h := QHam.one_add_pow_sub_one_le A (q := 4 * q) (by positivity) (by linarith)
    linarith
  have h2 : (1 + 4 * q) ^ m ≤ 5 / 4 :=
    (pow_le_pow_right₀ (by linarith) hm).trans h1
  have hm' : (m : ℝ) ≤ A := Nat.cast_le.2 hm
  have h3 : (m.choose 2 : ℝ) ≤ A ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  refine ⟨h1, ?_⟩
  calc _ ≤ (A : ℝ) ^ 2 / 2 * (4 * q) ^ 2 * (5 / 4) + 4 * x * (A * (4 * q) * (5 / 4)) := by gcongr
    _ = 10 * (A * q) * (A * q) + 20 * x * (A * q) := by ring
    _ ≤ 3 * A * q := by nlinarith

/-- **The two rates of one level**: the faults of an extended rectangle weigh at most `2`, and the
rate of a location is at most `Kit.fragTrunc`. -/
theorem frag_rates_le {fr : A.Sh → Bool} (hF : K.FragLocal fr' fr) {r : Bool → ℝ} (hr : 0 ≤ r)
    (hq : 32 * K.recSize t * r false ≤ 1) (hx : 8 * r true ≤ 1) (j : Fin (n + 2)) :
    ∏ s ∈ C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j fun _ => false,
        (1 + 4 * K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))) s) ≤ 2 ∧
      C.layout.W.fragRateC (K.fragSites C fr')
        (K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))))
        (fun j => if fr' (C.prog.sh j) = true then 2 else t + 1) j ≤
          fragTrunc (K.recSize t) t r (fr' (C.prog.sh j)) := by
  classical
  have hq0 : 0 ≤ r false := hr false
  have hx0 : 0 ≤ r true := hr true
  have hs0 := siteRate_nonneg (K := K) (C := C) (ρ := fun x => r (fr ((K.compile C).prog.sh x)))
    fun x => hr _
  have hsr := siteRate_le (C := C) hF hr j
  revert hs0 hsr
  generalize K.siteRate C (fun x => r (fr ((K.compile C).prog.sh x))) = ρ
  intro hs0 hsr
  unfold DagExRec.Wiring.fragRateC
  have hcard : #(C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j
      fun _ => false) ≤ K.recSize t := by
    have hA := C.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2)) (Lg := Fin K.glen)
      (m := K.amax) (fun j => by
        change #(univ.map (C.prog.pos j)) ≤ _
        rw [card_map, card_univ, Fintype.card_fin]
        exact K.ar_le _) j fun _ => false
    rw [Fintype.card_fin, Fintype.card_fin] at hA
    exact hA.trans (le_max_left _ _)
  have hfs : ∀ b ∈ K.fragSites C fr' j, (DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j b :
      Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen)) ∈ C.layout.W.exRec j
        fun _ => false := fun b _ => C.layout.W.mem_exRec.2 ((C.layout.W.inExRec_gad _ _ _ _).2 rfl)
  have hfc : ∀ S ⊆ K.fragSites C fr' j, (∀ b ∈ S, ρ (DagExRec.Site.gad
      (Lg := fun _ => Fin K.glen) j b) ≤ r false) →
      ∑ b ∈ S, ρ (DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j b) ≤
        K.recSize t * r false := fun S _ h => by
    refine (sum_le_card_nsmul _ _ _ h).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hq0
    refine (card_le_univ S).trans ?_
    rw [Fintype.card_fin]
    exact (Nat.le_add_left _ _).trans (le_max_left _ (t + 1))
  revert hsr hcard hfs
  generalize C.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j
    (fun _ => false) = E
  intro hsr hcard hfs
  have h40 : ∀ s, 0 ≤ 4 * ρ s := fun s => mul_nonneg (by norm_num) (hs0 s)
  have h14 : 1 ≤ 1 + 4 * r false := by linarith
  rcases hsr with hle | ⟨hf, y, hyE, hy, hle⟩
  · have hle4 : ∀ s ∈ E, 4 * ρ s ≤ 4 * r false := fun s hs => by linarith [hle s hs]
    obtain ⟨h1, h2⟩ := fragile_pair_le hcard hq0 hx0 hq hx
    constructor
    · calc _ ≤ ∏ _s ∈ E, (1 + 4 * r false) := prod_le_prod₀ (fun s _ => by linarith [h40 s])
            fun s hs => by linarith [hle s hs]
        _ ≤ (1 + 4 * r false) ^ K.recSize t := by
          rw [prod_const]
          exact pow_le_pow_right₀ h14 hcard
        _ ≤ 2 := by linarith
    · cases hf : fr' (C.prog.sh j)
      · have h0 : K.fragSites C fr' j = ∅ := by
          simp [fragSites, hf]
        simp only [hf, h0, sum_empty, zero_add, Bool.false_eq_true, ite_false, fragTrunc]
        refine (sum_prod_card_ge_le _ h40 (by positivity) hle4).trans ?_
        unfold truncRate
        gcongr
      · simp only [hf, ite_true, fragTrunc]
        have h3 := sum_prod_card_ge_le 2 h40 (by positivity) hle4
        have h4 := hfc _ subset_rfl fun b hb => hle _ (hfs b hb)
        have h5 : 0 ≤ 4 * r true * (#E * (4 * r false) * (1 + 4 * r false) ^ #E) := by positivity
        linarith
  · have hsub : #(E.erase y) ≤ K.recSize t := (card_le_card (erase_subset _ _)).trans hcard
    have hle4 : ∀ s ∈ E.erase y, 4 * ρ s ≤ 4 * r false := fun s hs => by
      linarith [hle s (mem_of_mem_erase hs) (ne_of_mem_erase hs)]
    obtain ⟨h1, h2⟩ := fragile_pair_le hsub hq0 hx0 hq hx
    constructor
    · rw [← mul_prod_erase _ _ hyE, hy]
      have h3 : ∏ s ∈ E.erase y, (1 + 4 * ρ s) ≤ 5 / 4 := by
        calc _ ≤ ∏ _s ∈ E.erase y, (1 + 4 * r false) :=
              prod_le_prod₀ (fun s _ => by linarith [h40 s]) fun s hs => by linarith [hle4 s hs]
          _ ≤ (1 + 4 * r false) ^ K.recSize t := by
            rw [prod_const]
            exact pow_le_pow_right₀ h14 hsub
          _ ≤ _ := h1
      calc _ ≤ (3 / 2 : ℝ) * (5 / 4) := mul_le_mul (by linarith) h3
            (prod_nonneg fun s _ => by linarith [h40 s]) (by norm_num)
        _ ≤ 2 := by norm_num
    · simp only [hf, ite_true, fragTrunc]
      have h3 := sum_two_insert_le (notMem_erase y E) h40 (q := 4 * r false)
        (w := 4 * r true) (by positivity) hle4 (by rw [hy])
      rw [insert_erase hyE] at h3
      have h4 : ∑ b ∈ K.fragSites C fr' j, ρ (DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j b) ≤
          r true + K.recSize t * r false := by
        rw [← sum_filter_add_sum_filter_not _ fun b =>
          (DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j b :
            Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen)) = y]
        refine add_le_add ?_ (hfc _ (filter_subset _ _) fun b hb =>
          hle _ (hfs b (mem_filter.1 hb).1) (mem_filter.1 hb).2)
        refine (sum_le_card_nsmul _ _ (r true) fun b hb => ?_).trans ?_
        · rw [(mem_filter.1 hb).2, hy]
        · refine (nsmul_le_nsmul_left hx0 (m := 1) (card_le_one.2 fun b hb b' hb' => ?_)).trans
            (one_nsmul _).le
          exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective
            ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm))).2
      linarith

/-- **The bounds of Lemma 15.7 for one level of a kit with fragile gadgets** (Gottesman,
eqs. (15.64)-(15.66) with Sections 13.5 and 14.7.6): for a family of operators that is locally
bounded with the rates `r false` at the locations of ordinary shapes and `r true` at the locations
of fragile shapes, `32 A (r false) ≤ 1` and `8 (r true) ≤ 1`, the sums over the fault paths with the
same bad locations are locally bounded with the rates `Kit.fragTrunc`. -/
theorem isLocallyBounded_badF {fr : A.Sh → Bool} (hF : K.FragLocal fr' fr) (ht : 1 ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Wt : Finset (Fin (K.nc C + 2)) → E}
    {r : Bool → ℝ} (hr : 0 ≤ r) (hq : 32 * K.recSize t * r false ≤ 1) (hx : 8 * r true ≤ 1)
    (hW : IsLocallyBounded Wt fun x => r (fr ((K.compile C).prog.sh x))) :
    IsLocallyBounded (fun Ω => ∑ Φ with K.badF C fr' t Φ = Ω, Wt Φ)
      fun j => fragTrunc (K.recSize t) t r (fr' (C.prog.sh j)) := by
  classical
  have hs0 := siteRate_nonneg (K := K) (C := C) (ρ := fun x => r (fr ((K.compile C).prog.sh x)))
    fun x => hr _
  refine AmplitudeRep.isLocallyBounded_fibre (K.badF C fr' t) (fun T => ?_) hW
  have h1 := (DagExRec.Wiring.hasRepW_subset_badFragC (W := C.layout.W)
    (frag := K.fragSites C fr') (t := t) (fun j => if fr' (C.prog.sh j) = true then 2 else t + 1)
    (fun j => by split_ifs <;> omega) (fun j ⟨b, hb⟩ => by
      rw [ite_eq_left (mem_filter.1 hb).2.1]) hs0
    (fun j => (frag_rates_le hF hr hq hx j).1) T).map (K.ce C) hs0
  simp only [siteRate_ce] at h1
  exact h1.mono subset_rfl (prod_le_prod₀
    (fun j _ => DagExRec.Wiring.fragRateC_nonneg _ hs0 j)
    fun j _ => (frag_rates_le hF hr hq hx j).2)

end Rates

end Kit

end HilbertMB
