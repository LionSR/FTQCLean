/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageDistance

/-!
# Converse for leakage of bounded lifetime

In the model of `LeakageThresholdDefs`, an adversary can force error at least
`(2 m pL)^⌈L/2⌉ / 2` on **every** record-only Pauli decoder, for
`1 ≤ m ≤ min ℓ T` and `0 ≤ 2 m pL ≤ 1`. Taking `pL = 1/(2m)` matches the
inverse-lifetime order of the sufficient rate in `LeakageBlocks`. This is a
worst-case statement under local stochastic noise, not an iid converse.

Pair the columns of a row. For each pair, independently choose a side and
one of the last `m` rounds. Leak the chosen data wire then, and use the leak
only to apply Z at the final idle. If the final pair is incomplete one side
does nothing. Flipping all sides preserves probability and complements the
Z string, so gives the same record and a different logical class. Mixing
with a clean experiment extends the converse to smaller rates.

The two-round variant pairs *stars* rather than edges. It gives the stronger
lower bound `(2 m pL)^⌈L/4⌉ / 2` when `m + 1 ≤ min ℓ T`.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T ℓ m N : ℕ} {pL : ℝ}

open Classical in
/-- One finite, normalized ensemble satisfying the original leakage model, with
no ordinary faults, forcing failure at least `δ` on *all* record-only Pauli
decoders at once. In particular the noise is chosen before the decoder. -/
def HardEnsemble (hL : 2 ≤ L) (T ℓ : ℕ) (pL δ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) ∧ (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω)) ∧
    IsLocalStochastic (Mechanism.mechanismLaw M w) (rate 0 pL) ∧
    ∀ D : List (Anc L → F2) → Pauli (Edge L), δ ≤ ∑ ω with RecordFailure hL (A ω) D, w ω

/-- The converse applies to any of the minimum-explanation decoders. -/
theorem HardEnsemble.for_estimate {hL : 2 ≤ L} {δ : ℝ}
    (h : HardEnsemble hL T ℓ pL δ) {X : Type*}
    (fp : X → Finset (ChargedLocation L T)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
      (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) ∧ (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω)) ∧
      IsLocalStochastic (Mechanism.mechanismLaw M w) (rate 0 pL) ∧
      δ ≤ Mechanism.failureMass hL fp A w := by
  obtain ⟨Ω, inst, A, M, w, hw, he, hn, hD⟩ := h
  exact ⟨Ω, inst, A, M, w, hw, he, hn,
    hD (fun rs => evolved (assignedRounds (Mechanism.estimate hL fp rs)) 1)⟩

namespace Converse

abbrev PairIndex (L : ℕ) := Fin ((L + 1) / 2)
abbrev Draw (L m : ℕ) := PairIndex L → Bool × Fin m

private def pair (i : Fin L) : PairIndex L := ⟨i.val / 2, by omega⟩
private def side (i : Fin L) : Bool := decide (i.val % 2 = 0)

private theorem index_eq {i i' : Fin L} (h : pair i = pair i') (hs : side i = side i') :
    i = i' := by
  have he : i.val / 2 = i'.val / 2 := congrArg Fin.val h
  simp only [side, decide_eq_decide] at hs
  omega

/-- Indices receiving leakage events. -/
def mask (x : Draw L m) : Finset (Fin L) :=
  univ.filter fun i => (x (pair i)).1 = side i

private def opposite : Equiv.Perm (Draw L m) where
  toFun x a := (!(x a).1, (x a).2)
  invFun x a := (!(x a).1, (x a).2)
  left_inv x := by funext a; simp
  right_inv x := by funext a; simp

private theorem mask_opposite (x : Draw L m) : mask (opposite x) = (mask x)ᶜ := by
  ext i
  simp [mask, opposite]
  cases side i <;> simp

/-- A list of distinct wires and a window of `m` possible start rounds.
The first round of the window is `offset`. -/
structure Layout (N L T m : ℕ) where
  pos : 1 ≤ N
  wire : Fin N ↪ Wire L
  offset : ℕ
  fits : offset + m ≤ T

/-- Start one leak at a specified wire and time within a layout. -/
def leak (e : Layout N L T m) (i : Fin N) (t : Fin m) : Mech L T :=
  .inr (e.wire i, ⟨e.offset + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) e.fits⟩)

/-- Each pair contributes at most one leak. -/
def leaks (e : Layout N L T m) (x : Draw N m) : Finset (Mech L T) :=
  (mask x).image fun i => leak e i (x (pair i)).2

private noncomputable def index (e : Layout N L T m) : Mech L T → PairIndex N :=
  letI : Nonempty (Fin N) := ⟨⟨0, e.pos⟩⟩
  fun a => match a with
    | .inr (w, _) => pair (Function.invFun e.wire w)
    | _ => pair ⟨0, e.pos⟩

private theorem index_leak (e : Layout N L T m) (i : Fin N) (t : Fin m) :
    index e (leak e i t) = pair i := by
  let : Nonempty (Fin N) := ⟨⟨0, e.pos⟩⟩
  exact congrArg pair (Function.leftInverse_invFun e.wire.injective i)

private theorem index_inj (e : Layout N L T m) (x : Draw N m) :
    Set.InjOn (index e) (leaks e x : Set (Mech L T)) := by
  intro a ha b hb he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
  rw [index_leak, index_leak] at he
  have hs := (mem_filter.mp hi).2
  rw [he] at hs
  rw [index_eq he (hs.symm.trans (mem_filter.mp hk).2)]

private theorem fixed (e : Layout N L T m) {x y : Draw N m} {a : Mech L T}
    (hx : a ∈ leaks e x) (hy : a ∈ leaks e y) :
    x (index e a) = y (index e a) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨k, hk, he⟩ := mem_image.mp hy
  have hki : k = i := e.wire.injective (Prod.mk.inj (Sum.inr.inj he)).1
  rw [index_leak]
  subst k
  have ht : e.offset + (y (pair i)).2.val = e.offset + (x (pair i)).2.val :=
    congrArg Fin.val (Prod.mk.inj (Sum.inr.inj he)).2
  exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    (Fin.ext (Nat.add_left_cancel ht.symm))

private theorem draw_card : Fintype.card (Draw L m) = (2 * m) ^ ((L + 1) / 2) := by
  simp [Draw, PairIndex]

/-- Prescribing `s` compatible mechanisms fixes `s` distinct coordinates
of the random draw, including both their sides and their times. -/
private theorem count (e : Layout N L T m) (R : Finset (Mech L T))
    {x : Draw N m} (hx : R ⊆ leaks e x) :
    (univ.filter fun y : Draw N m => R ⊆ leaks e y).card * (2 * m) ^ R.card =
      Fintype.card (Draw N m) := by
  let I := R.image (index e)
  have hc : I.card = R.card :=
    card_image_of_injOn (fun _ ha _ hb => index_inj e x (hx ha) (hx hb))
  have eq : (univ.filter fun y : Draw N m => R ⊆ leaks e y) =
      Fintype.piFinset (fun i => if i ∈ I then {x i} else univ) := by
    ext y
    rw [mem_filter, Fintype.mem_piFinset, and_iff_right (mem_univ _)]
    constructor
    · intro hy i
      split
      · next hi =>
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        exact mem_singleton.mpr (fixed e (hy ha) (hx ha))
      · exact mem_univ _
    · intro hy a ha
      have he := hy (index e a)
      rw [ite_eq_left (show index e a ∈ I from mem_image_of_mem _ ha), mem_singleton] at he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hx ha)
      rw [index_leak] at he
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp hi).2⟩,
        by rw [he]⟩
  rw [eq, Fintype.card_piFinset, draw_card, ← hc]
  have each (i : PairIndex N) :
      (if i ∈ I then {x i} else (univ : Finset (Bool × Fin m))).card =
        if i ∈ Iᶜ then 2 * m else 1 := by
    by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [each]
  rw [Fintype.prod_ite_mem, prod_const, ← pow_add, card_compl,
    Nat.sub_add_cancel (card_le_univ _)]
  simp [PairIndex]

/-- One extra sample for the clean history. -/
abbrev Sample (L m : ℕ) := Unit ⊕ Draw L m

private def mass (L m : ℕ) (pL : ℝ) : ℝ := (2 * (m : ℝ) * pL) ^ ((L + 1) / 2)

private noncomputable def weight (a : ℝ) : Sample L m → ℝ
  | .inl _ => 1 - a
  | .inr _ => a / Fintype.card (Draw L m)

private def faults (e : Layout N L T m) : Sample N m → Finset (Mech L T)
  | .inl _ => ∅
  | .inr x => leaks e x

private noncomputable def history {j : Fin L} (P : Pattern L T j) (g : Fin L → Fin N) :
    Sample N m → FaultAssignment L T
  | .inl _ => emptyAssignment L T
  | .inr x => P.history (univ.filter fun i => g i ∈ mask x)

private theorem weight_nonneg {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (ω : Sample L m) : 0 ≤ weight a ω := by
  cases ω with
  | inl _ => exact sub_nonneg.mpr ha1
  | inr _ => unfold weight; positivity

private theorem card_pos_real (hm : 1 ≤ m) (L : ℕ) :
    (0 : ℝ) < Fintype.card (Draw L m) := by
  rw [draw_card]
  positivity

private theorem sum_weight (hm : 1 ≤ m) (pL : ℝ) (L : ℕ) :
    ∑ ω : Sample L m, weight pL ω = 1 := by
  have hc := card_pos_real hm L
  rw [Fintype.sum_sum_type]
  simp only [weight, sum_const, card_univ, Fintype.card_unit, Nat.cast_one, nsmul_eq_mul]
  field_simp
  ring

private theorem subprob (hm : 1 ≤ m) (e : Layout N L T m)
    (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) (R : Finset (Mech L T)) :
    ∑ x : Draw N m with R ⊆ leaks e x, mass N m pL / Fintype.card (Draw N m) ≤
      ∏ a ∈ R, rate 0 pL a := by
  by_cases ex : ∃ x : Draw N m, R ⊆ leaks e x
  · obtain ⟨x, hx⟩ := ex
    have hr : R.card ≤ (N + 1) / 2 := by
      have h := card_le_univ (R.image (index e))
      rw [card_image_of_injOn (fun _ ha _ hb => index_inj e x (hx ha) (hx hb))] at h
      simpa [PairIndex] using h
    have he : ∏ a ∈ R, rate 0 pL a = pL ^ R.card := by
      rw [← prod_const]
      refine prod_congr rfl fun a ha => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.mp (hx ha)
      rfl
    let n := (univ.filter fun y : Draw N m => R ⊆ leaks e y).card
    have hc : (n : ℝ) * (2 * (m : ℝ)) ^ R.card = Fintype.card (Draw N m) := by
      exact_mod_cast count e R hx
    rw [he, sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (card_pos_real hm N)]
    calc
      _ ≤ (n : ℝ) * (2 * (m : ℝ) * pL) ^ R.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hs hr) (by positivity)
      _ = pL ^ R.card * Fintype.card (Draw N m) := by rw [mul_pow, ← hc]; ring
  · rw [filter_eq_empty_iff.mpr (fun x _ hx => ex ⟨x, hx⟩), sum_empty]
    exact prod_nonneg fun a _ => by cases a <;> simp [rate, hp]

variable {B : Type} [Fintype B]

/-- Placing the same experiment on disjoint sets of possible leak starts
allows the *total* mass to be multiplied by the number of placements. A
nonempty prescribed fault set can occur in at most one placement. -/
private theorem local_noise (hm : 1 ≤ m) (e : B → Layout N L T m)
    (separate : ∀ b b' i i' t t', leak (e b) i t = leak (e b') i' t' → b = b')
    (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1)
    (hB : (0 : ℝ) < Fintype.card B) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (bound : a ≤ Fintype.card B * mass N m pL) :
    IsLocalStochastic (Mechanism.mechanismLaw
        (fun ω : B × Sample N m => faults (e ω.1) ω.2)
        (fun ω => weight a ω.2 / Fintype.card B)) (rate 0 pL) where
  nonneg _ := sum_nonneg fun ω _ => div_nonneg (weight_nonneg ha ha1 _) hB.le
  sum_eq_one := by
    unfold Mechanism.mechanismLaw
    rw [sum_fiberwise, Fintype.sum_prod_type]
    simp only [← sum_div, sum_weight hm, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  sum_superset_le R := by
    unfold Mechanism.mechanismLaw
    rw [sum_fiberwise_eq_sum_filter]
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp only [mem_univ, empty_subset, filter_true, prod_empty,
        Fintype.sum_prod_type, ← sum_div, sum_weight hm, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      exact le_rfl
    have hn : ¬ R ⊆ ∅ := fun h => hR.ne_empty (subset_empty.mp h)
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [mem_filter, mem_univ, true_and, Fintype.sum_sum_type, faults, hn, ite_false,
      sum_const_zero, zero_add, weight]
    simp only [← sum_filter]
    by_cases ex : ∃ b x, R ⊆ leaks (e b) x
    · obtain ⟨b, x, hx⟩ := ex
      rw [Fintype.sum_eq_single b]
      · refine (sum_le_sum fun _ _ => ?_).trans (subprob hm (e b) hp hs R)
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right ((div_le_iff₀' hB).mpr bound) (by positivity)
      · intro b' hne
        refine sum_eq_zero fun y hy => ?_
        obtain ⟨r, hr⟩ := hR
        obtain ⟨i, -, he⟩ := mem_image.mp (hx hr)
        obtain ⟨i', -, he'⟩ := mem_image.mp ((mem_filter.mp hy).2 hr)
        exact (hne (separate _ _ _ _ _ _ (he'.trans he.symm))).elim
    · rw [sum_eq_zero]
      · exact prod_nonneg fun r _ => by cases r <;> simp [rate, hp]
      · intro b _
        exact sum_eq_zero fun y hy => (ex ⟨b, y, (mem_filter.mp hy).2⟩).elim

open Classical in
private theorem lower (hL : 2 ≤ L) (hm : 1 ≤ m) {j : Fin L}
    (P : Pattern L T j) (g : Fin L → Fin N)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (D : List (Anc L → F2) → Pauli (Edge L)) :
    a / 2 ≤
      ∑ ω : Sample N m with RecordFailure hL (history P g ω) D, weight a ω := by
  let c := a / Fintype.card (Draw N m)
  let bad (x : Draw N m) := RecordFailure hL (P.history (univ.filter fun i => g i ∈ mask x)) D
  let loss (x : Draw N m) := if bad x then c else 0
  have hc : 0 ≤ c := by unfold c; positivity
  have each (x : Draw N m) : c ≤ loss x + loss (opposite x) := by
    have hor : bad x ∨ bad (opposite x) := by
      unfold bad
      rw [mask_opposite]
      have hc : (univ.filter fun i => g i ∈ (mask x)ᶜ) =
          (univ.filter fun i => g i ∈ mask x)ᶜ := by ext i; simp
      rw [hc]
      exact P.recordFailure_or_compl hL _ D
    by_cases hx : bad x
    · simp only [loss, ite_eq_left hx]
      exact le_add_of_nonneg_right (by split <;> simp [hc])
    · simp [loss, hx, hor.resolve_left hx]
  have hsum : a ≤ (∑ x, loss x) + ∑ x, loss x := by
    have h := sum_le_sum (s := univ) fun x _ => each x
    rw [sum_add_distrib, Equiv.sum_comp opposite loss, sum_const, card_univ, nsmul_eq_mul] at h
    simpa only [c, mul_div_cancel₀ _ (card_pos_real hm N).ne'] using h
  rw [sum_filter, Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (sum_nonneg fun a _ => ?_) ?_
  · split
    · exact weight_nonneg ha ha1 _
    · exact le_rfl
  · change a / 2 ≤ ∑ x, loss x
    linarith

private theorem hard (hL : 2 ≤ L) (hm : 1 ≤ m) [Nonempty B] {row : B → Fin L}
    (P : ∀ b, Pattern L T (row b)) (e : B → Layout N L T m) (g : Fin L → Fin N)
    (cover : ∀ b i t, (P b).loc i ∈ footprint ℓ (leak (e b) (g i) t))
    (separate : ∀ b b' i i' t t', leak (e b) i t = leak (e b') i' t' → b = b')
    (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) :
    HardEnsemble hL T ℓ pL (min 1 ((Fintype.card B : ℝ) * mass N m pL) / 2) := by
  classical
  let a := min 1 ((Fintype.card B : ℝ) * mass N m pL)
  have ha : 0 ≤ a := by unfold a mass; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have hB : (0 : ℝ) < Fintype.card B := by positivity
  refine ⟨B × Sample N m, inferInstance, fun ω => history (P ω.1) g ω.2,
    fun ω => faults (e ω.1) ω.2, fun ω => weight a ω.2 / Fintype.card B,
    fun _ => div_nonneg (weight_nonneg ha ha1 _) hB.le, ?_,
    local_noise hm e separate hp hs hB ha ha1 (min_le_right _ _), ?_⟩
  · rintro ⟨b, _ | x⟩
    · simp [Mechanism.Explains, history, faults, occupiedSites, emptyAssignment]
    · unfold Mechanism.Explains
      simp only [history, faults, (P b).occupied_history]
      intro s hs'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs'
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ (mem_filter.mp hi).2, cover b i _⟩
  · intro D
    rw [sum_filter, Fintype.sum_prod_type]
    calc
      _ = ∑ _ : B, a / 2 / Fintype.card B := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hB.ne']
      _ ≤ _ := sum_le_sum fun b _ => by
        simpa only [sum_filter, sum_div, ite_div, zero_div] using
          div_le_div_of_nonneg_right (lower hL hm (P b) g ha ha1 D) hB.le

private theorem single (hL : 2 ≤ L) (hm : 1 ≤ m) {j : Fin L}
    (P : Pattern L T j) (e : Layout N L T m) (g : Fin L → Fin N)
    (cover : ∀ i t, P.loc i ∈ footprint ℓ (leak e (g i) t))
    (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) :
    HardEnsemble hL T ℓ pL ((2 * (m : ℝ) * pL) ^ ((N + 1) / 2) / 2) := by
  have h := hard hL hm (row := fun _ : Unit => j) (fun _ => P) (fun _ => e) g
    (fun _ => cover) (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _) hp hs
  have ha : mass N m pL ≤ 1 := pow_le_one₀ (by positivity) hs
  rw [Fintype.card_unit, Nat.cast_one, one_mul, min_eq_right ha] at h
  exact h

end Converse

/-- **Local-stochastic converse at finite size.** Choose any number of possible leak
starts `m` no larger than the lifetime and the experiment. There is a single
ensemble, with no ordinary faults, that forces error at least `(2 m pL)^⌈L/2⌉ / 2`
simultaneously on all record-only Pauli decoders. -/
theorem exists_hard_ensemble (hL : 2 ≤ L) (hm : 1 ≤ m) (hmT : m ≤ T) (hmℓ : m ≤ ℓ)
    (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) :
    HardEnsemble hL T ℓ pL ((2 * (m : ℝ) * pL) ^ ((L + 1) / 2) / 2) := by
  let j : Fin L := ⟨0, by omega⟩
  let e : Converse.Layout L L T m :=
    ⟨by omega, ⟨fun i => .inr (.inl (i,j)), by intro a b h; simpa using h⟩,
      T - m, by omega⟩
  refine Converse.single hL hm (idlePattern (hm.trans hmT) j) e id ?_ hp hs
  intro i t
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change T - m + t.val ≤ T - 1 ∧ T - 1 < T - m + t.val + ℓ ∧ _
  exact ⟨by omega, by omega, mem_singleton_self _⟩

/-- **Quarter-distance converse.** For at least two rounds and lifetime
at least two, choose `m ≤ min ℓ T - 1`. The law uses leaks on alternate star
ancillas and forces error at least `(2 m pL)^⌈L/4⌉ / 2` on every record-only
Pauli decoder. This realizes the half-distance failure exponent, rounded up. -/
theorem exists_hard_ensemble_twoRound (hL : 2 ≤ L) (hm : 1 ≤ m)
    (hmT : m + 1 ≤ T) (hmℓ : m + 1 ≤ ℓ) (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) :
    HardEnsemble hL T ℓ pL ((2 * (m : ℝ) * pL) ^ ((L + 3) / 4) / 2) := by
  let j : Fin L := ⟨0, by omega⟩
  have hT : 2 ≤ T := by omega
  let e : Converse.Layout ((L + 1) / 2) L T m :=
    ⟨by omega, TwoRound.star j, T - (m + 1), by omega⟩
  rw [show (L + 3) / 4 = ((L + 1) / 2 + 1) / 2 by omega]
  refine Converse.single hL hm (TwoRound.pattern hT le_rfl j) e TwoRound.group ?_ hp hs
  intro i t
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, TwoRound.acts_on hT le_rfl j i⟩
  · change T - (m + 1) + t.val ≤ ((TwoRound.pattern hT le_rfl j).loc i).val.1.val
    have := TwoRound.time hT le_rfl j i
    omega
  · change ((TwoRound.pattern hT le_rfl j).loc i).val.1.val < T - (m + 1) + t.val + ℓ
    omega

/-- A family of disjoint raw leak windows. Marking one wire in a window
allows all columns assigned to that wire to be activated together. -/
structure Windows (B : Type*) (N L T ℓ m : ℕ) where
  row : B → Fin L
  pattern : ∀ b, Pattern L T (row b)
  layout : B → Converse.Layout N L T m
  group : Fin L → Fin N
  cover : ∀ b i t, (pattern b).loc i ∈ footprint ℓ (Converse.leak (layout b) (group i) t)
  separate : ∀ b c i i' t t',
    Converse.leak (layout b) i t = Converse.leak (layout c) i' t' → b = c

/-- Alternate star wires in every row and every disjoint start window.
Each window has one extra round in which its last faults can act. -/
def starWindows (hL : 2 ≤ L) (hm : 1 ≤ m) (hmT : m + 1 ≤ T) (hmℓ : m + 1 ≤ ℓ) :
    Windows (Fin L × Fin ((T - 1) / m)) ((L + 1) / 2) L T ℓ m := by
  let B := Fin L × Fin ((T - 1) / m)
  let off (b : B) := b.2.val * m
  have fits (b : B) : off b + m + 1 ≤ T := by
    have h := (Nat.le_div_iff_mul_le hm).mp (show b.2.val + 1 ≤ (T - 1) / m from b.2.isLt)
    rw [Nat.succ_mul] at h
    unfold off
    omega
  have two (b : B) : 2 ≤ off b + m + 1 := by omega
  let P (b : B) := TwoRound.pattern (two b) (fits b) b.1
  let e (b : B) : Converse.Layout ((L + 1) / 2) L T m :=
    ⟨by omega, TwoRound.star b.1, off b, by have := fits b; omega⟩
  have cover (b : B) (i : Fin L) (t : Fin m) :
      (P b).loc i ∈ footprint ℓ (Converse.leak (e b) (TwoRound.group i) t) := by
    have h : ((P b).loc i).val.1.val = off b + m + 1 - 2 ∨
        ((P b).loc i).val.1.val = off b + m + 1 - 1 := TwoRound.time (two b) (fits b) b.1 i
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, TwoRound.acts_on (two b) (fits b) b.1 i⟩
    · change off b + t.val ≤ ((P b).loc i).val.1.val
      omega
    · change ((P b).loc i).val.1.val < off b + t.val + ℓ
      omega
  have separate (b c : B) (i i' : Fin ((L + 1) / 2)) (t t' : Fin m)
      (he : Converse.leak (e b) i t = Converse.leak (e c) i' t') : b = c := by
    obtain ⟨hw,ht⟩ := Prod.mk.inj (Sum.inr.inj he)
    have row : b.1 = c.1 := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hw))).2
    have time : b.2.val * m + t.val = c.2.val * m + t'.val := congrArg Fin.val ht
    refine Prod.ext row (Fin.ext ?_)
    apply_fun (· / m) at time
    rw [mul_comm b.2.val, mul_comm c.2.val, Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt t.isLt, Nat.div_eq_of_lt t'.isLt, add_zero, add_zero] at time
    exact time
  exact ⟨Prod.fst, P, e, TwoRound.group, cover, separate⟩

/-- **Spacetime converse.** There are `L ⌊(T-1)/m⌋` disjoint choices of row
and start window. Mixing over these choices gives a linear prefactor in the
side length and the number of windows, up to saturation at failure `1/2`.
Take `m = ℓ - 1` when `T ≥ ℓ ≥ 2`. -/
theorem exists_hard_ensemble_spacetime (hL : 2 ≤ L) (hm : 1 ≤ m)
    (hmT : m + 1 ≤ T) (hmℓ : m + 1 ≤ ℓ) (hp : 0 ≤ pL) (hs : 2 * (m : ℝ) * pL ≤ 1) :
    HardEnsemble hL T ℓ pL
      (min 1 ((L : ℝ) * ((T - 1) / m : ℕ) * (2 * (m : ℝ) * pL) ^ ((L + 3) / 4)) / 2) := by
  let B := Fin L × Fin ((T - 1) / m)
  have hwin : 1 ≤ (T - 1) / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have : Nonempty B := ⟨⟨⟨0, by omega⟩, ⟨0, hwin⟩⟩⟩
  let w := starWindows hL hm hmT hmℓ
  have h := Converse.hard hL hm (row := w.row) w.pattern w.layout w.group w.cover w.separate hp hs
  rw [show (L + 3) / 4 = ((L + 1) / 2 + 1) / 2 by omega]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Converse.mass] using h

end Toric.Extraction.Leakage
