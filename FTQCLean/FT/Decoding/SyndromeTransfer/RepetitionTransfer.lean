/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.Runtime
import FTQCLean.Stabilizer.CodeFamilies.PhaseRepeat

/-!
# Exact rate conversion for syndromes on repetition blocks

One direction of repetition forces a phase error to occupy an entire column.
In the other direction a simulator is free to select a single column.
We compare the existence of local stochastic models of the same readout at
the outer and physical levels. The statement is about all such models,
without restricting how they select a representative of a syndrome.
-/

open Finset Matrix ClusterChannels SmallSetFlip CSSCode.PhaseRepeat

namespace SyndromeTransfer

namespace Copies

variable {U V Ω κ : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Ω] {w : ℕ} {q : ℝ} {ρ : Ω → ℝ} {H : Ω → Finset U} {S : Ω → Finset V}

omit [Fintype U] [Fintype V] in
/-- Project onto sites, paying the number of copies of each site. No
independence among physical faults is assumed. -/
theorem project (e : U ≃ V × Fin w) (hn : ∀ i, 0 ≤ ρ i)
    (h : IsLocalStochasticSet ρ H q)
    (hs : ∀ i, S i ⊆ (H i).image (fun u => (e u).1)) :
    IsLocalStochasticSet ρ S (w * q) := by
  classical
  intro R
  let X := fun g : R → Fin w => univ.image fun i : R => e.symm (i.val, g i)
  let E := fun g => univ.filter fun i => X g ⊆ H i
  have hb : (univ.filter fun i => R ⊆ S i) ⊆ univ.biUnion E := by
    intro i hi
    have ha := Subset.trans (mem_filter.mp hi).2 (hs i)
    have ht (v : R) : ∃ j, e.symm (v.val, j) ∈ H i := by
      obtain ⟨u, hu, hv⟩ := mem_image.mp (ha v.property)
      exact ⟨(e u).2, by rw [← hv, Prod.mk.eta, e.symm_apply_apply]; exact hu⟩
    choose g hg using ht
    exact mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      image_subset_iff.mpr fun v _ => hg v⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => hn _)).trans
    ((sum_biUnion_le_sum_of_nonneg _ E ρ hn).trans ?_)
  calc
    _ ≤ ∑ _ : R → Fin w, q ^ #R := by
      refine sum_le_sum fun g _ => (h (X g)).trans_eq ?_
      have hin : Function.Injective (fun i : R => e.symm (i.val, g i)) :=
        fun _ _ h => Subtype.ext (congrArg Prod.fst (e.symm.injective h))
      simp only [X, card_image_of_injective _ hin, card_univ, Fintype.card_coe]
    _ = _ := by simp [mul_pow]

/-- Copy assignments compatible with every site in `R`. -/
def choices (e : U ≃ V × Fin w) (R : Finset U) :=
  univ.filter fun f : V → Fin w => ∀ u ∈ R, f (e u).1 = (e u).2

theorem choices_card (e : U ≃ V × Fin w) {R : Finset U} (hR : (choices e R).Nonempty) :
    #(R.image fun u => (e u).1) = #R ∧ #(choices e R) * w ^ #R = w ^ Fintype.card V := by
  obtain ⟨f, hf⟩ := hR
  have hs := (mem_filter.mp hf).2
  have hin : Set.InjOn (fun u => (e u).1) (R : Set U) := fun a ha b hb h =>
    e.injective (Prod.ext h ((hs _ ha).symm.trans ((congrArg f h).trans (hs _ hb))))
  let A := R.image fun u => (e u).1
  have hc := card_image_of_injOn hin
  have he : choices e R = Fintype.piFinset
      (fun i => if i ∈ A then {f i} else (univ : Finset (Fin w))) := by
    ext g
    rw [choices, mem_filter, and_iff_right (mem_univ _), Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi, mem_singleton]
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
        exact (h u hu).trans (hs u hu).symm
      · rw [ite_eq_right hi]; exact mem_univ _
    · intro h u hu
      have hg := h (e u).1
      rw [ite_eq_left (show (e u).1 ∈ A from mem_image_of_mem _ hu), mem_singleton] at hg
      exact hg.trans (hs u hu)
  refine ⟨hc, ?_⟩
  rw [he, Fintype.card_piFinset]
  have hcard (i) : #(if i ∈ A then {f i} else (univ : Finset (Fin w))) =
      if i ∈ A then 1 else w := by split <;> simp
  simp_rw [hcard]
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, ← pow_add, ← hc, Nat.sub_add_cancel]
  exact card_le_univ A

variable [Fintype κ] {M : κ → Pauli U} {μ : (κ → F2) → ℝ}

omit [Fintype V] in
/-- For a prescribed random set of outer sites, choose one independent
uniform copy per site. The same construction works when some of the
chosen sites ultimately carry the identity. -/
theorem models [Finite V] [NeZero w] (e : U ≃ V × Fin w) (hn : ∀ i, 0 ≤ ρ i) (ht : ∑ i, ρ i = 1)
    (hq : 0 ≤ q) (h : IsLocalStochasticSet ρ S (w * q)) (σ : Ω → κ → F2)
    (hμ : ∀ s, μ s = ∑ i with σ i = s, ρ i)
    (F : Ω → (V → Fin w) → Symp U F2) (hf : ∀ i f, syn M (F i f) = σ i)
    (hs : ∀ i f u, u ∈ Symp.support (F i f) → (e u).1 ∈ S i ∧ f (e u).1 = (e u).2) :
    Models M μ q := by
  let _ := Fintype.ofFinite V
  let N := (w : ℝ) ^ Fintype.card V
  let p := fun a : Ω × (V → Fin w) => ρ a.1 / N
  have hw : 0 < N := pow_pos (by exact_mod_cast NeZero.pos w) _
  have hm (i : Ω) : ∑ f : V → Fin w, p (i, f) = ρ i := by
    dsimp only [p, N]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_div_cancel₀ _ hw.ne'
  have hp (a) : 0 ≤ p a := div_nonneg (hn _) hw.le
  refine Models.of_sample (F := fun a => F a.1 a.2) (ρ := p) hp ?_ ?_ ?_
  · rw [Fintype.sum_prod_type, sum_congr rfl (fun i _ => hm i), ht]
  · intro R
    let T := R.image fun u => (e u).1
    let D := univ.filter fun a : Ω × (V → Fin w) => T ⊆ S a.1 ∧ a.2 ∈ choices e R
    have hsub : (univ.filter fun a : Ω × (V → Fin w) => R ⊆ Symp.support (F a.1 a.2)) ⊆ D := by
      intro a ha
      have ht (u) (hu : u ∈ R) := hs a.1 a.2 u ((mem_filter.mp ha).2 hu)
      exact mem_filter.mpr ⟨mem_univ _, image_subset_iff.mpr fun u hu => (ht u hu).1,
        mem_filter.mpr ⟨mem_univ _, fun u hu => (ht u hu).2⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hp _)).trans ?_
    have he : ∑ a ∈ D, p a = #(choices e R) / N * ∑ i with T ⊆ S i, ρ i := by
      unfold D
      rw [sum_filter, Fintype.sum_prod_type, sum_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : T ⊆ S i
      · simp only [hi, true_and, ite_true, ← sum_filter, filter_mem_eq_inter, univ_inter]
        dsimp only [p]
        rw [sum_const, nsmul_eq_mul]
        ring
      · simp [hi]
    rw [he]
    by_cases hR : (choices e R).Nonempty
    · obtain ⟨hc, he'⟩ := choices_card e hR
      refine (mul_le_mul_of_nonneg_left (h T) (by positivity)).trans_eq ?_
      unfold T
      rw [hc, mul_pow]
      have ha : (↑(#(choices e R)) : ℝ) * (w : ℝ) ^ #R = N := by unfold N; exact_mod_cast he'
      rw [← mul_assoc, div_mul_eq_mul_div, ha, div_self hw.ne', one_mul]
    · rw [not_nonempty_iff_eq_empty.mp hR, card_empty, Nat.cast_zero, zero_div, zero_mul]
      exact pow_nonneg hq _
  · intro s
    rw [hμ, sum_filter, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : σ i = s <;> simp [hf, hi, hm]

end Copies

namespace Columns

variable {V X Z I : Type} {r w : ℕ}
  {A : Matrix X V F2} {B : Matrix Z V F2} {R : Matrix I (Fin r) F2} {q : ℝ}

/-- Inner and phase checks are silent. Only the original `X` checks can fire. -/
def pad (s : X → F2) : (X ⊕ I × V) ⊕ Z → F2 := Sum.elim (Sum.elim s 0) 0

def outer (s : (X ⊕ I × V) ⊕ Z → F2) (i : X) := s (.inl (.inl i))

theorem outer_pad (s : X → F2) : outer (V := V) (I := I) (Z := Z) (pad s) = s := rfl

theorem pad_injective :
    Function.Injective (pad (V := V) (X := X) (I := I) (Z := Z)) :=
  fun _ _ h => congrArg outer h

variable [Fintype V] [DecidableEq V]

/-- Phase syndrome on the outer code alone. -/
def xChecks (A : Matrix X V F2) (i : X) : Pauli V := GenPauli.ofX (A.row i)

omit [DecidableEq V] in
theorem syn_x (A : Matrix X V F2) (e : Symp V F2) :
    syn (xChecks A) e = A *ᵥ e.z := by
  funext i
  simp only [syn, xChecks, GenPauli.toSymp_ofX, Symp.form_apply, Symp.z_mk,
    Symp.x_mk, zero_dotProduct, zero_sub, F2.neg_eq]
  rfl

omit [DecidableEq V] in
theorem syn_css (A : Matrix X V F2) (B : Matrix Z V F2) (e : Symp V F2) :
    syn (CSSCode.checkGenerators A B) e = Sum.elim (A *ᵥ e.z) (B *ᵥ e.x) := by
  have he : syn (CSSCode.checkGenerators A B) e =
      Pauli.syndrome (CSSCode.checkGenerators A B) (GenPauli.ofSymp e) := by
    funext i
    rw [Pauli.syndrome_apply, GenPauli.toSymp_ofSymp]
    rfl
  rw [he, CSSCode.syndrome_checkGenerators]
  rfl

variable [Fintype X] {ν : (X → F2) → ℝ}

/-- Horizontal repetition divides the optimal simulation rate by `w`.
The forward implication projects any witness. The converse samples one
copy independently at each site of an arbitrary correlated witness. -/
theorem width_iff [NeZero w] (hq : 0 ≤ q) :
    Models (xChecks (phase w A)) ν q ↔ Models (xChecks A) ν (w * q) := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    let F := fun e : Symp (Fin w × V) F2 => Symp.mk 0 (parity e.z)
    refine Models.of_sample (F := F) hρ.nonneg hρ.total
      (Copies.project (Equiv.prodComm _ _) hρ.nonneg hρ.stochastic ?_) ?_
    · intro e v hv
      have hn : parity e.z v ≠ 0 := by simpa [F] using hv
      obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact mem_image.mpr ⟨(j, v), Symp.mem_support.mpr (.inr hj), rfl⟩
    · intro s
      simp only [F, syn_x, phase_mul, Symp.z_mk]
  · rintro ⟨ρ, hρ, rfl⟩
    let F := fun (e : Symp V F2) (f : V → Fin w) =>
      Symp.mk (0 : Fin w × V → F2) (fun u => if f u.2 = u.1 then e.z u.2 else 0)
    refine Copies.models (Equiv.prodComm _ _) hρ.nonneg hρ.total hq hρ.stochastic
      (syn (xChecks A)) (fun _ => rfl) F ?_ ?_
    · intro e f
      rw [syn_x, phase_mul, syn_x]
      congr 1
      funext v
      simp [parity, F]
    · intro e f u hu
      by_cases h : f u.2 = u.1
      · refine ⟨Symp.mem_support.mpr (Or.inr ?_), h⟩
        simpa [F, h] using hu
      · simp [F, h] at hu

variable [NeZero r] [Fintype I] [Fintype Z]
  {μ : ((X ⊕ I × V) ⊕ Z → F2) → ℝ}

/-- The physical check matrix of the vertical lift. -/
def vertical (R : Matrix I (Fin r) F2) (A : Matrix X V F2) (B : Matrix Z V F2) :=
  CSSCode.checkGenerators (bit R A) (phase r B)

/-- Repeat every phase component along a whole column. -/
def fill (r : ℕ) (e : Symp V F2) : Symp (Fin r × V) F2 :=
  Symp.mk 0 (spread r e.z)

omit [Fintype I] [Fintype X] [Fintype Z] in
theorem syn_fill (hR : Repetition R) (A : Matrix X V F2) (B : Matrix Z V F2) (e : Symp V F2) :
    syn (vertical R A B) (fill r e) = pad (syn (xChecks A) e) := by
  rw [vertical, syn_css, syn_x, fill, Symp.z_mk, Symp.x_mk, hR.bit_spread, mulVec_zero]
  rfl

/-- Keep the phase label of the first physical qubit in each column. -/
def first (e : Symp (Fin r × V) F2) : Symp V F2 := Symp.mk 0 fun v => e.z (0, v)

omit [Fintype I] [Fintype X] [Fintype Z] in
theorem first_syn (R : Matrix I (Fin r) F2) (A : Matrix X V F2) (B : Matrix Z V F2)
    (e : Symp (Fin r × V) F2) :
    syn (xChecks A) (first e) = outer (syn (vertical R A B) e) := by
  rw [syn_x, vertical, syn_css]
  exact funext fun i => (bit_outer R A e.z i).symm

omit [Fintype I] [Fintype X] [Fintype Z] in
theorem first_subset (hR : Repetition R) (e : Symp (Fin r × V) F2)
    (hs : pad (outer (syn (vertical R A B) e)) = syn (vertical R A B) e) :
    univ ×ˢ (first e).support ⊆ e.support := by
  rw [vertical, syn_css] at hs
  have hc := hR.constant (x := e.z) (A := A) fun i v =>
    (congrFun hs (.inl (.inr (i, v)))).symm
  intro u hu
  have hz : e.z (0, u.2) ≠ 0 := by simpa [first] using (mem_product.mp hu).2
  refine Symp.mem_support.mpr (Or.inr ?_)
  change e.z u ≠ 0
  rw [← congrFun hc u]
  exact hz

omit [NeZero r] in
theorem fill_bound {ρ : Symp V F2 → ℝ} (hρ : PauliLaw ρ (q ^ r)) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsLocalStochasticSet ρ (fun e => (fill r e).support) q := by
  intro U
  let T := U.image Prod.snd
  have ht : U ⊆ univ ×ˢ T := fun u hu => mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ hu⟩
  have hc : #U ≤ r * #T := by
    simpa only [card_product, card_univ, Fintype.card_fin] using card_le_card ht
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hρ.nonneg _)).trans
    ((hρ.stochastic T).trans ?_)
  · intro e he
    refine mem_filter.mpr ⟨mem_univ _, image_subset_iff.mpr fun u hu => ?_⟩
    have hn := (mem_filter.mp he).2 hu
    exact Symp.mem_support.mpr (.inr (by simpa [fill, spread_apply] using hn))
  · rw [← pow_mul]
    exact pow_le_pow_of_le_one hq hq' hc

/-- If the measured syndrome is zero on every inner check and on every `Z`
check, then a stochastic model exists at site rate `q` exactly when it
exists at rate `q^r` on the collapsed register. -/
theorem height_iff (hR : Repetition R)
    (hs : ∀ t, μ t ≠ 0 → pad (outer t) = t) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Models (vertical R A B) μ q ↔ Models (xChecks A) (μ ∘ pad) (q ^ r) := by
  constructor
  · rintro ⟨ρ, hρ, hμ⟩
    let σ := syn (vertical R A B)
    have hp (e) (he : ρ e ≠ 0) : pad (outer (σ e)) = σ e := by
      refine hs _ (ne_of_gt ?_)
      rw [hμ]
      exact (lt_of_le_of_ne (hρ.nonneg e) (Ne.symm he)).trans_le
        (single_le_sum (fun _ _ => hρ.nonneg _) (mem_filter.mpr ⟨mem_univ e, rfl⟩))
    refine Models.of_sample (F := first) hρ.nonneg hρ.total ?_ ?_
    · intro T
      have hb := hρ.stochastic ((univ : Finset (Fin r)) ×ˢ T)
      rw [card_product, card_univ, Fintype.card_fin, pow_mul] at hb
      refine le_trans ?_ hb
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun e _ => ?_
      by_cases he : ρ e = 0
      · simp [he]
      by_cases ht : T ⊆ (first e).support
      · have hu : univ ×ˢ T ⊆ e.support :=
          (product_subset_product (Subset.refl _) ht).trans (first_subset hR e (hp e he))
        simp [ht, hu]
      · simp only [ht, ite_false]
        exact ite_nonneg (hρ.nonneg e) le_rfl
    · intro s
      simp only [Function.comp_apply, hμ, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : ρ e = 0
      · simp [he]
      have hi : σ e = pad s ↔ outer (σ e) = s :=
        ⟨fun h => by rw [h, outer_pad], fun h => by rw [← h, hp e he]⟩
      simp only [first_syn R A B, show syn (vertical R A B) e = σ e from rfl, hi]
  · rintro ⟨ρ, hρ, hμ⟩
    refine Models.of_sample (F := fill r) hρ.nonneg hρ.total (fill_bound hρ hq hq') ?_
    intro t
    by_cases ht : pad (outer t) = t
    · have he : μ t = ∑ e with syn (xChecks A) e = outer t, ρ e :=
        (congrArg μ ht).symm.trans (congrFun hμ (outer t))
      rw [he, sum_filter, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      have hi : pad (syn (xChecks A) e) = t ↔ syn (xChecks A) e = outer t :=
        ⟨fun h => pad_injective (h.trans ht.symm), fun h => by rw [h, ht]⟩
      simp only [syn_fill hR, hi]
    · rw [not_ne_iff.mp (mt (hs t) ht)]
      symm
      refine sum_eq_zero fun e he => (ht ?_).elim
      rw [← (mem_filter.mp he).2, syn_fill hR, outer_pad]

/-- **Exact law conversion on rectangular Shor blocks.** Arbitrary outer
phase syndromes can have arbitrary correlations. The silent checks need
not be assigned independent probabilities. -/
theorem rectangle_iff [NeZero w]
    {μ : ((X ⊕ Fin (r - 1) × Fin w × V) ⊕ (Z ⊕ Fin (w - 1) × V) → F2) → ℝ}
    (hs : ∀ t, μ t ≠ 0 → pad (outer t) = t) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Models (checks r w A B) μ q ↔ Models (xChecks A) (μ ∘ pad) (w * q ^ r) :=
  (height_iff (A := phase w A) (B := bit (path w) B) (path_rep r) hs hq hq').trans
    (width_iff (pow_nonneg hq r))

end Columns

end SyndromeTransfer
