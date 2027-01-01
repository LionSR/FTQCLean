/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Zones

/-!
# The probability that given boxes are bad

The active faces are independent with the rate `q`. The new errors are local stochastic with the
rate `p`, and independent of the active faces.

* `badTorus`: the bad boxes of the torus.
* `clockBound`, `errorBound`: bounds for the probability that a box is bad by its active faces, and
  by its errors.
* `sum_bad_le`: **`r` given boxes are all bad with probability at most `η^r`**, where `η` is a root
  of `clockBound + errorBound` of an order that depends only on `d` and `K`.
-/

open Finset

namespace SweepRule.Dim

variable {d L T n s g R K B : ℕ}

section Defs

variable (A : ℕ → Vertex d L → Finset (Fin d) → Prop) (N : ℕ → Cell d L → F2) (n B g R : ℕ)

/-- A slow or a fast path of a vertex in the box `z.2` in the block `z.1`. -/
def ClockBad (z : ℕ × Vertex d n) : Prop := ∃ x : Fin d → ℤ, proj n (box L n x) = z.2 ∧
  (Slow A (z.1 * B) g x ((z.1 + 1) * B) ∨
    ∃ y : Fin d → ℤ, (∀ i, y i ≤ x i ∧ x i ≤ y i + g) ∧ Fast A (z.1 * B) R y ((z.1 + 1) * B))

/-- An error near a vertex in the box `z.2` in the block `z.1`. -/
def ErrorBad (z : ℕ × Vertex d n) : Prop := ∃ x : Fin d → ℤ, proj n (box L n x) = z.2 ∧
  ¬ Quiet (L := L) N (z.1 * B) ((z.1 + 1) * B) x (g + R)

/-- The bad boxes of the torus. -/
def badTorus : ℕ → Set (Vertex d n)
  | 0 => ∅
  | m + 1 => {c | ClockBad A n B g R (m, c) ∨ ErrorBad N n B g R (m, c)}

end Defs

theorem proj_mem_badTorus {A : ℕ → Vertex d L → Finset (Fin d) → Prop} {N : ℕ → Cell d L → F2} :
    ∀ {m : ℕ} {c : Fin d → ℤ}, c ∈ badBoxes A N g R n B m → proj n c ∈ badTorus A N n B g R m
  | 0, _, h => h
  | m + 1, c, ⟨x, hx, h⟩ => by
    rcases h with h | h | h
    exacts [.inl ⟨x, by rw [hx], .inl h⟩, .inl ⟨x, by rw [hx], .inr h⟩, .inr ⟨x, by rw [hx], h⟩]

/-! ### The active faces -/

theorem proj_sub_congr {x x' : Fin d → ℤ} (h : proj L x = proj L x') (δ : Fin d → ℤ) :
    proj L (x - δ) = proj L (x' - δ) := by
  funext i
  have := congrFun h i
  simp only [proj, Pi.sub_apply] at *
  push_cast
  rw [this]

theorem Slow.proj {A : ℕ → Vertex d L → Finset (Fin d) → Prop} {a : ℕ} : ∀ {g : ℕ}
    {x x' : Fin d → ℤ} {b : ℕ}, proj L x = proj L x' → Slow A a g x b → Slow A a g x' b
  | 0, _, _, _, _, h => h
  | g + 1, x, x', b, hx, ⟨S, hS, h⟩ => by
    refine ⟨S, hS, ?_⟩
    unfold Idle at *
    rw [← hx]
    exact h.imp_right fun ⟨r, h1, h2, h3, h4, I, hI, hne, h5⟩ =>
      ⟨r, h1, h2, h3, h4, I, hI, hne, h5.proj (proj_sub_congr hx _)⟩

theorem Fast.proj {A : ℕ → Vertex d L → Finset (Fin d) → Prop} {a : ℕ} : ∀ {R : ℕ}
    {x x' : Fin d → ℤ} {b : ℕ}, proj L x = proj L x' → Fast A a R x b → Fast A a R x' b
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, hx, ⟨r, h1, h2, i, j, hij, h3, h4⟩ =>
    ⟨r, h1, h2, i, j, hij, proj_sub_congr hx _ ▸ h3, h4.proj (proj_sub_congr hx _)⟩

section Clock

variable [NeZero L] {q : ℝ}

theorem onlyOn_clockBad (z : ℕ × Vertex d n) : OnlyOn (zone T n B (g + R + 2) z)
    fun Φ : Finset (Act T d L) => ClockBad (active' Φ) n B g R z := by
  have key : ∀ Φ Ψ : Finset (Act T d L), Φ ∩ zone T n B (g + R + 2) z =
      Ψ ∩ zone T n B (g + R + 2) z → ClockBad (active' Φ) n B g R z →
        ClockBad (active' Ψ) n B g R z := by
    rintro Φ Ψ h ⟨x, hx, h'⟩
    refine ⟨x, hx, h'.imp (Slow.congr fun t h1 h2 δ S hδ => ?_) fun ⟨y, hy, h'⟩ =>
      ⟨y, hy, h'.congr fun t h1 h2 δ S hδ => ?_⟩⟩
    · refine active'_congr h fun _ => mem_zone.2 ⟨⟨h1, h2⟩, x, hx, δ, fun i => ?_, rfl⟩
      have := hδ i
      push_cast
      omega
    · refine active'_congr h fun _ => mem_zone.2 ⟨⟨h1, h2⟩, x, hx, x - y + δ, fun i => ?_, ?_⟩
      · have := hδ i
        have := hy i
        simp only [Pi.add_apply, Pi.sub_apply]
        push_cast
        omega
      · rw [← sub_sub, sub_sub_cancel]
  exact fun Φ Ψ h => ⟨key Φ Ψ h, key Ψ Φ h.symm⟩

/-- The bound for the probability of a slow or a fast path in one box. -/
noncomputable def clockBound (d s g R B : ℕ) (q : ℝ) : ℝ :=
  s ^ d * (slowCount d ^ g * (1 - aloneRate d q / 2) ^ B +
    (g + 1) ^ d * ((d ^ 2 * q) ^ R * B.choose R))

theorem prob_clockBad_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : L ≤ s * n) (hg : g ≤ L)
    (z : ℕ × Vertex d n) (hz : (z.1 + 1) * B ≤ T) :
    prob (fun _ : Act T d L => q) (fun Φ => ClockBad (active' Φ) n B g R z) ≤
      clockBound d s g R B q := by
  classical
  have hr0 : ∀ _ : Act T d L, 0 ≤ q := fun _ => h0
  have hr1 : ∀ _ : Act T d L, q ≤ 1 := fun _ => h1
  obtain ⟨x₀, hx₀⟩ := exists_cube (NeZero.pos L) hs z.2
  let x : (Fin d → Fin s) → Fin d → ℤ := fun j => x₀ + fun i => ((j i : ℕ) : ℤ)
  let y : (Fin d → Fin (g + 1)) → Fin d → ℤ := fun u i => ((u i : ℕ) : ℤ)
  have hB : (z.1 + 1) * B = z.1 * B + B := by ring
  rw [hB] at hz
  have h2 : ∀ j ∈ (univ : Finset (Fin d → Fin s)), prob (fun _ : Act T d L => q)
      (fun Φ => Slow (active' Φ) (z.1 * B) g (x j) (z.1 * B + B) ∨
        ∃ u ∈ (univ : Finset (Fin d → Fin (g + 1))),
          Fast (active' Φ) (z.1 * B) R (x j - y u) (z.1 * B + B)) ≤
      slowCount d ^ g * (1 - aloneRate d q / 2) ^ B +
        (g + 1) ^ d * ((d ^ 2 * q) ^ R * B.choose R) := fun j _ => by
    refine (prob_or_le hr0 hr1).trans (add_le_add ?_ ?_)
    · have := prob_slow_le (T := T) h0 h1 hg (x j) (z.1 * B + B) (Nat.le_add_right _ _) hz
      rwa [Nat.add_sub_cancel_left] at this
    · refine (prob_exists_le hr0 hr1 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ =>
        prob_fast_le h0 h1 (x j - y u) B hz).trans (le_of_eq ?_))
      rw [card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      rfl
  refine (prob_mono hr0 hr1 fun Φ hΦ => ?_).trans ((prob_exists_le hr0 hr1 _ _).trans
    ((sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)))
  · obtain ⟨x', hx', h⟩ := hΦ
    obtain ⟨j, hj, hj'⟩ := hx₀ x' hx'
    rw [hB] at h
    refine ⟨fun i => ⟨j i, hj i⟩, mem_univ _, h.imp (Slow.proj hj') ?_⟩
    rintro ⟨y', hy', h⟩
    refine ⟨fun i => ⟨(x' i - y' i).toNat, by have := hy' i; omega⟩, mem_univ _, ?_⟩
    refine h.proj (Eq.trans ?_ (proj_sub_congr hj' _))
    congr 1
    funext i
    have := hy' i
    simp only [Pi.sub_apply, y]
    omega
  · rw [card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, card_univ, Fintype.card_fin,
      nsmul_eq_mul, clockBound]
    push_cast
    rfl

end Clock

/-! ### The errors -/

/-- An error near a box is a fault in its zone. -/
theorem exists_fault [NeZero L] {Ψ : Finset (Loc T d L)} {z : ℕ × Vertex d n}
    (h : ErrorBad (newErrors Ψ) n B g R z) : ∃ l ∈ zone T n B (g + R + 2) z, l ∈ Ψ := by
  obtain ⟨x, hx, h⟩ := h
  unfold Quiet at h
  push Not at h
  obtain ⟨t, h1, h2, y, hy, I, hI, h⟩ := h
  have h3 : proj L y ∈ noiseSet (newErrors Ψ) (measurementErrors Ψ) (t + 1) :=
    ⟨I, hI, .inr (h.resolve_left fun ⟨i, h⟩ => h.elim (fun h => h rfl) fun h => h rfl)⟩
  obtain ⟨t', ht, p, -, hp⟩ := exists_place h3
  obtain rfl := Nat.succ_injective ht
  refine ⟨_, mem_zone.2 ⟨⟨h1, h2⟩, x, hx, x - y + shiftZ p.1 + shiftZ p.2.1, fun i => ?_, ?_⟩, hp⟩
  · have := hy i
    have := shiftZ_bounds p.1 i
    have := shiftZ_bounds p.2.1 i
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast at *
    omega
  · simp only [locAt]
    rw [← proj_sub_shiftZ, ← proj_sub_shiftZ, ← sub_sub, ← sub_sub, sub_sub_cancel]

/-- The bound for the probability of an error near one box. -/
noncomputable def errorBound (d s g R B : ℕ) (p : ℝ) : ℝ :=
  (B * ((s + (g + R + 2)) ^ d * 2 ^ d) : ℕ) * p

/-- Different boxes that are not near each other. -/
def Separated (K : ℕ) (S : Finset (Fin T × Vertex d n)) : Prop :=
  ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ¬ (z.1 = z'.1 ∧ Near K z.2 z'.2)

theorem exists_separated (K : ℕ) (R : Finset (Fin T × Vertex d n)) :
    ∃ S ⊆ R, Separated K S ∧ #R ≤ (2 * K + 1) ^ d * #S := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (R.powerset.filter (Separated K)) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset R, fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨hSR, hsep⟩ := mem_filter.1 hS
  let f : Fin T × Vertex d n → (Fin d → Fin (2 * K + 1)) → Fin T × Vertex d n := fun z j =>
    (z.1, z.2 + proj n fun i => ((j i : ℕ) : ℤ) - K)
  have hcov : R ⊆ S.biUnion fun z => univ.image (f z) := by
    intro z hz
    obtain ⟨z', hz', h1, w, hw, h2⟩ : ∃ z' ∈ S, z'.1 = z.1 ∧ Near K z'.2 z.2 := by
      by_contra! hc
      have hzS : z ∉ S := fun h => hc z h rfl (near_self K z.2)
      have := hmax (insert z S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hz
        (mem_powerset.1 hSR)), fun a ha b hb hab => ?_⟩)
      · rw [card_insert_of_notMem hzS] at this
        omega
      · rintro ⟨h1, h2⟩
        rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
        · exact hab (ha.trans hb.symm)
        · exact hc b hb (ha ▸ h1.symm) (ha ▸ h2.symm)
        · exact hc a ha (hb ▸ h1) (hb ▸ h2)
        · exact hsep a ha b hb hab ⟨h1, h2⟩
    refine mem_biUnion.2 ⟨z', hz', mem_image.2 ⟨fun i => ⟨(w i + K).toNat, ?_⟩, mem_univ _,
      Prod.ext h1 ?_⟩⟩
    · have := abs_le.1 (hw i)
      omega
    · change z'.2 + _ = z.2
      rw [h2]
      congr 2
      funext i
      have := abs_le.1 (hw i)
      change (((w i + K).toNat : ℕ) : ℤ) - K = w i
      omega
  refine ⟨S, mem_powerset.1 hSR, hsep, (card_le_card hcov).trans ?_⟩
  refine (card_biUnion_le_card_mul _ _ ((2 * K + 1) ^ d) fun z _ => ?_).trans_eq (mul_comm _ _)
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, card_univ, Fintype.card_fin]

section Joint

variable [NeZero L] {q p : ℝ} {P : Finset (Loc T d L) → ℝ} {M : ℕ}

theorem clockBound_nonneg (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ clockBound d s g R B q := by
  obtain ⟨u0, u1⟩ := aloneRate_bounds (d := d) h0 h1
  have : 0 ≤ 1 - aloneRate d q / 2 := by linarith
  unfold clockBound
  positivity

open Classical in
/-- Errors near separated boxes. -/
theorem sum_errorBad_le (hP : IsLocalStochastic P fun _ => p) (hp : 0 ≤ p) (hs : L ≤ s * n)
    (hK : (g + R + 2) * n + L ≤ K * L) {S : Finset (Fin M × Vertex d n)} (hS : Separated K S) :
    ∑ Ψ with ∀ z ∈ S, ErrorBad (newErrors Ψ) n B g R ((z.1 : ℕ), z.2), P Ψ ≤
      errorBound d s g R B p ^ #S := by
  have hL := NeZero.pos L
  let Z : Fin M × Vertex d n → Finset (Loc T d L) := fun z => zone T n B (g + R + 2) (z.1, z.2)
  refine (hP.sum_le_prod_of_disjoint_witness S (fun z => (Z z).image singleton) _
    fun Ψ hΨ => ?_).trans ?_
  · choose l hl hl' using fun z : S => exists_fault (hΨ z.val z.property)
    refine ⟨fun z => if h : z ∈ S then {l ⟨z, h⟩} else ∅,
      fun z hz => ?_, fun z hz z' hz' hne => ?_⟩
    · beta_reduce
      rw [dite_eq_left hz]
      exact ⟨mem_image_of_mem _ (hl ⟨z, hz⟩), singleton_subset_iff.2 (hl' ⟨z, hz⟩)⟩
    · beta_reduce
      rw [dite_eq_left hz, dite_eq_left hz']
      refine disjoint_singleton.2 fun h => ?_
      exact disjoint_left.1 (disjoint_zone (T := T) (B := B) hL hK
        (z := ((z.1 : ℕ), z.2)) (z' := ((z'.1 : ℕ), z'.2))
          fun h => hS z hz z' hz' hne ⟨Fin.ext h.1, h.2⟩) (hl ⟨z, hz⟩) (h ▸ hl ⟨z', hz'⟩)
  · rw [← prod_const]
    refine prod_le_prod₀ (fun z _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => hp) fun z _ => ?_
    rw [sum_image fun _ _ _ _ h => singleton_injective h]
    simp only [prod_singleton, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_zone_le hL hs _) hp

open Classical in
/-- Separated boxes are independent. -/
theorem sum_bad_separated_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hP : IsLocalStochastic P fun _ => p)
    (hp : 0 ≤ p) (hs : L ≤ s * n) (hg : g ≤ L) (hK : (g + R + 2) * n + L ≤ K * L)
    (hT : M * B ≤ T) {S : Finset (Fin M × Vertex d n)} (hS : Separated K S) :
    ∑ ω : Finset (Act T d L) × Finset (Loc T d L) with
      ∀ z ∈ S, z.2 ∈ badTorus (active' ω.1) (newErrors ω.2) n B g R (z.1 + 1),
        faultWeight (fun _ => q) ω.1 * P ω.2 ≤
          (clockBound d s g R B q + errorBound d s g R B p) ^ #S := by
  set a := clockBound d s g R B q with ha
  have ha0 : 0 ≤ a := clockBound_nonneg h0 h1
  let E : Fin M × Vertex d n → Finset (Loc T d L) → Prop := fun z Ψ =>
    ErrorBad (newErrors Ψ) n B g R ((z.1 : ℕ), z.2)
  -- for fixed errors the boxes are independent
  have h2 : ∀ Ψ, prob (fun _ : Act T d L => q) (fun Φ => ∀ z ∈ S,
      ClockBad (active' Φ) n B g R ((z.1 : ℕ), z.2) ∨ E z Ψ) ≤
        ∏ z ∈ S, (a + if E z Ψ then 1 else 0) := by
    intro Ψ
    have hind := prob_forall (r := fun _ : Act T d L => q) S
      (U := fun z => zone T n B (g + R + 2) ((z.1 : ℕ), z.2))
      (G := fun z Φ => ClockBad (active' Φ) n B g R ((z.1 : ℕ), z.2) ∨ E z Ψ)
      (fun z hz z' hz' hne => disjoint_zone (NeZero.pos L) hK
        fun h => hS z hz z' hz' hne ⟨Fin.ext h.1, h.2⟩)
      fun z _ Φ Φ' h => or_congr_left (onlyOn_clockBad ((z.1 : ℕ), z.2) Φ Φ' h)
    refine hind.trans_le ?_
    refine prod_le_prod₀ (fun z _ => prob_nonneg (fun _ => h0) fun _ => h1) fun z _ => ?_
    refine (prob_or_le (fun _ => h0) fun _ => h1).trans (add_le_add
      (prob_clockBad_le h0 h1 hs hg _ ?_) (le_of_eq ?_))
    · exact (Nat.mul_le_mul_right B z.1.isLt).trans hT
    · by_cases h : E z Ψ
      · simp only [h, ite_true, prob_true]
      · simp [prob, h]
  calc _ = ∑ Ψ, P Ψ * prob (fun _ : Act T d L => q) (fun Φ => ∀ z ∈ S,
        ClockBad (active' Φ) n B g R ((z.1 : ℕ), z.2) ∨ E z Ψ) := by
        rw [sum_filter, Fintype.sum_prod_type_right]
        refine sum_congr rfl fun Ψ _ => ?_
        rw [prob, mul_sum]
        refine sum_congr rfl fun Φ _ => ?_
        rw [mul_ite, mul_zero, mul_comm (P Ψ)]
        congr 1
    _ ≤ ∑ Ψ, P Ψ * ∏ z ∈ S, (a + if E z Ψ then 1 else 0) :=
        sum_le_sum fun Ψ _ => mul_le_mul_of_nonneg_left (h2 Ψ) (hP.nonneg Ψ)
    _ = ∑ V ∈ S.powerset, a ^ #V * ∑ Ψ with ∀ z ∈ S \ V, E z Ψ, P Ψ := by
        simp only [prod_add, mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun V _ => sum_congr rfl fun Ψ _ => ?_
        rw [prod_const, prod_ite_zero, prod_const_one]
        split_ifs <;> ring
    _ ≤ ∑ V ∈ S.powerset, a ^ #V * errorBound d s g R B p ^ #(S \ V) :=
        sum_le_sum fun V _ => mul_le_mul_of_nonneg_left
          (sum_errorBad_le hP hp hs hK fun z hz z' hz' =>
            hS z (mem_sdiff.1 hz).1 z' (mem_sdiff.1 hz').1) (by positivity)
    _ = _ := by
        rw [← prod_const (s := S), prod_add]
        simp only [prod_const]

open Classical in
/-- **The probability that given boxes are all bad.** -/
theorem sum_bad_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hP : IsLocalStochastic P fun _ => p)
    (hp : 0 ≤ p) (hs : L ≤ s * n) (hg : g ≤ L) (hK : (g + R + 2) * n + L ≤ K * L)
    (hT : M * B ≤ T) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : clockBound d s g R B q + errorBound d s g R B p ≤ η ^ (2 * K + 1) ^ d)
    (V : Finset (Fin M × Vertex d n)) :
    ∑ ω : Finset (Act T d L) × Finset (Loc T d L) with
      ∀ z ∈ V, z.2 ∈ badTorus (active' ω.1) (newErrors ω.2) n B g R (z.1 + 1),
        faultWeight (fun _ => q) ω.1 * P ω.2 ≤ η ^ #V := by
  obtain ⟨S, hSV, hS, hc⟩ := exists_separated K V
  have hW : ∀ ω : Finset (Act T d L) × Finset (Loc T d L),
      0 ≤ faultWeight (fun _ => q) ω.1 * P ω.2 := fun ω =>
    mul_nonneg (faultWeight_nonneg (fun _ => h0) (fun _ => h1) _) (hP.nonneg _)
  have he : 0 ≤ errorBound d s g R B p := mul_nonneg (Nat.cast_nonneg _) hp
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hW ω)
    ((sum_bad_separated_le h0 h1 hP hp hs hg hK hT hS).trans ?_)
  · exact mem_filter.2 ⟨mem_univ _, fun z hz => (mem_filter.1 hω).2 z (hSV hz)⟩
  calc _ ≤ (η ^ (2 * K + 1) ^ d) ^ #S :=
        pow_le_pow_left₀ (add_nonneg (clockBound_nonneg h0 h1) he) hη _
    _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hη0 hη1 hc

end Joint

end SweepRule.Dim
