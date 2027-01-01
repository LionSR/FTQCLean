/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Final
import FTQCLean.FT.Universal.Adaptive.InstrumentCirc

/-!
# The threshold theorem when the records choose the operations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the basic
model of Definition 10.1 (L8054–8083). The locations of the ideal circuit are preparations, gates,
general quantum channels and measurements in any basis, of one or several qubits; the outcomes of
flawless classical computations on earlier outcomes choose which of them a location is.

The dilated circuit (`CRec.dilC`) has a constant number of ancillas per location, so its size is at
most a constant times that of the circuit (`CRec.size_dilT_le`), and Theorem 10.4 for adaptive
circuits of unitary gates gives Theorem 10.4 for circuits of instruments with the size of the book.
The protocols form a family indexed by one number, as in the book: `F_l` has the words `w l`, `l`
rounds of distillation and the level `l` of the code, for every circuit.

## Main definitions

* `CRec.dilT`: the dilation of a circuit of instruments, its locations numbered in order.
* `CRec.ftI`, `CRec.ftNoisyI`, `CRec.ftSizeI`: the fault-tolerant circuit of a circuit of
  instruments, under noise, its size.

## Main statements

* `CRec.size_dilT_le`: the size of the dilated circuit.
* `CRec.exists_word_instrument_family`: one sequence of words for all circuits of instruments.
* `CRec.threshold_instrument`: **Theorem 10.4 for circuits whose operations are chosen by the
  records.**
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

/-! ### The size of the dilated circuit -/

section Size

variable {K : Type} {κ O A : K → Type} {ι R I : Type} {m : K → ℕ} [∀ k, Fintype (O k)]

/-- The number of steps of the dilated circuit. -/
theorem length_dlayers (c : List (List (I × ILoc κ O A ι R))) :
    (dlayers (m := m) c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons L c ih =>
    rw [dlayers, List.flatMap_cons, List.length_append, ← dlayers, ih]
    simp only [List.length_cons, List.length_nil]
    ring

/-- The gates of a step of the circuit are the step of twice its number. -/
theorem getD_dlayers_even (c : List (List (I × ILoc κ O A ι R))) (t : ℕ) :
    (dlayers (m := m) c).getD (2 * t) [] = (c.getD t []).map dgate := by
  induction c generalizing t with
  | nil => rfl
  | cons L c ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

/-- The measurements of a step of the circuit are in the step after its gates. -/
theorem getD_dlayers_odd (c : List (List (I × ILoc κ O A ι R))) (t : ℕ) :
    (dlayers (m := m) c).getD (2 * t + 1) [] = (c.getD t []).flatMap dmeas := by
  induction c generalizing t with
  | nil => rfl
  | cons L c ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

/-- Members of the steps of a list of lists with different values of `f` in the whole list have
the same step when they have the same value. -/
theorem eq_of_nodup_flatten {α β : Type} {f : α → β} {c : List (List α)}
    (h : (c.flatten.map f).Nodup) {t t' : ℕ} {a b : α} (ha : a ∈ c.getD t [])
    (hb : b ∈ c.getD t' []) (hab : f a = f b) : t = t' := by
  rw [List.map_flatten, List.nodup_flatten] at h
  have key : ∀ {t t' : ℕ} {a b : α}, a ∈ c.getD t [] → b ∈ c.getD t' [] → f a = f b → ¬ t < t' := by
    intro t t' a b ha hb hab hlt
    have ht' : t' < c.length := by
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at hb
      exact absurd hb (by simp)
    have h2 := (List.pairwise_iff_getElem.mp h.2) t t' (by simp; omega) (by simpa) hlt
    rw [List.getD_eq_getElem _ _ (by omega)] at ha hb
    refine h2 (a := f a) ?_ ?_
    · rw [List.getElem_map]
      exact List.mem_map_of_mem ha
    · rw [List.getElem_map, hab]
      exact List.mem_map_of_mem hb
  exact le_antisymm (not_lt.mp (key hb ha hab.symm)) (not_lt.mp (key ha hb hab))

/-- The number of instructions of the dilated circuit. -/
theorem length_flatten_dlayers_le (c : List (List (I × ILoc κ O A ι R))) [Fintype K] :
    (dlayers (m := m) c).flatten.length ≤ c.flatten.length * (1 + ∑ k, Fintype.card (O k)) := by
  rw [flatten_dlayers]
  induction c with
  | nil => simp
  | cons L c ih =>
    have h1 : (L.flatMap (dmeas (m := m))).length ≤ L.length * ∑ k, Fintype.card (O k) := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (∑ k, Fintype.card (O k)) fun n hn => ?_).trans
        (by simp)
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hn
      rw [dmeas, List.length_map, Finset.length_toList, Finset.card_univ]
      exact Finset.single_le_sum (f := fun k => Fintype.card (O k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p.2.1)
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_map,
      List.flatten_cons, List.length_append]
    nlinarith

variable [∀ k, Fintype (κ k)] [DecidableEq ι] [DecidableEq I] [DecidableEq K]
  [∀ k, DecidableEq (O k)]

/-- The gates and measurements of the dilated circuit on the qubits of the circuit. -/
theorem mem_stepsOn_dlayers_inl {c : List (List (I × ILoc κ O A ι R))} {q : ι} {s : ℕ}
    (hs : s ∈ stepsOn AInstr.foot (dlayers (m := m) c) (.inl q)) :
    s = 2 * (s / 2) ∧ s / 2 ∈ stepsOn (fun p => p.2.foot) c q := by
  obtain ⟨h1, a, ha, hq⟩ := Finset.mem_filter.mp hs
  rw [Finset.mem_range, length_dlayers] at h1
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [getD_dlayers_even] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    refine ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p, ?_, ?_⟩⟩
    · rwa [Nat.mul_div_cancel_left _ two_pos]
    · obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hq
      rcases u with u | u
      · exact Finset.mem_map.mpr ⟨u, mem_univ _, Sum.inl_injective hu⟩
      · exact absurd hu (by simp)
  · rw [getD_dlayers_odd] at ha
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp ha
    exact absurd (Finset.mem_singleton.mp hq) (by simp)

/-- **The wait locations of a qubit in the dilated circuit.** -/
theorem waitsOn_dlayers_inl_le (c : List (List (I × ILoc κ O A ι R))) (q : ι) :
    waitsOn AInstr.foot (dlayers (m := m) c) (.inl q) ≤
      2 * (waitsOn (fun p => p.2.foot) c q + (stepsOn (fun p => p.2.foot) c q).card) := by
  have h1 : ∀ W : Finset ℕ, W.card ≤ 2 * (W.image (· / 2)).card := by
    refine fun W => Finset.card_le_mul_card_image _ _ fun b _ => ?_
    refine (Finset.card_le_card (t := {2 * b, 2 * b + 1}) fun s hs => ?_).trans
      (Finset.card_le_two)
    have := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (h1 _).trans (Nat.mul_le_mul_left _ ?_)
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h2, -, ⟨s₁, h₁, hs₁⟩, s₂, h₂, hs₂⟩ := Finset.mem_filter.mp hs
  rw [Finset.mem_range, length_dlayers] at h2
  obtain ⟨e₁, m₁⟩ := mem_stepsOn_dlayers_inl h₁
  obtain ⟨e₂, m₂⟩ := mem_stepsOn_dlayers_inl h₂
  by_cases h3 : s / 2 ∈ stepsOn (fun p => p.2.foot) c q
  · exact Finset.mem_union_right _ h3
  · have h4 : s₁ / 2 ≠ s / 2 := fun h => h3 (h ▸ m₁)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3,
      ⟨s₁ / 2, m₁, by omega⟩, s₂ / 2, m₂, by omega⟩)

/-- **The ancillas of the dilated circuit do not wait**: they are used in two consecutive steps. -/
theorem waitsOn_dlayers_inr {c : List (List (I × ILoc κ O A ι R))}
    (hI : (c.flatten.map Prod.fst).Nodup) (q : I × (Σ k, O k ⊕ Fin (m k))) :
    waitsOn AInstr.foot (dlayers (m := m) c) (.inr q) = 0 := by
  have key : ∀ s ∈ stepsOn AInstr.foot (dlayers (m := m) c) (.inr q),
      ∃ p ∈ c.getD (s / 2) [], p.1 = q.1 := by
    intro s hs
    obtain ⟨-, a, ha, hq⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
    · rw [getD_dlayers_even] at ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      refine ⟨p, by rwa [Nat.mul_div_cancel_left _ two_pos], ?_⟩
      obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hq
      rcases u with u | u
      · exact absurd hu (by simp)
      · exact congrArg Prod.fst (Sum.inr_injective hu)
    · rw [getD_dlayers_odd] at ha
      obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨o, -, rfl⟩ := List.mem_map.mp ha
      refine ⟨p, by rwa [show (2 * t + 1) / 2 = t by omega], ?_⟩
      exact (congrArg Prod.fst (Sum.inr_injective (Finset.mem_singleton.mp hq))).symm
  rw [waitsOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s - ⟨-, ⟨s₁, h₁, hs₁⟩, s₂, h₂, hs₂⟩
  obtain ⟨p₁, hp₁, e₁⟩ := key s₁ h₁
  obtain ⟨p₂, hp₂, e₂⟩ := key s₂ h₂
  have := eq_of_nodup_flatten hI hp₁ hp₂ (e₁.trans e₂.symm)
  omega

variable [Fintype ι] [Fintype I] [Fintype K]

/-- **The size of the dilated circuit** is at most a constant times that of the circuit, `A₀` a
bound on the numbers of qubits of the kinds. -/
theorem sizeT_dlayers_le (c : List (List (I × ILoc κ O A ι R)))
    (hI : (c.flatten.map Prod.fst).Nodup) {A₀ : ℕ} (hA : ∀ k, Fintype.card (κ k) ≤ A₀) :
    sizeT AInstr.foot (dlayers (m := m) c) ≤
      (4 + ∑ k, Fintype.card (O k) + 2 * A₀) * sizeT ILoc.foot (c.map (List.map Prod.snd)) +
        2 * (Fintype.card I * Fintype.card (Σ k, O k ⊕ Fin (m k))) := by
  rw [sizeT_map]
  have h1 := length_flatten_dlayers_le (m := m) c
  have h2 : ∑ q : AQ O m ι I, waitsOn AInstr.foot (dlayers (m := m) c) q ≤
      2 * (∑ q, waitsOn (fun p => p.2.foot) c q + A₀ * c.flatten.length) := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun q _ => waitsOn_dlayers_inr hI q, add_zero]
    refine (Finset.sum_le_sum fun q _ => waitsOn_dlayers_inl_le c q).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_card_stepsOn_le _ c fun p => ?_) _)
    rw [ILoc.foot, Finset.card_map, Finset.card_univ]
    exact hA _
  have h3 : Fintype.card (AQ O m ι I) =
      Fintype.card ι + Fintype.card I * Fintype.card (Σ k, O k ⊕ Fin (m k)) := by
    rw [Fintype.card_sum, Fintype.card_prod]
  unfold sizeT
  rw [h3]
  change _ ≤ _ * (c.flatten.length + 2 * Fintype.card ι +
    ∑ q, waitsOn (fun p => p.2.foot) c q) + _
  set o := ∑ k, Fintype.card (O k)
  set W := ∑ q, waitsOn (fun p : I × ILoc κ O A ι R => p.2.foot) c q
  set N := c.flatten.length
  nlinarith [Nat.zero_le (o * W), Nat.zero_le (A₀ * W), Nat.zero_le (o * Fintype.card ι),
    Nat.zero_le (A₀ * Fintype.card ι)]

end Size

/-- **A size bound for a circuit of at most `C` times the size.** -/
theorem polyBound_le_of_le_mul (n : ℕ) {K₂ C : ℝ} (hK : 0 ≤ K₂) (hC : 1 ≤ C) {T T' : ℕ}
    (hT : (T' : ℝ) ≤ C * T) {ε : ℝ} (hε : 0 < ε) :
    polyBound K₂ n T' ε ≤ polyBound (K₂ * C * (1 + 2 * Real.log C) ^ n) n T ε := by
  unfold polyBound
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have h0 : 0 ≤ (T : ℝ) / ε := by positivity
  have h0' : 0 ≤ (T' : ℝ) / ε := by positivity
  have hL : 1 / 2 ≤ Real.log (2 + T / ε) := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + T / ε by linarith)
    linarith [Real.log_two_gt_d9]
  have h1 : Real.log (2 + T' / ε) ≤ (1 + 2 * Real.log C) * Real.log (2 + T / ε) := by
    have h2 : 2 + (T' : ℝ) / ε ≤ C * (2 + T / ε) := by
      have : (T' : ℝ) / ε ≤ C * (T / ε) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hT hε.le
      linarith
    calc _ ≤ Real.log (C * (2 + T / ε)) := Real.log_le_log (by positivity) h2
      _ = Real.log C + Real.log (2 + T / ε) := Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  have h3 : Real.log (2 + T' / ε) ^ n ≤ ((1 + 2 * Real.log C) * Real.log (2 + T / ε)) ^ n :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 n
  calc K₂ * T' * Real.log (2 + T' / ε) ^ n
      ≤ K₂ * (C * T) * ((1 + 2 * Real.log C) * Real.log (2 + T / ε)) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT hK) h3
          (pow_nonneg (Real.log_nonneg (by linarith)) n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-! ### The fault-tolerant circuit -/

section Threshold

variable {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {m : K → ℕ}

section Defs

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **The dilation of a circuit of instruments**, its locations numbered in order. -/
noncomputable def dilT (m : K → ℕ) (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) :
    ACircuit (fun k => κ k ⊕ (O k ⊕ Fin (m k))) A (AQ O m ι (Fin (c.flatten.length + 1))) R :=
  dilC (tag c.flatten.length 0 c) (by rwa [map_snd_tag]) (nodup_tag c)

omit [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] in
/-- **The size of the dilated circuit** is at most a constant times that of the circuit. -/
theorem size_dilT_le [Nonempty ι] (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) {A₀ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ A₀) :
    (dilT m c hc).size ≤ (4 + ∑ k, Fintype.card (O k) + 2 * A₀ +
      2 * Fintype.card (Σ k, O k ⊕ Fin (m k))) * sizeT ILoc.foot c := by
  have h := sizeT_dlayers_le (m := m) (tag c.flatten.length 0 c) (nodup_tag c) hA
  rw [map_snd_tag, Fintype.card_fin] at h
  have h1 : c.flatten.length + 1 ≤ sizeT ILoc.foot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  refine h.trans ?_
  rw [add_mul (4 + ∑ k, Fintype.card (O k) + 2 * A₀)]
  refine Nat.add_le_add_left ?_ _
  calc 2 * ((c.flatten.length + 1) * Fintype.card (Σ k, O k ⊕ Fin (m k)))
      ≤ 2 * (sizeT ILoc.foot c * Fintype.card (Σ k, O k ⊕ Fin (m k))) := by gcongr
    _ = _ := by ring

/-- **The fault-tolerant circuit of a circuit of instruments** with the words `w` of the controlled
unitaries of its dilation, `r` rounds of distillation and the level `l`. Its classical control is
that of the circuit. -/
noncomputable abbrev ftI (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((κ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l : ℕ) :=
  ftA (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ)) (csched (dilT m c hc) w) r l

/-- **The number of locations of the fault-tolerant circuit of a circuit of instruments**, wait
locations included; records are classical and cost nothing. -/
noncomputable abbrev ftSizeI (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((κ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l : ℕ) : ℕ :=
  ftSizeA (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ)) (csched (dilT m c hc) w) r l

/-- **The fault-tolerant circuit of a circuit of instruments under noise**: block-local CP faults
seeing the selected gate at every location, wait locations included. -/
noncomputable abbrev ftNoisyI [Fintype R] (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((κ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l : ℕ) :=
  ftNoisyA (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ)) (csched (dilT m c hc) w) r l

end Defs

omit [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [Fintype K] [DecidableEq K] in
/-- The size of a circuit of instruments on a nonempty register is positive. -/
theorem size_iLoc_pos {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : List (List (ILoc κ O A ι R))) : 0 < sizeT ILoc.foot c := by
  have := Fintype.card_pos (α := ι)
  unfold sizeT
  omega

omit [Fintype K] [DecidableEq K] [∀ k, DecidableEq (O k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] in
/-- The outcome law of a circuit of instruments is a probability distribution. -/
theorem isProbDist_iLaw [Finite K] [∀ k, Finite (A k)]
    {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)} (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    [DecidableEq R] (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) :
    IsProbDist (iLaw J out c.flatten) := by
  classical
  have := Fintype.ofFinite K
  have := fun k => Fintype.ofFinite (A k)
  obtain ⟨m, V, hV⟩ := exists_isDilation J hJ out
  have h := isProbDist_aLaw V (dilT m c hc)
  have e := funext (iLaw_eq_sum hV (tag c.flatten.length 0 c) (by rwa [map_snd_tag]) (nodup_tag c))
  simp only [map_snd_tag] at e
  rw [e]
  exact ⟨fun y => sum_nonneg fun t _ => h.nonneg t, (sum_fiberwise _ _ _).trans h.sum_eq_one⟩

/-- **One sequence of words for all circuits of instruments** (Section 15.1.1 with Theorem 10.4):
for a finite table of instruments there are numbers of ancillas, a constant `B` and Clifford + `T`
words `w n` of the controlled unitaries of the dilation, `n = 0, 1, …`, such that for every circuit
of size `T` the word compiled with `w n` has size at most `B (n + 1) ^ 4 T` and outcome law within
`B T 2 ^ (-n)` of the circuit's. The words depend on `n` only: neither on the circuit nor on an
accuracy. -/
theorem exists_word_instrument_family (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (B : ℝ) (w : ℕ → ∀ k, List (RGate ((κ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))), 1 ≤ B ∧
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n : ℕ),
        (awsize (cword (dilT m c hc) (w n)).get (csched (dilT m c hc) (w n)) : ℝ) ≤
          B * ((n : ℝ) + 1) ^ 4 * sizeT ILoc.foot c ∧
        statDist (awLaw (cword (dilT m c hc) (w n)).get fun x ρ => dRd (cRd x ρ))
          (iLaw J out c.flatten) ≤ B * sizeT ILoc.foot c * (1 / 2) ^ n := by
  obtain ⟨m, V, hV⟩ := exists_isDilation J hJ out
  obtain ⟨B, w, hB, hw⟩ := exists_cword_family V
  set A₀ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ A₀ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set C : ℕ := 4 + ∑ k, Fintype.card (O k) + 2 * A₀ + 2 * Fintype.card (Σ k, O k ⊕ Fin (m k))
    with hC
  have hC1 : (1 : ℝ) ≤ C := by
    have : 1 ≤ C := by omega
    exact_mod_cast this
  refine ⟨m, B * C, w, one_le_mul_of_one_le_of_one_le hB hC1,
    fun {ι R} _ _ _ _ _ c hc n => ?_⟩
  obtain ⟨h1, h2⟩ := hw (dilT m c hc) n
  have h3 : ((dilT m c hc).size : ℝ) ≤ C * sizeT ILoc.foot c := by
    exact_mod_cast size_dilT_le c hc hA
  refine ⟨h1.trans ?_, ?_⟩
  · calc B * ((n : ℝ) + 1) ^ 4 * (dilT m c hc).size
        ≤ B * ((n : ℝ) + 1) ^ 4 * (C * sizeT ILoc.foot c) := by gcongr
      _ = _ := by ring
  · have h4 := statDist_iLaw_le hV (tag c.flatten.length 0 c) (by rwa [map_snd_tag]) (nodup_tag c)
      cRd (wordB (cword (dilT m c hc) (w n)).get)
    simp only [map_snd_tag] at h4
    refine (h4.trans h2).trans (mul_le_mul_of_nonneg_right (h3.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hB)
      (Nat.cast_nonneg _)

/-- **The threshold theorem for circuits whose operations are chosen by the records** (Theorem 10.4
in the basic model of Definition 10.1). Fix a finite set of kinds of locations, the kind `k` a
finite family of instruments `J k a` on `κ k` qubits with outcomes `out k a` of `O k` bits:
unitary gates, preparations, general quantum channels and measurements in any basis. There is a
family of fault-tolerant protocols indexed by one number `l`: the fault-tolerant circuit of `c` is
`F_l(c) = ftI c (w l) l l`, the level `l` of the concatenated code with `l` rounds of distillation
and with words `w l` of the operations that depend on `l` only. For every rate `p` below the
threshold, every circuit `c` in time steps of size `T` of such locations, started on `|0…0⟩` and
ended by the `Z` measurement of every qubit, in which the operation of every location is an
arbitrary function of the outcomes of the earlier steps, and every `ε > 0`, there is an `l₀` such
that

* for every `l ≥ l₀`, `F_l(c)` is a circuit in time steps, wait locations included, with no idle
  qubit, and adversarial noise of rate at most `p` at every location gives an outcome distribution,
  final measurements and records, within `ε` of the circuit's;
* the size of `F_(l₀)(c)` is at most `K T log (2 + T / ε) ^ 28`. Records cost nothing.

The locations and their qubits are those of the circuit, as in Definition 10.1; outcomes control the
operation done at a location, and a location that the outcomes switch off is the identity of its
kind.

Nothing is assumed beyond Theorem 10.4 and Definitions 10.1-10.3. Theorem 10.4 asserts that some
family of protocols exists; this one is the concatenated Steane code with magic-state distillation.
The noise is adversarial local stochastic noise (Definition 14.1) with block-local CP faults, which
may keep an environment for each qubit and see the gate selected by the controller; the class
contains the independent stochastic error model of Definitions 10.2 and 10.3, every location a
separate channel on its qubits (`AdvNoise.ofIndependent`). Classical computation is instantaneous
and flawless, as in Definition 10.1, item 5. A qubit of `F_l(c)` carries no wait location before a
reset of it or after its last location: under the model of Definition 10.2 a faulty wait followed
by a fault-free reset is a fault-free reset, and a qubit after its last location changes no
recorded outcome; the initial joint state of qubits and environments is arbitrary
(`QSpec.noisyJoint`). -/
theorem threshold_instrument (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((κ k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (Kc : ℝ),
      ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
        ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
          (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
            (∀ l, l₀ ≤ l → (ftI c hc (w l) l l).spec.IsSched (ftI c hc (w l) l l).time ∧
              (ftI c hc (w l) l l).spec.IsFull (ftI c hc (w l) l l).time ∧
              ∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyI c hc (w l) l l) I),
                (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
            (ftSizeI c hc (w l₀) l₀ l₀ : ℝ) ≤ polyBound Kc 28 (sizeT ILoc.foot c) ε := by
  obtain ⟨m, B, w, hB, hw⟩ := exists_word_instrument_family J hJ out
  obtain ⟨Kc, -, hK⟩ := exists_family_level_errL hB
  refine ⟨m, fun l => w (2 ^ l), Kc, fun {p} hp0 hp ι R _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨l₀, h1, h2⟩ := hK (size_iLoc_pos c) hε
  refine ⟨l₀, fun l hl => ⟨isSched_ftA _ _ (awSched_csched _ _) l l,
    isFull_ftA _ _ (awSched_csched _ _) l l, fun {I} _ ν hν => ?_⟩,
    (ftSizeA_le _ _ (awSched_csched _ _) l₀ l₀).trans (h2 (hw c hc _).1)⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact ((statDist_triangle ν.out (awLaw (cword (dilT m c hc) (w (2 ^ l))).get
      fun x ρ => dRd (cRd x ρ)) (iLaw J out c.flatten)).trans (add_le_add
        (statDist_ftNoisyA_le _ _ (slotsInj_cword _ _) (awSched_csched _ _) l l hp0 hp ν hν)
          (hw c hc (2 ^ l)).2)).trans
      (h1 l hl hε1 hp0 hp (length_le_awsize _ _) (hw c hc _).1)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_iLaw hJ out c hc)).trans hε1.le

end Threshold

end CRec
