/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Gadget

/-!
# The probability that a check without faults accepts

The readout of a check (`VerifiedCat.Check.circuit`) projects every cat qubit `q` onto `|+⟩` or
`|-⟩` as `sign q` says: one string of outcomes. A run of the check measures the cat qubits in the
`X` basis and gets one of these strings, with the probability of the squared norm of the branch; it
accepts if the ancillas give `0` (built into the circuit) and the product of the outcomes is `+1`.

## Main statements

* `VerifiedCat.tree_outcome`: without faults, the probability of the string `sign` is
  `2^{-(|C| + 1)} ‖v + ε M v‖²`, `C` the cat qubits and `ε = ∏ (-1)^{sign}`.
* `VerifiedCat.tree_accept`: summed over the `2^{|C| - 1}` strings with `ε = +1`, the probability
  of acceptance is `‖(v + M v) / 2‖²`; it is `‖v‖²` if `M v = v`.
-/

open Matrix

namespace VerifiedCat

section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- The squared norm of a data state. -/
noncomputable def nsq (w : (ι → F2) → ℂ) : ℝ := ∑ d, Complex.normSq (w d)

theorem nsq_smul (a : ℂ) (w : (ι → F2) → ℂ) : nsq (a • w) = Complex.normSq a * nsq w := by
  simp [nsq, Complex.normSq_mul, Finset.mul_sum]

theorem normSq_projX (s b : F2) : Complex.normSq (projX s b 0) = 1 / 4 := by
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [projX, Complex.normSq] <;> norm_num

theorem card_vanish (l : List ι) :
    (Finset.univ.filter fun m : ι ⊕ E → F2 => ∀ j, (∀ q ∈ l, j ≠ Sum.inl q) → m j = 0).card =
      2 ^ l.toFinset.card := by
  classical
  set S : Finset (ι ⊕ E) := l.toFinset.map Function.Embedding.inl with hS
  have hmem : ∀ j, (∀ q ∈ l, j ≠ Sum.inl q) ↔ j ∉ S := by
    intro j
    simp only [hS, Finset.mem_map, List.mem_toFinset, Function.Embedding.inl_apply, not_exists,
      not_and]
    exact ⟨fun h q hq hj => h q hq hj.symm, fun h q hq hj => h q hq hj.symm⟩
  have h1 : (Finset.univ.filter fun m : ι ⊕ E → F2 => ∀ j, (∀ q ∈ l, j ≠ Sum.inl q) → m j = 0) =
      Fintype.piFinset fun j => if j ∈ S then Finset.univ else {0} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hmem]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · split_ifs with hj
      · exact Finset.mem_univ _
      · exact Finset.mem_singleton.2 (h j hj)
    · have := h j
      simp only [hj, ↓reduceIte, Finset.mem_singleton] at this
      exact this
  have h2 : ∀ j, (if j ∈ S then (Finset.univ : Finset F2) else {0}).card =
      if j ∈ S then 2 else 1 := fun j => by split_ifs <;> rfl
  rw [h1, Fintype.card_piFinset, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hS, Finset.card_map]

theorem normSq_inv_sqrt_two : Complex.normSq ((√2 : ℂ)⁻¹) = 1 / 2 := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The probability of one string of outcomes of a check without faults.** -/
theorem tree_outcome (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) (v : (ι → F2) → ℂ) :
    ∑ m, nsq (slice ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).ideal
        (Check.tree U hU ends sign r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m) =
      (1 / 2) ^ ((r :: gs.map Prod.snd).toFinset.card + 1) *
        nsq (v + (∏ q ∈ (r :: gs.map Prod.snd).toFinset, if sign q = 0 then (1 : ℂ) else -1) •
          ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).measured *ᵥ v)) := by
  simp_rw [Check.tree_ideal_eq U hU ends sign r gs hl supp hsupp es hes hall hends htree v,
    nsq_smul]
  rw [← Finset.sum_mul]
  congr 1
  set n := (r :: gs.map Prod.snd).toFinset.card
  have h1 : ∀ m : ι ⊕ E → F2, Complex.normSq (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd,
      j ≠ Sum.inl q) → m j = 0 then (√2 : ℂ)⁻¹ *
        ∏ q ∈ (r :: gs.map Prod.snd).toFinset, projX (sign q) (m (Sum.inl q)) 0 else 0) =
      if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
        1 / 2 * (1 / 4) ^ n else 0 := by
    intro m
    split_ifs
    · rw [map_mul, map_prod, normSq_inv_sqrt_two]
      simp only [normSq_projX, Finset.prod_const]
      rfl
    · simp
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_vanish,
    nsmul_eq_mul]
  push_cast
  rw [pow_succ, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul]
  rw [show (1 / 2 : ℝ) ^ (2 * n) = ((1 / 2) ^ n) ^ 2 by ring]
  field_simp
  change (2 : ℝ) ^ n * (1 / 2) ^ n = 1
  rw [← mul_pow]
  norm_num

/-- The sign `∏_{q ∈ C} (-1)^{s q}` of a string of outcomes. -/
noncomputable def eps (C : Finset ι) (s : ι → F2) : ℂ := ∏ q ∈ C, if s q = 0 then (1 : ℂ) else -1

/-- The strings of outcomes on `C` (zero elsewhere) whose sign is `+1`: the accepted ones. -/
noncomputable def accSigns (C : Finset ι) : Finset (ι → F2) :=
  (Fintype.piFinset fun q => if q ∈ C then Finset.univ else {0}).filter fun s => eps C s = 1

omit [Fintype ι] in
theorem eps_flip (C : Finset ι) {r : ι} (hr : r ∈ C) (s : ι → F2) :
    eps C (Function.update s r (s r + 1)) = -eps C s := by
  unfold eps
  rw [← Finset.mul_prod_erase C _ hr, ← Finset.mul_prod_erase C _ hr, Function.update_self,
    Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]]
  rcases F2.eq_zero_or_eq_one (s r) with h | h <;> simp [h, show (1 : F2) + 1 = 0 from rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem eps_cases (C : Finset ι) (s : ι → F2) : eps C s = 1 ∨ eps C s = -1 := by
  classical
  unfold eps
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> split_ifs <;> simp [h]

theorem card_accSigns (C : Finset ι) {r : ι} (hr : r ∈ C) :
    (accSigns C).card = 2 ^ (C.card - 1) := by
  set P := Fintype.piFinset fun q => if q ∈ C then (Finset.univ : Finset F2) else {0} with hP
  have hcard : P.card = 2 ^ C.card := by
    rw [hP, Fintype.card_piFinset]
    have h2 : ∀ q, (if q ∈ C then (Finset.univ : Finset F2) else {0}).card =
        if q ∈ C then 2 else 1 := fun q => by split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun q _ => h2 q, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hflip : ∀ s ∈ P, Function.update s r (s r + 1) ∈ P := by
    intro s hs
    rw [hP, Fintype.mem_piFinset] at hs ⊢
    intro q
    by_cases hq : q = r
    · subst hq; simp [hr]
    · rw [Function.update_of_ne hq]; exact hs q
  have heps : ∀ s, eps C s = 1 ∨ eps C s = -1 := fun s => eps_cases C s
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun s => eps C s = 1)
  have hbij : (P.filter fun s => eps C s = 1).card = (P.filter fun s => ¬ eps C s = 1).card := by
    refine Finset.card_nbij' (fun s => Function.update s r (s r + 1))
      (fun s => Function.update s r (s r + 1)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ⊢
      refine ⟨hflip s hs.1, ?_⟩
      rw [eps_flip C hr, hs.2]
      norm_num
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ⊢
      refine ⟨hflip s hs.1, ?_⟩
      rw [eps_flip C hr]
      rcases heps s with h | h
      · exact absurd h hs.2
      · rw [h, neg_neg]
    · intro s _
      funext q
      by_cases hq : q = r
      · subst hq; simp [add_assoc, show (1 : F2) + 1 = 0 from rfl]
      · simp [Function.update_of_ne hq]
    · intro s _
      funext q
      by_cases hq : q = r
      · subst hq; simp [add_assoc, show (1 : F2) + 1 = 0 from rfl]
      · simp [Function.update_of_ne hq]
  have hpos : 0 < C.card := Finset.card_pos.2 ⟨r, hr⟩
  unfold accSigns
  rw [← hP]
  have : 2 ^ C.card = 2 * 2 ^ (C.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- **The probability that a check without faults accepts.** Summed over the accepted strings of
outcomes, the probability is `‖(v + M v) / 2‖²`. -/
theorem tree_accept (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) (v : (ι → F2) → ℂ) :
    ∑ s ∈ accSigns (r :: gs.map Prod.snd).toFinset,
      ∑ m, nsq (slice ((Check.tree U hU ends s r gs hl supp hsupp es hes hall).ideal
        (Check.tree U hU ends s r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m) =
      nsq ((1 / 2 : ℂ) • (v + (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).measured *ᵥ
        v)) := by
  set C := (r :: gs.map Prod.snd).toFinset with hC
  have hr : r ∈ C := List.mem_toFinset.2 List.mem_cons_self
  rw [Finset.sum_congr rfl fun s hs => tree_outcome U hU ends s r gs hl supp hsupp es hes hall
    hends htree v]
  have heps : ∀ s ∈ accSigns C, (∏ q ∈ C, if s q = 0 then (1 : ℂ) else -1) = 1 :=
    fun s hs => (Finset.mem_filter.1 hs).2
  rw [Finset.sum_congr rfl fun s hs => by rw [heps s hs, one_smul]]
  change ∑ s ∈ accSigns C, (1 / 2 : ℝ) ^ (C.card + 1) *
    nsq (v + (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).measured *ᵥ v) = _
  rw [Finset.sum_const, card_accSigns C hr, nsq_smul, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hpos : 0 < C.card := Finset.card_pos.2 ⟨r, hr⟩
  obtain ⟨n, hn⟩ : ∃ n, C.card = n + 1 := ⟨C.card - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  have : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq]
  rw [this]
  push_cast
  rw [pow_succ, pow_succ, show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]
  field_simp
  ring

/-- **A check without faults accepts an eigenvector of `M` with eigenvalue `+1` with certainty.** -/
theorem tree_accept_eig (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (ends : E → ι × ι) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) {v : (ι → F2) → ℂ}
    (hv : (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).measured *ᵥ v = v) :
    ∑ s ∈ accSigns (r :: gs.map Prod.snd).toFinset,
      ∑ m, nsq (slice ((Check.tree U hU ends s r gs hl supp hsupp es hes hall).ideal
        (Check.tree U hU ends s r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m) =
      nsq v := by
  rw [tree_accept U hU ends r gs hl supp hsupp es hes hall hends htree v, hv, ← two_smul ℂ v,
    smul_smul]
  norm_num

end

/-! ### Checks laid out from a template -/

section Gadget

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
  (L : Layout ι B) (t : Tmpl) (c : ℤ × ℤ) (ht : t.Valid) (htN : t.N ≤ L.NB)
  (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset ι) (hT : Fits L t c T)
  (R : ℕ)

/-- The check of a template with the readout string `s` (`VerifiedCat.gCheck` is `s = 0`). -/
noncomputable def gCheckS (s : ι ⊕ B → F2) : Check (ι ⊕ B) (Fin R × Fin t.P) :=
  Check.tree (Sum.elim U fun _ => 1) (by rintro (q | b) <;> simp [hU]) (gEnds L t c) s
    (lab L t c 0) (gGrow L t c) (gCat_nodup L t c ht htN) (gSupp T) (gSupp_mem L t c ht hT)
    (gridRounds R t.P).flatten (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten

omit [Fintype ι] [Fintype B] in
theorem gCheckS_zero : gCheckS L t c ht htN U hU T hT R 0 = gCheck L t c ht htN U hU T hT R := rfl

/-- **A check laid out from a template, without faults, accepts an eigenvector of what it measures
with eigenvalue `+1` with certainty**, summed over the accepted strings of outcomes of its
`t.N` cat qubits. -/
theorem gCheck_accept {v : (ι → F2) → ℂ}
    (hv : compress (κ := B) (gCheck L t c ht htN U hU T hT R).measured *ᵥ v = v) :
    ∑ s ∈ accSigns (lab L t c 0 :: (gGrow L t c).map Prod.snd).toFinset,
      ∑ m, nsq (slice ((gCheckS L t c ht htN U hU T hT R s).ideal
        (gCheckS L t c ht htN U hU T hT R s).circuit *ᵥ input (ext (κ := B) v)) m) =
      nsq (ext (κ := B) v) := by
  have htree : IsTreeFrom {lab L t c 0} (gGrow L t c) := by
    have h := isTreeFrom_of_par (lab L t c) (fun k => if k < t.N then t.par k else 0)
      (fun k hk => by split_ifs with h; exacts [ht.par_lt k h hk, hk]) (t.N - 1) 1 one_pos
      (by
        refine (lab_injOn L t c ht htN).mono fun k hk => ?_
        rw [Set.mem_Iio] at hk ⊢
        have := ht.pos
        omega)
    have h1 : (Finset.range 1).image (lab L t c) = {lab L t c 0} := by simp
    rw [h1] at h
    convert h using 1
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range'_1] at hk
    simp only [show k < t.N by omega, ↓reduceIte]
  refine tree_accept_eig _ _ _ _ _ _ _ _ _ _ _
    (fun e => ⟨mem_gCat L t c ht (ht.pa_lt _ e.2.isLt), mem_gCat L t c ht (ht.pb_lt _ e.2.isLt)⟩)
    htree ?_
  have h := gAny_onData L t c ht htN U hU T hT R v
  change (gCheck L t c ht htN U hU T hT R).measured *ᵥ ext v = ext
    (compress (gCheck L t c ht htN U hU T hT R).measured *ᵥ v) at h
  rw [hv] at h
  exact h

omit [Fintype ι] [Fintype B] in
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (n : ℕ)
    (hf : ∀ a, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left fun a _ => hf a, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_comm]

omit [Fintype ι] [Fintype B] in
/-- **The number of locations of a check laid out from a template**: `t.N` for the growth of the
cat, `4 R t.P` for the parities, `3 |T|` for the coupling and `t.N` for the readout. -/
theorem gCheck_length : (gCheck L t c ht htN U hU T hT R).circuit.length =
    2 * t.N + 4 * (R * t.P) + 3 * T.card := by
  rw [gCheck_circuit]
  have hcat : (lab L t c 0 :: (gGrow L t c).map Prod.snd).length = t.N := by
    rw [gCat_eq L t c ht, List.length_map, List.length_range']
  have hgrid : (gridRounds R t.P).flatten.length = R * t.P := by
    rw [gridRounds, List.length_flatten, List.map_map]
    rw [List.map_congr_left fun r _ => (show (List.length ∘ fun r : Fin R =>
      (List.finRange t.P).map fun i => (r, i)) r = t.P by simp), List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_finRange]
  have hfilt : ((lab L t c 0 :: (gGrow L t c).map Prod.snd).filter (· ∈ gSupp T)).length =
      T.card := by
    rw [← List.toFinset_card_of_nodup ((gCat_nodup L t c ht htN).filter _)]
    have : ((lab L t c 0 :: (gGrow L t c).map Prod.snd).filter (· ∈ gSupp T)).toFinset =
        gSupp T := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨gSupp_mem L t c ht hT x h, h⟩⟩
    rw [this, gSupp, Finset.card_map]
  simp only [List.length_append, List.length_cons, List.length_map]
  rw [length_flatMap_const _ _ 4 fun _ => rfl, length_flatMap_const _ _ 3 fun _ => rfl, hgrid,
    hfilt]
  simp only [List.length_cons, List.length_map] at hcat
  omega

end Gadget

end VerifiedCat
