/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.CutFault
import FTQCLean.FT.Magic.Cultivation.AcceptRound

/-!
# The comb check of `M` has fault distance at most `R + 1`

The cat of the check of `M` (`VerifiedCat.combTmpl`) grows along a path: everything after the
connector of the first comb is grown from it. A fault on the CNOT gate that starts this connector
flips all of it; in every round exactly one parity, the second parity of that connector, joins a cat
qubit before the cut to one after it; one fault on its measurement in each of the `R` rounds hides
the flip. With these `R + 1` faults the check applies `U X U†` to the data qubits of the rows `4 j`,
`j ≥ 1`, on one branch of the cat and to those of the row `0` on the other
(`VerifiedCat.comb_cut`): on an eigenvector of `M` it leaves `U X U†` on the data qubits off the
row `0`, a nonempty proper set.

The bound concerns the check of `M` alone, in the sense of the charges. At the level of the
projection onto the code this error is harmless: it flips the `Z` check of the square `(1, 0)`
(`VerifiedCat.comb_cut_detected`), and every cut of a tree with its masks leaves a multiple of the
magic state (`VerifiedCat.tree_cut_harmless`).

## Main statements

* `VerifiedCat.comb_cut`.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

variable {k : ℕ}

/-- The parents after the cut are after the cut. -/
theorem cParB_cut {j l : ℕ} (hl : l < cNr k) (h : 24 * k + 10 < j * cNr k + l) :
    24 * k + 10 ≤ (cParB k j l).1 * cNr k + (cParB k j l).2 := by
  change l < 24 * k + 16 at hl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [zero_mul, zero_add] at h ⊢
    unfold cParB
    split_ifs <;> dsimp only <;> omega
  · have hNr : cNr k ≤ j * cNr k := Nat.le_mul_of_pos_left _ hj
    have e : cNr k = 24 * k + 16 := rfl
    unfold cParB
    split_ifs <;> dsimp only <;> omega

/-- Exactly one parity a round joins the two sides of the cut. -/
theorem cut_cross {j i : ℕ} (hi : i < cPr k) :
    ((if 24 * k + 10 ≤ (cPAB k j i).1 * cNr k + (cPAB k j i).2 then (1 : F2) else 0) +
      if 24 * k + 10 ≤ (cPBB k j i).1 * cNr k + (cPBB k j i).2 then 1 else 0) =
      if j = 0 ∧ i = 8 * k + 3 then 1 else 0 := by
  change i < 8 * k + 5 at hi
  have e : cNr k = 24 * k + 16 := rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold cPAB cPBB
    split_ifs <;> dsimp only at * <;> first | rfl | (exfalso; omega)
  · have hA : 24 * k + 10 ≤ (cPAB k j i).1 * cNr k + (cPAB k j i).2 := by
      rw [cPAB_fst]
      have := Nat.le_mul_of_pos_left (cNr k) hj
      omega
    have hB : 24 * k + 10 ≤ (cPBB k j i).1 * cNr k + (cPBB k j i).2 := by
      have h1 : j ≤ (cPBB k j i).1 := by unfold cPBB; split_ifs <;> dsimp only <;> omega
      have := Nat.le_mul_of_pos_left (cNr k) (lt_of_lt_of_le hj h1)
      omega
    simp only [hA, hB, ↓reduceIte, show ¬ (j = 0 ∧ i = 8 * k + 3) by omega]
    rfl

section Cut

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitOctagonCut (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

variable (k)

/-- The cat qubits after the cut: those of the comb from the start of the first connector on. -/
noncomputable def cutSet : Finset (Qubit k ⊕ Fin (octNB k)) :=
  (Finset.Ico (24 * k + 10) (combTmpl k).N).image (lab (octLayout k) (combTmpl k) 0)

variable {k}

theorem ind_cutSet {n : ℕ} (hn : n < (combTmpl k).N) :
    F2.indicator (cutSet k) (lab (octLayout k) (combTmpl k) 0 n) = if 24 * k + 10 ≤ n then 1 else 0
        := by
  unfold F2.indicator cutSet
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨n', hn', h'⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Ico] at hn'
    have := lab_injOn (octLayout k) (combTmpl k) 0 combTmpl_valid combTmpl_N_le
      (Set.mem_Iio.2 hn'.2) (Set.mem_Iio.2 hn) h'
    omega
  · intro h
    exact Finset.mem_image.2 ⟨n, Finset.mem_Ico.2 ⟨h, hn⟩, rfl⟩

theorem combTmpl_par_cut : (combTmpl k).par (24 * k + 10) = 0 := by
  have hl : 24 * k + 10 < cNr k := by simp only [cNr]; omega
  have := combTmpl_par (k := k) (j := 0) hl
  rw [zero_mul, zero_add] at this
  rw [this]
  have h1 : ¬ 24 * k + 10 < 16 * k + 7 := by omega
  simp [cParB, h1]

theorem combTmpl_N_gt : 24 * k + 10 < (combTmpl k).N := by
  change 24 * k + 10 < (2 * k + 1) * (24 * k + 16)
  nlinarith

/-- **Every data qubit off the row `0` is after the cut, and every data qubit on it before.** -/
theorem mem_cutSet (q : Qubit k) : Sum.inl q ∈ cutSet k ↔ (octPos q).2 ≠ 0 := by
  have e : cNr k = 24 * k + 16 := rfl
  constructor
  · intro h
    obtain ⟨n, hn, hq⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Ico] at hn
    obtain ⟨o, ho, hdq⟩ := lab_eq_inl _ _ _ hq
    obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hn.2
    rw [combTmpl_sl hl] at ho
    unfold catSlot at ho
    split_ifs at ho with h1
    obtain rfl := Option.some.inj ho
    change octPos q = 0 + _ at hdq
    rw [zero_add] at hdq
    rw [hdq]
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Nat.cast_eq_zero, false_or]
    rintro rfl
    simp only [zero_mul, zero_add] at hn
    omega
  · intro h
    obtain ⟨i, hi, j, hj, hq⟩ := octPos_range q
    have hj0 : j ≠ 0 := by rintro rfl; simp [hq] at h
    have hl : 16 * k + 7 + i < cNr k := by omega
    refine Finset.mem_image.2 ⟨j * cNr k + (16 * k + 7 + i), Finset.mem_Ico.2 ⟨?_,
      enc_lt_mul hl hj⟩, ?_⟩
    · have := Nat.le_mul_of_pos_left (cNr k) (Nat.pos_of_ne_zero hj0)
      omega
    · refine lab_of_dpos _ _ _ (o := octPos q) ?_ (by simp [octLayout])
      rw [combTmpl_sl hl, hq]
      simp only [catSlot, show 16 * k + 7 ≤ 16 * k + 7 + i ∧ 16 * k + 7 + i < 24 * k + 10 by omega,
        and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      push_cast
      ring


local notation "Lk" => octLayout k
local notation "Tk" => combTmpl k

/-- **The comb check of `M` has fault distance at most `R + 1`.** For `k ≥ 1` and any number `R` of
rounds of parities, there is a run of the check of `M` with `R + 1` faulty locations (a flip after
the CNOT gate that starts the first connector, and in each round a flip before the measurement of
the parity that crosses the cut) such that, for every outcome, the data `v` are left in a multiple
of `E₀ v + E₁ v`, where `E₀` applies `U X U†` to the data qubits after the cut, those off the row
`0`
(`VerifiedCat.mem_cutSet`), and `E₁` to those on it. The multiple is nonzero for the outcome `0`.
On an eigenvector of `M` with eigenvalue `+1` this is `2 E₀ v`. -/
theorem comb_cut (hk : 1 ≤ k) (D : Finset (Qubit k)) (R : ℕ) :
    ∃ K, (combCheck k D R).Run (combCheck k D R).circuit (R + 1) K ∧
      ∃ a : ((Qubit k ⊕ Fin (octNB k)) ⊕ (Fin R × Fin (Tk).P) → F2) → ℂ, a 0 ≠ 0 ∧
        ∀ v m, slice (K *ᵥ input v) m = a m •
          (prodOn (gSupp Finset.univ) (fun q => Sum.elim (patGate D) (fun _ => 1) q *
              xpow (F2.indicator (cutSet k) q) * (Sum.elim (patGate D) (fun _ => 1) q)ᴴ) *ᵥ v +
            prodOn (gSupp Finset.univ) (fun q => Sum.elim (patGate D) (fun _ => 1) q *
              xpow (1 + F2.indicator (cutSet k) q) * (Sum.elim (patGate D) (fun _ => 1) q)ᴴ) *ᵥ v)
                  := by
  have ht := combTmpl_valid (k := k)
  have htN := combTmpl_N_le (k := k)
  have hn₀N : 24 * k + 10 < (Tk).N := combTmpl_N_gt
  set pq₀ := (lab Lk Tk 0 0, lab Lk Tk 0 (24 * k + 10)) with hpq₀
  have hpar : ∀ n, 0 < n → n < (Tk).N → (Tk).par n < n := fun n h0 hn => ht.par_lt n hn h0
  have hmem : pq₀ ∈ gGrow Lk Tk 0 := by
    refine List.mem_map.2 ⟨24 * k + 10, List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩
    rw [hpq₀, show (Tk).par (24 * k + 10) = 0 from combTmpl_par_cut]
  have hS : ∀ pq ∈ gGrow Lk Tk 0, F2.indicator (cutSet k) pq.2 =
      F2.indicator (cutSet k) pq.1 + if pq = pq₀ then 1 else 0 := by
    intro pq hpq
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hpq
    rw [List.mem_range'_1] at hn
    have hnN : n < (Tk).N := by omega
    have hp := hpar n (by omega) hnN
    rw [ind_cutSet hnN, ind_cutSet (hp.trans hnN)]
    have heq : ((lab Lk Tk 0 ((Tk).par n), lab Lk Tk 0 n) = pq₀) ↔ n = 24 * k + 10 := by
      constructor
      · intro h
        have := congrArg Prod.snd h
        exact lab_injOn Lk Tk 0 ht htN (Set.mem_Iio.2 hnN) (Set.mem_Iio.2 hn₀N) this
      · rintro rfl
        rw [hpq₀, show (Tk).par (24 * k + 10) = 0 from combTmpl_par_cut]
    simp only [heq]
    rcases lt_trichotomy n (24 * k + 10) with h | h | h
    · simp only [show ¬ 24 * k + 10 ≤ n by omega, show ¬ 24 * k + 10 ≤ (Tk).par n by omega,
        show n ≠ 24 * k + 10 by omega, ↓reduceIte, add_zero]
    · subst h
      rw [show (Tk).par (24 * k + 10) = 0 from combTmpl_par_cut]
      simp only [le_refl, ↓reduceIte, show ¬ 24 * k + 10 ≤ 0 by omega, zero_add]
    · have hc : 24 * k + 10 ≤ (Tk).par n := by
        obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hnN
        rw [combTmpl_par hl]
        exact cParB_cut hl h
      simp only [show 24 * k + 10 ≤ n by omega, hc, show n ≠ 24 * k + 10 by omega,
        ↓reduceIte, add_zero]
  have hr : lab Lk Tk 0 0 ∉ cutSet k := by
    intro h
    have := ind_cutSet (k := k) (n := 0) (by have := hn₀N; omega)
    simp only [F2.indicator, h, ↓reduceIte, show ¬ 24 * k + 10 ≤ 0 by omega] at this
    exact absurd this (by decide)
  have hP : 8 * k + 3 < (Tk).P := by
    change 8 * k + 3 < (2 * k + 1) * (8 * k + 5) - 3
    have : 16 * k + 10 ≤ (2 * k + 1) * (8 * k + 5) := by nlinarith
    omega
  set X : Finset (Fin R × Fin (Tk).P) := Finset.univ.filter fun e => e.2.val = 8 * k + 3 with hX
  have hXc : X.card = R := by
    have : X = (Finset.univ : Finset (Fin R)) ×ˢ {⟨8 * k + 3, hP⟩} := by
      ext e
      simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Fin.ext_iff]
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
      mul_one]
  have hXind : ∀ e : Fin R × Fin (Tk).P, (if e ∈ X then (1 : F2) else 0) =
      F2.indicator (cutSet k) (gEnds Lk Tk 0 e).1 + F2.indicator (cutSet k)
          (gEnds Lk Tk 0 e).2 := by
    intro e
    simp only [gEnds]
    rw [ind_cutSet (ht.pa_lt _ e.2.isLt), ind_cutSet (ht.pb_lt _ e.2.isLt)]
    obtain ⟨j, i, hi, hp, -, -⟩ := combP_dec e.2.isLt
    rw [hp, combTmpl_pa hi, combTmpl_pb hi, cut_cross hi]
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, hp]
    congr 1
    apply propext
    constructor
    · intro h
      have : j * cPr k + i < 1 * cPr k := by rw [h, one_mul]; change _ < 8 * k + 5; omega
      have hj : j = 0 := by
        by_contra hj
        have := Nat.le_mul_of_pos_left (cPr k) (Nat.pos_of_ne_zero hj)
        omega
      subst hj
      simp only [zero_mul, zero_add] at h
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have hends : ∀ e : Fin R × Fin (Tk).P, (gEnds Lk Tk 0 e).1 ∈ lab Lk Tk 0 0 :: (gGrow Lk Tk 0).map
      Prod.snd ∧ (gEnds Lk Tk 0 e).2 ∈ lab Lk Tk 0 0 :: (gGrow Lk Tk 0).map Prod.snd :=
    fun e => ⟨mem_gCat Lk Tk 0 ht (ht.pa_lt _ e.2.isLt), mem_gCat Lk Tk 0 ht (ht.pb_lt _ e.2.isLt)⟩
  refine ⟨(combCheck k D R).faulty (cutFaults pq₀ X) (combCheck k D R).circuit, ?_, ?_⟩
  · have h := Check.tree_cut_run (Sum.elim (patGate D) fun _ => 1)
      (by rintro (q | b) <;> simp [patGate_unitary D]) (gEnds Lk Tk 0) (lab Lk Tk 0 0)
      (gGrow Lk Tk 0)
      (gCat_nodup Lk Tk 0 ht htN) (gSupp Finset.univ) (gSupp_mem Lk Tk 0 ht combFits)
      (gridRounds R (Tk).P).flatten (nodup_gridRounds_flatten _ _) mem_gridRounds_flatten pq₀ hmem X
    rw [show R + 1 = 1 + X.card by omega]
    exact h
  · refine ⟨fun m => if ∀ j, (∀ q ∈ lab Lk Tk 0 0 :: (gGrow Lk Tk 0).map Prod.snd,
        j ≠ Sum.inl q) → m j = 0 then (√2 : ℂ)⁻¹ * (2⁻¹) ^
          (lab Lk Tk 0 0 :: (gGrow Lk Tk 0).map Prod.snd).toFinset.card else 0, ?_, fun v m => ?_⟩
    · simp only [Pi.zero_apply, implies_true, ↓reduceIte, ne_eq, mul_eq_zero, inv_eq_zero,
        Complex.ofReal_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, or_false]
      positivity
    · have h := Check.tree_cut_state (Sum.elim (patGate D) fun _ => 1)
        (by rintro (q | b) <;> simp [patGate_unitary D]) (gEnds Lk Tk 0) (lab Lk Tk 0 0)
        (gGrow Lk Tk 0) (gCat_nodup Lk Tk 0 ht htN) (gSupp Finset.univ)
        (gSupp_mem Lk Tk 0 ht combFits) (gridRounds R (Tk).P).flatten (nodup_gridRounds_flatten _ _)
        mem_gridRounds_flatten hends (gTree Lk Tk 0 ht htN) (cutSet k) pq₀ hS hr X hXind v m
      convert h using 3
      rfl

end Cut

end VerifiedCat
