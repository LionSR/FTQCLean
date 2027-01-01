/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.PastawskiYoshida

/-!
# Transversal gates of codes with a loss threshold

**Theorem** (Pastawski–Yoshida). Let `S` be a stabilizer code on `n` qubits, and suppose that a
random erasure in which every qubit is lost independently with probability `1/m` is
uncorrectable with probability less than `1/m`. Then every transversal logical gate of `S` is
at level `m - 1` of the logical Clifford hierarchy.

In particular, for a family of codes with a threshold `p_c` for loss (the failure probability at
any loss rate `p < p_c` tends to zero), transversal gates lie at level `⌈1/p_c⌉` of the hierarchy
for all large enough codes in the family.

## Proof

Color the qubits uniformly at random with `m` colors. Each color class is a random erasure of
rate `1/m`, so the expected number of uncorrectable classes is
`m · P_fail(1/m) < 1`; hence some coloring has all classes correctable. In counting form
(`BravyiKoenig.sum_card_bad_eq`):

  `∑_{c : ι → Fin m} #{j | c⁻¹(j) is bad} = m · ∑_{A bad} (m - 1)^(n - |A|)`,

since exactly `(m - 1)^(n - |A|)` colorings have `c⁻¹(j) = A`. A partition of the qubits into
`m` correctable sets puts every transversal logical gate at level `m - 1`
(`BravyiKoenig.logicalLevel_transversal_of_correctsErasure`).

## Main results

* `BravyiKoenig.exists_coloring_of_card_lt`: the probabilistic method in counting form.
* `BravyiKoenig.erasureFailProb`: the failure probability of a random erasure of rate `p`.
* `BravyiKoenig.logicalLevel_transversal_of_erasureFailProb`: the theorem.

Source: F. Pastawski and B. Yoshida, *Fault-tolerant logical gates in quantum error-correcting
codes*, Phys. Rev. A 91, 012305 (2015), arXiv:1408.1720, Theorem 3.
-/

open Finset Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Counting colorings -/

/-- The color class `c⁻¹(j)` of a coloring. -/
def colorClass {m : ℕ} (c : ι → Fin m) (j : Fin m) : Finset ι := Finset.univ.filter fun i => c i = j

/-- The colorings whose color class `j` is the set `A`. -/
theorem card_colorings_class_eq {m : ℕ} (j : Fin m) (A : Finset ι) :
    (Finset.univ.filter fun c : ι → Fin m => colorClass c j = A).card =
      (m - 1) ^ (Fintype.card ι - A.card) := by
  have h : (Finset.univ.filter fun c : ι → Fin m => colorClass c j = A) =
      Fintype.piFinset fun i => if i ∈ A then {j} else Finset.univ.erase j := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : c i = j
      · simp [colorClass, hi]
      · simp [colorClass, hi]
    · intro hc
      ext i
      have := hc i
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ A
      · simp only [hi, ite_true, Finset.mem_singleton] at this
        simp [this, hi]
      · simp only [hi, ite_false, Finset.mem_erase, Finset.mem_univ, and_true] at this
        simp [this, hi]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hc : (Finset.univ.filter fun i => i ∉ A) = Aᶜ := by
    ext i
    simp
  rw [hc, Finset.card_compl]

/-- **Double counting.** The total number of bad color classes over all colorings. -/
theorem sum_card_bad_eq {m : ℕ} (bad : Finset ι → Prop) [DecidablePred bad] :
    ∑ c : ι → Fin m, (Finset.univ.filter fun j => bad (colorClass c j)).card =
      m * ∑ A ∈ Finset.univ.filter bad, (m - 1) ^ (Fintype.card ι - A.card) := by
  calc ∑ c : ι → Fin m, (Finset.univ.filter fun j => bad (colorClass c j)).card
      = ∑ c : ι → Fin m, ∑ j : Fin m, if bad (colorClass c j) then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ j : Fin m, ∑ c : ι → Fin m, if bad (colorClass c j) then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _j : Fin m, ∑ A ∈ Finset.univ.filter bad, (m - 1) ^ (Fintype.card ι - A.card) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter]
        rw [Finset.card_eq_sum_card_fiberwise (f := fun c => colorClass c j)
          (t := Finset.univ.filter bad) (fun c hc => by
            simpa using (Finset.mem_filter.mp hc).2)]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← card_colorings_class_eq j A, Finset.filter_filter]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨h ▸ (Finset.mem_filter.mp hA).2, h⟩
    _ = m * ∑ A ∈ Finset.univ.filter bad, (m - 1) ^ (Fintype.card ι - A.card) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [DecidableEq ι] in
/-- **The probabilistic method.** If `m ∑_{A bad} (m - 1)^(n - |A|) < m^n`, some coloring with
`m` colors has no bad color class. -/
theorem exists_coloring_of_card_lt {m : ℕ} (bad : Finset ι → Prop) [DecidablePred bad]
    (h : m * ∑ A ∈ Finset.univ.filter bad, (m - 1) ^ (Fintype.card ι - A.card) <
      m ^ Fintype.card ι) :
    ∃ c : ι → Fin m, ∀ j, ¬ bad (colorClass c j) := by
  classical
  by_contra hc
  push Not at hc
  rw [← sum_card_bad_eq] at h
  have hge : ∑ _c : ι → Fin m, 1 ≤
      ∑ c : ι → Fin m, (Finset.univ.filter fun j => bad (colorClass c j)).card := by
    refine Finset.sum_le_sum fun c _ => ?_
    obtain ⟨j, hj⟩ := hc c
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    mul_one] at hge
  omega

/-! ### Erasure failure probability -/

open scoped Classical in
/-- The probability that a random erasure, losing each qubit independently with probability
`p`, is not correctable. -/
noncomputable def erasureFailProb (S : StabCode ι) (p : ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.filter fun A : Finset ι => ¬ S.CorrectsErasure A,
    p ^ A.card * (1 - p) ^ (Fintype.card ι - A.card)

omit [DecidableEq ι] in
open scoped Classical in
theorem erasureFailProb_inv {S : StabCode ι} {m : ℕ} (hm : 1 ≤ m) :
    erasureFailProb S (1 / m) =
      (∑ A ∈ Finset.univ.filter fun A : Finset ι => ¬ S.CorrectsErasure A,
        ((m - 1) ^ (Fintype.card ι - A.card) : ℕ)) / (m : ℝ) ^ Fintype.card ι := by
  rw [erasureFailProb, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hA : A.card ≤ Fintype.card ι := Finset.card_le_univ A
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) - 1 / m = ((m - 1 : ℕ) : ℝ) / m := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp
  rw [h1, div_pow, div_pow, one_pow, Nat.cast_pow]
  rw [show (m : ℝ) ^ Fintype.card ι = (m : ℝ) ^ A.card * (m : ℝ) ^ (Fintype.card ι - A.card) by
    rw [← pow_add, Nat.add_sub_cancel' hA]]
  field_simp

variable {S : StabCode ι}

omit [DecidableEq ι] in
open scoped Classical in
/-- If the erasure failure probability at rate `1/m` is less than `1/m`, the qubits can be
partitioned into `m` correctable sets. -/
theorem exists_coloring_of_erasureFailProb {m : ℕ} (hm : 1 ≤ m)
    (hfail : erasureFailProb S (1 / m) < 1 / m) :
    ∃ c : ι → Fin m, ∀ j, S.CorrectsErasure (colorClass c j) := by
  have h := exists_coloring_of_card_lt (m := m) (fun A => ¬ S.CorrectsErasure A) ?_
  · obtain ⟨c, hc⟩ := h
    exact ⟨c, fun j => not_not.mp (hc j)⟩
  rw [erasureFailProb_inv hm] at hfail
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (0 : ℝ) < (m : ℝ) ^ Fintype.card ι := by positivity
  rw [div_lt_div_iff₀ hpow hm', one_mul] at hfail
  have : (∑ A ∈ Finset.univ.filter fun A : Finset ι => ¬ S.CorrectsErasure A,
      (m - 1) ^ (Fintype.card ι - A.card)) * m < m ^ Fintype.card ι := by
    exact_mod_cast hfail
  rwa [mul_comm] at this

/-- **Pastawski–Yoshida.** If a random erasure of rate `1/m` fails with probability less than
`1/m`, every transversal logical gate of the stabilizer code is at level `m - 1` of the logical
Clifford hierarchy. -/
theorem logicalLevel_transversal_of_erasureFailProb {u : ι → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i * (u i)ᴴ = 1) (hu' : ∀ i, (u i)ᴴ * u i = 1)
    (hUl : IsLogical S.codeSpace (Matrix.piKron u)) {m : ℕ} (hm : 1 ≤ m)
    (hfail : erasureFailProb S (1 / m) < 1 / m) :
    LogicalLevel S.codeSpace (logicalPaulis S) (m - 1) (Matrix.piKron u) := by
  obtain ⟨c, hc⟩ := exists_coloring_of_erasureFailProb hm hfail
  set Rs : List (Finset ι) :=
    (List.finRange m).filterMap fun j => if j.val + 1 < m then some (colorClass c j) else none
  have hlen : Rs.length = m - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Rs, List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
      List.length_append]
    simp
  have hRs : ∀ R ∈ Rs, S.CorrectsErasure R := by
    intro R hR
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hR
    split_ifs at hj with h
    cases hj
    exact hc j
  have hrest : S.CorrectsErasure (removeAll Finset.univ Rs) := by
    have hlast := hc ⟨m - 1, by omega⟩
    rw [StabCode.correctsErasure_iff] at hlast ⊢
    refine fun P hP hPU => hlast P hP (hPU.trans fun i hi => ?_)
    rw [mem_removeAll] at hi
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne
    have hlt : (c i).val + 1 < m := by
      have := (c i).isLt
      have : (c i).val ≠ m - 1 := fun h => hne (Fin.ext h)
      omega
    refine hi.2 (colorClass c (c i)) (List.mem_filterMap.mpr ⟨c i, List.mem_finRange _, ?_⟩) ?_
    · simp [hlt]
    · simp [colorClass]
  have := logicalLevel_transversal_of_correctsErasure hu hu' hUl Rs hRs hrest
  rwa [hlen] at this

end BravyiKoenig
