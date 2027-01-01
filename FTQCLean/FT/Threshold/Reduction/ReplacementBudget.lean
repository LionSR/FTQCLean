/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Error accounting for replacement words

A noiseless gate-set translation and the physical noise in its padded
replacement word contribute additively. The algebra of operators need
not be commutative. Applying the estimates to channels requires a
common normed algebra with the relevant contractivity (for example,
after padding all maps to the same system).
-/

namespace FTQCLean.ReplacementBudget

variable {E : Type} [NormedRing E] [NormOneClass E]

theorem norm_prod_le_one (word : List E) (hw : ∀ a ∈ word, ‖a‖ ≤ 1) :
    ‖word.prod‖ ≤ 1 := by
  induction word with
  | nil => simp
  | cons a w ih =>
      rw [List.prod_cons]
      calc
        ‖a * w.prod‖ ≤ ‖a‖ * ‖w.prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hw a List.mem_cons_self)
          (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _

/-- A noncommutative hybrid bound with possibly nonuniform position-wise
errors. Both lists are carried by a list of pairs, so length mismatch or
an uncharged extra physical position is impossible at this boundary. -/
theorem norm_prod_sub_le_sum (word : List (E × E))
    (hf : ∀ a ∈ word, ‖a.1‖ ≤ 1) (hs : ∀ a ∈ word, ‖a.2‖ ≤ 1) :
    ‖(word.map Prod.fst).prod - (word.map Prod.snd).prod‖ ≤
      (word.map fun a => ‖a.1 - a.2‖).sum := by
  induction word with
  | nil => simp
  | cons a w ih =>
      have hf' : ∀ p ∈ w, ‖p.1‖ ≤ 1 := fun p hp => hf p (List.mem_cons_of_mem _ hp)
      have hs' : ∀ p ∈ w, ‖p.2‖ ≤ 1 := fun p hp => hs p (List.mem_cons_of_mem _ hp)
      let x := (w.map Prod.fst).prod
      let y := (w.map Prod.snd).prod
      have hy : ‖y‖ ≤ 1 :=
        norm_prod_le_one _ (fun b hb => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
          exact hs' p hp)
      have hsplit : a.1 * x - a.2 * y = a.1 * (x - y) + (a.1 - a.2) * y := by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]
      change ‖a.1 * x - a.2 * y‖ ≤ ‖a.1 - a.2‖ + _
      rw [hsplit]
      calc
        _ ≤ ‖a.1‖ * ‖x - y‖ + ‖a.1 - a.2‖ * ‖y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * (w.map fun p => ‖p.1 - p.2‖).sum + ‖a.1 - a.2‖ * 1 :=
          add_le_add (mul_le_mul (hf a List.mem_cons_self) (ih hf' hs')
            (norm_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [one_mul, mul_one, add_comm]; rfl

/-- Every primitive step in the word participates in the error bound,
including a padded or idle step if it is in the word. -/
theorem norm_prod_sub_le_length_mul (word : List (E × E)) {η : ℝ}
    (hf : ∀ a ∈ word, ‖a.1‖ ≤ 1) (hs : ∀ a ∈ word, ‖a.2‖ ≤ 1)
    (hη : ∀ a ∈ word, ‖a.1 - a.2‖ ≤ η) :
    ‖(word.map Prod.fst).prod - (word.map Prod.snd).prod‖ ≤ word.length * η := by
  apply (norm_prod_sub_le_sum word hf hs).trans
  induction word with
  | nil => simp
  | cons a w ih =>
      have ht := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
        (fun p hp => hs p (List.mem_cons_of_mem _ hp))
        (fun p hp => hη p (List.mem_cons_of_mem _ hp))
      calc
        _ ≤ η + w.length * η := add_le_add (hη a List.mem_cons_self) ht
        _ = _ := by simp [Nat.cast_add, add_mul, add_comm]

/-- The gate-set translation error of the ideal word adds to the
physical error along that same word. Nothing here assumes invertibility
of the word or persistence of the garbage registers. -/
theorem replacement_error (gate : E) (word : List (E × E)) {μ η : ℝ}
    (happrox : ‖(word.map Prod.snd).prod - gate‖ ≤ μ)
    (hf : ∀ a ∈ word, ‖a.1‖ ≤ 1) (hs : ∀ a ∈ word, ‖a.2‖ ≤ 1)
    (hη : ∀ a ∈ word, ‖a.1 - a.2‖ ≤ η) :
    ‖(word.map Prod.fst).prod - gate‖ ≤ μ + word.length * η := by
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (word.map Prod.fst).prod (word.map Prod.snd).prod gate
  exact hh.trans ((add_le_add (norm_prod_sub_le_length_mul word hf hs hη) happrox).trans_eq
    (add_comm _ _))

/-- If every replacement has length at most `budget`, a common
physical error budget suffices for the translated location alphabet. -/
theorem uniform_replacement_error {Gate : Type}
    (ideal : Gate → E) (words : Gate → List (E × E)) {budget : Nat} {μ η τ : ℝ}
    (hη₀ : 0 ≤ η) (hbudget : μ + budget * η ≤ τ)
    (hlength : ∀ g, (words g).length ≤ budget)
    (happrox : ∀ g, ‖((words g).map Prod.snd).prod - ideal g‖ ≤ μ)
    (hf : ∀ g a, a ∈ words g → ‖a.1‖ ≤ 1)
    (hs : ∀ g a, a ∈ words g → ‖a.2‖ ≤ 1)
    (hη : ∀ g a, a ∈ words g → ‖a.1 - a.2‖ ≤ η) (g : Gate) :
    ‖((words g).map Prod.fst).prod - ideal g‖ ≤ τ := by
  have hlen : ((words g).length : ℝ) ≤ budget := by exact_mod_cast hlength g
  exact (replacement_error (ideal g) (words g) (happrox g) (hf g) (hs g) (hη g)).trans <|
    (add_le_add_right (mul_le_mul_of_nonneg_right hlen hη₀) μ).trans
      hbudget

/-- The two projections really are the padded ideal and physical words.
An unpaired wait or primitive cannot disappear by truncation of `zip`. -/
theorem effective_budget_paired (gate : E) (idealWord physicalWord : List E)
    {μ η : ℝ} (hlen : physicalWord.length = idealWord.length)
    (happrox : ‖idealWord.prod - gate‖ ≤ μ)
    (hf : ∀ a ∈ physicalWord, ‖a‖ ≤ 1) (hs : ∀ a ∈ idealWord, ‖a‖ ≤ 1)
    (hη : ∀ a ∈ physicalWord.zip idealWord, ‖a.1 - a.2‖ ≤ η) :
    ‖physicalWord.prod - gate‖ ≤ μ + physicalWord.length * η := by
  let pairs := physicalWord.zip idealWord
  have hf' : pairs.map Prod.fst = physicalWord := List.map_fst_zip hlen.le
  have hs' : pairs.map Prod.snd = idealWord := List.map_snd_zip hlen.ge
  have hl : pairs.length = physicalWord.length := by simp [pairs, hlen]
  have h : ‖(pairs.map Prod.fst).prod - gate‖ ≤ μ + pairs.length * η := by
    refine replacement_error gate pairs (by simpa only [hs'] using happrox) ?_ ?_ hη
    · intro a ha
      apply hf
      rw [← hf']
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · intro a ha
      apply hs
      rw [← hs']
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  simpa only [hf', hl] using h

/-- A finite logical alphabet has a uniform positive physical noise
budget once a noiseless approximating word has been chosen for each
gate. This uses no uniformity assumption on word lengths beyond
finiteness of the alphabet. It is not a Solovay–Kitaev bound for a
varying requested approximation accuracy. -/
theorem exists_uniform_physical_budget {Gate : Type} [Finite Gate]
    (ideal : Gate → E) (words : Gate → List E) {μ τ : ℝ} (hμτ : μ < τ)
    (happrox : ∀ g, ‖(words g).prod - ideal g‖ ≤ μ)
    (hcontract : ∀ g a, a ∈ words g → ‖a‖ ≤ 1) :
    ∃ η > 0, ∀ (g : Gate) (physical : List E),
      physical.length = (words g).length →
      (∀ a ∈ physical, ‖a‖ ≤ 1) →
      (∀ a ∈ physical.zip (words g), ‖a.1 - a.2‖ ≤ η) →
      ‖physical.prod - ideal g‖ ≤ τ := by
  classical
  let _ := Fintype.ofFinite Gate
  let size : Nat := Finset.univ.sup (fun g : Gate => (words g).length)
  let η : ℝ := (τ - μ) / (size + 1 : ℝ)
  have hden : 0 < (size + 1 : ℝ) := by positivity
  have hη : 0 < η := div_pos (sub_pos.mpr hμτ) hden
  refine ⟨η, hη, ?_⟩
  intro g physical hlen hf hnoise
  have hsize : (words g).length ≤ size := Finset.le_sup (f := fun g => (words g).length)
    (Finset.mem_univ g)
  have hℝ : (physical.length : ℝ) ≤ size + 1 := by
    rw [hlen]
    have h : ((words g).length : ℝ) ≤ size := by exact_mod_cast hsize
    linarith
  calc
    _ ≤ μ + physical.length * η :=
      effective_budget_paired (ideal g) (words g) physical hlen (happrox g)
        hf (hcontract g) hnoise
    _ ≤ μ + (size + 1 : ℝ) * η :=
      add_le_add_right (mul_le_mul_of_nonneg_right hℝ hη.le) μ
    _ = τ := by
      dsimp [η]
      rw [mul_div_cancel₀ _ (ne_of_gt hden)]
      ring

/-- The execution of a list of replacement words, in the same product
order as the logical schedule. -/
def concatenate (schedule : List (List E)) : List E := schedule.flatten

omit [NormOneClass E] in
theorem prod_concatenate (schedule : List (List E)) :
    (concatenate schedule).prod = (schedule.map List.prod).prod := by
  induction schedule with
  | nil => rfl
  | cons w ws ih =>
      change (w ++ concatenate ws).prod = w.prod * (ws.map List.prod).prod
      rw [List.prod_append, ih]

omit [NormedRing E] [NormOneClass E] in
theorem length_concatenate (schedule : List (List E)) :
    (concatenate schedule).length = (schedule.map List.length).sum := by
  induction schedule with
  | nil => rfl
  | cons w ws ih =>
      change (w ++ concatenate ws).length = w.length + (ws.map List.length).sum
      rw [List.length_append, ih]

omit [NormedRing E] [NormOneClass E] in
/-- A bound on the number of primitive locations after replacement,
where the physical words include all the charged padding. -/
theorem length_concatenate_le (schedule : List (List E)) {budget : Nat}
    (h : ∀ w ∈ schedule, w.length ≤ budget) :
    (concatenate schedule).length ≤ schedule.length * budget := by
  rw [length_concatenate]
  induction schedule with
  | nil => simp
  | cons w ws ih =>
      have hw : w.length ≤ budget := h w List.mem_cons_self
      have hws := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      calc
        _ ≤ budget + ws.length * budget := Nat.add_le_add hw hws
        _ = _ := by simp [Nat.add_mul, Nat.add_comm]

private theorem sum_position_budgets {A : Type} (schedule : List A) (cost : A → ℝ)
    (locations : A → Nat) (μ η : ℝ)
    (h : ∀ a ∈ schedule, cost a ≤ μ + locations a * η) :
    (schedule.map cost).sum ≤ schedule.length * μ + (schedule.map locations).sum * η := by
  induction schedule with
  | nil => simp
  | cons a rest ih =>
      have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul] at hr ⊢
      linarith [h a List.mem_cons_self]

/-- Error of a physically concatenated schedule, with an explicit
aggregate of nominal approximation and physical locations. Each member
is a logical factor, its replacement word, and no other data. -/
theorem schedule_error (schedule : List (E × List (E × E))) {μ η : ℝ}
    (hideal : ∀ a ∈ schedule, ‖a.1‖ ≤ 1)
    (happrox : ∀ a ∈ schedule, ‖(a.2.map Prod.snd).prod - a.1‖ ≤ μ)
    (hf : ∀ a ∈ schedule, ∀ b ∈ a.2, ‖b.1‖ ≤ 1)
    (hs : ∀ a ∈ schedule, ∀ b ∈ a.2, ‖b.2‖ ≤ 1)
    (hη : ∀ a ∈ schedule, ∀ b ∈ a.2, ‖b.1 - b.2‖ ≤ η) :
    ‖(concatenate (schedule.map (fun a => a.2.map Prod.fst))).prod -
      (schedule.map Prod.fst).prod‖ ≤ schedule.length * μ +
        (concatenate (schedule.map (fun a => a.2.map Prod.fst))).length * η := by
  let pairs := schedule.map (fun a => ((a.2.map Prod.fst).prod, a.1))
  have hf' : ∀ b ∈ pairs, ‖b.1‖ ≤ 1 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact norm_prod_le_one _ (fun g hg => by
      obtain ⟨f, hf₁, rfl⟩ := List.mem_map.mp hg
      exact hf a ha f hf₁)
  have hs' : ∀ b ∈ pairs, ‖b.2‖ ≤ 1 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hideal a ha
  have ht := norm_prod_sub_le_sum pairs hf' hs'
  rw [prod_concatenate]
  apply (show _ ≤ _ from by simpa [pairs, List.map_map, Function.comp_def] using ht).trans
  have hbudget : ∀ a ∈ schedule, ‖(a.2.map Prod.fst).prod - a.1‖ ≤ μ + a.2.length * η :=
    fun a ha => replacement_error a.1 a.2 (happrox a ha) (hf a ha) (hs a ha) (hη a ha)
  rw [length_concatenate]
  simpa only [List.map_map, Function.comp_def, List.length_map] using
    sum_position_budgets schedule (fun a => ‖(a.2.map Prod.fst).prod - a.1‖)
      (fun a => a.2.length) μ η hbudget

end FTQCLean.ReplacementBudget
