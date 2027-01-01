/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Compile
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# Two placements of one list of AGP locations

An exRec of AGP's gadgets is a list of locations on the qubits `0, 1, …`; the CSS circuit of the
exRec places them on `Fin m` (`AGP.Op.toCSS`), while the compiled circuit `FT(C)`
(`AGP.Compile.ft`) places the same locations on the data and ancilla blocks of its links and
gadgets (`AGP.Compile.siteLoc`). This file compares two such placements of one list of locations,
along two maps of qubits that are injective on a set `U` containing every qubit of the list, with
two maps of labels injective on a set `R` containing every label of the list: if the two initial
states agree on `U` and on the records of `R`, so do the two runs
(`AGP.run_place_agree`), whatever the other qubits carry. This is how the run of an exRec inside
`FT(C)` is read as the run of its CSS circuit, without an injective map on all qubits.

## Main statements

* `AGP.step_place_agree`, `AGP.run_place_agree`: two placements of one list of locations run
  alike on the qubits they place and on the records of their labels.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 12.3.
-/

namespace AGP

open CSSTower

variable {X₁ X₂ L₁ L₂ : Type} [DecidableEq X₁] [DecidableEq X₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- **One location placed twice**: along maps of qubits injective on a set `U` containing its
qubits, from states agreeing on `U` and on the records of its labels, the two placements give
states agreeing on `U` and on the records of its labels. -/
theorem step_place_agree {ι₁ : ℕ → X₁} {ι₂ : ℕ → X₂} {U : Set ℕ} (h₁ : Set.InjOn ι₁ U)
    (h₂ : Set.InjOn ι₂ U) (o : Op) (ho : ∀ n ∈ o.qubits, n ∈ U) (b : Bool) (l₁ : L₁) (l₂ : L₂)
    (f : PF) (w : Bool) {s₁ : PSt X₁ L₁} {s₂ : PSt X₂ L₂}
    (hv : ∀ n ∈ U, s₁.v (ι₁ n) = s₂.v (ι₂ n)) (hr : s₁.r l₁ = s₂.r l₂) :
    (∀ n ∈ U, (step b l₁ (o.place ι₁) f w s₁).v (ι₁ n) =
      (step b l₂ (o.place ι₂) f w s₂).v (ι₂ n)) ∧
      (step b l₁ (o.place ι₁) f w s₁).r l₁ = (step b l₂ (o.place ι₂) f w s₂).r l₂ := by
  cases o with
  | cnot c t =>
    have hc : c ∈ U := ho c (by simp [Op.qubits])
    have ht : t ∈ U := ho t (by simp [Op.qubits])
    by_cases hct : c = t
    · subst hct
      simp only [Op.place, dite_true]
      refine ⟨fun n hn => ?_, by cases b <;> exact hr⟩
      simp only [step, Function.update_apply, h₁.eq_iff hn hc, h₂.eq_iff hn hc]
      split_ifs with h
      · subst h
        rw [hv n hn]
      · exact hv n hn
    · have h1 : ι₁ c ≠ ι₁ t := fun h => hct (h₁ hc ht h)
      have h2 : ι₂ c ≠ ι₂ t := fun h => hct (h₂ hc ht h)
      simp only [Op.place, h1, h2, dite_false]
      refine ⟨fun n hn => ?_, by cases b <;> exact hr⟩
      cases b <;>
        simp only [step, Function.update_apply, h₁.eq_iff hn hc, h₂.eq_iff hn hc,
          h₁.eq_iff hn ht, h₂.eq_iff hn ht, hv n hn, hv c hc, hv t ht, Bool.false_eq_true,
          ↓reduceIte]
  | _ q =>
    have hq : q ∈ U := ho q (by simp [Op.qubits])
    refine ⟨fun n hn => ?_, ?_⟩
    · cases b <;>
        simp [Op.place, step, Function.update_apply, h₁.eq_iff hn hq, h₂.eq_iff hn hq, hv n hn,
          hv q hq]
    · cases b <;> simp [Op.place, step, hv q hq, hr]

/-- **A list of locations placed twice**: along maps of qubits injective on a set `U` containing
their qubits and maps of labels injective on a set `R` containing their labels, with the same
bases, faults and tape at corresponding labels, from states agreeing on `U` and on the records
of `R`, the two runs agree on `U` and on the records of `R`. -/
theorem run_place_agree {A : Type} {ι₁ : ℕ → X₁} {ι₂ : ℕ → X₂} {U : Set ℕ} (h₁ : Set.InjOn ι₁ U)
    (h₂ : Set.InjOn ι₂ U) {lab₁ : A → L₁} {lab₂ : A → L₂} {R : Set A} (hl₁ : Set.InjOn lab₁ R)
    (hl₂ : Set.InjOn lab₂ R) (op : A → Op) (as : List A) (hR : ∀ a ∈ as, a ∈ R)
    (hU : ∀ a ∈ as, ∀ n ∈ (op a).qubits, n ∈ U) {β₁ : L₁ → Bool} {β₂ : L₂ → Bool}
    {F₁ : L₁ → PF} {F₂ : L₂ → PF} {ω₁ : L₁ → Bool} {ω₂ : L₂ → Bool}
    (hβ : ∀ a ∈ as, β₁ (lab₁ a) = β₂ (lab₂ a)) (hF : ∀ a ∈ as, F₁ (lab₁ a) = F₂ (lab₂ a))
    (hω : ∀ a ∈ as, ω₁ (lab₁ a) = ω₂ (lab₂ a)) {s₁ : PSt X₁ L₁} {s₂ : PSt X₂ L₂}
    (hv : ∀ n ∈ U, s₁.v (ι₁ n) = s₂.v (ι₂ n)) (hr : ∀ a ∈ R, s₁.r (lab₁ a) = s₂.r (lab₂ a)) :
    (∀ n ∈ U, (run β₁ (as.map fun a => (lab₁ a, (op a).place ι₁)) F₁ ω₁ s₁).v (ι₁ n) =
      (run β₂ (as.map fun a => (lab₂ a, (op a).place ι₂)) F₂ ω₂ s₂).v (ι₂ n)) ∧
      ∀ a ∈ R, (run β₁ (as.map fun a => (lab₁ a, (op a).place ι₁)) F₁ ω₁ s₁).r (lab₁ a) =
        (run β₂ (as.map fun a => (lab₂ a, (op a).place ι₂)) F₂ ω₂ s₂).r (lab₂ a) := by
  induction as generalizing s₁ s₂ with
  | nil => exact ⟨hv, hr⟩
  | cons a as ih =>
    have ha : a ∈ R := hR a List.mem_cons_self
    obtain ⟨hv', hr'⟩ := step_place_agree h₁ h₂ (op a) (hU a List.mem_cons_self)
      (β₁ (lab₁ a)) (lab₁ a) (lab₂ a) (F₁ (lab₁ a)) (ω₁ (lab₁ a)) hv (hr a ha)
    simp only [List.map_cons, run_cons]
    rw [← hβ a List.mem_cons_self, ← hF a List.mem_cons_self, ← hω a List.mem_cons_self]
    refine ih (fun a' ha' => hR a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hU a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hβ a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hF a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hω a' (List.mem_cons_of_mem _ ha')) hv' fun a' ha'R => ?_
    by_cases haa : a' = a
    · subst haa
      exact hr'
    · rw [CSSTower.step_r_of_ne fun h => haa (hl₁ ha'R ha h),
        CSSTower.step_r_of_ne fun h => haa (hl₂ ha'R ha h)]
      exact hr a' ha'R

end AGP
