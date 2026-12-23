/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Response

/-!
# Single-location response for the full program

Separate physical addresses are used for loading, each bank in each
layer, and all detectors. A choice of the perturbed position is made
on this same clock and is followed through each sum and product.
-/

namespace FTQCLean.AharonovBenOr.Repetition

open SignedClock

noncomputable section

variable {m n t r : ℕ} {δ : ℝ}

local notation "A" => Address (width m) r

theorem layer_response (s : Layer n m) (P : Fin n × A → Prop)
    (F : Mode → Marks n m r) (d : Mode → Hardware n m r)
    (hp : Focus P) (hd : ∀ i, RowResponse (fun a => P (i, a)) δ
      (fun z => F z i) (fun z => d z i)) :
    Response (∃ i, P i) δ (fun z => (layer s (F z) (d z)).channel) := by
  have hh (i : Fin n) := compile_response (Function.Embedding.refl _) (s.gate i)
    (fun a => P (i, a)) (fun z => F z i) (fun z => d z i)
    (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd i)
  apply ((Response.parallel _ hh hp.image).reindex (banks s.route r)
    (banks (Equiv.refl _) r)).extend
  rintro ⟨i, a, ha⟩
  exact ⟨_, ha⟩

theorem execute_response (p : Program n m t) (P : Fin t × Fin n × A → Prop)
    (F : Mode → Fin t → Marks n m r) (d : Mode → Fin t → Hardware n m r)
    (hp : Focus P) (hd : ∀ u i, RowResponse (fun a => P (u, i, a)) δ
      (fun z => F z u i) (fun z => d z u i)) :
    Response (∃ i, P i) δ (fun z => (execute p (F z) (d z)).channel) := by
  induction t with
  | zero =>
    simp only [execute]
    exact Response.const _ _ _
  | succ t ih =>
    have h₀ := layer_response (p 0) (fun w => P (0, w))
      (fun z => F z 0) (fun z => d z 0)
      (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd 0)
    have h₁ := ih (fun u => p u.succ) (fun w => P (w.1.succ, w.2))
      (fun z u => F z u.succ) (fun z u => d z u.succ) (hp.child _ (by
        intro a b h
        exact Prod.ext (Fin.succ_injective _ ((Prod.mk.inj h).1)) ((Prod.mk.inj h).2)))
      (fun u => hd u.succ)
    simp only [execute]
    apply (h₀.comp h₁ (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact Fin.succ_ne_zero b.1 (congrArg Prod.fst (hp _ _ hb ha)))).extend
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> exact ⟨_, ha⟩

/-- Only one-operation comparisons. There are no whole-block or
program correctness conditions on these devices. -/
structure PlantResponse (P : Clock n m t r → Prop) (δ : ℝ)
    (F : Mode → Finset (Clock n m t r)) (d : Mode → Plant n m t r) : Prop where
  start : ∀ i, RowResponse (fun a => P (.inl i, a)) δ
    (fun z => flags (F z) (.inl i)) (fun z => (d z).start i)
  body : ∀ u i, RowResponse (fun a => P (.inr (.inl (u, i)), a)) δ
    (fun z => flags (F z) (.inr (.inl (u, i)))) (fun z => (d z).body u i)
  stop : ∀ i, DetectorResponse (fun a => P (.inr (.inr i), a)) δ
    (fun z => flags (F z) (.inr (.inr i))) (fun z => (d z).stop i)

theorem simulate_response (p : Program n m t) (x : Data n m) (P : Clock n m t r → Prop)
    (F : Mode → Finset (Clock n m t r)) (d : Mode → Plant n m t r)
    (hp : Focus P) (hd : PlantResponse P δ F d) :
    Response (∃ i, P i) δ (fun z => (simulate p x (F z) (d z)).channel) := by
  have hA := layer_response (load x) (fun w => P (.inl w.1, w.2))
    (fun z i => flags (F z) (.inl i)) (fun z => (d z).start)
    (hp.child _ (fun _ _ h => Prod.ext (Sum.inl.inj ((Prod.mk.inj h).1))
      ((Prod.mk.inj h).2))) hd.start
  have hB := execute_response p (fun w => P (.inr (.inl (w.1, w.2.1)), w.2.2))
    (fun z u i => flags (F z) (.inr (.inl (u, i)))) (fun z => (d z).body)
    (hp.child _ (by
      intro i j h
      have he := Sum.inl.inj (Sum.inr.inj ((Prod.mk.inj h).1))
      exact Prod.ext ((Prod.mk.inj he).1)
        (Prod.ext ((Prod.mk.inj he).2) ((Prod.mk.inj h).2)))) hd.body
  have hh (i : Port n m) := detector_response (fun a => P (.inr (.inr i), a))
    (fun z => flags (F z) (.inr (.inr i))) (fun z => (d z).stop i)
    (hp.child _ (fun _ _ h => (Prod.mk.inj h).2)) (hd.stop i)
  have hC := Response.parallel _ hh (hp.image.child (fun i => .inr (.inr i))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)))
  have hBC := hB.comp hC (by
    rintro ⟨i, hi⟩ ⟨j, a, hj⟩
    exact Sum.inl_ne_inr (Sum.inr.inj (congrArg Prod.fst (hp _ _ hi hj))))
  apply (hA.comp hBC (by
    rintro ⟨i, hi⟩ (⟨j, hj⟩ | ⟨j, a, hj⟩) <;>
      exact Sum.inl_ne_inr (congrArg Prod.fst (hp _ _ hi hj)))).extend
  rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, a, hi⟩) <;> exact ⟨_, hi⟩

end

end FTQCLean.AharonovBenOr.Repetition
