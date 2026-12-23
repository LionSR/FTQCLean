/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Band
import FTQCLean.FT.AharonovBenOr.Printer.File.Implementation
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Net

/-!
# Transporting individually addressed input maps through a panel
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap
open CircuitCode.Wiring (placed base)
variable {s : Finset X}
    {i : C → X × A} {o : D → X × B} {R : ℕ → Wiring H} {x : A → ℕ} {y : B → ℕ}
    {z : X → ℕ} {b : ℕ}

theorem index_prime (u : Net G I A B) (p : Plan Q A) (f : I → J) :
    (u.index f).primeInputs p = (u.primeInputs p).index f := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu]

def DistinctRows (v : Net H J C D) (x : A → ℕ) (y : B → ℕ) (R : ℕ → Wiring H) (s : Finset X)
    (z : X → ℕ) (i : C → X × A) (o : D → X × B) (b : ℕ) :=
  ∃ e : Names J, e.map Prod.fst = ↑v.events ∧
    e.map Prod.snd = ∑ j ∈ s, interval (b + base R (z j)) (R (z j)).size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t (a : Leads H),
      diagram (v.index f) t (fun k => a (z (i k).1 * Fintype.card A + x (i k).2)) =
        (fun k => (placed (Fintype.card A) R b t a (z (o k).1)).1 (y (o k).2),
          ∑ j ∈ s, (placed (Fintype.card A) R b t a (z j)).2)

theorem Describes.distinct {u : Net H I A B} {j : X}
    (h : Describes u x y (R (z j))) (tag : I → J) (b : ℕ) :
    DistinctRows (u.index tag) x y R {j} z (Prod.mk j) (Prod.mk j) b := by
  obtain ⟨e, he, hi, hu⟩ := h.names (b + base R (z j))
  refine ⟨e.map (Prod.map tag id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← he, Multiset.map_map]
    rfl
  · rw [Multiset.map_map, sum_singleton]
    exact hi
  intro f hf t a
  rw [CircuitCode.indexed, sum_singleton]
  exact hu (f ∘ tag) (hf.rename _ _) t (Wiring.shift (z j * Fintype.card A) a)

variable {v : Net H J C D}

theorem DistinctRows.side {w : Net H J U V} {l : U → X × A} {r : V → X × B}
    {d : Finset X} (h : DistinctRows v x y R s z i o b)
    (g : DistinctRows w x y R d z l r b) (hd : Disjoint s d) :
    DistinctRows (v.both w) x y R (s ∪ d) z (Sum.elim i l) (Sum.elim o r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  obtain ⟨e', he', hi', hw⟩ := g
  refine ⟨e + e', ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, he', Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hi', sum_union hd]
  intro f hf t a
  simp only [Net.index, diagram, Sum.elim_inl, Sum.elim_inr, hv f hf.left, hw f hf.right,
    sum_union hd]
  refine Prod.ext ?_ rfl
  funext j
  cases j <;> rfl

theorem DistinctRows.wires (h : DistinctRows v x y R s z i o b) (l : U ≃ C) (r : V ≃ D) :
    DistinctRows (v.wires l r) x y R s z (i ∘ l) (o ∘ r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  simp only [Net.index, diagram, Function.comp_apply, Equiv.apply_symm_apply, hv f hf]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
