/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.AddressPackets
import FTQCLean.Symplectic.Reindex

/-!
# Assemble variable-size packets under a common address

The high address and the local four-bit address each separate
the three tagged column lists. Commutation holds within each
packet because a high row is constant there, hence a linear
combination of the two tag rows.
-/

open Function Finset

namespace Symp.Checks.Packets

variable {D β : Type*} {n : D → ℕ} {P : ∀ d, Packet (n d)} {x y : D → β → F2}

/-- Concatenate a group address and a local address. -/
def join (x : D → β → F2) (u : ∀ d, Fin (n d) → Fin 4 → F2)
    (p : Σ d, Fin (n d)) : β ⊕ Fin 4 → F2 := Sum.elim (x p.1) (u p.1 p.2)

/-- Two tag rows plus high and low address rows. -/
def assembly (P : ∀ d, Packet (n d)) (x y : D → β → F2) :=
  tagged (join x (fun d => (P d).x)) (join y (fun d => (P d).y))

theorem high (P : ∀ d, Packet (n d)) (x y : D → β → F2)
    (p : (Σ d, Fin (n d)) × Fin 3) (j : Bool ⊕ β) :
    columns (assembly P x y) p (Sum.map id Sum.inl j) =
      columns (tagged x y) (p.1.1, p.2) j := by
  obtain ⟨i, a⟩ := p
  cases j <;> fin_cases a <;> rfl

theorem low (P : ∀ d, Packet (n d)) (x y : D → β → F2)
    (d : D) (i : Fin (n d)) (a : Fin 3) (j : Bool ⊕ Fin 4) :
    columns (assembly P x y) (⟨d, i⟩, a) (Sum.map id Sum.inr j) =
      columns (tagged (P d).x (P d).y) (i, a) j := by
  cases j <;> fin_cases a <;> rfl

theorem separate (P : ∀ d, Packet (n d)) (hs : Separate (tagged x y)) :
    Separate (assembly P x y) := by
  constructor
  · intro p he
    apply hs.1 (p.1.1, p.2)
    funext j
    rw [← high P x y p, he]
    rfl
  rintro ⟨⟨d, i⟩, a⟩ ⟨⟨d', i'⟩, a'⟩ he
  have ht : (d, a) = (d', a') := hs.2 (by
    funext j
    exact (high P x y (⟨d, i⟩, a) j).symm.trans
      ((congrFun he _).trans (high P x y (⟨d', i'⟩, a') j)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  have hh : (i, a) = (i', a) := (P d).sep.2 (by
    funext j
    rw [← low P x y d i a, ← low P x y d i' a, he])
  obtain rfl := (Prod.mk.inj hh).1
  rfl

/-- A group sees only its own row span. -/
theorem local_span (P : ∀ d, Packet (n d)) (x y : D → β → F2)
    (d : D) (j : Bool ⊕ β ⊕ Fin 4) :
    comap (Sigma.mk d) (assembly P x y j) ∈
      Submodule.span F2 (Set.range (tagged (P d).x (P d).y)) := by
  let g := tagged (P d).x (P d).y
  let T := Submodule.span F2 (Set.range g)
  have hm (i) : g i ∈ T := Submodule.subset_span (Set.mem_range_self i)
  rcases j with j | j | j
  · convert hm (.inl j) using 1
    funext i
    cases i <;> rfl
  · have he : comap (Sigma.mk d) (assembly P x y (.inr (.inl j))) =
        x d j • g (.inl false) + y d j • g (.inl true) := by
      funext i
      cases i <;> simp [g, assembly, tagged, join, rows]
    rw [he]
    exact T.add_mem (T.smul_mem _ (hm _)) (T.smul_mem _ (hm _))
  convert hm (.inr j) using 1
  funext i
  cases i <;> rfl

variable [Fintype D]

/-- The symplectic form splits over packets of different sizes. -/
theorem form_packets (u v : Symp (Σ d, Fin (n d)) F2) :
    form u v = ∑ d, form (comap (Sigma.mk d) u) (comap (Sigma.mk d) v) := by
  simp only [form_eq_add, dotProduct, Fintype.sum_sigma, sum_add_distrib]
  rfl

theorem commute (P : ∀ d, Packet (n d)) (x y : D → β → F2) :
    ∀ i j, form (assembly P x y i) (assembly P x y j) = 0 := by
  intro i j
  rw [form_packets]
  refine sum_eq_zero fun d _ => ?_
  exact mem_dual.mp (span_range_le_dual (P d).comm (local_span P x y d j)) _
    (local_span P x y d i)

end Symp.Checks.Packets
