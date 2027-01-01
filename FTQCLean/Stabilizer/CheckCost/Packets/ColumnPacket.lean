/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.ShortSpreads

/-!
# Small commuting packets on constant-weight syndrome layers

The packet on five sites uses every four-set of six rows exactly
once as an error syndrome. The packet on six sites has a triple
of rows which can be replicated while keeping all syndromes on
one layer. Its load is exactly three rows for each two syndrome bits.
-/

open Finset Function FTQCLean.Cert.SyndromeColumns

namespace Symp.Checks

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] {s : ℕ}

/-- Every site meets all active rows. Each of its three syndrome
columns has the indicated weight. -/
structure Packet (g : κ → Symp ι F2) (s : ℕ) : Prop where
  separate : Separate g
  orthogonal : ∀ j k, form (g j) (g k) = 0
  full : ∀ i j, i ∈ support (g j)
  uniform : ∀ p, hammingNorm (columns g p) = s

omit [Fintype ι] [Fintype κ] in
theorem columns_comp (g : κ → Symp ι F2) (f : τ → κ) (p : ι × Fin 3) :
    columns (g ∘ f) p = columns g p ∘ f := by
  rcases p with ⟨i, k⟩
  fin_cases k <;> rfl

namespace Packet

/-- Repeat a prescribed set of rows. Each repeated group adds the
same weight to every column, and does not change commutation. -/
theorem repeat_rows {g : κ → Symp ι F2} (h : Packet g s)
    (f : Fin 3 → κ) (hf : ∀ p, hammingNorm (columns g p ∘ f) = 2) (m : ℕ) :
    Packet (g ∘ (Sum.elim id (fun j : Fin m × Fin 3 => f j.2))) (s + 2 * m) := by
  let v := Sum.elim (id : κ → κ) (fun j : Fin m × Fin 3 => f j.2)
  have hv (p : ι × Fin 3) : (columns (g ∘ v) p) ∘ Sum.inl = columns g p := by
    rw [columns_comp]
    rfl
  refine ⟨⟨?_, ?_⟩, fun i j => h.orthogonal _ _, fun i j => h.full _ _, ?_⟩
  · intro p hp
    apply h.separate.1 p
    rw [← hv p, hp]
    rfl
  · intro p q he
    exact h.separate.2 ((hv p).symm.trans ((congrArg (· ∘ Sum.inl) he).trans (hv q)))
  intro p
  rw [columns_comp, hammingNorm, card_filter, Fintype.sum_sum_type]
  have hh := hf p
  have hu := h.uniform p
  simp only [hammingNorm, card_filter, comp_apply] at hh hu
  simp only [comp_apply, Sum.elim_inl, id_eq, Sum.elim_inr, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) hu ?_
  refine Eq.trans (b := ∑ _ : Fin m, (2 : ℕ)) ?_ (by simp [mul_comm])
  exact sum_congr rfl (fun _ _ => hh)

/-- The five perfect matchings of the six row labels give the
partition of the fifteen possible columns. -/
def pentad : Fin 6 → Symp (Fin 5) F2 :=
  matrix 6 [(45, 30), (58, 29), (53, 27), (43, 23), (54, 15)]

theorem pentad_ok : Packet pentad 4 := by
  have h := check_sound (r := 6) (L := [(45, 30), (58, 29), (53, 27), (43, 23), (54, 15)])
    (by decide +kernel)
  exact ⟨h.1, h.2, by decide +kernel, by decide +kernel⟩

/-- A block based on the six ordered pairs of ternary labels whose
sum is nonzero. Each of the three triples gives two bits of weight. -/
def hexad : Fin 9 → Symp (Fin 6) F2 :=
  matrix 9 [(237, 374), (429, 246), (349, 430), (221, 366), (373, 414), (437, 222)]

theorem hexad_ok : Packet hexad 6 := by
  have h := check_sound (r := 9)
    (L := [(237, 374), (429, 246), (349, 430), (221, 366), (373, 414), (437, 222)])
    (by decide +kernel)
  exact ⟨h.1, h.2, by decide +kernel, by decide +kernel⟩

/-- All even syndrome weights from six on. The number of active
checks is exactly three halves of the column weight. -/
theorem general {u : ℕ} (hu : 3 ≤ u) :
    ∃ g : Fin (3 * u) → Symp (Fin 6) F2, Packet g (2 * u) := by
  let m := u - 3
  have hc : Fintype.card (Fin 9 ⊕ Fin m × Fin 3) = 3 * u := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, m]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := Fin.castLE (by decide : 3 ≤ 9)
  have h := hexad_ok.repeat_rows f (by decide +kernel) m
  let g := hexad ∘ (Sum.elim id (fun j : Fin m × Fin 3 => f j.2))
  refine ⟨g ∘ e, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro p hp
      rw [columns_comp] at hp
      exact h.separate.1 p (funext fun j => by
        obtain ⟨k, rfl⟩ := e.surjective j
        exact congrFun hp k)
    intro p q he
    rw [columns_comp g e p, columns_comp g e q] at he
    exact h.separate.2 (funext fun j => by
      obtain ⟨k, rfl⟩ := e.surjective j
      exact congrFun he k)
  · exact fun i j => h.orthogonal _ _
  · exact fun i j => h.full _ _
  intro p
  rw [columns_comp, show 2 * u = 6 + 2 * m by unfold m; omega, ← h.uniform p]
  exact card_equiv e (by intro i; simp [g])

end Packet
end Symp.Checks
