/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gauge fixing

Code switching by gauge fixing measures a family of operators `g₁, …, g_k` on a state `ψ` of a
first code and corrects the outcome with the conjugate operators `h₁, …, h_k`, which fix `ψ`.
Each `g_i` anticommutes with its partner `h_i` and commutes with every other `g_j` and `h_j`.
The outcome `-1` of `g_i` is corrected by `h_i`, since `h_i (1 - g_i) = (1 + g_i) h_i`. Whatever
the outcomes, the corrected state is `Π_i P_i ψ` with the projectors `P_i = (1 + g_i) / 2`: it
is fixed by every `g_i` and by every operator that fixes `ψ` and commutes with the `g_i`, it has
the squared norm `2⁻ᵏ ‖ψ‖²`, and the reverse switch, projecting with the `h_i`, gives back
`2⁻ᵏ ψ`. Operators commuting with every `g_i` commute with the switch.

This file states these facts for matrices; the code switching between the 15-qubit Reed-Muller
code and a code with transversal Hadamard uses them with Pauli matrices.

Source: J. T. Anderson, G. Duclos-Cianci and D. Poulin, *Fault-tolerant conversion between the
Steane and Reed-Muller quantum codes*, Phys. Rev. Lett. 113, 080501 (2014); H. Bombín, *Gauge
color codes*, New J. Phys. 17, 083002 (2015), Section 3; A. Paetznick and B. W. Reichardt,
*Universal fault-tolerant quantum computation with only transversal gates and error correction*,
Phys. Rev. Lett. 111, 090505 (2013).

## Main definitions

* `GaugeFixing.proj g`, `GaugeFixing.projNeg g`: the projectors `(1 ± g) / 2`.
* `GaugeFixing.GaugePairs l`: the commutation relations of a list of gauge pairs `(g_i, h_i)`.
* `GaugeFixing.projList l`: the product of the projectors `(1 + g_i) / 2`.
* `GaugeFixing.branch l s`: the operator applied for the outcomes `s`, followed by the
  correction.

## Main statements

* `GaugeFixing.branch_mulVec`: every corrected branch is `projList l ψ`.
* `GaugeFixing.mulVec_projList_of_mem`: the switched state is fixed by every `g_i`.
* `GaugeFixing.star_projList_mulVec_dotProduct`: it has the squared norm `2⁻ᵏ ‖ψ‖²`.
* `GaugeFixing.projList_swap_mulVec_projList`: the reverse switch gives back `2⁻ᵏ ψ`.
-/

open Matrix

namespace GaugeFixing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector `(1 + g) / 2` onto the `+1` eigenspace of the involution `g`. -/
noncomputable def proj (g : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + g)

/-- The projector `(1 - g) / 2` onto the `-1` eigenspace of the involution `g`. -/
noncomputable def projNeg (g : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (1 - g)

section Single

variable {g h : Matrix n n ℂ}

omit [Fintype n] in
theorem proj_add_projNeg (g : Matrix n n ℂ) : proj g + projNeg g = 1 := by
  rw [proj, projNeg, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
  norm_num

theorem mul_proj (hg : g * g = 1) : g * proj g = proj g := by
  rw [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hg, add_comm]

theorem proj_mul_self (hg : g * g = 1) : proj g * proj g = proj g := by
  rw [proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, ← proj, mul_proj hg, proj,
    ← two_smul ℂ ((1 / 2 : ℂ) • (1 + g)), smul_smul, smul_smul]
  norm_num

omit [Fintype n] in
theorem conjTranspose_proj (hg : gᴴ = g) : (proj g)ᴴ = proj g := by
  rw [proj, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hg]
  norm_num

theorem commute_proj {a : Matrix n n ℂ} (h : Commute a g) : Commute a (proj g) :=
  ((Commute.one_right a).add_right h).smul_right _

/-- The correction: `h (1 - g) / 2 = (1 + g) / 2 h` for anticommuting `g` and `h`. -/
theorem mul_projNeg (hgh : g * h = -(h * g)) : h * projNeg g = proj g * h := by
  rw [proj, projNeg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, hgh, sub_eq_add_neg]

/-- An operator anticommuting with `g`, whose square is the identity, has the expectation value
`0` of `g` on every state it fixes. -/
theorem star_dotProduct_mulVec_eq_zero (hh : hᴴ = h) (hgh : g * h = -(h * g))
    (hhh : h * h = 1) {ψ : n → ℂ} (hψ : h *ᵥ ψ = ψ) : star ψ ⬝ᵥ (g *ᵥ ψ) = 0 := by
  have key : star ψ ⬝ᵥ (g *ᵥ ψ) = -(star ψ ⬝ᵥ (g *ᵥ ψ)) := by
    conv_lhs => rw [← hψ, mulVec_mulVec, star_mulVec, hh, ← dotProduct_mulVec, mulVec_mulVec,
      hgh, Matrix.mul_neg, ← Matrix.mul_assoc, hhh, Matrix.one_mul, neg_mulVec, dotProduct_neg]
  have h2 : (2 : ℂ) * (star ψ ⬝ᵥ (g *ᵥ ψ)) = 0 := by
    rw [two_mul]
    nth_rewrite 1 [key]
    exact neg_add_cancel _
  simpa using h2

theorem star_proj_mulVec_dotProduct (hg : gᴴ = g) (hgg : g * g = 1) (ψ : n → ℂ) :
    star (proj g *ᵥ ψ) ⬝ᵥ (proj g *ᵥ ψ) = star ψ ⬝ᵥ (proj g *ᵥ ψ) := by
  rw [star_mulVec, conjTranspose_proj hg, ← dotProduct_mulVec, mulVec_mulVec, proj_mul_self hgg]

/-- Projecting a state fixed by an anticommuting partner halves its squared norm. -/
theorem star_proj_mulVec_dotProduct_of_fixed (hg : gᴴ = g) (hgg : g * g = 1) (hh : hᴴ = h)
    (hgh : g * h = -(h * g)) (hhh : h * h = 1) {ψ : n → ℂ} (hψ : h *ᵥ ψ = ψ) :
    star (proj g *ᵥ ψ) ⬝ᵥ (proj g *ᵥ ψ) = (1 / 2 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [star_proj_mulVec_dotProduct hg hgg, proj, smul_mulVec, add_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_add, star_dotProduct_mulVec_eq_zero hh hgh hhh hψ, add_zero,
    smul_eq_mul]

/-- Projecting back with the partner: `(1 + h)/2 (1 + g)/2 ψ = ψ / 2` when `h ψ = ψ`. -/
theorem proj_mulVec_proj_mulVec (hgh : g * h = -(h * g)) {ψ : n → ℂ} (hψ : h *ᵥ ψ = ψ) :
    proj h *ᵥ (proj g *ᵥ ψ) = (1 / 2 : ℂ) • ψ := by
  have hhg : h *ᵥ (g *ᵥ ψ) = -(g *ᵥ ψ) := by
    rw [mulVec_mulVec, show h * g = -(g * h) by rw [hgh, neg_neg], neg_mulVec, ← mulVec_mulVec,
      hψ]
  simp only [proj, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, hψ, hhg]
  rw [add_neg_cancel, smul_zero, add_zero, ← two_smul ℂ ψ, smul_smul, smul_smul]
  norm_num

end Single

/-- The relations of a list of gauge pairs `(g_i, h_i)`: Hermitian involutions, `g_i`
anticommutes with `h_i`, and the operators of distinct pairs commute. -/
structure GaugePairs (l : List (Matrix n n ℂ × Matrix n n ℂ)) : Prop where
  herm_fst : ∀ p ∈ l, p.1ᴴ = p.1
  herm_snd : ∀ p ∈ l, p.2ᴴ = p.2
  sq_fst : ∀ p ∈ l, p.1 * p.1 = 1
  sq_snd : ∀ p ∈ l, p.2 * p.2 = 1
  anti : ∀ p ∈ l, p.1 * p.2 = -(p.2 * p.1)
  pairwise : l.Pairwise fun p q =>
    Commute p.1 q.1 ∧ Commute p.2 q.2 ∧ Commute p.1 q.2 ∧ Commute p.2 q.1

namespace GaugePairs

variable {p : Matrix n n ℂ × Matrix n n ℂ} {l : List (Matrix n n ℂ × Matrix n n ℂ)}

theorem tail (h : GaugePairs (p :: l)) : GaugePairs l where
  herm_fst q hq := h.herm_fst q (List.mem_cons_of_mem _ hq)
  herm_snd q hq := h.herm_snd q (List.mem_cons_of_mem _ hq)
  sq_fst q hq := h.sq_fst q (List.mem_cons_of_mem _ hq)
  sq_snd q hq := h.sq_snd q (List.mem_cons_of_mem _ hq)
  anti q hq := h.anti q (List.mem_cons_of_mem _ hq)
  pairwise := (List.pairwise_cons.1 h.pairwise).2

theorem head_rel (h : GaugePairs (p :: l)) {q} (hq : q ∈ l) :
    Commute p.1 q.1 ∧ Commute p.2 q.2 ∧ Commute p.1 q.2 ∧ Commute p.2 q.1 :=
  (List.pairwise_cons.1 h.pairwise).1 q hq

/-- The pairs with the roles of `g` and `h` exchanged satisfy the same relations. -/
theorem swap (h : GaugePairs l) : GaugePairs (l.map Prod.swap) where
  herm_fst q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h.herm_snd q' hq'
  herm_snd q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h.herm_fst q' hq'
  sq_fst q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h.sq_snd q' hq'
  sq_snd q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h.sq_fst q' hq'
  anti q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    change q'.2 * q'.1 = -(q'.1 * q'.2)
    rw [h.anti q' hq', neg_neg]
  pairwise := by
    rw [List.pairwise_map]
    exact h.pairwise.imp fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h4, h3⟩

end GaugePairs

/-- The product of the projectors `(1 + g_i) / 2` of the list. -/
noncomputable def projList : List (Matrix n n ℂ × Matrix n n ℂ) → Matrix n n ℂ
  | [] => 1
  | p :: l => proj p.1 * projList l

@[simp] theorem projList_nil : projList ([] : List (Matrix n n ℂ × Matrix n n ℂ)) = 1 := rfl

theorem projList_cons (p : Matrix n n ℂ × Matrix n n ℂ) (l) :
    projList (p :: l) = proj p.1 * projList l := rfl

/-- An operator commuting with every `g_i` commutes with `projList`. -/
theorem commute_projList {a : Matrix n n ℂ} :
    ∀ {l : List (Matrix n n ℂ × Matrix n n ℂ)}, (∀ q ∈ l, Commute a q.1) →
      Commute a (projList l)
  | [], _ => Commute.one_right a
  | p :: _, h =>
    (commute_proj (h p (List.mem_cons_self ..))).mul_right
      (commute_projList fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The operator applied in the branch with the outcomes `s` (`true` for `-1`), followed by
the correction `h_i` for each outcome `-1`. -/
noncomputable def branch : List (Matrix n n ℂ × Matrix n n ℂ) → List Bool → Matrix n n ℂ
  | p :: l, b :: s => (if b then p.2 * projNeg p.1 else proj p.1) * branch l s
  | _, _ => 1

/-- **Gauge fixing.** Whatever the outcomes, the corrected state is `projList l ψ`. -/
theorem branch_mulVec :
    ∀ {l : List (Matrix n n ℂ × Matrix n n ℂ)} (s : List Bool), GaugePairs l →
      s.length = l.length → ∀ {ψ : n → ℂ}, (∀ q ∈ l, q.2 *ᵥ ψ = ψ) →
        branch l s *ᵥ ψ = projList l *ᵥ ψ
  | [], [], _, _, _, _ => rfl
  | p :: l, b :: s, hl, hs, ψ, hψ => by
    have ih := branch_mulVec s hl.tail (Nat.succ.inj hs)
      (fun q hq => hψ q (List.mem_cons_of_mem _ hq))
    simp only [branch, projList_cons, ← mulVec_mulVec, ih]
    cases b with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [mul_projNeg (hl.anti p (List.mem_cons_self ..)), ← mulVec_mulVec]
      congr 1
      have hc : Commute p.2 (projList l) :=
        commute_projList fun q hq => (hl.head_rel hq).2.2.2
      rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hψ p (List.mem_cons_self ..)]

/-- The switched state is fixed by every `g_i`. -/
theorem mul_projList_of_mem :
    ∀ {l : List (Matrix n n ℂ × Matrix n n ℂ)}, GaugePairs l → ∀ {q}, q ∈ l →
      q.1 * projList l = projList l
  | [], _, _, hq => absurd hq List.not_mem_nil
  | p :: l, hl, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [projList_cons, ← Matrix.mul_assoc, mul_proj (hl.sq_fst q (List.mem_cons_self ..))]
    · have hc : Commute q.1 (proj p.1) := commute_proj (hl.head_rel hq).1.symm
      rw [projList_cons, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc,
        mul_projList_of_mem hl.tail hq]

theorem mulVec_projList_of_mem {l : List (Matrix n n ℂ × Matrix n n ℂ)} (hl : GaugePairs l)
    {q} (hq : q ∈ l) (ψ : n → ℂ) : q.1 *ᵥ (projList l *ᵥ ψ) = projList l *ᵥ ψ := by
  rw [mulVec_mulVec, mul_projList_of_mem hl hq]

/-- The switched state is fixed by every operator that fixes `ψ` and commutes with every
`g_i`. -/
theorem mulVec_projList_of_commute {l : List (Matrix n n ℂ × Matrix n n ℂ)} {a : Matrix n n ℂ}
    (ha : ∀ q ∈ l, Commute a q.1) {ψ : n → ℂ} (hψ : a *ᵥ ψ = ψ) :
    a *ᵥ (projList l *ᵥ ψ) = projList l *ᵥ ψ := by
  rw [mulVec_mulVec, (commute_projList ha).eq, ← mulVec_mulVec, hψ]

/-- The switched state has the squared norm `2⁻ᵏ ‖ψ‖²`. -/
theorem star_projList_mulVec_dotProduct :
    ∀ {l : List (Matrix n n ℂ × Matrix n n ℂ)}, GaugePairs l → ∀ {ψ : n → ℂ},
      (∀ q ∈ l, q.2 *ᵥ ψ = ψ) →
        star (projList l *ᵥ ψ) ⬝ᵥ (projList l *ᵥ ψ) = (1 / 2 : ℂ) ^ l.length * (star ψ ⬝ᵥ ψ)
  | [], _, ψ, _ => by simp
  | p :: l, hl, ψ, hψ => by
    have hmem : p ∈ p :: l := List.mem_cons_self ..
    have hfix : p.2 *ᵥ (projList l *ᵥ ψ) = projList l *ᵥ ψ :=
      mulVec_projList_of_commute (fun q hq => (hl.head_rel hq).2.2.2) (hψ p hmem)
    rw [projList_cons, ← mulVec_mulVec,
      star_proj_mulVec_dotProduct_of_fixed (hl.herm_fst p hmem) (hl.sq_fst p hmem)
        (hl.herm_snd p hmem) (hl.anti p hmem) (hl.sq_snd p hmem) hfix,
      star_projList_mulVec_dotProduct hl.tail fun q hq => hψ q (List.mem_cons_of_mem _ hq),
      List.length_cons, pow_succ]
    ring

/-- **The reverse switch.** Projecting the switched state with the `h_i` gives back `2⁻ᵏ ψ`. -/
theorem projList_swap_mulVec_projList :
    ∀ {l : List (Matrix n n ℂ × Matrix n n ℂ)}, GaugePairs l → ∀ {ψ : n → ℂ},
      (∀ q ∈ l, q.2 *ᵥ ψ = ψ) →
        projList (l.map Prod.swap) *ᵥ (projList l *ᵥ ψ) = (1 / 2 : ℂ) ^ l.length • ψ
  | [], _, ψ, _ => by simp
  | p :: l, hl, ψ, hψ => by
    have hmem : p ∈ p :: l := List.mem_cons_self ..
    have hc : Commute (proj p.1) (projList (l.map Prod.swap)) := by
      refine commute_projList fun q hq => ?_
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact (commute_proj (hl.head_rel hq').2.2.1.symm).symm
    rw [List.map_cons, projList_cons, projList_cons, Prod.fst_swap,
      ← mulVec_mulVec (M := proj p.2), ← mulVec_mulVec (M := proj p.1),
      mulVec_mulVec (M := projList (l.map Prod.swap)) (N := proj p.1), hc.symm.eq,
      ← mulVec_mulVec (M := proj p.1),
      projList_swap_mulVec_projList hl.tail fun q hq => hψ q (List.mem_cons_of_mem _ hq),
      mulVec_smul, mulVec_smul, proj_mulVec_proj_mulVec (hl.anti p hmem) (hψ p hmem),
      smul_smul, List.length_cons, pow_succ]

/-- Operators commuting with every `g_i` commute with the switch: a logical operator of both
codes acts in the same way before and after the switch. -/
theorem projList_mulVec_comm {l : List (Matrix n n ℂ × Matrix n n ℂ)} {a : Matrix n n ℂ}
    (ha : ∀ q ∈ l, Commute a q.1) (ψ : n → ℂ) :
    projList l *ᵥ (a *ᵥ ψ) = a *ᵥ (projList l *ᵥ ψ) := by
  rw [mulVec_mulVec, mulVec_mulVec, (commute_projList ha).eq]

end GaugeFixing
