/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Minimum average cost on a finite complete directed graph

The weights are nonnegative integers. A circuit of cost p and length q
certifies an attainable mean p/q. A potential satisfying
φ(x) + p ≤ q w(x,y) + φ(y) on every edge certifies the converse by summation.

We give an elementary proof of this form of minimum mean cycle duality.
For background see Karp, “A characterization of the minimum cycle mean
in a digraph” (1978), and MIT 6.854J (Fall 2008), notes on network flows,
Theorem 6. The proof here uses the shortest walks with shifted costs.
-/

namespace Reliability.CyclePrice

variable {V : Type*} (w : V → V → ℕ)

/-- End of a walk specified by its start and the successive vertices. -/
def dest : V → List V → V
  | i, [] => i
  | _, j :: l => dest j l

/-- Successive edge weights of the walk. -/
def charges : V → List V → List ℕ
  | _, [] => []
  | i, j :: l => w i j :: charges j l

/-- Total cost of a walk. -/
def cost (i : V) (l : List V) : ℕ := (charges w i l).sum

@[simp] theorem length_charges (i : V) (l : List V) :
    (charges w i l).length = l.length := by
  induction l generalizing i <;> simp_all [charges]

@[simp] theorem cost_nil (i : V) : cost w i [] = 0 := rfl

@[simp] theorem cost_cons (i j : V) (l : List V) :
    cost w i (j :: l) = w i j + cost w j l := by
  simp [cost, charges]

theorem dest_append (i : V) (l r : List V) :
    dest i (l ++ r) = dest (dest i l) r := by
  induction l generalizing i <;> simp_all [dest]

theorem cost_append (i : V) (l r : List V) :
    cost w i (l ++ r) = cost w i l + cost w (dest i l) r := by
  induction l generalizing i <;> simp_all [dest, Nat.add_assoc]

private theorem split_loop (i : V) (l : List V) (h : ¬ (i :: l).Nodup) :
    ∃ a b c, l = a ++ b ++ c ∧ 0 < b.length ∧ dest (dest i a) b = dest i a := by
  induction l generalizing i with
  | nil => simp at h
  | cons j l ih =>
    by_cases hi : i ∈ j :: l
    · obtain ⟨b, c, he⟩ := List.mem_iff_append.mp hi
      exact ⟨[], b ++ [i], c, by simpa using he, by simp, by simp [dest_append, dest]⟩
    obtain ⟨a, b, c, he, hb, hd⟩ := ih j fun hn ↦ h (List.nodup_cons.mpr ⟨hi, hn⟩)
    exact ⟨j :: a, b, c, by simp [he], hb, hd⟩

private def loops (n : ℕ) : Set ℕ :=
  {z | ∃ (i : V) (l : List V), l.length = n ∧ dest i l = i ∧ cost w i l = z}

private theorem loops_nonempty [Nonempty V] (n : ℕ) : (loops w n).Nonempty := by
  let i := Classical.arbitrary V
  refine ⟨_, i, List.replicate n i, List.length_replicate, ?_, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, dest] using ih

variable [Fintype V] [Nonempty V]

private theorem cheapest :
    ∃ (i : V) (l : List V), dest i l = i ∧ 0 < l.length ∧ l.length ≤ Fintype.card V ∧
      ∀ (j : V) (r : List V), dest j r = j → 0 < r.length → r.length ≤ Fintype.card V →
        cost w i l * r.length ≤ l.length * cost w j r := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (Fintype.card V))
    (fun n ↦ (↑(sInf (loops w n)) : ℚ) / n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩
  obtain ⟨hq0, hqV⟩ := Finset.mem_Icc.mp hq
  obtain ⟨i, l, hl, hd, hc⟩ := Nat.sInf_mem (loops_nonempty w q)
  refine ⟨i, l, hd, hl.symm ▸ hq0, hl.symm ▸ hqV, ?_⟩
  intro j r he hr hV
  have hh := hmin r.length (Finset.mem_Icc.mpr ⟨hr, hV⟩)
  have hq' : 0 < q := hq0
  have hk := (div_le_div_iff₀ (by exact_mod_cast hq' : (0 : ℚ) < q)
    (by exact_mod_cast hr : (0 : ℚ) < r.length)).mp hh
  have hb : sInf (loops w q) * r.length ≤ sInf (loops w r.length) * q := by exact_mod_cast hk
  rw [hc, hl, Nat.mul_comm q]
  exact hb.trans (Nat.mul_le_mul_right q (Nat.sInf_le (show cost w j r ∈ loops w r.length
    from ⟨j, r, rfl, he, rfl⟩)))

/-- Scaled potential giving the lower bound p/q for every closed walk. -/
def Dual (p q : ℕ) (φ : V → ℕ) : Prop :=
  ∀ x y, φ x + p ≤ q * w x y + φ y

omit [Fintype V] [Nonempty V] in
/-- Summing the potential inequalities cancels the intermediate vertices. -/
theorem Dual.walk {w : V → V → ℕ} {p q : ℕ} {φ : V → ℕ} (h : Dual w p q φ)
    (i : V) (l : List V) :
    φ i + p * l.length ≤ q * cost w i l + φ (dest i l) := by
  induction l generalizing i with
  | nil => simp [dest]
  | cons j l ih =>
    have h₀ := h i j
    have h₁ := ih j
    simp only [dest, List.length_cons, cost_cons, Nat.mul_add, Nat.mul_one]
    omega

private def shifted (p q : ℕ) (i : V) : Set ℕ :=
  {z | ∃ l : List V, l.length < Fintype.card V ∧
    z + p * l.length = p * (Fintype.card V - 1) + q * cost w i l}

private theorem dual_of_loops (p q : ℕ)
    (hl : ∀ (i : V) (l : List V), dest i l = i → 0 < l.length → l.length ≤ Fintype.card V →
      p * l.length ≤ q * cost w i l) :
    ∃ φ : V → ℕ, (∀ i, φ i ≤ p * (Fintype.card V - 1)) ∧ Dual w p q φ := by
  let c := p * (Fintype.card V - 1)
  let φ := fun i ↦ sInf (shifted w p q i)
  have hc (i : V) : c ∈ shifted w p q i := ⟨[], Fintype.card_pos, by simp [c]⟩
  have short (i : V) (l : List V) (h : l.length < Fintype.card V) :
      φ i + p * l.length ≤ c + q * cost w i l := by
    have he : p * l.length ≤ c + q * cost w i l :=
      (Nat.mul_le_mul_left p (show l.length ≤ Fintype.card V - 1 by omega)).trans
        (Nat.le_add_right _ _)
    have hφ : φ i ≤ c + q * cost w i l - p * l.length :=
      Nat.sInf_le (show _ ∈ shifted w p q i from ⟨l, h, Nat.sub_add_cancel he⟩)
    omega
  have extend (i : V) (l : List V) (h : l.length ≤ Fintype.card V) :
      φ i + p * l.length ≤ c + q * cost w i l := by
    rcases h.lt_or_eq with ht | he
    · exact short i l ht
    have hrep : ¬ (i :: l).Nodup := by
      intro hd
      have hh := hd.length_le_card
      rw [List.length_cons, he] at hh
      omega
    obtain ⟨a, b, d, rfl, hb, hd⟩ := split_loop i l hrep
    simp only [List.length_append] at he
    have h₀ := hl (dest i a) b hd hb (by omega)
    have h₁ := short i (a ++ d) (by rw [List.length_append]; omega)
    simp only [List.length_append, cost_append, dest_append, hd, Nat.mul_add] at h₁ ⊢
    omega
  refine ⟨φ, fun i ↦ Nat.sInf_le (hc i), fun i j ↦ ?_⟩
  obtain ⟨l, h, he⟩ := Nat.sInf_mem (s := shifted w p q j) ⟨_, hc j⟩
  change φ j + p * l.length = c + q * cost w j l at he
  have hi := extend i (j :: l) (by rw [List.length_cons]; omega)
  simp only [List.length_cons, cost_cons, Nat.mul_add, Nat.mul_one] at hi
  omega

/-- Minimum cycle mean with a matching integral potential.
The attaining walk has at most as many edges as the graph has vertices. -/
theorem minimum :
    ∃ (i : V) (l : List V), dest i l = i ∧ 0 < l.length ∧ l.length ≤ Fintype.card V ∧
      ∃ φ : V → ℕ, (∀ j, φ j ≤ cost w i l * (Fintype.card V - 1)) ∧
        Dual w (cost w i l) l.length φ := by
  obtain ⟨i, l, hd, hp, hn, h⟩ := cheapest w
  exact ⟨i, l, hd, hp, hn, dual_of_loops w _ _ h⟩

omit [Fintype V] [Nonempty V] in
/-- Removing the initial part of a minimum-mean circuit and putting it
at the end gives a circuit of the same mean. Start where the potential
is smallest. Every initial segment then costs at most its length times
the mean. -/
theorem Dual.start {w : V → V → ℕ} {p q : ℕ} {φ : V → ℕ} (h : Dual w p q φ)
    {i : V} {l : List V} (hd : dest i l = i) (hp : cost w i l = p) (hq : l.length = q) :
    ∃ (j : V) (r : List V), dest j r = j ∧ cost w j r = p ∧ r.length = q ∧
      ∀ a b, r = a ++ b → q * cost w j a ≤ p * a.length := by
  let S := {v | ∃ (j : V) (r : List V), dest j r = j ∧ cost w j r = p ∧
    r.length = q ∧ φ j = v}
  obtain ⟨j, r, hr, hc, hl, hmin⟩ :=
    Nat.sInf_mem (s := S) ⟨φ i, i, l, hd, hp, hq, rfl⟩
  refine ⟨j, r, hr, hc, hl, fun a b he ↦ ?_⟩
  subst r
  rw [dest_append] at hr
  rw [cost_append] at hc
  rw [List.length_append] at hl
  have hsmall : φ j ≤ φ (dest j a) := by
    rw [hmin]
    apply Nat.sInf_le
    exact ⟨dest j a, b ++ a, by rw [dest_append, hr],
      by rw [cost_append, hr, Nat.add_comm, hc], by rw [List.length_append, Nat.add_comm, hl],
      rfl⟩
  have hb := h.walk (dest j a) b
  rw [hr] at hb
  have hsum : q * (cost w j a + cost w (dest j a) b) = p * (a.length + b.length) := by
    rw [hl, hc, Nat.mul_comm]
  rw [Nat.mul_add, Nat.mul_add] at hsum
  omega

end Reliability.CyclePrice
