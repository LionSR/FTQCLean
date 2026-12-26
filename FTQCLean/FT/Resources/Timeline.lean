/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SpaceTimeOverhead

/-!
# Qubit timelines: the number of qubits alive at a time

The space overhead of Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Theorem 1 and
Sections 6–7) counts the qubits that exist *at the same time*: the ancillas of a syndrome
extraction exist only during their round (eq. (39) extracts on one block in `s` at a time), and
the ancilla factories run one after the other on reused qubits. The qubit count
`CircuitLayout.qubitCount` of `FTQCLean.FT.Threshold.SpaceTimeOverhead` counts every qubit some
location ever acts on, with no reuse. This file adds the finer notion.

A *timeline* (`Timeline`) gives every qubit a birth and a death time step; the qubit is alive at
the time steps between them, both included (a qubit whose birth is after its death is never
alive). The *width* up to the time step `D` (`Timeline.width`) is the largest number of qubits
alive at one time step `t ≤ D`. A timeline *serves* a layout (`Timeline.Serves`) if every
location acts on qubits alive at its time step, and locations at the same time step act on
disjoint qubits.

## Main definitions

* `FTQCLean.Timeline`, `FTQCLean.Timeline.alive`, `FTQCLean.Timeline.width`.
* `FTQCLean.Timeline.sum`, `FTQCLean.Timeline.sigma`: timelines of disjoint unions of qubits.
* `FTQCLean.Timeline.Serves`: a timeline serving a layout.
* `CircuitLayout.lifetime`: the least timeline serving a layout, from the first to the last
  location acting on each qubit.

## Main statements

* `FTQCLean.Timeline.width_le_card`, `FTQCLean.Timeline.width_mono`.
* `FTQCLean.Timeline.width_sum_le`: widths add over a disjoint union of two qubit types.
* `FTQCLean.Timeline.width_le_of_injOn`: a timeline whose alive qubits map injectively into
  those of another at every time step is no wider.
* `FTQCLean.Timeline.width_sigma_le_sup`, `FTQCLean.Timeline.width_sigma_le_sup_card`:
  **sequential reuse**: for pieces whose time windows are pairwise disjoint the width of the
  union is at most the largest width (at most the largest number of qubits) of a piece.
* `FTQCLean.Timeline.width_sigma_le_sup_sum`, `FTQCLean.Timeline.width_sigma_le_sup_fibre`:
  **grouped reuse**: for groups of pieces whose time windows are pairwise disjoint the width of
  the union is at most the largest sum of widths (of numbers of qubits) of the pieces of a group.
* `FTQCLean.Timeline.Serves.sum_card_qubits_le_width`: the qubits acted on at one time step
  are at most the width.
* `CircuitLayout.lifetime_serves`, `CircuitLayout.width_lifetime_le_qubitCount`,
  `CircuitLayout.width_lifetime_le`: the lifetime serves the layout, its width is at most the
  qubit count, and at most the width of every timeline serving the layout.
-/

open Finset

namespace FTQCLean

/-- **A qubit timeline**: the time step at which each qubit is created and the time step after
which it is discarded. The qubit is alive at the time steps from `birth` to `death`, both
included (Gottesman `arXiv:1310.2984v3`, Sections 6–7: ancillas and factory qubits exist only
while they are used). -/
structure Timeline (Qb : Type*) where
  /-- The first time step at which the qubit is alive. -/
  birth : Qb → ℕ
  /-- The last time step at which the qubit is alive. -/
  death : Qb → ℕ

namespace Timeline

section Basic

variable {Qb : Type*} [Fintype Qb] (τ : Timeline Qb)

/-- The qubits alive at the time step `t`. -/
def alive (t : ℕ) : Finset Qb :=
  univ.filter fun q => τ.birth q ≤ t ∧ t ≤ τ.death q

/-- **The width up to the time step `D`**: the largest number of qubits alive at one time step
`t ≤ D`, the space a computation of `D + 1` time steps occupies. -/
def width (D : ℕ) : ℕ :=
  (range (D + 1)).sup fun t => #(τ.alive t)

theorem mem_alive {t : ℕ} {q : Qb} : q ∈ τ.alive t ↔ τ.birth q ≤ t ∧ t ≤ τ.death q := by
  simp [alive]

theorem card_alive_le_width {t D : ℕ} (ht : t ≤ D) : #(τ.alive t) ≤ τ.width D :=
  le_sup (f := fun t => #(τ.alive t)) (mem_range.2 (Nat.lt_succ_of_le ht))

theorem width_le_iff {D k : ℕ} : τ.width D ≤ k ↔ ∀ t ≤ D, #(τ.alive t) ≤ k := by
  simp only [width, Finset.sup_le_iff, mem_range, Nat.lt_succ_iff]

/-- The width is monotone in the horizon. -/
theorem width_mono {D D' : ℕ} (h : D ≤ D') : τ.width D ≤ τ.width D' :=
  τ.width_le_iff.2 fun _ ht => τ.card_alive_le_width (ht.trans h)

/-- The width is at most the number of qubits. -/
theorem width_le_card (D : ℕ) : τ.width D ≤ Fintype.card Qb :=
  τ.width_le_iff.2 fun _ _ => card_le_univ _

end Basic

/-! ### Disjoint unions of qubits -/

section Sum

variable {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]

/-- The timeline of the disjoint union of two qubit types. -/
def sum (τ₁ : Timeline Q₁) (τ₂ : Timeline Q₂) : Timeline (Q₁ ⊕ Q₂) where
  birth := Sum.elim τ₁.birth τ₂.birth
  death := Sum.elim τ₁.death τ₂.death

theorem card_alive_sum (τ₁ : Timeline Q₁) (τ₂ : Timeline Q₂) (t : ℕ) :
    #((τ₁.sum τ₂).alive t) = #(τ₁.alive t) + #(τ₂.alive t) := by
  have h : (τ₁.sum τ₂).alive t = (τ₁.alive t).disjSum (τ₂.alive t) := by
    ext (q | q) <;> simp [mem_alive, sum]
  rw [h, card_disjSum]

/-- **Widths add over a disjoint union of qubit types.** -/
theorem width_sum_le (τ₁ : Timeline Q₁) (τ₂ : Timeline Q₂) (D : ℕ) :
    (τ₁.sum τ₂).width D ≤ τ₁.width D + τ₂.width D :=
  (τ₁.sum τ₂).width_le_iff.2 fun t ht => by
    rw [card_alive_sum]
    exact Nat.add_le_add (τ₁.card_alive_le_width ht) (τ₂.card_alive_le_width ht)

end Sum

/-! ### Comparison by injections -/

section Injection

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Fewer qubits alive by an injection**: if a map sends the qubits alive at the time step `t`
in `τ'` injectively to qubits alive at `t` in `τ`, then at most as many qubits are alive at `t`
in `τ'` as in `τ`. -/
theorem card_alive_le_of_injOn (τ : Timeline α) (τ' : Timeline β) {t : ℕ} (f : β → α)
    (hf : ∀ q ∈ τ'.alive t, f q ∈ τ.alive t) (hinj : Set.InjOn f (τ'.alive t)) :
    #(τ'.alive t) ≤ #(τ.alive t) :=
  card_le_card_of_injOn f (fun q hq => hf q hq) hinj

/-- **A narrower timeline by injections**: if at every time step `t ≤ D` some map sends the
qubits alive in `τ'` injectively to qubits alive in `τ`, the width of `τ'` up to `D` is at most
that of `τ`. -/
theorem width_le_of_injOn (τ : Timeline α) (τ' : Timeline β) (D : ℕ)
    (h : ∀ t ≤ D, ∃ f : β → α, (∀ q ∈ τ'.alive t, f q ∈ τ.alive t) ∧ Set.InjOn f (τ'.alive t)) :
    τ'.width D ≤ τ.width D :=
  τ'.width_le_iff.2 fun t ht =>
    let ⟨f, hf, hinj⟩ := h t ht
    (card_alive_le_of_injOn τ τ' f hf hinj).trans (τ.card_alive_le_width ht)

end Injection

section Sigma

variable {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ i, Fintype (P i)]

/-- The timeline of a disjoint union of pieces of qubits, one timeline per piece. -/
def sigma (τ : ∀ i, Timeline (P i)) : Timeline (Σ i, P i) where
  birth q := (τ q.1).birth q.2
  death q := (τ q.1).death q.2

theorem card_alive_sigma (τ : ∀ i, Timeline (P i)) (t : ℕ) :
    #((sigma τ).alive t) = ∑ i, #((τ i).alive t) := by
  classical
  have h : (sigma τ).alive t = univ.sigma fun i => (τ i).alive t := by
    ext ⟨i, q⟩
    simp [mem_alive, sigma]
  rw [h, card_sigma]

/-- The width of a disjoint union of pieces is at most the sum of the widths. -/
theorem width_sigma_le_sum (τ : ∀ i, Timeline (P i)) (D : ℕ) :
    (sigma τ).width D ≤ ∑ i, (τ i).width D :=
  (sigma τ).width_le_iff.2 fun t ht => by
    rw [card_alive_sigma]
    exact sum_le_sum fun i _ => (τ i).card_alive_le_width ht

/-- **Grouped reuse**: if the pieces are grouped by `g`, every qubit of the piece `i` lives
inside the time window `[a (g i), b (g i)]` of its group, and the windows of distinct groups are
disjoint, then the width of the union is at most the largest sum of the widths of the pieces of
one group. The pieces of one group may be alive together (Gottesman `arXiv:1310.2984v3`,
lines 511 and 515: ancillas for upcoming gates prepared in parallel). -/
theorem width_sigma_le_sup_sum {γ : Type*} [Fintype γ] [DecidableEq γ] (g : ι → γ)
    (τ : ∀ i, Timeline (P i)) {a b : γ → ℕ}
    (hwin : ∀ i q, a (g i) ≤ (τ i).birth q ∧ (τ i).death q ≤ b (g i))
    (hdisj : Pairwise fun c c' => b c < a c' ∨ b c' < a c) (D : ℕ) :
    (sigma τ).width D ≤ univ.sup fun c => ∑ i with g i = c, (τ i).width D := by
  refine (sigma τ).width_le_iff.2 fun t ht => ?_
  rw [card_alive_sigma]
  by_cases hne : ∃ i, ((τ i).alive t).Nonempty
  · obtain ⟨i, q, hq⟩ := hne
    have hi : a (g i) ≤ t ∧ t ≤ b (g i) := by
      have := (τ i).mem_alive.1 hq
      exact ⟨(hwin i q).1.trans this.1, this.2.trans (hwin i q).2⟩
    rw [← sum_filter_of_ne (p := fun j => g j = g i) fun j _ hj => ?_]
    · exact (sum_le_sum fun j _ => (τ j).card_alive_le_width ht).trans
        (le_sup (f := fun c => ∑ j with g j = c, (τ j).width D) (mem_univ (g i)))
    · obtain ⟨q', hq'⟩ := card_pos.1 (Nat.pos_of_ne_zero hj)
      have := (τ j).mem_alive.1 hq'
      have hj' : a (g j) ≤ t ∧ t ≤ b (g j) :=
        ⟨(hwin j q').1.trans this.1, this.2.trans (hwin j q').2⟩
      by_contra hji
      rcases hdisj hji with h | h <;> omega
  · push Not at hne
    rw [sum_eq_zero fun i _ => by rw [card_eq_zero]; exact hne i]
    exact Nat.zero_le _

/-- **Sequential reuse**: if every qubit of the piece `i` lives inside the time window
`[a i, b i]` and the windows of distinct pieces are disjoint, the width of the union is at most
the largest width of a piece (Gottesman `arXiv:1310.2984v3`, Section 6: the ancilla factories
run one after the other on the same qubits). -/
theorem width_sigma_le_sup (τ : ∀ i, Timeline (P i)) {a b : ι → ℕ}
    (hwin : ∀ i q, a i ≤ (τ i).birth q ∧ (τ i).death q ≤ b i)
    (hdisj : Pairwise fun i j => b i < a j ∨ b j < a i) (D : ℕ) :
    (sigma τ).width D ≤ univ.sup fun i => (τ i).width D := by
  classical
  simpa [sum_filter] using width_sigma_le_sup_sum id τ hwin hdisj D

/-- **Sequential reuse, counted in qubits**: for pieces with pairwise disjoint time windows the
width of the union is at most the largest number of qubits of a piece. -/
theorem width_sigma_le_sup_card (τ : ∀ i, Timeline (P i)) {a b : ι → ℕ}
    (hwin : ∀ i q, a i ≤ (τ i).birth q ∧ (τ i).death q ≤ b i)
    (hdisj : Pairwise fun i j => b i < a j ∨ b j < a i) (D : ℕ) :
    (sigma τ).width D ≤ univ.sup fun i => Fintype.card (P i) :=
  (width_sigma_le_sup τ hwin hdisj D).trans
    (Finset.sup_mono_fun fun i _ => (τ i).width_le_card D)

/-- **Grouped reuse, counted in qubits**: if the pieces are grouped by `g`, every qubit of the
piece `i` lives inside the time window `[a (g i), b (g i)]` of its group, and the windows of
distinct groups are disjoint, then the width of the union is at most the largest number of qubits
of the pieces of one group. With `g` injective this is sequential reuse
(`FTQCLean.Timeline.width_sigma_le_sup_card`). -/
theorem width_sigma_le_sup_fibre {γ : Type*} [Fintype γ] [DecidableEq γ] (g : ι → γ)
    (τ : ∀ i, Timeline (P i)) {a b : γ → ℕ}
    (hwin : ∀ i q, a (g i) ≤ (τ i).birth q ∧ (τ i).death q ≤ b (g i))
    (hdisj : Pairwise fun c c' => b c < a c' ∨ b c' < a c) (D : ℕ) :
    (sigma τ).width D ≤ univ.sup fun c => ∑ i with g i = c, Fintype.card (P i) :=
  (width_sigma_le_sup_sum g τ hwin hdisj D).trans
    (Finset.sup_mono_fun fun _ _ => sum_le_sum fun i _ => (τ i).width_le_card D)

end Sigma

/-! ### Timelines serving a layout -/

section Serves

variable {Loc Qb : Type*}

/-- **A timeline serves a layout** if every location acts on qubits alive at its time step, and
two locations at the same time step act on disjoint qubits. -/
structure Serves (τ : Timeline Qb) (S : CircuitLayout Loc Qb) : Prop where
  /-- A location acts on qubits alive at its time step. -/
  alive : ∀ l, ∀ q ∈ S.qubits l, τ.birth q ≤ S.time l ∧ S.time l ≤ τ.death q
  /-- Locations at the same time step act on disjoint qubits. -/
  disjoint : ∀ l l', l ≠ l' → S.time l = S.time l' → Disjoint (S.qubits l) (S.qubits l')

variable [Fintype Loc] [Fintype Qb] {τ : Timeline Qb} {S : CircuitLayout Loc Qb}

/-- **The qubits acted on at one time step are at most the qubits alive then.** -/
theorem Serves.sum_card_qubits_le (h : τ.Serves S) (t : ℕ) :
    ∑ l ∈ univ.filter (fun l => S.time l = t), #(S.qubits l) ≤ #(τ.alive t) := by
  classical
  rw [← card_biUnion fun l hl l' hl' hll' =>
    h.disjoint l l' hll' ((mem_filter.1 hl).2.trans (mem_filter.1 hl').2.symm)]
  refine card_le_card fun q hq => ?_
  obtain ⟨l, hl, hq⟩ := mem_biUnion.1 hq
  rw [← (mem_filter.1 hl).2]
  exact τ.mem_alive.2 (h.alive l q hq)

/-- **The qubits acted on at one time step `t ≤ D` are at most the width.** -/
theorem Serves.sum_card_qubits_le_width (h : τ.Serves S) {t D : ℕ} (ht : t ≤ D) :
    ∑ l ∈ univ.filter (fun l => S.time l = t), #(S.qubits l) ≤ τ.width D :=
  (h.sum_card_qubits_le t).trans (τ.card_alive_le_width ht)

end Serves

end Timeline

end FTQCLean

/-! ### The lifetime of the qubits of a layout -/

namespace CircuitLayout

open FTQCLean

variable {Loc Qb : Type*} [Fintype Loc] [DecidableEq Qb] (S : CircuitLayout Loc Qb)

/-- The locations acting on the qubit `q`. -/
def locsOf (q : Qb) : Finset Loc :=
  univ.filter fun l => q ∈ S.qubits l

/-- **The lifetime of the qubits of a layout**: a qubit is born at the first time step of a
location acting on it and dies at the last one; a qubit no location acts on is never alive
(birth `1`, death `0`). -/
def lifetime : Timeline Qb where
  birth q := if h : (S.locsOf q).Nonempty then (S.locsOf q).inf' h S.time else 1
  death q := (S.locsOf q).sup S.time

variable {S}

theorem mem_locsOf {q : Qb} {l : Loc} : l ∈ S.locsOf q ↔ q ∈ S.qubits l := by
  simp [locsOf]

theorem lifetime_birth_of_nonempty {q : Qb} (hne : (S.locsOf q).Nonempty) :
    S.lifetime.birth q = (S.locsOf q).inf' hne S.time := by
  simp only [lifetime, hne, ↓reduceDIte]

theorem lifetime_of_not_nonempty {q : Qb} (hne : ¬ (S.locsOf q).Nonempty) :
    S.lifetime.birth q = 1 ∧ S.lifetime.death q = 0 := by
  refine ⟨by simp only [lifetime, hne, ↓reduceDIte], ?_⟩
  rw [not_nonempty_iff_eq_empty] at hne
  simp [lifetime, hne]

theorem lifetime_birth_le {q : Qb} {l : Loc} (hq : q ∈ S.qubits l) :
    S.lifetime.birth q ≤ S.time l := by
  have hl : l ∈ S.locsOf q := mem_locsOf.2 hq
  rw [lifetime_birth_of_nonempty ⟨l, hl⟩]
  exact inf'_le _ hl

theorem le_lifetime_death {q : Qb} {l : Loc} (hq : q ∈ S.qubits l) :
    S.time l ≤ S.lifetime.death q :=
  le_sup (f := S.time) (mem_locsOf.2 hq)

/-- **The lifetime serves the layout** when locations at the same time step act on disjoint
qubits. -/
theorem lifetime_serves
    (h : ∀ l l', l ≠ l' → S.time l = S.time l' → Disjoint (S.qubits l) (S.qubits l')) :
    S.lifetime.Serves S :=
  ⟨fun _ _ hq => ⟨lifetime_birth_le hq, le_lifetime_death hq⟩, h⟩

variable [Fintype Qb]

/-- A qubit alive in the lifetime is acted on by a location. -/
theorem nonempty_locsOf_of_mem_alive {q : Qb} {t : ℕ} (hq : q ∈ S.lifetime.alive t) :
    (S.locsOf q).Nonempty := by
  obtain ⟨h₁, h₂⟩ := S.lifetime.mem_alive.1 hq
  by_contra hne
  have := lifetime_of_not_nonempty hne
  omega

/-- **The width of the lifetime is at most the qubit count**: reuse can only lower the space. -/
theorem width_lifetime_le_qubitCount (D : ℕ) : S.lifetime.width D ≤ S.qubitCount :=
  S.lifetime.width_le_iff.2 fun _ _ => card_le_card fun _ hq => by
    obtain ⟨l, hl⟩ := nonempty_locsOf_of_mem_alive hq
    exact S.mem_usedQubits.2 ⟨l, mem_locsOf.1 hl⟩

/-- **The lifetime is the least timeline serving the layout**: every qubit alive in the lifetime
at a time step is alive then in every timeline serving the layout. -/
theorem lifetime_alive_subset {τ : Timeline Qb} (h : τ.Serves S) (t : ℕ) :
    S.lifetime.alive t ⊆ τ.alive t := by
  intro q hq
  have hne := nonempty_locsOf_of_mem_alive hq
  obtain ⟨h₁, h₂⟩ := S.lifetime.mem_alive.1 hq
  rw [lifetime_birth_of_nonempty hne] at h₁
  obtain ⟨l₁, hl₁, he₁⟩ := exists_mem_eq_inf' hne S.time
  obtain ⟨l₂, hl₂, he₂⟩ := exists_mem_eq_sup (S.locsOf q) hne S.time
  have a₁ := (h.alive l₁ q (mem_locsOf.1 hl₁)).1
  have a₂ := (h.alive l₂ q (mem_locsOf.1 hl₂)).2
  have hd : S.lifetime.death q = S.time l₂ := he₂
  refine τ.mem_alive.2 ⟨?_, ?_⟩ <;> omega

/-- The width of the lifetime is at most the width of every timeline serving the layout. -/
theorem width_lifetime_le {τ : Timeline Qb} (h : τ.Serves S) (D : ℕ) :
    S.lifetime.width D ≤ τ.width D :=
  S.lifetime.width_le_iff.2 fun t ht =>
    (card_le_card (lifetime_alive_subset h t)).trans (τ.card_alive_le_width ht)

end CircuitLayout
