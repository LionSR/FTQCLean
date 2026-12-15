/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Resources.Timeline
import FTQCLean.FT.HGPSingleShotStagger

/-!
# Qubits alive at a time in the staggered block architecture

Gottesman's space overhead counts the qubits that exist at the same time (`arXiv:1310.2984v3`,
Theorem 1, Section 7). With syndrome extraction on one slot of blocks at a time (eq. (39),
`FTQCLean.FT.HGPSingleShotStagger`), the syndrome ancillas of a block exist only during the slot
of that block, so at any time only `⌈B / s⌉` blocks carry ancillas. This file builds the timeline
(`FTQCLean.Timeline`, `FTQCLean.FT.Resources.Timeline`) of the protocol and bounds its width.

The qubits are of three kinds (`protocolTimeline`):

* **data qubits** `Qd`, alive at every time step `0, …, D`;
* **syndrome ancillas** `(t, i, a) : Fin T × β × A`, the ancilla of check `a` of block `i` in round
  `t`; a round has `s · S₀` time steps and block `i` uses the slot `slot i < s` of it, so the
  ancilla lives on `[(t s + slot i) S₀, (t s + slot i) S₀ + S₀ - 1]` (`ancTimeline`). A fresh
  ancilla per round is the same as one reused ancilla: the windows of different rounds are
  disjoint;
* **tower qubits** `Σ k, P k`: a family of pieces (the ancilla factories that will supply the
  teleported gates), each with its own timeline inside a window `[a k, b k]`, the windows pairwise
  disjoint (sequential reuse of the factory space).

`width_protocolTimeline_le`: the width is at most
`|Qd| + max_σ #{i : slot i = σ} · |A| + max_k |P k|`. For `slot = modSlot` and the blocks of
`hgp H H` this is `B N + ⌈B / s⌉ (|κ × ι| + |ι × κ|) + max_k |P k|`
(`hgp_width_protocolTimeline_le`), the count of Gottesman's eq. (39) with bare ancillas.

The CNOTs of the staggered schedule are inside the windows (`mem_alive_ancTimeline_stagger`):
the ancilla of a check of block `i` in round `t` is alive at the global time step
`t · s S₀ + stagger slot τ₀ (i, j) q` of each of its CNOTs.

**Scope restriction (bare ancillas, no time for preparation and gates between rounds):** one bare
ancilla per check (not the cat states of eq. (37)); the preparation and measurement of an ancilla
are taken inside its slot of `S₀` time steps (choose `S₀` one or two larger than the CNOT depth to
give them their own steps); the gate steps and transversal measurements between rounds, and the
tower windows, are placed by the caller: `D`, `a` and `b` are parameters, and the data qubits are
alive throughout.

## Main definitions

* `SingleShotSpace.dataTimeline`, `SingleShotSpace.ancTimeline`,
  `SingleShotSpace.protocolTimeline`.

## Main statements

* `SingleShotSpace.mem_alive_ancTimeline`, `SingleShotSpace.mem_alive_ancTimeline_stagger`.
* `SingleShotSpace.card_alive_ancTimeline_le`.
* `SingleShotSpace.width_protocolTimeline_le`, `SingleShotSpace.width_protocolTimeline_modSlot_le`,
  `SingleShotSpace.hgp_width_protocolTimeline_le`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Section 7,
eqs. (37)–(39).
-/

open Finset FTQCLean ExtractionSchedule

namespace SingleShotSpace

/-- The quotient and remainder of `t s + σ` by `s` for `σ < s`. -/
theorem eq_of_mul_add_eq {s t t' σ σ' : ℕ} (hσ : σ < s) (hσ' : σ' < s)
    (h : t * s + σ = t' * s + σ') : t = t' ∧ σ = σ' := by
  have hs : 0 < s := (Nat.zero_le _).trans_lt hσ
  have h1 : (t * s + σ) / s = t ∧ (t * s + σ) % s = σ :=
    (Nat.div_mod_unique hs).2 ⟨by ring, hσ⟩
  have h2 : (t * s + σ) / s = t' ∧ (t * s + σ) % s = σ' :=
    (Nat.div_mod_unique hs).2 ⟨by rw [h]; ring, hσ'⟩
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- **The data qubits**: alive at every time step `0, …, D`. -/
def dataTimeline (Qd : Type*) (D : ℕ) : Timeline Qd where
  birth _ := 0
  death _ := D

theorem mem_alive_dataTimeline {Qd : Type*} [Fintype Qd] {D t : ℕ} (ht : t ≤ D) (q : Qd) :
    q ∈ (dataTimeline Qd D).alive t :=
  (dataTimeline Qd D).mem_alive.2 ⟨Nat.zero_le _, ht⟩

variable {β A : Type*}

/-- **The syndrome ancillas of the staggered extraction** (Gottesman, arXiv:1310.2984,
Section 7, eq. (39)). The ancilla `(t, i, a)` of check `a` of block `i` in round `t` is alive
during the slot `slot i` of round `t`: the `S₀` time steps from `(t s + slot i) S₀` on, a round
having `s S₀` time steps. -/
def ancTimeline (T S₀ s : ℕ) (slot : β → Fin s) (A : Type*) : Timeline (Fin T × β × A) where
  birth x := (x.1 * s + slot x.2.1) * S₀
  death x := (x.1 * s + slot x.2.1) * S₀ + (S₀ - 1)

/-- An ancilla is alive at `u` iff its round and slot index the block of `S₀` steps
containing `u`. -/
theorem mem_alive_ancTimeline [Fintype β] [Fintype A] {T S₀ s : ℕ} (hS₀ : 0 < S₀)
    (slot : β → Fin s) (u : ℕ) (x : Fin T × β × A) :
    x ∈ (ancTimeline T S₀ s slot A).alive u ↔ (x.1 : ℕ) * s + slot x.2.1 = u / S₀ := by
  rw [Timeline.mem_alive]
  simp only [ancTimeline]
  generalize (x.1 : ℕ) * s + slot x.2.1 = k
  constructor
  · rintro ⟨h1, h2⟩
    exact (Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; omega)).symm
  · rintro rfl
    have h := Nat.lt_div_mul_add (a := u) hS₀
    exact ⟨Nat.div_mul_le_self u S₀, by omega⟩

/-- **The CNOTs of the staggered schedule are inside the ancilla windows**: the ancilla of check
`j` of block `i` in round `t` is alive at the global time step `t s S₀ + stagger slot τ₀ (i, j) q`
of its CNOT with the data qubit `q`. -/
theorem mem_alive_ancTimeline_stagger [Fintype β] {C Q : Type*} [Fintype C] {T S₀ s : ℕ}
    (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) (t : Fin T) (i : β) (j : C) (q : β × Q) :
    ((t, i, j) : Fin T × β × C) ∈ (ancTimeline T S₀ s slot C).alive
      (t * (s * S₀) + stagger slot τ₀ (i, j) q) := by
  rw [Timeline.mem_alive]
  simp only [ancTimeline, stagger_val]
  have h := (τ₀ j q.2).isLt
  constructor
  · rw [add_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  · rw [add_mul, mul_assoc]
    omega

/-- **At most one slot of blocks carries ancillas at a time**: the ancillas alive at a time
step are those of one round and of the blocks of one slot, at most
`max_σ #{i : slot i = σ} · |A|`. -/
theorem card_alive_ancTimeline_le [Fintype β] [Fintype A] {T S₀ s : ℕ} (hS₀ : 0 < S₀)
    (slot : β → Fin s) (u : ℕ) :
    #((ancTimeline T S₀ s slot A).alive u) ≤
      (univ.sup fun σ => #(univ.filter fun i => slot i = σ)) * Fintype.card A := by
  classical
  set X := (ancTimeline T S₀ s slot A).alive u
  rcases X.eq_empty_or_nonempty with hX | ⟨x₀, hx₀⟩
  · rw [hX, card_empty]
    exact Nat.zero_le _
  have key : ∀ x ∈ X, x.1 = x₀.1 ∧ slot x.2.1 = slot x₀.2.1 := fun x hx => by
    have h := ((mem_alive_ancTimeline hS₀ slot u x).1 hx).trans
      ((mem_alive_ancTimeline hS₀ slot u x₀).1 hx₀).symm
    obtain ⟨h1, h2⟩ := eq_of_mul_add_eq (slot x.2.1).isLt (slot x₀.2.1).isLt h
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  calc #X ≤ #((univ.filter fun i => slot i = slot x₀.2.1) ×ˢ (univ : Finset A)) := by
        refine card_le_card_of_injOn (fun x => x.2) (fun x hx => ?_) (fun x hx y hy h => ?_)
        · have := key x (Finset.mem_coe.1 hx)
          simp [this.2]
        · exact Prod.ext ((key x (Finset.mem_coe.1 hx)).1.trans
            (key y (Finset.mem_coe.1 hy)).1.symm) h
    _ = #(univ.filter fun i => slot i = slot x₀.2.1) * Fintype.card A := by
        rw [card_product, card_univ]
    _ ≤ _ := Nat.mul_le_mul_right _
        (le_sup (f := fun σ => #(univ.filter fun i => slot i = σ)) (mem_univ _))

/-- **The timeline of the protocol**: the data qubits `Qd` alive on `[0, D]`, the syndrome
ancillas of the staggered extraction of `T` rounds, and the tower qubits `Σ k, P k` with their
own timelines `τT`. -/
def protocolTimeline (Qd : Type*) (A : Type*) (D T S₀ s : ℕ) (slot : β → Fin s) {ιT : Type*}
    {P : ιT → Type*} (τT : ∀ k, Timeline (P k)) :
    Timeline (Qd ⊕ (Fin T × β × A) ⊕ Σ k, P k) :=
  (dataTimeline Qd D).sum ((ancTimeline T S₀ s slot A).sum (Timeline.sigma τT))

/-- **The width of the protocol** (Gottesman, arXiv:1310.2984, Section 7, eq. (39)): at most the
data qubits, plus the ancillas of the largest slot of blocks, plus the largest tower piece, when
the tower pieces have pairwise disjoint windows. -/
theorem width_protocolTimeline_le (Qd : Type*) [Fintype Qd] [Fintype β] [Fintype A]
    {D T S₀ s : ℕ} (hS₀ : 0 < S₀) (slot : β → Fin s)
    {ιT : Type*} [Fintype ιT] {P : ιT → Type*} [∀ k, Fintype (P k)] (τT : ∀ k, Timeline (P k))
    {a b : ιT → ℕ} (hwin : ∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k)
    (hdisj : Pairwise fun k l => b k < a l ∨ b l < a k) (D' : ℕ) :
    (protocolTimeline Qd A D T S₀ s slot τT).width D' ≤
      Fintype.card Qd + (univ.sup fun σ => #(univ.filter fun i => slot i = σ)) *
        Fintype.card A + univ.sup fun k => Fintype.card (P k) := by
  refine ((dataTimeline Qd D).width_sum_le _ D').trans ?_
  rw [add_assoc]
  refine Nat.add_le_add ((dataTimeline Qd D).width_le_card D') ?_
  refine ((ancTimeline T S₀ s slot A).width_sum_le _ D').trans (Nat.add_le_add ?_
    (Timeline.width_sigma_le_sup_card τT hwin hdisj D'))
  exact (ancTimeline T S₀ s slot A).width_le_iff.2 fun u _ => card_alive_ancTimeline_le hS₀ slot u

/-- **The width with the slots `i mod s`**: at most `|Qd| + ⌈B / s⌉ |A| + max_k |P k|`. -/
theorem width_protocolTimeline_modSlot_le (Qd : Type*) [Fintype Qd] [Fintype A]
    {B D T S₀ s : ℕ} (hS₀ : 0 < S₀) (hs : 0 < s)
    {ιT : Type*} [Fintype ιT] {P : ιT → Type*} [∀ k, Fintype (P k)] (τT : ∀ k, Timeline (P k))
    {a b : ιT → ℕ} (hwin : ∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k)
    (hdisj : Pairwise fun k l => b k < a l ∨ b l < a k) (D' : ℕ) :
    (protocolTimeline Qd A D T S₀ s (modSlot hs B) τT).width D' ≤
      Fintype.card Qd + (B + s - 1) / s * Fintype.card A +
        univ.sup fun k => Fintype.card (P k) := by
  refine (width_protocolTimeline_le Qd hS₀ (modSlot hs B) τT hwin hdisj D').trans ?_
  gcongr
  exact Finset.sup_le fun σ _ => card_filter_modSlot_le hs B σ

/-- **The width of the staggered architecture on `B` blocks of `hgp H H`** (Gottesman,
arXiv:1310.2984, Section 7, eq. (39), with bare ancillas): data qubits `Fin B × Qb κ ι`,
ancillas of both check types `κ × ι` and `ι × κ` of the blocks, extracted on the blocks with
`i mod s` fixed at a time, and tower pieces with pairwise disjoint windows. The width is at most
`B N + ⌈B / s⌉ (|κ × ι| + |ι × κ|) + max_k |P k|`. -/
theorem hgp_width_protocolTimeline_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    {B D T S₀ s : ℕ} (hS₀ : 0 < S₀) (hs : 0 < s)
    {ιT : Type*} [Fintype ιT] {P : ιT → Type*} [∀ k, Fintype (P k)] (τT : ∀ k, Timeline (P k))
    {a b : ιT → ℕ} (hwin : ∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k)
    (hdisj : Pairwise fun k l => b k < a l ∨ b l < a k) (D' : ℕ) :
    (protocolTimeline (Fin B × HGPSSF.Qb κ ι) ((κ × ι) ⊕ (ι × κ)) D T S₀ s (modSlot hs B)
        τT).width D' ≤
      B * Fintype.card (HGPSSF.Qb κ ι) +
        (B + s - 1) / s * (Fintype.card (κ × ι) + Fintype.card (ι × κ)) +
        univ.sup fun k => Fintype.card (P k) := by
  have h := width_protocolTimeline_modSlot_le (Fin B × HGPSSF.Qb κ ι) (A := (κ × ι) ⊕ (ι × κ))
    (B := B) (D := D) (T := T) hS₀ hs τT hwin hdisj D'
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum (α := κ × ι)] at h

end SingleShotSpace
