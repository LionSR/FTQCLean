/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitReduce
import FTQCLean.FT.MFGeneral.MeasKit
import FTQCLean.FT.MFGeneral.StabRun

/-!
# Two gadgets with measurements one after the other (Section 10.2)

The gadget of an operation that is a product of elementary operations is the sequence of their
gadgets (Gottesman, Sections 10.2, 12.4.2, 13.3). In the lists of locations `MLoc` the gates
depend on the outcomes by the numbers of the measurements, so the second list is renumbered. If
both gadgets satisfy the GPP and the GCP, the sequence does so for the product of the logical
operators, with the sum of the numbers of faults.

## Main definitions

* `MLoc.shift`: a location whose earlier outcomes are numbered from `l`.
* `MLoc.seq`: one program after another.
* `MLoc.cut`: the outcomes of the first program.

## Main statements

* `MRun.seq_inv`: a run of two programs consists of a run of each.
* `KitCode.mul_mem_outs`: the GPP and the GCP of a product of gadgets.
* `MeasKit.sim_seq`: the GPP and the GCP of two gadgets of a kit on one block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, Theorem 10.1, Sections 10.2, 12.4, 13.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace MLoc

variable {A Bc : Type}

/-- **A location of a program that starts at the location `l`**: its Pauli operators read the
earlier outcomes from the number `l` on. -/
def shift (l : ℕ) : MLoc A Bc → MLoc A Bc
  | pauli a f g => pauli a (fun r θ => f (fun i => r (l + i)) θ) fun r θ => g (fun i => r (l + i)) θ
  | idle a => idle a
  | cnot a b => cnot a b
  | had a => had a
  | prep0 a => prep0 a
  | prepT a => prepT a
  | phase a j => phase a j
  | cphase c a j => cphase c a j
  | meas a => meas a

/-- **One program after another.** -/
def seq (P Q : List (MLoc A Bc)) : List (MLoc A Bc) := P ++ Q.map (shift P.length)

/-- The number of locations of two programs. -/
theorem length_seq (P Q : List (MLoc A Bc)) : (seq P Q).length = P.length + Q.length := by
  rw [seq, List.length_append, List.length_map]

/-- **The outcomes of the first `l` locations.** -/
def cut (l : ℕ) (r : ℕ → F2) (i : ℕ) : F2 := if i < l then r i else 0

/-- The two qubits of a `CNOT` differ. -/
theorem ok_shift {l : ℕ} {k : MLoc A Bc} (h : k.Ok) : (k.shift l).Ok := by
  cases k <;> exact h

/-- The preparations of magic states. -/
theorem shift_eq_prepT {l : ℕ} {k : MLoc A Bc} {a : A} (h : k.shift l = .prepT a) :
    k = .prepT a := by
  cases k <;> first | exact h | cases h

/-- The qubits of a location. -/
theorem wires_shift [DecidableEq A] (l : ℕ) (k : MLoc A Bc) : (k.shift l).wires = k.wires := by
  cases k <;> rfl

/-- The measurements. -/
theorem isMeas_shift (l : ℕ) (k : MLoc A Bc) : (k.shift l).isMeas = k.isMeas := by
  cases k <;> rfl

end MLoc

section Run

variable {A Bc : Type} [Fintype A] [DecidableEq A] {θ : Bc → F2} {l₀ : ℕ}

/-- Changing the outcome `l₀ + l` changes the outcome `l` of the second program. -/
theorem update_add (r : ℕ → F2) (l : ℕ) (b : F2) :
    (fun i => Function.update r (l₀ + l) b (l₀ + i)) =
      Function.update (fun i => r (l₀ + i)) l b := by
  funext i
  by_cases h : i = l
  · rw [h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]

/-- **A location of the second program** with at most one fault. -/
theorem MStep.of_shift {l : ℕ} {k : MLoc A Bc} {s : ℕ} {r r' : ℕ → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (h : MStep θ (l₀ + l) (k.shift l₀) s r r' B) :
    MStep θ l k s (fun i => r (l₀ + i)) (fun i => r' (l₀ + i)) B := by
  cases h with
  | ok h =>
    refine .ok ?_
    cases k with
    | meas a =>
      obtain ⟨b, rfl, hB⟩ := h
      exact ⟨b, update_add r l b, hB⟩
    | _ =>
      obtain ⟨rfl, hB⟩ := h
      exact ⟨rfl, hB⟩
  | fault hB hr =>
    rw [k.wires_shift l₀] at hB
    rw [k.isMeas_shift l₀] at hr
    refine .fault hB (hr.imp (fun h => by rw [h]) fun ⟨hm, b, hb⟩ => ⟨hm, b, ?_⟩)
    rw [hb, update_add]

/-- **A run of the second program.** -/
theorem MRun.of_shift {P : List (MLoc A Bc)} : ∀ {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ}, MRun θ (l₀ + l) (P.map (MLoc.shift l₀)) s r r' M →
      MRun θ l P s (fun i => r (l₀ + i)) (fun i => r' (l₀ + i)) M := by
  induction P with
  | nil =>
    intro l s r r' M h
    cases h
    exact .nil _ _
  | cons k P ih =>
    intro l s r r' M h
    cases h with | cons h hr => exact .cons h.of_shift (ih hr)

/-- **A run of one program after another consists of a run of each**; the outcomes of the first
are those of the first locations. -/
theorem MRun.seq_inv {P Q : List (MLoc A Bc)} {s : ℕ} {r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun θ 0 (MLoc.seq P Q) s 0 r' M) :
    ∃ s₁ s₂ M₁ M₂, MRun θ 0 P s₁ 0 (MLoc.cut P.length r') M₁ ∧
      MRun θ 0 Q s₂ 0 (fun i => r' (P.length + i)) M₂ ∧ s = s₁ + s₂ ∧ M = M₂ * M₁ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, hM⟩ := h.append_inv
  rw [Nat.zero_add] at h2
  have e1 : r₁ = MLoc.cut P.length r' := by
    funext i
    rw [MLoc.cut]
    split_ifs with hi
    · exact (h2.agree (Or.inl hi)).symm
    · exact h1.agree (Or.inr (by omega))
  have e2 : (fun i => r₁ (P.length + i)) = 0 := by
    funext i
    rw [e1, MLoc.cut, ite_eq_right (by omega)]
    rfl
  have h3 := MRun.of_shift (l := 0) h2
  rw [e2] at h3
  exact ⟨s₁, s₂, M₁, M₂, e1 ▸ h1, h3, hs, hM⟩

end Run

namespace KitCode

variable {A Rq B : Type} [Fintype A] [DecidableEq A] [Fintype Rq] [DecidableEq Rq] [Fintype B]
  [DecidableEq B] (Cq : BlockCode (A → F2) F2 Rq) {pass : ℕ → Rq → Prop}

/-- Logical operators that are multiples of others give no more encoded states. -/
theorem outs_le_of_smul {r : B → ℕ} {𝓛 𝓛' : Set (Matrix (B → F2) (B → F2) ℂ)}
    (h : ∀ L ∈ 𝓛, ∃ c : ℂ, ∃ L' ∈ 𝓛', L = c • L') : outs Cq pass r 𝓛 ≤ outs Cq pass r 𝓛' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ρ, hρ, L, hL, rfl⟩
  obtain ⟨c, L', hL', rfl⟩ := h L hL
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, hρ, L', hL', rfl⟩)

/-- **The GPP and the GCP of a product of gadgets** (Gottesman, Theorem 10.1): if `M₁` applies
the logical operators `𝓛₁` with output filters `r₁`, and `M₂` applies the logical operators `𝓛₂`
to all encoded states that pass the filters `r₁`, the product applies the products of the logical
operators. -/
theorem mul_mem_outs {r₁ r₂ : B → ℕ} {𝓛₁ 𝓛₂ : Set (Matrix (B → F2) (B → F2) ℂ)}
    {M₁ M₂ : Matrix (B × A → F2) (B × A → F2) ℂ} {ρ : B → Rq}
    (h₁ : M₁ * encCol Cq ρ ∈ outs Cq pass r₁ 𝓛₁)
    (h₂ : ∀ ρ', (∀ b, pass (r₁ b) (ρ' b)) → M₂ * encCol Cq ρ' ∈ outs Cq pass r₂ 𝓛₂) :
    M₂ * M₁ * encCol Cq ρ ∈
      outs Cq pass r₂ {L | ∃ L₂ ∈ 𝓛₂, ∃ L₁ ∈ 𝓛₁, L = L₂ * L₁} := by
  have key : ∀ T ∈ outs Cq pass r₁ 𝓛₁, M₂ * T ∈
      outs Cq pass r₂ {L | ∃ L₂ ∈ 𝓛₂, ∃ L₁ ∈ 𝓛₁, L = L₂ * L₁} := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨ρ', hρ', L₁, hL₁, rfl⟩ := hT
      rw [← Matrix.mul_assoc]
      have h3 := h₂ ρ' hρ'
      generalize M₂ * encCol Cq ρ' = T' at h3
      induction h3 using Submodule.span_induction with
      | mem T' hT' =>
        obtain ⟨ρ'', hρ'', L₂, hL₂, rfl⟩ := hT'
        exact Submodule.subset_span
          ⟨ρ'', hρ'', _, ⟨L₂, hL₂, L₁, hL₁, rfl⟩, Matrix.mul_assoc _ _ _⟩
      | zero => exact (Matrix.zero_mul L₁).symm ▸ Submodule.zero_mem _
      | add T T' _ _ h h' => exact (Matrix.add_mul T T' L₁).symm ▸ Submodule.add_mem _ h h'
      | smul c T _ h => exact (Matrix.smul_mul c T L₁).symm ▸ Submodule.smul_mem _ c h
    | zero => exact (Matrix.mul_zero M₂).symm ▸ Submodule.zero_mem _
    | add T T' _ _ h h' => exact (Matrix.mul_add M₂ T T').symm ▸ Submodule.add_mem _ h h'
    | smul c T _ h => exact (Matrix.mul_smul M₂ c T).symm ▸ Submodule.smul_mem _ c h
  rw [Matrix.mul_assoc]
  exact key _ h₁

end KitCode

/-- **The GPP and the GCP of two gadgets of a kit on one block, one after the other** (Gottesman,
Definitions 10.10, 10.11, Theorem 10.1): the outcomes of the first gadget are those of the first
locations. Only a run without faults may contain the preparation of a magic state. -/
theorem MeasKit.sim_seq {t : ℕ} (K : MeasKit t) {Bc : Type} {k₁ k₂ : MLoc (Fin 1) Bc}
    (h₁ : k₁.Ok) (h₂ : k₂.Ok) (i₁ : ∀ b, k₁ ≠ .idle b) (i₂ : ∀ b, k₂ ≠ .idle b) {θ : Bc → F2}
    {r : Fin 1 → ℕ} {s : ℕ} (hT : ((∃ b, k₁ = .prepT b) ∨ ∃ b, k₂ = .prepT b) → s = 0)
    (hs : ∑ b, r b + s ≤ t) {ρ : Fin 1 → K.Rq} (hρ : ∀ b, K.pass (r b) (ρ b)) {r' : ℕ → F2}
    {M : Matrix (Fin 1 × K.A → F2) (Fin 1 × K.A → F2) ℂ}
    (h : MRun θ 0 (MLoc.seq (K.prog k₁) (K.prog k₂)) s 0 r' M) :
    M * encCol K.code ρ ∈ outs K.code K.pass (fun _ => ∑ b, r b + s)
      {L | ∃ L₂ ∈ k₂.logSet θ (K.out fun i => r' ((K.prog k₁).length + i)),
        ∃ L₁ ∈ k₁.logSet θ (K.out (MLoc.cut (K.prog k₁).length r')), L = L₂ * L₁} := by
  have hw : ∀ k : MLoc (Fin 1) Bc, k.wires = univ := fun k => by
    refine eq_univ_of_forall fun x => ?_
    rw [Subsingleton.elim x 0]
    cases k <;> simp [MLoc.wires, Subsingleton.elim _ (0 : Fin 1)]
  obtain ⟨s₁, s₂, M₁, M₂, H1, H2, rfl, rfl⟩ := h.seq_inv
  refine mul_mem_outs K.code (K.sim k₁ h₁ i₁ (hw _) θ r s₁ (fun h => ?_) (by omega) ρ hρ _ _ H1)
    fun ρ' hρ' => ?_
  · have := hT (Or.inl h)
    omega
  · have h3 := K.sim k₂ h₂ i₂ (hw _) θ (fun _ => ∑ b, r b + s₁) s₂ (fun h => by
      have := hT (Or.inr h)
      omega) (by rw [Fin.sum_univ_one]; omega) ρ' hρ' _ _ H2
    rwa [Fin.sum_univ_one, Nat.add_assoc] at h3

end HilbertMB
