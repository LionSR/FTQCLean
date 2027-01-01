/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Reduce
import FTQCLean.FT.MeasurementFree.General.Measured.Gadgets
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Run

/-!
# Two gadgets with measurements one after the other (Section 10.2)

The gadget of an operation that is a product of elementary operations is the sequence of their
gadgets (Gottesman, Sections 10.2, 12.4.2, 13.3). In the lists of locations `MLoc` the gates
depend on the outcomes by the numbers of the measurements, so the second list is renumbered. If
both gadgets satisfy the GPP and the GCP, the sequence does so for the product of the logical
operators, with the sum of the numbers of faults.

## Main definitions

* `MLoc.renum`: a location whose earlier outcomes have other numbers.
* `MLoc.shift`: a location whose earlier outcomes are numbered from `l`.
* `MLoc.seq`: one program after another.
* `MLoc.cut`: the outcomes of the first program.
* `KitCode.ProgSim`: the GPP and the GCP of the gadgets of the locations on the logical qubits of
  some blocks.

## Main statements

* `MRun.seq_inv`: a run of two programs consists of a run of each.
* `KitCode.mul_mem_outs`: the GPP and the GCP of a product of gadgets.
* `KitCode.ProgSim.seq`: the GPP and the GCP of two gadgets on one block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, Theorem 10.1, Sections 10.2, 12.4, 13.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace MLoc

variable {A Bc : Type}

/-- **A location of a program whose earlier locations have other numbers**: its Pauli operators
read the outcome `i` at the number `ν i`. -/
def renum (ν : ℕ → ℕ) : MLoc A Bc → MLoc A Bc
  | pauli a f g => pauli a (fun r θ => f (fun i => r (ν i)) θ) fun r θ => g (fun i => r (ν i)) θ
  | idle a => idle a
  | cnot a b => cnot a b
  | had a => had a
  | prep0 a => prep0 a
  | prepT a => prepT a
  | phase a j => phase a j
  | cphase c a j => cphase c a j
  | meas a => meas a

/-- **A location of a program that starts at the location `l`**: its Pauli operators read the
earlier outcomes from the number `l` on. -/
def shift (l : ℕ) : MLoc A Bc → MLoc A Bc := renum (l + ·)

/-- **One program after another.** -/
def seq (P Q : List (MLoc A Bc)) : List (MLoc A Bc) := P ++ Q.map (shift P.length)

/-- The number of locations of two programs. -/
theorem length_seq (P Q : List (MLoc A Bc)) : (seq P Q).length = P.length + Q.length := by
  rw [seq, List.length_append, List.length_map]

/-- **The outcomes of the first `l` locations.** -/
def cut (l : ℕ) (r : ℕ → F2) (i : ℕ) : F2 := if i < l then r i else 0

/-- The two qubits of a `CNOT` differ. -/
theorem ok_renum {ν : ℕ → ℕ} {k : MLoc A Bc} (h : k.Ok) : (k.renum ν).Ok := by
  cases k <;> exact h

/-- The preparations of magic states. -/
theorem renum_eq_prepT {ν : ℕ → ℕ} {k : MLoc A Bc} {a : A} (h : k.renum ν = .prepT a) :
    k = .prepT a := by
  cases k <;> first | exact h | cases h

/-- The qubits of a location. -/
theorem wires_renum [DecidableEq A] (ν : ℕ → ℕ) (k : MLoc A Bc) : (k.renum ν).wires = k.wires := by
  cases k <;> rfl

/-- The measurements. -/
theorem isMeas_renum (ν : ℕ → ℕ) (k : MLoc A Bc) : (k.renum ν).isMeas = k.isMeas := by
  cases k <;> rfl

/-- The two qubits of a `CNOT` differ. -/
theorem ok_shift {l : ℕ} {k : MLoc A Bc} (h : k.Ok) : (k.shift l).Ok := ok_renum h

/-- The preparations of magic states. -/
theorem shift_eq_prepT {l : ℕ} {k : MLoc A Bc} {a : A} (h : k.shift l = .prepT a) :
    k = .prepT a := renum_eq_prepT h

end MLoc

section Run

variable {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] {p : A → C} {θ : Bc → F2}
  {l₀ : ℕ}

/-- **A location of a program with other numbers** with at most one fault. -/
theorem MStep.of_renum {ν : ℕ → ℕ} (hν : Function.Injective ν) {l : ℕ} {k : MLoc A Bc} {s : ℕ}
    {r r' : ℕ → F2} {B : Matrix (A → F2) (A → F2) ℂ} (h : MStep p θ (ν l) (k.renum ν) s r r' B) :
    MStep p θ l k s (fun i => r (ν i)) (fun i => r' (ν i)) B := by
  have hu : ∀ b, (fun i => Function.update r (ν l) b (ν i)) =
      Function.update (fun i => r (ν i)) l b := fun b =>
    Function.update_comp_eq_of_injective r hν l b
  cases h with
  | ok h =>
    refine .ok ?_
    cases k with
    | meas a =>
      obtain ⟨b, rfl, hB⟩ := h
      exact ⟨b, hu b, hB⟩
    | _ =>
      obtain ⟨rfl, hB⟩ := h
      exact ⟨rfl, hB⟩
  | fault hB hr =>
    rw [k.wires_renum ν] at hB
    rw [k.isMeas_renum ν] at hr
    refine .fault hB (hr.imp (fun h => by rw [h]) fun ⟨hm, b, hb⟩ => ⟨hm, b, ?_⟩)
    rw [hb, hu]

/-- **A run of the second program.** -/
theorem MRun.of_shift {P : List (MLoc A Bc)} : ∀ {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ}, MRun p θ (l₀ + l) (P.map (MLoc.shift l₀)) s r r' M →
      MRun p θ l P s (fun i => r (l₀ + i)) (fun i => r' (l₀ + i)) M := by
  induction P with
  | nil =>
    intro l s r r' M h
    cases h
    exact .nil _ _
  | cons k P ih =>
    intro l s r r' M h
    cases h with | cons h hr => exact .cons (h.of_renum (add_right_injective l₀)) (ih hr)

/-- **A run of one program after another consists of a run of each**; the outcomes of the first
are those of the first locations. -/
theorem MRun.seq_inv {P Q : List (MLoc A Bc)} {s : ℕ} {r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ 0 (MLoc.seq P Q) s 0 r' M) :
    ∃ s₁ s₂ M₁ M₂, MRun p θ 0 P s₁ 0 (MLoc.cut P.length r') M₁ ∧
      MRun p θ 0 Q s₂ 0 (fun i => r' (P.length + i)) M₂ ∧ s = s₁ + s₂ ∧ M = M₂ * M₁ := by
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

variable {A Lb Rq B : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb] [Fintype Rq]
  [DecidableEq Rq] [Fintype B] [DecidableEq B] (Cq : BlockCode (A → F2) Lb Rq)
  {pass : ℕ → Rq → Prop}

/-- Logical operators that are multiples of others give no more encoded states. -/
theorem outs_le_of_smul {r : B → ℕ} {𝓛 𝓛' : Set (Matrix (B → Lb) (B → Lb) ℂ)}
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
theorem mul_mem_outs {r₁ r₂ : B → ℕ} {𝓛₁ 𝓛₂ : Set (Matrix (B → Lb) (B → Lb) ℂ)}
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

/-! ### The gadgets of the locations on the logical qubits of some blocks -/

variable {Q C : Type} [Fintype Q] [DecidableEq Q] [DecidableEq C] (p : A → C)

/-- **The GPP and the GCP of the gadgets `prog k` of the locations `k` on the logical qubits `Q`**
(Gottesman, Definitions 10.10, 10.11): the logical qubit `q` is in the block `π q`, the
configurations of the logical qubits are the logical values of the blocks by `c`, the location acts
on logical qubits of every block, and `out a` is the logical outcome of a measurement of `a`. The
gadget of the preparation of a magic state has the properties without fault. The wires of a block
are held by registers, where `p` gives the register of each wire. -/
def ProgSim (pass : ℕ → Rq → Prop) (c : (B → Lb) ≃ (Q → F2)) (π : Q → B) (t : ℕ) {Bc : Type}
    (prog : MLoc Q Bc → List (MLoc (B × A) Bc)) (out : Q → (ℕ → F2) → F2) : Prop :=
  ∀ k : MLoc Q Bc, k.Ok → (∀ b, k ≠ .idle b) → (∀ b, ∃ q ∈ k.wires, π q = b) →
    ∀ (θ : Bc → F2) (r : B → ℕ) (s : ℕ), ((∃ b, k = .prepT b) → s = 0) → ∑ b, r b + s ≤ t →
      ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) → ∀ (r' : ℕ → F2)
        (M : Matrix (B × A → F2) (B × A → F2) ℂ), MRun (Prod.map id p) θ 0 (prog k) s 0 r' M →
          ∀ v : F2, (∀ a, k = .meas a → v = out a r') → M * encCol Cq ρ ∈
            outs Cq pass (fun _ => ∑ b, r b + s) ((fun L => L.submatrix c c) '' k.logSet θ v)

variable {Cq} {p} {c : (B → Lb) ≃ (Q → F2)} {π : Q → B} {t : ℕ} {Bc : Type}
  {prog : MLoc Q Bc → List (MLoc (B × A) Bc)} {out : Q → (ℕ → F2) → F2}

/-- **The GPP and the GCP of two gadgets on the only block, one after the other** (Gottesman,
Definitions 10.10, 10.11, Theorem 10.1): the outcomes of the first gadget are those of the first
locations. Only a run without faults may contain the preparation of a magic state. -/
theorem ProgSim.seq (H : ProgSim Cq p pass c π t prog out) (b₀ : B) (hb : ∀ b, b = b₀)
    {k₁ k₂ : MLoc Q Bc} (h₁ : k₁.Ok) (h₂ : k₂.Ok) (i₁ : ∀ b, k₁ ≠ .idle b)
    (i₂ : ∀ b, k₂ ≠ .idle b) (w₁ : k₁.wires.Nonempty) (w₂ : k₂.wires.Nonempty) {θ : Bc → F2}
    {r : B → ℕ} {s : ℕ} (hT : ((∃ b, k₁ = .prepT b) ∨ ∃ b, k₂ = .prepT b) → s = 0)
    (hs : ∑ b, r b + s ≤ t) {ρ : B → Rq} (hρ : ∀ b, pass (r b) (ρ b)) {r' : ℕ → F2}
    {M : Matrix (B × A → F2) (B × A → F2) ℂ}
    (h : MRun (Prod.map id p) θ 0 (MLoc.seq (prog k₁) (prog k₂)) s 0 r' M) {v₁ v₂ : F2}
    (hv₁ : ∀ a, k₁ = .meas a → v₁ = out a (MLoc.cut (prog k₁).length r'))
    (hv₂ : ∀ a, k₂ = .meas a → v₂ = out a fun i => r' ((prog k₁).length + i)) :
    M * encCol Cq ρ ∈ outs Cq pass (fun _ => ∑ b, r b + s) ((fun L => L.submatrix c c) ''
      {L | ∃ L₂ ∈ k₂.logSet θ v₂, ∃ L₁ ∈ k₁.logSet θ v₁, L = L₂ * L₁}) := by
  have hsum : ∀ f : B → ℕ, ∑ b, f b = f b₀ := fun f =>
    Fintype.sum_eq_single b₀ fun b h => absurd (hb b) h
  have hw : ∀ k : MLoc Q Bc, k.wires.Nonempty → ∀ b, ∃ q ∈ k.wires, π q = b :=
    fun k ⟨q, hq⟩ b => ⟨q, hq, (hb _).trans (hb b).symm⟩
  obtain ⟨s₁, s₂, M₁, M₂, H1, H2, rfl, rfl⟩ := h.seq_inv
  have key := mul_mem_outs Cq (H k₁ h₁ i₁ (hw _ w₁) θ r s₁ (fun h => by
      have := hT (Or.inl h)
      omega) (by omega) ρ hρ _ _ H1 v₁ hv₁) fun ρ' hρ' => by
    have h3 := H k₂ h₂ i₂ (hw _ w₂) θ (fun _ => ∑ b, r b + s₁) s₂ (fun h => by
      have := hT (Or.inr h)
      omega) (by rw [hsum]; omega) ρ' hρ' _ _ H2 v₂ hv₂
    rwa [hsum fun _ => ∑ b, r b + s₁, Nat.add_assoc] at h3
  refine outs_le_of_smul Cq ?_ key
  rintro _ ⟨_, ⟨L₂, hL₂, rfl⟩, _, ⟨L₁, hL₁, rfl⟩, rfl⟩
  exact ⟨1, _, ⟨_, ⟨L₂, hL₂, L₁, hL₁, rfl⟩, rfl⟩, by
    rw [one_smul, Matrix.submatrix_mul_equiv]⟩

omit [Fintype Q] [DecidableEq Q] in
/-- Logical operators that are multiples of `N` give the encoded states of `N`. -/
theorem outs_image_le {r : B → ℕ} {𝓛 : Set (Matrix (Q → F2) (Q → F2) ℂ)}
    {N : Matrix (Q → F2) (Q → F2) ℂ} (h : ∀ L ∈ 𝓛, ∃ a : ℂ, L = a • N) :
    outs Cq pass r ((fun L => L.submatrix c c) '' 𝓛) ≤ outs Cq pass r {N.submatrix c c} :=
  outs_le_of_smul Cq (by
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨a, rfl⟩ := h L hL
    exact ⟨a, _, rfl, rfl⟩)

end KitCode

/-- **The gadgets of a kit with one logical qubit in a block satisfy the GPP and the GCP**
(Gottesman, Definitions 10.10, 10.11). -/
theorem MeasKit.progSim {t : ℕ} (K : MeasKit t) (B Bc : Type) [Fintype B] [DecidableEq B] :
    ProgSim K.code id K.pass (Equiv.refl (B → F2)) id t (K.prog (Bc := Bc)) fun _ => K.out := by
  intro k hk hi hw θ r s hT hs ρ hρ r' M h v hv
  have h1 := K.sim k hk hi (eq_univ_of_forall fun b => by
    obtain ⟨q, hq, rfl⟩ := hw b
    exact hq) θ r s hT hs ρ hρ r' M h
  have h2 : k.logSet θ (K.out r') = k.logSet θ v := by
    cases k with
    | meas a => rw [hv a rfl]
    | _ => exact Set.ext fun L => exists_congr fun r₁ => and_congr_right fun _ =>
        ⟨fun _ h => absurd h Bool.false_ne_true, fun _ h => absurd h Bool.false_ne_true⟩
  rw [h2] at h1
  exact (Set.image_id (k.logSet θ v)).symm ▸ h1

end HilbertMB
