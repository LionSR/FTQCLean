/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabKet
import FTQCLean.FT.MFGeneral.StabRun
import FTQCLean.Stabilizer.ColumnWeight
/-!
# The parity checks of a cat state (Section 12.2.3)

Gottesman, Section 12.2.3, measures the generators of a stabilizer with cat states, one ancilla
qubit for each data qubit. Here the cat state is made from `|+…+⟩` by the measurement of the
parities of its qubits with a single ancilla, repeated until `t + 1` rounds in a row agree. The
data qubits, the qubits of the cat state and the ancilla of the parities are `w : D ⊕ D ⊕ Unit ↪ V`.

A fault changes one qubit of the cat state, up to phases, since the locations act on the basis
states. This file computes the action of the parity checks on basis states.

## Main definitions and statements

* `dW`, `cW`, `qW`: the three groups of qubits; `conf`: the basis states of the ancillas.
* `chk`, `chkR`, `chkV`: the check of a parity, a round of the checks, its outcomes.
* `chkR_ideal`: the action of a round without fault.
* `Quiet`, `quiet_run`: a run with `s` faults of locations that act on the basis states changes at
  most `s` qubits of the cat state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

/-- A membership in a span under an operator, from the generators. -/
theorem mul_mem_of_span {α J : Type} [Fintype α] {M : Matrix α α ℂ} {G : Set (Matrix α J ℂ)}
    {S : Submodule ℂ (Matrix α J ℂ)} (h : ∀ g ∈ G, M * g ∈ S) {v : Matrix α J ℂ}
    (hv : v ∈ Submodule.span ℂ G) : M * v ∈ S := by
  induction hv using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [Matrix.mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Matrix.mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ha

variable {D V J Bc : Type} (w : D ⊕ D ⊕ Unit ↪ V)

/-! ### The qubits -/

/-- The data qubits. -/
def dW : D ↪ V := Function.Embedding.inl.trans w

/-- The qubits of the cat state. -/
def cW : D ↪ V := (Function.Embedding.inl.trans Function.Embedding.inr).trans w

/-- The ancilla of the parity checks. -/
def qW : V := w (.inr (.inr ()))

/-- A cat qubit is not a data qubit. -/
theorem cW_ne_dW (x y : D) : cW w x ≠ dW w y := fun h => by
  simpa using w.injective h

/-- The ancilla is not a data qubit. -/
theorem qW_ne_dW (y : D) : qW w ≠ dW w y := fun h => by
  simpa using w.injective h

/-- A cat qubit is not the ancilla. -/
theorem cW_ne_qW (x : D) : cW w x ≠ qW w := fun h => by
  simpa using w.injective h

/-- **The registers of the wires**: `p` gives the register of each wire and `q` the column of each
data qubit. Two wires held by the same register are of the same kind (data, cat state, ancilla)
and in the same column. -/
def Spaced {C Q : Type} (p : V → C) (q : D → Q) (w : D ⊕ D ⊕ Unit ↪ V) : Prop :=
  ∀ a b, p (w a) = p (w b) → Sum.map q (Sum.map q id) a = Sum.map q (Sum.map q id) b

/-- One wire in each register. -/
theorem spaced_id : Spaced id id w := fun a b h => by rw [w.injective h]

variable {w} {C Q : Type} {p : V → C} {q : D → Q}

/-- Data qubits of the same register are in the same column. -/
theorem Spaced.dat (hw : Spaced p q w) {x y : D} (h : p (dW w x) = p (dW w y)) : q x = q y := by
  simpa using hw (.inl x) (.inl y) h

/-- Cat qubits of the same register are in the same column. -/
theorem Spaced.cat (hw : Spaced p q w) {x y : D} (h : p (cW w x) = p (cW w y)) : q x = q y := by
  simpa using hw (.inr (.inl x)) (.inr (.inl y)) h

/-- A cat qubit and a data qubit are in different registers. -/
theorem Spaced.cat_ne_dat (hw : Spaced p q w) (x y : D) : p (cW w x) ≠ p (dW w y) := fun h => by
  simpa using hw (.inr (.inl x)) (.inl y) h

/-- The ancilla and a data qubit are in different registers. -/
theorem Spaced.anc_ne_dat (hw : Spaced p q w) (y : D) : p (qW w) ≠ p (dW w y) := fun h => by
  simpa using hw (.inr (.inr ())) (.inl y) h

/-- A cat qubit and the ancilla are in different registers. -/
theorem Spaced.cat_ne_anc (hw : Spaced p q w) (x : D) : p (cW w x) ≠ p (qW w) := fun h => by
  simpa using hw (.inr (.inl x)) (.inr (.inr ())) h

variable (w)

/-- The cat qubits are not among the data qubits. -/
theorem cW_notMem (x : D) : cW w x ∉ Set.range (dW w) := fun ⟨y, h⟩ => cW_ne_dW w x y h.symm

/-- The ancilla is not among the data qubits. -/
theorem qW_notMem : qW w ∉ Set.range (dW w) := fun ⟨y, h⟩ => qW_ne_dW w y h.symm

variable [DecidableEq V]

/-- **The basis state** with the cat qubits `f`, the ancilla `u`, and the other qubits `z`. -/
noncomputable def conf (z : V → F2) (f : D → F2) (u : F2) : V → F2 :=
  Function.extend (cW w) f (Function.update z (qW w) u)

/-- The values of the cat qubits. -/
theorem conf_cW (z : V → F2) (f : D → F2) (u : F2) (x : D) : conf w z f u (cW w x) = f x :=
  (cW w).injective.extend_apply _ _ _

/-- The values of the qubits outside the cat qubits. -/
theorem conf_of_notMem (z : V → F2) (f : D → F2) (u : F2) {v : V} (hv : ∀ x, cW w x ≠ v) :
    conf w z f u v = Function.update z (qW w) u v :=
  Function.extend_apply' _ _ _ fun ⟨x, h⟩ => hv x h

/-- The value of the ancilla. -/
theorem conf_qW (z : V → F2) (f : D → F2) (u : F2) : conf w z f u (qW w) = u := by
  rw [conf_of_notMem w z f u (cW_ne_qW w), Function.update_self]

/-- Every basis state is given by its values. -/
theorem conf_self (z : V → F2) : conf w z (fun x => z (cW w x)) (z (qW w)) = z := by
  funext v
  by_cases h : ∃ x, cW w x = v
  · obtain ⟨x, rfl⟩ := h
    rw [conf_cW]
  · rw [conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩, Function.update_eq_self]

/-- A change of the ancilla. -/
theorem update_conf_qW (z : V → F2) (f : D → F2) (u y : F2) :
    Function.update (conf w z f u) (qW w) y = conf w z f y := by
  funext v
  by_cases hq : v = qW w
  · rw [hq, Function.update_self, conf_qW]
  · rw [Function.update_of_ne hq]
    by_cases h : ∃ x, cW w x = v
    · obtain ⟨x, rfl⟩ := h
      rw [conf_cW, conf_cW]
    · rw [conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩,
        conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩, Function.update_of_ne hq,
        Function.update_of_ne hq]

/-- A change of a cat qubit. -/
theorem update_conf_cW [DecidableEq D] (z : V → F2) (f : D → F2) (u : F2) (x : D) (y : F2) :
    Function.update (conf w z f u) (cW w x) y = conf w z (Function.update f x y) u := by
  funext v
  by_cases h : ∃ x', cW w x' = v
  · obtain ⟨x', rfl⟩ := h
    rw [conf_cW]
    by_cases hx : x' = x
    · rw [hx, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx ((cW w).injective h),
        conf_cW]
  · rw [Function.update_of_ne fun hv => h ⟨x, hv.symm⟩,
      conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩,
      conf_of_notMem w _ _ _ fun x hx => h ⟨x, hx⟩]

/-! ### The parity checks -/

variable [Fintype V]

/-- **The check of the parity of the cat qubits `x₀` and `x`** with the ancilla (Gottesman,
Section 12.2.3). -/
def chk (x₀ x : D) : List (MLoc V Bc) :=
  [.prep0 (qW w), .cnot (cW w x₀) (qW w), .cnot (cW w x) (qW w), .meas (qW w)]

variable {w} {θ : Bc → F2} {C Q : Type} [DecidableEq C] [DecidableEq Q] {p : V → C} {q : D → Q}

/-- **A parity check without fault** on a basis state. -/
theorem chk_ideal {x₀ x : D} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (chk w x₀ x) 0 r r' M) :
    ∃ e : F2, ∀ (z : V → F2) (f : D → F2) (u : F2) (T : Matrix (D → F2) J ℂ),
      M * ket (dW w) (conf w z f u) T =
        if u = e ∧ f x₀ + f x = r' (l + 3) then ket (dW w) (conf w z f (f x₀ + f x)) T else 0 := by
  classical
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
  obtain ⟨s₃, s₄, r₂, M₃, M₄, h3, h4, hs', rfl⟩ := h2.cons_inv
  obtain ⟨s₅, s₆, r₃, M₅, M₆, h5, h6, hs'', rfl⟩ := h4.cons_inv
  replace h6 := h6.single_inv
  obtain rfl : s₁ = 0 := by omega
  obtain rfl : s₃ = 0 := by omega
  obtain rfl : s₅ = 0 := by omega
  obtain rfl : s₆ = 0 := by omega
  cases h1 with | ok h1 => ?_
  cases h3 with | ok h3 => ?_
  cases h5 with | ok h5 => ?_
  cases h6 with | ok h6 => ?_
  obtain ⟨rfl, e, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨b, rfl, rfl⟩ := h6
  refine ⟨e, fun z f u T => ?_⟩
  have hc : ∀ (y : D) (u : F2), Clifford.cnotMap (cW w y) (qW w) (conf w z f u) =
    conf w z f (u + f y) :=
    fun y u => by rw [Clifford.cnotMap, conf_qW, conf_cW, update_conf_qW]
  have hq := qW_notMem w
  have hb : ∀ r : ℕ → F2, Function.update r (l + 1 + 1 + 1) b (l + 3) = b := fun r =>
    Function.update_self ..
  rw [hb, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, on1_mul_ket_off hq, conf_qW]
  by_cases hu : u = e
  · rw [sum_eq_single (0 : F2)]
    · rw [MLoc.ketbra, of_apply, ite_eq_left hu, ite_eq_left rfl, one_smul, update_conf_qW,
        cnot_mul_ket_off (cW_ne_qW w x₀) (cW_notMem w x₀) hq, hc,
        cnot_mul_ket_off (cW_ne_qW w x) (cW_notMem w x) hq, hc, zero_add, on1_mul_ket_off hq,
        conf_qW]
      by_cases hf : f x₀ + f x = b
      · rw [ite_eq_left ⟨hu, hf⟩, sum_eq_single b]
        · rw [hf, Matrix.single_apply_same, one_smul, update_conf_qW]
        · intro y _ hy
          rw [Matrix.single_apply_of_row_ne hy.symm, zero_smul]
        · exact fun h => absurd (mem_univ _) h
      · rw [ite_eq_right fun h => hf h.2]
        exact sum_eq_zero fun y _ => by
          rw [Matrix.single_apply, ite_eq_right fun h => hf h.2.symm, zero_smul]
    · intro y _ hy
      rw [MLoc.ketbra, of_apply, ite_eq_left hu, ite_eq_right hy, zero_smul]
    · exact fun h => absurd (mem_univ _) h
  · rw [ite_eq_right fun h => hu h.1, sum_eq_zero fun y _ => by
      rw [MLoc.ketbra, of_apply, ite_eq_right hu, zero_smul]]
    simp only [Matrix.mul_zero]

variable [Fintype D] [DecidableEq D] (w)

/-- The list of the data qubits. -/
noncomputable def sites (D : Type) [Fintype D] : List D := (univ : Finset D).toList

omit [DecidableEq D] in
/-- Every data qubit is in the list. -/
theorem mem_sites (x : D) : x ∈ sites D := mem_toList.2 (mem_univ x)

omit [DecidableEq D] in
/-- The data qubits are listed once. -/
theorem nodup_sites : (sites D).Nodup := nodup_toList _

/-- **A round of the parity checks.** -/
noncomputable def chkR (x₀ : D) : ℕ → List (MLoc V Bc) :=
  forE (fun x _ => chk w x₀ x) (sites D)

/-- **The outcomes of a round of the parity checks** that starts at the location `l`. -/
noncomputable def chkV (x₀ : D) (l : ℕ) (r : ℕ → F2) : D → F2 :=
  valE (fun x _ => chk (Bc := Bc) w x₀ x) (fun _ m r => r (m + 3)) (sites D) l r

omit [Fintype V] [DecidableEq V] in
/-- The outcomes of a round are read from its locations. -/
theorem chkV_congr {x₀ : D} {l : ℕ} {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (chkR (Bc := Bc) w x₀ l).length → r i = r' i) :
    chkV (Bc := Bc) w x₀ l r = chkV (Bc := Bc) w x₀ l r' :=
  valE_congr (fun _ l _ _ h => h (l + 3) (by omega) (by
    change l + 3 < l + 4
    omega)) _ _ h

variable {w}

omit [Fintype D] in
/-- **A round of the parity checks without fault** on a basis state: it keeps the state if the
parities are the outcomes. The state of the ancilla after the round is the same for all these
states. -/
theorem chkR_ideal_aux {x₀ : D} (ks : List D) (hks : ks.Nodup) {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (forE (fun x _ => chk w x₀ x) ks l) 0 r r' M) (u : F2) :
    ∃ (a : ℂ) (u' : F2), ∀ (z : V → F2) (f : D → F2) (T : Matrix (D → F2) J ℂ),
      ((∀ x ∈ ks, f x₀ + f x =
          valE (fun x _ => chk (Bc := Bc) w x₀ x) (fun _ m r => r (m + 3)) ks l r' x) →
        M * ket (dW w) (conf w z f u) T = a • ket (dW w) (conf w z f u') T) ∧
      ((¬ ∀ x ∈ ks, f x₀ + f x =
          valE (fun x _ => chk (Bc := Bc) w x₀ x) (fun _ m r => r (m + 3)) ks l r' x) →
        M * ket (dW w) (conf w z f u) T = 0) := by
  induction ks generalizing l r M u with
  | nil =>
    cases h
    exact ⟨1, u, fun z f T => ⟨fun _ => by rw [Matrix.one_mul, one_smul],
      fun h => absurd (fun x hx => absurd hx List.not_mem_nil) h⟩⟩
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.append_inv
    obtain rfl : s₁ = 0 := by omega
    obtain rfl : s₂ = 0 := by omega
    obtain ⟨e, he⟩ := chk_ideal (J := J) h1
    obtain ⟨a, u', ha⟩ := ih (List.nodup_cons.1 hks).2 h2 (r₁ (l + 3))
    have h3 : r' (l + 3) = r₁ (l + 3) := h2.agree (.inl (by
      change l + 3 < l + 4
      omega))
    have h4 : ∀ f : D → F2, (∀ x ∈ k :: ks, f x₀ + f x = valE (fun x _ => chk (Bc := Bc) w x₀ x)
        (fun _ m r => r (m + 3)) (k :: ks) l r' x) ↔ f x₀ + f k = r₁ (l + 3) ∧
        ∀ x ∈ ks, f x₀ + f x = valE (fun x _ => chk (Bc := Bc) w x₀ x)
          (fun _ m r => r (m + 3)) ks (l + (chk (Bc := Bc) w x₀ k).length) r' x := fun f => by
      rw [List.forall_mem_cons, valE, Function.update_self, h3]
      exact and_congr_right fun _ => forall₂_congr fun x hx => by
        rw [Function.update_of_ne fun h : x = k => (List.nodup_cons.1 hks).1 (h ▸ hx)]
    by_cases hu : u = e
    · refine ⟨a, u', fun z f T => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [h4] at h
        rw [Matrix.mul_assoc, he, ite_eq_left ⟨hu, h.1⟩, h.1, (ha z f T).1 h.2]
      · rw [h4] at h
        rw [Matrix.mul_assoc, he]
        by_cases hf : f x₀ + f k = r₁ (l + 3)
        · rw [ite_eq_left ⟨hu, hf⟩, hf, (ha z f T).2 fun h' => h ⟨hf, h'⟩]
        · rw [ite_eq_right fun h => hf h.2, Matrix.mul_zero]
    · have h5 : ∀ (z : V → F2) (f : D → F2) (T : Matrix (D → F2) J ℂ),
          M₂ * M₁ * ket (dW w) (conf w z f u) T = 0 := fun z f T => by
        rw [Matrix.mul_assoc, he, ite_eq_right fun h => hu h.1, Matrix.mul_zero]
      exact ⟨0, u, fun z f T => ⟨fun _ => by rw [h5, zero_smul], fun _ => h5 z f T⟩⟩

/-- **A round of the parity checks without fault** on a basis state. -/
theorem chkR_ideal {x₀ : D} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (chkR w x₀ l) 0 r r' M) (u : F2) :
    ∃ (a : ℂ) (u' : F2), ∀ (z : V → F2) (f : D → F2) (T : Matrix (D → F2) J ℂ),
      M * ket (dW w) (conf w z f u) T =
        if (fun x => f x₀ + f x) = chkV (Bc := Bc) w x₀ l r' then
          a • ket (dW w) (conf w z f u') T else 0 := by
  obtain ⟨a, u', ha⟩ := chkR_ideal_aux (J := J) (sites D) nodup_sites h u
  refine ⟨a, u', fun z f T => ?_⟩
  by_cases hf : (fun x => f x₀ + f x) = chkV (Bc := Bc) w x₀ l r'
  · rw [ite_eq_left hf]
    exact (ha z f T).1 fun x _ => congrFun hf x
  · rw [ite_eq_right hf]
    exact (ha z f T).2 fun h => hf (funext fun x => h x (mem_sites x))

/-! ### Faults -/

omit [Fintype D] [DecidableEq D] in
/-- **A fault on ancillas** changes their basis states only. -/
theorem mul_ket_off {w : D ⊕ D ⊕ Unit ↪ V} [Finite D] {B : Matrix (V → F2) (V → F2) ℂ}
    {S : Finset V} (hB : Matrix.IsSupportedOn (X := fun _ : V => F2) B S)
    (hS : ∀ x, dW w x ∉ S) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    B * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, (∀ v, v ∉ S → z' v = z v) ∧
      N = ket (dW w) z' T} := by
  classical
  have := Fintype.ofFinite D
  refine Submodule.span_le.2 ?_ (mul_ket_mem_span hB z T)
  rintro _ ⟨z', E, hz', hE, rfl⟩
  have h1 : E = GenPauli.scalar E.phase :=
    GenPauli.ext (funext fun x => (hE x (hS x)).1) (funext fun x => (hE x (hS x)).2) rfl
  rw [h1, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, ket_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z', hz', rfl⟩)

/-- **The number of columns in which two basis states differ on the cat qubits.** -/
def catDist (q : D → Q) (w : D ⊕ D ⊕ Unit ↪ V) (z z' : V → F2) : ℕ :=
  colCard q (univ.filter fun x => z' (cW w x) ≠ z (cW w x))

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- A basis state agrees with itself on the cat qubits. -/
theorem catDist_self (z : V → F2) : catDist q w z z = 0 :=
  colCard_eq_zero q fun _ h => (mem_filter.1 h).2 rfl

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- The triangle inequality for the number of different cat qubits. -/
theorem catDist_triangle (z z' z'' : V → F2) :
    catDist q w z z'' ≤ catDist q w z z' + catDist q w z' z'' := by
  refine colCard_le_add q fun x hx => ?_
  rw [mem_filter, mem_filter]
  by_cases h : z' (cW w x) = z (cW w x)
  · exact .inr ⟨mem_univ _, h ▸ (mem_filter.1 hx).2⟩
  · exact .inl ⟨mem_univ _, h⟩

/-- The locations of the parity checks. -/
def Quiet (w : D ⊕ D ⊕ Unit ↪ V) (k : MLoc V Bc) : Prop :=
  k = .prep0 (qW w) ∨ (∃ x, k = .cnot (cW w x) (qW w)) ∨ k = .meas (qW w)

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- The locations of a round of parity checks. -/
theorem quiet_of_mem {x₀ : D} {l : ℕ} {k : MLoc V Bc} (h : k ∈ chkR w x₀ l) : Quiet w k := by
  obtain ⟨x, -, -, h⟩ := mem_forE h
  simp only [chk, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr rfl)

omit [DecidableEq D] in
/-- One location of the parity checks changes the cat qubits of at most one column, and none without
fault. -/
theorem quiet_step (hw : Spaced p q w) {k : MLoc V Bc} (hk : Quiet w k) {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MStep p θ l k s r r' M) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, catDist q w z z' ≤ s ∧
      N = ket (dW w) z' T} := by
  classical
  have hq := qW_notMem w
  have hon : ∀ N : Matrix F2 F2 ℂ, on1 (qW w) N * ket (dW w) z T ∈
      Submodule.span ℂ
      {N | ∃ z' : V → F2, catDist q w z z' ≤ 0 ∧ N = ket (dW w) z' T} := fun N => by
    rw [on1_mul_ket_off hq]
    refine sum_mem fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    refine le_of_eq (colCard_eq_zero q fun x h => (mem_filter.1 h).2 ?_)
    rw [Function.update_of_ne (cW_ne_qW w x)]
  cases h with
  | ok h =>
    rcases hk with rfl | ⟨x, rfl⟩ | rfl
    · obtain ⟨-, e, rfl⟩ := h
      exact hon _
    · obtain ⟨-, rfl⟩ := h
      rw [cnot_mul_ket_off (cW_ne_qW w x) (cW_notMem w x) hq]
      refine Submodule.subset_span ⟨_, le_of_eq (colCard_eq_zero q
        fun y h => (mem_filter.1 h).2 ?_), rfl⟩
      rw [Clifford.cnotMap, Function.update_of_ne (cW_ne_qW w y)]
    · obtain ⟨b, -, rfl⟩ := h
      exact hon _
  | fault hB _ =>
    obtain ⟨X, hX, hkX⟩ : ∃ X : Finset D, colCard q X ≤ 1 ∧
        ∀ v ∈ spread p k.wires, p (qW w) = p v ∨ ∃ x ∈ X, p (cW w x) = p v := by
      have h0 : ∀ v ∈ spread p {qW w}, p (qW w) = p v ∨ ∃ x ∈ (∅ : Finset D), p (cW w x) = p v :=
        fun v hv => by
          obtain ⟨a, ha, h⟩ := mem_spread.1 hv
          exact .inl (mem_singleton.1 ha ▸ h)
      rcases hk with rfl | ⟨x, rfl⟩ | rfl
      · exact ⟨∅, Nat.zero_le _, h0⟩
      · refine ⟨{x}, colCard_le_one (q x) fun y hy => by rw [mem_singleton.1 hy], fun v hv => ?_⟩
        obtain ⟨a, ha, h⟩ := mem_spread.1 hv
        rcases mem_insert.1 ha with rfl | ha
        · exact .inr ⟨x, mem_singleton_self x, h⟩
        · exact .inl (mem_singleton.1 ha ▸ h)
      · exact ⟨∅, Nat.zero_le _, h0⟩
    refine Submodule.span_le.2 ?_ (mul_ket_off hB (fun x hx => ?_) z T)
    · rintro _ ⟨z', hz', rfl⟩
      refine Submodule.subset_span ⟨z', (card_le_card fun c hc => ?_).trans hX, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      by_contra hxX
      refine (mem_filter.1 hx).2 (hz' _ fun h => ?_)
      rcases hkX _ h with h | ⟨x', hx', h⟩
      · exact hw.cat_ne_anc x h.symm
      · exact hxX (mem_image.2 ⟨x', hx', hw.cat h⟩)
    · rcases hkX _ hx with h | ⟨x', -, h⟩
      · exact hw.anc_ne_dat x h
      · exact hw.cat_ne_dat x' x h

omit [DecidableEq D] in
/-- **The parity checks with `s` faults change the cat qubits of at most `s` columns.** -/
theorem quiet_run (hw : Spaced p q w) {P : List (MLoc V Bc)} (hP : ∀ k ∈ P, Quiet w k) {l s : ℕ}
    {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l P s r r' M) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, catDist q w z z' ≤ s ∧
      N = ket (dW w) z' T} := by
  induction h generalizing z with
  | nil =>
    rw [Matrix.one_mul]
    exact Submodule.subset_span ⟨z, (catDist_self z).le, rfl⟩
  | @cons l k L s₁ s₂ r r₁ r' B₁ B₂ h hr ih =>
    rw [Matrix.mul_assoc]
    refine mul_mem_of_span ?_ (quiet_step hw (hP k List.mem_cons_self) h z T)
    rintro _ ⟨z', hz', rfl⟩
    refine Submodule.span_mono ?_ (ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) z')
    rintro _ ⟨z'', hz'', rfl⟩
    exact ⟨z'', (catDist_triangle z z' z'').trans (Nat.add_le_add hz' hz''), rfl⟩

end StabKit

end HilbertMB
