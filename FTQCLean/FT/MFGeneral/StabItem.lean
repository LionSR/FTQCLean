/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabPrepIdeal
/-!
# Pauli gates controlled by a cat state (Section 12.2.3)

Gottesman, Section 12.2.3. The eigenvalue of a Pauli operator is measured with a cat state: every
qubit of the cat state controls a one-qubit Pauli gate on one data qubit. A fault then spreads to
one data qubit only. The gates are made of `CNOT`, Hadamard and phase gates; they may depend on a
classical bit.

## Main definitions and statements

* `Item`: a one-qubit Pauli gate or a phase, controlled by a cat qubit; `Item.prog`, `Item.val`.
* `itV`: the product of the Pauli operators of a list of items.
* `items_run`: the items with `s` faults.
* `items_ideal`: the items without fault.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

/-- A run without fault of a location followed by a program. -/
theorem MRun.cons_ideal {A Bc : Type} [Fintype A] [DecidableEq A] {θ : Bc → F2} {k : MLoc A Bc}
    {P : List (MLoc A Bc)} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (A → F2) (A → F2) ℂ}
    (h : MRun θ l (k :: P) 0 r r' M) : ∃ r₁ M₁ M₂, k.Ideal θ l r r₁ M₁ ∧
      MRun θ (l + 1) P 0 r₁ r' M₂ ∧ M = M₂ * M₁ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
  obtain rfl : s₁ = 0 := by omega
  obtain rfl : s₂ = 0 := by omega
  cases h1 with | ok h1 => exact ⟨r₁, M₁, M₂, h1, h2, rfl⟩

/-- A run without fault of two programs. -/
theorem MRun.append_ideal {A Bc : Type} [Fintype A] [DecidableEq A] {θ : Bc → F2}
    {P Q : List (MLoc A Bc)} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (A → F2) (A → F2) ℂ}
    (h : MRun θ l (P ++ Q) 0 r r' M) : ∃ r₁ M₁ M₂, MRun θ l P 0 r r₁ M₁ ∧
      MRun θ (l + P.length) Q 0 r₁ r' M₂ ∧ M = M₂ * M₁ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.append_inv
  obtain rfl : s₁ = 0 := by omega
  obtain rfl : s₂ = 0 := by omega
  exact ⟨r₁, M₁, M₂, h1, h2, rfl⟩

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

variable {D V J Bc : Type}

/-- The kinds of one-qubit gates controlled by a cat qubit. -/
inductive Knd
  /-- The Pauli operator `X`. -/
  | X
  /-- The Pauli operator `Z`. -/
  | Z
  /-- The phase `i ^ j`. -/
  | ph (j : ZMod 4)

/-- **A one-qubit gate controlled by the cat qubit `x`** (Gottesman, Section 12.2.3), applied only
if the bit `e` is `1` when there is one. -/
structure Item (D Bc : Type) where
  /-- The condition. -/
  e : Option Bc
  /-- The site. -/
  x : D
  /-- The gate. -/
  k : Knd

/-- The value of a condition. -/
def ev (θ : Bc → F2) (e : Option Bc) : F2 := e.elim 1 θ

/-- The phase gate on the qubit `a` under a condition. -/
def phG {A : Type} (a : A) (j : ZMod 4) : Option Bc → MLoc A Bc
  | none => .phase a j
  | some c => .cphase c a j

/-- **The controlled `Z` gate** made of phase gates and `CNOT`, under a condition. -/
def czG {A : Type} (e : Option Bc) (a b : A) : List (MLoc A Bc) :=
  [phG a 1 e, phG b 1 e, .cnot a b, phG b 3 e, .cnot a b]

variable [DecidableEq D] [Fintype D]

/-- The Pauli operator `P` if `b = 1`. -/
def pw (P : Pauli D) (b : F2) : Pauli D := if b = 1 then P else 1

/-- The program of an item. -/
def Item.prog (w : D ⊕ D ⊕ Unit ↪ V) (i : Item D Bc) : List (MLoc V Bc) :=
  match i.k with
  | .X => .had (dW w i.x) :: (czG i.e (cW w i.x) (dW w i.x) ++ [.had (dW w i.x)])
  | .Z => czG i.e (cW w i.x) (dW w i.x)
  | .ph j => [phG (cW w i.x) j i.e]

/-- **The Pauli operator of an item.** -/
def Item.val (θ : Bc → F2) (i : Item D Bc) : Pauli D :=
  pw (match i.k with
    | .X => GenPauli.ofX (Pi.single i.x 1)
    | .Z => GenPauli.ofZ (Pi.single i.x 1)
    | .ph j => GenPauli.scalar j) (ev θ i.e)

/-- **The product of the Pauli operators of items**, the first one applied first. -/
def itV (θ : Bc → F2) : List (Item D Bc) → Pauli D
  | [] => 1
  | i :: is => itV θ is * i.val θ

omit [DecidableEq D] in
/-- The power of a product. -/
theorem pw_mul (P Q : Pauli D) (b : F2) : pw (P * Q) b = pw P b * pw Q b := by
  unfold pw
  split_ifs
  · rfl
  · rw [one_mul]

/-- The operator of an item acts on its site. -/
theorem Item.val_mem (θ : Bc → F2) (i : Item D Bc) :
    i.val θ ∈ (GenPauli.supportedOn {i.x} : Subgroup (Pauli D)) := by
  rw [GenPauli.mem_supportedOn]
  intro y hy
  have hy' : y ≠ i.x := hy
  rcases i with ⟨e, x, _ | _ | j⟩ <;> simp only [Item.val, pw] <;> split_ifs <;>
    simp [Pi.single_eq_of_ne hy']

omit [DecidableEq D] in
/-- A power of an element of a subgroup is in the subgroup. -/
theorem pw_mem {P : Pauli D} {H : Subgroup (Pauli D)} (h : P ∈ H) (b : F2) : pw P b ∈ H := by
  unfold pw
  split_ifs
  · exact h
  · exact H.one_mem

section Gates

variable [DecidableEq V] [Fintype V] {θ : Bc → F2} {w : D ⊕ D ⊕ Unit ↪ V}

/-- The operator of a phase gate under a condition. -/
theorem phG_ideal {A : Type} [Fintype A] [DecidableEq A] {a : A} {j : ZMod 4} {e : Option Bc}
    {l : ℕ} {r r' : ℕ → F2} {B : Matrix (A → F2) (A → F2) ℂ} (h : (phG a j e).Ideal θ l r r' B) :
    r' = r ∧ B = on1 a (phaseM (if ev θ e = 1 then j else 0)) := by
  cases e with
  | none => exact h
  | some c => exact h

/-- The Pauli operator `X^a Z^b` on one qubit. -/
theorem toMatrix_single (x : D) (a b : F2) :
    toMatrix (GenPauli.ofX (Pi.single x a) * GenPauli.ofZ (Pi.single x b) : Pauli D) =
      on1 x (pauli1 a b) := by
  ext σ τ
  rw [Pauli.toMatrix_apply, on1, of_apply]
  have h0 : (GenPauli.ofX (Pi.single x a) * GenPauli.ofZ (Pi.single x b) : Pauli D).phase = 0 := by
    simp
  have h1 : (GenPauli.ofX (Pi.single x a) * GenPauli.ofZ (Pi.single x b) : Pauli D).x =
      Pi.single x a := by simp
  have h2 : (GenPauli.ofX (Pi.single x a) * GenPauli.ofZ (Pi.single x b) : Pauli D).z =
      Pi.single x b := by simp
  rw [h0, h1, h2, ZMod.val_zero, pow_zero, one_mul, single_dotProduct, pauli1, of_apply]
  have h3 : σ = τ + Pi.single x a ↔ (∀ y, y ≠ x → σ y = τ y) ∧ σ x = τ x + a := by
    constructor
    · rintro rfl
      exact ⟨fun y hy => by rw [Pi.add_apply, Pi.single_eq_of_ne hy, add_zero], by
        rw [Pi.add_apply, Pi.single_eq_same]⟩
    · rintro ⟨h, h'⟩
      funext y
      by_cases hy : y = x
      · rw [hy, h', Pi.add_apply, Pi.single_eq_same]
      · rw [h y hy, Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
  have h4 : ((-1 : ℂ)) ^ (b * τ x).val = if b = 1 ∧ τ x = 1 then -1 else 1 := by
    generalize τ x = c
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [ZMod.val_one]
  rw [h4]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left h]
    exact ite_congr (propext (h3.trans (and_iff_right h))) (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h3.1 h').1]

/-- The Pauli operator `X^a` on one qubit. -/
theorem toMatrix_ofX_single (x : D) (a : F2) :
    toMatrix (GenPauli.ofX (Pi.single x a) : Pauli D) = on1 x (pauli1 a 0) := by
  rw [← toMatrix_single, Pi.single_zero, GenPauli.ofZ_zero, mul_one]

/-- The Pauli operator `Z^b` on one qubit. -/
theorem toMatrix_ofZ_single (x : D) (b : F2) :
    toMatrix (GenPauli.ofZ (Pi.single x b) : Pauli D) = on1 x (pauli1 0 b) := by
  rw [← toMatrix_single, Pi.single_zero, GenPauli.ofX_zero, one_mul]

/-- The phase gates and the `CNOT` gates of a controlled `Z` gate, on the data qubit. -/
theorem cz_matrix (c e : F2) :
    (if c = 1 ∧ e = 1 then Complex.I else 1) • (pauli1 c 0 *
      (phaseM (if e = 1 then 3 else 0) * (pauli1 c 0 * phaseM (if e = 1 then 1 else 0)))) =
        pauli1 0 (if c = 1 then e else 0) := by
  have h2 : (1 + 1 : F2) = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one e with rfl | rfl <;> ext a b <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Matrix.mul_apply, pauli1, phaseM, diagonal_apply, h1, h3, hI, h2]

/-- **Hadamard gates turn `Z` into `X`.** -/
theorem had_pauli1_had (b : F2) : hadM * (pauli1 0 b * hadM) = pauli1 b 0 := by
  have h0 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by rw [← mul_inv, h0]
  have h3 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have h1 : (1 + 1 : F2) = 0 := rfl
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> ext a c <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [Matrix.mul_apply, pauli1, hadM, hb, SteaneCh.sum_F2, h1, h2, h3,
      PauliFrame.ECCircuit.sgn_one]

/-- **The controlled `Z` gate without fault** applies `Z` to the data qubit if the condition holds
and the cat qubit is in the state `1`. -/
theorem czG_ideal {x : D} {e : Option Bc} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun θ l (czG e (cW w x) (dW w x)) 0 r r' M)
    (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T = ket (dW w) z (toMatrix (pw (GenPauli.ofZ (Pi.single x (ev θ e)))
      (z (cW w x)) : Pauli D) * T) := by
  obtain ⟨r₁, B₁, M₁, h1, k1, rfl⟩ := h.cons_ideal
  obtain ⟨r₂, B₂, M₂, h2, k2, rfl⟩ := k1.cons_ideal
  obtain ⟨r₃, B₃, M₃, h3, k3, rfl⟩ := k2.cons_ideal
  obtain ⟨r₄, B₄, M₄, h4, k4, rfl⟩ := k3.cons_ideal
  obtain ⟨r₅, B₅, M₅, h5, k5, rfl⟩ := k4.cons_ideal
  cases k5
  obtain ⟨-, rfl⟩ := phG_ideal h1
  obtain ⟨-, rfl⟩ := phG_ideal h2
  obtain ⟨-, rfl⟩ := h3
  obtain ⟨-, rfl⟩ := phG_ideal h4
  obtain ⟨-, rfl⟩ := h5
  simp only [Matrix.mul_assoc, Matrix.one_mul]
  have hc := cW_notMem w x
  have h6 : on1 (cW w x) (phaseM (if ev θ e = 1 then 1 else 0)) * ket (dW w) z T =
      (if z (cW w x) = 1 ∧ ev θ e = 1 then Complex.I else 1) • ket (dW w) z T := by
    rw [on1_mul_ket_off hc, sum_eq_single (z (cW w x))]
    · rw [Function.update_eq_self, phaseM, diagonal_apply_eq]
      congr 1
      rcases F2.eq_zero_or_eq_one (z (cW w x)) with h | h <;>
        rcases F2.eq_zero_or_eq_one (ev θ e) with h' | h' <;>
        simp [h, h', show (1 : ZMod 4).val = 1 from rfl]
    · intro y _ hy
      rw [phaseM, diagonal_apply_ne _ hy, zero_smul]
    · exact fun h => absurd (mem_univ _) h
  rw [h6]
  simp only [Matrix.mul_smul, on1_mul_ket_on, cnot_mul_ket_on hc, toMatrix_ofX_single, ← ket_smul,
    ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 2
  have h7 : toMatrix (pw (GenPauli.ofZ (Pi.single x (ev θ e))) (z (cW w x)) : Pauli D) =
      on1 x (pauli1 0 (if z (cW w x) = 1 then ev θ e else 0)) := by
    unfold pw
    split_ifs
    · exact toMatrix_ofZ_single x _
    · rw [← toMatrix_ofZ_single, Pi.single_zero, GenPauli.ofZ_zero]
  rw [h7]
  simp only [WRun.on1_mul, Matrix.smul_mul]
  have h8 : ∀ (c : ℂ) (N : Matrix F2 F2 ℂ), c • on1 x N = on1 x (c • N) := fun c N => by
    ext σ τ
    simp only [on1, of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [h8]
  congr 1
  have h9 := cz_matrix (z (cW w x)) (ev θ e)
  simp only [← Matrix.mul_assoc] at h9
  exact h9

/-- The Hadamard gates turn `Z` into `X`. -/
theorem had_pw_had (x : D) (b c : F2) :
    on1 x hadM * toMatrix (pw (GenPauli.ofZ (Pi.single x b)) c : Pauli D) * on1 x hadM =
      toMatrix (pw (GenPauli.ofX (Pi.single x b)) c : Pauli D) := by
  unfold pw
  split_ifs
  · rw [toMatrix_ofZ_single, toMatrix_ofX_single, WRun.on1_mul, WRun.on1_mul, Matrix.mul_assoc,
      had_pauli1_had]
  · have h := toMatrix_ofZ_single x 0
    have h1 := toMatrix_ofX_single x 0
    rw [Pi.single_zero, GenPauli.ofZ_zero] at h
    rw [Pi.single_zero, GenPauli.ofX_zero] at h1
    rw [h, WRun.on1_mul, WRun.on1_mul, Matrix.mul_assoc, had_pauli1_had, ← h1, h]

/-- **An item without fault** applies its Pauli operator if the cat qubit is in the state `1`. -/
theorem Item.ideal {i : Item D Bc} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun θ l (i.prog w) 0 r r' M) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T = ket (dW w) z (toMatrix (pw (i.val θ) (z (cW w i.x))) * T) := by
  have hpw : ∀ (P : F2 → Pauli D) (c : F2), P 0 = 1 → pw (P (ev θ i.e)) c =
      pw (pw (P 1) (ev θ i.e)) c := fun P c h0 => by
    congr 1
    unfold pw
    rcases F2.eq_zero_or_eq_one (ev θ i.e) with h | h
    · rw [h, h0, ite_eq_right zero_ne_one]
    · rw [h, ite_eq_left rfl]
  rcases i with ⟨e, x, _ | _ | j⟩
  · obtain ⟨r₁, B₁, M₁, ⟨-, rfl⟩, k1, rfl⟩ := h.cons_ideal
    obtain ⟨r₂, B₂, M₂, h2, k2, rfl⟩ := k1.append_ideal
    obtain ⟨r₃, B₃, M₃, ⟨-, rfl⟩, k3, rfl⟩ := k2.cons_ideal
    cases k3
    rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, on1_mul_ket_on, czG_ideal h2,
      on1_mul_ket_on, ← Matrix.mul_assoc, ← Matrix.mul_assoc, had_pw_had]
    congr 3
    exact hpw (fun a => GenPauli.ofX (Pi.single x a)) _ (by rw [Pi.single_zero]; rfl)
  · rw [czG_ideal h]
    congr 3
    exact hpw (fun a => GenPauli.ofZ (Pi.single x a)) _ (by rw [Pi.single_zero]; rfl)
  · obtain ⟨r₁, B₁, M₁, h1, k1, rfl⟩ := h.cons_ideal
    cases k1
    obtain ⟨-, rfl⟩ := phG_ideal h1
    have hc := cW_notMem w x
    rw [Matrix.one_mul, on1_mul_ket_off hc, sum_eq_single (z (cW w x))]
    · rw [Function.update_eq_self, phaseM, diagonal_apply_eq, ← ket_smul]
      congr 1
      simp only [Item.val, pw]
      split_ifs <;> simp_all [toMatrix_scalar]
    · intro y _ hy
      rw [phaseM, diagonal_apply_ne _ hy, zero_smul]
    · exact fun h => absurd (mem_univ _) h

omit [DecidableEq D] [Fintype D] [Fintype V] in
/-- The wires of an item. -/
theorem Item.wires_subset {i : Item D Bc} {k : MLoc V Bc} (hk : k ∈ i.prog w) :
    k.wires ⊆ {cW w i.x, dW w i.x} := by
  have h1 : ∀ (a : V) (j : ZMod 4) (e : Option Bc), (phG a j e).wires = {a} := fun a j e => by
    cases e <;> rfl
  have h2 : ∀ a b : V, (MLoc.cnot a b : MLoc V Bc).wires = {a, b} := fun _ _ => rfl
  have h3 : ∀ a : V, (MLoc.had a : MLoc V Bc).wires = {a} := fun _ => rfl
  rcases i with ⟨e, x, _ | _ | j⟩ <;>
    simp only [Item.prog, czG, List.mem_cons, List.cons_append, List.nil_append,
      List.not_mem_nil, or_false] at hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, h3]
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2]
  · rw [hk, h1]
    simp

/-- **Items without fault** on a state with equal cat qubits. -/
theorem items_ideal {is : List (Item D Bc)} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun θ l (is.flatMap (Item.prog w)) 0 r r' M)
    {b : F2} {z : V → F2} (hz : ∀ x, z (cW w x) = b) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T = ket (dW w) z (toMatrix (pw (itV θ is) b) * T) := by
  induction is generalizing l r M T with
  | nil =>
    cases h
    simp [itV, pw]
  | cons i is ih =>
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
    rw [Matrix.mul_assoc, Item.ideal h1, ih h2, itV, pw_mul, map_mul, Matrix.mul_assoc, hz]

/-- **Items with `s` faults** (Gottesman, Section 12.2.3): if all cat qubits outside `N₀` are in
the state `b` and the data has an error on `N₀`, the errors of the result are on `s` more
sites. -/
theorem items_run {is : List (Item D Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun θ l (is.flatMap (Item.prog w)) s r r' M)
    {b : F2} {N₀ : Finset D} {z : V → F2} (hz : ∀ x ∉ N₀, z (cW w x) = b) {E₀ : Pauli D}
    (hE₀ : E₀ ∈ (GenPauli.supportedOn N₀ : Subgroup (Pauli D))) (Q₀ : Pauli D)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z (toMatrix (E₀ * pw Q₀ b) * T) ∈ Submodule.span ℂ
      {N | ∃ (z' : V → F2) (N₁ : Finset D) (E : Pauli D), N₁.card ≤ N₀.card + s ∧
        E ∈ (GenPauli.supportedOn N₁ : Subgroup (Pauli D)) ∧
        N = ket (dW w) z' (toMatrix (E * pw (itV θ is * Q₀) b) * T)} := by
  induction is generalizing l s r M z N₀ E₀ Q₀ with
  | nil =>
    cases h
    rw [Matrix.one_mul]
    exact Submodule.subset_span ⟨z, N₀, E₀, Nat.le_add_right _ _, hE₀, by rw [itV, one_mul]⟩
  | cons i is ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
    rw [Matrix.mul_assoc]
    have hmono : ∀ {N N' : Finset D} {E : Pauli D}, N ⊆ N' →
        E ∈ (GenPauli.supportedOn N : Subgroup (Pauli D)) →
          E ∈ (GenPauli.supportedOn N' : Subgroup (Pauli D)) := by
      intro N N' E hN hE
      rw [GenPauli.mem_supportedOn] at hE ⊢
      exact fun y hy => hE y fun h => hy (hN h)
    have hP := i.val_mem θ
    have hcom : ∀ E : Pauli D, toMatrix (E * pw Q₀ b) =
        toMatrix (E * (pw (i.val θ) b)⁻¹ * pw (i.val θ * Q₀) b) := fun E => by
      rw [pw_mul, mul_assoc, inv_mul_cancel_left]
    have key : ∀ (N : Finset D) (z' : V → F2) (E : Pauli D), N₀ ⊆ N → i.x ∈ N →
        N.card ≤ N₀.card + s₁ → (∀ x ∉ N, z' (cW w x) = b) →
        E ∈ (GenPauli.supportedOn N : Subgroup (Pauli D)) →
          M₂ * ket (dW w) z' (toMatrix (E * pw Q₀ b) * T) ∈ Submodule.span ℂ
            {N | ∃ (z' : V → F2) (N₁ : Finset D) (E : Pauli D),
              N₁.card ≤ N₀.card + (s₁ + s₂) ∧
              E ∈ (GenPauli.supportedOn N₁ : Subgroup (Pauli D)) ∧
              N = ket (dW w) z' (toMatrix (E * pw (itV θ (i :: is) * Q₀) b) * T)} := by
      intro N z' E hN hi hc hz' hE
      have hiN : (GenPauli.supportedOn {i.x} : Subgroup (Pauli D)) ≤
          GenPauli.supportedOn N := by
        intro F hF
        rw [GenPauli.mem_supportedOn] at hF ⊢
        exact fun y hy => hF y fun h => hy (by rw [Set.mem_singleton_iff.1 h]; exact hi)
      rw [hcom]
      refine Submodule.span_mono ?_ (ih h2 hz' (mul_mem hE (inv_mem (pw_mem (hiN hP) b))) _)
      rintro _ ⟨z'', N₁, E', hN₁, hE', rfl⟩
      exact ⟨z'', N₁, E', by omega, hE', by rw [itV, mul_assoc]⟩
    rcases Nat.eq_zero_or_pos s₁ with rfl | hs
    · rw [Item.ideal h1]
      by_cases hi : i.x ∈ N₀
      · rw [← Matrix.mul_assoc, ← map_mul, ← mul_assoc]
        refine key N₀ z _ (subset_refl _) hi le_rfl hz (mul_mem (pw_mem ?_ _) hE₀)
        rw [GenPauli.mem_supportedOn] at hP ⊢
        exact fun y hy => hP y fun h => hy (by rw [Set.mem_singleton_iff.1 h]; exact hi)
      · have hcm : Commute (pw (i.val θ) b) E₀ := by
          refine GenPauli.commute_of_disjoint (s := {i.x}) (t := N₀) ?_ (pw_mem hP b) hE₀
          exact Set.disjoint_singleton_left.2 hi
        rw [hz _ hi, ← Matrix.mul_assoc, ← map_mul, ← mul_assoc, hcm.eq, mul_assoc, ← pw_mul]
        refine Submodule.span_mono ?_ (ih h2 hz hE₀ _)
        rintro _ ⟨z'', N₁, E', hN₁, hE', rfl⟩
        exact ⟨z'', N₁, E', by omega, hE', by rw [itV, mul_assoc]⟩
    · refine mul_mem_of_span ?_ (mul_ket_mem_span
        (run_supported h1 fun k hk => Item.wires_subset hk) z _)
      rintro _ ⟨z', E, hz', hE, rfl⟩
      rw [← Matrix.mul_assoc, ← map_mul, ← mul_assoc]
      refine key (insert i.x N₀) z' _ (subset_insert _ _) (mem_insert_self _ _)
        ((card_insert_le _ _).trans (by omega)) (fun x hx => ?_)
        (mul_mem ?_ (hmono (subset_insert _ _) hE₀))
      · rw [hz', hz x fun h => hx (mem_insert_of_mem h)]
        intro h
        rcases mem_insert.1 h with h | h
        · exact hx (by rw [(cW w).injective h]; exact mem_insert_self _ _)
        · exact cW_ne_dW w _ _ (mem_singleton.1 h)
      · rw [GenPauli.mem_supportedOn]
        intro y hy
        refine hE y fun h => hy ?_
        rcases mem_insert.1 h with h | h
        · exact absurd h.symm (cW_ne_dW w _ _)
        · rw [(dW w).injective (mem_singleton.1 h)]
          exact mem_insert_self _ _

end Gates

end StabKit

end HilbertMB
