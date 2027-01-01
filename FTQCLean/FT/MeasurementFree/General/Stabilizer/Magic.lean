/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Gates
/-!
# The preparation of a logical magic state without fault (Sections 13.4 and 13.6)

Gottesman, Sections 13.4 and 13.6. The preparation of a magic state on one logical qubit need not
be fault-tolerant, but it has to give the logical state if there is no fault. After error
correction and the preparation of the logical `|0⟩` the cat qubits are put into the state
`∑ y, a y |y…y⟩`, where `a` are the amplitudes of `T|+⟩`, the logical `X` is applied under the
control of the cat qubits, these are measured in the Hadamard basis, and the logical `Z` is
applied if the parity of the outcomes is `1`.

## Main statements

* `fan`, `fan_ideal`: the preparation of the cat qubits.
* `tg`, `tg_DS`: the preparation of the logical magic state from the logical `|0⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 13.4, 13.6.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

section Fan

variable {D V J Bc : Type} [DecidableEq D] [Fintype D]

/-- **The preparation of the cat qubits** in `∑ y, a y |y…y⟩` with the amplitudes of `T|+⟩`. -/
noncomputable def fan (w : D ⊕ D ⊕ Unit ↪ V) (x₀ : D) : List (MLoc V Bc) :=
  (Fintype.univList D).map (fun x => .prep0 (cW w x)) ++
    (.prepT (cW w x₀) :: ((Fintype.univList D).filter fun x => x ≠ x₀).map fun x =>
      .cnot (cW w x₀) (cW w x))

variable [DecidableEq V] [Fintype V] {θ : Bc → F2} {w : D ⊕ D ⊕ Unit ↪ V} {C : Type}
  [DecidableEq C] {p : V → C}

omit [Fintype D] in
/-- The `CNOT` gates copy the value of a cat qubit. -/
theorem copies_ideal {x₀ : D} {ks : List D} (hnd : ks.Nodup) (hks : x₀ ∉ ks) {l : ℕ}
    {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (ks.map fun x => MLoc.cnot (Bc := Bc) (cW w x₀) (cW w x)) 0 r r' M)
    (z : V → F2) (f : D → F2) (hf : ∀ x ∈ ks, f x = 0) (u : F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) (conf w z f u) T =
      ket (dW w) (conf w z (fun x => if x ∈ ks then f x₀ else f x) u) T := by
  induction ks generalizing l r M f with
  | nil =>
    cases h
    simp
  | cons k ks ih =>
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.cons_ideal h
    obtain ⟨-, rfl⟩ := h1
    have hk := List.nodup_cons.1 hnd
    have hk0 : x₀ ≠ k := fun h => hks (h ▸ List.mem_cons_self)
    rw [Matrix.mul_assoc, cnot_mul_ket_off (fun h => hk0 ((cW w).injective h)) (cW_notMem w _)
      (cW_notMem w _), F2.cnotMap, conf_cW, conf_cW, update_conf_cW,
      hf k List.mem_cons_self, zero_add, ih hk.2 (fun h => hks (List.mem_cons_of_mem _ h)) h2 _
        fun x hx => by
          rw [Function.update_of_ne fun h' : x = k => hk.1 (h' ▸ hx)]
          exact hf x (List.mem_cons_of_mem _ hx)]
    congr 2
    funext x
    rw [Function.update_of_ne hk0]
    by_cases hx : x = k
    · rw [hx, ite_eq_right hk.1, Function.update_self, ite_eq_left List.mem_cons_self]
    · rw [Function.update_of_ne hx]
      simp only [List.mem_cons, hx, false_or]

/-- **The preparation of the cat qubits without fault.** -/
theorem fan_ideal {x₀ : D} {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (fan w x₀) 0 r r' M) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (u : F2),
      N = ∑ y, MLoc.tAmp y • ket (dW w) (conf w z' (fun _ => y) u) T} := by
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
  obtain ⟨r₂, M₃, M₄, h3, h4, rfl⟩ := MRun.cons_ideal h2
  obtain ⟨-, c, rfl⟩ := h3
  rw [Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (prep0s_ideal h1 z T)
  rintro _ ⟨z₁, hz, -, rfl⟩
  have hz1 : conf w z₁ (fun _ => 0) (z₁ (qW w)) = z₁ := by
    conv_rhs => rw [← conf_self w z₁]
    congr 1
    funext x
    exact (hz x (Fintype.mem_univList x)).symm
  rw [Matrix.mul_assoc, ← hz1, on1_mul_ket_off (cW_notMem w x₀), conf_cW]
  by_cases hc : (0 : F2) = c
  · refine Submodule.subset_span ⟨z₁, z₁ (qW w), ?_⟩
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Matrix.ketbra, of_apply, ite_eq_left hc, Matrix.mul_smul, update_conf_cW,
      copies_ideal ((Fintype.nodup_univList).filter _) (by simp) h4 _ _
        (fun x hx => by
          rw [Function.update_of_ne (by simpa using (List.mem_filter.1 hx).2)])]
    congr 3
    funext x
    rw [Function.update_self]
    by_cases hx : x = x₀
    · rw [hx, ite_eq_right (by simp), Function.update_self]
    · rw [ite_eq_left (List.mem_filter.2 ⟨Fintype.mem_univList x, by simpa using hx⟩)]
  · have h5 : ∀ y, Matrix.ketbra MLoc.tAmp c y 0 = 0 := fun y => by
      rw [Matrix.ketbra, of_apply, ite_eq_right hc]
    simp only [h5, zero_smul, sum_const_zero, Matrix.mul_zero]
    exact zero_mem _

end Fan

section Magic

variable {ι κ N lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] {cl : ι → Cl}
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState)
  (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V)
  (x₀ : (Fin 2 × N) × ι) (n : N × lam) (l : ℕ)

/-- **The logical `X` under the control of the cat qubits.** -/
noncomputable def cx (Bc : Type) : List (MLoc V Bc) :=
  (enI x₀ (one Bc (lop F (Fin 2 × N) (eb 0 (aX n))))).flatMap (Item.prog w)

/-- The number of the first location of the measurement of the cat qubits. -/
noncomputable def ml (Bc : Type) : ℕ :=
  l + (fan (Bc := Bc) w x₀).length + (cx F w x₀ n Bc).length

/-- **The parity of the outcomes** of the cat qubits. -/
noncomputable def tV (Bc : Type) (r : ℕ → F2) : F2 :=
  ∑ x, roO Bc w (Fintype.univList ((Fin 2 × N) × ι)) (ml F w x₀ n l Bc) r x

/-- **The preparation of a logical magic state** from the logical `|0⟩` (Gottesman,
Section 13.4). -/
noncomputable def tg : List (MLoc V Bc) :=
  fan w x₀ ++ (cx F w x₀ n Bc ++ (ro w (ml F w x₀ n l Bc) ++
    pau (dW w) fun r _ => lop F (Fin 2 × N)
      (eb 0 (pw (aZ n) (tV F w x₀ n l Bc r)))))

variable {F z₀ w x₀ n l}

/-- Sums of states. -/
theorem ket_sum {D O : Type} (d : D ↪ V) (z : V → F2) (s : Finset O)
    (G : O → Matrix (D → F2) J ℂ) : ket d z (∑ y ∈ s, G y) = ∑ y ∈ s, ket d z (G y) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ket_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ket_add, ih]

/-- Sums of operators on one qubit. -/
theorem on1_add (n : N) (U U' : Matrix F2 F2 ℂ) : on1 n U + on1 n U' = on1 n (U + U') := by
  ext σ τ
  simp only [on1, of_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The amplitudes of the magic state after the measurement and the correction. -/
theorem magic_algebra (n : N) (m b : F2) (L : Matrix (N → F2) J ℂ) :
    toMatrix (pw (aZ n) m) * ∑ y, (MLoc.tAmp y * sgn (m * y)) • (toMatrix (pw (aX n) y) *
      (on1 n (Matrix.ketbra (fun y => if y = 0 then 1 else 0) b) * L)) =
        on1 n (Matrix.ketbra MLoc.tAmp b) * L := by
  have hZ : toMatrix (pw (aZ n) m) = on1 n (pauli1 0 m) := by
    rcases F2.eq_zero_or_eq_one m with rfl | rfl
    · rw [pw, ite_eq_right zero_ne_one, ← toMatrix_ofZ_single, Pi.single_zero, GenPauli.ofZ_zero]
    · rw [pw, ite_eq_left rfl, toMatrix_aZ]
  have hX : ∀ y, toMatrix (pw (aX n) y) = on1 n (pauli1 y 0) := fun y => by
    rcases F2.eq_zero_or_eq_one y with rfl | rfl
    · rw [pw, ite_eq_right zero_ne_one, ← toMatrix_ofX_single, Pi.single_zero, GenPauli.ofX_zero]
    · rw [pw, ite_eq_left rfl, toMatrix_aX]
  have hs : ∀ G : F2 → Matrix (N → F2) J ℂ, ∑ y, G y = G 0 + G 1 := fun G => by
    rw [show (univ : Finset F2) = {0, 1} by decide, sum_pair (by decide)]
  rw [hs]
  simp only [hZ, hX, ← Matrix.mul_assoc, WRun.on1_mul, ← Matrix.smul_mul,
    ← Matrix.add_mul, smul_on1, on1_add]
  congr 2
  ext a c
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [Matrix.mul_apply, pauli1, Matrix.ketbra, PauliFrame.ECCircuit.sgn_one]

/-- **The preparation of the logical magic state without fault** (Gottesman, Section 13.4). -/
theorem tg_DS [DecidableEq V] [Fintype V] {C₀ : Type} [DecidableEq C₀] {p : V → C₀}
    (hw : Spaced p (Prod.map id cl) w) {θ : Bc → F2} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} {T : Matrix (V → F2) J ℂ}
    {𝓛 : Set (Matrix (N × lam → F2) J ℂ)} {b : F2} (h : MRun p θ l (tg F w x₀ n l) 0 r r' M)
    (hT : T ∈ DS cl F z₀ (dW w) 0
      ((fun L => on1 n (Matrix.ketbra (fun y => if y = 0 then 1 else 0) b) * L) '' 𝓛)) :
    M * T ∈ DS cl F z₀ (dW w) 0 ((fun L => on1 n (Matrix.ketbra MLoc.tAmp b) * L) '' 𝓛) := by
  obtain ⟨r₁, M₁, M₂, h1, k1, rfl⟩ := MRun.append_ideal h
  obtain ⟨r₂, M₃, M₄, h2, k2, rfl⟩ := MRun.append_ideal k1
  obtain ⟨r₃, M₅, M₆, h3, h4, rfl⟩ := MRun.append_ideal k2
  change MRun p θ (ml F w x₀ n l Bc) _ 0 r₂ r₃ M₅ at h3
  refine mul_mem_of_span ?_ hT
  rintro _ ⟨y₀, E, _, hE, ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
  set K := on1 n (Matrix.ketbra (fun y => if y = 0 then 1 else 0) b) * L with hK
  obtain ⟨c, hc⟩ : ∃ c : ℂ, toMatrix E = c • 1 := by
    rw [colWt_eq_zero.1 (Nat.le_zero.1 hE), toMatrix_scalar]
    exact ⟨_, rfl⟩
  let Z : Matrix ((Fin 2 × N) × ι → F2) ((Fin 2 × N) × lam → F2) ℂ := encP F z₀ 0
  change (M₆ * M₅ * M₃ * M₁) * ket (dW w) y₀ (toMatrix E * (Z * (iot x * K))) ∈ _
  clear_value K
  rw [hc, Matrix.smul_mul, Matrix.one_mul, ket_smul, Matrix.mul_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (fan_ideal h1 y₀ _)
  rintro _ ⟨z', u, rfl⟩
  obtain ⟨a, ha⟩ := ro_ideal (J := J) Fintype.nodup_univList h3
  have h6 : ∀ y : F2, pw (lop F (Fin 2 × N) (eb 0 (aX n))) y =
      lop F (Fin 2 × N) (eb 0 (pw (aX n) y)) := fun y => by
    unfold pw
    split_ifs
    · rfl
    · rw [map_one, map_one]
  have h7 : ∀ y : F2, toMatrix (lop F (Fin 2 × N) (eb 0
      (pw (aX n) y))) * (Z * (iot x * K)) =
        Z * (iot x * (toMatrix (pw (aX n) y) * K)) := fun y => by
    rw [← Matrix.mul_assoc (toMatrix (lop F (Fin 2 × N) _)) Z, lop_mul_encP_zero,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ K,
      data_mul_iot, Matrix.mul_assoc]
  have h8 : (Fintype.univList ((Fin 2 × N) × ι)).toFinset = univ := by
    ext p
    simp [Fintype.mem_univList p]
  set m := tV F w x₀ n l Bc r₃ with hm
  have h9 : M₅ * (M₃ * ∑ y, MLoc.tAmp y • ket (dW w) (conf w z' (fun _ => y) u)
      (Z * (iot x * K))) = a • ket (dW w) (conf w z' (roO Bc w (Fintype.univList _)
        (ml F w x₀ n l Bc) r₃) u) (toMatrix 1 * (Z * (iot x *
          ∑ y, (MLoc.tAmp y * sgn (m * y)) • (toMatrix (pw (aX n) y) * K)))) := by
    have h11 : ∀ y : F2, M₅ * (M₃ * ket (dW w) (conf w z' (fun _ => y) u)
        (Z * (iot x * K))) = (a * sgn (m * y)) • ket (dW w) (conf w z' (roO Bc w
          (Fintype.univList _) (ml F w x₀ n l Bc) r₃) u) (Z * (iot x *
            (toMatrix (pw (aX n) y) * K))) := fun y => by
      rw [items_ideal h2 (b := y) (fun p => conf_cW w z' _ u p), itV_enI, enV_one, h6, h7, ha, h8,
        ← sum_mul]
      simp only [Fintype.mem_univList, ite_true]
      rfl
    simp only [Matrix.mul_sum, Matrix.mul_smul, h11, ket_sum, ket_smul, smul_sum, smul_smul,
      map_one, Matrix.one_mul]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    ring
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h9, Matrix.mul_smul]
  refine Submodule.smul_mem _ _ ?_
  have h10 := pau_DS hw (C := fun r _ => pw (aZ n) (tV F w x₀ n l Bc r)) h4
    (T := ket (dW w) (conf w z' (roO Bc w (Fintype.univList _) (ml F w x₀ n l Bc) r₃) u)
      (toMatrix 1 * (Z * (iot x *
        ∑ y, (MLoc.tAmp y * sgn (m * y)) • (toMatrix (pw (aX n) y) * K)))))
    (R := 0) (z₀ := z₀)
    (𝓛 := {∑ y, (MLoc.tAmp y * sgn (m * y)) • (toMatrix (pw (aX n) y) * K)})
    (ket_mem_ES (colWt_one _).le (Submodule.subset_span ⟨x, _, rfl, rfl⟩))
  refine ES_mono le_rfl ?_ h10
  rintro _ ⟨x', _, ⟨_, rfl, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨x', _, ⟨L, hL, rfl⟩, ?_⟩
  have h12 := magic_algebra n m b L
  rw [← hK] at h12
  exact congrArg (iot x' * ·) h12

end Magic

end StabKit

end HilbertMB
