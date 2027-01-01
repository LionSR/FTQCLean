/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Item
/-!
# The measurement of a Pauli operator with a cat state (Section 12.2.3)

Gottesman, Section 12.2.3. The program `cm` prepares a cat state fault-tolerantly, applies the
Pauli operator `Q` controlled by the cat state, qubit by qubit, and measures the cat qubits in the
Hadamard basis. The parity of the outcomes is the eigenvalue of `Q`.

## Main definitions and statements

* `enV`: the product of a list of Pauli operators, each of which may depend on a classical bit.
* `cm`, `cmV`: the program and its outcome.
* `cm_ideal`: without fault the program applies `1 ± Q` with the sign of the outcome.
* `cm_rough`: with `s ≤ t` faults the program applies `1` or `Q`, up to errors on `s` sites.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero)

variable {D V J Bc : Type} [DecidableEq D] [Fintype D]

/-! ### The items of a Pauli operator -/

/-- **The items of the Pauli operator `P` under the condition `e`.** -/
noncomputable def itemsP (x₀ : D) (e : Option Bc) (P : Pauli D) : List (Item D Bc) :=
  ((univ.filter fun x => P.z x = 1).toList.map fun x => ⟨e, x, .Z⟩) ++
    ((univ.filter fun x => P.x x = 1).toList.map (fun x => ⟨e, x, .X⟩) ++ [⟨e, x₀, .ph P.phase⟩])

/-- The product of the operators of two lists of items. -/
theorem itV_append (θ : Bc → F2) (is js : List (Item D Bc)) :
    itV θ (is ++ js) = itV θ js * itV θ is := by
  induction is with
  | nil => rw [List.nil_append, itV, mul_one]
  | cons i is ih => rw [List.cons_append, itV, ih, itV, mul_assoc]

omit [Fintype D] in
/-- A configuration is the sum of its values. -/
theorem sum_single_filter [Fintype D] (a : D → F2) :
    ∑ x ∈ univ.filter (fun x => a x = 1), Pi.single x (1 : F2) = a := by
  funext y
  rw [Finset.sum_apply]
  by_cases h : a y = 1
  · rw [sum_eq_single y, Pi.single_eq_same, h]
    · exact fun x _ hx => Pi.single_eq_of_ne hx.symm _
    · exact fun h' => absurd (mem_filter.2 ⟨mem_univ y, h⟩) h'
  · rw [sum_eq_zero fun x hx => Pi.single_eq_of_ne
      (fun h' : y = x => h (h' ▸ (mem_filter.1 hx).2)) _]
    exact ((F2.eq_zero_or_eq_one (a y)).resolve_right h).symm

/-- **The product of the items of `P` is `P`** if the condition holds. -/
theorem itV_itemsP (θ : Bc → F2) (x₀ : D) (e : Option Bc) (P : Pauli D) :
    itV θ (itemsP x₀ e P) = pw P (ev θ e) := by
  have hZ : ∀ S : Finset D, itV θ (S.toList.map fun x => (⟨e, x, .Z⟩ : Item D Bc)) =
      pw (GenPauli.ofZ (∑ x ∈ S, Pi.single x 1)) (ev θ e) := by
    intro S
    rw [← sum_map_toList]
    induction S.toList with
    | nil => simp [itV, pw]
    | cons x l ih =>
      rw [List.map_cons, itV, ih, List.map_cons, List.sum_cons, GenPauli.ofZ_add, Item.val,
        ← pw_mul, ← GenPauli.ofZ_add, ← GenPauli.ofZ_add, add_comm]
  have hX : ∀ S : Finset D, itV θ (S.toList.map fun x => (⟨e, x, .X⟩ : Item D Bc)) =
      pw (GenPauli.ofX (∑ x ∈ S, Pi.single x 1)) (ev θ e) := by
    intro S
    rw [← sum_map_toList]
    induction S.toList with
    | nil => simp [itV, pw]
    | cons x l ih =>
      rw [List.map_cons, itV, ih, List.map_cons, List.sum_cons, GenPauli.ofX_add, Item.val,
        ← pw_mul, ← GenPauli.ofX_add, ← GenPauli.ofX_add, add_comm]
  rw [itemsP, itV_append, itV_append, hZ, hX, sum_single_filter, sum_single_filter, itV, itV,
    one_mul, Item.val, ← pw_mul, ← pw_mul]
  congr 1
  exact (GenPauli.eq_scalar_mul_ofX_mul_ofZ P).symm

/-- **A product of Pauli operators under conditions**, the first one applied first. -/
def enV (θ : Bc → F2) : List (Option Bc × Pauli D) → Pauli D
  | [] => 1
  | f :: fs => enV θ fs * pw f.2 (ev θ f.1)

/-- The items of a product of Pauli operators under conditions. -/
noncomputable def enI (x₀ : D) (en : List (Option Bc × Pauli D)) : List (Item D Bc) :=
  en.flatMap fun f => itemsP x₀ f.1 f.2

/-- The product of the items. -/
theorem itV_enI (θ : Bc → F2) (x₀ : D) (en : List (Option Bc × Pauli D)) :
    itV θ (enI x₀ en) = enV θ en := by
  induction en with
  | nil => rfl
  | cons f fs ih => rw [enI, List.flatMap_cons, itV_append, itV_itemsP, ← enI, ih, enV]

/-! ### The measurement of the cat qubits -/

/-- **The measurement of the cat qubits in the Hadamard basis.** -/
noncomputable def ro (w : D ⊕ D ⊕ Unit ↪ V) (l : ℕ) : List (MLoc V Bc) :=
  forE (fun x _ => [.had (cW w x), .meas (cW w x)]) (Fintype.univList D) l

/-- The outcomes of the measurement of cat qubits. -/
def roO (Bc : Type) (w : D ⊕ D ⊕ Unit ↪ V) (ks : List D) (l : ℕ) (r : ℕ → F2) : D → F2 :=
  valE (fun x _ => [MLoc.had (Bc := Bc) (cW w x), .meas (cW w x)]) (fun _ l r => r (l + 1)) ks l r

variable [DecidableEq V] [Fintype V] {θ : Bc → F2} {w : D ⊕ D ⊕ Unit ↪ V} {C Q : Type}
  [DecidableEq C] [DecidableEq Q] {p : V → C} {q : D → Q}

omit [Fintype D] in
/-- **The measurement of the cat qubits without fault.** -/
theorem ro_ideal {ks : List D} (hks : ks.Nodup) {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l
      (forE (fun x _ => [MLoc.had (Bc := Bc) (cW w x), .meas (cW w x)]) ks l) 0 r r' M) :
    ∃ a : ℂ, ∀ (z : V → F2) (f : D → F2) (u : F2) (T : Matrix (D → F2) J ℂ),
      M * ket (dW w) (conf w z f u) T =
        (a * sgn (∑ x ∈ ks.toFinset, roO Bc w ks l r' x * f x)) •
          ket (dW w) (conf w z (fun x => if x ∈ ks then roO Bc w ks l r' x else f x) u) T := by
  induction ks generalizing l r M with
  | nil =>
    cases h
    refine ⟨1, fun z f u T => ?_⟩
    simp
  | cons k ks ih =>
    have hk := List.nodup_cons.1 hks
    obtain ⟨r₁, B₁, M₁, h1, k1, rfl⟩ := MRun.cons_ideal h
    obtain ⟨r₂, B₂, M₂, h2, k2, rfl⟩ := MRun.cons_ideal k1
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨b, rfl, rfl⟩ := h2
    obtain ⟨a, ha⟩ := ih hk.2 k2
    have hb1 : r' (l + 1) = b := by
      rw [MRun.agree k2 (.inl (by omega)), Function.update_self]
    have hv : roO Bc w (k :: ks) l r' = Function.update (roO Bc w ks (l + 1 + 1) r') k b := by
      rw [← hb1]
      rfl
    refine ⟨a * ((√2 : ℝ) : ℂ)⁻¹, fun z f u T => ?_⟩
    have h3 : on1 (cW w k) (Matrix.single b b 1) * (on1 (cW w k) hadM *
        ket (dW w) (conf w z f u) T) =
          hadM b (f k) • ket (dW w) (conf w z (Function.update f k b) u) T := by
      rw [← Matrix.mul_assoc, WRun.on1_mul, on1_mul_ket_off (cW_notMem w k), conf_cW,
        sum_eq_single b]
      · rw [Matrix.single_mul_apply_same, one_mul, update_conf_cW]
      · intro y _ hy
        rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hy, zero_smul]
      · exact fun h => absurd (mem_univ _) h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_smul, ha, smul_smul]
    have h4 : ∑ x ∈ ks.toFinset, roO Bc w ks (l + 1 + 1) r' x * Function.update f k b x =
        ∑ x ∈ ks.toFinset, roO Bc w (k :: ks) l r' x * f x := by
      refine sum_congr rfl fun x hx => ?_
      have hx' : x ≠ k := fun h : x = k => hk.1 (h ▸ List.mem_toFinset.1 hx)
      rw [hv, Function.update_of_ne hx', Function.update_of_ne hx']
    have h5 : (fun x => if x ∈ ks then roO Bc w ks (l + 1 + 1) r' x else Function.update f k b x) =
        fun x => if x ∈ k :: ks then roO Bc w (k :: ks) l r' x else f x := by
      funext x
      by_cases hx : x = k
      · subst hx
        rw [ite_eq_right hk.1, ite_eq_left List.mem_cons_self, hv, Function.update_self,
          Function.update_self]
      · rw [hv, Function.update_of_ne hx, Function.update_of_ne hx]
        simp only [List.mem_cons, hx, false_or]
    rw [h4, h5, List.toFinset_cons, sum_insert (fun h => hk.1 (List.mem_toFinset.1 h)), sgn_add]
    congr 1
    rw [hadM, of_apply, hb, hv, Function.update_self]
    ring

/-! ### The program -/

/-- **The measurement of a product of Pauli operators with a cat state** (Gottesman,
Section 12.2.3). -/
noncomputable def cm (w : D ⊕ D ⊕ Unit ↪ V) (t : ℕ) (x₀ : D) (en : List (Option Bc × Pauli D))
    (l : ℕ) : List (MLoc V Bc) :=
  prepCat w t x₀ l ++ ((enI x₀ en).flatMap (Item.prog w) ++
    ro w (l + (prepCat (Bc := Bc) w t x₀ l).length + ((enI x₀ en).flatMap (Item.prog w)).length))

/-- **The outcome**: the parity of the outcomes of the cat qubits. -/
noncomputable def cmV (w : D ⊕ D ⊕ Unit ↪ V) (t : ℕ) (x₀ : D) (en : List (Option Bc × Pauli D))
    (l : ℕ) (r : ℕ → F2) : F2 :=
  ∑ x, roO Bc w (Fintype.univList D) (l + (prepCat (Bc := Bc) w t x₀ l).length +
    ((enI x₀ en).flatMap (Item.prog w)).length) r x

/-- **The measurement of a Pauli operator without fault** (Gottesman, Section 12.2.3) applies
`1 ± Q` with the sign of the outcome. -/
theorem cm_ideal {t : ℕ} {x₀ : D} {en : List (Option Bc × Pauli D)} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (cm w t x₀ en l) 0 r r' M) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2, N = ket (dW w) z'
      ((1 + sgn (cmV w t x₀ en l r') • toMatrix (enV θ en)) * T)} := by
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
  obtain ⟨r₂, M₃, M₄, h3, h4, rfl⟩ := MRun.append_ideal h2
  rw [Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (prepCat_ideal h1 z T)
  rintro _ ⟨z', u, rfl⟩
  obtain ⟨a, ha⟩ := ro_ideal (J := J) Fintype.nodup_univList h4
  have h5 : ∀ x : D, x ∈ Fintype.univList D := Fintype.mem_univList
  rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, items_ideal h3 (b := 0)
    (fun x => conf_cW w z' 0 u x), items_ideal h3 (b := 1) (fun x => conf_cW w z' 1 u x), ha, ha]
  have h6 : (Fintype.univList D).toFinset = univ := by
    ext x
    simp [h5]
  simp only [h6, h5, ite_true, Pi.zero_apply, mul_zero, sum_const_zero, sgn_zero, Pi.one_apply,
    mul_one]
  have key : ∀ (y : V → F2) (c : F2), a • ket (dW w) y (toMatrix (pw (itV θ (enI x₀ en)) 0) * T) +
      (a * sgn c) • ket (dW w) y (toMatrix (pw (itV θ (enI x₀ en)) 1) * T) =
        a • ket (dW w) y ((1 + sgn c • toMatrix (enV θ en)) * T) := fun y c => by
    rw [mul_smul, ← smul_add, ← ket_smul, ← ket_add, itV_enI, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, pw, pw, ite_eq_right zero_ne_one, ite_eq_left rfl, map_one, Matrix.one_mul]
  rw [key]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_, rfl⟩)

/-- **The measurement of a Pauli operator with `s ≤ t` faults** (Gottesman, Section 12.2.3)
applies `1` or `Q`, up to an error in at most `s` columns. -/
theorem cm_rough (hw : Spaced p q w) {t : ℕ} {x₀ : D} {en : List (Option Bc × Pauli D)} {l s : ℕ}
    {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (cm w t x₀ en l) s r r' M) (hs : s ≤ t)
    (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (b : F2) (E : Pauli D),
      colWt q E ≤ s ∧ N = ket (dW w) z' (toMatrix (E * pw (enV θ en) b) * T)} := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  obtain ⟨s₃, s₄, r₂, M₃, M₄, h3, h4, rfl, rfl⟩ := MRun.append_inv h2
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (mul_mem_of_span ?_ (prepCat_rough hw h1 (by omega) z T))
    (G := {N | ∃ (z' : V → F2) (b : F2) (E : Pauli D),
      colWt q E ≤ s₁ + s₃ ∧ N = ket (dW w) z' (toMatrix (E * pw (enV θ en) b) * T)})
  · rintro _ ⟨z', b, E, hE, rfl⟩
    refine Submodule.span_mono ?_ (anc_run hw h4 (fun k hk => ?_) z' _)
    · rintro _ ⟨z'', rfl⟩
      exact ⟨z'', b, E, by omega, rfl⟩
    · obtain ⟨x, -, l', hx⟩ := mem_forE hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      refine fun v hv => ⟨x, ?_⟩
      rcases hx with rfl | rfl <;> exact mem_singleton.1 hv
  · rintro _ ⟨z', b, hz', rfl⟩
    have h5 := items_run hw h3 (b := b) (N₀ := univ.filter fun x => z' (cW w x) ≠ b) (z := z')
      (fun x hx => by
        by_contra hx'
        exact hx (mem_filter.2 ⟨mem_univ x, hx'⟩)) (E₀ := 1) (one_mem _) 1 T
    rw [one_mul, show pw (1 : Pauli D) b = 1 from ite_self _, map_one, Matrix.one_mul, mul_one,
      itV_enI] at h5
    refine Submodule.span_mono ?_ h5
    rintro _ ⟨z'', N₁, E, hN, hE, rfl⟩
    refine ⟨z'', b, E, ?_, rfl⟩
    refine (colCard_mono q fun x hx => ?_).trans (hN.trans (Nat.add_le_add_right (?_ : _ ≤ s₁) _))
    · by_contra hx'
      have h6 := GenPauli.mem_supportedOn.1 hE x hx'
      rcases GenPauli.mem_support.1 hx with h7 | h7
      · exact h7 h6.1
      · exact h7 h6.2
    · refine le_trans (le_of_eq ?_) hz'
      congr 1
      refine filter_congr fun x _ => ?_
      rw [Pi.zero_apply, zero_add]

omit [DecidableEq D] [Fintype D] [DecidableEq V] [Fintype V] in
/-- The number of the measurements of the cat qubits. -/
theorem length_ro_aux (ks : List D) (l : ℕ) :
    (forE (fun x _ => [MLoc.had (Bc := Bc) (cW w x), .meas (cW w x)]) ks l).length =
      ks.length * 2 := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    rw [forE, List.length_append, ih]
    change 2 + ks.length * 2 = (ks.length + 1) * 2
    omega

omit [DecidableEq V] [Fintype V] in
/-- The number of locations of the preparation of a cat state. -/
theorem length_prepCat (t : ℕ) (x₀ : D) (l : ℕ) : (prepCat (Bc := Bc) w t x₀ l).length =
    2 * Fintype.card D + (nR t * (Fintype.card D * 4) + Fintype.card D) := by
  rw [prepCat, List.length_append, List.length_append, chks, length_rds (length_chkR x₀), flips,
    plus, List.length_append, List.length_map, List.length_map, List.length_map, length_sites,
    two_mul]

omit [DecidableEq V] [Fintype V] in
/-- The number of locations of the measurement of a Pauli operator. -/
theorem length_cm (t : ℕ) (x₀ : D) (en : List (Option Bc × Pauli D)) (l : ℕ) :
    (cm w t x₀ en l).length =
      2 * Fintype.card D + (nR t * (Fintype.card D * 4) + Fintype.card D) +
        (((enI x₀ en).flatMap (Item.prog w)).length + Fintype.card D * 2) := by
  rw [cm, List.length_append, List.length_append, length_prepCat, ro, length_ro_aux, length_sites]

omit [DecidableEq V] [Fintype V] in
/-- The outcome is read from the locations of the program. -/
theorem cmV_congr {t : ℕ} {x₀ : D} {en : List (Option Bc × Pauli D)} {l : ℕ} {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (cm w t x₀ en l).length → r i = r' i) :
    cmV w t x₀ en l r = cmV w t x₀ en l r' := by
  rw [cmV, cmV, roO, valE_congr (fun k l r r' h => h (l + 1) (by omega) (by simp)) (Fintype.univList
      D) _
    fun i h1 h2 => h i (by omega) (by
      rw [cm, List.length_append, List.length_append]
      change i < _ + (ro w _).length at h2
      omega), ← roO]

end StabKit

end HilbertMB
