/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Block
/-!
# The measurement of logical Pauli operators (Sections 12.2.3 and 13.3)

Gottesman, Sections 12.2.3 and 13.3. On several blocks of a stabilizer code
the program `lm` measures the generators of the stabilizers of the blocks together with a logical
Pauli operator. The outcomes of the generators give the syndromes, the operator of the table for
these syndromes corrects the outcome of the logical operator.

## Main definitions and statements

* `lm`, `lS`, `lB`: the program, the syndromes and the logical outcome.
* `lm_any`: on any state the program with `s ≤ t` faults gives a state with the syndromes
  measured, up to an error on `s` qubits.
* `lm_good`: on an encoded state with few errors the program measures the logical operator.
* `pau`, `pau_run`: the application of a Pauli operator to the qubits of the blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4, 12.2.3, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

/-- The projection of an eigenvector of the operators. -/
theorem Pj_mul_eigen {K X J : Type} [Fintype X] [DecidableEq X] {A : K → Matrix X X ℂ}
    (o τ : K → F2) {ks : List K} {T : Matrix X J ℂ} (hT : ∀ k ∈ ks, A k * T = sgn (τ k) • T) :
    ∃ c : ℂ, Pj A o ks * T = c • T := by
  induction ks with
  | nil => exact ⟨1, by rw [Pj, Matrix.one_mul, one_smul]⟩
  | cons k ks ih =>
    obtain ⟨c, hc⟩ := ih fun k hk => hT k (List.mem_cons_of_mem _ hk)
    refine ⟨(1 + sgn (o k) * sgn (τ k)) * c, ?_⟩
    rw [Pj, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      hT k List.mem_cons_self, smul_smul, Matrix.mul_add, Matrix.mul_smul, hc, add_mul, one_mul,
      add_smul, smul_smul]

section PauliProgram

variable {D V J Bc : Type} [DecidableEq D] [Fintype D] [DecidableEq V] [Fintype V]
  {θ : Bc → F2} {C₀ Q : Type} [DecidableEq C₀] [DecidableEq Q] {p : V → C₀} {q : D → Q}

/-- Two Pauli operators with the same classes are equal up to a phase. -/
theorem exists_toMatrix_eq_smul {P Q : Pauli D} (hx : P.x = Q.x) (hz : P.z = Q.z) :
    ∃ c : ℂ, toMatrix P = c • toMatrix Q := by
  have h : P = GenPauli.scalar (P.phase - Q.phase) * Q := by
    refine GenPauli.ext ?_ ?_ ?_ <;> simp [hx, hz]
  refine ⟨Complex.I ^ (P.phase - Q.phase).val, ?_⟩
  conv_lhs => rw [h]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- The Pauli operator `P` on the sites of a list. -/
def pt (P : Pauli D) : List D → Pauli D
  | [] => 1
  | x :: xs => pt P xs * (GenPauli.ofX (Pi.single x (P.x x)) * GenPauli.ofZ (Pi.single x (P.z x)))

/-- The Pauli operator on all sites. -/
theorem pt_sites (P : Pauli D) : (pt P (Fintype.univList D)).x = P.x ∧ (pt P (Fintype.univList D)).z
    = P.z := by
  have h : ∀ xs : List D, xs.Nodup → (∀ y, (pt P xs).x y = if y ∈ xs then P.x y else 0) ∧
      ∀ y, (pt P xs).z y = if y ∈ xs then P.z y else 0 := by
    intro xs
    induction xs with
    | nil => intro _; simp [pt]
    | cons x xs ih =>
      intro hxs
      have hx := List.nodup_cons.1 hxs
      obtain ⟨h1, h2⟩ := ih hx.2
      refine ⟨fun y => ?_, fun y => ?_⟩
      · rw [pt, GenPauli.mul_x, Pi.add_apply, h1, GenPauli.mul_x, GenPauli.ofX_x, GenPauli.ofZ_x,
          add_zero]
        by_cases hy : y = x
        · rw [hy, ite_eq_right hx.1, zero_add, Pi.single_eq_same, ite_eq_left List.mem_cons_self]
        · rw [Pi.single_eq_of_ne hy, add_zero]
          simp only [List.mem_cons, hy, false_or]
      · rw [pt, GenPauli.mul_z, Pi.add_apply, h2, GenPauli.mul_z, GenPauli.ofX_z, GenPauli.ofZ_z,
          zero_add]
        by_cases hy : y = x
        · rw [hy, ite_eq_right hx.1, zero_add, Pi.single_eq_same, ite_eq_left List.mem_cons_self]
        · rw [Pi.single_eq_of_ne hy, add_zero]
          simp only [List.mem_cons, hy, false_or]
  obtain ⟨h1, h2⟩ := h _ Fintype.nodup_univList
  exact ⟨funext fun y => by rw [h1, ite_eq_left (Fintype.mem_univList y)],
    funext fun y => by rw [h2, ite_eq_left (Fintype.mem_univList y)]⟩

/-- **The Pauli operator `C`, a function of the outcomes and the parameters, applied to the
qubits `d x`.** -/
noncomputable def pau (d : D ↪ V) (C : (ℕ → F2) → (Bc → F2) → Pauli D) : List (MLoc V Bc) :=
  (Fintype.univList D).map fun x => .pauli (d x) (fun r θ => (C r θ).x x) fun r θ => (C r θ).z x

/-- **The application of a Pauli operator with `s` faults** gives an error in at most `s`
columns. -/
theorem pau_run {d : D ↪ V} (hdq : ∀ x y, p (d x) = p (d y) → q x = q y)
    {C : (ℕ → F2) → (Bc → F2) → Pauli D} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (pau d C) s r r' M) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    r' = r ∧ M * ket d z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (E : Pauli D), colWt q E ≤ s ∧
      N = ket d z' (toMatrix E * (toMatrix (C r θ) * T))} := by
  have key : ∀ (xs : List D) {l s : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ},
      MRun p θ l (xs.map fun x => MLoc.pauli (d x) (fun r θ => (C r θ).x x)
        fun r θ => (C r θ).z x) s r r' M → ∀ (z : V → F2) (T : Matrix (D → F2) J ℂ),
      r' = r ∧ M * ket d z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (E : Pauli D),
        colWt q E ≤ s ∧ N = ket d z' (toMatrix E * (toMatrix (pt (C r θ) xs) * T))} := by
    intro xs
    induction xs with
    | nil =>
      intro l s r r' M h z T
      cases h
      refine ⟨rfl, ?_⟩
      rw [Matrix.one_mul]
      exact Submodule.subset_span ⟨z, 1, (colWt_one q).le, by
        rw [pt, map_one, Matrix.one_mul, Matrix.one_mul]⟩
    | cons x xs ih =>
      intro l s r r' M h z T
      obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := h.cons_inv
      let G : Pauli D := GenPauli.ofX (Pi.single x ((C r θ).x x)) *
        GenPauli.ofZ (Pi.single x ((C r θ).z x))
      cases h1 with
      | ok h1 =>
        obtain ⟨rfl, rfl⟩ := h1
        rw [Matrix.mul_assoc, on1_mul_ket_on, ← toMatrix_single]
        obtain ⟨h3, h4⟩ := ih h2 z (toMatrix G * T)
        refine ⟨h3, Submodule.span_mono ?_ h4⟩
        rintro _ ⟨z', E, hE, rfl⟩
        have h7 : toMatrix (pt (C r₁ θ) (x :: xs)) =
            toMatrix (pt (C r₁ θ) xs) * toMatrix G := map_mul _ _ _
        exact ⟨z', E, by omega, by rw [h7, Matrix.mul_assoc]⟩
      | fault hB hr =>
        obtain rfl : r₁ = r := hr.elim id fun h => absurd h.1 Bool.false_ne_true
        refine ⟨(ih h2 z T).1, ?_⟩
        rw [Matrix.mul_assoc]
        refine mul_mem_of_span ?_ (mul_ket_mem_span hB z T)
        rintro _ ⟨z', E, -, hE, rfl⟩
        refine Submodule.span_le.2 ?_ (ih h2 z' (toMatrix E * T)).2
        rintro _ ⟨z'', E', hE', rfl⟩
        obtain ⟨c, hc⟩ := toMatrix_swap (pt (C r₁ θ) xs) (E * G⁻¹)
        have h5 : toMatrix E' * (toMatrix (pt (C r₁ θ) xs) * (toMatrix E * T)) =
            c • (toMatrix (E' * (E * G⁻¹)) * (toMatrix (pt (C r₁ θ) (x :: xs)) * T)) := by
          have h6 : toMatrix E = toMatrix (E * G⁻¹) * toMatrix G := by
            rw [← map_mul, inv_mul_cancel_right]
          have h7 : toMatrix (pt (C r₁ θ) (x :: xs)) =
              toMatrix (pt (C r₁ θ) xs) * toMatrix G := map_mul _ _ _
          rw [h6, h7, map_mul toMatrix E' (E * G⁻¹)]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (toMatrix E'), hc]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [h5, ket_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨z'', _, (colWt_mul_le q _ _).trans ?_, rfl⟩
        have h8 : colWt q (E * G⁻¹) ≤ 1 := by
          refine colCard_le_one (q x) fun y hy => ?_
          by_contra hyq
          have hyx : y ≠ x := fun h => hyq (by rw [h])
          have h10 := hE y fun h => by
            obtain ⟨a, ha, h⟩ := mem_spread.1 h
            rw [mem_singleton.1 ha] at h
            exact hyq (hdq _ _ h).symm
          rcases GenPauli.mem_support.1 hy with h | h
          · exact h (by simp [G, h10.1, Pi.single_eq_of_ne hyx])
          · exact h (by simp [G, h10.2, Pi.single_eq_of_ne hyx])
        omega
  obtain ⟨h1, h2⟩ := key _ h z T
  refine ⟨h1, Submodule.span_le.2 ?_ h2⟩
  rintro _ ⟨z', E, hE, rfl⟩
  obtain ⟨c, hc⟩ := exists_toMatrix_eq_smul (pt_sites (C r θ)).1 (pt_sites (C r θ)).2
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, ket_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨z', E, hE, rfl⟩

end PauliProgram

/-! ### The measurement of a logical operator -/

variable {ι κ Λ lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Λ] [DecidableEq Λ] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (F : S.Frame lam κ)

/-- **The operators measured**: a logical Pauli operator, the product of a list of Pauli operators
under conditions, and the generators of the stabilizers of the blocks. -/
noncomputable def lEn (Lc : List (Option Bc × Pauli (Λ × lam))) :
    Option (Λ × κ) → List (Option Bc × Pauli (Λ × ι))
  | none => Lc.map fun f => (f.1, lop F Λ f.2)
  | some bk => [(none, embedBlock bk.1 (F.gen bk.2))]

/-- The labels of the operators measured. -/
noncomputable def lK (Λ κ : Type) [Fintype Λ] [Fintype κ] : List (Option (Λ × κ)) :=
  none :: (univ : Finset (Λ × κ)).toList.map some

omit [DecidableEq κ] [DecidableEq Λ] in
/-- Every operator is measured. -/
theorem mem_lK (k : Option (Λ × κ)) : k ∈ lK Λ κ := by
  cases k <;> simp [lK]

omit [DecidableEq κ] [DecidableEq Λ] in
/-- Every operator is measured once. -/
theorem nodup_lK : (lK Λ κ).Nodup :=
  List.nodup_cons.2 ⟨by simp, (nodup_toList _).map (Option.some_injective _)⟩

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
/-- The logical operator measured. -/
theorem enV_lEn_none (θ : Bc → F2) (Lc : List (Option Bc × Pauli (Λ × lam))) :
    enV θ (lEn F Lc none) = lop F Λ (enV θ Lc) := by
  change enV θ (Lc.map fun f => (f.1, lop F Λ f.2)) = _
  induction Lc with
  | nil => exact (map_one _).symm
  | cons f fs ih =>
    rw [List.map_cons, enV, enV, ih, map_mul]
    congr 1
    unfold pw
    split_ifs
    · rfl
    · exact (map_one _).symm

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
/-- The generators measured. -/
theorem enV_lEn_some (θ : Bc → F2) (Lc : List (Option Bc × Pauli (Λ × lam))) (bk : Λ × κ) :
    enV θ (lEn F Lc (some bk)) = embedBlock bk.1 (F.gen bk.2) := by
  rw [lEn, enV, enV, one_mul]
  exact ite_eq_left rfl

variable (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (t : ℕ) (x₀ : Λ × ι)
  (Lc : List (Option Bc × Pauli (Λ × lam))) (l : ℕ)

/-- **The measurement of a logical operator with the generators** (Gottesman, Sections 12.2.3
and 13.3). -/
noncomputable def lm : List (MLoc V Bc) := jm w t x₀ (lEn F Lc) (lK Λ κ) l

/-- **The syndromes** measured. -/
noncomputable def lS (r : ℕ → F2) (b : Λ) (k : κ) : F2 :=
  jO w t x₀ (lEn F Lc) (lK Λ κ) l r (some (b, k))

/-- **The logical outcome** of the measurement of the logical operator `P`, corrected by the
operator of the table for the syndromes. -/
noncomputable def lB (P : Pauli (Λ × lam)) (r : ℕ → F2) : F2 :=
  jO w t x₀ (lEn F Lc) (lK Λ κ) l r none +
    Symp.form (lop F Λ P).toSymp (errC F (lS F w t x₀ Lc l r)).toSymp

variable {F w t x₀ Lc l} [DecidableEq V] [Fintype V] {θ : Bc → F2} {C Cl : Type} [DecidableEq C]
  [DecidableEq Cl] {p : V → C} {cl : ι → Cl}

omit [Fintype κ] [DecidableEq κ] in
/-- The operators measured are involutions. -/
theorem jA_sq (hP2 : enV θ Lc * enV θ Lc = 1) (k : Option (Λ × κ)) :
    jA θ (lEn F Lc) k * jA θ (lEn F Lc) k = 1 := by
  rw [jA, ← map_mul]
  cases k with
  | none => rw [enV_lEn_none, ← map_mul, hP2, map_one, map_one]
  | some bk =>
    rw [enV_lEn_some, map_mul]
    exact toMatrix_mul_self_of_isHermitian ((isHermitian_embedBlock_iff _ _).2
      (F.isBasis.isGeneratedBy.isHermitian _))

omit [Fintype κ] [DecidableEq κ] in
/-- The operators measured commute. -/
theorem jA_comm (k k' : Option (Λ × κ)) :
    Commute (jA θ (lEn F Lc) k) (jA θ (lEn F Lc) k') := by
  have h : Commute (enV θ (lEn F Lc k)) (enV θ (lEn F Lc k')) := by
    have h1 : ∀ bk : Λ × κ, Commute (enV θ (lEn F Lc none)) (enV θ (lEn F Lc (some bk))) := by
      intro bk
      rw [enV_lEn_none, enV_lEn_some]
      exact commute_lop_embedBlock F _ _ _
    rcases k with _ | ⟨b, k⟩ <;> rcases k' with _ | ⟨b', k'⟩
    · exact Commute.refl _
    · exact h1 _
    · exact (h1 _).symm
    · rw [enV_lEn_some, enV_lEn_some]
      by_cases hb : b = b'
      · subst hb
        exact (commute_embedBlock_same_iff _ _ _).2 (F.isBasis.isGeneratedBy.commute _ _)
      · exact commute_embedBlock_of_ne hb _ _
  exact h.map toMatrix

section Core

variable (z₀ : F.toLogicalFrame.ZeroState)

omit [Fintype κ] [DecidableEq κ] in
/-- The logical operator on the states with the syndromes `σ`. -/
theorem lop_mul_encP (P : Pauli (Λ × lam)) (σ : Λ → κ → F2) :
    toMatrix (lop F Λ P) * encP F z₀ σ =
      sgn (Symp.form (lop F Λ P).toSymp (errC F σ).toSymp) •
        (encP F z₀ σ * toMatrix P) := by
  rw [← toMatrix_errC, ← Matrix.mul_assoc, toMatrix_mul_swap, Matrix.smul_mul, Matrix.mul_assoc,
    lop_mul_encP_zero, ← Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- **The projection of the states with the syndromes `σ`** vanishes for other outcomes, and is
the projection of the logical state for these outcomes. -/
theorem Pj_mul_encP {P : Pauli (Λ × lam)} (hP : enV θ Lc = P) (o : Option (Λ × κ) → F2)
    (σ : Λ → κ → F2) (K : Matrix (Λ × lam → F2) J ℂ) :
    (∀ b k, o (some (b, k)) = σ b k) ∧ (∃ c : ℂ, Pj (jA θ (lEn F Lc)) o (lK Λ κ) *
        (encP F z₀ σ * K) = c • (encP F z₀ σ * ((1 + sgn (o none +
          Symp.form (lop F Λ P).toSymp (errC F σ).toSymp) • toMatrix P) * K))) ∨
      Pj (jA θ (lEn F Lc)) o (lK Λ κ) * (encP F z₀ σ * K) = 0 := by
  subst hP
  set β := Symp.form (lop F Λ (enV θ Lc)).toSymp (errC F σ).toSymp with hβ
  set K' : Matrix (Λ × lam → F2) J ℂ := (1 + sgn (o none + β) • toMatrix (enV θ Lc)) * K with hK'
  have h1 : Pj (jA θ (lEn F Lc)) o (lK Λ κ) * (encP F z₀ σ * K) =
      Pj (jA θ (lEn F Lc)) o ((univ : Finset (Λ × κ)).toList.map some) * (encP F z₀ σ * K') := by
    rw [lK, Pj, Matrix.mul_assoc]
    congr 1
    rw [hK', jA, enV_lEn_none, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, lop_mul_encP, smul_smul, ← hβ, ← sgn_add,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have h2 : ∀ bk : Λ × κ, jA θ (lEn F Lc) (some bk) * (encP F z₀ σ * K') =
      sgn (σ bk.1 bk.2) • (encP F z₀ σ * K') := fun bk => by
    rw [jA, enV_lEn_some, ← Matrix.mul_assoc, gen_mul_encP, Matrix.smul_mul]
  rw [h1]
  by_cases h : ∀ b k, o (some (b, k)) = σ b k
  · refine .inl ⟨h, Pj_mul_eigen o (fun k => k.elim 0 fun bk => σ bk.1 bk.2) fun k hk => ?_⟩
    obtain ⟨bk, -, rfl⟩ := List.mem_map.1 hk
    exact h2 bk
  · push Not at h
    obtain ⟨b, k, hbk⟩ := h
    exact .inr (Pj_mul_eq_zero jA_comm (List.mem_map.2 ⟨(b, k), mem_toList.2 (mem_univ _), rfl⟩)
      hbk (h2 (b, k)))

/-- **The measurement on an encoded state with few errors** (Gottesman, Sections 12.2.3 and
13.3): with at most `R` errors and `s` faults, `R + s ≤ t`, the logical operator `P` is measured
with the outcome `lB`, and the syndromes are those of an error in at most `R + s` columns
together with the errors after the measurement. -/
theorem lm_good (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1)) {P : Pauli (Λ × lam)}
    (hP : enV θ Lc = P) (hP2 : P * P = 1) {s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (lm F w t x₀ Lc l) s r r' M) {R : ℕ}
    (hR : R + s ≤ t) {E : Pauli (Λ × ι)} (hE : colWt (Prod.map id cl) E ≤ R) (z : V → F2)
    (K : Matrix (Λ × lam → F2) J ℂ) :
    M * ket (dW w) z (toMatrix E * (encP F z₀ 0 * K)) ∈ Submodule.span ℂ
      {N | ∃ (z' : V → F2) (E' : Pauli (Λ × ι)), colWt (Prod.map id cl) E' ≤ s ∧
        colWt (Prod.map id cl) E' + colWt (Prod.map id cl) (errC F (lS F w t x₀ Lc l r')) ≤ R + s ∧
        N = ket (dW w) z' (toMatrix E' * (encP F z₀ (lS F w t x₀ Lc l r') *
          ((1 + sgn (lB F w t x₀ Lc l P r') • toMatrix P) * K)))} := by
  have h0 : enV θ Lc * enV θ Lc = 1 := by rw [hP, hP2]
  have h1 := jm_run hw (θ := θ) (en := lEn F Lc) (jA_sq h0) jA_comm mem_lK nodup_lK h (by omega) z
    (toMatrix E * (encP F z₀ (0 : Λ → κ → F2) * K))
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨z', E₁, E₂, hE', rfl⟩
  have h2 : colWt (Prod.map id cl) (E₁ * E) ≤ R + colWt (Prod.map id cl) E₁ :=
    (colWt_mul_le _ _ _).trans (by omega)
  have h8 : ∀ b, colWt cl (blockSlice (E₁ * E) b) ≤ t := fun b => by
    have h9 : colWt cl (blockSlice (E₁ * E) b) ≤ ∑ b, colWt cl (blockSlice (E₁ * E) b) :=
      single_le_sum (f := fun b => colWt cl (blockSlice (E₁ * E) b)) (fun _ _ => Nat.zero_le _)
        (mem_univ b)
    rw [← colWt_blocks] at h9
    omega
  obtain ⟨c, hc⟩ := exists_mul_encP_zero F z₀ hF hd h8
  have h3 : toMatrix E₁ * (toMatrix E * (encP F z₀ (0 : Λ → κ → F2) * K)) =
      c • (encP F z₀ (synB F (E₁ * E)) * K) := by
    rw [← Matrix.mul_assoc, ← map_mul, ← Matrix.mul_assoc, hc, Matrix.smul_mul]
  rw [h3, Matrix.mul_smul, Matrix.mul_smul, ket_smul]
  refine Submodule.smul_mem _ _ ?_
  rcases Pj_mul_encP z₀ hP (jO w t x₀ (lEn F Lc) (lK Λ κ) l r') (synB F (E₁ * E)) K with
    ⟨h4, c', h5⟩ | h4
  · have h6 : lS F w t x₀ Lc l r' = synB F (E₁ * E) := funext fun b => funext fun k => h4 b k
    rw [h5, Matrix.mul_smul, ket_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have h7 := weight_errC_synB_le F hF (E₁ * E)
    refine ⟨z', E₂, by omega, by rw [h6]; omega, ?_⟩
    rw [lB, h6]
  · rw [h4, Matrix.mul_zero, ket_zero]
    exact zero_mem _

/-- **The measurement on any state** with `s ≤ t` faults gives a state with the syndromes
measured, up to an error in `s` columns. -/
theorem lm_any (hw : Spaced p (Prod.map id cl) w) (hP2 : enV θ Lc * enV θ Lc = 1) {s : ℕ}
    {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (lm F w t x₀ Lc l) s r r' M) (hs : s ≤ t)
    (z : V → F2) (T : Matrix (Λ × ι → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ
      {N | ∃ (z' : V → F2) (E' : Pauli (Λ × ι)) (K : Matrix (Λ × lam → F2) J ℂ),
        colWt (Prod.map id cl) E' ≤ s ∧
        N = ket (dW w) z' (toMatrix E' * (encP F z₀ (lS F w t x₀ Lc l r') * K))} := by
  have h1 := jm_run hw (θ := θ) (en := lEn F Lc) (jA_sq hP2) jA_comm mem_lK nodup_lK h hs z T
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨z', E₁, E₂, hE', rfl⟩
  have h2 : toMatrix E₁ * T = ∑ σ : Λ → κ → F2, encP F z₀ σ * ((encP F z₀ σ)ᴴ *
      (toMatrix E₁ * T)) := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, sum_encP_mul_conjTranspose, Matrix.one_mul]
  rw [h2, Matrix.mul_sum, Matrix.mul_sum]
  have h3 : ∀ G : (Λ → κ → F2) → Matrix (Λ × ι → F2) J ℂ,
      ket (dW w) z' (∑ σ, G σ) = ∑ σ, ket (dW w) z' (G σ) := fun G => by
    induction (univ : Finset (Λ → κ → F2)) using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty, ket_zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ket_add, ih]
  rw [h3]
  refine sum_mem fun σ _ => ?_
  rcases Pj_mul_encP (Lc := Lc) z₀ rfl (jO w t x₀ (lEn F Lc) (lK Λ κ) l r') σ
    ((encP F z₀ σ)ᴴ * (toMatrix E₁ * T)) with ⟨h4, c', h5⟩ | h4
  · have h6 : lS F w t x₀ Lc l r' = σ := funext fun b => funext fun k => h4 b k
    rw [h5, Matrix.mul_smul, ket_smul, h6]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨z', E₂, _, by omega, rfl⟩
  · rw [h4, Matrix.mul_zero, ket_zero]
    exact zero_mem _

end Core

end StabKit

end HilbertMB
