/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.CatMeas
/-!
# The repeated measurement of commuting Pauli operators (Section 12.2.3)

Gottesman, Section 12.2.3. Commuting Pauli operators `Q k` are measured one after the other with
cat states; the measurement of all of them is repeated `(t + 1) ^ 2` times and the value of the
first `t + 1` consecutive equal rounds is taken.

## Main definitions and statements

* `Pj`: the product of the operators `1 ± Q k`.
* `jm`, `jO`: the program and the outcomes decided.
* `jm_run`: with `s ≤ t` faults the program projects onto the eigenspaces of the outcomes decided,
  up to errors on at most `s` sites before and after the projection.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

/-! ### The projections -/

section Proj

variable {K X J : Type} [Fintype X] [DecidableEq X]

/-- **The product of the operators `1 ± A k`** with the signs `o k`, the first one applied
first. -/
noncomputable def Pj (A : K → Matrix X X ℂ) (o : K → F2) : List K → Matrix X X ℂ
  | [] => 1
  | k :: ks => Pj A o ks * (1 + sgn (o k) • A k)

variable {A : K → Matrix X X ℂ}

/-- The product depends on the signs of its operators only. -/
theorem Pj_congr {o o' : K → F2} {ks : List K} (h : ∀ k ∈ ks, o k = o' k) :
    Pj A o ks = Pj A o' ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [Pj, Pj, ih fun k hk => h k (List.mem_cons_of_mem _ hk), h k List.mem_cons_self]

/-- An operator that commutes with the operators `A k` commutes with the projection. -/
theorem commute_Pj {B : Matrix X X ℂ} (hB : ∀ k, Commute B (A k)) (o : K → F2) (ks : List K) :
    Commute B (Pj A o ks) := by
  induction ks with
  | nil => exact Commute.one_right B
  | cons k ks ih =>
    exact ih.mul_right ((Commute.one_right B).add_right ((hB k).smul_right _))

/-- **The projection is an eigenvector of the operators measured.** -/
theorem mul_Pj (hsq : ∀ k, A k * A k = 1) (hA : ∀ k k', Commute (A k) (A k')) (o : K → F2)
    {ks : List K} {k : K} (hk : k ∈ ks) : A k * Pj A o ks = sgn (o k) • Pj A o ks := by
  induction ks with
  | nil => exact absurd hk List.not_mem_nil
  | cons k' ks ih =>
    rw [Pj, ← Matrix.mul_assoc]
    by_cases h : k ∈ ks
    · rw [ih h, Matrix.smul_mul]
    · obtain rfl : k = k' := (List.mem_cons.1 hk).resolve_right h
      rw [(commute_Pj (hA k) o ks).eq, Matrix.mul_assoc, ← Matrix.mul_smul]
      congr 1
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsq, smul_add, smul_smul, sgn_mul_self,
        one_smul, add_comm]

/-- **The projection on other eigenvalues vanishes.** -/
theorem Pj_mul_eq_zero (hA : ∀ k k', Commute (A k) (A k')) {o : K → F2} {ks : List K} {k : K}
    (hk : k ∈ ks) {b : F2} (hb : o k ≠ b) {T : Matrix X J ℂ} (hT : A k * T = sgn b • T) :
    Pj A o ks * T = 0 := by
  have h0 : (1 + sgn (o k) • A k) * T = 0 := by
    have h1 : b = o k + 1 := by
      have h2 : ∀ b c : F2, c ≠ b → b = c + 1 := by decide
      exact h2 b _ hb
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hT, smul_smul, h1, sgn_add, ← mul_assoc,
      sgn_mul_self, one_mul, PauliFrame.ECCircuit.sgn_one, neg_one_smul, add_neg_cancel]
  induction ks generalizing T with
  | nil => exact absurd hk List.not_mem_nil
  | cons k' ks ih =>
    rw [Pj, Matrix.mul_assoc]
    by_cases h : k ∈ ks
    · have hcm : Commute (A k) (1 + sgn (o k') • A k') :=
        (Commute.one_right _).add_right ((hA k k').smul_right _)
      have hcm' : Commute (1 + sgn (o k) • A k) (1 + sgn (o k') • A k') :=
        (Commute.one_left _).add_left (hcm.smul_left _)
      refine ih h ?_ ?_
      · rw [← Matrix.mul_assoc, hcm.eq, Matrix.mul_assoc, hT, Matrix.mul_smul]
      · rw [← Matrix.mul_assoc, hcm'.eq, Matrix.mul_assoc, h0, Matrix.mul_zero]
    · obtain rfl : k = k' := (List.mem_cons.1 hk).resolve_right h
      rw [h0, Matrix.mul_zero]

end Proj

/-! ### One round -/

variable {D V J Bc K : Type} [DecidableEq D] [Fintype D]

/-- Two Pauli operators commute up to a sign. -/
theorem toMatrix_swap (P Q : Pauli D) :
    ∃ c : ℂ, toMatrix P * toMatrix Q = c • (toMatrix Q * toMatrix P) := by
  rcases Pauli.commute_or_mul_eq_neg_mul P Q with h | h
  · exact ⟨1, by rw [← map_mul, h.eq, map_mul, one_smul]⟩
  · exact ⟨-1, by rw [← map_mul, h, Pauli.toMatrix_neg, map_mul, neg_one_smul]⟩

variable [DecidableEq K] (w : D ⊕ D ⊕ Unit ↪ V) (t : ℕ) (x₀ : D)
  (en : K → List (Option Bc × Pauli D)) (ks : List K)

/-- **One round of measurements** of the operators `k` of a list. -/
noncomputable def jr (l : ℕ) : List (MLoc V Bc) := forE (fun k => cm w t x₀ (en k)) ks l

/-- The outcomes of one round. -/
noncomputable def jV (l : ℕ) (r : ℕ → F2) : K → F2 :=
  valE (fun k => cm w t x₀ (en k)) (fun k => cmV w t x₀ (en k)) ks l r

/-- **The repeated measurement of the operators** (Gottesman, Section 12.2.3). -/
noncomputable def jm (l : ℕ) : List (MLoc V Bc) :=
  rds (jr w t x₀ en ks) (jr w t x₀ en ks 0).length (nR t) l

/-- **The outcomes decided.** -/
noncomputable def jO [Fintype K] (l : ℕ) (r : ℕ → F2) : K → F2 :=
  (decide t (hist (jV w t x₀ en ks) (jr w t x₀ en ks 0).length (nR t) l r)).getD 0

variable {w t x₀ en ks}

omit [DecidableEq K] in
/-- The number of locations of a round does not depend on its first location. -/
theorem length_jr (l : ℕ) : (jr w t x₀ en ks l).length = (jr w t x₀ en ks 0).length :=
  length_forE (fun k l l' => by rw [length_cm, length_cm]) ks l 0

/-- The outcomes of a round are read from its locations. -/
theorem jV_congr {l : ℕ} {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (jr w t x₀ en ks 0).length → r i = r' i) :
    jV w t x₀ en ks l r = jV w t x₀ en ks l r' :=
  valE_congr (fun k l r r' h =>
    (cmV_congr h : cmV w t x₀ (en k) l r = cmV w t x₀ (en k) l r')) ks l
      (by rwa [← length_jr l] at h)

/-- The outcomes decided are read from the locations of the program. -/
theorem jO_congr [Fintype K] {l : ℕ} {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (jm w t x₀ en ks l).length → r i = r' i) :
    jO w t x₀ en ks l r = jO w t x₀ en ks l r' := by
  have h1 := hist_congr (v := jV w t x₀ en ks) (n := (jr w t x₀ en ks 0).length) (N := nR t)
    (fun l r r' h' => jV_congr h') fun i h1 h2 => h i h1 (by rwa [jm, length_rds length_jr])
  rw [jO, h1, ← jO]

variable [DecidableEq V] [Fintype V] {θ : Bc → F2} {C Q : Type} [DecidableEq C] [DecidableEq Q]
  {p : V → C} {q : D → Q}

/-- The operators measured. -/
noncomputable def jA (θ : Bc → F2) (en : K → List (Option Bc × Pauli D)) (k : K) :
    Matrix (D → F2) (D → F2) ℂ :=
  toMatrix (enV θ (en k))

/-- **One round without fault** projects onto the eigenspaces of the outcomes. -/
theorem jr_ideal (hks : ks.Nodup) {l : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (jr w t x₀ en ks l) 0 r r' M) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ z' : V → F2,
      N = ket (dW w) z' (Pj (jA θ en) (jV w t x₀ en ks l r') ks * T)} := by
  induction ks generalizing l r M z T with
  | nil =>
    cases h
    rw [Matrix.one_mul]
    exact Submodule.subset_span ⟨z, by rw [Pj, Matrix.one_mul]⟩
  | cons k ks ih =>
    have hk := List.nodup_cons.1 hks
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := MRun.append_ideal h
    have h3 : cmV w t x₀ (en k) l r₁ = cmV w t x₀ (en k) l r' :=
      cmV_congr fun i _ h' => (MRun.agree h2 (.inl h')).symm
    rw [Matrix.mul_assoc]
    refine mul_mem_of_span ?_ (cm_ideal h1 z T)
    rintro _ ⟨z', rfl⟩
    refine Submodule.span_mono ?_ (ih hk.2 h2 z' _)
    rintro _ ⟨z'', rfl⟩
    refine ⟨z'', ?_⟩
    have h4 : jV w t x₀ en (k :: ks) l r' =
        Function.update (jV w t x₀ en ks (l + (cm w t x₀ (en k) l).length) r') k
          (cmV w t x₀ (en k) l r') := rfl
    rw [Pj, h4, Function.update_self, h3, Matrix.mul_assoc]
    congr 2
    exact Pj_congr fun k' hk' => (Function.update_of_ne (fun h : k' = k => hk.1 (h ▸ hk')) _ _).symm

omit [DecidableEq K] in
/-- **One round with `s ≤ t` faults** applies products of the operators measured, up to an error
in at most `s` columns. -/
theorem jr_rough (hw : Spaced p q w) {l s : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (jr w t x₀ en ks l) s r r' M) (hs : s ≤ t) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (E g : Pauli D), colWt q E ≤ s ∧
      g ∈ Subgroup.closure (Set.range fun k => enV θ (en k)) ∧
        N = ket (dW w) z' (toMatrix E * (toMatrix g * T))} := by
  induction ks generalizing l s r M z T with
  | nil =>
    cases h
    rw [Matrix.one_mul]
    exact Submodule.subset_span
      ⟨z, 1, 1, (colWt_one q).le, one_mem _, by rw [map_one, Matrix.one_mul, Matrix.one_mul]⟩
  | cons k ks ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
    rw [Matrix.mul_assoc]
    refine mul_mem_of_span ?_ (cm_rough hw h1 (by omega) z T)
    rintro _ ⟨z', b, E, hE, rfl⟩
    refine Submodule.span_le.2 ?_ (ih h2 (by omega) z' (toMatrix (E * pw (enV θ (en k)) b) * T))
    rintro _ ⟨z'', E', g, hE', hg, rfl⟩
    obtain ⟨c, hc⟩ := toMatrix_swap g E
    have h3 : toMatrix E' * (toMatrix g * (toMatrix (E * pw (enV θ (en k)) b) * T)) =
        c • (toMatrix (E' * E) * (toMatrix (g * pw (enV θ (en k)) b) * T)) := by
      simp only [map_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (toMatrix E'), hc]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h3, ket_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨z'', E' * E, g * pw (enV θ (en k)) b, (colWt_mul_le q _ _).trans (by omega),
      mul_mem hg (pw_mem (Subgroup.subset_closure (Set.mem_range_self k)) b), rfl⟩

/-! ### The repeated measurement -/

omit [DecidableEq K] [DecidableEq V] [Fintype V] in
/-- A product of the operators measured acts by a scalar on the projection. -/
theorem closure_mul_Pj (hsq : ∀ k, jA θ en k * jA θ en k = 1)
    (hA : ∀ k k', Commute (jA θ en k) (jA θ en k')) (hks : ∀ k, k ∈ ks) (o : K → F2) {g : Pauli D}
    (hg : g ∈ Subgroup.closure (Set.range fun k => enV θ (en k))) :
    ∃ c : ℂ, toMatrix g * Pj (jA θ en) o ks = c • Pj (jA θ en) o ks ∧
      Pj (jA θ en) o ks * toMatrix g = c • Pj (jA θ en) o ks := by
  have hcm : ∀ k, Commute (toMatrix (enV θ (en k))) (Pj (jA θ en) o ks) := fun k =>
    commute_Pj (hA k) o ks
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨sgn (o k), mul_Pj hsq hA o (hks k), by
      rw [← (hcm k).eq]; exact mul_Pj hsq hA o (hks k)⟩
  | one => exact ⟨1, by rw [map_one, Matrix.one_mul, one_smul], by
      rw [map_one, Matrix.mul_one, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    refine ⟨b * a, ?_, ?_⟩
    · rw [map_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, ha, smul_smul]
    · rw [map_mul, ← Matrix.mul_assoc, ha', Matrix.smul_mul, hb', smul_smul, mul_comm]
  | inv x _ hx =>
    obtain ⟨a, ha, ha'⟩ := hx
    have h1 : toMatrix x⁻¹ * toMatrix x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : toMatrix x * toMatrix x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    by_cases h0 : a = 0
    · have h3 : Pj (jA θ en) o ks = 0 := by
        rw [← Matrix.one_mul (Pj (jA θ en) o ks), ← h1, Matrix.mul_assoc, ha, h0, zero_smul,
          Matrix.mul_zero]
      exact ⟨0, by rw [h3, Matrix.mul_zero, smul_zero], by rw [h3, Matrix.zero_mul, smul_zero]⟩
    · refine ⟨a⁻¹, ?_, ?_⟩
      · rw [← inv_smul_smul₀ h0 (toMatrix x⁻¹ * _), ← Matrix.mul_smul, ← ha, ← Matrix.mul_assoc,
          h1, Matrix.one_mul]
      · rw [← inv_smul_smul₀ h0 (_ * toMatrix x⁻¹), ← Matrix.smul_mul, ← ha', Matrix.mul_assoc,
          h2, Matrix.mul_one]

/-- **The repeated measurement with `s ≤ t` faults** (Gottesman, Section 12.2.3) projects onto
the eigenspaces of the outcomes decided, up to errors in at most `s` columns before and after the
projection. -/
theorem jm_run [Fintype K] (hw : Spaced p q w) (hsq : ∀ k, jA θ en k * jA θ en k = 1)
    (hA : ∀ k k', Commute (jA θ en k) (jA θ en k')) (hks : ∀ k, k ∈ ks) (hnd : ks.Nodup)
    {l s : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (jm w t x₀ en ks l) s r r' M) (hs : s ≤ t) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    M * ket (dW w) z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (E₁ E₂ : Pauli D),
      colWt q E₁ + colWt q E₂ ≤ s ∧ N = ket (dW w) z' (toMatrix E₂ *
        (Pj (jA θ en) (jO w t x₀ en ks l r') ks * (toMatrix E₁ * T)))} := by
  let Γ := Subgroup.closure (Set.range fun k => enV θ (en k))
  let P : (K → F2) → Matrix (D → F2) (D → F2) ℂ := fun o => Pj (jA θ en) o ks
  let U : ℕ → Submodule ℂ (Matrix (V → F2) J ℂ) := fun s => Submodule.span ℂ
    {N | ∃ (z' : V → F2) (E g : Pauli D), colWt q E ≤ s ∧ g ∈ Γ ∧
      N = ket (dW w) z' (toMatrix E * (toMatrix g * T))}
  let B : (K → F2) → ℕ → Submodule ℂ (Matrix (V → F2) J ℂ) := fun o s => Submodule.span ℂ
    {N | ∃ (z' : V → F2) (E₁ E₂ : Pauli D), colWt q E₁ + colWt q E₂ ≤ s ∧
      N = ket (dW w) z' (toMatrix E₂ * (P o * (toMatrix E₁ * T)))}
  let R : (K → F2) → Submodule ℂ (Matrix (V → F2) J ℂ) := fun o => Submodule.span ℂ
    {N | ∃ (z' : V → F2) (T' : Matrix (D → F2) J ℂ), (∀ k, jA θ en k * T' = sgn (o k) • T') ∧
      N = ket (dW w) z' T'}
  have h1 : colWt q (1 : Pauli D) = 0 := colWt_one q
  have hrun := rounds_of_run (v := jV w t x₀ en ks) length_jr (fun l r r' h => jV_congr h) h
  have h0 : ket (dW w) z T ∈ U 0 := Submodule.subset_span ⟨z, 1, 1, h1.le, one_mem _, by
    rw [map_one, Matrix.one_mul, Matrix.one_mul]⟩
  have key := hrun.decide_eq (t := t) (s₀ := 0) (v := ket (dW w) z T) (U := fun s => (U s : Set _))
    (B := fun o s => (B o s : Set _)) (R := fun o => (R o : Set _)) ?_ ?_ ?_ ?_
    (by omega) h0 (length_hist _ _ _ _ _)
  · rcases key with key | ⟨o, ho, key⟩
    · rw [key]
      exact zero_mem _
    · rw [zero_add] at key
      rw [jO, ho]
      exact key
  · rintro o M s v - ⟨l, r, r', h, rfl⟩ hv
    constructor
    · refine mul_mem_of_span ?_ hv
      rintro _ ⟨z, E, g, hE, hg, rfl⟩
      refine Submodule.span_le.2 ?_ (jr_ideal hnd h z _)
      rintro _ ⟨z', rfl⟩
      obtain ⟨c, hc⟩ := toMatrix_swap E g
      obtain ⟨c', -, hc'⟩ := closure_mul_Pj hsq hA hks (jV w t x₀ en ks l r') hg
      rw [← Matrix.mul_assoc (toMatrix E), hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc, hc', Matrix.smul_mul, ket_smul, ket_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      exact ⟨z', E, 1, by omega, by rw [map_one, Matrix.one_mul]⟩
    · refine mul_mem_of_span ?_ hv
      rintro _ ⟨z, E, g, hE, hg, rfl⟩
      refine Submodule.span_mono ?_ (jr_ideal hnd h z _)
      rintro _ ⟨z', rfl⟩
      exact ⟨z', _, fun k => by
        rw [← Matrix.mul_assoc, mul_Pj hsq hA _ (hks k), Matrix.smul_mul], rfl⟩
  · rintro s' o M s v hs' ⟨l, r, r', h, rfl⟩ hv
    refine mul_mem_of_span ?_ hv
    rintro _ ⟨z, E, g, hE, hg, rfl⟩
    refine Submodule.span_le.2 ?_ (jr_rough hw h (by omega) z _)
    rintro _ ⟨z', E', g', hE', hg', rfl⟩
    obtain ⟨c, hc⟩ := toMatrix_swap g' E
    rw [← Matrix.mul_assoc (toMatrix g'), hc, Matrix.smul_mul, Matrix.mul_smul, ket_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix E'), ← Matrix.mul_assoc (toMatrix g'),
      ← map_mul, ← map_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨z', _, _, (colWt_mul_le q _ _).trans (by omega), mul_mem hg' hg, rfl⟩
  · rintro s' o M s v a hs' ⟨l, r, r', h, rfl⟩ hv
    refine mul_mem_of_span ?_ hv
    rintro _ ⟨z, E₁, E₂, hE, rfl⟩
    refine Submodule.span_le.2 ?_ (jr_rough hw h (by omega) z _)
    rintro _ ⟨z', E', g', hE', hg', rfl⟩
    obtain ⟨c, hc⟩ := toMatrix_swap g' E₂
    obtain ⟨c', hc', -⟩ := closure_mul_Pj hsq hA hks a hg'
    rw [← Matrix.mul_assoc (toMatrix g'), hc, Matrix.smul_mul, Matrix.mul_smul, ket_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix g'), hc', Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, ket_smul, ← Matrix.mul_assoc (toMatrix E'), ← map_mul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨z', _, _, (Nat.add_le_add_left (colWt_mul_le q _ _) _).trans (by omega), rfl⟩
  · rintro o M v a ⟨l, r, r', h, rfl⟩ hv hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine (Submodule.mem_bot ℂ).1 (mul_mem_of_span ?_ hv)
    rintro _ ⟨z, T', hT', rfl⟩
    refine Submodule.span_le.2 ?_ (jr_ideal hnd h z _)
    rintro _ ⟨z', rfl⟩
    rw [Pj_mul_eq_zero hA (hks k) hk (hT' k), ket_zero]
    exact zero_mem _

end StabKit

end HilbertMB
