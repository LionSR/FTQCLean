/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.DeltaReduction

open Finset

/-! ### Sum-location projection helpers -/

example : filterInl ({Sum.inl (0 : Fin 2), Sum.inr true, Sum.inl 1} : Finset (Fin 2 ⊕ Bool)) =
    {0, 1} := by
  decide

example : filterInr ({Sum.inl (0 : Fin 2), Sum.inr true, Sum.inl 1} : Finset (Fin 2 ⊕ Bool)) =
    {true} := by
  decide

example (Φ : Finset (Fin 2 ⊕ Bool)) :
    mapInl (filterInl Φ) ∪ mapInr (filterInr Φ) = Φ :=
  mapInl_union_mapInr_filter Φ

example (p₁ : Fin 2 → ℝ) (p₂ : Bool → ℝ) (S : Finset (Fin 2 ⊕ Bool)) :
    ∏ x ∈ S, Sum.elim p₁ p₂ x = (∏ a ∈ filterInl S, p₁ a) * (∏ b ∈ filterInr S, p₂ b) :=
  prod_sum_elim p₁ p₂ S

/-! ### Concrete incomplete circuits and witness-based `δ`-reduction (TKY Defs 12–13, Lemma 16) -/

/-- A trivial deterministic incomplete circuit whose realization records whether a fault occurred
(`Bool`) and whose ideal semantics is `false`. -/
private def toyCirc (Loc : Type*) : IncompleteCircuit Loc Bool where
  Real Φ := { b : Bool // Φ = ∅ → b = false }
  sem r := r.1
  ideal := false
  sem_empty r := r.2 rfl

/-- A 3-location majority gadget on `Fin 3` reducing to a 1-location circuit on `Unit`:
flag fires iff `#Φ ≥ 2`, and non-failing fault paths map to `∅` (`mapPath Φ = ∅`) when we
simulate ideal output for `#Φ ≤ 1`, or to `{()}` when `#Φ = 1`. -/
private def majReduction (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduction (toyCirc (Fin 3)) (toyCirc Unit) (fun _ => p₀) (fun _ => 3 * p₀)
      (3 * p₀ ^ 2) := by
  have hbase := DeltaReduction.ofThreshold
    (C := toyCirc (Fin 3)) (C' := toyCirc Unit) (p := fun _ => p₀) (q := fun _ => 3 * p₀)
    (flag := fun Φ => decide (1 < Φ.card))
    (mapPath := fun Φ => if Φ.Nonempty then {()} else ∅)
    (sim := fun {Φ} _ r => by
      by_cases hne : Φ.Nonempty
      · refine ⟨⟨r.1, fun h => by simp [hne] at h⟩, rfl⟩
      · have hempty : Φ = ∅ := not_nonempty_iff_eq_empty.mp hne
        refine ⟨⟨false, fun _ => rfl⟩, (r.2 hempty).symm⟩)
    (R := univ) (t := 1) (A := 3) (hA := by decide) (hp₀0 := hp₀) (hp₀ := fun _ _ => le_rfl)
    (hfail := fun Φ hΦ => by simpa using of_decide_eq_true hΦ)
    (malignant := fun _ => ({0}, {1}, {2}) |> fun t => {t.1, t.2.1, t.2.2})
    (hwit := fun Φ _ => by
      by_cases hne : Φ.Nonempty
      · obtain ⟨x, hx⟩ := hne
        refine ⟨fun _ => {x}, fun L hL => ?_,
          fun L _ L' _ hne' => absurd (Subsingleton.elim L L') hne'⟩
        refine ⟨?_, singleton_subset_iff.mpr hx⟩
        fin_cases x <;> simp
      · refine ⟨fun _ => ∅, fun L hL => by simp [hne] at hL,
          fun L _ L' _ hne' => absurd (Subsingleton.elim L L') hne'⟩)
    (hq := fun _ => by
      have h01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
      have h02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
      have h12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
      simp [h01, h02, h12]
      linarith)
  have hchoose : ((Nat.choose 3 2 : ℕ) : ℝ) * p₀ ^ 2 = 3 * p₀ ^ 2 := by norm_num
  simpa [hchoose] using hbase

example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces (toyCirc (Fin 3)) (toyCirc Unit) (fun _ => p₀) (fun _ => 3 * p₀)
      (3 * p₀ ^ 2) :=
  ⟨majReduction p₀ hp₀⟩

/-! ### Transitive rule, chaining, and non-vacuous `flag ∅ = true` edge case (TKY Lemma 14) -/

example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces (toyCirc (Fin 3)) (toyCirc Unit) (fun _ => p₀) (fun _ => 3 * p₀)
      (3 * p₀ ^ 2 + 0) :=
  DeltaReduces.trans ⟨majReduction p₀ hp₀⟩ (DeltaReduces.refl (toyCirc Unit) (fun _ => 3 * p₀))

/-- Even when the second reduction unconditionally flags (`flag₂ ∅ = true`, forcing `1 ≤ δ₂`),
the transitive rule holds with zero extra hypotheses. -/
example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces (toyCirc (Fin 3)) (toyCirc Unit) (fun _ => p₀) (fun _ => 0)
      (3 * p₀ ^ 2 + 1) := by
  let R₂ : DeltaReduction (toyCirc Unit) (toyCirc Unit) (fun _ => 3 * p₀) (fun _ => 0) 1 :=
    { flag := fun _ => true
      mapPath := fun _ => ∅
      sim := fun h => absurd h.symm Bool.false_ne_true
      flag_le := fun hw => by simp [hw.sum_eq_one]
      superset_le := fun _ S => by simp }
  exact ⟨(majReduction p₀ hp₀).trans R₂⟩

example {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)] {Sem : Type*}
    (C : ∀ m, IncompleteCircuit (LocF m) Sem) (p : ∀ m, LocF m → ℝ) (δ : ℕ → ℝ) (L : ℕ)
    (h : ∀ m < L, DeltaReduces (C m) (C (m + 1)) (p m) (p (m + 1)) (δ m)) :
    DeltaReduces (C 0) (C L) (p 0) (p L) (∑ m ∈ range L, δ m) :=
  DeltaReduces.chain C p δ L h

/-! ### Extension rule, left extension, and parallel composition (TKY Lemma 15) -/

example (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces ((toyCirc (Fin 3)).compose Bool.xor (toyCirc Bool))
      ((toyCirc Unit).compose Bool.xor (toyCirc Bool))
      (Sum.elim (fun _ => p₀) (fun _ => p₁)) (Sum.elim (fun _ => 3 * p₀) (fun _ => p₁))
      (3 * p₀ ^ 2) :=
  ⟨(majReduction p₀ hp₀).extend Bool.xor (toyCirc Bool) (fun _ => p₁)⟩

example (p₀ p₁ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces ((toyCirc Bool).compose Bool.xor (toyCirc (Fin 3)))
      ((toyCirc Bool).compose Bool.xor (toyCirc Unit))
      (Sum.elim (fun _ => p₁) (fun _ => p₀)) (Sum.elim (fun _ => p₁) (fun _ => 3 * p₀))
      (3 * p₀ ^ 2) :=
  ⟨(majReduction p₀ hp₀).extend_left Bool.xor (toyCirc Bool) (fun _ => p₁)⟩

example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces ((toyCirc (Fin 3)).compose Bool.xor (toyCirc (Fin 3)))
      ((toyCirc Unit).compose Bool.xor (toyCirc Unit))
      (Sum.elim (fun _ => p₀) (fun _ => p₀)) (Sum.elim (fun _ => 3 * p₀) (fun _ => 3 * p₀))
      (3 * p₀ ^ 2 + 3 * p₀ ^ 2) :=
  ⟨(majReduction p₀ hp₀).parallel Bool.xor (majReduction p₀ hp₀)⟩

/-! ### Rectangle reducibility and two-rate / threshold bounds (TKY Lemma 17) -/

/-- A concrete rectangle on `Unit ⊕ Fin 2` (1 incoming residual + 2 gadget locations) reducing to
`Unit`: fails iff all 3 locations are faulty; otherwise leaves a residual iff some location is
faulty. -/
private def toyRect : RectangleReduction (toyCirc (Unit ⊕ Fin 2)) (toyCirc Unit) where
  fail Φ := decide (Φ = univ)
  residual Φ := if Φ.Nonempty then {()} else ∅
  sim {Φ} _ r := by
    by_cases hne : Φ.Nonempty
    · refine ⟨⟨r.1, fun h => by simp [hne] at h⟩, rfl⟩
    · have hempty : Φ = ∅ := not_nonempty_iff_eq_empty.mp hne
      refine ⟨⟨false, fun _ => rfl⟩, (r.2 hempty).symm⟩
  failFamily := {univ}
  exists_fail_witness Φ hΦ := ⟨univ, mem_singleton_self _, (of_decide_eq_true hΦ).symm.subset⟩
  resMalignant _ := {{Sum.inl ()}, {Sum.inr 0}, {Sum.inr 1}}
  exists_disjoint_res_witness Φ _ := by
    by_cases hne : Φ.Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨fun _ => {x}, fun L _ => ⟨?_, singleton_subset_iff.mpr hx⟩,
        fun L _ L' _ hne' => absurd (Subsingleton.elim L L') hne'⟩
      rcases x with ⟨⟩ | y
      · simp
      · fin_cases y <;> simp
    · refine ⟨fun _ => ∅, fun L hL => by simp [hne] at hL,
        fun L _ L' _ hne' => absurd (Subsingleton.elim L L') hne'⟩

example (rIn rGad : ℝ) (hrIn : 0 ≤ rIn) (hrGad : 0 ≤ rGad) :
    DeltaReduces (toyCirc (Unit ⊕ Fin 2)) (toyCirc Unit)
      (Sum.elim (fun _ => rIn) (fun _ => rGad)) (fun _ => rIn + 2 * rGad)
      (rIn * rGad ^ 2) := by
  refine toyRect.deltaReduces_twoRate (fun _ => hrIn) (fun _ => hrGad)
    (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
  · have h1 : (filterInl (univ : Finset (Unit ⊕ Fin 2))).card = 1 := by decide
    have h2 : (filterInr (univ : Finset (Unit ⊕ Fin 2))).card = 2 := by decide
    simp [toyRect, h1, h2]
  · intro _
    have h01 : ({Sum.inl ()} : Finset (Unit ⊕ Fin 2)) ≠ {Sum.inr 0} := by decide
    have h02 : ({Sum.inl ()} : Finset (Unit ⊕ Fin 2)) ≠ {Sum.inr 1} := by decide
    have h12 : ({Sum.inr 0} : Finset (Unit ⊕ Fin 2)) ≠ {Sum.inr 1} := by decide
    have c1l : (filterInl ({Sum.inl ()} : Finset (Unit ⊕ Fin 2))).card = 1 := by decide
    have c1r : (filterInr ({Sum.inl ()} : Finset (Unit ⊕ Fin 2))).card = 0 := by decide
    have c2l : (filterInl ({Sum.inr 0} : Finset (Unit ⊕ Fin 2))).card = 0 := by decide
    have c2r : (filterInr ({Sum.inr 0} : Finset (Unit ⊕ Fin 2))).card = 1 := by decide
    have c3l : (filterInl ({Sum.inr 1} : Finset (Unit ⊕ Fin 2))).card = 0 := by decide
    have c3r : (filterInr ({Sum.inr 1} : Finset (Unit ⊕ Fin 2))).card = 1 := by decide
    simp [toyRect, h01, h02, h12, c1l, c1r, c2l, c2r, c3l, c3r]
    linarith

example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces (toyCirc (Unit ⊕ Fin 2)) (toyCirc Unit)
      (fun _ => p₀) (fun _ => (Nat.choose 3 1 : ℝ) * p₀ ^ 1)
      ((Nat.choose 3 3 : ℝ) * p₀ ^ 3) :=
  toyRect.deltaReduces_threshold hp₀ (fun _ => hp₀) (fun _ => le_rfl)
    univ 2 3 (by decide)
    (fun Φ hΦ => by
      have h : Φ = univ := of_decide_eq_true hΦ
      subst h; decide)
    (fun _ => univ) 1 3
    (fun _ => by
      intro S hS
      simp only [toyRect, mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> simp)
    (fun _ => by decide)

example (pIn : Unit → ℝ) (pGad : Fin 2 → ℝ) (p₀ : Bool → ℝ) :
    DeltaReduces ((toyCirc (Unit ⊕ Fin 2)).compose Bool.xor (toyCirc Bool))
      ((toyCirc Unit).compose Bool.xor (toyCirc Bool))
      (Sum.elim (Sum.elim pIn pGad) p₀)
      (Sum.elim (toyRect.resRate pIn pGad) p₀)
      (toyRect.failRate pIn pGad) :=
  toyRect.extend_deltaReduces Bool.xor (toyCirc Bool) pIn pGad p₀

/-! ### Exact `δ = 0` bridge to `LevelReduction` / `LevelReduces` and closed-circuit bounds -/

example {Loc₁ Loc₀ Out I : Type*} [Fintype Loc₁] [DecidableEq Loc₁]
    [Fintype Loc₀] [DecidableEq Loc₀] [Fintype Out] [Fintype I]
    {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    (R : LevelReduction N₁ N₀) {q q' : ℝ} (hqr : ∀ L, R.rate (fun _ => q) L ≤ q') :
    LevelReduces I N₁ N₀ q q' :=
  ((R.toDeltaReduces (fun _ => q)).mono (fun _ => le_rfl) hqr le_rfl).toLevelReduces

example {Loc₁ Loc₀ Out I : Type*} [Fintype Loc₁] [DecidableEq Loc₁]
    [Fintype Loc₀] [DecidableEq Loc₀] [Fintype Out] [Fintype I]
    {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    {p : Loc₁ → ℝ} {q : Loc₀ → ℝ} {δ : ℝ}
    (h : DeltaReduces N₁.toIncompleteCircuit N₀.toIncompleteCircuit p q δ)
    (ν : AdvNoise N₁ I) (hν : ∀ l, ν.rate l ≤ p l) :
    statDist ν.out N₀.ideal ≤ δ + ∑ L, q L :=
  h.statDist_out_ideal_le ν hν

example {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)]
    {Out I : Type*} [Fintype Out] [Fintype I]
    (M : ∀ m, NoisyCircuit (LocF m) Out) (p : ∀ m, LocF m → ℝ) (δ : ℕ → ℝ) (L : ℕ)
    (hred : ∀ m < L, DeltaReduces (M m).toIncompleteCircuit (M (m + 1)).toIncompleteCircuit
      (p m) (p (m + 1)) (δ m))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p 0 l) :
    statDist ν.out (M L).ideal ≤ (∑ m ∈ range L, δ m) + ∑ l, p L l :=
  DeltaReduces.chain_statDist_out_ideal_le M p δ L hred ν hν
