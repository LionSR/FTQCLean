/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.DeltaReduction
import FTQCLean.FT.Threshold.Reduction.PeierlsDeltaReduction
import FTQCLean.FT.Counting.Toric.SpacetimePeierlsResidual
import FTQCLean.FT.Threshold.Reduction.UnencodeDeltaReduction

open Finset Matrix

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

/-! ### `N`-block `piCompose` / `piReduce`, Peierls bridge, and level-dependent `δ`-chains -/

example (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    DeltaReduces
      (IncompleteCircuit.piCompose (fun f : Fin 3 → Bool => f 0 || f 1 || f 2)
        (fun _ : Fin 3 => toyCirc (Fin 3)))
      (IncompleteCircuit.piCompose (fun f : Fin 3 → Bool => f 0 || f 1 || f 2)
        (fun _ : Fin 3 => toyCirc Unit))
      (fun _ => p₀) (fun _ => 3 * p₀) (∑ _i : Fin 3, (3 * p₀ ^ 2)) :=
  DeltaReduces.piReduce (fun f : Fin 3 → Bool => f 0 || f 1 || f 2)
    (fun _ : Fin 3 => (⟨majReduction p₀ hp₀⟩ :
      DeltaReduces (toyCirc (Fin 3)) (toyCirc Unit) (fun _ => p₀) (fun _ => 3 * p₀)
        (3 * p₀ ^ 2)))

example {Δ : ℕ} {p : ℝ} (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2) :
    Decoder.peierlsResRate Δ p = 2 * Real.exp 1 * Real.sqrt p :=
  Decoder.peierlsResRate_eq_two_exp_sqrt hr

example {Δ : ℕ} {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2)
    (hp : p ≤ (p₀ / (6 * Real.exp 1)) ^ 2) :
    Decoder.peierlsResRate Δ p ≤ p₀ / 3 :=
  Decoder.peierlsResRate_le_div_three hp₀ hr hp

example {Con Obs ι Loc₀ Sem Sem₀ SemOut : Type*}
    [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
    [Fintype Loc₀] [DecidableEq Loc₀]
    {P : DistProblem Con Obs ι} {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (C.compose combine C₀) (C'.compose combine C₀)
      (Sum.elim (fun _ => p) p₀) (Sum.elim (fun _ => Decoder.peierlsResRate Δ p) p₀)
      (Decoder.peierlsFailRate (Fintype.card ι) Δ d p) :=
  hmin.isClusterHalving.extend_deltaReduces hΔ hΔ1 hd hd1 hr hsim combine C₀ p₀

example {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)]
    {Out I : Type*} [Fintype Out] [Fintype I]
    {r : ℕ} (hr : 2 ≤ r) (M : ∀ m, NoisyCircuit (LocF m) Out) {c : ℕ → ℝ} {α p₀ : ℝ}
    (hα : 0 ≤ α) (hp₀ : 0 ≤ p₀) (δ : ℕ → ℝ) (L : ℕ)
    (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, DeltaReduces (M m).toIncompleteCircuit (M (m + 1)).toIncompleteCircuit
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p₀) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    statDist ν.out (M L).ideal ≤
      (∑ m ∈ range L, δ m) + Fintype.card (LocF L) * ((p₀ / pth) ^ r ^ L * pth) :=
  DeltaReduces.statDist_out_ideal_le_two_rpow_mul_pow hr M hα hp₀ δ L hc0 hc hred ν hν

example {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)]
    {r : ℕ} (hr : 2 ≤ r) {c : ℕ → ℝ} (hc : ∀ l, 0 < c (l + 1))
    (hsum : Summable fun l : ℕ => Real.log (c (l + 1)) / (r : ℝ) ^ (l + 1)) :
    ∃ pth : ℝ, 0 < pth ∧
      ∀ {Sem : Type*} (C : ∀ m, IncompleteCircuit (LocF m) Sem) (p₀ : ℝ) (_ : 0 ≤ p₀)
        (δ : ℕ → ℝ) (L : ℕ),
        (∀ m < L, DeltaReduces (C m) (C (m + 1))
          (fun _ => levelRatePow r c p₀ m)
          (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m)) →
        DeltaReduces (C 0) (C L) (fun _ => p₀) (fun _ => (p₀ / pth) ^ r ^ L * pth)
          (∑ m ∈ range L, δ m) :=
  DeltaReduces.exists_threshold_of_summable_log_pow hr hc hsum

/-! ### Multi-round noisy-syndrome spacetime residual & δ-reduction (Gottesman Theorem 4) -/

example {Δ : ℕ} {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (Δ : ℝ) + 8))) ^ 2) :
    SpacetimePeierls.spacetimeResRate Δ p ≤ p₀ / 3 :=
  SpacetimePeierls.spacetimeResRate_le_div_three hp₀ hp

example {Q C O Loc₀ Sem Sem₀ SemOut : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype O]
    [Fintype Loc₀] [DecidableEq Loc₀]
    (P : DistProblem C O Q) {T r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (OpenSpacetime.openSpacetime P T)} (hmin : dec.IsMinWeight)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenSpacetime.OpenBit Q C T) Sem}
    {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {Φ : Finset (OpenSpacetime.OpenBit Q C T)} {s r_fin : Q → F2},
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ OpenSpacetime.finalBoundaryQubits P hT dec Φ →
      OpenSpacetime.totalOpenData T (dec.residualOfSet Φ) = s + r_fin →
      ∀ r : Circ.Real Φ, ∃ r' : Circ'.Real (OpenSpacetime.finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r)
    (combine : Sem → Sem₀ → SemOut) (Circ₀ : IncompleteCircuit Loc₀ Sem₀) (p_ctx : Loc₀ → ℝ) :
    DeltaReduces (Circ.compose combine Circ₀) (Circ'.compose combine Circ₀)
      (Sum.elim (fun _ => p) p_ctx) (Sum.elim (fun _ => p₀ / 3) p_ctx)
      (Decoder.peierlsFailRate (Fintype.card (OpenSpacetime.OpenBit Q C T))
        ((r + 1) * max c 2) d p) :=
  OpenSpacetime.openSpacetime_extend_deltaReduces P hT hd hd1 hmin.isClusterHalving hrow hcol
    hp₀ hr hp hsim combine Circ₀ p_ctx

example {Q C O Sem : Type*} [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype O]
    {S T r c d : ℕ} (P : DistProblem C O Q) (τ : C → Q → Fin S)
    (x : OpenSpacetime.OpenExtLoc Q C S T → F2) (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (OpenSpacetime.openSpacetime P T)} (hmin : dec.IsMinWeight)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp0 : 0 ≤ p) (hp₀ : 0 ≤ p₀) (hp1 : (ConstantOverheadCircuit.extK r S : ℝ) * p ≤ 1)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
      Real.sqrt (ConstantOverheadCircuit.extRate r c S p) ≤ 1)
    (hp_res : ConstantOverheadCircuit.extRate r c S p ≤
      (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenSpacetime.OpenExtLoc Q C S T) Sem}
    {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {ω : Finset (OpenSpacetime.OpenExtLoc Q C S T)} {s r_fin : Q → F2},
      let Φ := F2.support (OpenSpacetime.openBitVec P.H τ (OpenSpacetime.openRestrictTo ω x))
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ OpenSpacetime.finalBoundaryQubits P hT dec Φ →
      OpenSpacetime.openDataAfter (OpenSpacetime.openRestrictTo ω x) +
        OpenSpacetime.totalOpenData T
          (dec.decode (OpenSpacetime.openPhysDet P.H τ (OpenSpacetime.openRestrictTo ω x))) =
        s + r_fin →
      ∀ r : Circ.Real ω, ∃ r' : Circ'.Real (OpenSpacetime.finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => p₀ / 3)
      (Decoder.peierlsFailRate (Fintype.card (OpenSpacetime.OpenBit Q C T))
        ((r + 1) * max c 2) d (ConstantOverheadCircuit.extRate r c S p)) :=
  OpenSpacetime.openExt_deltaReduces_div_three P τ x hT hd hd1 hmin.isClusterHalving hrow hcol
    hp0 hp₀ hp1 hr hp_res hsim

/-! ### Concatenated Steane unencoding open-circuit δ-reduction (TKY T11, NP N3, U15 → U16) -/

example {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R) (n : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ FTQCLean.Tower.Steane.steaneThreshold) :
    DeltaReduces
      ((FTQCLean.Tower.Steane.tower (FTQCLean.Tower.cssState V) n).toResidualCircuit
        (FTQCLean.Tower.Steane.towerFr (FTQCLean.Tower.cssState V) n)
        (SingleShotBlocks.BlockCSS.cssPhase V))
      (FTQCLean.Tower.OutCirc.idealOutputCircuit R (SingleShotBlocks.BlockCSS.cssPhase V))
      (fun _ => p) (fun _ => (FTQCLean.Tower.Steane.steaneBadConst : ℝ) * p)
      ((FTQCLean.Tower.Steane.towerBase (FTQCLean.Tower.cssState V) : ℝ) *
        (p * FTQCLean.Tower.Steane.towerRatio p ^ (2 ^ n - 1))) :=
  FTQCLean.Tower.Steane.tower_cssState_deltaReduces V n hp hθ

example {N : ℕ} {RF : Fin N → Type} [∀ i, Fintype (RF i)] [∀ i, DecidableEq (RF i)]
    {SemFOut Loc₀ Sem₀ SemOut : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    (V : ∀ i : Fin N, LinearCode F2 (RF i)) (n : Fin N → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ FTQCLean.Tower.Steane.steaneThreshold)
    (combineF : (∀ i : Fin N,
      Symp (RF i) F2 ⧸ SingleShotBlocks.BlockCSS.cssPhase (V i)) → SemFOut)
    (combine : SemFOut → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces
      ((IncompleteCircuit.piCompose combineF fun i =>
        (FTQCLean.Tower.Steane.tower (FTQCLean.Tower.cssState (V i)) (n i)).toResidualCircuit
          (FTQCLean.Tower.Steane.towerFr (FTQCLean.Tower.cssState (V i)) (n i))
          (SingleShotBlocks.BlockCSS.cssPhase (V i))).compose combine C₀)
      ((IncompleteCircuit.piCompose combineF fun i =>
        FTQCLean.Tower.OutCirc.idealOutputCircuit (RF i)
          (SingleShotBlocks.BlockCSS.cssPhase (V i))).compose combine C₀)
      (Sum.elim (fun _ => p) p₀)
      (Sum.elim (fun _ => (FTQCLean.Tower.Steane.steaneBadConst : ℝ) * p) p₀)
      (∑ i : Fin N,
        (FTQCLean.Tower.Steane.towerBase (FTQCLean.Tower.cssState (V i)) : ℝ) *
          (p * FTQCLean.Tower.Steane.towerRatio p ^ (2 ^ (n i) - 1))) :=
  FTQCLean.Tower.Steane.tower_cssState_piReduce_extend_deltaReduces V n hp hθ combineF combine
    C₀ p₀
