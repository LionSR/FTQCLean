/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures

/-!
# Faults and damage on the tower code

Each site of a word with `r + 1` levels is encoded in `t` more levels.
Few faults in a corrected step, on an input with a few damaged blocks,
give the ideal output with as many damaged blocks as there were faults
in the last recovery.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r t : ℕ}

namespace ComputationCode

variable {c : Code Q S} {v : Script H S S}

/-- Reading a word that is damaged in the marked blocks damages at most the marked letters. -/
theorem Corrects.read_marked (hc : Corrects c q v) (r : ℕ) (A : Ports) (δ : A → Bool)
    {N : Act Q (region S r A) (region S r A)} (hn : N ∈ hurt Q fun x => δ (root S r A x))
    (i : (repeatedRead c v r A).Index) :
    (repeatedRead c v r A).op i * N * c.deep r A ∈ hurt Q δ := by
  induction r generalizing A with
  | zero =>
    let N' : Act Q A A := N
    change (1 : Act Q A A) * N' * (1 : Act Q A A) ∈ _
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hn
  | succ r ih =>
    let N' : Act Q (region S r (grid A S)) (region S r (grid A S)) := N
    change (compareBlocks c v A).op i.1 * (repeatedRead c v r (grid A S)).op i.2 * N' *
      (c.deep r (grid A S) * c.columns A) ∈ _
    have e : (compareBlocks c v A).op i.1 * (repeatedRead c v r (grid A S)).op i.2 * N' *
        (c.deep r (grid A S) * c.columns A) = (compareBlocks c v A).op i.1 *
          ((repeatedRead c v r (grid A S)).op i.2 * N' * c.deep r (grid A S)) * c.columns A := by
      simp only [Matrix.mul_assoc]
    rw [e]
    refine hurt_mono (fun a ha => ?_)
      (hc.read_level (Nat.zero_le q) (ih (grid A S) (fun x => δ x.1) hn i.2) i.1)
    obtain ⟨s, hs⟩ := card_pos.mp (of_decide_eq_true ha)
    exact (mem_filter.mp hs).2

theorem blockInput_mul {δ : A → Bool} {T : Act Q (region S r A) A}
    (ht : T ∈ blockInput c ρ r A δ) {N : Act Q A A} (hn : N ∈ hurt Q δ) :
    T * N ∈ blockInput c ρ r A δ := by
  cases r with
  | zero =>
    let T' : Act Q A A := T
    change T' * N ∈ _
    refine mul_spans ?_ ht hn
    rintro _ ⟨L, hl, rfl⟩ _ ⟨M, hm, rfl⟩
    have h : bank (fun a => L a * M a) ∈ blockInput c ρ 0 A δ := by
      refine Submodule.subset_span ⟨_, fun a ha => ?_, rfl⟩
      obtain ⟨x, hx⟩ := hl a ha
      obtain ⟨y, hy⟩ := hm a ha
      exact ⟨x * y, by rw [hx, hy, Matrix.smul_mul, Matrix.one_mul, smul_smul]⟩
    exact (congrArg (fun T => T ∈ blockInput c ρ 0 A δ) (bank_mul L M)).mpr h
  | succ r =>
    refine mul_spans ?_ ht hn
    rintro _ ⟨M, hm, L, hl, rfl⟩ _ ⟨K, hk, rfl⟩
    refine Submodule.subset_span ⟨M, hm, fun a => L a * K a, fun a ha => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hk a ha
      change (cut c ρ).write (L a * K a)
      rw [hy, Matrix.mul_smul, Matrix.mul_one]
      exact scalar_write (hl a ha)
    exact (Matrix.mul_assoc M (flattenOutputs (bank L)) (bank K)).trans
      (congrArg (fun T => M * flattenOutputs T) (bank_mul L K))

/-- Reading and encoding again, followed by further operators. -/
theorem reread {I : Type} {U : Space Q F F} {Z : Space Q F A} {W : Act Q F A} {R : I → Act Q A F}
    {M N : Act Q F F} (hm : M ∈ serial U (Submodule.span ℂ {T | ∃ i, T = W * R i}))
    (h : ∀ K ∈ U, ∀ i, K * W * (R i * N * W) ∈ Z) : M * (N * W) ∈ Z := by
  rw [← Matrix.one_mul (M * _), ← Matrix.mul_assoc]
  refine span_between ?_ hm
  rintro _ ⟨K, hk, Y, hy, rfl⟩
  rw [Matrix.one_mul, Matrix.mul_assoc]
  suffices h' : K * Y * (N * W) ∈ Z by rwa [Matrix.mul_assoc] at h'
  refine span_between ?_ hy
  rintro _ ⟨i, rfl⟩
  have h' := h K hk i
  simpa only [Matrix.mul_assoc] using h'

/-- The marks `δ` together with the blocks in `D`. -/
def withMarks (δ : A → Bool) (D : Finset A) (a : A) : Bool := δ a || decide (a ∈ D)

theorem withMarks_card (δ : A → Bool) (D : Finset A) :
    (univ.filter fun a => withMarks δ D a = true).card ≤
      (univ.filter fun a => δ a = true).card + D.card := by
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ D)
  have h := (mem_filter.mp ha).2
  rw [withMarks, Bool.or_eq_true, decide_eq_true_iff] at h
  exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨mem_univ a, h⟩) id)

namespace Level

variable (L : Level G c m) [Nonempty S]

/-- A final recovery is a perfect reading followed by the encoding. -/
theorem repair_finish [Nonempty Q] (t : ℕ) (A : Ports) [Nonempty A] :
    Finish c L.recovery (t + 1) (L.repair t A) (root S (t + 1) A) (c.deep (t + 1) A) where
  contained := (repair_blocks L.schedule t A).1
  reads _ hm := L.corrects.repair_coded le_rfl L.rule L.range t A hm

/-- A noisy recovery of a word with damaged blocks. -/
theorem repair_branch [Nonempty Q] (t : ℕ) (A : Ports) [Nonempty A] (δ : A → Bool)
    {M : Act Q (region S (t + 1) A) (region S (t + 1) A)} (hm : Branch (L.repair t A) n M)
    {N : Act Q (region S (t + 1) A) (region S (t + 1) A)}
    (hn : N ∈ hurt Q fun x => δ (root S (t + 1) A x)) :
    ∃ D : Finset A, D.card ≤ n ∧
      M * (N * c.deep (t + 1) A) ∈ blockInput c 1 (t + 1) A (withMarks δ D) := by
  classical
  obtain ⟨D, hd, hM⟩ := (L.repair_finish t A).reads_branch hm
  refine ⟨D, hd, ?_⟩
  refine reread hM fun K hk i => ?_
  refine blockInput_mul (damaged_input c 1 (hurt_mono (fun x hx => ?_) hk))
    (hurt_mono (fun a ha => ?_) (L.corrects.read_marked (t + 1) A δ hn i))
  · rw [withMarks, Bool.or_eq_true, decide_eq_true_iff]
    exact .inr (@of_decide_eq_true _ (_) hx)
  rw [withMarks, ha, Bool.true_or]

variable {u : Script G A B} {E : Act Q A X} {V : Act Q B X} {δ : A → Bool}

omit [Nonempty S] in
/-- A corrected step with few faults, on a word with damaged blocks. -/
theorem step_branch [Nonempty Q] (t : ℕ) [Nonempty B] (hu : Acts u δ E V)
    {M : Act Q (region S (t + 1) B) (region S (t + 1) A)}
    (hm : Branch (compiled L.book (t + 1) u) n M) (hn : n < 2 ^ (t + 1))
    {T : Act Q (region S (t + 1) A) A} (ht : T ∈ blockInput c 1 (t + 1) A δ)
    (i : (repeatedRead c L.recovery (t + 1) B).Index) :
    (repeatedRead c L.recovery (t + 1) B).op i * (M * (T * E)) ∈ Submodule.span ℂ {V} := by
  rw [← Matrix.mul_assoc]
  exact hu.compiled L.corrects le_rfl L.rule (Classical.arbitrary Q) hm hn ht i

/-- A noisy step between two noisy recoveries, on a word with damaged blocks. -/
theorem wrapped_branch [Nonempty Q] (t : ℕ) [Nonempty A] [Nonempty B] {N : ℕ}
    (hu : ∀ γ : A → Bool, (univ.filter fun a => γ a = true).card ≤ N → Acts u γ E V)
    (hN : (univ.filter fun a => δ a = true).card + n ≤ N) (hn : n < 2 ^ (t + 1))
    {M : Act Q (region S (t + 1) B) (region S (t + 1) A)} (hm : Branch (L.wrapped t u) n M)
    {K : Act Q (region S (t + 1) A) (region S (t + 1) A)}
    (hk : K ∈ hurt Q fun x => δ (root S (t + 1) A x)) :
    M * (K * (c.deep (t + 1) A * E)) ∈
      near (root S (t + 1) B) n (c.deep (t + 1) B * V) := by
  obtain ⟨n₀, l, M₀, M', rfl, h₀, ⟨n₁, n₂, M₁, M₂, rfl, h₁, h₂, rfl⟩, rfl⟩ := hm
  obtain ⟨D, hD, hT⟩ := L.repair_branch t A δ h₀ hk
  have hc := withMarks_card δ D
  have h := (L.repair_finish t B).near h₂ (V := V)
    (L.step_branch t (hu (withMarks δ D) (by omega)) h₁ (by omega) hT)
  have e : M₂ * M₁ * M₀ * (K * (c.deep (t + 1) A * E)) =
      M₂ * (M₁ * (M₀ * (K * c.deep (t + 1) A) * E)) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨D, hd, Y, hy, rfl⟩
  exact ⟨D, by omega, Y, hy, rfl⟩

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
